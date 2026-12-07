module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01640.PanhandlePositivity

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Logic.Relation

/-!
# Combinatorial Proof of Theorem 5.11 and Ehrhart Upper Bounds for Paving Matroids

Formalization of Section 5 and Theorem 1.4 from Danai Deligeorgaki, Daniel McGinnis, and Andrés
R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
Chain Forests"* (`arXiv:2311.01640v3`), proved under standard Lean axioms.

## Main declarations

- **Section 5 sign-reversing involution and Theorem 5.11**: `cfOnePhiImageSet`, `negOneSet`,
  `posOneSet`, `mem_cfOnePhiImageSet_iff_of_isInPhiOneImage`, `phiSignRevStep_isInPhiOneImage`,
  `signRevMap_mem_posOneSet`, `signRevMap_mem_negOneSet`, `card_negOneSet_eq_posOneSet`,
  `card_cfOneSet_eq`.
- **Positivity of `psiPoly` and `relaxExcessPoly`**: `psiPoly_coeff_nonneg`,
  `psiPoly_coeff_pos`, `psiPoly_natDegree_eq`, `relaxExcessPoly_coeff_nonneg`,
  `relaxExcessPoly_coeff_zero`, `relaxExcessPoly_coeff_pos`, `relaxExcessPoly_natDegree_eq`.
- **Uniform Ehrhart polynomials and Section 5 matroid theorems**: `isEhrhartPoly_unif`,
  `paving_coeff_le_unif_of_nonneg` (Observation 5.8), `paving_isEhrhartPoly_and_coeff_le`,
  `paving_coeff_le_unif_fin`, `paving_coeff_le_unif`, `paving_ferroniEhrhartUpperBound`
  (Theorems 1.4 and 5.2), `relaxSet_isEhrhartPositive_fin`, `relaxSet_isEhrhartPositive`
  (Corollary 5.9), `panhandle_coeff_ge_prod_hypersimplex`,
  `exists_panhandle_coeff_ge_prod_hypersimplex`, and `panhandle_isEhrhartPositive_of_upper`
  (Remark 5.6).

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Lines 252–257 and 1332–1338 (Theorems 1.4 and 5.2 `\label{thm:UpperBound}`):
  `paving_isEhrhartPoly_and_coeff_le`, `paving_coeff_le_unif_fin`, `paving_coeff_le_unif`,
  `paving_ferroniEhrhartUpperBound`.
- Lines 1394–1406 (Remark 5.6 `\label{rmk:better positivity}`):
  `panhandle_coeff_ge_prod_hypersimplex`, `exists_panhandle_coeff_ge_prod_hypersimplex`,
  `panhandle_isEhrhartPositive_of_upper`.
- Lines 1423–1432 (Observation 5.8 `\label{obs}`): `paving_coeff_le_unif_of_nonneg`.
- Lines 1441–1449 (Corollary 5.9 `\label{relaxation cor}`):
  `relaxSet_isEhrhartPositive_fin`, `relaxSet_isEhrhartPositive`.
- Lines 1472–1479 and 1565–1579 (Theorem 5.11 `\label{thm:Uppermain}`): `cfOnePhiImageSet`,
  `negOneSet`, `posOneSet`, `mem_cfOnePhiImageSet_iff_of_isInPhiOneImage`,
  `phiSignRevStep_isInPhiOneImage`, `signRevMap_mem_posOneSet`, `signRevMap_mem_negOneSet`,
  `card_negOneSet_eq_posOneSet`, `card_cfOneSet_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### 1. Section 5 Non-Canceling Subset, Sign-Reversing Involution, and Theorem 5.11 -/

/-- Embedded copy of `cfOneSet q s k l m` inside `Finset (List (List ℕ) × List ℕ × Finset ℕ)` via
`F ↦ (F, List.replicate k 0, (F.getLastD []).toFinset)` (the non-canceling subset `S` in the
proof of Theorem 5.11). -/
def cfOnePhiImageSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (cfOneSet q s k l m).image fun F ↦ (F, List.replicate k 0, (F.getLastD []).toFinset)

/-- Definitional unfolding of `cfOnePhiImageSet`. -/
theorem cfOnePhiImageSet_def (q s k l m : ℕ) :
    cfOnePhiImageSet q s k l m =
      (cfOneSet q s k l m).image fun F ↦ (F, List.replicate k 0, (F.getLastD []).toFinset) := by
  rfl

/-- Membership characterization for `cfOnePhiImageSet q s k l m`. -/
@[simp, grind =]
theorem mem_cfOnePhiImageSet_iff {q s k l m : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ cfOnePhiImageSet q s k l m ↔
      x.1 ∈ cfOneSet q s k l m ∧ x.2.1 = List.replicate k 0 ∧
        x.2.2 = (x.1.getLastD []).toFinset := by
  rcases x with ⟨F, v, A⟩; simp only [cfOnePhiImageSet_def, Finset.mem_image]
  refine ⟨fun ⟨F', hF', heq⟩ ↦ ?_,
    fun ⟨hF, hv, hA⟩ ↦ ⟨F, hF, Prod.ext rfl (Prod.ext hv.symm hA.symm)⟩⟩
  rcases Prod.mk.inj heq with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨hF', rfl, rfl⟩

/-- Cardinality of `cfOnePhiImageSet q s k l m` equals `(cfOneSet q s k l m).card`. -/
theorem card_cfOnePhiImageSet (q s k l m : ℕ) :
    (cfOnePhiImageSet q s k l m).card = (cfOneSet q s k l m).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1

/-- Negative-sign domain $\mathscr{N}$ in Theorem 5.11: elements `y ∈ dcfOneSet q s k l m` with
even distinguished block count (contributing `(-1)^(|B_A(y)| - 1) = -1`). -/
def negOneSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (dcfOneSet q s k l m).filter fun y ↦ Even (distinguishedBlockCount y.1 y.2.2)

/-- Definitional unfolding of `negOneSet`. -/
theorem negOneSet_def (q s k l m : ℕ) :
    negOneSet q s k l m =
      (dcfOneSet q s k l m).filter fun y ↦ Even (distinguishedBlockCount y.1 y.2.2) := by rfl

/-- Membership characterization for `negOneSet q s k l m`. -/
@[simp, grind =]
theorem mem_negOneSet_iff {q s k l m : ℕ} {y : List (List ℕ) × List ℕ × Finset ℕ} :
    y ∈ negOneSet q s k l m ↔
      y ∈ dcfOneSet q s k l m ∧ Even (distinguishedBlockCount y.1 y.2.2) := by
  rw [negOneSet_def, Finset.mem_filter]

/-- Positive-sign canceling domain $\mathscr{P} \setminus \phi^{-1}(S)$ in Theorem 5.11: elements
`y ∈ dcfOneSet q s k l m` with odd distinguished block count whose $\phi$-image lies outside
`cfOnePhiImageSet q s k l m`. -/
def posOneSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (dcfOneSet q s k l m).filter fun y ↦
    Odd (distinguishedBlockCount y.1 y.2.2) ∧ phiMap s y ∉ cfOnePhiImageSet q s k l m

/-- Definitional unfolding of `posOneSet`. -/
theorem posOneSet_def (q s k l m : ℕ) :
    posOneSet q s k l m =
      (dcfOneSet q s k l m).filter fun y ↦
        Odd (distinguishedBlockCount y.1 y.2.2) ∧ phiMap s y ∉ cfOnePhiImageSet q s k l m := by
  rfl

/-- Membership characterization for `posOneSet q s k l m`. -/
@[simp, grind =]
theorem mem_posOneSet_iff {q s k l m : ℕ} {y : List (List ℕ) × List ℕ × Finset ℕ} :
    y ∈ posOneSet q s k l m ↔
      y ∈ dcfOneSet q s k l m ∧
        Odd (distinguishedBlockCount y.1 y.2.2) ∧ phiMap s y ∉ cfOnePhiImageSet q s k l m := by
  rw [posOneSet_def, Finset.mem_filter]

private lemma phiImageJ_spec_of_isInPhiImage_local {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x) :
    let F₁ := nonDistPart x.1 x.2.2
    let r := F₁.length
    let v₁ := x.2.1.take r
    let v₂ := x.2.1.drop r
    let j := phiImageJ q x
    j ≤ r ∧ IsNaturallyOrdered (F₁.drop (r - j)) ∧
      (∀ B ∈ F₁.drop (r - j), blockWeight B = 0) ∧
      IsNaturallyOrdered (F₁.take (r - j)) ∧ (∀ β ∈ v₁.take (r - j), β = 0) ∧
      forestWeight (F₁.take (r - j)) + ((F₁.drop (r - j)).map List.length).sum +
        (v₁.drop (r - j)).sum + x.2.2.card + v₂.sum = q := by
  have hx' := hx
  rw [isInPhiImage_def] at hx'; dsimp only at hx'
  rcases hx'.2.2.2.2.2.2.2.2 with ⟨j, hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩
  have hjeq : j = phiImageJ q x := phiImageJ_unique hx hj_le hv0 hsum
  subst hjeq
  exact ⟨hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩

private lemma distinguishedBlockCount_phiMap_local {q s : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ} (hy : y ∈ dcfSet q s) :
    distinguishedBlockCount (phiMap s y).1 (phiMap s y).2.2 =
      distinguishedBlockCount y.1 y.2.2 := by
  rcases mem_dcfSet_iff.mp hy with ⟨hy_ad, -, -⟩
  have hy_ad' := (isADistinguished_iff s y.1 y.2.2).mp hy_ad
  have hFne := ((isOrderedChainForest_iff s y.1).mp hy_ad'.1).1
  have hv_run := (isValidAlgState_iff (initOrderList s y.2.2) (algInitState s y).2.1.sum
    (algRun (algInitState s y))).mp (by rw [algRun_def]; exact isValidAlgState_algIter hy _)
  dsimp only at hv_run
  have hne_app : ∀ B ∈ (algRun (algInitState s y)).1 ++ distPart y.1 y.2.2, B ≠ [] := fun B hB ↦
    (List.mem_append.mp hB).elim (hv_run.1 B)
      fun h2 ↦ hFne B (hy_ad'.2.2.1 ▸ List.mem_append_right _ h2)
  have hd_eq : distPart ((algRun (algInitState s y)).1 ++ distPart y.1 y.2.2) y.2.2 =
      distPart y.1 y.2.2 := (nonDistPart_distPart_of_split hne_app
    (fun B hB z hz ↦ by
      have hm := hv_run.2.1.subset (List.mem_flatten.mpr ⟨B, hB, hz⟩)
      rw [initOrderList_def] at hm; exact of_decide_eq_true (List.mem_filter.mp hm).2)
    (fun C hC z hz ↦ by
      rw [distPart_def] at hC; exact of_decide_eq_true (List.mem_filter.mp hC).2 z hz)).2
  rw [distinguishedBlockCount_def, distinguishedBlockCount_def, phiMap_def]
  dsimp only; rw [hd_eq]

private lemma not_mem_cfPhiImageSet_of_isInPhiOneImage {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x) :
    x ∉ cfPhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1) := by
  intro hmem
  have hx' := (isInPhiOneImage_def _ _ _ _ _ _).mp hx
  have hFne := ((isOrderedChainForest_iff (s + 1) x.1).mp
    ((isInPhiImage_def _ _ _ _ _ _).mp hx'.1).1).1
  have h1 := hx'.2.1
  rw [(mem_cfPhiImageSet_iff.mp hmem).2.2, distPart_empty x.1 hFne] at h1; cases h1

private lemma phiInvMap_mem_and_phiMap_phiInvMap_one {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x) :
    phiInvMap (q + 1) x ∈ dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1) ∧
      phiMap (s + 1) (phiInvMap (q + 1) x) = x := by
  rcases Finset.mem_image.mp (mem_image_phiMap_dcfOneSet_iff.mpr hx) with ⟨y, hy, rfl⟩
  have hy_dcf := (Finset.mem_filter.mp
    (dcfRefinedSet_def _ _ _ _ _ ▸ (mem_dcfOneSet_iff.mp hy).1)).1
  rw [phiInvMap_phiMap hy_dcf]; exact ⟨hy, rfl⟩

private lemma dcfOneSet_distinguishedBlockCount_pos {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    1 ≤ distinguishedBlockCount y.1 y.2.2 := by
  rcases mem_dcfOneSet_iff.mp hy with ⟨hy_ref, h1A, -, -⟩
  have hy_ad := (isADistinguished_iff (s + 1) y.1 y.2.2).mp (mem_dcfRefinedSet_iff.mp hy_ref).1
  have h1mem : 1 ∈ y.1.flatten :=
    ((isOrderedChainForest_iff (s + 1) y.1).mp hy_ad.1).2.mem_iff.mpr
      (List.mem_range'.mpr ⟨0, Nat.succ_pos s, rfl⟩)
  rw [hy_ad.2.2.1, List.flatten_append, List.mem_append] at h1mem
  have hnot1 : 1 ∉ (nonDistPart y.1 y.2.2).flatten := fun hm ↦ by
    rcases List.mem_flatten.mp hm with ⟨B, hB, h1B⟩
    rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hB; exact hB.2 1 h1B h1A
  have h1F₂ : 1 ∈ (distPart y.1 y.2.2).flatten := h1mem.resolve_left hnot1
  rw [distinguishedBlockCount_def]
  exact List.length_pos_of_ne_nil fun hnil ↦ by simp [hnil] at h1F₂

private lemma cfOneSet_split_parts {q s k l m : ℕ} {F : List (List ℕ)}
    (hF_cf : F ∈ cfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    let C₁ := F.getLastD []
    IsOrderedChainForest (s + 1) F ∧ F.length = k + 1 ∧ gamma F l = m + 1 ∧
      HasLeaderAtPos F (k + 1) (m + 1) l ∧ leader C₁ = 1 ∧
      forestWeight F.dropLast + C₁.length = q + 1 ∧ IsNaturallyOrdered F.dropLast ∧
      F = F.dropLast ++ [C₁] ∧ F.dropLast.length = k ∧
      nonDistPart F C₁.toFinset = F.dropLast ∧ distPart F C₁.toFinset = [C₁] ∧
      C₁.Nodup ∧ blockWeight C₁ = 0 ∧ 1 ∈ C₁ := by
  rcases (isCFOneForest_iff _ _ _ _ _ _).mp (mem_cfOneSet_iff.mp hF_cf) with
    ⟨hF, hFlen, hgam, hpos, hldr1, hwt, hnat⟩
  have hFne := ((isOrderedChainForest_iff (s + 1) F).mp hF).1
  have hF_nonnil : F ≠ [] := List.ne_nil_of_length_pos (by omega)
  set C₁ := F.getLastD []
  have hC₁_eq : C₁ = F.getLast hF_nonnil := getLastD_eq_getLast [] hF_nonnil
  have hF_split : F = F.dropLast ++ [C₁] := by
    rw [hC₁_eq]; exact (List.dropLast_append_getLast hF_nonnil).symm
  have hC₁_mem : C₁ ∈ F := hC₁_eq ▸ List.getLast_mem hF_nonnil
  have hC₁_ne : C₁ ≠ [] := hFne C₁ hC₁_mem
  have hnd := hF.nodup_flatten
  rw [hF_split, List.flatten_append, List.flatten_singleton, List.nodup_append] at hnd
  have hdisj_dl : ∀ B ∈ F.dropLast, ∀ z ∈ B, z ∉ C₁.toFinset := fun B hB z hz hzC ↦
    hnd.2.2 z (List.mem_flatten.mpr ⟨B, hB, hz⟩) z (List.mem_toFinset.mp hzC) rfl
  have hC₁_in : ∀ C ∈ [C₁], ∀ z ∈ C, z ∈ C₁.toFinset := fun C hC z hz ↦ by
    rw [List.mem_singleton] at hC; subst hC; exact List.mem_toFinset.mpr hz
  have ⟨hnd_eq, hd_eq⟩ := nonDistPart_distPart_of_split
    (fun B hB ↦ hFne B (hF_split ▸ hB)) hdisj_dl hC₁_in
  rw [← hF_split] at hnd_eq hd_eq
  have hdl_len : F.dropLast.length = k := by
    have h := congrArg List.length hF_split
    rw [List.length_append, List.length_singleton] at h; omega
  have hC₁_wt0 : blockWeight C₁ = 0 := by
    rw [blockWeight_eq_zero_iff_forall_le hC₁_ne, hldr1]
    exact fun z hz ↦ (Finset.mem_Icc.mp (hF.mem_Icc hC₁_mem hz)).1
  exact ⟨hF, hFlen, hgam, hpos, hldr1, hwt, hnat, hF_split, hdl_len, hnd_eq, hd_eq,
    hnd.2.1, hC₁_wt0, by rw [← hldr1]; exact leader_mem hC₁_ne⟩

private lemma cfOneSet_j0_witness {q s k l m : ℕ} {F : List (List ℕ)}
    (hF_cf : F ∈ cfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    let F₁ := nonDistPart F (F.getLastD []).toFinset
    let r := F₁.length
    let v := List.replicate (k + 1) 0
    let v₁ := v.take r
    let v₂ := v.drop r
    0 ≤ r ∧ IsNaturallyOrdered (F₁.drop (r - 0)) ∧ (∀ B ∈ F₁.drop (r - 0), blockWeight B = 0) ∧
      IsNaturallyOrdered (F₁.take (r - 0)) ∧ (∀ β ∈ v₁.take (r - 0), β = 0) ∧
      forestWeight (F₁.take (r - 0)) + ((F₁.drop (r - 0)).map List.length).sum +
        (v₁.drop (r - 0)).sum + (F.getLastD []).toFinset.card + v₂.sum = q + 1 := by
  rcases cfOneSet_split_parts hF_cf with
    ⟨-, -, -, -, -, hwt, hnat, -, hdl_len, hnd_eq, -, hC₁_nd, -, -⟩
  refine ⟨Nat.zero_le _, ?_, fun _ h ↦ ?_, ?_, fun β hβ ↦ ?_, ?_⟩
  · rw [Nat.sub_zero, List.drop_length, isNaturallyOrdered_iff, List.map_nil]
    exact List.Pairwise.nil
  · rw [Nat.sub_zero, List.drop_length] at h; cases h
  · rw [Nat.sub_zero, List.take_length, hnd_eq]; exact hnat
  · rw [Nat.sub_zero, hnd_eq, hdl_len, List.take_replicate, min_eq_left (Nat.le_succ k),
      List.take_replicate, min_self] at hβ
    exact (List.mem_replicate.mp hβ).2
  · rw [Nat.sub_zero, List.take_length, List.drop_length, List.map_nil, List.sum_nil,
      Nat.add_zero, hnd_eq, hdl_len, List.take_replicate, min_eq_left (Nat.le_succ k),
      List.toFinset_card_of_nodup hC₁_nd]
    simp only [List.drop_replicate, List.sum_replicate, smul_eq_mul, mul_zero, Nat.add_zero]
    exact hwt

private lemma isInPhiOneImage_of_mem_cfOnePhiImageSet {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x := by
  rcases mem_cfOnePhiImageSet_iff.mp hx with ⟨hF_cf, hv, hA⟩
  rcases x with ⟨F, v, A⟩; dsimp only at hF_cf hv hA; subst hv hA
  rcases cfOneSet_split_parts hF_cf with
    ⟨hF, hFlen, hgam, hpos, _, _, _, hF_split, _, hnd_eq, hd_eq, _, hC₁_wt0, h1C₁⟩
  have hF_nonnil : F ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC₁_mem : F.getLastD [] ∈ F := by
    rw [getLastD_eq_getLast [] hF_nonnil]; exact List.getLast_mem hF_nonnil
  have hC₁_sub : (F.getLastD []).toFinset ⊆ Finset.Icc 1 (s + 1) :=
    fun _ hz ↦ hF.mem_Icc hC₁_mem (List.mem_toFinset.mp hz)
  rw [isInPhiOneImage_def]
  refine ⟨?_, by dsimp only; rw [hd_eq]; exact h1C₁, ?_, hpos⟩
  · rw [isInPhiImage_def]; dsimp only
    exact ⟨hF, by simp [hFlen], hC₁_sub, by rw [hnd_eq, hd_eq]; exact hF_split,
      fun C hC ↦ by rw [hd_eq, List.mem_singleton] at hC; exact hC ▸ hC₁_wt0,
      by rw [hd_eq]; simp, hFlen, hgam, 0, cfOneSet_j0_witness hF_cf⟩
  · dsimp only
    have hne_rep : List.replicate (k + 1) 0 ≠ [] := List.ne_nil_of_length_pos (by simp)
    rw [getLastD_eq_getLast 0 hne_rep, List.getLast_replicate]

private lemma list_length_eq_one_exists {α : Type*} {L : List α} (h : L.length = 1) :
    ∃ a, L = [a] := by
  cases L with
  | nil => cases h
  | cons a rest => cases rest with
    | nil => exact ⟨a, rfl⟩
    | cons _ _ => rw [List.length_cons, List.length_cons] at h; omega

/-- Characterization of `cfOnePhiImageSet` inside `IsInPhiOneImage`: `x ∈ cfOnePhiImageSet ...`
if and only if `(distPart x.1 x.2.2).length = 1` and `phiImageJ (q + 1) x = 0`. -/
theorem mem_cfOnePhiImageSet_iff_of_isInPhiOneImage {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x) :
    x ∈ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1) ↔
      (distPart x.1 x.2.2).length = 1 ∧ phiImageJ (q + 1) x = 0 := by
  rcases x with ⟨F, v, A⟩
  rcases (isInPhiOneImage_def _ _ _ _ _ _).mp hx with ⟨hx_img, h1last, hvlast, hpos⟩
  rcases (isInPhiImage_def _ _ _ _ _ _).mp hx_img with
    ⟨hF, hvlen, hAsub, hsplit, hF₂wt, _, hFlen, hgam, -⟩
  dsimp only at h1last hvlast hpos hF hvlen hAsub hsplit hF₂wt hFlen hgam
  have hFne := ((isOrderedChainForest_iff (s + 1) F).mp hF).1
  rcases phiImageJ_spec_of_isInPhiImage_local hx_img with ⟨hj_le, _, _, hpref_nat, hv0, hsum⟩
  dsimp only at hj_le hpref_nat hv0 hsum
  constructor
  · intro hmem
    rcases mem_cfOnePhiImageSet_iff.mp hmem with ⟨hF_cf, hv, hA⟩
    dsimp only at hF_cf hv hA
    have hd_eq := (cfOneSet_split_parts hF_cf).2.2.2.2.2.2.2.2.2.2.1
    have hjw := cfOneSet_j0_witness hF_cf
    refine ⟨by dsimp only; rw [hA, hd_eq]; rfl, ?_⟩
    refine (phiImageJ_unique hx_img (j := 0) (Nat.zero_le _) ?_ ?_).symm <;>
      dsimp only <;> rw [hA, hv]
    · exact hjw.2.2.2.2.1
    · exact hjw.2.2.2.2.2
  · rintro ⟨hdlen, hj0⟩
    dsimp only at hdlen hj0
    set F₁ := nonDistPart F A; set F₂ := distPart F A
    obtain ⟨C₁, hF₂_eq⟩ := list_length_eq_one_exists hdlen
    have hF_split : F = F₁ ++ [C₁] := by rw [hsplit, hF₂_eq]
    have hdl_eq : F.dropLast = F₁ := by
      rw [hF_split, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
    have hF_nonnil : F ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : F.getLastD [] = C₁ := by
      rw [getLastD_eq_getLast [] hF_nonnil]; simp [hF_split]
    have h1C₁ : 1 ∈ C₁ := by rwa [show F₂.getLastD [] = C₁ by rw [hF₂_eq]; rfl] at h1last
    have hC₁_mem : C₁ ∈ F := hF_split ▸ List.mem_append_right _ List.mem_cons_self
    have hC₁_ne : C₁ ≠ [] := hFne C₁ hC₁_mem
    have hldr1 : leader (F.getLastD []) = 1 := by
      rw [hlast_eq]
      have hle1 := (blockWeight_eq_zero_iff_forall_le hC₁_ne).mp
        (hF₂wt C₁ (hF₂_eq ▸ List.mem_cons_self)) 1 h1C₁
      have hge1 := (Finset.mem_Icc.mp (hF.mem_Icc hC₁_mem (leader_mem hC₁_ne))).1; omega
    have hr_eq : F₁.length = k := by
      have h := congrArg List.length hF_split
      rw [List.length_append, List.length_singleton] at h; omega
    have hnat_dl : IsNaturallyOrdered F.dropLast := by rw [hdl_eq]; simpa [hj0] using hpref_nat
    have hv_eq : v = List.replicate (k + 1) 0 := by
      refine List.eq_replicate_iff.mpr ⟨by omega, fun β hβ ↦ ?_⟩
      rcases List.mem_iff_getElem.mp hβ with ⟨u, hu, rfl⟩
      by_cases huk : u < k
      · rw [hj0, Nat.sub_zero, hr_eq] at hv0
        have hu' : u < ((v.take k).take k).length := by simp; omega
        exact hv0 _ (by simpa [List.getElem_take] using List.getElem_mem hu')
      · have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [getLastD_eq_getLast 0 hv_ne, List.getLast_eq_getElem] at hvlast
        simpa [show u = v.length - 1 by omega] using hvlast
    have hA_eq : A = C₁.toFinset := by
      ext z; constructor
      · intro hzA
        have hz_Icc := Finset.mem_Icc.mp (hAsub hzA)
        have hz_flat : z ∈ F.flatten :=
          ((isOrderedChainForest_iff (s + 1) F).mp hF).2.symm.subset
            (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
        rw [hF_split, List.flatten_append, List.flatten_singleton, List.mem_append] at hz_flat
        refine List.mem_toFinset.mpr (hz_flat.resolve_left fun hzF₁ ↦ ?_)
        rcases List.mem_flatten.mp hzF₁ with ⟨B, hBF₁, hzB⟩
        have hB' : B ∈ nonDistPart F A := hBF₁
        rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hB'; exact hB'.2 z hzB hzA
      · intro hzC₁
        have hC₁' : C₁ ∈ distPart F A := by change C₁ ∈ F₂; rw [hF₂_eq]; exact List.mem_cons_self
        rw [distPart_def, List.mem_filter, decide_eq_true_eq] at hC₁'
        exact hC₁'.2 z (List.mem_toFinset.mp hzC₁)
    have hC₁_nd : C₁.Nodup := by
      have hnd := hF.nodup_flatten
      rw [hF_split, List.flatten_append, List.flatten_singleton, List.nodup_append] at hnd
      exact hnd.2.1
    have hwt_dl : forestWeight F.dropLast + (F.getLastD []).length = q + 1 := by
      rw [hj0, Nat.sub_zero, hr_eq] at hsum
      rw [show F₁.take k = F.dropLast by rw [← hr_eq, List.take_length, hdl_eq],
        List.drop_of_length_le (by omega), List.map_nil, List.sum_nil,
        show (v.take k).drop k = [] by simp,
        show v.drop k = [0] by rw [hv_eq, List.drop_replicate]; simp,
        List.sum_nil, List.sum_singleton, hA_eq, List.toFinset_card_of_nodup hC₁_nd, ← hlast_eq]
        at hsum
      simpa using hsum
    rw [mem_cfOnePhiImageSet_iff, mem_cfOneSet_iff, isCFOneForest_iff]
    exact ⟨⟨hF, hFlen, hgam, hpos, hldr1, hwt_dl, hnat_dl⟩, hv_eq, by rw [hlast_eq, hA_eq]⟩

/-- The Section 4 step `phiSignRevStep (q + 1)` preserves `IsInPhiOneImage` and stays outside
`cfOnePhiImageSet` whenever `IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x` and
`x ∉ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)`. -/
theorem phiSignRevStep_isInPhiOneImage {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x)
    (hxnot : x ∉ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) (phiSignRevStep (q + 1) x) ∧
      phiSignRevStep (q + 1) x ∉ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1) := by
  rcases (isInPhiOneImage_def _ _ _ _ _ _).mp hx with ⟨hx_img, h1last, hvlast, hpos⟩
  have hx_not_cf := not_mem_cfPhiImageSet_of_isInPhiOneImage hx
  set x' := phiSignRevStep (q + 1) x
  have hx'_img : IsInPhiImage (q + 1) (s + 1) (k + 1) l (m + 1) x' :=
    (phiSignRevStep_isInPhiImage hx_img hx_not_cf).1
  rcases (isInPhiImage_def _ _ _ _ _ _).mp hx_img with ⟨hF, -, -, hsplit, hF₂wt, -, hFlen, -, -⟩
  have hFne := ((isOrderedChainForest_iff (s + 1) x.1).mp hF).1
  have hFnd := hF.nodup_flatten
  set F₁ := nonDistPart x.1 x.2.2; set F₂ := distPart x.1 x.2.2
  have hF₂_ne : F₂ ≠ [] := fun hnil ↦ by
    change 1 ∈ F₂.getLastD [] at h1last; rw [hnil] at h1last; cases h1last
  have hx'_1 : x'.1 = x.1 := by
    dsimp only [x']; rw [phiSignRevStep_def]; dsimp only; split_ifs <;> rfl
  have hx'_21 : x'.2.1 = x.2.1 := by
    dsimp only [x']; rw [phiSignRevStep_def]; dsimp only; split_ifs <;> rfl
  have h1last' : 1 ∈ (distPart x'.1 x'.2.2).getLastD [] := by
    dsimp only [x']; rw [phiSignRevStep_def]; dsimp only
    split_ifs with hcond
    · obtain ⟨C₁, F₂', hF₂_eq⟩ := List.ne_nil_iff_exists_cons.mp hF₂_ne
      have hC₁_hd : F₂.headD [] = C₁ := by rw [hF₂_eq]; rfl
      rw [hC₁_hd]
      have hF_split' : x.1 = (F₁ ++ [C₁]) ++ F₂' := by
        rw [hsplit, hF₂_eq, List.append_assoc, List.singleton_append]
      have hnd_F : (F₁.flatten ++ (C₁ ++ F₂'.flatten)).Nodup := by
        rw [← List.flatten_cons, ← List.flatten_append, ← hF₂_eq, ← hsplit]; exact hFnd
      have hdisj : ∀ B ∈ F₁ ++ [C₁], ∀ z ∈ B, z ∉ x.2.2 \ C₁.toFinset := fun B hB z hz hzA' ↦ by
        rcases List.mem_append.mp hB with hB₁ | hBC
        · dsimp only [F₁] at hB₁; rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hB₁
          exact hB₁.2 z hz (Finset.sdiff_subset hzA')
        · rw [List.mem_singleton] at hBC; subst hBC
          exact (Finset.mem_sdiff.mp hzA').2 (List.mem_toFinset.mpr hz)
      have hF₂'_in : ∀ C ∈ F₂', ∀ z ∈ C, z ∈ x.2.2 \ C₁.toFinset := fun C hC z hz ↦ by
        have hC' : C ∈ distPart x.1 x.2.2 := by
          change C ∈ F₂; rw [hF₂_eq]; exact List.mem_cons_of_mem _ hC
        rw [distPart_def, List.mem_filter, decide_eq_true_eq] at hC'
        have hz_notC₁ : z ∉ C₁ := fun hzC₁ ↦ (List.nodup_append.mp
          (List.nodup_append.mp hnd_F).2.1).2.2 z hzC₁ z (List.mem_flatten.mpr ⟨C, hC, hz⟩) rfl
        exact Finset.mem_sdiff.mpr ⟨hC'.2 z hz, by simpa using hz_notC₁⟩
      have hd_eq := (nonDistPart_distPart_of_split
        (fun B hB ↦ hFne B (hF_split' ▸ hB)) hdisj hF₂'_in).2
      rw [← hF_split'] at hd_eq; rw [hd_eq]
      have hF₂'_ne : F₂' ≠ [] := fun hnil ↦ by
        have hdlen : F₂.length = 1 := by rw [hF₂_eq, hnil]; rfl
        have hj0 : phiImageJ (q + 1) x = 0 := by
          rcases hcond.2 with hj0 | hlt
          · exact hj0
          · have h2le : 2 ≤ m + 1 := ((hasLeaderAtPos_iff _ _ _ _).mp hpos).1
            have hmk : m + 1 ≤ k + 1 := ((hasLeaderAtPos_iff _ _ _ _).mp hpos).2.1
            have hF_len_eq : F₁.length + F₂.length = k + 1 := by
              rw [← List.length_append, ← hsplit, hFlen]
            have hF₁_ne : F₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hC₁_mem : C₁ ∈ x.1 :=
              hsplit ▸ List.mem_append_right _ (hF₂_eq ▸ List.mem_cons_self)
            have hC₁_ne := hFne C₁ hC₁_mem
            have h1C₁ : 1 ∈ C₁ := (show F₂.getLastD [] = C₁ by rw [hF₂_eq, hnil]; rfl) ▸ h1last
            have hldrC₁ : leader C₁ = 1 := by
              have hle := (blockWeight_eq_zero_iff_forall_le hC₁_ne).mp
                (hF₂wt C₁ (hF₂_eq ▸ List.mem_cons_self)) 1 h1C₁
              have hge := (Finset.mem_Icc.mp (hF.mem_Icc hC₁_mem (leader_mem hC₁_ne))).1; omega
            have hlastF₁_mem : F₁.getLastD [] ∈ F₁ :=
              getLastD_eq_getLast [] hF₁_ne ▸ List.getLast_mem hF₁_ne
            have hge1 : 1 ≤ leader (F₁.getLastD []) := (Finset.mem_Icc.mp
              (hF.mem_Icc (hsplit ▸ List.mem_append_left _ hlastF₁_mem)
                (leader_mem (hFne _ (hsplit ▸ List.mem_append_left _ hlastF₁_mem))))).1
            change leader (F₁.getLastD []) < leader (F₂.headD []) at hlt
            rw [hC₁_hd, hldrC₁] at hlt; omega
        exact hxnot ((mem_cfOnePhiImageSet_iff_of_isInPhiOneImage hx).mpr ⟨hdlen, hj0⟩)
      have hlast_eq : F₂'.getLastD [] = F₂.getLastD [] := by
        rw [getLastD_eq_getLast [] hF₂'_ne, getLastD_eq_getLast [] hF₂_ne]
        simp_rw [hF₂_eq]; exact (List.getLast_cons hF₂'_ne).symm
      exact hlast_eq ▸ h1last
    · have hj_le := (phiImageJ_spec_of_isInPhiImage_local hx_img).1
      change phiImageJ (q + 1) x ≤ F₁.length at hj_le
      have hF₁_ne : F₁ ≠ [] := fun hnil ↦
        hcond ⟨hF₂_ne, Or.inl (by rw [hnil, List.length_nil] at hj_le; omega)⟩
      set B_r := F₁.getLastD []
      have hF₁_eq : F₁ = F₁.dropLast ++ [B_r] := by
        rw [show B_r = F₁.getLast hF₁_ne from getLastD_eq_getLast [] hF₁_ne]
        exact (List.dropLast_append_getLast hF₁_ne).symm
      have hF_split' : x.1 = F₁.dropLast ++ (B_r :: F₂) := by
        conv_lhs => rw [hsplit, hF₁_eq, List.append_assoc, List.singleton_append]
      have hnd_F : (F₁.dropLast.flatten ++ (B_r ++ F₂.flatten)).Nodup := by
        rw [← List.flatten_cons, ← List.flatten_append, ← hF_split']; exact hFnd
      have hdisj : ∀ B ∈ F₁.dropLast, ∀ z ∈ B, z ∉ x.2.2 ∪ B_r.toFinset := fun B hB z hz hzU ↦ by
        rcases Finset.mem_union.mp hzU with hzA | hzB
        · have hB' : B ∈ nonDistPart x.1 x.2.2 := by
            change B ∈ F₁; rw [hF₁_eq]; exact List.mem_append_left _ hB
          rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hB'; exact hB'.2 z hz hzA
        · exact (List.nodup_append.mp hnd_F).2.2 z (List.mem_flatten.mpr ⟨B, hB, hz⟩) z
            (List.mem_append_left _ (List.mem_toFinset.mp hzB)) rfl
      have hF₂'_in : ∀ C ∈ B_r :: F₂, ∀ z ∈ C, z ∈ x.2.2 ∪ B_r.toFinset := fun C hC z hz ↦ by
        rcases List.mem_cons.mp hC with rfl | hCF₂
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
        · have hC' : C ∈ distPart x.1 x.2.2 := hCF₂
          rw [distPart_def, List.mem_filter, decide_eq_true_eq] at hC'
          exact Finset.mem_union_left _ (hC'.2 z hz)
      have hd_eq := (nonDistPart_distPart_of_split
        (fun B hB ↦ hFne B (hF_split' ▸ hB)) hdisj hF₂'_in).2
      rw [← hF_split'] at hd_eq
      rw [hd_eq, getLastD_eq_getLast [] (List.cons_ne_nil _ _), List.getLast_cons hF₂_ne,
        ← getLastD_eq_getLast [] hF₂_ne]
      exact h1last
  have hx'_one : IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) x' := by
    rw [isInPhiOneImage_def]; exact ⟨hx'_img, h1last', hx'_21 ▸ hvlast, hx'_1 ▸ hpos⟩
  refine ⟨hx'_one, fun hmem ↦ ?_⟩
  have hinv := phiSignRevStep_involutive hx_img hx_not_cf
  have hcf_spec := (mem_cfOnePhiImageSet_iff_of_isInPhiOneImage hx'_one).mp hmem
  have hx'_cf := mem_cfOnePhiImageSet_iff.mp hmem
  obtain ⟨C, hF₂'_eq⟩ := list_length_eq_one_exists hcf_spec.1
  have hx'_last : x'.1.getLastD [] = C := by
    have h1 : x'.1 = nonDistPart x'.1 x'.2.2 ++ [C] :=
      hF₂'_eq ▸ ((isInPhiImage_def _ _ _ _ _ _).mp hx'_img).2.2.2.1
    have hne' := List.append_ne_nil_of_right_ne_nil (nonDistPart x'.1 x'.2.2)
      (List.cons_ne_nil C [])
    conv_lhs => rw [h1]
    rw [getLastD_eq_getLast [] hne', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hstep_A : (phiSignRevStep (q + 1) x').2.2 = ∅ := by
    rw [phiSignRevStep_def]; dsimp only
    have hcond : distPart x'.1 x'.2.2 ≠ [] ∧ (phiImageJ (q + 1) x' = 0 ∨
        leader ((nonDistPart x'.1 x'.2.2).getLastD []) <
          leader ((distPart x'.1 x'.2.2).headD [])) :=
      ⟨hF₂'_eq ▸ List.cons_ne_nil _ _, Or.inl hcf_spec.2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]; dsimp only
    rw [hF₂'_eq, List.headD_cons, hx'_cf.2.2, hx'_last, Finset.sdiff_self]
  change (phiSignRevStep (q + 1) x').2.2 = ∅ at hstep_A; rw [hinv] at hstep_A
  change 1 ∈ (distPart x.1 x.2.2).getLastD [] at h1last
  rw [hstep_A, distPart_empty x.1 hFne] at h1last; cases h1last

private lemma signRevMap_one_parity {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1))
    (hx_not : phiMap (s + 1) y ∉ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    let y' := signRevMap (q + 1) (s + 1) y
    y' ∈ dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1) ∧
      phiSignRevStep (q + 1) (phiMap (s + 1) y) ∉
        cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1) ∧
      phiMap (s + 1) y' = phiSignRevStep (q + 1) (phiMap (s + 1) y) ∧
      (Odd (distinguishedBlockCount y.1 y.2.2) → Even (distinguishedBlockCount y'.1 y'.2.2)) ∧
      (Even (distinguishedBlockCount y.1 y.2.2) → Odd (distinguishedBlockCount y'.1 y'.2.2)) := by
  have hy_dcf := (Finset.mem_filter.mp
    (dcfRefinedSet_def _ _ _ _ _ ▸ (mem_dcfOneSet_iff.mp hy).1)).1
  have hx_in : IsInPhiOneImage (q + 1) (s + 1) (k + 1) l (m + 1) (phiMap (s + 1) y) :=
    mem_image_phiMap_dcfOneSet_iff.mp (Finset.mem_image_of_mem _ hy)
  have hx_not_cf := not_mem_cfPhiImageSet_of_isInPhiOneImage hx_in
  have ⟨hx'_in, hx'_not⟩ := phiSignRevStep_isInPhiOneImage hx_in hx_not
  have ⟨hy'_one, hy'_phi⟩ := phiInvMap_mem_and_phiMap_phiInvMap_one hx'_in
  have hy'_dcf := (Finset.mem_filter.mp
    (dcfRefinedSet_def _ _ _ _ _ ▸ (mem_dcfOneSet_iff.mp hy'_one).1)).1
  have hlen := phiSignRevStep_distPart_length ((isInPhiOneImage_def _ _ _ _ _ _).mp hx_in).1
    hx_not_cf
  dsimp only; rw [signRevMap_def]
  refine ⟨hy'_one, hx'_not, hy'_phi, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [← distinguishedBlockCount_phiMap_local hy'_dcf, hy'_phi, distinguishedBlockCount_def]
    rw [← distinguishedBlockCount_phiMap_local hy_dcf, distinguishedBlockCount_def] at hodd
    rcases hlen with h | h
    · rw [← h, Nat.odd_add_one] at hodd; exact Nat.not_odd_iff_even.mp hodd
    · rw [h, Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr hodd
  · rw [← distinguishedBlockCount_phiMap_local hy'_dcf, hy'_phi, distinguishedBlockCount_def]
    rw [← distinguishedBlockCount_phiMap_local hy_dcf, distinguishedBlockCount_def] at heven
    rcases hlen with h | h
    · rw [← h, Nat.even_add_one] at heven; exact Nat.not_even_iff_odd.mp heven
    · rw [h, Nat.odd_add_one]; exact Nat.not_odd_iff_even.mpr heven

private lemma not_mem_cfOnePhiImageSet_of_even {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1))
    (hy_even : Even (distinguishedBlockCount y.1 y.2.2)) :
    phiMap (s + 1) y ∉ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1) := by
  intro hmem
  have hy_dcf := (Finset.mem_filter.mp
    (dcfRefinedSet_def _ _ _ _ _ ▸ (mem_dcfOneSet_iff.mp hy).1)).1
  have hx_in := mem_image_phiMap_dcfOneSet_iff.mp (Finset.mem_image_of_mem _ hy)
  have hlen1 := (mem_cfOnePhiImageSet_iff_of_isInPhiOneImage hx_in).mp hmem |>.1
  rw [← distinguishedBlockCount_def, distinguishedBlockCount_phiMap_local hy_dcf] at hlen1
  rw [hlen1] at hy_even
  exact absurd hy_even (by decide)

/-- For `y ∈ negOneSet (q + 1) (s + 1) (k + 1) l (m + 1)`,
`signRevMap (q + 1) (s + 1) y ∈ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)`. -/
theorem signRevMap_mem_posOneSet {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ negOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    signRevMap (q + 1) (s + 1) y ∈ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1) := by
  rw [mem_negOneSet_iff] at hy
  have hp := signRevMap_one_parity hy.1 (not_mem_cfOnePhiImageSet_of_even hy.1 hy.2)
  rw [mem_posOneSet_iff]
  exact ⟨hp.1, hp.2.2.2.2 hy.2, by rw [hp.2.2.1]; exact hp.2.1⟩

/-- For `y ∈ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)`,
`signRevMap (q + 1) (s + 1) y ∈ negOneSet (q + 1) (s + 1) (k + 1) l (m + 1)`. -/
theorem signRevMap_mem_negOneSet {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    signRevMap (q + 1) (s + 1) y ∈ negOneSet (q + 1) (s + 1) (k + 1) l (m + 1) := by
  rw [mem_posOneSet_iff] at hy
  have hp := signRevMap_one_parity hy.1 hy.2.2
  rw [mem_negOneSet_iff]
  exact ⟨hp.1, hp.2.2.2.1 hy.2.1⟩

private lemma signRevMap_one_involutive {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1))
    (hx_not : phiMap (s + 1) y ∉ cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)) :
    signRevMap (q + 1) (s + 1) (signRevMap (q + 1) (s + 1) y) = y := by
  have hy_dcf := (Finset.mem_filter.mp
    (dcfRefinedSet_def _ _ _ _ _ ▸ (mem_dcfOneSet_iff.mp hy).1)).1
  have hx_in := mem_image_phiMap_dcfOneSet_iff.mp (Finset.mem_image_of_mem _ hy)
  have hx_not_cf := not_mem_cfPhiImageSet_of_isInPhiOneImage hx_in
  have ⟨hx'_in, _⟩ := phiSignRevStep_isInPhiOneImage hx_in hx_not
  have ⟨_, hy'_phi⟩ := phiInvMap_mem_and_phiMap_phiInvMap_one hx'_in
  rw [signRevMap_def, signRevMap_def, hy'_phi,
    phiSignRevStep_involutive ((isInPhiOneImage_def _ _ _ _ _ _).mp hx_in).1 hx_not_cf,
    phiInvMap_phiMap hy_dcf]

/-- Equinumerosity of `negOneSet` and `posOneSet`, realizing the Section 5 sign-reversing
bijection $f : \mathscr{N} \to \mathscr{P} \setminus \phi^{-1}(S)$. -/
theorem card_negOneSet_eq_posOneSet (q s k l m : ℕ) :
    (negOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).card =
      (posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).card := by
  refine Finset.card_bij (fun y _ ↦ signRevMap (q + 1) (s + 1) y)
    (fun y hy ↦ signRevMap_mem_posOneSet hy) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) fun z hz ↦ ?_
  · rw [mem_negOneSet_iff] at hy₁ hy₂
    rw [← signRevMap_one_involutive hy₁.1 (not_mem_cfOnePhiImageSet_of_even hy₁.1 hy₁.2), heq,
      signRevMap_one_involutive hy₂.1 (not_mem_cfOnePhiImageSet_of_even hy₂.1 hy₂.2)]
  · rw [mem_posOneSet_iff] at hz
    exact ⟨signRevMap (q + 1) (s + 1) z, signRevMap_mem_negOneSet (mem_posOneSet_iff.mpr hz),
      signRevMap_one_involutive hz.1 hz.2.2⟩

/-- **Theorem 5.11**: for integers `1 ≤ m ≤ k ≤ s`, `0 ≤ q`, and
`0 ≤ l ≤ s - 1`, the cardinality of `cfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)` equals the
alternating elementary-symmetric sum appearing in Observation 5.8. -/
theorem card_cfOneSet_eq {q s k l m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hks : k ≤ s)
    (hl : l ≤ s - 1) :
    ((cfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).card : ℤ) =
      ∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) := by
  let D := dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)
  let S_im := cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)
  let T := fun i : ℕ ↦ ((Finset.Icc 1 (s + 1)).powersetCard (i + 1)).filter (fun A ↦ 1 ∈ A)
  have hsum_step :
      (∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ)) =
      ∑ x ∈ D, (-1 : ℤ) ^ (distinguishedBlockCount x.1 x.2.2 - 1) := by
    have hcongr : ∀ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) =
        ∑ A ∈ T i, ∑ x ∈ D.filter (fun x ↦ x.2.2 = A),
          (-1 : ℤ) ^ (distinguishedBlockCount x.1 A - 1) := fun i hi ↦ by
      rw [show (s : ℤ) - 2 - l - i = (s : ℤ) - l - 2 - i by omega]
      exact dcfOneSet_signed_sum_eq hm hmk hks hl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hbi : (∑ i ∈ Finset.range (q + 1), ∑ A ∈ T i,
        ∑ x ∈ D.filter (fun x ↦ x.2.2 = A), (-1 : ℤ) ^ (distinguishedBlockCount x.1 A - 1)) =
        ∑ A ∈ (Finset.range (q + 1)).biUnion T, ∑ x ∈ D.filter (fun x ↦ x.2.2 = A),
          (-1 : ℤ) ^ (distinguishedBlockCount x.1 A - 1) :=
      (Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦ by
        rw [Finset.mem_filter, Finset.mem_powersetCard] at h1 h2; exact hij (by omega)).symm
    rw [Finset.sum_congr rfl hcongr, hbi, ← Finset.sum_fiberwise_of_maps_to
      (s := D) (t := (Finset.range (q + 1)).biUnion T) (g := fun x ↦ x.2.2)
      (f := fun x ↦ (-1 : ℤ) ^ (distinguishedBlockCount x.1 x.2.2 - 1)) fun x hx ↦ by
        rcases mem_dcfOneSet_iff.mp hx with ⟨hx_ref, h1A, -, -⟩
        rw [mem_dcfRefinedSet_iff] at hx_ref
        have hA_pos : 1 ≤ x.2.2.card := Finset.card_pos.mpr ⟨1, h1A⟩
        exact Finset.mem_biUnion.mpr ⟨x.2.2.card - 1, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨((isADistinguished_iff (s + 1) x.1 x.2.2).mp hx_ref.1).2.1, by omega⟩, h1A⟩⟩]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]
  rw [hsum_step]
  let S_pre := D.filter fun y ↦ phiMap (s + 1) y ∈ S_im
  have hS_pre_eq : S_pre.card = (cfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).card := by
    rw [← card_cfOnePhiImageSet (q + 1) (s + 1) (k + 1) l (m + 1)]
    have himg : S_pre.image (phiMap (s + 1)) = S_im := by
      ext x; simp only [S_pre, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hx⟩, heq⟩ ↦ heq ▸ hx, fun hx ↦ ?_⟩
      rcases Finset.mem_image.mp (mem_image_phiMap_dcfOneSet_iff.mpr
        (isInPhiOneImage_of_mem_cfOnePhiImageSet hx)) with ⟨y, hy, heq⟩
      exact ⟨y, ⟨hy, heq ▸ hx⟩, heq⟩
    change S_pre.card = S_im.card; rw [← himg]
    exact (Finset.card_image_of_injOn ((bijOn_phiMap_dcfOneSet _ _ _ _ _).injOn.mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
  have hd1 : Disjoint S_pre (posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦
      (mem_posOneSet_iff.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hd2 : Disjoint (S_pre ∪ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1))
      (negOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      rw [mem_negOneSet_iff] at h2
      exact (Finset.mem_union.mp h1).elim
        (fun hS ↦ not_mem_cfOnePhiImageSet_of_even h2.1 h2.2 (Finset.mem_filter.mp hS).2)
        (fun hP ↦ (Nat.not_odd_iff_even.mpr h2.2) (mem_posOneSet_iff.mp hP).2.1)
  have hunion : (S_pre ∪ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)) ∪
      negOneSet (q + 1) (s + 1) (k + 1) l (m + 1) = D := by
    ext y
    simp only [Finset.mem_union, S_pre, Finset.mem_filter, mem_posOneSet_iff, mem_negOneSet_iff]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hy ↦ ?_⟩
    rcases Nat.even_or_odd (distinguishedBlockCount y.1 y.2.2) with hev | hod
    · exact Or.inr ⟨hy, hev⟩
    · by_cases hmem : phiMap (s + 1) y ∈ S_im
      · exact Or.inl (Or.inl ⟨hy, hmem⟩)
      · exact Or.inl (Or.inr ⟨hy, hod, hmem⟩)
  have hS_sum : (∑ y ∈ S_pre, (-1 : ℤ) ^ (distinguishedBlockCount y.1 y.2.2 - 1)) =
      S_pre.card := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun y hy ↦ ?_,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases Finset.mem_filter.mp hy with ⟨hy_one, hmy⟩
    have hy_dcf := (Finset.mem_filter.mp
      (dcfRefinedSet_def _ _ _ _ _ ▸ (mem_dcfOneSet_iff.mp hy_one).1)).1
    have hlen1 := (mem_cfOnePhiImageSet_iff_of_isInPhiOneImage
      (mem_image_phiMap_dcfOneSet_iff.mp (Finset.mem_image_of_mem _ hy_one))).mp hmy |>.1
    rw [← distinguishedBlockCount_def, distinguishedBlockCount_phiMap_local hy_dcf] at hlen1
    rw [hlen1]; simp
  have hP_sum : (∑ y ∈ posOneSet (q + 1) (s + 1) (k + 1) l (m + 1),
      (-1 : ℤ) ^ (distinguishedBlockCount y.1 y.2.2 - 1)) =
      (posOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).card := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun y hy ↦ ?_,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases (mem_posOneSet_iff.mp hy).2.1 with ⟨c, hc⟩
    exact (show Even (distinguishedBlockCount y.1 y.2.2 - 1) from
      by rw [hc]; exact ⟨c, by omega⟩).neg_one_pow
  have hN_sum : (∑ y ∈ negOneSet (q + 1) (s + 1) (k + 1) l (m + 1),
      (-1 : ℤ) ^ (distinguishedBlockCount y.1 y.2.2 - 1)) =
      -((negOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) fun y hy ↦ ?_,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rcases mem_negOneSet_iff.mp hy with ⟨hy_one, hev⟩
    exact (Nat.odd_sub (dcfOneSet_distinguishedBlockCount_pos hy_one) |>.mpr
      (by simpa [Nat.not_odd_iff_even] using hev)).neg_one_pow
  rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1, hS_sum, hP_sum, hN_sum, hS_pre_eq,
    card_negOneSet_eq_posOneSet q s k l m]; omega

/-! ### 2. Positivity of `psiPoly` and `relaxExcessPoly` -/

private lemma coeff_psiPoly_eq_sum_elemSymRange {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n) (d : ℕ) :
    (psiPoly r s n).coeff d =
      if d + 1 ≤ s then
        ∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 (d + 1), ∑ c ∈ Finset.range (d + 1),
          ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
              eulerianMixedCoeff m (d + 1) c : ℕ) : ℝ) *
            ((if c ≤ s - r then
                ∑ i ∈ Finset.range (s - r - c + 1),
                  (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
                    elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
                    elemSymRange ((l : ℤ) - (((d + 1 : ℕ) : ℤ) - m))
                      ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
                    (Nat.choose (d + (s - r - c) - i) d : ℤ)
              else 0 : ℤ) : ℝ)
      else 0 := by
  rw [psiPoly_eq_sum_elemSymRange hr hrs hsn, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d + 1 ≤ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Finset.sum_eq_single (d + 1)
      (fun k hk hne ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hne)
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos d, hd⟩) hnot)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : d = d + 1 - 1) h)]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Nat.add_sub_cancel]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ s := (Finset.mem_Icc.mp hk).2
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : d + 1 ≤ s) hd

private lemma psiPoly_coeff_nonneg_of_sum_nonneg {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n)
    (hnonneg : ∀ (q k l m : ℕ), 1 ≤ m → m ≤ k → k ≤ s → l ≤ s - 1 →
      (0 : ℤ) ≤ ∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ))
    (d : ℕ) :
    0 ≤ (psiPoly r s n).coeff d := by
  rw [coeff_psiPoly_eq_sum_elemSymRange hr hrs hsn d]
  split_ifs with hd
  · refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun m hm ↦
      Finset.sum_nonneg fun c _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    split_ifs with hcsr
    · rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hm
      have h_int := hnonneg (s - r - c) (d + 1) l m hm.1 hm.2 hd (Nat.le_sub_one_of_lt hl)
      rw [Nat.add_sub_cancel] at h_int
      exact_mod_cast h_int
    · simp
  · exact le_rfl

private lemma coeff_psiPoly_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) (d : ℕ) :
    (psiPoly r s n).coeff d =
      if d + 1 ≤ s then
        ∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 (d + 1), ∑ c ∈ Finset.range (d + 1),
          ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
              eulerianMixedCoeff m (d + 1) c : ℕ) : ℝ) *
            (if c ≤ s - r then ((cfOneSet (s - r - c + 1) (s + 1) (d + 2) l (m + 1)).card : ℝ)
             else 0)
      else 0 := by
  rw [coeff_psiPoly_eq_sum_elemSymRange hr hrs hsn d]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hm
    split_ifs with hcsr
    · have hcf := card_cfOneSet_eq (q := s - r - c) (s := s) (k := d + 1) (l := l) (m := m)
        hm.1 hm.2 hd (Nat.le_sub_one_of_lt hl)
      simp only [Nat.add_sub_cancel] at hcf; rw [← hcf]; simp
    · simp
  · rfl

/-- Every coefficient of `psiPoly r s n` is nonnegative for `1 ≤ r ≤ s < n`. -/
theorem psiPoly_coeff_nonneg {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) (d : ℕ) :
    0 ≤ (psiPoly r s n).coeff d := by
  rw [coeff_psiPoly_eq hr hrs hsn d]
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
  · exact le_rfl

private lemma flatten_map_singleton_one (L : List ℕ) : (L.map fun x ↦ [x]).flatten = L := by
  induction L with | nil => rfl | cons x xs ih => simp [ih]

private lemma range'_append_one_local {a m n : ℕ} :
    List.range' a m ++ List.range' (a + m) n = List.range' a (m + n) := by
  rw [← List.range'_append]; simp only [Nat.one_mul]

private lemma range'_eq_cons_local {a n : ℕ} (hn : 1 ≤ n) :
    List.range' a n = a :: List.range' (a + 1) (n - 1) := by
  have h := range'_append_one_local (a := a) (m := 1) (n := n - 1)
  rw [show 1 + (n - 1) = n by omega, List.range'_succ] at h; simpa using h.symm

private lemma forestWeight_singleton_range' (a n : ℕ) :
    forestWeight ((List.range' a n).map fun x ↦ [x]) = 0 := by
  rw [forestWeight_def, List.sum_eq_zero_iff]; intro w hw
  rcases List.mem_map.mp hw with ⟨B, hB, rfl⟩
  rcases List.mem_map.mp hB with ⟨x, _, rfl⟩; rw [blockWeight_cons]; rfl

private lemma map_length_singleton_range' (a n : ℕ) :
    ((List.range' a n).map fun x ↦ [x]).map List.length = List.replicate n 1 := by
  simp [List.map_map, Function.comp_def, List.map_const']

private lemma map_leader_singleton_range' (a n : ℕ) :
    ((List.range' a n).map fun x ↦ [x]).map leader = List.range' a n := by
  simp [List.map_map, Function.comp_def]

private lemma blockWeight_range'_local (a n : ℕ) (hn : 1 ≤ n) :
    blockWeight (List.range' a n) = 0 := by
  rw [range'_eq_cons_local hn, blockWeight_cons, List.countP_eq_zero]
  intro x hx; rw [List.mem_range'] at hx; simp; omega

private lemma gamma_eq_sub_of_pref_lt_gt {F : List (List ℕ)} {l p : ℕ} (hp : p ≤ F.length)
    (hle : ∀ j, 1 ≤ j → j ≤ p → ((F.take j).map List.length).sum ≤ l)
    (hgt : ∀ j, p < j → j ≤ F.length → l < ((F.take j).map List.length).sum) :
    gamma F l = F.length - p := by
  rw [gamma_eq_card_filter_Icc]
  have hfilt : (Finset.Icc 1 F.length).filter
      (fun j ↦ l < ((F.take j).map List.length).sum) = Finset.Icc (p + 1) F.length := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hj1, hjF⟩, hjgt⟩ ↦ ⟨?_, hjF⟩, fun ⟨hjp, hjF⟩ ↦ ⟨⟨by omega, hjF⟩, hgt j hjp hjF⟩⟩
    by_contra hle_j; exact absurd hjgt (Nat.not_lt.mpr (hle j hj1 (by omega)))
  rw [hfilt, Nat.card_Icc]; omega

private lemma mem_cfOneSet_witness_one {q s k : ℕ} (hk : 1 ≤ k) (hqk : q + k ≤ s) :
    ∃ F, F ∈ cfOneSet (q + 1) (s + 1) (k + 1) (s - q - 1) 2 := by
  set P := (List.range' (q + 2) (k - 1)).map fun x ↦ [x]
  set M := List.range' (q + k + 1) (s + 1 - (q + k))
  set C₁ := List.range' 1 (q + 1)
  set F := P ++ [M] ++ [C₁]
  refine ⟨F, ?_⟩
  have hM_eq : M = (q + k + 1) :: List.range' (q + k + 2) (s - (q + k)) := by
    change List.range' (q + k + 1) (s + 1 - (q + k)) = _
    rw [range'_eq_cons_local (by omega), show s + 1 - (q + k) - 1 = s - (q + k) by omega]
  have hC₁_eq : C₁ = 1 :: List.range' 2 q := by
    change List.range' 1 (q + 1) = _; rw [range'_eq_cons_local (by omega)]; rfl
  have hF_len : F.length = k + 1 := by
    simp only [F, P, List.length_append, List.length_singleton, List.length_map,
      List.length_range']; omega
  have hBne : ∀ B ∈ F, B ≠ [] := fun B hB ↦ by
    simp only [F, P, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range'] at hB
    rcases hB with (⟨_, _, rfl⟩ | rfl) | rfl <;>
      simp [hM_eq ▸ List.cons_ne_nil _ _, hC₁_eq ▸ List.cons_ne_nil _ _]
  have hPM_flat : (P ++ [M]).flatten = List.range' (q + 2) (s - q) := by
    rw [List.flatten_append, List.flatten_singleton, flatten_map_singleton_one]
    have h1 := range'_append_one_local (a := q + 2) (m := k - 1) (n := s + 1 - (q + k))
    rwa [show q + 2 + (k - 1) = q + k + 1 by omega,
      show k - 1 + (s + 1 - (q + k)) = s - q by omega] at h1
  have hperm : F.flatten.Perm (List.range' 1 (s + 1)) := by
    have hflat : F.flatten = List.range' (q + 2) (s - q) ++ List.range' 1 (q + 1) := by
      rw [show F = (P ++ [M]) ++ [C₁] from rfl, List.flatten_append, List.flatten_singleton,
        hPM_flat]
    have hsplit := range'_append_one_local (a := 1) (m := q + 1) (n := s - q)
    rw [show 1 + (q + 1) = q + 2 by omega, show q + 1 + (s - q) = s + 1 by omega] at hsplit
    rw [hflat, ← hsplit]; exact List.perm_append_comm
  have hdl : F.dropLast = P ++ [M] := by
    rw [show F = (P ++ [M]) ++ [C₁] from rfl,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
  have hlast : F.getLastD [] = C₁ := by
    rw [getLastD_eq_getLast [] (List.ne_nil_of_length_pos (by omega))]; simp [F]
  have hnat : IsNaturallyOrdered F.dropLast := by
    rw [hdl, isNaturallyOrdered_iff, List.map_append, List.map_singleton,
      map_leader_singleton_range', show leader M = q + k + 1 by rw [hM_eq, leader_cons]]
    exact List.pairwise_append.mpr ⟨List.pairwise_lt_range', by simp, fun x hx y hy ↦ by
      rw [List.mem_range'] at hx; rw [List.mem_singleton] at hy; subst hy; omega⟩
  have hwt : forestWeight F.dropLast + (F.getLastD []).length = q + 1 := by
    rw [hdl, hlast, forestWeight_append, forestWeight_singleton_range', forestWeight_cons,
      forestWeight_nil, blockWeight_range'_local (q + k + 1) _ (by omega)]; simp [C₁]
  have hlen_PM : (P ++ [M]).length = k := by simp [P]; omega
  have htake_k : F.take k = P ++ [M] := by
    rw [show F = (P ++ [M]) ++ [C₁] from rfl,
      List.take_append_of_le_length hlen_PM.symm.le, ← hlen_PM, List.take_length]
  have hsum_k : ((F.take k).map List.length).sum = s - q := by
    rw [htake_k, ← List.length_flatten, hPM_flat, List.length_range']
  have hpos : HasLeaderAtPos F (k + 1) 2 (s - q - 1) := by
    rw [hasLeaderAtPos_iff, show k + 1 - 2 + 1 = k by omega, hsum_k]
    exact ⟨le_rfl, by omega, by omega⟩
  have hgam : gamma F (s - q - 1) = 2 := by
    rw [show (2 : ℕ) = F.length - (k - 1) by omega]
    refine gamma_eq_sub_of_pref_lt_gt (by omega) (fun j _ hj ↦ ?_) (fun j hj1 hj2 ↦ ?_)
    · have hlenP : P.length = k - 1 := by simp [P]
      rw [show F = P ++ ([M] ++ [C₁]) by simp [F, List.append_assoc],
        List.take_append_of_le_length (by omega), List.map_take, map_length_singleton_range',
        List.take_replicate, min_eq_left hj, List.sum_replicate, smul_eq_mul, mul_one]; omega
    · by_cases hjk : j = k
      · rw [hjk, hsum_k]; omega
      · rw [show j = F.length by omega, List.take_length, ← List.length_flatten, hperm.length_eq,
          List.length_range']; omega
  rw [mem_cfOneSet_iff, isCFOneForest_iff]
  exact ⟨(isOrderedChainForest_iff (s + 1) F).mpr ⟨hBne, hperm⟩, hF_len, hgam, hpos,
    by rw [hlast, hC₁_eq, leader_cons], hwt, hnat⟩

private lemma mem_cfOneSet_witness_zero {s k u : ℕ} (hk : 1 ≤ k) (huk : u < k - 1)
    (hks : k ≤ s) :
    ∃ F, F ∈ cfOneSet 1 (s + 1) (k + 1) (s - (k - u)) (k - u + 1) := by
  set m := k - u; set P := (List.range' 2 u).map fun x ↦ [x]
  set B := List.range' (u + 2) (s - k + 1)
  set Q := (List.range' (s - m + 3) (m - 1)).map fun x ↦ [x]
  set F := P ++ [B] ++ Q ++ [[1]]
  refine ⟨F, ?_⟩
  have hB_eq : B = (u + 2) :: List.range' (u + 3) (s - k) := by
    change List.range' (u + 2) (s - k + 1) = _; rw [range'_eq_cons_local (by omega)]; rfl
  have hF_len : F.length = k + 1 := by
    simp only [F, P, Q, List.length_append, List.length_singleton, List.length_map,
      List.length_range']; omega
  have hBne : ∀ C ∈ F, C ≠ [] := fun C hC ↦ by
    simp only [F, P, Q, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range'] at hC
    rcases hC with ((⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩) | rfl <;>
      simp [hB_eq ▸ List.cons_ne_nil _ _]
  have hPBQ_flat : (P ++ [B] ++ Q).flatten = List.range' 2 s := by
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton,
      flatten_map_singleton_one, flatten_map_singleton_one]
    have h1 := range'_append_one_local (a := 2) (m := u) (n := s - k + 1)
    rw [show 2 + u = u + 2 by omega] at h1; rw [h1]
    have h2 := range'_append_one_local (a := 2) (m := u + (s - k + 1)) (n := m - 1)
    rwa [show 2 + (u + (s - k + 1)) = s - m + 3 by omega,
      show u + (s - k + 1) + (m - 1) = s by omega] at h2
  have hperm : F.flatten.Perm (List.range' 1 (s + 1)) := by
    have hflat : F.flatten = List.range' 2 s ++ [1] := by
      rw [show F = (P ++ [B] ++ Q) ++ [[1]] from rfl, List.flatten_append,
        List.flatten_singleton, hPBQ_flat]
    rw [hflat, show List.range' 1 (s + 1) = 1 :: List.range' 2 s by
      rw [range'_eq_cons_local (Nat.succ_pos s)]; rfl]
    exact List.perm_append_singleton 1 (List.range' 2 s)
  have hdl : F.dropLast = P ++ [B] ++ Q := by
    rw [show F = (P ++ [B] ++ Q) ++ [[1]] from rfl,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
  have hlast : F.getLastD [] = [1] := by
    rw [getLastD_eq_getLast [] (List.ne_nil_of_length_pos (by omega))]; simp [F]
  have hnat : IsNaturallyOrdered F.dropLast := by
    rw [hdl, isNaturallyOrdered_iff, List.map_append, List.map_append, List.map_singleton,
      map_leader_singleton_range', map_leader_singleton_range',
      show leader B = u + 2 by rw [hB_eq, leader_cons]]
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_lt_range', by simp,
      fun x hx y hy ↦ by
        rw [List.mem_range'] at hx; rw [List.mem_singleton] at hy; subst hy; omega⟩,
      List.pairwise_lt_range', fun x hx y hy ↦ ?_⟩
    rw [List.mem_append, List.mem_range', List.mem_singleton] at hx
    rw [List.mem_range'] at hy; rcases hx with ⟨_, _, rfl⟩ | rfl <;> omega
  have hwt : forestWeight F.dropLast + (F.getLastD []).length = 1 := by
    rw [hdl, hlast, forestWeight_append, forestWeight_append, forestWeight_singleton_range',
      forestWeight_cons, forestWeight_nil, blockWeight_range'_local (u + 2) _ (by omega),
      forestWeight_singleton_range']; simp
  have hlenPB : (P ++ [B]).length = u + 1 := by simp [P]
  have htake_u1 : F.take (u + 1) = P ++ [B] := by
    rw [show F = (P ++ [B]) ++ (Q ++ [[1]]) by simp [F, List.append_assoc],
      List.take_append_of_le_length hlenPB.symm.le, ← hlenPB, List.take_length]
  have hsum_u1 : ((F.take (u + 1)).map List.length).sum = s - m + 1 := by
    rw [htake_u1, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      map_length_singleton_range', List.sum_replicate, smul_eq_mul, mul_one]
    change u + (List.range' (u + 2) (s - k + 1)).length = s - m + 1
    rw [List.length_range']; omega
  have hpos : HasLeaderAtPos F (k + 1) (m + 1) (s - m) := by
    rw [hasLeaderAtPos_iff, show k + 1 - (m + 1) + 1 = u + 1 by omega, hsum_u1]
    exact ⟨by omega, by omega, by omega⟩
  have hgam : gamma F (s - m) = m + 1 := by
    rw [show m + 1 = F.length - u by omega]
    refine gamma_eq_sub_of_pref_lt_gt (by omega) (fun j _ hj ↦ ?_) (fun j hj1 _ ↦ ?_)
    · have hlenP : P.length = u := by simp [P]
      rw [show F = P ++ ([B] ++ Q ++ [[1]]) by simp [F, List.append_assoc],
        List.take_append_of_le_length (by omega), List.map_take, map_length_singleton_range',
        List.take_replicate, min_eq_left hj, List.sum_replicate, smul_eq_mul, mul_one]; omega
    · rw [show F = (P ++ [B]) ++ (Q ++ [[1]]) by simp [F, List.append_assoc],
        List.take_append, hlenPB, List.take_of_length_le (by omega),
        List.map_append, List.sum_append, ← htake_u1, hsum_u1]; omega
  rw [mem_cfOneSet_iff, isCFOneForest_iff]
  exact ⟨(isOrderedChainForest_iff (s + 1) F).mpr ⟨hBne, hperm⟩, hF_len, hgam, hpos,
    by rw [hlast, leader_cons], hwt, hnat⟩

/-- Every coefficient of degree `d ≤ s - 1` in `psiPoly r s n` is strictly positive when
`1 ≤ r ≤ s < n`. -/
theorem psiPoly_coeff_pos {r s n d : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (hd : d ≤ s - 1) :
    0 < (psiPoly r s n).coeff d := by
  have hds : d + 1 ≤ s := by omega
  rw [coeff_psiPoly_eq hr hrs hsn d, ite_eq_left_iff.mpr (fun h ↦ absurd hds h)]
  set k := d + 1; have hk : 1 ≤ k := Nat.succ_pos d
  let term (l m c : ℕ) : ℝ :=
    ((((n - 2 - l).factorial / (s - 1 - l).factorial) * eulerianMixedCoeff m k c : ℕ) : ℝ) *
      (if c ≤ s - r then ((cfOneSet (s - r - c + 1) (s + 1) (k + 1) l (m + 1)).card : ℝ) else 0)
  change 0 < ∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k, term l m c
  have hterm_nn : ∀ l m c, 0 ≤ term l m c := fun _ _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
  have hterm_pos : ∀ {l m c : ℕ}, l ∈ Finset.range s → m ∈ Finset.Icc 1 k →
      c ∈ Finset.range k → c ≤ s - r →
      (∃ F, F ∈ cfOneSet (s - r - c + 1) (s + 1) (k + 1) l (m + 1)) →
      1 ≤ eulerianMixedCoeff m k c →
      0 < ∑ l' ∈ Finset.range s, ∑ m' ∈ Finset.Icc 1 k, ∑ c' ∈ Finset.range k, term l' m' c' := by
    intro l m c hl hm hc hcsr ⟨F, hF⟩ heul
    have hl_lt := Finset.mem_range.mp hl
    have hdiv_pos : 0 < (n - 2 - l).factorial / (s - 1 - l).factorial := Nat.div_pos
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_dvd_factorial (by omega)))
      (Nat.factorial_pos _)
    have hpos_single : 0 < term l m c := by
      dsimp only [term]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcsr h)]
      exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hdiv_pos heul))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨F, hF⟩))
    have h1 := Finset.single_le_sum (fun c' _ ↦ hterm_nn l m c') hc
    have h2 := Finset.single_le_sum (f := fun m' ↦ ∑ c' ∈ Finset.range k, term l m' c')
      (fun m' _ ↦ Finset.sum_nonneg fun c' _ ↦ hterm_nn l m' c') hm
    have h3 := Finset.single_le_sum
      (f := fun l' ↦ ∑ m' ∈ Finset.Icc 1 k, ∑ c' ∈ Finset.range k, term l' m' c')
      (fun l' _ ↦ Finset.sum_nonneg fun m' _ ↦ Finset.sum_nonneg fun c' _ ↦ hterm_nn l' m' c') hl
    exact lt_of_lt_of_le hpos_single (h1.trans (h2.trans h3))
  by_cases hcase : k - 1 ≤ s - r
  · set q := s - r - (k - 1)
    exact hterm_pos (l := s - q - 1) (m := 1) (c := k - 1)
      (Finset.mem_range.mpr (by omega)) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
      (Finset.mem_range.mpr (by omega)) hcase (mem_cfOneSet_witness_one hk (by omega))
      (by simpa [k] using one_le_eulerianMixedCoeff_sub (m := 1) (k := k) le_rfl hk)
  · have hlt : s - r < k - 1 := Nat.lt_of_not_ge hcase
    have hw : ∃ F, F ∈ cfOneSet (s - r - (s - r) + 1) (s + 1) (k + 1)
        (s - (k - (s - r))) (k - (s - r) + 1) := by
      simpa [Nat.sub_self] using
        mem_cfOneSet_witness_zero (s := s) (k := k) (u := s - r) hk hlt hds
    exact hterm_pos (l := s - (k - (s - r))) (m := k - (s - r)) (c := s - r)
      (Finset.mem_range.mpr (by omega)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_range.mpr (by omega)) le_rfl hw
      (by simpa [show k - (k - (s - r)) = s - r by omega] using
        one_le_eulerianMixedCoeff_sub (m := k - (s - r)) (k := k) (by omega) (by omega))

/-- For `1 ≤ r ≤ s < n`, `psiPoly r s n` has `natDegree` equal to `s - 1`. -/
theorem psiPoly_natDegree_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (psiPoly r s n).natDegree = s - 1 :=
  le_antisymm (psiPoly_natDegree_le r s n)
    (Polynomial.le_natDegree_of_ne_zero (psiPoly_coeff_pos hr hrs hsn le_rfl).ne')

private lemma poly_mul_pos_coeffs_local {p q : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hpdeg : p.natDegree = d₁) (hqdeg : q.natDegree = d₂)
    (hp : ∀ k ≤ d₁, 0 < p.coeff k) (hq : ∀ k ≤ d₂, 0 < q.coeff k) :
    (p * q).natDegree = d₁ + d₂ ∧ ∀ k ≤ d₁ + d₂, 0 < (p * q).coeff k := by
  have hp0 : p ≠ 0 := fun h0 ↦ by have := hp 0 (Nat.zero_le d₁); simp [h0] at this
  have hq0 : q ≠ 0 := fun h0 ↦ by have := hq 0 (Nat.zero_le d₂); simp [h0] at this
  refine ⟨by rw [Polynomial.natDegree_mul hp0 hq0, hpdeg, hqdeg], fun k hk ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  have hnonneg : ∀ x ∈ Finset.antidiagonal k, 0 ≤ p.coeff x.1 * q.coeff x.2 := fun x _ ↦
    mul_nonneg (if h : x.1 ≤ d₁ then (hp x.1 h).le
        else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
      (if h : x.2 ≤ d₂ then (hq x.2 h).le
        else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
  exact lt_of_lt_of_le
    (mul_pos (hp (min k d₁) (min_le_right k d₁)) (hq (k - min k d₁) (by omega)))
    (Finset.single_le_sum hnonneg (a := (min k d₁, k - min k d₁))
      (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (min_le_left k d₁))))

private lemma poly_mul_coeff_nonneg {p q : Polynomial ℝ}
    (hp : ∀ d, 0 ≤ p.coeff d) (hq : ∀ d, 0 ≤ q.coeff d) (d : ℕ) : 0 ≤ (p * q).coeff d := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hp _) (hq _)

private lemma relaxExcessPoly_eq_X_mul {r s n : ℕ} (hsn : s < n) :
    let a := n - s - 1
    relaxExcessPoly r s n = Polynomial.X * (Polynomial.C ((((n - 1).factorial : ℕ) : ℝ)⁻¹) *
      Ring.choose (Polynomial.X + Polynomial.C (a : ℝ)) a * psiPoly r s n) := by
  intro a; have hns : n - s = a + 1 := by omega
  have harg : Polynomial.X - (1 : Polynomial ℝ) + Polynomial.C ((n - s : ℕ) : ℝ) =
      Polynomial.X + Polynomial.C (a : ℝ) := by
    rw [hns, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]; ring
  have hpref : Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) =
      Polynomial.C ((((n - 1).factorial : ℕ) : ℝ)⁻¹) * ((a + 1 : ℕ) : Polynomial ℝ) := by
    rw [hns, div_eq_mul_inv, mul_comm, Polynomial.C_mul, Polynomial.C_eq_natCast]
  have habs := mul_ringChoose_succ (Polynomial.X + Polynomial.C (a : ℝ)) a
  rw [show (Polynomial.X + Polynomial.C (a : ℝ)) - (a : Polynomial ℝ) = Polynomial.X by
    rw [Polynomial.C_eq_natCast, add_sub_cancel_right]] at habs
  rw [relaxExcessPoly_def, harg, hpref, hns, mul_assoc (Polynomial.C _), habs]; ring

private lemma relaxExcessPoly_coeff_nonneg_of_psiPoly_nonneg {r s n : ℕ} (hsn : s < n)
    (hpsi : ∀ d, 0 ≤ (psiPoly r s n).coeff d) (d : ℕ) : 0 ≤ (relaxExcessPoly r s n).coeff d := by
  rw [relaxExcessPoly_eq_X_mul hsn]
  refine poly_mul_coeff_nonneg (fun k ↦ ?_) (poly_mul_coeff_nonneg (poly_mul_coeff_nonneg
    (fun k ↦ by rw [Polynomial.coeff_C]; split_ifs <;> positivity)
    (fun k ↦ by
      rcases le_or_gt k (n - s - 1) with hk | hk
      · exact ((ringChoose_X_add_natCast_pos_coeffs (n - s - 1)).2 k hk).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((ringChoose_X_add_natCast_pos_coeffs (n - s - 1)).1.symm ▸ hk)])) hpsi) d
  rw [Polynomial.coeff_X]; split_ifs <;> norm_num

/-- Every coefficient of `relaxExcessPoly r s n` is nonnegative for `1 ≤ r ≤ s < n`. -/
theorem relaxExcessPoly_coeff_nonneg {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (d : ℕ) : 0 ≤ (relaxExcessPoly r s n).coeff d :=
  relaxExcessPoly_coeff_nonneg_of_psiPoly_nonneg hsn (psiPoly_coeff_nonneg hr hrs hsn) d

/-- The constant coefficient of `relaxExcessPoly r s n` vanishes whenever `s < n`. -/
theorem relaxExcessPoly_coeff_zero {r s n : ℕ} (hsn : s < n) :
    (relaxExcessPoly r s n).coeff 0 = 0 := by
  rw [relaxExcessPoly_eq_X_mul hsn, mul_comm, Polynomial.coeff_mul_X_zero]

/-- For `1 ≤ r ≤ s < n`, every coefficient of `relaxExcessPoly r s n` in degree `1 ≤ d ≤ n - 1`
is strictly positive. -/
theorem relaxExcessPoly_coeff_pos {r s n d : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) : 0 < (relaxExcessPoly r s n).coeff d := by
  set a := n - s - 1
  set Q := Polynomial.C ((((n - 1).factorial : ℕ) : ℝ)⁻¹) *
    Ring.choose (Polynomial.X + Polynomial.C (a : ℝ)) a * psiPoly r s n
  have h1 := ringChoose_X_add_natCast_pos_coeffs a
  have hc_pos : (0 : ℝ) < (((n - 1).factorial : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hQ := poly_mul_pos_coeffs_local
    (by rw [Polynomial.natDegree_C_mul hc_pos.ne', h1.1]) (psiPoly_natDegree_eq hr hrs hsn)
    (fun k hk ↦ by rw [Polynomial.coeff_C_mul]; exact mul_pos hc_pos (h1.2 k hk))
    (fun k hk ↦ psiPoly_coeff_pos hr hrs hsn hk)
  change Q.natDegree = a + (s - 1) ∧ ∀ k ≤ a + (s - 1), 0 < Q.coeff k at hQ
  rw [relaxExcessPoly_eq_X_mul hsn]; change (Polynomial.X * Q).coeff d > 0
  rw [← Nat.sub_add_cancel hd1, mul_comm, Polynomial.coeff_mul_X]; exact hQ.2 (d - 1) (by omega)

/-- For `1 ≤ r ≤ s < n`, `relaxExcessPoly r s n` has `natDegree = n - 1`. -/
theorem relaxExcessPoly_natDegree_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (relaxExcessPoly r s n).natDegree = n - 1 :=
  le_antisymm (relaxExcessPoly_natDegree_le (hr.trans hrs) hsn)
    (Polynomial.le_natDegree_of_ne_zero
      (relaxExcessPoly_coeff_pos hr hrs hsn (by omega) le_rfl).ne')

/-! ### 3. Uniform Ehrhart, Observation 5.8, Theorem 1.4 / 5.2, Corollary 5.9, Remark 5.6 -/

private lemma coeff_nonneg_of_isEhrhartPositive {α : Type*} {M : Matroid α} {p : Polynomial ℝ}
    (hpos : M.IsEhrhartPositive) (hp : M.IsEhrhartPoly p) (d : ℕ) : 0 ≤ p.coeff d := by
  obtain ⟨q, hq, hdeg, hqpos⟩ := hpos; obtain rfl := hp.unique hq
  rcases le_or_gt d M.basePolytopeDim with hd | hd
  · exact (hqpos d hd).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hd)]

/-- Every canonical uniform matroid `Matroid.unif r n` admits an Ehrhart polynomial `q` of degree
`(Matroid.unif r n).basePolytopeDim` with nonnegative coefficients everywhere and strictly
positive coefficients in degrees `0, ..., (Matroid.unif r n).basePolytopeDim`. -/
theorem isEhrhartPoly_unif (r n : ℕ) :
    ∃ q : Polynomial ℝ, (Matroid.unif r n).IsEhrhartPoly q ∧
      (∀ d, 0 ≤ q.coeff d) ∧ q.natDegree = (Matroid.unif r n).basePolytopeDim ∧
      ∀ d ≤ (Matroid.unif r n).basePolytopeDim, 0 < q.coeff d := by
  obtain ⟨q, hq, hdeg, hpos⟩ := unif_isEhrhartPositive r n
  exact ⟨q, hq, coeff_nonneg_of_isEhrhartPositive (unif_isEhrhartPositive r n) hq, hdeg, hpos⟩

private lemma paving_chain_aux {r n : ℕ}
    (hpsi : ∀ s, r ≤ s → s < n → 1 ≤ r → ∀ d, 0 ≤ (relaxExcessPoly r s n).coeff d)
    {N : Matroid (Fin n)} (hNE : N.E = Set.univ) (hNrk : N.rank = r)
    (hchain : Relation.ReflTransGen
      (fun N₁ N₂ : Matroid (Fin n) ↦
        ∃ H, N₁.IsStressedHyperplane H ∧ N₁.rank ≤ H.ncard ∧ N₂ = N₁.relaxSet H)
      N (Matroid.unif r n)) :
    ∃ p q : Polynomial ℝ, N.IsEhrhartPoly p ∧ (Matroid.unif r n).IsEhrhartPoly q ∧
      ∀ d, p.coeff d ≤ q.coeff d := by
  revert hNE hNrk
  refine Relation.ReflTransGen.head_induction_on hchain ?_ ?_
  · intro _ _; obtain ⟨q, hq, _, _, _⟩ := isEhrhartPoly_unif r n
    exact ⟨q, q, hq, hq, fun _ ↦ le_rfl⟩
  · rintro N₁ N₂ ⟨H, hH, hHcard, rfl⟩ _ ih hN₁E hN₁rk
    obtain ⟨p₂, q, hp₂, hq, hle⟩ := ih (by rw [Matroid.relaxSet_ground, hN₁E])
      (by rw [hH.relaxSet_rank, hN₁rk])
    have hrkH := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
    have hsn : H.ncard < n := by
      have hlt := Set.ncard_lt_ncard (hN₁E ▸ hH.ssubset_ground) (Set.toFinite Set.univ)
      rwa [Set.ncard_univ, Nat.card_fin] at hlt
    have hrs : r ≤ H.ncard := hN₁rk ▸ hHcard
    refine ⟨p₂ - relaxExcessPoly r H.ncard n, q, ?_, hq, fun d ↦ ?_⟩
    · rw [Matroid.isEhrhartPoly_iff] at hp₂ ⊢
      intro t; rw [Polynomial.eval_sub, hp₂ t, relaxSet_ehrhartCount_eq hN₁E hN₁rk hH rfl hrs t]
      ring
    · rw [Polynomial.coeff_sub]; linarith [hle d, hpsi H.ncard hrs hsn (by omega) d]

/-- **Observation 5.8**: if the alternating elementary-symmetric expression of
Theorem 5.11 is nonnegative for all `1 ≤ m ≤ k ≤ s`, `q ≥ 0`, and `0 ≤ l ≤ s - 1`, then every
paving matroid `M` on `Fin n` has Ehrhart polynomial bounded coefficient-wise above by the Ehrhart
polynomial of `Matroid.unif M.rank n`. -/
theorem paving_coeff_le_unif_of_nonneg {r n : ℕ}
    (hnonneg : ∀ (q s k l m : ℕ), 1 ≤ m → m ≤ k → k ≤ s → l ≤ s - 1 →
      (0 : ℤ) ≤ ∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ))
    {M : Matroid (Fin n)} (hE : M.E = Set.univ) (hrk : M.rank = r) (hP : M.IsPaving) :
    ∃ p q : Polynomial ℝ, M.IsEhrhartPoly p ∧ (Matroid.unif r n).IsEhrhartPoly q ∧
      ∀ d, p.coeff d ≤ q.coeff d := by
  have hchain := hP.exists_relaxSet_chain_eq_unifOn
  rw [hE, hrk, ← Matroid.unif_def r n] at hchain
  exact paving_chain_aux (fun s hrs hsn hr1 d ↦
    relaxExcessPoly_coeff_nonneg_of_psiPoly_nonneg hsn
      (psiPoly_coeff_nonneg_of_sum_nonneg hr1 hrs hsn fun q k l m ↦ hnonneg q s k l m) d)
    hE hrk hchain

/-- **Theorems 1.4 and 5.2** (`\label{thm:UpperBound}`, existence + coefficient-wise bound): every
paving matroid `M : Matroid (Fin n)` of rank `r` with ground set `Set.univ` admits an Ehrhart
polynomial `p`, `Matroid.unif r n` admits an Ehrhart polynomial `q`, and `p.coeff d ≤ q.coeff d`
for every `d : ℕ`. -/
theorem paving_isEhrhartPoly_and_coeff_le {r n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (hrk : M.rank = r) (hP : M.IsPaving) :
    ∃ p q : Polynomial ℝ, M.IsEhrhartPoly p ∧ (Matroid.unif r n).IsEhrhartPoly q ∧
      ∀ d, p.coeff d ≤ q.coeff d := by
  have hchain := hP.exists_relaxSet_chain_eq_unifOn
  rw [hE, hrk, ← Matroid.unif_def r n] at hchain
  exact paving_chain_aux
    (fun s hrs hsn hr1 d ↦ relaxExcessPoly_coeff_nonneg hr1 hrs hsn d) hE hrk hchain

/-- **Theorems 1.4 and 5.2** (`\label{thm:UpperBound}`, `Fin n` version with explicit `p`, `q`):
for any paving matroid `M : Matroid (Fin n)` with `M.E = Set.univ`, `M.rank = r`, and Ehrhart
polynomials `p` of `M` and `q` of `Matroid.unif r n`, `p.coeff d ≤ q.coeff d` for all `d`. -/
theorem paving_coeff_le_unif_fin {r n : ℕ} {M : Matroid (Fin n)} {p q : Polynomial ℝ}
    (hE : M.E = Set.univ) (hrk : M.rank = r) (hP : M.IsPaving)
    (hp : M.IsEhrhartPoly p) (hq : (Matroid.unif r n).IsEhrhartPoly q) (d : ℕ) :
    p.coeff d ≤ q.coeff d := by
  obtain ⟨p', q', hp', hq', hle⟩ := paving_isEhrhartPoly_and_coeff_le hE hrk hP
  rw [hp.unique hp', hq.unique hq']; exact hle d

private lemma isoFinMatroid {α : Type*} [Finite α] (M : Matroid α) :
    ∃ N : Matroid (Fin M.E.ncard), N.E = Set.univ ∧ Nonempty (M.Iso N) := by
  classical
  let _ : Fintype M.E := (Set.toFinite M.E).fintype
  let eFin : M.E ≃ Fin M.E.ncard := Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let N : Matroid (Fin M.E.ncard) := (M.restrictSubtype M.E).mapEquiv eFin
  have hNE : N.E = Set.univ := by simp [N, Matroid.mapEquiv_ground_eq]
  let f : M.E ≃ N.E :=
    { toFun := fun x ↦ ⟨eFin x, hNE ▸ Set.mem_univ _⟩
      invFun := fun y ↦ eFin.symm y.1
      left_inv := fun x ↦ eFin.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eFin.apply_symm_apply y.1) }
  refine ⟨N, hNE, ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩⟩
  have himg : ((↑) '' (f '' I) : Set (Fin M.E.ncard)) = eFin '' I := by
    ext j; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  rw [himg, show N = (M.restrictSubtype M.E).mapEquiv eFin from rfl,
    Matroid.mapEquiv_indep_iff, Equiv.symm_image_image, Matroid.restrictSubtype_indep_iff]

/-- **Theorems 1.4 and 5.2** (`\label{thm:UpperBound}`, arbitrary finite ambient type): for any
paving matroid `M : Matroid α` on `[Finite α]` with `M.E.ncard = n`, `M.rank = r`, and Ehrhart
polynomials `p` of `M` and `q` of `Matroid.unif r n`, `p.coeff d ≤ q.coeff d` for all `d`. -/
theorem paving_coeff_le_unif {α : Type*} [Finite α] {M : Matroid α} {r n : ℕ}
    {p q : Polynomial ℝ} (hP : M.IsPaving) (hn : M.E.ncard = n) (hrk : M.rank = r)
    (hp : M.IsEhrhartPoly p) (hq : (Matroid.unif r n).IsEhrhartPoly q) (d : ℕ) :
    p.coeff d ≤ q.coeff d := by
  subst hn
  obtain ⟨N, hNE, ⟨e⟩⟩ := isoFinMatroid M
  have hNp : N.IsEhrhartPoly p := by
    rw [Matroid.isEhrhartPoly_iff] at hp ⊢; intro t; rw [← e.ehrhartCount_eq t, hp t]
  exact paving_coeff_le_unif_fin hNE (e.rank_eq.symm.trans hrk) (hP.iso e) hNp hq d

/-- Connection to `Matroid.FerroniEhrhartUpperBoundConjecture`: every paving matroid `M` on
`Fin n` (`M.E = Set.univ`, `M.rank = r`) satisfies the coefficient-wise upper bound against
`Matroid.unif r n`. -/
theorem paving_ferroniEhrhartUpperBound :
    ∀ (r n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ → M.IsPaving → M.rank = r →
      ∃ (p q : Polynomial ℝ), M.IsEhrhartPoly p ∧ (Matroid.unif r n).IsEhrhartPoly q ∧
        ∀ d ≤ n - 1, p.coeff d ≤ q.coeff d := by
  intro r n M hE hP hrk
  obtain ⟨p, q, hp, hq, hle⟩ := paving_isEhrhartPoly_and_coeff_le hE hrk hP
  exact ⟨p, q, hp, hq, fun d _ ↦ hle d⟩

/-- **Corollary 5.9** (`\label{relaxation cor}`, `Fin n` core): if `M : Matroid (Fin n)` with
`M.E = Set.univ` is Ehrhart positive and `H` is a stressed hyperplane with `M.rank ≤ H.ncard`,
then `M.relaxSet H` is Ehrhart positive. -/
theorem relaxSet_isEhrhartPositive_fin {n : ℕ} {M : Matroid (Fin n)} {H : Set (Fin n)}
    (hE : M.E = Set.univ) (hH : M.IsStressedHyperplane H) (hrs : M.rank ≤ H.ncard)
    (hpos : M.IsEhrhartPositive) : (M.relaxSet H).IsEhrhartPositive := by
  have hrkH := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  have hsn : H.ncard < n := by
    have hlt := Set.ncard_lt_ncard (hE ▸ hH.ssubset_ground) (Set.toFinite Set.univ)
    rwa [Set.ncard_univ, Nat.card_fin] at hlt
  obtain ⟨p, hp, hpdeg, hppos⟩ := hpos
  have hpnonneg := coeff_nonneg_of_isEhrhartPositive ⟨p, hp, hpdeg, hppos⟩ hp
  have _ : (M.relaxSet H).Connected := hH.relaxSet_connected hrs
  have hdim_rel : (M.relaxSet H).basePolytopeDim = n - 1 := by
    rw [Matroid.basePolytopeDim_eq_card_sub_one_of_connected, Matroid.relaxSet_ground, hE,
      Set.ncard_univ, Nat.card_fin]
  have hdim_le : M.basePolytopeDim ≤ n - 1 := by
    rw [← hdim_rel, Matroid.basePolytopeDim_def, Matroid.basePolytopeDim_def]
    exact Submodule.finrank_mono (vectorSpan_mono ℝ
      (convexHull_mono (Set.image_mono fun _ hB ↦ hH.canRelaxSet.isBase_relaxSet_of_isBase hB)))
  have hpos_all : ∀ k ≤ n - 1, 0 < (p + relaxExcessPoly M.rank H.ncard n).coeff k := fun k hk ↦ by
    rw [Polynomial.coeff_add]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [relaxExcessPoly_coeff_zero hsn, add_zero]; exact hppos 0 (Nat.zero_le _)
    · exact add_pos_of_nonneg_of_pos (hpnonneg k)
        (relaxExcessPoly_coeff_pos (by omega) hrs hsn (Nat.pos_of_ne_zero hk0) hk)
  have hdeg_eq : (p + relaxExcessPoly M.rank H.ncard n).natDegree = n - 1 :=
    le_antisymm ((Polynomial.natDegree_add_le _ _).trans
        (max_le (hpdeg ▸ hdim_le)
          (relaxExcessPoly_natDegree_le ((by omega : 1 ≤ M.rank).trans hrs) hsn)))
      (Polynomial.le_natDegree_of_ne_zero (hpos_all (n - 1) le_rfl).ne')
  exact ⟨p + relaxExcessPoly M.rank H.ncard n, isEhrhartPoly_relaxSet hE rfl hH rfl hrs hp,
    by rw [hdeg_eq, hdim_rel], by rwa [hdim_rel]⟩

/-- **Corollary 5.9**: for any finite ambient type `α`, matroid
`M : Matroid α`, and stressed hyperplane `H` with `M.rank ≤ H.ncard`, if `M` is Ehrhart
positive then `M.relaxSet H` is also Ehrhart positive. -/
theorem relaxSet_isEhrhartPositive {α : Type*} [Finite α] {M : Matroid α} {H : Set α}
    (hH : M.IsStressedHyperplane H) (hrs : M.rank ≤ H.ncard) (hpos : M.IsEhrhartPositive) :
    (M.relaxSet H).IsEhrhartPositive := by
  obtain ⟨N, hNE, ⟨e⟩⟩ := isoFinMatroid M
  have hH_sub := hH.subset_ground
  have hH_N : N.IsStressedHyperplane (e.image H) := by
    rw [Matroid.isStressedHyperplane_iff]
    refine ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨(e.isFlat_image_iff hH_sub).mpr
      hH.isHyperplane.isFlat, ?_⟩, fun C' hC' _ hC'card ↦ ?_⟩
    · rw [e.rk_image hH_sub, ← e.rank_eq,
        (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2]
    · have hC'E : C' ⊆ N.E := hC'.trans (e.image_subset_ground H)
      have hCH : e.symm.image C' ⊆ H := by
        simpa [e.symm_image_image hH_sub] using e.symm.image_mono hC'
      exact (e.image_symm_image hC'E) ▸ (e.isCircuit_image_iff (hCH.trans hH_sub)).mpr
        (hH.isCircuit_of_subset hCH (M.set_finite _ (hCH.trans hH_sub))
          (by rw [e.symm.ncard_image hC'E, hC'card, ← e.rank_eq]))
  have hrel_N : (N.relaxSet (e.image H)).IsEhrhartPositive :=
    relaxSet_isEhrhartPositive_fin hNE hH_N (by rw [← e.rank_eq, e.ncard_image hH_sub]; exact hrs)
      (e.isEhrhartPositive_iff.mp hpos)
  let f : (M.relaxSet H).E ≃ (N.relaxSet (e.image H)).E :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.1, (Matroid.relaxSet_ground M H) ▸ x.2⟩).1,
        (Matroid.relaxSet_ground N (e.image H)).symm ▸
          (e.toEquiv ⟨x.1, (Matroid.relaxSet_ground M H) ▸ x.2⟩).2⟩
      invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.1, (Matroid.relaxSet_ground N (e.image H)) ▸ y.2⟩).1,
        (Matroid.relaxSet_ground M H).symm ▸
          (e.toEquiv.symm ⟨y.1, (Matroid.relaxSet_ground N (e.image H)) ▸ y.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (by simp only [Subtype.coe_eta, Equiv.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]) }
  refine (Matroid.Iso.ofForallIndep f fun I ↦ ?_).isEhrhartPositive_iff.mpr hrel_N
  set I' : Set α := (↑) '' I
  have hI'E : I' ⊆ M.E := fun _ ⟨⟨_, ha⟩, _, rfl⟩ ↦ (Matroid.relaxSet_ground M H) ▸ ha
  have himg : ((↑) '' (f '' I) : Set (Fin M.E.ncard)) = e.image I' := by
    ext b; constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨x.1, (Matroid.relaxSet_ground M H) ▸ x.2⟩, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨_, _⟩, ⟨⟨a', ha'⟩, haI, rfl⟩, rfl⟩, rfl⟩
      exact ⟨f ⟨a', ha'⟩, ⟨⟨a', ha'⟩, haI, rfl⟩, rfl⟩
  rw [himg, hH.relaxSet_indep_iff, hH_N.relaxSet_indep_iff, e.indep_image_iff hI'E,
    (⟨fun h ↦ by simpa [e.symm_image_image hI'E, e.symm_image_image hH_sub] using
        e.symm.image_mono h, fun h ↦ e.image_mono h⟩ : e.image I' ⊆ e.image H ↔ I' ⊆ H),
    (⟨fun _ ↦ M.set_finite I' hI'E, fun _ ↦ N.set_finite _ (e.image_subset_ground I')⟩ :
      (e.image I').Finite ↔ I'.Finite), e.ncard_image hI'E, ← e.rank_eq]

/-- **Remark 5.6**: whenever `p₁` and `p₂` are the Ehrhart
polynomials of `Matroid.unif (r - 1) s` and `Matroid.unif 1 (n - s)` (`1 ≤ r ≤ s < n`), every
coefficient of `p₁ * p₂` is at most the corresponding coefficient of `panhandleEhrhartPoly r s n`,
with strict inequality in degrees `1 ≤ d ≤ n - 1`. -/
theorem panhandle_coeff_ge_prod_hypersimplex {r s n : ℕ} {p₁ p₂ : Polynomial ℝ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (hp₁ : (Matroid.unif (r - 1) s).IsEhrhartPoly p₁)
    (hp₂ : (Matroid.unif 1 (n - s)).IsEhrhartPoly p₂) :
    (∀ d, (p₁ * p₂).coeff d ≤ (panhandleEhrhartPoly r s n).coeff d) ∧
      ∀ {d}, 1 ≤ d → d ≤ n - 1 → (p₁ * p₂).coeff d < (panhandleEhrhartPoly r s n).coeff d := by
  have heq : panhandleEhrhartPoly r s n = p₁ * p₂ + relaxExcessPoly r s n := by
    rw [← panhandleEhrhartPoly_sub_eq_relaxExcessPoly hr hrs hsn hp₁ hp₂]; ring
  refine ⟨fun d ↦ ?_, fun hd1 hdn ↦ ?_⟩ <;> rw [heq, Polynomial.coeff_add]
  · linarith [relaxExcessPoly_coeff_nonneg hr hrs hsn d]
  · linarith [relaxExcessPoly_coeff_pos hr hrs hsn hd1 hdn]

/-- Existence form of **Remark 5.6**: for `1 ≤ r ≤ s < n`, there exist Ehrhart polynomials `p₁`
of `Matroid.unif (r - 1) s` and `p₂` of `Matroid.unif 1 (n - s)` such that `p₁ * p₂` has
nonnegative coefficients and satisfies `(p₁ * p₂).coeff d ≤ (panhandleEhrhartPoly r s n).coeff d`
for all `d`, strictly in degrees `1 ≤ d ≤ n - 1`. -/
theorem exists_panhandle_coeff_ge_prod_hypersimplex {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n) :
    ∃ p₁ p₂ : Polynomial ℝ,
      (Matroid.unif (r - 1) s).IsEhrhartPoly p₁ ∧
      (Matroid.unif 1 (n - s)).IsEhrhartPoly p₂ ∧
      (∀ d, 0 ≤ (p₁ * p₂).coeff d) ∧
      (∀ d, (p₁ * p₂).coeff d ≤ (panhandleEhrhartPoly r s n).coeff d) ∧
      (∀ {d}, 1 ≤ d → d ≤ n - 1 → (p₁ * p₂).coeff d < (panhandleEhrhartPoly r s n).coeff d) := by
  obtain ⟨p₁, hp₁, hp₁_nn, _, _⟩ := isEhrhartPoly_unif (r - 1) s
  obtain ⟨p₂, hp₂, hp₂_nn, _, _⟩ := isEhrhartPoly_unif 1 (n - s)
  obtain ⟨hle, hlt⟩ := panhandle_coeff_ge_prod_hypersimplex hr hrs hsn hp₁ hp₂
  exact ⟨p₁, p₂, hp₁, hp₂, fun d ↦ poly_mul_coeff_nonneg hp₁_nn hp₂_nn d, hle, hlt⟩

/-- Alternative deduction of Theorem 1.3 via Remark 5.6: for `1 ≤ r ≤ s < n`, Ehrhart positivity
of `Matroid.panhandle r s n` follows from `panhandleEhrhartPoly_sub_eq_relaxExcessPoly`,
`isEhrhartPoly_unif`, and positivity of `relaxExcessPoly r s n`. -/
theorem panhandle_isEhrhartPositive_of_upper {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n) : (Matroid.panhandle r s n).IsEhrhartPositive := by
  obtain ⟨p₁, hp₁, hp₁_nn, _, hp₁_pos⟩ := isEhrhartPoly_unif (r - 1) s
  obtain ⟨p₂, hp₂, hp₂_nn, _, hp₂_pos⟩ := isEhrhartPoly_unif 1 (n - s)
  have heq : panhandleEhrhartPoly r s n = p₁ * p₂ + relaxExcessPoly r s n := by
    rw [← panhandleEhrhartPoly_sub_eq_relaxExcessPoly hr hrs hsn hp₁ hp₂]; ring
  have hpos_all : ∀ d ≤ n - 1, 0 < (panhandleEhrhartPoly r s n).coeff d := fun d hd ↦ by
    rw [heq, Polynomial.coeff_add]
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [relaxExcessPoly_coeff_zero hsn, add_zero,
        show (p₁ * p₂).coeff 0 = p₁.coeff 0 * p₂.coeff 0 by simp [Polynomial.coeff_mul]]
      exact mul_pos (hp₁_pos 0 (Nat.zero_le _)) (hp₂_pos 0 (Nat.zero_le _))
    · exact add_pos_of_nonneg_of_pos (poly_mul_coeff_nonneg hp₁_nn hp₂_nn d)
        (relaxExcessPoly_coeff_pos hr hrs hsn (Nat.pos_of_ne_zero hd0) hd)
  refine ⟨panhandleEhrhartPoly r s n, isEhrhartPoly_panhandle hr hrs hsn, ?_, ?_⟩
  · rw [Matroid.basePolytopeDim_panhandle hr hrs hsn]
    exact le_antisymm (panhandleEhrhartPoly_natDegree_le (hr.trans hrs) hsn)
      (Polynomial.le_natDegree_of_ne_zero (hpos_all (n - 1) le_rfl).ne')
  · rwa [Matroid.basePolytopeDim_panhandle hr hrs hsn]

end Papers.arxiv_2311_01640
