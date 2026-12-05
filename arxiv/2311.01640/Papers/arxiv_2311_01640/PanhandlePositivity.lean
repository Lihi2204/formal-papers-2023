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

public import Papers.arxiv_2311_01640.DistinguishedForests
public import Papers.arxiv_2311_01640.EhrhartFormulas
public import Papers.arxiv_2311_01640.EulerianBridge
public import Papers.arxiv_2311_01640.PhiBijection

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Combinatorial Proof of Conjecture 1.2 and Ehrhart Positivity of Panhandle Matroids

Formalization of the Section 4 sign-reversing involution on valued $A$-distinguished ordered
chain forests, the proofs of Conjecture 1.2 (`card_cfRefinedSet_eq`) and Theorem 2.4
(`card_cfSet_eq`), strict positivity of all coefficients of $\varphi_{r,s,n}(t)$
(`varphiPoly_coeff_pos`), and Theorem 1.3 (`panhandle_isEhrhartPositive`) with its minimal and
uniform matroid specializations from Danai Deligeorgaki, Daniel McGinnis, and Andrés R.
Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of Chain
Forests"* (`arXiv:2311.01640v2`), proved under standard Lean axioms.

## Main declarations

- **Section 4 sign-reversing involution**: `cfPhiImageSet`, `negSet`, `posSet`,
  `phiSignRevStep`, `signRevMap`, `phiSignRevStep_isInPhiImage`, `phiSignRevStep_involutive`,
  `phiSignRevStep_distPart_length`, `signRevMap_mem_posSet`, `signRevMap_mem_negSet`,
  `signRevMap_involutive`, `card_negSet_eq_posSet`.
- **Combinatorial identities**: `card_cfRefinedSet_eq` (Conjecture 1.2),
  `card_cfSet_eq` (Theorem 2.4).
- **Positivity of $\varphi_{r,s,n}(t)$ and Theorem 1.3**: `varphiPoly_coeff_nonneg`,
  `varphiPoly_coeff_pos`, `varphiPoly_natDegree_eq`, `ringChoose_X_add_natCast_pos_coeffs`,
  `panhandleEhrhartPoly_pos_coeffs`, `panhandle_isEhrhartPositive`,
  `minimalMatroid_isEhrhartPositive`, `unif_isEhrhartPositive`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v2`):

- Lines 657–662 (Theorem 2.4 `\label{lah theorem}`): `card_cfSet_eq`.
- Lines 220–225 and 1193–1306 (Conjecture 1.2 `\label{conj:main}`, Section 4 proof via
  sign-reversing bijection $f : \mathscr{N} \to \mathscr{P}$): `cfPhiImageSet`, `negSet`,
  `posSet`, `phiSignRevStep`, `signRevMap`, `card_negSet_eq_posSet`, `card_cfRefinedSet_eq`.
- Lines 232–241 (Theorem 1.3 `\label{thm:PosMain}` and minimal/uniform matroid consequences):
  `varphiPoly_coeff_nonneg`, `varphiPoly_coeff_pos`, `varphiPoly_natDegree_eq`,
  `ringChoose_X_add_natCast_pos_coeffs`, `panhandleEhrhartPoly_pos_coeffs`,
  `panhandle_isEhrhartPositive`, `minimalMatroid_isEhrhartPositive`, `unif_isEhrhartPositive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### 1. Non-Canceling Image Subset and Sign-Reversing Involution (Section 4) -/

/-- Embedded copy of `cfRefinedSet q s k l m` inside `Finset (List (List ℕ) × List ℕ × Finset ℕ)`
via `F ↦ (F, List.replicate k 0, ∅)` (the non-canceling subset `S` in Section 4). -/
def cfPhiImageSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (cfRefinedSet q s k l m).image fun F ↦ (F, List.replicate k 0, ∅)

/-- Definitional unfolding of `cfPhiImageSet`. -/
theorem cfPhiImageSet_def (q s k l m : ℕ) :
    cfPhiImageSet q s k l m =
      (cfRefinedSet q s k l m).image fun F ↦ (F, List.replicate k 0, ∅) := by rfl

/-- Membership characterization for `cfPhiImageSet q s k l m`. -/
@[simp, grind =]
theorem mem_cfPhiImageSet_iff {q s k l m : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ cfPhiImageSet q s k l m ↔
      x.1 ∈ cfRefinedSet q s k l m ∧ x.2.1 = List.replicate k 0 ∧ x.2.2 = ∅ := by
  rcases x with ⟨F, v, A⟩
  simp only [cfPhiImageSet_def, Finset.mem_image]
  constructor
  · rintro ⟨F', hF', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨hF', rfl, rfl⟩
  · rintro ⟨hF, hv, hA⟩; exact ⟨F, hF, Prod.ext rfl (Prod.ext hv.symm hA.symm)⟩

/-- Cardinality of `cfPhiImageSet q s k l m` equals `(cfRefinedSet q s k l m).card`. -/
theorem card_cfPhiImageSet (q s k l m : ℕ) :
    (cfPhiImageSet q s k l m).card = (cfRefinedSet q s k l m).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1

/-- Negative-sign domain $\mathscr{N}$: elements `y ∈ dcfRefinedSet q s k l m` with odd
distinguished block count. -/
def negSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (dcfRefinedSet q s k l m).filter fun y ↦ Odd (distinguishedBlockCount y.1 y.2.2)

/-- Definitional unfolding of `negSet`. -/
theorem negSet_def (q s k l m : ℕ) :
    negSet q s k l m =
      (dcfRefinedSet q s k l m).filter fun y ↦ Odd (distinguishedBlockCount y.1 y.2.2) := by rfl

/-- Membership characterization for `negSet q s k l m`. -/
@[simp, grind =]
theorem mem_negSet_iff {q s k l m : ℕ} {y : List (List ℕ) × List ℕ × Finset ℕ} :
    y ∈ negSet q s k l m ↔
      y ∈ dcfRefinedSet q s k l m ∧ Odd (distinguishedBlockCount y.1 y.2.2) := by
  rw [negSet_def, Finset.mem_filter]

/-- Positive-sign cancelling domain $\mathscr{P}$: elements `y ∈ dcfRefinedSet q s k l m` with
even distinguished block count that either have `y.2.2 ≠ ∅` or `phiMap s y ∉ cfPhiImageSet`. -/
def posSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (dcfRefinedSet q s k l m).filter fun y ↦
    Even (distinguishedBlockCount y.1 y.2.2) ∧
      (y.2.2 ≠ ∅ ∨ phiMap s y ∉ cfPhiImageSet q s k l m)

/-- Definitional unfolding of `posSet`. -/
theorem posSet_def (q s k l m : ℕ) :
    posSet q s k l m =
      (dcfRefinedSet q s k l m).filter fun y ↦
        Even (distinguishedBlockCount y.1 y.2.2) ∧
          (y.2.2 ≠ ∅ ∨ phiMap s y ∉ cfPhiImageSet q s k l m) := by rfl

/-- Membership characterization for `posSet q s k l m`. -/
@[simp, grind =]
theorem mem_posSet_iff {q s k l m : ℕ} {y : List (List ℕ) × List ℕ × Finset ℕ} :
    y ∈ posSet q s k l m ↔
      y ∈ dcfRefinedSet q s k l m ∧
        Even (distinguishedBlockCount y.1 y.2.2) ∧
        (y.2.2 ≠ ∅ ∨ phiMap s y ∉ cfPhiImageSet q s k l m) := by
  rw [posSet_def, Finset.mem_filter]

/-- Sign-reversing step on the $\phi$-image: moves either the first distinguished block
`C₁ = (distPart F A).headD []` into `nonDistPart` (Case 1) or the last non-distinguished block
`B_r = (nonDistPart F A).getLastD []` into `distPart` (Case 2). -/
def phiSignRevStep (q : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ :=
  let F := x.1
  let A := x.2.2
  let F₁ := nonDistPart F A
  let F₂ := distPart F A
  let j := phiImageJ q x
  if F₂ ≠ [] ∧ (j = 0 ∨ leader (F₁.getLastD []) < leader (F₂.headD [])) then
    (F, x.2.1, A \ (F₂.headD []).toFinset)
  else
    (F, x.2.1, A ∪ (F₁.getLastD []).toFinset)

/-- Definitional unfolding of `phiSignRevStep`. -/
theorem phiSignRevStep_def (q : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    phiSignRevStep q x =
      let F := x.1
      let A := x.2.2
      let F₁ := nonDistPart F A
      let F₂ := distPart F A
      let j := phiImageJ q x
      if F₂ ≠ [] ∧ (j = 0 ∨ leader (F₁.getLastD []) < leader (F₂.headD [])) then
        (F, x.2.1, A \ (F₂.headD []).toFinset)
      else
        (F, x.2.1, A ∪ (F₁.getLastD []).toFinset) := by rfl

/-- Section 4 sign-reversing bijection $f$: conjugates `phiSignRevStep q` by `phiMap s` and
`phiInvMap q`. -/
def signRevMap (q s : ℕ) (y : List (List ℕ) × List ℕ × Finset ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ :=
  phiInvMap q (phiSignRevStep q (phiMap s y))

/-- Definitional unfolding of `signRevMap`. -/
theorem signRevMap_def (q s : ℕ) (y : List (List ℕ) × List ℕ × Finset ℕ) :
    signRevMap q s y = phiInvMap q (phiSignRevStep q (phiMap s y)) := by rfl

private lemma phiImageJ_spec_of_isInPhiImage {q s k l m : ℕ}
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
  rw [isInPhiImage_def] at hx'
  dsimp only at hx'
  rcases hx'.2.2.2.2.2.2.2.2 with ⟨j, hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩
  have hjeq : j = phiImageJ q x := phiImageJ_unique hx hj_le hv0 hsum
  subst hjeq
  exact ⟨hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩

private lemma distPart_empty_iff_of_isOrderedChainForest {s : ℕ} {F : List (List ℕ)}
    {A : Finset ℕ} (hF : IsOrderedChainForest s F) (hA : A ⊆ Finset.Icc 1 s)
    (hsplit : F = nonDistPart F A ++ distPart F A) :
    distPart F A = [] ↔ A = ∅ := by
  have hFne := ((isOrderedChainForest_iff s F).mp hF).1
  have hFperm := ((isOrderedChainForest_iff s F).mp hF).2
  constructor
  · intro hnil
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a haA
    have ha_Icc := Finset.mem_Icc.mp (hA haA)
    have ha_flat : a ∈ F.flatten :=
      hFperm.symm.subset (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩)
    rw [hsplit, hnil, List.append_nil] at ha_flat
    rcases List.mem_flatten.mp ha_flat with ⟨B, hB, haB⟩
    rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hB
    exact hB.2 a haB haA
  · rintro rfl
    exact distPart_empty F hFne

/-- Characterization of `cfPhiImageSet` inside `IsInPhiImage`: `x ∈ cfPhiImageSet q s k l m`
if and only if `x.2.2 = ∅` and `forestWeight x.1 = q` (equivalently `phiImageJ q x = 0`). -/
theorem mem_cfPhiImageSet_iff_of_isInPhiImage {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x) :
    x ∈ cfPhiImageSet q s k l m ↔ x.2.2 = ∅ ∧ forestWeight x.1 = q := by
  rcases x with ⟨F, v, A⟩
  have hx' := hx
  rw [isInPhiImage_def] at hx'
  dsimp only at hx'
  rcases hx' with ⟨hF, hvlen, hAsub, hsplit, hF₂wt, hF₂dec, hFlen, hgam, -⟩
  have hFne := ((isOrderedChainForest_iff s F).mp hF).1
  rcases phiImageJ_spec_of_isInPhiImage hx with
    ⟨hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩
  dsimp only at hj_le hsuff_nat hsuff_wt hpref_nat hv0 hsum
  constructor
  · intro hmem
    rw [mem_cfPhiImageSet_iff, mem_cfRefinedSet_iff] at hmem
    exact ⟨hmem.2.2, hmem.1.2.2.2.1⟩
  · rintro ⟨hA0, hwt⟩
    dsimp only at hwt
    subst hA0
    have hF₂ : distPart F ∅ = [] := distPart_empty F hFne
    have hF₁ : nonDistPart F ∅ = F := by
      have hs := hsplit; rw [hF₂, List.append_nil] at hs; exact hs.symm
    rw [hF₁, hFlen] at hj_le hsuff_nat hsuff_wt hpref_nat hv0 hsum
    have htake_v : v.take k = v := List.take_of_length_le (by omega)
    have hdrop_v : v.drop k = [] := List.drop_of_length_le (by omega)
    rw [htake_v] at hsum hv0
    rw [hdrop_v, Finset.card_empty, List.sum_nil, Nat.add_zero, Nat.add_zero] at hsum
    have hwt_F : forestWeight F =
        forestWeight (F.take (k - phiImageJ q (F, v, ∅))) +
          forestWeight (F.drop (k - phiImageJ q (F, v, ∅))) := by
      rw [← forestWeight_append, List.take_append_drop]
    have hwt_drop0 : forestWeight (F.drop (k - phiImageJ q (F, v, ∅))) = 0 := by
      rw [forestWeight_def, List.sum_eq_zero_iff]
      intro w hw; rcases List.mem_map.mp hw with ⟨B, hB, rfl⟩; exact hsuff_wt B hB
    have hlen_sum0 : ((F.drop (k - phiImageJ q (F, v, ∅))).map List.length).sum = 0 := by
      have hF_eq : forestWeight F = forestWeight (F.take (k - phiImageJ q (F, v, ∅))) := by
        rw [hwt_F, hwt_drop0, Nat.add_zero]
      have htake_wt :
          forestWeight (F.take (k - phiImageJ q (F, v, ∅))) = q := hF_eq.symm.trans hwt
      omega
    have hj0 : phiImageJ q (F, v, ∅) = 0 := by
      by_contra hpos
      have hne : F.drop (k - phiImageJ q (F, v, ∅)) ≠ [] := by
        intro hnil; have hlen := congrArg List.length hnil
        rw [List.length_drop, hFlen, List.length_nil] at hlen; omega
      obtain ⟨B, _, hB⟩ := List.ne_nil_iff_exists_cons.mp hne
      have hBpos := List.length_pos_of_ne_nil
        (hFne B (List.drop_subset _ _ (hB ▸ List.mem_cons_self)))
      rw [hB, List.map_cons, List.sum_cons] at hlen_sum0; omega
    rw [hj0, Nat.sub_zero, ← hFlen, List.take_length] at hpref_nat
    rw [hj0, Nat.sub_zero, htake_v] at hv0
    have hvrep : v = List.replicate k 0 := List.eq_replicate_iff.mpr ⟨by omega, hv0⟩
    rw [mem_cfPhiImageSet_iff, mem_cfRefinedSet_iff]
    exact ⟨⟨hF, hFlen, hpref_nat, hwt, hgam⟩, hvrep, rfl⟩

private lemma mem_cfPhiImageSet_iff_j_zero {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x) :
    x ∈ cfPhiImageSet q s k l m ↔ x.2.2 = ∅ ∧ phiImageJ q x = 0 := by
  constructor
  · intro hmem
    have hmem' := mem_cfPhiImageSet_iff.mp hmem
    refine ⟨hmem'.2.2, ?_⟩
    rcases x with ⟨F, v, A⟩; dsimp only at hmem'; rcases hmem' with ⟨hF, hv, rfl⟩
    have hx' := hx; rw [isInPhiImage_def] at hx'; dsimp only at hx'
    have hFne := ((isOrderedChainForest_iff s F).mp hx'.1).1
    have hF₁ : nonDistPart F ∅ = F := by
      have hs := hx'.2.2.2.1; rw [distPart_empty F hFne, List.append_nil] at hs; exact hs.symm
    refine (phiImageJ_unique hx (j := 0) (by rw [hF₁]; exact Nat.zero_le _) ?_ ?_).symm <;>
      dsimp only <;> rw [hF₁, Nat.sub_zero, hx'.2.2.2.2.2.2.1]
    · rw [hv, List.take_replicate, min_self, List.take_replicate, min_self]
      intro β hβ; exact (List.mem_replicate.mp hβ).2
    · have hF' := mem_cfRefinedSet_iff.mp hF
      rw [← hF'.2.1, List.take_length, List.drop_length, List.map_nil, List.sum_nil, hv,
        hF'.2.1, List.take_replicate, min_self, List.drop_replicate]
      simp [hF'.2.2.2.1]
  · rintro ⟨hA0, hj0⟩
    rw [mem_cfPhiImageSet_iff_of_isInPhiImage hx]
    refine ⟨hA0, ?_⟩
    have hx' := hx; rw [isInPhiImage_def] at hx'; dsimp only at hx'
    have hFne := ((isOrderedChainForest_iff s x.1).mp hx'.1).1
    have hd0 : distPart x.1 x.2.2 = [] := by rw [hA0]; exact distPart_empty x.1 hFne
    have hF₁ : nonDistPart x.1 x.2.2 = x.1 := by
      have hs := hx'.2.2.2.1; rw [hd0, List.append_nil] at hs; exact hs.symm
    have hsum := (phiImageJ_spec_of_isInPhiImage hx).2.2.2.2.2
    rw [hF₁, hj0, Nat.sub_zero, List.take_length, List.drop_length, List.map_nil, List.sum_nil,
      Nat.add_zero, hA0, Finset.card_empty, Nat.add_zero] at hsum
    have hdrop1 : (x.2.1.take x.1.length).drop x.1.length = [] := by simp
    have hdrop2 : x.2.1.drop x.1.length = [] := List.drop_of_length_le (by omega)
    rw [hdrop1, hdrop2, List.sum_nil, Nat.add_zero, Nat.add_zero] at hsum
    exact hsum

private lemma isNaturallyOrdered_snoc_iff {L : List (List ℕ)} {C : List ℕ} :
    IsNaturallyOrdered (L ++ [C]) ↔
      IsNaturallyOrdered L ∧ ∀ B ∈ L, leader B < leader C := by
  rw [isNaturallyOrdered_iff, isNaturallyOrdered_iff, List.map_append, List.map_singleton,
    List.pairwise_append]
  simp only [List.pairwise_singleton, true_and, List.mem_singleton, List.mem_map]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun B hB ↦ h2 _ ⟨B, hB, rfl⟩ _ rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by rintro _ ⟨B, hB, rfl⟩ _ rfl; exact h2 B hB⟩⟩

private lemma isNaturallyOrdered_last_le {L : List (List ℕ)} (h : IsNaturallyOrdered L)
    (hL : L ≠ []) {B : List ℕ} (hB : B ∈ L) :
    leader B ≤ leader (L.getLastD []) := by
  obtain ⟨pref, lst, rfl⟩ := exists_concat_of_ne_nil hL
  rw [getLastD_eq_getLast [] hL, List.getLast_append_singleton]
  have hsnoc := isNaturallyOrdered_snoc_iff.mp h
  rw [List.mem_append, List.mem_singleton] at hB
  exact hB.elim (fun hB' ↦ le_of_lt (hsnoc.2 B hB')) (· ▸ le_rfl)

private lemma step_case1_props {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x)
    (hF₂ne : distPart x.1 x.2.2 ≠ [])
    (hcond : phiImageJ q x = 0 ∨
      leader ((nonDistPart x.1 x.2.2).getLastD []) < leader ((distPart x.1 x.2.2).headD [])) :
    let F := x.1; let v := x.2.1; let A := x.2.2
    let C₁ := (distPart F A).headD []
    let x' := (F, v, A \ C₁.toFinset)
    IsInPhiImage q s k l m x' ∧
      phiImageJ q x' = phiImageJ q x + 1 ∧
      distPart x'.1 x'.2.2 = (distPart F A).tail ∧
      nonDistPart x'.1 x'.2.2 = nonDistPart F A ++ [C₁] ∧
      x' ∉ cfPhiImageSet q s k l m ∧
      phiSignRevStep q x' = x := by
  rcases x with ⟨F, v, A⟩
  have hx' := hx; rw [isInPhiImage_def] at hx'; dsimp only at hx'
  rcases hx' with ⟨hF, hvlen, hAsub, hsplit, hF₂wt, hF₂dec, hFlen, hgam, -⟩
  have hFne := ((isOrderedChainForest_iff s F).mp hF).1
  have hFnd := hF.nodup_flatten
  rcases phiImageJ_spec_of_isInPhiImage hx with
    ⟨hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩
  dsimp only at hj_le hsuff_nat hsuff_wt hpref_nat hv0 hsum
  set F₁ := nonDistPart F A; set F₂ := distPart F A; set r := F₁.length
  have hr_def : r = F₁.length := rfl
  set j := phiImageJ q (F, v, A)
  obtain ⟨C₁, F₂', hF₂eq⟩ := List.ne_nil_iff_exists_cons.mp hF₂ne
  have hC₁_hd : F₂.headD [] = C₁ := by rw [hF₂eq]; rfl
  have hF₂'_tl : F₂.tail = F₂' := by rw [hF₂eq]; rfl
  have hC₁_mem : C₁ ∈ F₂ := hF₂eq ▸ List.mem_cons_self
  have hC₁_F : C₁ ∈ F := hsplit ▸ List.mem_append_right _ hC₁_mem
  have hC₁_ne : C₁ ≠ [] := hFne C₁ hC₁_F
  have hC₁_A : ∀ z ∈ C₁, z ∈ A := fun z hz ↦ by
    have hm : C₁ ∈ distPart F A := hC₁_mem
    rw [distPart_def, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 z hz
  have hF_split' : F = (F₁ ++ [C₁]) ++ F₂' := by
    rw [hsplit, hF₂eq, List.append_assoc, List.singleton_append]
  have hnd_F : (F₁.flatten ++ (C₁ ++ F₂'.flatten)).Nodup := by
    have : F.flatten = F₁.flatten ++ (C₁ ++ F₂'.flatten) := by
      rw [hsplit, hF₂eq, List.flatten_append, List.flatten_cons]
    exact this ▸ hFnd
  have hnd_C₁F₂' := (List.nodup_append.mp hnd_F).2.1
  have hnd_C₁_disj := (List.nodup_append.mp hnd_C₁F₂').2.2
  have hC₁_nd : C₁.Nodup := (List.nodup_append.mp hnd_C₁F₂').1
  set A' := A \ C₁.toFinset
  have hA'_sub : A' ⊆ Finset.Icc 1 s := Finset.sdiff_subset.trans hAsub
  have hF₁'_disj : ∀ B ∈ F₁ ++ [C₁], ∀ z ∈ B, z ∉ A' := fun B hB z hz ↦ by
    rcases List.mem_append.mp hB with hB₁ | hBC
    · have hm : B ∈ nonDistPart F A := hB₁
      rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hm
      exact fun hzA' ↦ hm.2 z hz (Finset.sdiff_subset hzA')
    · rw [List.mem_singleton] at hBC; subst hBC
      exact fun hzA' ↦ (Finset.mem_sdiff.mp hzA').2 (List.mem_toFinset.mpr hz)
  have hF₂'_in : ∀ C ∈ F₂', ∀ z ∈ C, z ∈ A' := fun C hC z hz ↦ by
    have hm : C ∈ distPart F A := by change C ∈ F₂; rw [hF₂eq]; exact List.mem_cons_of_mem _ hC
    rw [distPart_def, List.mem_filter, decide_eq_true_eq] at hm
    have hz_notC₁ : z ∉ C₁ :=
      fun hzC₁ ↦ hnd_C₁_disj z hzC₁ z (List.mem_flatten.mpr ⟨C, hC, hz⟩) rfl
    exact Finset.mem_sdiff.mpr ⟨hm.2 z hz, by simpa using hz_notC₁⟩
  have hne_app : ∀ B ∈ (F₁ ++ [C₁]) ++ F₂', B ≠ [] := fun B hB ↦ hFne B (hF_split' ▸ hB)
  have ⟨hnd_eq, hd_eq⟩ := nonDistPart_distPart_of_split hne_app hF₁'_disj hF₂'_in
  rw [← hF_split'] at hnd_eq hd_eq
  have hr'_len : (F₁ ++ [C₁]).length = r + 1 := by simp [r]
  have hr_lt_v : r < v.length := by
    rw [hvlen, hsplit, hF₂eq, List.length_append, List.length_cons, ← hr_def]; omega
  have hv₁' : v.take (r + 1) = v.take r ++ [v[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr_lt_v, Option.toList_some]
  have hv₂ : v.drop r = v[r] :: v.drop (r + 1) := List.drop_eq_getElem_cons hr_lt_v
  have hC₁_subA : C₁.toFinset ⊆ A := fun z hz ↦ hC₁_A z (List.mem_toFinset.mp hz)
  have hA'_card : A'.card + C₁.length = A.card := by
    have hcard := Finset.card_sdiff_add_card_eq_card hC₁_subA
    rwa [List.toFinset_card_of_nodup hC₁_nd] at hcard
  have hdrop_eq : (F₁ ++ [C₁]).drop (r - j) = F₁.drop (r - j) ++ [C₁] :=
    List.drop_append_of_le_length (by simp [r])
  have htake_eq : (F₁ ++ [C₁]).take (r - j) = F₁.take (r - j) :=
    List.take_append_of_le_length (by simp [r])
  have hvtake_eq : (v.take r ++ [v[r]]).take (r - j) = (v.take r).take (r - j) :=
    List.take_append_of_le_length (by simp [List.length_take]; omega)
  have hvdrop_eq : (v.take r ++ [v[r]]).drop (r - j) = (v.take r).drop (r - j) ++ [v[r]] :=
    List.drop_append_of_le_length (by simp [List.length_take]; omega)
  have hsuff_nat' : IsNaturallyOrdered ((F₁ ++ [C₁]).drop (r - j)) := by
    rw [hdrop_eq, isNaturallyOrdered_snoc_iff]
    refine ⟨hsuff_nat, fun B hB ↦ ?_⟩
    rcases eq_or_ne j 0 with hj0 | hjne
    · rw [hj0, Nat.sub_zero, hr_def, List.drop_length] at hB; cases hB
    · have hF₁ne : F₁ ≠ [] := List.ne_nil_of_length_pos (by rw [← hr_def]; omega)
      have hlt_last : leader (F₁.getLastD []) < leader C₁ := hC₁_hd ▸ hcond.resolve_left hjne
      have hdrop_ne : F₁.drop (r - j) ≠ [] := by
        intro hnil; have hlen := congrArg List.length hnil
        rw [List.length_drop, ← hr_def, List.length_nil] at hlen; omega
      have hlast_drop : (F₁.drop (r - j)).getLastD [] = F₁.getLastD [] := by
        rw [getLastD_eq_getLast [] hdrop_ne, getLastD_eq_getLast [] hF₁ne,
          List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
        congr 1; simp only [List.length_drop, ← hr_def]; omega
      exact lt_of_le_of_lt (hlast_drop ▸ isNaturallyOrdered_last_le hsuff_nat hdrop_ne hB)
        hlt_last
  have hsuff_wt' : ∀ B ∈ (F₁ ++ [C₁]).drop (r - j), blockWeight B = 0 := by
    rw [hdrop_eq]; intro B hB
    exact (List.mem_append.mp hB).elim (hsuff_wt B) fun hB2 ↦ by
      rw [List.mem_singleton] at hB2; rw [hB2]; exact hF₂wt C₁ hC₁_mem
  have hsum' : forestWeight ((F₁ ++ [C₁]).take (r - j)) +
      (((F₁ ++ [C₁]).drop (r - j)).map List.length).sum +
      ((v.take r ++ [v[r]]).drop (r - j)).sum + A'.card + (v.drop (r + 1)).sum = q := by
    rw [htake_eq, hdrop_eq, hvdrop_eq, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, List.sum_append, List.sum_singleton]
    rw [hv₂, List.sum_cons] at hsum
    have hC₁_pos : 1 ≤ C₁.length := List.length_pos_of_ne_nil hC₁_ne; omega
  have hx'_in : IsInPhiImage q s k l m (F, v, A') := by
    rw [isInPhiImage_def]; dsimp only; rw [hnd_eq, hd_eq, hr'_len, hv₁']
    refine ⟨hF, hvlen, hA'_sub, hF_split', fun C hC ↦ hF₂wt C (hF₂eq ▸ List.mem_cons_of_mem _ hC),
      (List.pairwise_cons.mp (hF₂eq ▸ hF₂dec)).2, hFlen, hgam, j + 1, by omega, ?_⟩
    rw [show r + 1 - (j + 1) = r - j by omega]
    exact ⟨hsuff_nat', hsuff_wt', htake_eq ▸ hpref_nat, fun β hβ ↦ hv0 β (hvtake_eq ▸ hβ), hsum'⟩
  have hj' : phiImageJ q (F, v, A') = j + 1 := by
    refine (phiImageJ_unique hx'_in (j := j + 1) (by rw [hnd_eq, hr'_len]; omega) ?_ ?_).symm <;>
      dsimp only <;> rw [hnd_eq, hr'_len, show r + 1 - (j + 1) = r - j by omega, hv₁']
    · exact hvtake_eq ▸ hv0
    · exact hsum'
  have hnot_cf : (F, v, A') ∉ cfPhiImageSet q s k l m := by
    rw [mem_cfPhiImageSet_iff_j_zero hx'_in]; intro ⟨_, hj0⟩; omega
  have hrev : phiSignRevStep q (F, v, A') = (F, v, A) := by
    rw [phiSignRevStep_def]; dsimp only; rw [hnd_eq, hd_eq, hj']
    have hne_snoc : F₁ ++ [C₁] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast : (F₁ ++ [C₁]).getLastD [] = C₁ := by
      rw [getLastD_eq_getLast [] hne_snoc, List.getLast_append_singleton]
    have hcond_false : ¬ (F₂' ≠ [] ∧ (j + 1 = 0 ∨
        leader ((F₁ ++ [C₁]).getLastD []) < leader (F₂'.headD []))) := by
      rintro ⟨hF₂'ne, h0 | hlt⟩
      · omega
      · obtain ⟨C₂, rest, hF₂'eq⟩ := List.ne_nil_iff_exists_cons.mp hF₂'ne
        have hhd : F₂'.headD [] = C₂ := by rw [hF₂'eq]; rfl
        rw [hlast, hhd] at hlt
        have hdec := (List.pairwise_cons.mp (hF₂eq ▸ hF₂dec)).1 (leader C₂)
          (List.mem_map_of_mem (hF₂'eq ▸ List.mem_cons_self))
        omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond_false), hlast,
      show A' ∪ C₁.toFinset = A from Finset.sdiff_union_of_subset hC₁_subA]
  dsimp only; rw [hC₁_hd]
  exact ⟨hx'_in, hj', by rw [hd_eq, hF₂'_tl], by rw [hnd_eq], hnot_cf, hrev⟩

private lemma step_case2_props {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x)
    (hxnot : x ∉ cfPhiImageSet q s k l m)
    (hcond : ¬ (distPart x.1 x.2.2 ≠ [] ∧ (phiImageJ q x = 0 ∨
      leader ((nonDistPart x.1 x.2.2).getLastD []) < leader ((distPart x.1 x.2.2).headD [])))) :
    let F := x.1; let v := x.2.1; let A := x.2.2
    let B_r := (nonDistPart F A).getLastD []
    let x' := (F, v, A ∪ B_r.toFinset)
    IsInPhiImage q s k l m x' ∧
      phiImageJ q x' = phiImageJ q x - 1 ∧
      distPart x'.1 x'.2.2 = B_r :: distPart F A ∧
      nonDistPart x'.1 x'.2.2 = (nonDistPart F A).dropLast ∧
      x' ∉ cfPhiImageSet q s k l m ∧
      phiSignRevStep q x' = x := by
  rcases x with ⟨F, v, A⟩
  have hx' := hx; rw [isInPhiImage_def] at hx'; dsimp only at hx'
  rcases hx' with ⟨hF, hvlen, hAsub, hsplit, hF₂wt, hF₂dec, hFlen, hgam, -⟩
  have hFne := ((isOrderedChainForest_iff s F).mp hF).1
  have hFnd := hF.nodup_flatten
  rcases phiImageJ_spec_of_isInPhiImage hx with
    ⟨hj_le, hsuff_nat, hsuff_wt, hpref_nat, hv0, hsum⟩
  dsimp only at hj_le hsuff_nat hsuff_wt hpref_nat hv0 hsum
  set F₁ := nonDistPart F A; set F₂ := distPart F A; set r := F₁.length
  have hr_def : r = F₁.length := rfl
  set j := phiImageJ q (F, v, A)
  have hj_pos : 1 ≤ j := by
    by_contra hj0; have hj_eq : j = 0 := by omega
    by_cases hF₂ne : F₂ ≠ []
    · exact hcond ⟨hF₂ne, Or.inl hj_eq⟩
    · have hA0 : A = ∅ :=
        (distPart_empty_iff_of_isOrderedChainForest hF hAsub hsplit).mp (not_not.mp hF₂ne)
      exact hxnot ((mem_cfPhiImageSet_iff_j_zero hx).mpr ⟨hA0, hj_eq⟩)
  have hF₁ne : F₁ ≠ [] := List.ne_nil_of_length_pos (by rw [← hr_def]; omega)
  set F₁' := F₁.dropLast; set B_r := F₁.getLast hF₁ne
  have hF₁eq : F₁ = F₁' ++ [B_r] := (List.dropLast_append_getLast hF₁ne).symm
  have hB_r_last : F₁.getLastD [] = B_r := getLastD_eq_getLast [] hF₁ne
  have hF₁'_drop : F₁.dropLast = F₁' := rfl
  have hr_eq : r = F₁'.length + 1 := by
    rw [hr_def, hF₁eq, List.length_append, List.length_singleton]
  have hB_r_mem : B_r ∈ F₁ := hF₁eq ▸ List.mem_append_right _ List.mem_cons_self
  have hB_r_F : B_r ∈ F := hsplit ▸ List.mem_append_left _ hB_r_mem
  have hB_r_ne : B_r ≠ [] := hFne B_r hB_r_F
  have hF_split' : F = F₁' ++ (B_r :: F₂) := by
    rw [hsplit, hF₁eq, List.append_assoc, List.singleton_append]
  have hnd_F : ((F₁'.flatten ++ B_r) ++ F₂.flatten).Nodup := by
    have : F.flatten = (F₁'.flatten ++ B_r) ++ F₂.flatten := by
      rw [hsplit, hF₁eq, List.flatten_append, List.flatten_append]; simp
    exact this ▸ hFnd
  have hnd_F₁'B : (F₁'.flatten ++ B_r).Nodup := (List.nodup_append.mp hnd_F).1
  have hB_r_nd : B_r.Nodup := (List.nodup_append.mp hnd_F₁'B).2.1
  have hnd_F₁'_disj := (List.nodup_append.mp hnd_F₁'B).2.2
  have hB_r_notA : ∀ z ∈ B_r, z ∉ A := fun z hz ↦ by
    have hm : B_r ∈ nonDistPart F A := hB_r_mem
    rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 z hz
  have hdisj_AB : Disjoint A B_r.toFinset :=
    Finset.disjoint_left.mpr fun z hzA hzB ↦ hB_r_notA z (List.mem_toFinset.mp hzB) hzA
  set A' := A ∪ B_r.toFinset
  have hA'_sub : A' ⊆ Finset.Icc 1 s :=
    Finset.union_subset hAsub fun z hz ↦ hF.mem_Icc hB_r_F (List.mem_toFinset.mp hz)
  have hF₁'_disj : ∀ B ∈ F₁', ∀ z ∈ B, z ∉ A' := fun B hB z hz hzA' ↦ by
    have hm : B ∈ nonDistPart F A := by change B ∈ F₁; rw [hF₁eq]; exact List.mem_append_left _ hB
    rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hm
    rcases Finset.mem_union.mp hzA' with hzA | hzB
    · exact hm.2 z hz hzA
    · exact hnd_F₁'_disj z (List.mem_flatten.mpr ⟨B, hB, hz⟩) z (List.mem_toFinset.mp hzB) rfl
  have hF₂'_in : ∀ C ∈ B_r :: F₂, ∀ z ∈ C, z ∈ A' := fun C hC z hz ↦ by
    rcases List.mem_cons.mp hC with rfl | hCF₂
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
    · have hm : C ∈ distPart F A := hCF₂
      rw [distPart_def, List.mem_filter, decide_eq_true_eq] at hm
      exact Finset.mem_union_left _ (hm.2 z hz)
  have hne_app : ∀ B ∈ F₁' ++ (B_r :: F₂), B ≠ [] := fun B hB ↦ hFne B (hF_split' ▸ hB)
  have ⟨hnd_eq, hd_eq⟩ := nonDistPart_distPart_of_split hne_app hF₁'_disj hF₂'_in
  rw [← hF_split'] at hnd_eq hd_eq
  have hr'_len : F₁'.length = r - 1 := by omega
  have hdropF₁ : F₁.drop (r - j) = F₁'.drop (r - j) ++ [B_r] := by
    rw [hF₁eq, List.drop_append_of_le_length (by omega)]
  have htakeF₁ : F₁.take (r - j) = F₁'.take (r - j) := by
    rw [hF₁eq, List.take_append_of_le_length (by omega)]
  have hB_r_wt0 : blockWeight B_r = 0 :=
    hsuff_wt B_r (hdropF₁ ▸ List.mem_append_right _ List.mem_cons_self)
  have hF₂'_wt0 : ∀ C ∈ B_r :: F₂, blockWeight C = 0 := fun C hC ↦
    (List.mem_cons.mp hC).elim (· ▸ hB_r_wt0) (hF₂wt C)
  have hF₂'_dec : ((B_r :: F₂).map leader).Pairwise (· > ·) := by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun c hc ↦ ?_, hF₂dec⟩
    rcases List.mem_map.mp hc with ⟨C, hC, rfl⟩
    have hF₂ne : F₂ ≠ [] := List.ne_nil_of_mem hC
    obtain ⟨C₁, rest, hF₂eq⟩ := List.ne_nil_iff_exists_cons.mp hF₂ne
    have hhd : F₂.headD [] = C₁ := by rw [hF₂eq]; rfl
    have hnot_lt : ¬ (leader B_r < leader C₁) :=
      fun hlt ↦ hcond ⟨hF₂ne, Or.inr (by rw [hB_r_last, hhd]; exact hlt)⟩
    have hne : leader C₁ ≠ leader B_r := fun heq ↦ by
      have h1 : leader C₁ ∈ F₂.flatten := List.mem_flatten.mpr ⟨C₁, hF₂eq ▸ List.mem_cons_self,
        leader_mem (hFne C₁ (hsplit ▸ List.mem_append_right _ (hF₂eq ▸ List.mem_cons_self)))⟩
      exact (List.nodup_append.mp hnd_F).2.2 _
        (List.mem_append_right _ (leader_mem hB_r_ne)) _ h1 heq.symm
    have hC₁_ge : leader C ≤ leader C₁ := by
      rw [hF₂eq, List.mem_cons] at hC
      rcases hC with rfl | hC'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp (hF₂eq ▸ hF₂dec)).1 (leader C)
          (List.mem_map_of_mem hC'))
    omega
  have hr_le_v : r ≤ v.length := by rw [hvlen, hsplit, List.length_append, ← hr_def]; omega
  have hv₁_split : v.take r = v.take (r - 1) ++ [v[r - 1]'(by omega)] := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs =>
      rw [hr1, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have hv₂' : v.drop (r - 1) = v[r - 1]'(by omega) :: v.drop r := by
    have := List.drop_eq_getElem_cons (l := v) (i := r - 1) (by omega)
    rwa [show r - 1 + 1 = r by omega] at this
  have hA'_card : A'.card = A.card + B_r.length := by
    rw [Finset.card_union_of_disjoint hdisj_AB, List.toFinset_card_of_nodup hB_r_nd]
  have hvtake_eq : (v.take r).take (r - j) = (v.take (r - 1)).take (r - j) := by
    rw [hv₁_split, List.take_append_of_le_length (by simp [List.length_take]; omega)]
  have hvdrop_eq : (v.take r).drop (r - j) = (v.take (r - 1)).drop (r - j) ++ [v[r - 1]] := by
    rw [hv₁_split, List.drop_append_of_le_length (by simp [List.length_take]; omega)]
  have hsuff_nat' : IsNaturallyOrdered (F₁'.drop (r - j)) := by
    rw [hdropF₁] at hsuff_nat; exact (isNaturallyOrdered_snoc_iff.mp hsuff_nat).1
  have hsuff_wt' : ∀ B ∈ F₁'.drop (r - j), blockWeight B = 0 := fun B hB ↦
    hsuff_wt B (hdropF₁ ▸ List.mem_append_left _ hB)
  have hsum' : forestWeight (F₁'.take (r - j)) +
      ((F₁'.drop (r - j)).map List.length).sum +
      ((v.take (r - 1)).drop (r - j)).sum + A'.card + (v.drop (r - 1)).sum = q := by
    rw [← htakeF₁]
    rw [hdropF₁, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      hvdrop_eq, List.sum_append, List.sum_singleton] at hsum
    rw [hv₂', List.sum_cons, hA'_card]; omega
  have hx'_in : IsInPhiImage q s k l m (F, v, A') := by
    rw [isInPhiImage_def]; dsimp only; rw [hnd_eq, hd_eq, hr'_len]
    refine ⟨hF, hvlen, hA'_sub, hF_split', hF₂'_wt0, hF₂'_dec, hFlen, hgam, j - 1, by omega, ?_⟩
    rw [show r - 1 - (j - 1) = r - j by omega]
    exact ⟨hsuff_nat', hsuff_wt', htakeF₁ ▸ hpref_nat, fun β hβ ↦ hv0 β (hvtake_eq ▸ hβ), hsum'⟩
  have hj' : phiImageJ q (F, v, A') = j - 1 := by
    refine (phiImageJ_unique hx'_in (j := j - 1) (by rw [hnd_eq, hr'_len]; omega) ?_ ?_).symm <;>
      dsimp only <;> rw [hnd_eq, hr'_len, show r - 1 - (j - 1) = r - j by omega]
    · exact hvtake_eq ▸ hv0
    · exact hsum'
  have hA'_ne : A' ≠ ∅ := fun hemp ↦ by
    have hB_sub : B_r.toFinset ⊆ ∅ := hemp ▸ Finset.subset_union_right
    rcases List.ne_nil_iff_exists_cons.mp hB_r_ne with ⟨b, _, hb_eq⟩
    exact Finset.notMem_empty b (hB_sub (List.mem_toFinset.mpr (hb_eq ▸ List.mem_cons_self)))
  have hnot_cf : (F, v, A') ∉ cfPhiImageSet q s k l m := by
    rw [mem_cfPhiImageSet_iff_of_isInPhiImage hx'_in]; exact fun ⟨h, _⟩ ↦ hA'_ne h
  have hrev : phiSignRevStep q (F, v, A') = (F, v, A) := by
    rw [phiSignRevStep_def]; dsimp only; rw [hnd_eq, hd_eq, hj']
    have hcond' : B_r :: F₂ ≠ [] ∧ (j - 1 = 0 ∨
        leader (F₁'.getLastD []) < leader ((B_r :: F₂).headD [])) := by
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      by_cases hj1 : j = 1
      · exact Or.inl (by omega)
      · right
        have hdrop_ne : F₁'.drop (r - j) ≠ [] := by
          intro hnil; have hlen := congrArg List.length hnil
          rw [List.length_drop, List.length_nil] at hlen; omega
        have hF₁'ne : F₁' ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_drop : (F₁'.drop (r - j)).getLastD [] = F₁'.getLastD [] := by
          rw [getLastD_eq_getLast [] hdrop_ne, getLastD_eq_getLast [] hF₁'ne,
            List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
          congr 1; simp only [List.length_drop]; omega
        have hlast_in : F₁'.getLastD [] ∈ F₁'.drop (r - j) :=
          hlast_drop ▸ (getLastD_eq_getLast [] hdrop_ne ▸ List.getLast_mem hdrop_ne)
        rw [hdropF₁] at hsuff_nat
        exact (isNaturallyOrdered_snoc_iff.mp hsuff_nat).2 _ hlast_in
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h),
      show (B_r :: F₂).headD [] = B_r from rfl,
      show A' \ B_r.toFinset = A from Finset.union_sdiff_cancel_right hdisj_AB]
  dsimp only; rw [hB_r_last]
  exact ⟨hx'_in, hj', by rw [hd_eq], by rw [hnd_eq, hF₁'_drop], hnot_cf, hrev⟩

/-- `phiSignRevStep q` preserves `IsInPhiImage q s k l m` and stays outside `cfPhiImageSet`
whenever `IsInPhiImage q s k l m x` and `x ∉ cfPhiImageSet q s k l m`. -/
theorem phiSignRevStep_isInPhiImage {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x)
    (hxnot : x ∉ cfPhiImageSet q s k l m) :
    IsInPhiImage q s k l m (phiSignRevStep q x) ∧
      phiSignRevStep q x ∉ cfPhiImageSet q s k l m := by
  rw [phiSignRevStep_def]; dsimp only
  split_ifs with hcond
  · have hp := step_case1_props hx hcond.1 hcond.2; exact ⟨hp.1, hp.2.2.2.2.1⟩
  · have hp := step_case2_props hx hxnot hcond; exact ⟨hp.1, hp.2.2.2.2.1⟩

/-- `phiSignRevStep q` is an involution on `IsInPhiImage q s k l m \ cfPhiImageSet q s k l m`. -/
theorem phiSignRevStep_involutive {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x)
    (hxnot : x ∉ cfPhiImageSet q s k l m) :
    phiSignRevStep q (phiSignRevStep q x) = x := by
  rw [phiSignRevStep_def q x]; dsimp only
  split_ifs with hcond
  · exact (step_case1_props hx hcond.1 hcond.2).2.2.2.2.2
  · exact (step_case2_props hx hxnot hcond).2.2.2.2.2

/-- `phiSignRevStep q` changes `(distPart x.1 x.2.2).length` by `±1` on
`IsInPhiImage q s k l m \ cfPhiImageSet q s k l m`. -/
theorem phiSignRevStep_distPart_length {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x)
    (hxnot : x ∉ cfPhiImageSet q s k l m) :
    (distPart (phiSignRevStep q x).1 (phiSignRevStep q x).2.2).length + 1 =
        (distPart x.1 x.2.2).length ∨
      (distPart (phiSignRevStep q x).1 (phiSignRevStep q x).2.2).length =
        (distPart x.1 x.2.2).length + 1 := by
  set x' := phiSignRevStep q x
  have hx' : x' = phiSignRevStep q x := rfl
  rw [phiSignRevStep_def q x] at hx'; dsimp only at hx'
  split_ifs at hx' with hcond
  · left; have hp := step_case1_props hx hcond.1 hcond.2
    rw [hx', hp.2.2.1, List.length_tail]; have hpos := List.length_pos_of_ne_nil hcond.1; omega
  · right; have hp := step_case2_props hx hxnot hcond; rw [hx', hp.2.2.1, List.length_cons]

private lemma phiInvMap_mem_and_phiMap_phiInvMap_public {q s k l m : ℕ}
    {x : List (List ℕ) × List ℕ × Finset ℕ} (hx : IsInPhiImage q s k l m x) :
    phiInvMap q x ∈ dcfRefinedSet q s k l m ∧ phiMap s (phiInvMap q x) = x := by
  rcases Finset.mem_image.mp (mem_image_phiMap_dcfRefinedSet_iff.mpr hx) with ⟨y, hy, rfl⟩
  have hy_dcf := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ hy)).1
  rw [phiInvMap_phiMap hy_dcf]; exact ⟨hy, rfl⟩

private lemma distinguishedBlockCount_phiMap {q s : ℕ} {y : List (List ℕ) × List ℕ × Finset ℕ}
    (hy : y ∈ dcfSet q s) :
    distinguishedBlockCount (phiMap s y).1 (phiMap s y).2.2 =
      distinguishedBlockCount y.1 y.2.2 := by
  rcases mem_dcfSet_iff.mp hy with ⟨hy_ad, _, _⟩
  have hsplit := (isADistinguished_iff s y.1 y.2.2).mp hy_ad |>.2.2.1
  have hFne := ((isOrderedChainForest_iff s y.1).mp
    ((isADistinguished_iff s y.1 y.2.2).mp hy_ad).1).1
  have hv_run := (isValidAlgState_iff (initOrderList s y.2.2) (algInitState s y).2.1.sum
    (algRun (algInitState s y))).mp
    (by rw [algRun_def]; exact isValidAlgState_algIter hy _)
  dsimp only at hv_run
  have hne_app : ∀ B ∈ (algRun (algInitState s y)).1 ++ distPart y.1 y.2.2, B ≠ [] := fun B hB ↦
    (List.mem_append.mp hB).elim (hv_run.1 B)
      fun h2 ↦ hFne B (hsplit ▸ List.mem_append_right _ h2)
  have hd_eq : distPart ((algRun (algInitState s y)).1 ++ distPart y.1 y.2.2) y.2.2 =
      distPart y.1 y.2.2 := (nonDistPart_distPart_of_split hne_app
    (fun B hB z hz ↦ by
      have hm := hv_run.2.1.subset (List.mem_flatten.mpr ⟨B, hB, hz⟩)
      rw [initOrderList_def] at hm; exact of_decide_eq_true (List.mem_filter.mp hm).2)
    (fun C hC z hz ↦ by
      rw [distPart_def] at hC; exact of_decide_eq_true (List.mem_filter.mp hC).2 z hz)).2
  rw [distinguishedBlockCount_def, distinguishedBlockCount_def, phiMap_def]
  dsimp only; rw [hd_eq]

private lemma odd_or_even_of_add_one {a b : ℕ} (h : a + 1 = b ∨ a = b + 1) :
    (Odd b → Even a) ∧ (Even b → Odd a) := by
  rcases h with rfl | rfl
  · exact ⟨fun hb ↦ Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hb),
      fun hb ↦ Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hb)⟩
  · exact ⟨fun hb ↦ Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hb),
      fun hb ↦ Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hb)⟩

private lemma not_mem_cfPhiImageSet_of_odd {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ} (hy_ref : y ∈ dcfRefinedSet q s k l m)
    (hy_odd : Odd (distinguishedBlockCount y.1 y.2.2)) :
    phiMap s y ∉ cfPhiImageSet q s k l m := fun hmem ↦ by
  have hA0 : y.2.2 = ∅ := by simpa using (mem_cfPhiImageSet_iff.mp hmem).2.2
  have hFne := ((isOrderedChainForest_iff s y.1).mp
    ((isADistinguished_iff s y.1 y.2.2).mp (mem_dcfRefinedSet_iff.mp hy_ref).1).1).1
  rw [hA0, distinguishedBlockCount_empty hFne] at hy_odd; exact Nat.not_odd_zero hy_odd

private lemma signRevMap_parity {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ} (hy_ref : y ∈ dcfRefinedSet q s k l m)
    (hx_not : phiMap s y ∉ cfPhiImageSet q s k l m) :
    let y' := signRevMap q s y
    y' ∈ dcfRefinedSet q s k l m ∧ phiSignRevStep q (phiMap s y) ∉ cfPhiImageSet q s k l m ∧
      phiMap s y' = phiSignRevStep q (phiMap s y) ∧
      (Odd (distinguishedBlockCount y.1 y.2.2) → Even (distinguishedBlockCount y'.1 y'.2.2)) ∧
      (Even (distinguishedBlockCount y.1 y.2.2) → Odd (distinguishedBlockCount y'.1 y'.2.2)) := by
  have hy_dcf := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ hy_ref)).1
  have hx_in : IsInPhiImage q s k l m (phiMap s y) :=
    mem_image_phiMap_dcfRefinedSet_iff.mp (Finset.mem_image_of_mem _ hy_ref)
  have ⟨hx'_in, hx'_not⟩ := phiSignRevStep_isInPhiImage hx_in hx_not
  have ⟨hy'_ref, hy'_phi⟩ := phiInvMap_mem_and_phiMap_phiInvMap_public hx'_in
  have hy'_dcf := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ hy'_ref)).1
  have hlen := phiSignRevStep_distPart_length hx_in hx_not
  refine ⟨hy'_ref, hx'_not, hy'_phi, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [signRevMap_def, ← distinguishedBlockCount_phiMap hy'_dcf, hy'_phi,
      distinguishedBlockCount_def]
    rw [← distinguishedBlockCount_phiMap hy_dcf, distinguishedBlockCount_def] at hodd
    exact (odd_or_even_of_add_one hlen).1 hodd
  · rw [signRevMap_def, ← distinguishedBlockCount_phiMap hy'_dcf, hy'_phi,
      distinguishedBlockCount_def]
    rw [← distinguishedBlockCount_phiMap hy_dcf, distinguishedBlockCount_def] at heven
    exact (odd_or_even_of_add_one hlen).2 heven

/-- For `y ∈ negSet q s k l m`, `signRevMap q s y ∈ posSet q s k l m`. -/
theorem signRevMap_mem_posSet {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ} (hy : y ∈ negSet q s k l m) :
    signRevMap q s y ∈ posSet q s k l m := by
  rw [mem_negSet_iff] at hy
  have hp := signRevMap_parity hy.1 (not_mem_cfPhiImageSet_of_odd hy.1 hy.2)
  rw [mem_posSet_iff]
  exact ⟨hp.1, hp.2.2.2.1 hy.2, Or.inr (by rw [hp.2.2.1]; exact hp.2.1)⟩

/-- For `y ∈ posSet q s k l m`, `signRevMap q s y ∈ negSet q s k l m`. -/
theorem signRevMap_mem_negSet {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ} (hy : y ∈ posSet q s k l m) :
    signRevMap q s y ∈ negSet q s k l m := by
  rw [mem_posSet_iff] at hy
  have hx_not : phiMap s y ∉ cfPhiImageSet q s k l m :=
    hy.2.2.elim (fun hne hmem ↦ hne (by simpa using (mem_cfPhiImageSet_iff.mp hmem).2.2)) id
  have hp := signRevMap_parity hy.1 hx_not
  rw [mem_negSet_iff]
  exact ⟨hp.1, hp.2.2.2.2 hy.2.1⟩

/-- `signRevMap q s` is an involution on elements `y ∈ dcfRefinedSet q s k l m` with
`phiMap s y ∉ cfPhiImageSet q s k l m`. -/
theorem signRevMap_involutive {q s k l m : ℕ}
    {y : List (List ℕ) × List ℕ × Finset ℕ} (hy : y ∈ dcfRefinedSet q s k l m)
    (hx_not : phiMap s y ∉ cfPhiImageSet q s k l m) :
    signRevMap q s (signRevMap q s y) = y := by
  have hy_dcf := (Finset.mem_filter.mp (dcfRefinedSet_def q s k l m ▸ hy)).1
  have hx_in : IsInPhiImage q s k l m (phiMap s y) :=
    mem_image_phiMap_dcfRefinedSet_iff.mp (Finset.mem_image_of_mem _ hy)
  have ⟨hx'_in, _⟩ := phiSignRevStep_isInPhiImage hx_in hx_not
  have ⟨_, hy'_phi⟩ := phiInvMap_mem_and_phiMap_phiInvMap_public hx'_in
  rw [signRevMap_def, signRevMap_def, hy'_phi, phiSignRevStep_involutive hx_in hx_not,
    phiInvMap_phiMap hy_dcf]

/-- Equinumerosity `(negSet q s k l m).card = (posSet q s k l m).card`, realizing
the Section 4 bijection $f : \mathscr{N} \to \mathscr{P}$. -/
theorem card_negSet_eq_posSet (q s k l m : ℕ) :
    (negSet q s k l m).card = (posSet q s k l m).card := by
  refine Finset.card_bij (fun y _ ↦ signRevMap q s y)
    (fun y hy ↦ signRevMap_mem_posSet hy) ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [mem_negSet_iff] at hy₁ hy₂
    rw [← signRevMap_involutive hy₁.1 (not_mem_cfPhiImageSet_of_odd hy₁.1 hy₁.2), heq,
      signRevMap_involutive hy₂.1 (not_mem_cfPhiImageSet_of_odd hy₂.1 hy₂.2)]
  · intro z hz
    refine ⟨signRevMap q s z, signRevMap_mem_negSet hz, ?_⟩
    rw [mem_posSet_iff] at hz
    exact signRevMap_involutive hz.1
      (hz.2.2.elim (fun hne hmem ↦ hne (by simpa using (mem_cfPhiImageSet_iff.mp hmem).2.2)) id)

/-! ### 2. Conjecture 1.2 and Theorem 2.4 -/

/-- **Conjecture 1.2** (`\label{conj:main}`, Conjecture 6.9 of Hanely et al.): for integers
`1 ≤ m ≤ k ≤ s`, `0 ≤ l ≤ s - 1`, and `q ≥ 0`, the cardinality of `cfRefinedSet q s k l m` equals
the alternating elementary-symmetric sum over `i ∈ [0, q]`. -/
theorem card_cfRefinedSet_eq {q s k l m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hks : k ≤ s) (hl : l ≤ s - 1) :
    ((cfRefinedSet q s k l m).card : ℤ) =
      ∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - 1 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) := by
  have hsum_step :
      (∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - 1 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ)) =
      ∑ x ∈ dcfRefinedSet q s k l m, (-1 : ℤ) ^ distinguishedBlockCount x.1 x.2.2 := by
    have hcongr : ∀ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - 1 - l - i) *
          elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) =
        ∑ A ∈ (Finset.Icc 1 s).powersetCard i,
          ∑ x ∈ (dcfRefinedSet q s k l m).filter (fun x ↦ x.2.2 = A),
            (-1 : ℤ) ^ distinguishedBlockCount x.1 A := fun i hi ↦ by
      rw [show (s : ℤ) - 1 - l - i = (s : ℤ) - l - 1 - i by omega]
      have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact dcfRefinedSet_signed_sum_eq hm hmk hks hl hi_le
    rw [Finset.sum_congr rfl hcongr]
    have hbi : (∑ i ∈ Finset.range (q + 1), ∑ A ∈ (Finset.Icc 1 s).powersetCard i,
        ∑ x ∈ (dcfRefinedSet q s k l m).filter (fun x ↦ x.2.2 = A),
          (-1 : ℤ) ^ distinguishedBlockCount x.1 A) =
        ∑ A ∈ (Finset.range (q + 1)).biUnion (fun i ↦ (Finset.Icc 1 s).powersetCard i),
          ∑ x ∈ (dcfRefinedSet q s k l m).filter (fun x ↦ x.2.2 = A),
            (-1 : ℤ) ^ distinguishedBlockCount x.1 A := by
      symm; refine Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦ ?_
      rw [Finset.mem_powersetCard] at h1 h2; exact hij (h1.2.symm.trans h2.2)
    rw [hbi, ← Finset.sum_fiberwise_of_maps_to (s := dcfRefinedSet q s k l m)
      (t := (Finset.range (q + 1)).biUnion (fun i ↦ (Finset.Icc 1 s).powersetCard i))
      (g := fun x ↦ x.2.2) (f := fun x ↦ (-1 : ℤ) ^ distinguishedBlockCount x.1 x.2.2)
      fun x hx ↦ by
        rw [mem_dcfRefinedSet_iff] at hx
        refine Finset.mem_biUnion.mpr ⟨x.2.2.card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨((isADistinguished_iff s x.1 x.2.2).mp hx.1).2.1, rfl⟩⟩]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]
  rw [hsum_step]
  let S_pre := (dcfRefinedSet q s k l m).filter fun y ↦ phiMap s y ∈ cfPhiImageSet q s k l m
  have hS_pre_eq : S_pre.card = (cfRefinedSet q s k l m).card := by
    rw [← card_cfPhiImageSet q s k l m]
    have himg : S_pre.image (phiMap s) = cfPhiImageSet q s k l m := by
      ext x; simp only [S_pre, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hx⟩, heq⟩ ↦ heq ▸ hx, fun hx ↦ ?_⟩
      have hx_in : IsInPhiImage q s k l m x := by
        rcases mem_cfPhiImageSet_iff.mp hx with ⟨hF, hv, hA⟩
        rcases x with ⟨F, v, A⟩; dsimp only at hF hv hA; subst hv hA
        have hF' := mem_cfRefinedSet_iff.mp hF
        have hFne := ((isOrderedChainForest_iff s F).mp hF'.1).1
        have hnd_empty : nonDistPart F ∅ = F := by
          rw [nonDistPart_def, List.filter_eq_self]; intro _ _; simp
        rw [isInPhiImage_def]; dsimp only; rw [distPart_empty F hFne, hnd_empty]
        refine ⟨hF'.1, by simp [hF'.2.1], Finset.empty_subset _, by simp, fun _ h ↦ (by cases h),
          by simp, hF'.2.1, hF'.2.2.2.2, 0, Nat.zero_le _, ?_, fun _ h ↦ ?_, ?_, ?_, ?_⟩
        · rw [Nat.sub_zero, List.drop_length]; simp
        · rw [Nat.sub_zero, List.drop_length] at h; cases h
        · rw [Nat.sub_zero, List.take_length]; exact hF'.2.2.1
        · rw [Nat.sub_zero, hF'.2.1, List.take_replicate, min_self, List.take_replicate, min_self]
          intro β hβ; exact (List.mem_replicate.mp hβ).2
        · rw [Nat.sub_zero, List.take_length, List.drop_length]; simp [hF'.2.2.2.1]
      rcases Finset.mem_image.mp (mem_image_phiMap_dcfRefinedSet_iff.mpr hx_in) with
        ⟨y, hy, heq⟩
      exact ⟨y, ⟨hy, heq ▸ hx⟩, heq⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn ((bijOn_phiMap_dcfRefinedSet q s k l m).injOn.mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
  have hd1 : Disjoint S_pre (posSet q s k l m) := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    rw [Finset.mem_filter] at h1; rw [mem_posSet_iff] at h2
    exact h2.2.2.elim (fun h ↦ h (by simpa using (mem_cfPhiImageSet_iff.mp h1.2).2.2)) (· h1.2)
  have hd2 : Disjoint (S_pre ∪ posSet q s k l m) (negSet q s k l m) :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      rw [mem_negSet_iff] at h2
      rcases Finset.mem_union.mp h1 with hS | hP
      · exact not_mem_cfPhiImageSet_of_odd h2.1 h2.2 (Finset.mem_filter.mp hS).2
      · exact (Nat.not_odd_iff_even.mpr (mem_posSet_iff.mp hP).2.1) h2.2
  have hunion : (S_pre ∪ posSet q s k l m) ∪ negSet q s k l m = dcfRefinedSet q s k l m := by
    ext y; simp only [Finset.mem_union, S_pre, Finset.mem_filter, mem_posSet_iff, mem_negSet_iff]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hy ↦ ?_⟩
    rcases Nat.even_or_odd (distinguishedBlockCount y.1 y.2.2) with hev | hod
    · by_cases hmem : phiMap s y ∈ cfPhiImageSet q s k l m
      · exact Or.inl (Or.inl ⟨hy, hmem⟩)
      · exact Or.inl (Or.inr ⟨hy, hev, Or.inr hmem⟩)
    · exact Or.inr ⟨hy, hod⟩
  have hS_sum : (∑ y ∈ S_pre, (-1 : ℤ) ^ distinguishedBlockCount y.1 y.2.2) = S_pre.card := by
    have : ∀ y ∈ S_pre, (-1 : ℤ) ^ distinguishedBlockCount y.1 y.2.2 = 1 := fun y hy ↦ by
      have hmy := (Finset.mem_filter.mp hy).2
      have hA0 : y.2.2 = ∅ := by simpa using (mem_cfPhiImageSet_iff.mp hmy).2.2
      have hFne := ((isOrderedChainForest_iff s y.1).mp
        ((isADistinguished_iff s y.1 y.2.2).mp
          (mem_dcfRefinedSet_iff.mp (Finset.mem_filter.mp hy).1).1).1).1
      rw [hA0, distinguishedBlockCount_empty hFne, pow_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hP_sum : (∑ y ∈ posSet q s k l m, (-1 : ℤ) ^ distinguishedBlockCount y.1 y.2.2) =
      (posSet q s k l m).card := by
    rw [Finset.sum_congr rfl fun y hy ↦ (mem_posSet_iff.mp hy).2.1.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hN_sum : (∑ y ∈ negSet q s k l m, (-1 : ℤ) ^ distinguishedBlockCount y.1 y.2.2) =
      -((negSet q s k l m).card : ℤ) := by
    rw [Finset.sum_congr rfl fun y hy ↦ (mem_negSet_iff.mp hy).2.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1, hS_sum, hP_sum, hN_sum, hS_pre_eq,
    card_negSet_eq_posSet q s k l m]
  omega

/-- **Theorem 2.4** (`\label{lah theorem}`, Ferroni / Hanely et al.): for `1 ≤ k ≤ s` and
`q ≥ 0`, the number of naturally ordered chain forests of `[s]` with `k` blocks and weight `q`
is `∑ i ∈ range (q + 1), (-1)^i * C(s, i) * Π^{s-k}_{-i+1, s-1-i} * C(k - 1 + q - i, k - 1)`. -/
theorem card_cfSet_eq {q s k : ℕ} (hk : 1 ≤ k) (hks : k ≤ s) :
    ((cfSet q s k).card : ℤ) =
      ∑ i ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
          elemSymRange ((s : ℤ) - k) (-(i : ℤ) + 1) ((s : ℤ) - 1 - i) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) := by
  have hset : cfSet q s k = cfRefinedSet q s k 0 k := by
    ext F; simp only [mem_cfRefinedSet_iff, mem_cfSet_iff]
    exact ⟨fun ⟨hF, hlen, hnat, hwt⟩ ↦ ⟨hF, hlen, hnat, hwt,
        by rw [gamma_zero_eq_length ((isOrderedChainForest_iff s F).mp hF).1, hlen]⟩,
      fun ⟨hF, hlen, hnat, hwt, _⟩ ↦ ⟨hF, hlen, hnat, hwt⟩⟩
  rw [hset, card_cfRefinedSet_eq hk le_rfl hks (Nat.zero_le _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_zero, sub_zero, show (0 : ℤ) - ((k : ℤ) - k) = 0 by ring, elemSymRange_zero,
    mul_one, show (s : ℤ) - 1 - 0 - i = (s : ℤ) - 1 - i by omega]

/-! ### 3. Positivity of `varphiPoly r s n` and Theorem 1.3 -/

private lemma coeff_varphiPoly_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) (d : ℕ) :
    (varphiPoly r s n).coeff d =
      if d + 1 ≤ s then
        ∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 (d + 1), ∑ c ∈ Finset.range (d + 1),
          ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
              eulerianMixedCoeff m (d + 1) c : ℕ) : ℝ) *
            (if c ≤ s - r then ((cfRefinedSet (s - r - c) s (d + 1) l m).card : ℝ) else 0)
      else 0 := by
  rw [varphiPoly_eq_sum_elemSymRange hr hrs hsn, Polynomial.finsetSum_coeff]
  have hsummand : ∀ k ∈ Finset.Icc 1 s, ∀ l ∈ Finset.range s, ∀ m ∈ Finset.Icc 1 k, ∀ c : ℕ,
      ((if c ≤ s - r then
          ∑ i ∈ Finset.range (s - r - c + 1),
            (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
              elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - 1 - l - i) *
              elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
              (Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℤ)
        else 0 : ℤ) : ℝ) =
      if c ≤ s - r then ((cfRefinedSet (s - r - c) s k l m).card : ℝ) else 0 := by
    intro k hk l hl m hm c; rw [Finset.mem_Icc] at hk hm; rw [Finset.mem_range] at hl
    split_ifs with hcsr
    · rw [← card_cfRefinedSet_eq hm.1 hm.2 hk.2 (Nat.le_sub_one_of_lt hl)]; simp
    · simp
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d + 1 ≤ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Finset.sum_eq_single (d + 1)
        (fun k hk hne ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hne)
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos d, hd⟩) hnot)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : d = d + 1 - 1) h)]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hsummand (d + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos d, hd⟩) l hl m hm c]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ s := (Finset.mem_Icc.mp hk).2
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : d + 1 ≤ s) hd

/-- Every coefficient of `varphiPoly r s n` is nonnegative for `1 ≤ r ≤ s < n`. -/
theorem varphiPoly_coeff_nonneg {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) (d : ℕ) :
    0 ≤ (varphiPoly r s n).coeff d := by
  rw [coeff_varphiPoly_eq hr hrs hsn d]
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
  · exact le_rfl

private lemma flatten_map_singleton (L : List ℕ) : (L.map fun x ↦ [x]).flatten = L := by
  induction L with | nil => rfl | cons x xs ih => simp [ih]

private lemma range'_append_one {a m n : ℕ} :
    List.range' a m ++ List.range' (a + m) n = List.range' a (m + n) := by
  rw [← List.range'_append]; simp only [Nat.one_mul]

private lemma range'_eq_cons {a n : ℕ} (hn : 1 ≤ n) :
    List.range' a n = a :: List.range' (a + 1) (n - 1) := by
  have h := range'_append_one (a := a) (m := 1) (n := n - 1)
  rw [show 1 + (n - 1) = n by omega, List.range'_succ] at h; simpa using h.symm

private lemma perm_range'_singleton_split {q a s : ℕ} (hqa : q + 2 ≤ a) (has : a ≤ s) :
    ((q + 1) :: (List.range' 1 q ++ List.range' (q + 2) (a - (q + 2)) ++
      List.range' a (s + 1 - a))).Perm (List.range' 1 s) := by
  have htail : List.range' (q + 2) (a - (q + 2)) ++ List.range' a (s + 1 - a) =
      List.range' (q + 2) (s - (q + 1)) := by
    have h := range'_append_one (a := q + 2) (m := a - (q + 2)) (n := s + 1 - a)
    rwa [show q + 2 + (a - (q + 2)) = a by omega,
      show a - (q + 2) + (s + 1 - a) = s - (q + 1) by omega] at h
  have hsplit : List.range' 1 s =
      List.range' 1 q ++ ((q + 1) :: List.range' (q + 2) (s - (q + 1))) := by
    have h := range'_append_one (a := 1) (m := q) (n := s - q)
    rw [show 1 + q = q + 1 by omega, show q + (s - q) = s by omega] at h
    rw [← h, range'_eq_cons (a := q + 1) (n := s - q) (by omega),
      show s - q - 1 = s - (q + 1) by omega]
  rw [List.append_assoc, htail, hsplit]; exact List.Perm.symm List.perm_middle

private lemma gamma_last_eq_one {F : List (List ℕ)} {s : ℕ} (hs : 1 ≤ s)
    (hBne : ∀ B ∈ F, B ≠ []) (hperm : F.flatten.Perm (List.range' 1 s)) :
    gamma F (s - 1) = 1 := by
  have htot : (F.map List.length).sum = s := by
    rw [← List.length_flatten, hperm.length_eq, List.length_range']
  have hF_pos : 0 < F.length := by
    by_contra h0
    have hnil : F = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hnil, List.map_nil, List.sum_nil] at htot; omega
  have htake_sum : ∀ j : Fin F.length,
      s - 1 < ((F.take (j.1 + 1)).map List.length).sum ↔ j.1 = F.length - 1 := fun j ↦ by
    constructor
    · intro hlt; by_contra hne
      have hdrop_ne : F.drop (j.1 + 1) ≠ [] := by
        intro hnil; have hlen := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at hlen; omega
      obtain ⟨C, _, hC⟩ := List.ne_nil_iff_exists_cons.mp hdrop_ne
      have hCpos := List.length_pos_of_ne_nil
        (hBne C (List.drop_subset _ _ (hC ▸ List.mem_cons_self)))
      have hsp : (F.map List.length).sum = ((F.take (j.1 + 1)).map List.length).sum +
          ((F.drop (j.1 + 1)).map List.length).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      rw [hC, List.map_cons, List.sum_cons] at hsp; omega
    · intro heq
      rw [heq, show F.length - 1 + 1 = F.length by omega, List.take_length, htot]; omega
  rw [gamma_eq_countP_finRange, List.countP_eq_length_filter]
  have hfilt : (List.finRange F.length).filter
      (fun j ↦ decide (s - 1 < ((F.take (j.1 + 1)).map List.length).sum)) =
      [⟨F.length - 1, Nat.sub_lt hF_pos Nat.one_pos⟩] := by
    rw [← List.take_append_drop (F.length - 1) (List.finRange F.length), List.filter_append]
    have hdrop : (List.finRange F.length).drop (F.length - 1) =
        [⟨F.length - 1, Nat.sub_lt hF_pos Nat.one_pos⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi _; simp only [List.length_drop, List.length_finRange] at hi
        obtain rfl : i = 0 := by omega
        simp [List.getElem_drop, List.getElem_finRange]
    rw [hdrop, List.filter_eq_nil_iff.mpr, List.nil_append, List.filter_cons,
      decide_eq_true_eq.mpr ((htake_sum _).mpr rfl)]
    · rfl
    · intro j hj; rcases List.mem_iff_getElem.mp hj with ⟨u, hu, rfl⟩
      rw [List.length_take, List.length_finRange] at hu
      rw [List.getElem_take, List.getElem_finRange, decide_eq_true_eq, htake_sum]
      exact Nat.ne_of_lt (by simpa using hu)
  rw [hfilt]; rfl

private lemma sum_blockWeight_singleton_map (a n : ℕ) :
    (((List.range' a n).map fun x ↦ [x]).map blockWeight).sum = 0 := by
  rw [List.sum_eq_zero_iff]; intro w hw
  rcases List.mem_map.mp hw with ⟨B, hB, rfl⟩
  rcases List.mem_map.mp hB with ⟨x, _, rfl⟩; rw [blockWeight_cons]; rfl

private lemma blockWeight_range' (a n : ℕ) (hn : 1 ≤ n) :
    blockWeight (List.range' a n) = 0 := by
  rw [range'_eq_cons hn, blockWeight_cons, List.countP_eq_zero]
  intro x hx; rw [List.mem_range'] at hx; simp; omega

private lemma mem_cfRefinedSet_witness_one {q s k : ℕ} (hk : 1 ≤ k) (hqk : q + k ≤ s) :
    ∃ F, F ∈ cfRefinedSet q s k (s - 1) 1 := by
  have hs : 1 ≤ s := hk.trans (Nat.le_add_left k q |>.trans hqk)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · set B := (q + 1) :: (List.range' 1 q ++ List.range' (q + 2) (s - (q + 1)))
    refine ⟨[B], ?_⟩
    have hBne : ∀ C ∈ [B], C ≠ [] := by simp [B]
    have hperm : [B].flatten.Perm (List.range' 1 s) := by
      have h1 := range'_append_one (a := 1) (m := q) (n := s - q)
      rw [show 1 + q = q + 1 by omega, show q + (s - q) = s by omega,
        range'_eq_cons (a := q + 1) (n := s - q) (by omega),
        show s - q - 1 = s - (q + 1) by omega] at h1
      simpa [B, ← h1] using List.Perm.symm (List.perm_middle (a := q + 1))
    have hwt : forestWeight [B] = q := by
      rw [forestWeight_cons, forestWeight_nil, Nat.add_zero]
      change blockWeight ((q + 1) :: (List.range' 1 q ++ List.range' (q + 2) (s - (q + 1)))) = q
      rw [blockWeight_cons, List.countP_append, List.countP_eq_length_filter,
        List.filter_eq_self.mpr, List.length_range', List.countP_eq_zero.mpr, Nat.add_zero]
      · intro x hx; rw [List.mem_range'] at hx; simp; omega
      · intro x hx; rw [List.mem_range'] at hx; simp only [decide_eq_true_eq]; omega
    exact mem_cfRefinedSet_iff.mpr ⟨(isOrderedChainForest_iff s [B]).mpr ⟨hBne, hperm⟩, rfl,
      by simp [isNaturallyOrdered_iff], hwt, gamma_last_eq_one hs hBne hperm⟩
  · set M := (List.range' (q + 2) (k - 2)).map (fun x ↦ [x])
    set B₁ := (q + 1) :: List.range' 1 q
    set Bk := List.range' (q + k) (s + 1 - (q + k))
    set F := [B₁] ++ M ++ [Bk]
    refine ⟨F, ?_⟩
    have hBk_eq : Bk = (q + k) :: List.range' (q + k + 1) (s - (q + k)) := by
      change List.range' (q + k) (s + 1 - (q + k)) = _
      rw [range'_eq_cons (by omega), show s + 1 - (q + k) - 1 = s - (q + k) by omega]
    have hne_Bk : Bk ≠ [] := hBk_eq ▸ List.cons_ne_nil _ _
    have hF_len : F.length = k := by
      simp only [F, M, List.length_append, List.length_singleton, List.length_map,
        List.length_range']; omega
    have hBne : ∀ B ∈ F, B ≠ [] := fun B hB ↦ by
      simp only [F, M, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range'] at hB
      rcases hB with (rfl | ⟨_, _, rfl⟩) | rfl <;> simp [hne_Bk]
    have hperm : F.flatten.Perm (List.range' 1 s) := by
      have hflat : F.flatten =
          (q + 1) :: (List.range' 1 q ++ List.range' (q + 2) (k - 2) ++ Bk) := by
        simp only [F, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.nil_append, B₁, List.cons_append, List.append_assoc]
        rw [flatten_map_singleton]
      rw [hflat]
      have hp := perm_range'_singleton_split (q := q) (a := q + k) (s := s) (by omega) (by omega)
      simpa [Bk, show q + k - (q + 2) = k - 2 by omega] using hp
    have hnat : IsNaturallyOrdered F := by
      rw [isNaturallyOrdered_iff]
      have hBk_ldr : leader Bk = q + k := by rw [hBk_eq, leader_cons]
      have hM_ldr : M.map leader = List.range' (q + 2) (k - 2) := by
        simp [M, List.map_map, Function.comp_def]
      have hmap : F.map leader = (q + 1) :: (List.range' (q + 2) (k - 2) ++ [q + k]) := by
        simp [F, B₁, hM_ldr, hBk_ldr]
      rw [hmap, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, List.pairwise_append.mpr
        ⟨List.pairwise_lt_range', by simp, fun x hx y hy ↦ by
          rw [List.mem_range'] at hx; rw [List.mem_singleton] at hy; subst hy; omega⟩⟩
      rw [List.mem_append, List.mem_range', List.mem_singleton] at hx
      rcases hx with ⟨t, _, rfl⟩ | rfl <;> omega
    have hwt : forestWeight F = q := by
      have hwt_B₁ : blockWeight B₁ = q := by
        change blockWeight ((q + 1) :: List.range' 1 q) = q
        rw [blockWeight_cons, List.countP_eq_length_filter, List.filter_eq_self.mpr,
          List.length_range']
        intro x hx; rw [List.mem_range'] at hx; exact decide_eq_true_eq.mpr (by omega)
      rw [forestWeight_def]
      simp only [F, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rw [hwt_B₁, sum_blockWeight_singleton_map, blockWeight_range' (q + k) _ (by omega)]
      simp
    exact mem_cfRefinedSet_iff.mpr ⟨(isOrderedChainForest_iff s F).mpr ⟨hBne, hperm⟩, hF_len,
      hnat, hwt, gamma_last_eq_one hs hBne hperm⟩

private lemma mem_cfRefinedSet_witness_zero {s k l : ℕ} (hk : 1 ≤ k) (hl : l < k - 1)
    (hks : k ≤ s) :
    ∃ F, F ∈ cfRefinedSet 0 s k l (k - l) := by
  set M := (List.range' 1 (k - 1)).map (fun x ↦ [x])
  set Bk := List.range' k (s + 1 - k)
  set F := M ++ [Bk]
  refine ⟨F, ?_⟩
  have hBk_eq : Bk = k :: List.range' (k + 1) (s - k) := by
    change List.range' k (s + 1 - k) = _
    rw [range'_eq_cons (by omega), show s + 1 - k - 1 = s - k by omega]
  have hne_Bk : Bk ≠ [] := hBk_eq ▸ List.cons_ne_nil _ _
  have hF_len : F.length = k := by
    simp only [F, M, List.length_append, List.length_singleton, List.length_map,
      List.length_range']; omega
  have hBne : ∀ B ∈ F, B ≠ [] := fun B hB ↦ by
    simp only [F, M, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range'] at hB
    rcases hB with ⟨_, _, rfl⟩ | rfl <;> simp [hne_Bk]
  have hperm : F.flatten.Perm (List.range' 1 s) := by
    have hflat : F.flatten = List.range' 1 (k - 1) ++ List.range' k (s + 1 - k) := by
      simp [F, M, flatten_map_singleton, Bk]
    have h1 := range'_append_one (a := 1) (m := k - 1) (n := s + 1 - k)
    rw [show 1 + (k - 1) = k by omega, show k - 1 + (s + 1 - k) = s by omega] at h1
    rw [hflat, h1]
  have hnat : IsNaturallyOrdered F := by
    rw [isNaturallyOrdered_iff]
    have hBk_ldr : leader Bk = k := by rw [hBk_eq, leader_cons]
    have hM_ldr : M.map leader = List.range' 1 (k - 1) := by
      simp [M, List.map_map, Function.comp_def]
    rw [List.map_append, List.map_singleton, hM_ldr, hBk_ldr]
    exact List.pairwise_append.mpr ⟨List.pairwise_lt_range', by simp, fun x hx y hy ↦ by
      rw [List.mem_range'] at hx; rw [List.mem_singleton] at hy; subst hy; omega⟩
  have hwt : forestWeight F = 0 := by
    rw [forestWeight_def]
    simp only [F, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [sum_blockWeight_singleton_map, blockWeight_range' k _ (by omega)]
  have hgam : gamma F l = k - l := by
    have hmap_len : F.map List.length = List.replicate (k - 1) 1 ++ [s + 1 - k] := by
      simp [F, M, Bk, List.map_map, Function.comp_def, List.map_const']
    have htot : (F.map List.length).sum = s := by
      rw [← List.length_flatten, hperm.length_eq, List.length_range']
    have htake_sum : ∀ j : Fin F.length,
        ((F.take (j.1 + 1)).map List.length).sum =
          if j.1 + 1 ≤ k - 1 then j.1 + 1 else s := fun j ↦ by
      by_cases hj : j.1 + 1 ≤ k - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), List.map_take, hmap_len,
          List.take_append_of_le_length (by simp [hj]), List.take_replicate,
          min_eq_left hj, List.sum_replicate, smul_eq_mul, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        have hj_eq : j.1 + 1 = F.length := by omega
        rw [hj_eq, List.take_length, htot]
    rw [gamma_eq_countP_finRange, List.countP_eq_length_filter]
    have hfilt : (List.finRange F.length).filter
        (fun j ↦ decide (l < ((F.take (j.1 + 1)).map List.length).sum)) =
        (List.finRange F.length).drop l := by
      conv_lhs => rw [← List.take_append_drop l (List.finRange F.length)]
      rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append]
      · rw [List.filter_eq_self.mpr]; intro j hj
        rcases List.mem_iff_getElem.mp hj with ⟨u, hu, rfl⟩
        rw [List.length_drop, List.length_finRange] at hu
        rw [List.getElem_drop, List.getElem_finRange, decide_eq_true_eq, htake_sum]
        simp only [Fin.val_cast]; split_ifs <;> omega
      · intro j hj; rcases List.mem_iff_getElem.mp hj with ⟨u, hu, rfl⟩
        rw [List.length_take, List.length_finRange] at hu
        rw [List.getElem_take, List.getElem_finRange, decide_eq_true_eq, htake_sum]
        simp only [Fin.val_cast]; split_ifs <;> omega
    rw [hfilt, List.length_drop, List.length_finRange, hF_len]
  exact mem_cfRefinedSet_iff.mpr
    ⟨(isOrderedChainForest_iff s F).mpr ⟨hBne, hperm⟩, hF_len, hnat, hwt, hgam⟩

/-- Every coefficient of degree `d ≤ s - 1` in `varphiPoly r s n` is strictly positive when
`1 ≤ r ≤ s < n`. -/
theorem varphiPoly_coeff_pos {r s n d : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (hd : d ≤ s - 1) :
    0 < (varphiPoly r s n).coeff d := by
  have hds : d + 1 ≤ s := by omega
  rw [coeff_varphiPoly_eq hr hrs hsn d, ite_eq_left_iff.mpr (fun h ↦ absurd hds h)]
  set k := d + 1; have hk : 1 ≤ k := Nat.succ_pos d
  have hnonneg : ∀ l ∈ Finset.range s, 0 ≤ ∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k,
      ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
          eulerianMixedCoeff m k c : ℕ) : ℝ) *
        (if c ≤ s - r then ((cfRefinedSet (s - r - c) s k l m).card : ℝ) else 0) :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
  have hterm_pos : ∀ {l m c : ℕ}, l ∈ Finset.range s → m ∈ Finset.Icc 1 k →
      c ∈ Finset.range k → c ≤ s - r →
      (∃ F, F ∈ cfRefinedSet (s - r - c) s k l m) → 1 ≤ eulerianMixedCoeff m k c →
      0 < ∑ l' ∈ Finset.range s, ∑ m' ∈ Finset.Icc 1 k, ∑ c' ∈ Finset.range k,
        ((((n - 2 - l').factorial / (s - 1 - l').factorial) *
            eulerianMixedCoeff m' k c' : ℕ) : ℝ) *
          (if c' ≤ s - r then ((cfRefinedSet (s - r - c') s k l' m').card : ℝ) else 0) := by
    intro l m c hl hm hc hcsr ⟨F, hF⟩ heul
    have hnonneg_m : ∀ m' ∈ Finset.Icc 1 k, 0 ≤ ∑ c' ∈ Finset.range k,
        ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
            eulerianMixedCoeff m' k c' : ℕ) : ℝ) *
          (if c' ≤ s - r then ((cfRefinedSet (s - r - c') s k l m').card : ℝ) else 0) :=
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
    have hnonneg_c : ∀ c' ∈ Finset.range k,
        0 ≤ ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
            eulerianMixedCoeff m k c' : ℕ) : ℝ) *
          (if c' ≤ s - r then ((cfRefinedSet (s - r - c') s k l m).card : ℝ) else 0) :=
      fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
    have hl_lt : l < s := Finset.mem_range.mp hl
    have hdiv_pos : 0 < (n - 2 - l).factorial / (s - 1 - l).factorial :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_dvd_factorial (by omega))) (Nat.factorial_pos _)
    have hpos_single : 0 < ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
        eulerianMixedCoeff m k c : ℕ) : ℝ) *
        (if c ≤ s - r then ((cfRefinedSet (s - r - c) s k l m).card : ℝ) else 0) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcsr h)]
      exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hdiv_pos heul))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨F, hF⟩))
    exact lt_of_lt_of_le hpos_single ((Finset.single_le_sum hnonneg_c hc).trans
      ((Finset.single_le_sum hnonneg_m hm).trans (Finset.single_le_sum hnonneg hl)))
  by_cases hcase : k - 1 ≤ s - r
  · refine hterm_pos (l := s - 1) (m := 1) (c := k - 1)
      (Finset.mem_range.mpr (by omega)) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
      (Finset.mem_range.mpr (by omega)) hcase (mem_cfRefinedSet_witness_one hk (by omega)) ?_
    simpa [k] using one_le_eulerianMixedCoeff_sub (m := 1) (k := k) le_rfl hk
  · have hlt : s - r < k - 1 := Nat.lt_of_not_ge hcase
    have hw := mem_cfRefinedSet_witness_zero (s := s) (k := k) (l := s - r) hk hlt hds
    rw [← show s - r - (s - r) = 0 from Nat.sub_self (s - r)] at hw
    exact hterm_pos (l := s - r) (m := k - (s - r)) (c := s - r)
      (Finset.mem_range.mpr (by omega)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_range.mpr (by omega)) le_rfl hw
      (by simpa [show k - (k - (s - r)) = s - r by omega] using
        one_le_eulerianMixedCoeff_sub (m := k - (s - r)) (k := k) (by omega) (by omega))

/-- For `1 ≤ r ≤ s < n`, `varphiPoly r s n` has `natDegree` equal to `s - 1`. -/
theorem varphiPoly_natDegree_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (varphiPoly r s n).natDegree = s - 1 :=
  le_antisymm (varphiPoly_natDegree_le r s n)
    (Polynomial.le_natDegree_of_ne_zero (varphiPoly_coeff_pos hr hrs hsn le_rfl).ne')

private lemma poly_mul_pos_coeffs {p q : Polynomial ℝ} {d₁ d₂ : ℕ}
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
  have hmem : (min k d₁, k - min k d₁) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]; exact Nat.add_sub_of_le (min_le_left k d₁)
  exact lt_of_lt_of_le
    (mul_pos (hp (min k d₁) (min_le_right k d₁)) (hq (k - min k d₁) (by omega)))
    (Finset.single_le_sum hnonneg hmem)

/-- For every `a : ℕ`, `Ring.choose (Polynomial.X + Polynomial.C (a : ℝ)) a` has `natDegree = a`
and strictly positive coefficients in degrees `0, ..., a`. -/
theorem ringChoose_X_add_natCast_pos_coeffs (a : ℕ) :
    (Ring.choose (Polynomial.X + Polynomial.C (a : ℝ)) a).natDegree = a ∧
      ∀ d ≤ a, 0 < (Ring.choose (Polynomial.X + Polynomial.C (a : ℝ)) a).coeff d := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  let p : Polynomial ℝ := Ring.choose (Polynomial.X + Polynomial.C (a : ℝ)) a
  let prodP : Polynomial ℝ :=
    ∏ j ∈ Finset.range a, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))
  have hprod_pos : ∀ k : ℕ,
      (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).natDegree = k ∧
      ∀ d ≤ k, 0 < (∏ j ∈ Finset.range k,
        (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).coeff d := fun k ↦ by
    induction k with
    | zero => exact ⟨by simp, fun d hd ↦ by rw [Nat.le_zero.mp hd]; simp⟩
    | succ k ihk =>
      rw [Finset.prod_range_succ]
      refine poly_mul_pos_coeffs ihk.1 (Polynomial.natDegree_X_add_C _) ihk.2 fun d hd ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
        exact Nat.cast_pos.mpr (Nat.succ_pos k)
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_one,
          Polynomial.coeff_C_of_ne_zero (by omega)]; norm_num
  have hfac : Polynomial.C ((a.factorial : ℕ) : ℝ) * p = prodP := by
    have hm_eq := factorial_mul_choose_eq_prod_Icc (R := Polynomial ℝ)
      (m := a) (a := (1 : ℤ)) (b := (a : ℤ)) (by omega) Polynomial.X
    have hcast : ((a : ℤ) : Polynomial ℝ) = Polynomial.C (a : ℝ) := by simp
    rw [hcast, ← Polynomial.C_eq_natCast] at hm_eq
    change Polynomial.C ((a.factorial : ℕ) : ℝ) * p = _ at hm_eq
    rw [hm_eq]; symm
    refine Finset.prod_bij (fun (j : ℕ) _ ↦ ((j + 1 : ℕ) : ℤ))
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun (j : ℤ) hj ↦ ⟨(j - 1).toNat, Finset.mem_range.mpr
        (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun (j : ℕ) _ ↦ by simp)
  have hfac_pos : (0 : ℝ) < (a.factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hdeg_eq : prodP.natDegree = p.natDegree := by
    rw [← hfac, Polynomial.natDegree_C_mul hfac_pos.ne']
  refine ⟨hdeg_eq.symm.trans (hprod_pos a).1, fun d hd ↦ ?_⟩
  have hcoeff_pos : 0 < (Polynomial.C ((a.factorial : ℕ) : ℝ) * p).coeff d := by
    rw [hfac]; exact (hprod_pos a).2 d hd
  rw [Polynomial.coeff_C_mul] at hcoeff_pos
  exact (mul_pos_iff_of_pos_left hfac_pos).mp hcoeff_pos

/-- For `1 ≤ r ≤ s < n`, `panhandleEhrhartPoly r s n` has `natDegree = n - 1` and strictly
positive coefficients in degrees `0, ..., n - 1`. -/
theorem panhandleEhrhartPoly_pos_coeffs {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (panhandleEhrhartPoly r s n).natDegree = n - 1 ∧
      ∀ d ≤ n - 1, 0 < (panhandleEhrhartPoly r s n).coeff d := by
  have h1 := ringChoose_X_add_natCast_pos_coeffs (n - s)
  have h2 := varphiPoly_natDegree_eq hr hrs hsn
  have hconst_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hleft : (Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
      Ring.choose (Polynomial.X + Polynomial.C ((n - s : ℕ) : ℝ)) (n - s)).natDegree = n - s ∧
      ∀ d ≤ n - s, 0 < (Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
        Ring.choose (Polynomial.X + Polynomial.C ((n - s : ℕ) : ℝ)) (n - s)).coeff d :=
    ⟨by rw [Polynomial.natDegree_C_mul hconst_pos.ne', h1.1],
      fun d hd ↦ by rw [Polynomial.coeff_C_mul]; exact mul_pos hconst_pos (h1.2 d hd)⟩
  have hpos_v : ∀ d ≤ s - 1, 0 < (varphiPoly r s n).coeff d :=
    fun d hd ↦ varphiPoly_coeff_pos hr hrs hsn hd
  have hmul := poly_mul_pos_coeffs hleft.1 h2 hleft.2 hpos_v
  rw [show n - s + (s - 1) = n - 1 by omega] at hmul; rw [panhandleEhrhartPoly_def]; exact hmul

/-- **Theorem 1.3**: for `1 ≤ r ≤ s < n`, the panhandle matroid
`Matroid.panhandle r s n` is Ehrhart positive. -/
theorem panhandle_isEhrhartPositive {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (Matroid.panhandle r s n).IsEhrhartPositive := by
  rw [Matroid.isEhrhartPositive_def]
  obtain ⟨hdeg, hpos⟩ := panhandleEhrhartPoly_pos_coeffs hr hrs hsn
  refine ⟨panhandleEhrhartPoly r s n, isEhrhartPoly_panhandle hr hrs hsn, ?_, ?_⟩ <;>
    rwa [Matroid.basePolytopeDim_panhandle hr hrs hsn]

/-- Ferroni's minimal matroid specialization ($s = r$, $T_{r,n} = \mathrm{Pan}_{r,r,n}$):
`Matroid.panhandle r r n` is Ehrhart positive for `1 ≤ r < n`. -/
theorem minimalMatroid_isEhrhartPositive {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (Matroid.panhandle r r n).IsEhrhartPositive :=
  panhandle_isEhrhartPositive hr le_rfl hrn

/-- Every canonical uniform matroid `Matroid.unif r n` is Ehrhart positive for all `r, n : ℕ`. -/
theorem unif_isEhrhartPositive (r n : ℕ) : (Matroid.unif r n).IsEhrhartPositive := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Matroid.isEhrhartPositive_of_rank_eq_zero (by simp)
  · rcases lt_or_ge r n with hrn | hnr
    · rw [← Matroid.panhandle_eq_unif (Nat.pos_of_ne_zero hr0) (by omega) (by omega)]
      exact panhandle_isEhrhartPositive (Nat.pos_of_ne_zero hr0) (by omega) (by omega)
    · exact Matroid.isEhrhartPositive_of_rank_eq_ground (by simp [min_eq_left hnr])

end Papers.arxiv_2311_01640
