module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import Papers.arxiv_2310_20239.Defs
public import Papers.arxiv_2310_20239.MultiaccessModel

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Muralidhar--Rajan Cross-Resolvable Multiaccess Coded Caching Scheme (`arXiv:2310.20239`)

Muralidhar--Rajan (MR) cross-resolvable multiaccess coded caching (MACC) scheme constructed from
full Cartesian orthogonal arrays `OA(m, q, m)`, its exact user-delivery placement delivery array
(PDA), coded multicasting gain `2 ^ t`, transmission-load identity, and sharp load and
subpacketization comparisons against the `t`-GDD MACC scheme under standard Lean axioms for
Cheng--Wan--Elia--Caire, *Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design*
(`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.isTCrossResolvable_fullCartesianOA`, `MRLabel`, `mrLabelEquivSigma`,
  `card_mrLabel`, `mrNodePlacement`, `mrUserClasses`, `mrUserLevel`.
- `Papers.arxiv_2310_20239.mrCandidatePDA`, `mrPDA`, `isPDA_mrPDA`, `mrPDA_codedGain_eq`,
  `mrLoad_eq`, `mrMACCScheme`, `mrMACCScheme_realizes`, `lemma_mr_scheme_achievable`.
- `Papers.arxiv_2310_20239.not_two_pow_lt_choose_two_one`, `not_load_tGDD_lt_load_mr_two_one`,
  `two_pow_lt_choose_of_le_half`, `load_tGDD_lt_load_mr`, `two_pow_le_choose_of_le_half`,
  `load_tGDD_le_load_mr`, `subpacketization_tGDD_lt_mr`, `mrScheme_joint_nonvacuity`.

## Source correspondence

- Section IV.A, Lemma 7 (`GMACC-10-10.tex`, lines 950--962):
  `isTCrossResolvable_fullCartesianOA`, `MRLabel`, `mrNodePlacement`, `mrCandidatePDA`, `mrPDA`,
  `isPDA_mrPDA`, `mrPDA_codedGain_eq`, `mrLoad_eq`, `mrMACCScheme`, `mrMACCScheme_realizes`,
  `lemma_mr_scheme_achievable`.
- Section IV.A load and subpacketization comparison against Theorem 2 at `L = t, s = m - 1`
  (`GMACC-10-10.tex`, line 960): `not_two_pow_lt_choose_two_one`,
  `not_load_tGDD_lt_load_mr_two_one`, `two_pow_lt_choose_of_le_half`, `load_tGDD_lt_load_mr`,
  `two_pow_le_choose_of_le_half`, `load_tGDD_le_load_mr`, `subpacketization_tGDD_lt_mr`,
  `mrScheme_joint_nonvacuity`.

## Formalization Notes

- Section IV.A comparison (`GMACC-10-10.tex`, line 960): at `(m, t) = (2, 1)` (where `t = m / 2`),
  `2 ^ t / m.choose t = 2 / 2 = 1` rather than `< 1` (`not_two_pow_lt_choose_two_one`,
  `not_load_tGDD_lt_load_mr_two_one`); strict inequality holds for all `3 ≤ m`, `1 ≤ t`,
  `2 * t ≤ m` (`two_pow_lt_choose_of_le_half`, `load_tGDD_lt_load_mr`), while non-strict
  inequality `≤` holds for all `1 ≤ t`, `2 * t ≤ m` (`two_pow_le_choose_of_le_half`,
  `load_tGDD_le_load_mr`).
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

/-! ### 1. Muralidhar--Rajan cross-resolvable MACC scheme -/

/-- For `1 ≤ t ≤ m` and `2 ≤ q`, the full Cartesian orthogonal array `OA(m, q, m)` generates a
`t-(q ^ m, q ^ (m - 1), m * q, m, q ^ (m - t))` cross-resolvable design. -/
theorem isTCrossResolvable_fullCartesianOA {m q t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hq : 2 ≤ q) :
    BlockDesign.IsTCrossResolvable t (q ^ m) (q ^ (m - 1)) (m * q) m (q ^ (m - t)) Prod.fst
      (BlockDesign.oaToBlocks (Matrix.fullCartesianOA (Fin m) (Fin q))) := by
  have hOA1 := Matrix.isOrthogonalArray_fullCartesianOA (col := Fin m) (α := Fin q)
    (by simpa using hq)
  rw [Fintype.card_fin, Fintype.card_fin] at hOA1
  have hOAt := hOA1.of_le htm; rw [one_mul] at hOAt
  have hCR := BlockDesign.isTCrossResolvable_oaToBlocks hOAt ht
  have hv : q ^ (m - t) * q ^ t = q ^ m := by rw [← pow_add, Nat.sub_add_cancel htm]
  have hk : q ^ (m - t) * q ^ (t - 1) = q ^ (m - 1) := by
    rw [← pow_add, show m - t + (t - 1) = m - 1 by omega]
  rwa [hv, hk] at hCR

/-- Multicast message label for the Muralidhar--Rajan cross-resolvable MACC scheme: a `t`-subset of
parallel classes `classes`, an unordered `2`-subset of levels in each selected class, and a level
assignment on all remaining classes. -/
structure MRLabel (m q t : ℕ) where
  /-- Selected `t`-subset of parallel classes `I ⊆ Fin m`. -/
  classes : {I : Finset (Fin m) // #I = t}
  /-- Unordered `2`-element subset of `Fin q` at each selected class `i ∈ I`. -/
  pairs : classes.1 → {p : Finset (Fin q) // #p = 2}
  /-- Level assignment outside `I`. -/
  ext : {j : Fin m // j ∉ classes.1} → Fin q

attribute [nolint defsWithUnderscore] MRLabel.classes MRLabel.pairs MRLabel.ext

/-- Equivalence between `MRLabel m q t` and the corresponding dependent `Sigma` type. -/
@[nolint defsWithUnderscore]
def mrLabelEquivSigma (m q t : ℕ) :
    MRLabel m q t ≃ Σ I : {I : Finset (Fin m) // #I = t},
      (I.1 → {p : Finset (Fin q) // #p = 2}) × ({j : Fin m // j ∉ I.1} → Fin q) where
  toFun s := ⟨s.classes, s.pairs, s.ext⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem mrLabelEquivSigma_apply (m q t : ℕ) (s : MRLabel m q t) :
    mrLabelEquivSigma m q t s = ⟨s.classes, s.pairs, s.ext⟩ := by rfl

@[simp] theorem mrLabelEquivSigma_symm_apply (m q t : ℕ)
    (s : Σ I : {I : Finset (Fin m) // #I = t},
      (I.1 → {p : Finset (Fin q) // #p = 2}) × ({j : Fin m // j ∉ I.1} → Fin q)) :
    (mrLabelEquivSigma m q t).symm s = ⟨s.1, s.2.1, s.2.2⟩ := by rfl

/-- Decidable equality on `MRLabel m q t`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqMRLabel (m q t : ℕ) : DecidableEq (MRLabel m q t) :=
  Equiv.decidableEq (mrLabelEquivSigma m q t)

/-- Finite enumeration of `MRLabel m q t`. -/
@[nolint defsWithUnderscore]
instance instFintypeMRLabel (m q t : ℕ) : Fintype (MRLabel m q t) :=
  Fintype.ofEquiv _ (mrLabelEquivSigma m q t).symm

private lemma mrLabel_eq_of_fields {m q t : ℕ} {s₁ s₂ : MRLabel m q t}
    (hI : s₁.classes.1 = s₂.classes.1)
    (hp : ∀ i : s₁.classes.1, s₁.pairs i = s₂.pairs ⟨i.1, hI ▸ i.2⟩)
    (he : ∀ j : {j : Fin m // j ∉ s₁.classes.1}, s₁.ext j = s₂.ext ⟨j.1, hI ▸ j.2⟩) :
    s₁ = s₂ := by
  rcases s₁ with ⟨⟨I₁, c₁⟩, p₁, e₁⟩; rcases s₂ with ⟨⟨I₂, c₂⟩, p₂, e₂⟩
  dsimp at hI; subst hI
  have hc : c₁ = c₂ := Subsingleton.elim _ _; subst hc
  congr; · funext i; exact hp i
  · funext j; exact he j

private lemma card_subtype_finset_card (n k : ℕ) :
    Fintype.card {D : Finset (Fin n) // #D = k} = n.choose k := by
  let e : {D : Finset (Fin n) // #D = k} ≃ (Finset.univ : Finset (Fin n)).powersetCard k :=
    ⟨fun D ↦ ⟨D.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, D.2⟩⟩,
     fun D ↦ ⟨D.1, (Finset.mem_powersetCard.mp D.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private lemma card_compl_subtype {m t : ℕ} (I : {I : Finset (Fin m) // #I = t}) :
    Fintype.card {j : Fin m // j ∉ I.1} = m - t := by
  let e : {j : Fin m // j ∉ I.1} ≃ ↥(Finset.univ \ I.1) :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
     fun j ↦ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, I.2]

/-- Exact cardinality of `MRLabel m q t`:
`Fintype.card (MRLabel m q t) = m.choose t * (q.choose 2) ^ t * q ^ (m - t)`. -/
theorem card_mrLabel (m q t : ℕ) :
    Fintype.card (MRLabel m q t) = m.choose t * (q.choose 2) ^ t * q ^ (m - t) := by
  rw [Fintype.card_congr (mrLabelEquivSigma m q t), Fintype.card_sigma]
  have hterm : ∀ I : {I : Finset (Fin m) // #I = t},
      Fintype.card ((I.1 → {p : Finset (Fin q) // #p = 2}) × ({j : Fin m // j ∉ I.1} → Fin q)) =
        (q.choose 2) ^ t * q ^ (m - t) := fun I ↦ by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, I.2,
      card_subtype_finset_card q 2, Fintype.card_fin, card_compl_subtype I]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_subtype_finset_card m t, smul_eq_mul,
    mul_assoc]

/-- Node-placement array `C` of the Muralidhar--Rajan scheme: row `w : Fin m → Fin q` is cached at
node `x = (i, v)` iff `w i = v`. -/
@[nolint defsWithUnderscore]
def mrNodePlacement (m q : ℕ) : NodePlacementArray (Fin m → Fin q) (Fin m × Fin q) :=
  Matrix.of fun w x ↦ decide (w x.1 = x.2)

@[simp] theorem mrNodePlacement_apply (m q : ℕ) (w : Fin m → Fin q) (x : Fin m × Fin q) :
    mrNodePlacement m q w x = decide (w x.1 = x.2) := by rfl

private lemma mrNodePlacement_card_col {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (x : Fin m × Fin q) :
    #(Finset.univ.filter fun w : Fin m → Fin q ↦ mrNodePlacement m q w x = true) =
      q ^ (m - 1) := by
  have hOA := Matrix.isOrthogonalArray_fullCartesianOA (col := Fin m) (α := Fin q)
    (by simpa using hq)
  rw [Fintype.card_fin, Fintype.card_fin] at hOA
  have hcol := hOA.card_filter_col_eq hm x.1 x.2
  rw [one_mul] at hcol; rw [← hcol]; congr 1

/-- Parallel-class `t`-subset accessed by a transverse user `u` in
`BlockDesign.completeTransverseBlocks m q t`. -/
@[nolint defsWithUnderscore]
def mrUserClasses {m q t : ℕ} (u : ↥(BlockDesign.completeTransverseBlocks m q t)) :
    {I : Finset (Fin m) // #I = t} :=
  ⟨u.1.image Prod.fst,
    (Finset.card_image_of_injOn (BlockDesign.mem_completeTransverseBlocks_iff.mp u.2).2).trans
      (BlockDesign.mem_completeTransverseBlocks_iff.mp u.2).1⟩

/-- Unique level accessed by a transverse user `u` in parallel class `i ∈ (mrUserClasses u).1`. -/
@[nolint defsWithUnderscore]
noncomputable def mrUserLevel {m q t : ℕ}
    (u : ↥(BlockDesign.completeTransverseBlocks m q t)) (i : (mrUserClasses u).1) : Fin q :=
  (Classical.choose (Finset.mem_image.mp i.2)).2

/-- For every `i ∈ (mrUserClasses u).1`, `(i.1, mrUserLevel u i)` belongs to `u.1`. -/
theorem mrUserLevel_mem {m q t : ℕ} (u : ↥(BlockDesign.completeTransverseBlocks m q t))
    (i : (mrUserClasses u).1) : (i.1, mrUserLevel u i) ∈ u.1 := by
  have hspec := Classical.choose_spec (Finset.mem_image.mp i.2)
  exact (Prod.ext hspec.2.symm rfl : (i.1, mrUserLevel u i) = _) ▸ hspec.1

private lemma mem_mrUser_iff {m q t : ℕ} (u : ↥(BlockDesign.completeTransverseBlocks m q t))
    (x : Fin m × Fin q) :
    x ∈ u.1 ↔ ∃ hi : x.1 ∈ (mrUserClasses u).1, mrUserLevel u ⟨x.1, hi⟩ = x.2 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hi, hlev⟩ ↦ by
    rw [← Prod.eta x, ← hlev]; exact mrUserLevel_mem u ⟨x.1, hi⟩⟩
  have hi : x.1 ∈ (mrUserClasses u).1 := Finset.mem_image_of_mem Prod.fst hx
  have hpair : (x.1, mrUserLevel u ⟨x.1, hi⟩) = x :=
    (BlockDesign.mem_completeTransverseBlocks_iff.mp u.2).2
      (Finset.mem_coe.mpr (mrUserLevel_mem u ⟨x.1, hi⟩)) (Finset.mem_coe.mpr hx) rfl
  exact ⟨hi, (Prod.ext_iff.mp hpair).2⟩

private lemma mrUser_eq_of_classes_levels {m q t : ℕ}
    {u₁ u₂ : ↥(BlockDesign.completeTransverseBlocks m q t)}
    (hI : (mrUserClasses u₁).1 = (mrUserClasses u₂).1)
    (hv : ∀ i : (mrUserClasses u₁).1, mrUserLevel u₁ i = mrUserLevel u₂ ⟨i.1, hI ▸ i.2⟩) :
    u₁ = u₂ := by
  apply Subtype.ext; ext ⟨k, v⟩; rw [mem_mrUser_iff, mem_mrUser_iff]
  exact ⟨fun ⟨hk, hkv⟩ ↦ ⟨hI ▸ hk, (hv ⟨k, hk⟩).symm.trans hkv⟩,
    fun ⟨hk, hkv⟩ ↦ ⟨hI.symm ▸ hk, (hv ⟨k, hI.symm ▸ hk⟩).trans hkv⟩⟩

/-- Candidate user-delivery array `Q_MR` for the Muralidhar--Rajan MACC scheme over
`MRLabel m q t`. -/
@[nolint defsWithUnderscore]
noncomputable def mrCandidatePDA (m q t : ℕ) :
    Matrix (Fin m → Fin q) ↥(BlockDesign.completeTransverseBlocks m q t)
      (PDAEntry (MRLabel m q t)) :=
  Matrix.of fun w u ↦
    if hw : ∃ k : Fin m, (k, w k) ∈ u.1 then .star
    else .msg
      { classes := mrUserClasses u
        pairs := fun i ↦ ⟨{mrUserLevel u i, w i.1},
          Finset.card_pair fun h ↦ hw ⟨i.1, h ▸ mrUserLevel_mem u i⟩⟩
        ext := fun j ↦ w j.1 }

@[simp] theorem mrCandidatePDA_eq_star_iff (m q t : ℕ) (w : Fin m → Fin q)
    (u : ↥(BlockDesign.completeTransverseBlocks m q t)) :
    mrCandidatePDA m q t w u = .star ↔
      inducedRetrieveArray (mrNodePlacement m q) Subtype.val w u = true := by
  rw [inducedRetrieveArray_apply]
  by_cases hw : ∃ k : Fin m, (k, w k) ∈ u.1 <;> simp [mrCandidatePDA, hw]

private lemma mrCandidatePDA_ne_star_iff {m q t : ℕ} (w : Fin m → Fin q)
    (u : ↥(BlockDesign.completeTransverseBlocks m q t)) :
    mrCandidatePDA m q t w u ≠ .star ↔
      ∀ i : (mrUserClasses u).1, w i.1 ≠ mrUserLevel u i := by
  rw [Ne, mrCandidatePDA_eq_star_iff, inducedRetrieveArray_apply]
  simp only [mrNodePlacement_apply, decide_eq_true_eq, not_exists, not_and]
  exact ⟨fun h i ↦ h (i.1, mrUserLevel u i) (mrUserLevel_mem u i), fun h x hx heq ↦ by
    obtain ⟨hi, hlev⟩ := (mem_mrUser_iff u x).mp hx; exact h ⟨x.1, hi⟩ (heq.trans hlev.symm)⟩

private lemma mrCandidatePDA_card_star_col {m q t : ℕ}
    (u : ↥(BlockDesign.completeTransverseBlocks m q t)) :
    #(Finset.univ.filter fun w : Fin m → Fin q ↦ mrCandidatePDA m q t w u = .star) =
      q ^ m - (q - 1) ^ t * q ^ (m - t) := by
  let I := mrUserClasses u
  let starSet := Finset.univ.filter fun w : Fin m → Fin q ↦ mrCandidatePDA m q t w u = .star
  let nonStar := Finset.univ.filter fun w : Fin m → Fin q ↦ mrCandidatePDA m q t w u ≠ .star
  let Choices := (∀ i : I.1, ↥(Finset.univ.erase (mrUserLevel u i))) ×
    ({j : Fin m // j ∉ I.1} → Fin q)
  let toChoices : ∀ w ∈ nonStar, Choices := fun w hw ↦
    (fun i ↦ ⟨w i.1, Finset.mem_erase.mpr
      ⟨(mrCandidatePDA_ne_star_iff w u).mp (Finset.mem_filter.mp hw).2 i, Finset.mem_univ _⟩⟩,
      fun j ↦ w j.1)
  have hbij : #nonStar = Fintype.card Choices := by
    rw [← Finset.card_univ]
    refine Finset.card_bij toChoices (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ _ w₂ _ heq ↦ funext fun k ↦ ?_) (fun c _ ↦ ?_)
    · by_cases hk : k ∈ I.1
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst heq) ⟨k, hk⟩)
      · exact congrFun (congrArg Prod.snd heq) ⟨k, hk⟩
    · let w : Fin m → Fin q := fun k ↦ if hk : k ∈ I.1 then (c.1 ⟨k, hk⟩).1 else c.2 ⟨k, hk⟩
      have hw : mrCandidatePDA m q t w u ≠ .star := (mrCandidatePDA_ne_star_iff w u).mpr fun i ↦ by
        simpa [w, i.2] using (Finset.mem_erase.mp (c.1 i).2).1
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Prod.ext ?_ ?_⟩
      · ext i; simp [toChoices, w, i.2]
      · ext j; simp [toChoices, w, j.2]
  have hcard_choices : Fintype.card Choices = (q - 1) ^ t * q ^ (m - t) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin,
      card_compl_subtype I]
    have hfac : ∀ i : I.1, Fintype.card ↥(Finset.univ.erase (mrUserLevel u i)) = q - 1 := fun i ↦ by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, I.2]
  have hunion : starSet ∪ nonStar = Finset.univ := by
    ext w; simp only [starSet, nonStar, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact em _
  have hdisj : Disjoint starSet nonStar := Finset.disjoint_left.mpr fun _ hw1 hw2 ↦
    (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
  have hsum : #starSet + #nonStar = q ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hns : #nonStar = (q - 1) ^ t * q ^ (m - t) := hbij.trans hcard_choices
  change #starSet = q ^ m - (q - 1) ^ t * q ^ (m - t); omega

private theorem mrCandidatePDA_c3 (m q t : ℕ) {w₁ w₂ : Fin m → Fin q}
    {u₁ u₂ : ↥(BlockDesign.completeTransverseBlocks m q t)} {s : MRLabel m q t}
    (hne : (w₁, u₁) ≠ (w₂, u₂))
    (h1 : mrCandidatePDA m q t w₁ u₁ = .msg s) (h2 : mrCandidatePDA m q t w₂ u₂ = .msg s) :
    w₁ ≠ w₂ ∧ u₁ ≠ u₂ ∧
      mrCandidatePDA m q t w₁ u₂ = .star ∧ mrCandidatePDA m q t w₂ u₁ = .star := by
  by_cases hw1 : ∃ k : Fin m, (k, w₁ k) ∈ u₁.1; · simp [mrCandidatePDA, hw1] at h1
  by_cases hw2 : ∃ k : Fin m, (k, w₂ k) ∈ u₂.1; · simp [mrCandidatePDA, hw2] at h2
  have hn1 := (mrCandidatePDA_ne_star_iff w₁ u₁).mp (by simp [h1])
  have hn2 := (mrCandidatePDA_ne_star_iff w₂ u₂).mp (by simp [h2])
  simp only [mrCandidatePDA, Matrix.of_apply, hw1, hw2, ↓reduceDIte, PDAEntry.msg.injEq] at h1 h2
  have hI1 : (mrUserClasses u₁).1 = s.classes.1 := congrArg (fun x ↦ x.classes.1) h1
  have hI2 : (mrUserClasses u₂).1 = s.classes.1 := congrArg (fun x ↦ x.classes.1) h2
  have hI12 : (mrUserClasses u₁).1 = (mrUserClasses u₂).1 := hI1.trans hI2.symm
  have hp1 : ∀ k (hk : k ∈ s.classes.1),
      ({mrUserLevel u₁ ⟨k, hI1.symm ▸ hk⟩, w₁ k} : Finset (Fin q)) = (s.pairs ⟨k, hk⟩).1 := by
    subst h1; intro k hk; rfl
  have hp2 : ∀ k (hk : k ∈ s.classes.1),
      ({mrUserLevel u₂ ⟨k, hI2.symm ▸ hk⟩, w₂ k} : Finset (Fin q)) = (s.pairs ⟨k, hk⟩).1 := by
    subst h2; intro k hk; rfl
  have he1 : ∀ k (hk : k ∉ s.classes.1), w₁ k = s.ext ⟨k, hk⟩ := by subst h1; intro k hk; rfl
  have he2 : ∀ k (hk : k ∉ s.classes.1), w₂ k = s.ext ⟨k, hk⟩ := by subst h2; intro k hk; rfl
  have hex_diff : ∃ k ∈ s.classes.1, w₁ k ≠ w₂ k := by
    by_contra hall; push Not at hall
    have hw_eq : w₁ = w₂ := funext fun k ↦ if hk : k ∈ s.classes.1 then hall k hk
      else (he1 k hk).trans (he2 k hk).symm
    have hu_eq : u₁ = u₂ := mrUser_eq_of_classes_levels hI12 fun i ↦ by
      have hk : i.1 ∈ s.classes.1 := hI1 ▸ i.2
      have hpair_eq : ({mrUserLevel u₁ i, w₁ i.1} : Finset (Fin q)) =
          {mrUserLevel u₂ ⟨i.1, hI12 ▸ i.2⟩, w₂ i.1} := by
        simpa using (hp1 i.1 hk).trans (hp2 i.1 hk).symm
      rw [← hw_eq] at hpair_eq
      rcases Finset.mem_insert.mp (hpair_eq ▸ Finset.mem_insert_self _ _) with hlev | hw_bad
      · exact hlev
      · exact False.elim (hn1 i (Finset.mem_singleton.mp hw_bad).symm)
    exact hne (Prod.ext hw_eq hu_eq)
  obtain ⟨k, hk, hwk⟩ := hex_diff
  have hpair_eq := (hp1 k hk).trans (hp2 k hk).symm
  have hw1_eq_v2 : w₁ k = mrUserLevel u₂ ⟨k, hI2.symm ▸ hk⟩ := by
    rcases Finset.mem_insert.mp
        (hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hlev | hbad
    · exact hlev
    · exact False.elim (hwk (Finset.mem_singleton.mp hbad))
  have hw2_eq_v1 : w₂ k = mrUserLevel u₁ ⟨k, hI1.symm ▸ hk⟩ := by
    rcases Finset.mem_insert.mp
        (hpair_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hlev | hbad
    · exact hlev
    · exact False.elim (hwk.symm (Finset.mem_singleton.mp hbad))
  refine ⟨fun h ↦ hwk (congrFun h k), fun hu ↦ by subst hu; exact hn2 ⟨k, hI2.symm ▸ hk⟩ hw2_eq_v1,
    ?_, ?_⟩
  · rw [mrCandidatePDA_eq_star_iff, inducedRetrieveArray_apply]
    exact ⟨(k, mrUserLevel u₂ ⟨k, hI2.symm ▸ hk⟩), mrUserLevel_mem u₂ ⟨k, hI2.symm ▸ hk⟩,
      by simp [hw1_eq_v2]⟩
  · rw [mrCandidatePDA_eq_star_iff, inducedRetrieveArray_apply]
    exact ⟨(k, mrUserLevel u₁ ⟨k, hI1.symm ▸ hk⟩), mrUserLevel_mem u₁ ⟨k, hI1.symm ▸ hk⟩,
      by simp [hw2_eq_v1]⟩

private noncomputable def pairOther {q : ℕ} (p : {p : Finset (Fin q) // #p = 2}) (x : ↥p.1) :
    Fin q :=
  (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem x.2, p.2])).choose

private lemma pairOther_spec {q : ℕ} (p : {p : Finset (Fin q) // #p = 2}) (x : ↥p.1) :
    p.1.erase x.1 = {pairOther p x} :=
  (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem x.2, p.2])).choose_spec

private lemma pairOther_ne {q : ℕ} (p : {p : Finset (Fin q) // #p = 2}) (x : ↥p.1) :
    pairOther p x ≠ x.1 :=
  (Finset.mem_erase.mp (by rw [pairOther_spec p x]; exact Finset.mem_singleton_self _)).1

private lemma pair_pairOther_eq {q : ℕ} (p : {p : Finset (Fin q) // #p = 2}) (x : ↥p.1) :
    ({pairOther p x, x.1} : Finset (Fin q)) = p.1 := by
  rw [Finset.pair_comm, ← pairOther_spec p x, Finset.insert_erase x.2]

private lemma eq_pairOther_of_pair_eq {q : ℕ} (p : {p : Finset (Fin q) // #p = 2}) (x : ↥p.1)
    {v : Fin q} (hpair : ({v, x.1} : Finset (Fin q)) = p.1) (hne : v ≠ x.1) :
    v = pairOther p x := by
  have hm : v ∈ p.1.erase x.1 := Finset.mem_erase.mpr ⟨hne, hpair ▸ Finset.mem_insert_self v {x.1}⟩
  rwa [pairOther_spec p x, Finset.mem_singleton] at hm

private lemma mrCandidatePDA_card_msg_eq (m q t : ℕ) (s : MRLabel m q t) :
    #(Finset.univ.filter fun wu : (Fin m → Fin q) ×
      ↥(BlockDesign.completeTransverseBlocks m q t) ↦
        mrCandidatePDA m q t wu.1 wu.2 = .msg s) = 2 ^ t := by
  let Dom := ∀ i : s.classes.1, ↥((s.pairs i).1)
  let mkW (c : Dom) : Fin m → Fin q := fun k ↦
    if hk : k ∈ s.classes.1 then (c ⟨k, hk⟩).1 else s.ext ⟨k, hk⟩
  let mkSet (c : Dom) : Finset (Fin m × Fin q) :=
    s.classes.1.attach.image fun i ↦ (i.1, pairOther (s.pairs i) (c i))
  have hmkU_mem : ∀ c : Dom, mkSet c ∈ BlockDesign.completeTransverseBlocks m q t := fun c ↦ by
    rw [BlockDesign.mem_completeTransverseBlocks_iff]
    have hinj_map : Set.InjOn (fun i : s.classes.1 ↦ (i.1, pairOther (s.pairs i) (c i)))
        (s.classes.1.attach : Set s.classes.1) := fun _ _ _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
    refine ⟨by rw [Finset.card_image_of_injOn hinj_map, Finset.card_attach, s.classes.2],
      fun x₁ hx₁ x₂ hx₂ hfst ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨i₁, _, rfl⟩; rcases hx₂ with ⟨i₂, _, rfl⟩
    cases Subtype.ext hfst; rfl
  let mkU (c : Dom) : ↥(BlockDesign.completeTransverseBlocks m q t) := ⟨mkSet c, hmkU_mem c⟩
  have hmkU_classes : ∀ c : Dom, (mrUserClasses (mkU c)).1 = s.classes.1 := fun c ↦ by
    ext k; simp only [mrUserClasses, mkU, mkSet, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨by rintro ⟨x, ⟨k', hk', rfl⟩, rfl⟩; exact hk',
      fun hk ↦ ⟨(k, pairOther (s.pairs ⟨k, hk⟩) (c ⟨k, hk⟩)), ⟨k, hk, rfl⟩, rfl⟩⟩
  have hmkU_level : ∀ (c : Dom) (i : (mrUserClasses (mkU c)).1), mrUserLevel (mkU c) i =
      pairOther (s.pairs ⟨i.1, hmkU_classes c ▸ i.2⟩) (c ⟨i.1, hmkU_classes c ▸ i.2⟩) := by
    intro c i; have hm := mrUserLevel_mem (mkU c) i
    change (i.1, mrUserLevel (mkU c) i) ∈ mkSet c at hm
    rcases Finset.mem_image.mp hm with ⟨i', _, hi'⟩
    have hieq : i' = ⟨i.1, hmkU_classes c ▸ i.2⟩ := Subtype.ext (congrArg Prod.fst hi')
    subst hieq; exact (congrArg Prod.snd hi').symm
  have hmk_msg : ∀ c : Dom, mrCandidatePDA m q t (mkW c) (mkU c) = .msg s := fun c ↦ by
    have hnot : ¬ ∃ k : Fin m, (k, mkW c k) ∈ (mkU c).1 := by
      rintro ⟨k, hkx⟩; change (k, mkW c k) ∈ mkSet c at hkx
      rcases Finset.mem_image.mp hkx with ⟨i, _, hi⟩
      have hik : i.1 = k := congrArg Prod.fst hi; subst hik
      have hval : pairOther (s.pairs i) (c i) = mkW c i.1 := congrArg Prod.snd hi
      simp only [mkW, i.2, ↓reduceDIte] at hval; exact pairOther_ne (s.pairs i) (c i) hval
    simp only [mrCandidatePDA, Matrix.of_apply, hnot, ↓reduceDIte, PDAEntry.msg.injEq]
    refine mrLabel_eq_of_fields (hmkU_classes c) (fun i ↦ Subtype.ext ?_) (fun j ↦ ?_)
    · dsimp only; rw [hmkU_level c i]
      have hi_mem : i.1 ∈ s.classes.1 := hmkU_classes c ▸ i.2
      rw [show mkW c i.1 = (c ⟨i.1, hi_mem⟩).1 by simp [mkW, hi_mem]]
      exact pair_pairOther_eq _ _
    · dsimp only
      have hnotI : j.1 ∉ s.classes.1 := by intro hj; rw [← hmkU_classes c] at hj; exact j.2 hj
      simp [mkW, hnotI]
  have hbij : #(Finset.univ : Finset Dom) = #(Finset.univ.filter fun wu : (Fin m → Fin q) ×
      ↥(BlockDesign.completeTransverseBlocks m q t) ↦ mrCandidatePDA m q t wu.1 wu.2 = .msg s) := by
    refine Finset.card_bij (fun c _ ↦ (mkW c, mkU c))
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_msg c⟩)
      (fun c₁ _ c₂ _ heq ↦ funext fun i ↦ Subtype.ext <| by
        simpa [mkW, i.2] using congrFun (congrArg Prod.fst heq) i.1)
      (fun ⟨w, u⟩ hwu ↦ ?_)
    have hmsg := (Finset.mem_filter.mp hwu).2
    by_cases hw : ∃ k : Fin m, (k, w k) ∈ u.1; · simp [mrCandidatePDA, hw] at hmsg
    have hn := (mrCandidatePDA_ne_star_iff w u).mp (by simp [hmsg])
    simp only [mrCandidatePDA, Matrix.of_apply, hw, ↓reduceDIte, PDAEntry.msg.injEq] at hmsg
    have hI : (mrUserClasses u).1 = s.classes.1 := congrArg (fun x ↦ x.classes.1) hmsg
    have hp : ∀ k (hk : k ∈ s.classes.1),
        ({mrUserLevel u ⟨k, hI.symm ▸ hk⟩, w k} : Finset (Fin q)) = (s.pairs ⟨k, hk⟩).1 := by
      subst hmsg; intro k hk; rfl
    have he : ∀ k (hk : k ∉ s.classes.1), w k = s.ext ⟨k, hk⟩ := by subst hmsg; intro k hk; rfl
    let c : Dom := fun i ↦ ⟨w i.1, hp i.1 i.2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)⟩
    refine ⟨c, Finset.mem_univ _, Prod.ext (funext fun k ↦ ?_) ?_⟩
    · by_cases hk : k ∈ s.classes.1 <;> simp [mkW, hk, c, he]
    · refine mrUser_eq_of_classes_levels ((hmkU_classes c).trans hI.symm) fun i ↦ ?_
      have hk : i.1 ∈ s.classes.1 := hmkU_classes c ▸ i.2
      rw [hmkU_level c i]
      exact (eq_pairOther_of_pair_eq (s.pairs ⟨i.1, hk⟩) (c ⟨i.1, hk⟩) (hp i.1 hk)
        (hn ⟨i.1, hI.symm ▸ hk⟩).symm).symm
  rw [← hbij, Finset.card_univ, Fintype.card_pi]
  have htwo : ∀ i : s.classes.1, Fintype.card ↥((s.pairs i).1) = 2 := fun i ↦ by
    rw [Fintype.card_coe, (s.pairs i).2]
  simp_rw [htwo, Finset.prod_const, Finset.card_univ, Fintype.card_coe, s.classes.2]

/-- Integer-indexed user-delivery PDA `Q_MR` of the Muralidhar--Rajan MACC scheme. -/
@[nolint defsWithUnderscore]
noncomputable def mrPDA (m q t : ℕ) :
    Matrix (Fin m → Fin q) ↥(BlockDesign.completeTransverseBlocks m q t)
      (PDAEntry (Fin (m.choose t * (q.choose 2) ^ t * q ^ (m - t)))) :=
  let eS := Fintype.equivFinOfCardEq (card_mrLabel m q t)
  Matrix.of fun w u ↦ (mrCandidatePDA m q t w u).map eS

@[simp] theorem mrPDA_eq_star_iff (m q t : ℕ) (w : Fin m → Fin q)
    (u : ↥(BlockDesign.completeTransverseBlocks m q t)) :
    mrPDA m q t w u = .star ↔
      inducedRetrieveArray (mrNodePlacement m q) Subtype.val w u = true := by
  simp [mrPDA]

private lemma card_mrUsers {m q t : ℕ} (hq : 0 < q) (htm : t ≤ m) :
    Fintype.card ↥(BlockDesign.completeTransverseBlocks m q t) = m.choose t * q ^ t := by
  rw [Fintype.card_coe, (BlockDesign.isTGDD_completeTransverseBlocks hq htm).card_blocks_eq,
    one_mul, Nat.choose_self, Nat.div_one]

private lemma choose_two_mul_two (q : ℕ) : q.choose 2 * 2 = q * (q - 1) := by
  rw [Nat.choose_two_right]
  refine Nat.div_mul_cancel ?_
  rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · refine ⟨(2 * k + 1) * k, ?_⟩; rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring

/-- `mrPDA m q t` is an exact `(K, F, Z, S)` Placement Delivery Array with
`K = m.choose t * q ^ t`, `F = q ^ m`, `Z = q ^ m - (q - 1) ^ t * q ^ (m - t)`, and
`S = m.choose t * (q.choose 2) ^ t * q ^ (m - t)`. -/
theorem isPDA_mrPDA {m q t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hq : 2 ≤ q) :
    IsPDA (m.choose t * q ^ t) (q ^ m) (q ^ m - (q - 1) ^ t * q ^ (m - t))
      (m.choose t * (q.choose 2) ^ t * q ^ (m - t)) (mrPDA m q t) := by
  have hq_pos : 0 < q := by omega
  have hlt : (q - 1) ^ t * q ^ (m - t) < q ^ m := by
    calc (q - 1) ^ t * q ^ (m - t) < q ^ t * q ^ (m - t) :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega : q - 1 < q) (by omega))
            (pow_pos hq_pos (m - t))
      _ = q ^ m := by rw [← pow_add, Nat.add_sub_of_le htm]
  let eS := Fintype.equivFinOfCardEq (card_mrLabel m q t)
  rw [isPDA_iff]
  refine ⟨mul_pos (Nat.choose_pos htm) (pow_pos hq_pos t), pow_pos hq_pos m,
    Nat.sub_pos_of_lt hlt,
    mul_pos (mul_pos (Nat.choose_pos htm) (pow_pos (Nat.choose_pos hq) t)) (pow_pos hq_pos (m - t)),
    card_mrUsers hq_pos htm, by simp, fun u ↦ ?_, fun idx ↦ ?_, fun w₁ w₂ u₁ u₂ idx hne h1 h2 ↦ ?_⟩
  · rw [← mrCandidatePDA_card_star_col u]; congr 1; ext w; simp [mrPDA]
  · have hcnt := mrCandidatePDA_card_msg_eq m q t (eS.symm idx)
    obtain ⟨⟨w, u⟩, hwu⟩ := Finset.card_pos.mp (hcnt ▸ pow_pos (by decide : 0 < 2) t)
    exact ⟨w, u, by simp [mrPDA, eS, (Finset.mem_filter.mp hwu).2]⟩
  · simp only [mrPDA, Matrix.of_apply, PDAEntry.map_eq_msg_iff] at h1 h2
    obtain ⟨s₁, hs1, rfl⟩ := h1; obtain ⟨s₂, hs2, hs_eq⟩ := h2
    have hss : s₁ = s₂ := (Fintype.equivFinOfCardEq (card_mrLabel m q t)).injective hs_eq.symm
    obtain ⟨hw_ne, hu_ne, hst1, hst2⟩ := mrCandidatePDA_c3 m q t hne hs1 (hss ▸ hs2)
    exact ⟨hw_ne, hu_ne, by simp [mrPDA, hst1], by simp [mrPDA, hst2]⟩

/-- Uniform coded multicasting gain `2 ^ t` of `mrPDA m q t`: every multicast message serves
exactly `2 ^ t` user-packet pairs, and `K * (F - Z) / S = 2 ^ t`. -/
theorem mrPDA_codedGain_eq {m q t : ℕ} (htm : t ≤ m) (hq : 2 ≤ q) :
    (∀ s : Fin (m.choose t * (q.choose 2) ^ t * q ^ (m - t)),
      #(Finset.univ.filter fun wu : (Fin m → Fin q) ×
        ↥(BlockDesign.completeTransverseBlocks m q t) ↦ mrPDA m q t wu.1 wu.2 = .msg s) =
        2 ^ t) ∧
      (m.choose t * q ^ t) * (q ^ m - (q ^ m - (q - 1) ^ t * q ^ (m - t))) /
          (m.choose t * (q.choose 2) ^ t * q ^ (m - t)) = 2 ^ t := by
  let eS := Fintype.equivFinOfCardEq (card_mrLabel m q t)
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [← mrCandidatePDA_card_msg_eq m q t (eS.symm s)]
    congr 1; ext ⟨w, u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mrPDA, Matrix.of_apply,
      PDAEntry.map_eq_msg_iff]
    exact ⟨fun ⟨a, ha, he⟩ ↦ eS.injective (he.trans (eS.apply_symm_apply s).symm) ▸ ha,
      fun h ↦ ⟨eS.symm s, h, eS.apply_symm_apply s⟩⟩
  · have hle : (q - 1) ^ t * q ^ (m - t) ≤ q ^ m := by
      calc (q - 1) ^ t * q ^ (m - t) ≤ q ^ t * q ^ (m - t) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le q 1) t)
        _ = q ^ m := by rw [← pow_add, Nat.add_sub_of_le htm]
    have hS_pos : 0 < m.choose t * (q.choose 2) ^ t * q ^ (m - t) :=
      mul_pos (mul_pos (Nat.choose_pos htm) (pow_pos (Nat.choose_pos hq) t))
        (pow_pos (by omega) (m - t))
    have hmul : (m.choose t * q ^ t) * ((q - 1) ^ t * q ^ (m - t)) =
        2 ^ t * (m.choose t * (q.choose 2) ^ t * q ^ (m - t)) := by
      calc (m.choose t * q ^ t) * ((q - 1) ^ t * q ^ (m - t))
          = m.choose t * (q * (q - 1)) ^ t * q ^ (m - t) := by rw [mul_pow]; ring
        _ = m.choose t * (q.choose 2 * 2) ^ t * q ^ (m - t) := by rw [choose_two_mul_two]
        _ = 2 ^ t * (m.choose t * (q.choose 2) ^ t * q ^ (m - t)) := by rw [mul_pow]; ring
    rw [Nat.sub_sub_self hle, hmul, Nat.mul_div_cancel _ hS_pos]

/-- Transmission-load algebraic identity for the Muralidhar--Rajan scheme:
`S / q ^ m = q ^ (m - t) * (q.choose 2) ^ t * m.choose t / q ^ m =
m.choose t * ((q - 1) / 2) ^ t`. -/
theorem mrLoad_eq {m q t : ℕ} (htm : t ≤ m) (hq : 2 ≤ q) :
    ((m.choose t * (q.choose 2) ^ t * q ^ (m - t) : ℕ) : ℝ) / ((q ^ m : ℕ) : ℝ) =
      ((q ^ (m - t) : ℕ) : ℝ) * ((q.choose 2 : ℕ) : ℝ) ^ t * (m.choose t : ℝ) /
        ((q ^ m : ℕ) : ℝ) ∧
    ((q ^ (m - t) : ℕ) : ℝ) * ((q.choose 2 : ℕ) : ℝ) ^ t * (m.choose t : ℝ) /
        ((q ^ m : ℕ) : ℝ) =
      (m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t := by
  refine ⟨by push_cast; ring, ?_⟩
  have hqm_ne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  have hch2_real : ((q.choose 2 : ℕ) : ℝ) = (q : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) := by
    have hc : ((q.choose 2 : ℕ) : ℝ) * 2 = (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast choose_two_mul_two q
    linarith
  have hpow_m : (q : ℝ) ^ (m - t) * (q : ℝ) ^ t = (q : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel htm]
  push_cast; rw [hch2_real, mul_pow]
  calc (q : ℝ) ^ (m - t) * ((q : ℝ) ^ t * (((q - 1 : ℕ) : ℝ) / 2) ^ t) * (m.choose t : ℝ) /
        (q : ℝ) ^ m
      = ((q : ℝ) ^ (m - t) * (q : ℝ) ^ t) * ((m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t) /
          (q : ℝ) ^ m := by ring
    _ = (q : ℝ) ^ m * ((m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t) / (q : ℝ) ^ m := by
          rw [hpow_m]
    _ = (m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t := mul_div_cancel_left₀ _ hqm_ne

/-- Explicit `q ^ m`-division Muralidhar--Rajan MACC scheme on the cross-resolvable access topology
`BlockDesign.completeTransverseBlocks m q t`. -/
@[nolint defsWithUnderscore]
noncomputable def mrMACCScheme {m q t N : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hq : 2 ≤ q)
    (hN : 0 < N) (A : Type*) [AddCommGroup A] :
    MACCScheme t (m.choose t * q ^ t) (m * q) N (q ^ m)
      (Subtype.val : ↥(BlockDesign.completeTransverseBlocks m q t) → Finset (Fin m × Fin q)) A :=
  have hP := isPDA_mrPDA ht htm hq
  maccSchemeOfThreeArrays (mrNodePlacement m q) (mrPDA m q t)
    (by simp) hP.card_col hP.card_row hP.pos_K hN hP.pos_F
    (fun u ↦ (BlockDesign.mem_completeTransverseBlocks_iff.mp u.2).1)
    (mrPDA_eq_star_iff m q t) (fun j₁ j₂ u₁ u₂ s ↦ hP.c3)

/-- Memory-load realization `(M, R) = (N / q, m.choose t * ((q - 1) / 2) ^ t)` of
`mrMACCScheme`. -/
theorem mrMACCScheme_realizes {m q t N : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hq : 2 ≤ q)
    (hN : 0 < N) (A : Type*) [AddCommGroup A] :
    (mrMACCScheme ht htm hq hN A).Realizes
      ((N : ℝ) / (q : ℝ)) ((m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t) := by
  have hm : 1 ≤ m := ht.trans htm
  have hP := isPDA_mrPDA ht htm hq
  have hbase := maccSchemeOfThreeArrays_realizes (L := t) (N := N) (Z_node := q ^ (m - 1))
    (mrNodePlacement m q) (mrPDA m q t)
    (by simp : Fintype.card (Fin m × Fin q) = m * q) hP.card_col hP.card_row hP.pos_K hN hP.pos_F
    (fun u ↦ (BlockDesign.mem_completeTransverseBlocks_iff.mp u.2).1)
    (fun x ↦ (mrNodePlacement_card_col hm hq x).le)
    (mrPDA_eq_star_iff m q t) (fun j₁ j₂ u₁ u₂ s ↦ hP.c3) (A := A)
  have hmem_eq : ((q ^ (m - 1) : ℕ) : ℝ) / ((q ^ m : ℕ) : ℝ) * (N : ℝ) = (N : ℝ) / (q : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqm1_ne : (q : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hq_ne
    have hqm_split : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ (m - 1) * (q : ℝ) := by
      push_cast; conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hqm_split]; push_cast; field_simp
  have hload_eq := (mrLoad_eq htm hq).1.trans (mrLoad_eq htm hq).2
  change (mrMACCScheme ht htm hq hN A).Realizes _ _ at hbase
  rwa [hmem_eq, hload_eq] at hbase

/-- Muralidhar--Rajan cross-resolvable MACC achievability theorem: for any integers `1 ≤ t ≤ m`,
`2 ≤ q`, and `0 < N`, `OA(m, q, m)` generates a `t-(q ^ m, q ^ (m - 1), m * q, m, q ^ (m - t))`
cross-resolvable design and an exact `q ^ m`-division `(t, m.choose t * q ^ t, m * q, M, N)` MACC
scheme realizing `M = N / q` and `R = q ^ (m - t) * (q.choose 2) ^ t * m.choose t / q ^ m =
m.choose t * ((q - 1) / 2) ^ t` with coded multicasting gain `2 ^ t`. -/
theorem lemma_mr_scheme_achievable {m q t N : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hq : 2 ≤ q)
    (hN : 0 < N) :
    BlockDesign.IsTCrossResolvable t (q ^ m) (q ^ (m - 1)) (m * q) m (q ^ (m - t)) Prod.fst
        (BlockDesign.oaToBlocks (Matrix.fullCartesianOA (Fin m) (Fin q))) ∧
      IsExactMACCAchievable t (m.choose t * q ^ t) (m * q) N
        (Subtype.val : ↥(BlockDesign.completeTransverseBlocks m q t) → Finset (Fin m × Fin q))
        ((N : ℝ) / (q : ℝ)) ((m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t) ∧
      ((q ^ (m - t) : ℕ) : ℝ) * ((q.choose 2 : ℕ) : ℝ) ^ t * (m.choose t : ℝ) /
          ((q ^ m : ℕ) : ℝ) =
        (m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t ∧
      (m.choose t * q ^ t) * (q ^ m - (q ^ m - (q - 1) ^ t * q ^ (m - t))) /
          (m.choose t * (q.choose 2) ^ t * q ^ (m - t)) = 2 ^ t :=
  ⟨isTCrossResolvable_fullCartesianOA ht htm hq,
    IsExactMACCAchievable.of_scheme (mrMACCScheme ht htm hq hN (ZMod 2))
      (mrMACCScheme_realizes ht htm hq hN (ZMod 2)),
    (mrLoad_eq htm hq).2, (mrPDA_codedGain_eq htm hq).2⟩

/-! ### 2. Load and subpacketization comparison against the `t`-GDD MACC scheme -/

/-- Boundary disproof at `m = 2, t = 1`: `2 ^ 1 = 2 = Nat.choose 2 1`, so `2 ^ t < m.choose t`
fails when `m = 2` and `t = 1`. -/
theorem not_two_pow_lt_choose_two_one : ¬ (2 ^ 1 < Nat.choose 2 1) := by decide

/-- Boundary equality of loads at `m = 2, t = 1`: `(q - 1) ^ 1` equals
`Nat.choose 2 1 * ((q - 1) / 2) ^ 1`, refuting strict load improvement at `(m, t) = (2, 1)`. -/
theorem not_load_tGDD_lt_load_mr_two_one (q : ℕ) :
    ¬ (((q - 1 : ℕ) : ℝ) ^ 1 < (Nat.choose 2 1 : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ 1) := by
  rw [show (Nat.choose 2 1 : ℝ) = 2 by norm_num]; intro hlt; linarith

private lemma two_pow_lt_central_binom : ∀ t ≥ 2, 2 ^ t < (2 * t).choose t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk1 : 1 ≤ k := by omega
      have h1 : (2 * (k + 1)).choose (k + 1) =
          (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
        simpa [Nat.mul_add] using Nat.choose_succ_succ (2 * k + 1) k
      have h2 : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
        Nat.choose_succ_succ (2 * k) k
      have h3 : (2 * k).choose k ≤ (2 * k + 1).choose k := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [Nat.choose_succ_succ (2 * (j + 1)) j]; exact Nat.le_add_left _ _
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

/-- Sharp strict binomial inequality: for `3 ≤ m`, `1 ≤ t`, and `2 * t ≤ m`,
`2 ^ t < m.choose t`. -/
theorem two_pow_lt_choose_of_le_half {m t : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (h2t : 2 * t ≤ m) :
    2 ^ t < m.choose t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [pow_one, Nat.choose_one_right]; omega
  · exact (two_pow_lt_central_binom t ht2).trans_le (Nat.choose_le_choose t h2t)

/-- Non-strict binomial inequality: for all `1 ≤ t` and `2 * t ≤ m`, `2 ^ t ≤ m.choose t`. -/
theorem two_pow_le_choose_of_le_half {m t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ m) :
    2 ^ t ≤ m.choose t := by
  by_cases hm : 3 ≤ m
  · exact (two_pow_lt_choose_of_le_half hm ht h2t).le
  · obtain ⟨rfl, rfl⟩ : m = 2 ∧ t = 1 := by omega
    decide

/-- Non-strict load inequality `(q - 1) ^ t ≤ m.choose t * ((q - 1) / 2) ^ t` and load ratio
`(q - 1) ^ t / (m.choose t * ((q - 1) / 2) ^ t) = 2 ^ t / m.choose t ≤ 1` for all `1 ≤ t`,
`2 * t ≤ m`, and `2 ≤ q`. -/
theorem load_tGDD_le_load_mr {m t q : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ m) (hq : 2 ≤ q) :
    ((q - 1 : ℕ) : ℝ) ^ t ≤ (m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t ∧
      ((q - 1 : ℕ) : ℝ) ^ t / ((m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t) =
        (2 : ℝ) ^ t / (m.choose t : ℝ) ∧
      (2 : ℝ) ^ t / (m.choose t : ℝ) ≤ 1 := by
  have hle_real : (2 : ℝ) ^ t ≤ (m.choose t : ℝ) := by
    exact_mod_cast two_pow_le_choose_of_le_half ht h2t
  have hch_pos : (0 : ℝ) < (m.choose t : ℝ) := lt_of_lt_of_le (by positivity) hle_real
  have hhalf_pos : (0 : ℝ) < (((q - 1 : ℕ) : ℝ) / 2) ^ t :=
    pow_pos (half_pos (Nat.cast_pos.mpr (by omega))) t
  have hlhs : ((q - 1 : ℕ) : ℝ) ^ t = (2 : ℝ) ^ t * (((q - 1 : ℕ) : ℝ) / 2) ^ t := by
    rw [← mul_pow]; congr 1; ring
  refine ⟨by rw [hlhs]; exact mul_le_mul_of_nonneg_right hle_real hhalf_pos.le,
    by rw [hlhs]; exact mul_div_mul_right ((2 : ℝ) ^ t) (m.choose t : ℝ) hhalf_pos.ne',
    (div_le_one hch_pos).mpr hle_real⟩

/-- Strict load inequality `(q - 1) ^ t < m.choose t * ((q - 1) / 2) ^ t` and load ratio
`(q - 1) ^ t / (m.choose t * ((q - 1) / 2) ^ t) = 2 ^ t / m.choose t < 1` for all `3 ≤ m`,
`1 ≤ t`, `2 * t ≤ m`, and `2 ≤ q`. -/
theorem load_tGDD_lt_load_mr {m t q : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (h2t : 2 * t ≤ m)
    (hq : 2 ≤ q) :
    ((q - 1 : ℕ) : ℝ) ^ t < (m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t ∧
      ((q - 1 : ℕ) : ℝ) ^ t / ((m.choose t : ℝ) * (((q - 1 : ℕ) : ℝ) / 2) ^ t) =
        (2 : ℝ) ^ t / (m.choose t : ℝ) ∧
      (2 : ℝ) ^ t / (m.choose t : ℝ) < 1 := by
  have hlt_real : (2 : ℝ) ^ t < (m.choose t : ℝ) := by
    exact_mod_cast two_pow_lt_choose_of_le_half hm ht h2t
  have hch_pos : (0 : ℝ) < (m.choose t : ℝ) := lt_trans (by positivity) hlt_real
  have hhalf_pos : (0 : ℝ) < (((q - 1 : ℕ) : ℝ) / 2) ^ t :=
    pow_pos (half_pos (Nat.cast_pos.mpr (by omega))) t
  have hlhs : ((q - 1 : ℕ) : ℝ) ^ t = (2 : ℝ) ^ t * (((q - 1 : ℕ) : ℝ) / 2) ^ t := by
    rw [← mul_pow]; congr 1; ring
  exact ⟨by rw [hlhs]; exact mul_lt_mul_of_pos_right hlt_real hhalf_pos,
    (load_tGDD_le_load_mr ht h2t hq).2.1, (div_lt_one hch_pos).mpr hlt_real⟩

/-- Subpacketization reduction factor `1 / q` (`q ^ (m - 1) < q ^ m` and `q * q ^ (m - 1) = q ^ m`)
for `1 ≤ m` and `2 ≤ q`. -/
theorem subpacketization_tGDD_lt_mr {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    q ^ (m - 1) < q ^ m ∧ q * q ^ (m - 1) = q ^ m := by
  have hmul : q * q ^ (m - 1) = q ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  refine ⟨?_, hmul⟩
  calc q ^ (m - 1) = 1 * q ^ (m - 1) := (one_mul _).symm
    _ < q * q ^ (m - 1) := Nat.mul_lt_mul_of_pos_right hq (pow_pos (by omega) (m - 1))
    _ = q ^ m := hmul

/-- Joint intended-domain non-vacuity witness at `(m, t, q, N) = (4, 2, 2, 6)` (`K = 24` users,
`Γ = 8` cache-nodes, `F = 16`, `M = 3`, Muralidhar--Rajan load `3 / 2`, `t`-GDD load `1 < 3 / 2`,
`t`-GDD subpacketization `8 < 16`, and coded multicasting gain `4`). -/
theorem mrScheme_joint_nonvacuity :
    BlockDesign.IsTCrossResolvable 2 16 8 8 4 4 Prod.fst
        (BlockDesign.oaToBlocks (Matrix.fullCartesianOA (Fin 4) (Fin 2))) ∧
      IsExactMACCAchievable 2 24 8 6
        (Subtype.val : ↥(BlockDesign.completeTransverseBlocks 4 2 2) → Finset (Fin 4 × Fin 2))
        (3 : ℝ) ((3 : ℝ) / 2) ∧
      (1 : ℝ) < (3 : ℝ) / 2 ∧
      8 < 16 := by
  have hmr := lemma_mr_scheme_achievable (m := 4) (q := 2) (t := 2) (N := 6)
    (by decide) (by decide) (by decide) (by decide)
  have hlt := (load_tGDD_lt_load_mr (m := 4) (t := 2) (q := 2)
    (by decide) (by decide) (by decide) (by decide)).1
  have hsub := (subpacketization_tGDD_lt_mr (m := 4) (q := 2) (by decide) (by decide)).1
  have hK : Nat.choose 4 2 * 2 ^ 2 = 24 := by decide
  have hM : ((6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  have hR : (Nat.choose 4 2 : ℝ) * (((2 - 1 : ℕ) : ℝ) / 2) ^ 2 = (3 : ℝ) / 2 := by
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  refine ⟨by simpa using hmr.1, ?_, ?_, hsub⟩
  · have hach := hmr.2.1; rwa [hK, show 4 * 2 = 8 by decide, hM, hR] at hach
  · rw [hR] at hlt; simpa using hlt

end Papers.arxiv_2310_20239
