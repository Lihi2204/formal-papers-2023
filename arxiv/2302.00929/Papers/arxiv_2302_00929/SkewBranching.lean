module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A hook formula for
   eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1), https://arxiv.org/abs/2302.00929v1.
   Original paper copyright (c) 2023 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or copyright holder is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.YoungIdempotent
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Skew Standard Tableaux, Outer-Corner Recursion, and Iterated Branching Rules

This module formalizes the combinatorial and representation-theoretic preliminaries from Section 2
of Mahdi Ebrahimi, *A hook formula for eigenvalues of $k$-point fixing graph*
(`arXiv:2302.00929v1`, `main.tex`, lines 128--171) under standard
Lean axioms, inside `namespace Papers.arxiv_2302_00929`:

1. **Boundary evaluations and outer-corner recursion for skew standard Young tableaux**:
   emptiness outside containment (`isEmpty_skewStandardYoungTableau_of_not_le`), cardinality
   collapse when $|\mu| = |\lambda|$ (`card_skewStandardYoungTableau_of_card_eq`,
   `card_skewStandardYoungTableau_of_card_eq_of_ne`), identification of
   $\mathrm{SYT}(\lambda / \bot)$ with straight standard Young tableaux
   (`card_skewStandardYoungTableau_bot`), and the outer-corner deletion recursion
   (`card_skewStandardYoungTableau_eq_sum_corners`)
   $$f^{\lambda / \mu} = \sum_{c \in \mathcal{C}(\lambda)} f^{(\lambda \setminus \{c\}) / \mu}$$
   for $|\mu| < |\lambda|$.
2. **One-step and iterated branching rules for $S_n \downarrow S_m$ and hook-length dimensions**:
   the corner-erasure character sum for $S_{n+1} \downarrow S_n$
   (`spechtChar_finCastSuccHom_eq_sum_corners`), the iterated branching character decomposition
   along any embedding $e : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$ ($m \le n$)
   (`spechtChar_embedOfEmbedding_eq_sum`, `spechtChar_embedOfEmbedding_eq_sum_filter`), the skew
   dimension recurrence
   $f^\lambda = \sum_{\mu \vdash m,\, \mu \subseteq \lambda} f^{\lambda / \mu} f^\mu$
   (`standardCount_ofPartition_eq_sum_skew_mul`), `FDRep` direct-sum decompositions over
   $\mathbb{Q}$ and $\mathbb{C}$ (`nonempty_iso_res_spechtModule_embedOfEmbedding`,
   `nonempty_iso_res_spechtModuleℂ_embedOfEmbedding`), and the Frame--Robinson--Thrall hook-length
   dimension formulas (`finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength`,
   `standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength`).

## Main declarations

- `card_skewStandardYoungTableau_eq_sum_corners`: outer-corner recursion for skew standard
  Young tableaux.
- `spechtChar_finCastSuccHom_eq_sum_corners`, `spechtChar_embedOfEmbedding_eq_sum`,
  `spechtChar_embedOfEmbedding_eq_sum_filter`, `standardCount_ofPartition_eq_sum_skew_mul`:
  one-step and iterated branching character and dimension identities.
- `nonempty_iso_res_spechtModule_embedOfEmbedding`,
  `nonempty_iso_res_spechtModuleℂ_embedOfEmbedding`: iterated branching decompositions.
- `finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength`,
  `standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength`: hook-length dimensions.

## Source correspondence

- `main.tex`, Section 2:
  -  (lines 131--136): `spechtChar_finCastSuccHom_eq_sum_corners`.
  -  (lines 138--153): `card_skewStandardYoungTableau_eq_sum_corners`,
    `spechtChar_embedOfEmbedding_eq_sum`, `spechtChar_embedOfEmbedding_eq_sum_filter`,
    `standardCount_ofPartition_eq_sum_skew_mul`, `nonempty_iso_res_spechtModule_embedOfEmbedding`,
    `nonempty_iso_res_spechtModuleℂ_embedOfEmbedding`.
  -  (lines 166--170): `finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength`,
    `standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00929

open CategoryTheory TauCeti
open scoped BigOperators Nat

/-! ### 1. Outer-Corner Recursion and Boundary Identities for Skew Standard Tableaux -/

section SkewOuterCorners

private def maxSkewCell {μ lam : YoungDiagram} (hlt : μ.card < lam.card)
    (T : SkewStandardYoungTableau μ lam) : ℕ × ℕ :=
  (T.labeling.symm ⟨lam.card - μ.card - 1, by omega⟩).1

private theorem maxSkewCell_mem_sdiff {μ lam : YoungDiagram} (hlt : μ.card < lam.card)
    (T : SkewStandardYoungTableau μ lam) : maxSkewCell hlt T ∈ lam.cells \ μ.cells :=
  (T.labeling.symm ⟨lam.card - μ.card - 1, by omega⟩).2

private theorem apply_maxSkewCell {μ lam : YoungDiagram} (hlt : μ.card < lam.card)
    (T : SkewStandardYoungTableau μ lam) :
    (T ⟨maxSkewCell hlt T, maxSkewCell_mem_sdiff hlt T⟩).val + 1 = lam.card - μ.card := by
  have hcell : (⟨maxSkewCell hlt T, maxSkewCell_mem_sdiff hlt T⟩ : ↥(lam.cells \ μ.cells)) =
      T.labeling.symm ⟨lam.card - μ.card - 1, by omega⟩ := rfl
  rw [hcell, ← SkewStandardYoungTableau.labeling_apply, Equiv.apply_symm_apply]
  dsimp only; omega

private theorem isCorner_maxSkewCell {μ lam : YoungDiagram} (hlt : μ.card < lam.card)
    (T : SkewStandardYoungTableau μ lam) : lam.IsCorner (maxSkewCell hlt T) := by
  have hsdiff := maxSkewCell_mem_sdiff hlt T
  obtain ⟨hlam, hμ⟩ := Finset.mem_sdiff.mp hsdiff
  have hmax := apply_maxSkewCell hlt T
  refine (YoungDiagram.isCorner_def lam _).mpr ⟨hlam, fun hr ↦ ?_, fun hb ↦ ?_⟩
  · have hr_s : ((maxSkewCell hlt T).1, (maxSkewCell hlt T).2 + 1) ∈ lam.cells \ μ.cells :=
      Finset.mem_sdiff.mpr ⟨hr, fun hm ↦ hμ (μ.up_left_mem le_rfl (Nat.le_succ _) hm)⟩
    have := Fin.lt_def.mp (T.row_strict ⟨_, hsdiff⟩ ⟨_, hr_s⟩ rfl (Nat.lt_succ_self _))
    have := (T ⟨_, hr_s⟩).isLt; omega
  · have hb_s : ((maxSkewCell hlt T).1 + 1, (maxSkewCell hlt T).2) ∈ lam.cells \ μ.cells :=
      Finset.mem_sdiff.mpr ⟨hb, fun hm ↦ hμ (μ.up_left_mem (Nat.le_succ _) le_rfl hm)⟩
    have := Fin.lt_def.mp (T.col_strict ⟨_, hsdiff⟩ ⟨_, hb_s⟩ rfl (Nat.lt_succ_self _))
    have := (T ⟨_, hb_s⟩).isLt; omega

private theorem maxSkewCell_eq_iff {μ lam : YoungDiagram} (hlt : μ.card < lam.card)
    (T : SkewStandardYoungTableau μ lam) {c : ℕ × ℕ} (hc : c ∈ lam.cells \ μ.cells) :
    maxSkewCell hlt T = c ↔ (T ⟨c, hc⟩).val + 1 = lam.card - μ.card := by
  refine ⟨fun h ↦ h ▸ apply_maxSkewCell hlt T, fun h ↦ ?_⟩
  have heq : T.labeling ⟨c, hc⟩ = T.labeling ⟨maxSkewCell hlt T, maxSkewCell_mem_sdiff hlt T⟩ :=
    Fin.ext (by
      simp only [SkewStandardYoungTableau.labeling_apply]
      have := apply_maxSkewCell hlt T
      omega)
  exact (congrArg Subtype.val (T.labeling.injective heq)).symm

private theorem le_erase_of_isCorner_of_notMem {μ lam : YoungDiagram} {c : ℕ × ℕ}
    (hle : μ ≤ lam) (hc : lam.IsCorner c) (hcμ : c ∉ μ) : μ ≤ lam.erase c :=
  fun _ hd ↦ hc.mem_erase_iff.mpr ⟨hle hd, fun hdc ↦ hcμ (hdc ▸ hd)⟩

private def castEraseCell {μ lam : YoungDiagram} {c : ℕ × ℕ}
    (d : ↥((lam.erase c).cells \ μ.cells)) : ↥(lam.cells \ μ.cells) :=
  ⟨d.1, Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_of_mem_erase (Finset.mem_sdiff.mp d.2).1,
    (Finset.mem_sdiff.mp d.2).2⟩⟩

private theorem restrictSkew_lt {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hcμ : c ∉ μ) (T : SkewStandardYoungTableau μ lam)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩⟩).val + 1 = lam.card - μ.card)
    (d : ↥((lam.erase c).cells \ μ.cells)) :
    (T (castEraseCell d)).val < (lam.erase c).card - μ.card := by
  have hd_ne : d.1 ≠ c := (hc.mem_erase_iff.mp (Finset.mem_sdiff.mp d.2).1).2
  have hcard := hc.card_erase
  have hle_c : μ.card ≤ (lam.erase c).card :=
    Finset.card_le_card (le_erase_of_isCorner_of_notMem T.le hc hcμ)
  have hisLt := (T (castEraseCell d)).isLt
  rcases Nat.lt_or_ge (T (castEraseCell d)).val ((lam.erase c).card - μ.card) with h | h
  · exact h
  · have hfeq : T.labeling (castEraseCell d) =
        T.labeling ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩⟩ :=
      Fin.ext (by simp only [SkewStandardYoungTableau.labeling_apply]; omega)
    exact absurd (congrArg Subtype.val (T.labeling.injective hfeq)) hd_ne

private def restrictSkewFun {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hcμ : c ∉ μ) (T : SkewStandardYoungTableau μ lam)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩⟩).val + 1 = lam.card - μ.card)
    (d : ↥((lam.erase c).cells \ μ.cells)) : Fin ((lam.erase c).card - μ.card) :=
  ⟨(T (castEraseCell d)).val, restrictSkew_lt hc hcμ T hT d⟩

private theorem restrictSkewFun_bijective {μ lam : YoungDiagram} {c : ℕ × ℕ}
    (hc : lam.IsCorner c) (hcμ : c ∉ μ) (T : SkewStandardYoungTableau μ lam)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩⟩).val + 1 = lam.card - μ.card) :
    Function.Bijective (restrictSkewFun hc hcμ T hT) := by
  have hle_er := le_erase_of_isCorner_of_notMem T.le hc hcμ
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun d₁ d₂ h ↦ ?_,
    by rw [Fintype.card_coe, Finset.card_sdiff_of_subset hle_er, Fintype.card_fin]⟩
  have hval := congrArg Fin.val h
  dsimp only [restrictSkewFun] at hval
  have hinj := T.labeling.injective (Fin.ext hval)
  exact Subtype.ext (show (castEraseCell d₁).1 = (castEraseCell d₂).1 from
    congrArg Subtype.val hinj)

private noncomputable def restrictSkew {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hcμ : c ∉ μ) (T : SkewStandardYoungTableau μ lam)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩⟩).val + 1 = lam.card - μ.card) :
    SkewStandardYoungTableau μ (lam.erase c) where
  le := le_erase_of_isCorner_of_notMem T.le hc hcμ
  labeling := Equiv.ofBijective _ (restrictSkewFun_bijective hc hcμ T hT)
  row_strict' a b hi hj := Fin.lt_def.mpr (Fin.lt_def.mp (T.row_strict
    (castEraseCell a) (castEraseCell b) hi hj))
  col_strict' a b hj hi := Fin.lt_def.mpr (Fin.lt_def.mp (T.col_strict
    (castEraseCell a) (castEraseCell b) hj hi))

private theorem restrictSkew_apply_val {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hcμ : c ∉ μ) (T : SkewStandardYoungTableau μ lam)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩⟩).val + 1 = lam.card - μ.card)
    (d : ↥((lam.erase c).cells \ μ.cells)) :
    (restrictSkew hc hcμ T hT d).val = (T (castEraseCell d)).val :=
  congrArg Fin.val (Equiv.ofBijective_apply _ (restrictSkewFun_bijective hc hcμ T hT) d)

private def toEraseCell {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (d : ↥(lam.cells \ μ.cells)) (hd : d.1 ≠ c) : ↥((lam.erase c).cells \ μ.cells) :=
  ⟨d.1, Finset.mem_sdiff.mpr ⟨hc.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp d.2).1, hd⟩,
    (Finset.mem_sdiff.mp d.2).2⟩⟩

private def extendSkewFun {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (S : SkewStandardYoungTableau μ (lam.erase c))
    (d : ↥(lam.cells \ μ.cells)) : Fin (lam.card - μ.card) :=
  have hcard := hc.card_erase
  have hle_c : μ.card ≤ (lam.erase c).card := Finset.card_le_card S.le
  if hd : d.1 = c then ⟨lam.card - μ.card - 1, by omega⟩
  else ⟨(S (toEraseCell hc d hd)).val, by have := (S (toEraseCell hc d hd)).isLt; omega⟩

private theorem extendSkewFun_bijective {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (S : SkewStandardYoungTableau μ (lam.erase c)) :
    Function.Bijective (extendSkewFun hc S) := by
  have hle_lam : μ ≤ lam := S.le.trans (lam.erase_le c)
  have hcard := hc.card_erase
  have hle_c : μ.card ≤ (lam.erase c).card := Finset.card_le_card S.le
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun d₁ d₂ h ↦ ?_,
    by rw [Fintype.card_coe, Finset.card_sdiff_of_subset hle_lam, Fintype.card_fin]⟩
  have hval := congrArg Fin.val h
  by_cases hd₁ : d₁.1 = c <;> by_cases hd₂ : d₂.1 = c
  · exact Subtype.ext (hd₁.trans hd₂.symm)
  · simp only [extendSkewFun, hd₁, hd₂, ↓reduceDIte] at hval
    have := (S (toEraseCell hc d₂ hd₂)).isLt; omega
  · simp only [extendSkewFun, hd₁, hd₂, ↓reduceDIte] at hval
    have := (S (toEraseCell hc d₁ hd₁)).isLt; omega
  · simp only [extendSkewFun, hd₁, hd₂, ↓reduceDIte] at hval
    have hinj := S.labeling.injective (Fin.ext hval)
    exact Subtype.ext (show (toEraseCell hc d₁ hd₁).1 = (toEraseCell hc d₂ hd₂).1 from
      congrArg Subtype.val hinj)

private noncomputable def extendSkew {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (S : SkewStandardYoungTableau μ (lam.erase c)) : SkewStandardYoungTableau μ lam where
  le := S.le.trans (lam.erase_le c)
  labeling := Equiv.ofBijective _ (extendSkewFun_bijective hc S)
  row_strict' a b hi hj := by
    have hcard := hc.card_erase; have hle_c := Finset.card_le_card S.le
    have ha : a.1 ≠ c := fun hac ↦ hc.right_notMem
      (hac ▸ hi ▸ lam.up_left_mem le_rfl hj (Finset.mem_sdiff.mp b.2).1)
    rw [Fin.lt_def]; change (extendSkewFun hc S a).val < (extendSkewFun hc S b).val
    by_cases hb : b.1 = c <;> simp only [extendSkewFun, ha, hb, ↓reduceDIte]
    · have := (S (toEraseCell hc a ha)).isLt; omega
    · exact Fin.lt_def.mp (S.row_strict _ _ hi hj)
  col_strict' a b hj hi := by
    have hcard := hc.card_erase; have hle_c := Finset.card_le_card S.le
    have ha : a.1 ≠ c := fun hac ↦ hc.below_notMem
      (hac ▸ hj ▸ lam.up_left_mem hi le_rfl (Finset.mem_sdiff.mp b.2).1)
    rw [Fin.lt_def]; change (extendSkewFun hc S a).val < (extendSkewFun hc S b).val
    by_cases hb : b.1 = c <;> simp only [extendSkewFun, ha, hb, ↓reduceDIte]
    · have := (S (toEraseCell hc a ha)).isLt; omega
    · exact Fin.lt_def.mp (S.col_strict _ _ hj hi)

private theorem extendSkew_apply_val {μ lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (S : SkewStandardYoungTableau μ (lam.erase c)) (d : ↥(lam.cells \ μ.cells)) :
    (extendSkew hc S d).val = (extendSkewFun hc S d).val :=
  congrArg Fin.val (Equiv.ofBijective_apply _ (extendSkewFun_bijective hc S) d)

private noncomputable def skewCornerFiberEquiv {μ lam : YoungDiagram} (hlt : μ.card < lam.card)
    {c : ℕ × ℕ} (hc : lam.IsCorner c) (hcμ : c ∉ μ) :
    {T : SkewStandardYoungTableau μ lam // maxSkewCell hlt T = c} ≃
      SkewStandardYoungTableau μ (lam.erase c) :=
  have hcs : c ∈ lam.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hc.mem, hcμ⟩
  (Equiv.subtypeEquivRight fun T ↦ maxSkewCell_eq_iff hlt T hcs).trans
    { toFun := fun T ↦ restrictSkew hc hcμ T.1 T.2
      invFun := fun S ↦ ⟨extendSkew hc S, by
        have := hc.card_erase; have := Finset.card_le_card S.le
        rw [extendSkew_apply_val]; simp only [extendSkewFun, ↓reduceDIte]; omega⟩
      left_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| SkewStandardYoungTableau.ext fun d ↦ Fin.ext <| by
        rw [extendSkew_apply_val]
        by_cases hd : d.1 = c
        · have hdc : d = ⟨c, hcs⟩ := Subtype.ext hd
          simp only [extendSkewFun, hd, ↓reduceDIte]; rw [hdc]; omega
        · simp only [extendSkewFun, hd, ↓reduceDIte]
          exact restrictSkew_apply_val hc hcμ T hT _
      right_inv := fun S ↦ SkewStandardYoungTableau.ext fun d ↦ Fin.ext <| by
        have hd_ne : d.1 ≠ c := (hc.mem_erase_iff.mp (Finset.mem_sdiff.mp d.2).1).2
        rw [restrictSkew_apply_val, extendSkew_apply_val]
        simp only [castEraseCell, extendSkewFun, hd_ne, ↓reduceDIte, toEraseCell] }

/-- When $\mu \not\le \lambda$, the type of standard tableaux of skew shape $\lambda / \mu$ is
empty. -/
theorem isEmpty_skewStandardYoungTableau_of_not_le {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    IsEmpty (SkewStandardYoungTableau μ lam) :=
  ⟨fun T ↦ h T.le⟩

/-- When $\mu \not\le \lambda$, there are $0$ standard tableaux of skew shape $\lambda / \mu$. -/
theorem card_skewStandardYoungTableau_of_not_le {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    Fintype.card (SkewStandardYoungTableau μ lam) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_skewStandardYoungTableau_of_not_le h)

/-- An empty skew shape $\mu / \mu$ has exactly $1$ standard Young tableau. -/
theorem card_skewStandardYoungTableau_self (μ : YoungDiagram) :
    Fintype.card (SkewStandardYoungTableau μ μ) = 1 :=
  Fintype.card_unique

/-- When $|\mu| = |\lambda|$ and $\mu \ne \lambda$, there are $0$ standard tableaux of skew shape
$\lambda / \mu$. -/
theorem card_skewStandardYoungTableau_of_card_eq_of_ne {μ lam : YoungDiagram}
    (hcard : μ.card = lam.card) (hne : μ ≠ lam) :
    Fintype.card (SkewStandardYoungTableau μ lam) = 0 :=
  card_skewStandardYoungTableau_of_not_le fun hle ↦ hne <|
    YoungDiagram.ext <| Finset.eq_of_subset_of_card_le hle (by change lam.card ≤ μ.card; omega)

/-- **Equal-cardinality boundary identity**: when $|\mu| = |\lambda|$, the number of standard
Young tableaux of skew shape $\lambda / \mu$ is $1$ if $\mu = \lambda$ and $0$ otherwise. -/
theorem card_skewStandardYoungTableau_of_card_eq {μ lam : YoungDiagram}
    (hcard : μ.card = lam.card) :
    Fintype.card (SkewStandardYoungTableau μ lam) =
      (let _ := Classical.propDecidable; if μ = lam then 1 else 0) := by
  dsimp only
  split_ifs with h
  · exact h ▸ card_skewStandardYoungTableau_self μ
  · exact card_skewStandardYoungTableau_of_card_eq_of_ne hcard h

/-- **Empty inner diagram boundary identity**: standard Young tableaux of skew shape
$\lambda / \bot$ are equinumerous with straight standard Young tableaux of shape $\lambda$. -/
theorem card_skewStandardYoungTableau_bot (lam : YoungDiagram) :
    Fintype.card (SkewStandardYoungTableau ⊥ lam) = standardCount lam :=
  (Fintype.card_congr (SkewStandardYoungTableau.botEquiv lam)).trans (standardCount_def lam).symm

/-- **Outer-corner recursion for skew standard Young tableaux**: for Young diagrams $\mu$ and
$\lambda$ with $|\mu| < |\lambda|$,
$$f^{\lambda / \mu} = \sum_{c \in \mathcal{C}(\lambda)} f^{(\lambda \setminus \{c\}) / \mu}.$$ -/
theorem card_skewStandardYoungTableau_eq_sum_corners {μ lam : YoungDiagram}
    (hlt : μ.card < lam.card) :
    Fintype.card (SkewStandardYoungTableau μ lam) =
      ∑ c ∈ lam.corners, Fintype.card (SkewStandardYoungTableau μ (lam.erase c)) := by
  classical
  let maxCorner : SkewStandardYoungTableau μ lam → {c : ℕ × ℕ // c ∈ lam.corners} :=
    fun T ↦ ⟨maxSkewCell hlt T, YoungDiagram.mem_corners.mpr (isCorner_maxSkewCell hlt T)⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv maxCorner), Fintype.card_sigma,
    ← Finset.sum_coe_sort lam.corners]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : lam.IsCorner c.1 := YoungDiagram.mem_corners.mp c.2
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)]
  by_cases hcμ : c.1 ∈ μ
  · have hemp : IsEmpty {T : SkewStandardYoungTableau μ lam // maxSkewCell hlt T = c.1} :=
      ⟨fun ⟨T, hT⟩ ↦ (Finset.mem_sdiff.mp (maxSkewCell_mem_sdiff hlt T)).2 (hT.symm ▸ hcμ)⟩
    rw [@Fintype.card_eq_zero _ _ hemp,
      card_skewStandardYoungTableau_of_not_le (fun hle ↦ YoungDiagram.notMem_erase (hle hcμ))]
  · exact Fintype.card_congr (skewCornerFiberEquiv hlt hc hcμ)

end SkewOuterCorners

/-! ### 2. One-Step and Iterated Branching Rules for $S_n \downarrow S_m$ and Hook-Length Degrees -/

section IteratedBranching

/-- **One-step branching character formula indexed by removable corners**:
for $\lambda \vdash (n + 1)$ and $\sigma \in S_n$, restricting $\chi^\lambda$ along
`Equiv.Perm.finCastSuccHom` sums $\chi^{\lambda \setminus \{c\}}(\sigma)$ over all corners
$c \in \mathcal{C}([\lambda])$. -/
theorem spechtChar_finCastSuccHom_eq_sum_corners {n : ℕ} (lam : (n + 1).Partition)
    (σ : Equiv.Perm (Fin n)) :
    spechtChar lam (Equiv.Perm.finCastSuccHom n σ) =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        spechtChar (YoungDiagram.mem_corners.mp c.2).erasePartition σ := by
  classical
  rw [spechtChar_finCastSuccHom lam σ]
  refine (Finset.sum_bij (fun c _ ↦ (YoungDiagram.mem_corners.mp c.2).erasePartition)
    (fun c _ ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      YoungDiagram.ofPartition_erasePartition]
    exact YoungDiagram.erase_le _ _
  · have hdiag := congrArg YoungDiagram.ofPartition h
    rw [YoungDiagram.ofPartition_erasePartition, YoungDiagram.ofPartition_erasePartition] at hdiag
    have hcard : (YoungDiagram.ofPartition lam).card =
        ((YoungDiagram.ofPartition lam).erase c₁.1).card + 1 := by
      have := (YoungDiagram.mem_corners.mp c₁.2).card_erase; omega
    exact Subtype.ext (((YoungDiagram.le_iff_existsUnique_corner_erase hcard).mp
      (YoungDiagram.erase_le _ _)).unique ⟨c₁.2, rfl⟩ ⟨c₂.2, hdiag⟩)
  · obtain ⟨c, ⟨hc_mem, hmu⟩, -⟩ := (YoungDiagram.le_iff_existsUnique_corner_erase
      (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition])).mp
      (Finset.mem_filter.mp hμ).2
    exact ⟨⟨c, hc_mem⟩, Finset.mem_attach _ _,
      YoungDiagram.ofPartition_injective (by rw [YoungDiagram.ofPartition_erasePartition, ← hmu])⟩

/-- **Iterated branching character formula for $S_n \downarrow S_m$**: for
$m \le n$, $\lambda \vdash n$, any injection
$e : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$, and $\sigma \in S_m$,
$$\chi^\lambda(e_*(\sigma)) = \sum_{\mu \vdash m} f^{\lambda / \mu} \, \chi^\mu(\sigma).$$ -/
theorem spechtChar_embedOfEmbedding_eq_sum {m n : ℕ} (hm : m ≤ n) (lam : n.Partition)
    (e : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m)) :
    spechtChar lam (Equiv.Perm.embedOfEmbedding e σ) =
      ∑ μ : m.Partition,
        (Fintype.card (SkewStandardYoungTableau
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℤ) *
          spechtChar μ σ := by
  classical
  induction n, hm using Nat.le_induction with
  | base =>
    let e₀ : Fin m ↪ Fin m := Function.Embedding.refl (Fin m)
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_conj_embedOfEmbedding e₀ e
    have he₀ : Equiv.Perm.embedOfEmbedding e₀ σ = σ := Equiv.Perm.ext fun i ↦ by
      change Equiv.Perm.embedOfEmbedding e₀ σ (e₀ i) = e₀ (σ i)
      exact Equiv.Perm.embedOfEmbedding_apply_image e₀ σ i
    rw [hτ σ, he₀, spechtChar_conj]
    have hterm : ∀ μ : m.Partition,
        (Fintype.card (SkewStandardYoungTableau
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℤ) * spechtChar μ σ =
        if μ = lam then spechtChar lam σ else 0 := fun μ ↦ by
      rw [card_skewStandardYoungTableau_of_card_eq
        (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition])]
      simp only [YoungDiagram.ofPartition_injective.eq_iff]
      split_ifs with hμ <;> simp [hμ]
    simp_rw [hterm]; simp
  | succ k hmk ih =>
    let e₁ : Fin m ↪ Fin k := ⟨Fin.castLE hmk, Fin.castLE_injective hmk⟩
    let e' : Fin m ↪ Fin (k + 1) := e₁.trans Fin.castSuccEmb
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_conj_embedOfEmbedding e' e
    have hstep : Equiv.Perm.embedOfEmbedding e' σ =
        Equiv.Perm.finCastSuccHom k (Equiv.Perm.embedOfEmbedding e₁ σ) := by
      rw [← Equiv.Perm.embedOfEmbedding_castSuccEmb k, ← MonoidHom.comp_apply,
        Equiv.Perm.embedOfEmbedding_trans]
    rw [hτ σ, spechtChar_conj, hstep, spechtChar_finCastSuccHom_eq_sum_corners]
    simp_rw [ih _ e₁]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]; congr 2
    rw [card_skewStandardYoungTableau_eq_sum_corners
      (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]; omega),
      ← Finset.sum_attach (YoungDiagram.ofPartition lam).corners]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [YoungDiagram.ofPartition_erasePartition]

/-- **Filtered iterated branching character formula for $S_n \downarrow S_m$**:
for $m \le n$, $\lambda \vdash n$, any injection
$e : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$, and $\sigma \in S_m$,
$$\chi^\lambda(e_*(\sigma)) =
  \sum_{\substack{\mu \vdash m \\ \mu \subseteq \lambda}} f^{\lambda / \mu} \, \chi^\mu(\sigma).$$
-/
theorem spechtChar_embedOfEmbedding_eq_sum_filter {m n : ℕ} (hm : m ≤ n) (lam : n.Partition)
    (e : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m)) :
    spechtChar lam (Equiv.Perm.embedOfEmbedding e σ) =
      ∑ μ ∈ Finset.univ.filter
          (fun μ : m.Partition ↦ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        (Fintype.card (SkewStandardYoungTableau
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℤ) *
          spechtChar μ σ := by
  have hzero : ∑ μ ∈ Finset.univ.filter
      (fun μ : m.Partition ↦ ¬ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
      (Fintype.card (SkewStandardYoungTableau
        (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℤ) * spechtChar μ σ = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦ by
      rw [card_skewStandardYoungTableau_of_not_le (Finset.mem_filter.mp hμ).2, Nat.cast_zero,
        zero_mul]
  rw [spechtChar_embedOfEmbedding_eq_sum hm lam e σ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun μ : m.Partition ↦ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
    hzero, add_zero]

/-- **Skew standard tableau degree decomposition**: for $m \le n$ and
$\lambda \vdash n$,
$$f^\lambda = \sum_{\substack{\mu \vdash m \\ \mu \subseteq \lambda}} f^{\lambda / \mu} \, f^\mu.$$
-/
theorem standardCount_ofPartition_eq_sum_skew_mul {m n : ℕ} (hm : m ≤ n) (lam : n.Partition) :
    standardCount (YoungDiagram.ofPartition lam) =
      ∑ μ ∈ Finset.univ.filter
          (fun μ : m.Partition ↦ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        Fintype.card (SkewStandardYoungTableau
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) *
          standardCount (YoungDiagram.ofPartition μ) := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have h1 := spechtChar_embedOfEmbedding_eq_sum_filter hm lam e 1
  rw [map_one, spechtChar_one, finrank_spechtModule,
    Finset.sum_congr rfl fun μ _ ↦ by rw [spechtChar_one, finrank_spechtModule]] at h1
  exact_mod_cast h1

/-- **Iterated branching rule over $\mathbb{Q}$**: for $m \le n$,
$\lambda \vdash n$, and any injection $e : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$,
restricting $S^\lambda$ along `Equiv.Perm.embedOfEmbedding e` decomposes in
`FDRep ℚ (Equiv.Perm (Fin m))` as the direct sum of $f^{\lambda / \mu}$ copies of $S^\mu$ over
$\mu \vdash m$. -/
theorem nonempty_iso_res_spechtModule_embedOfEmbedding {m n : ℕ} (hm : m ≤ n) (lam : n.Partition)
    (e : Fin m ↪ Fin n) :
    Nonempty (((Action.res (FGModuleCat ℚ) (Equiv.Perm.embedOfEmbedding e)).obj
      (spechtModule (R := ℚ) lam)) ≅
      FDRep.of (Representation.directSum fun p :
          (μ : m.Partition) × Fin (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam))) ↦
        (spechtModule (R := ℚ) p.1).ρ)) := by
  apply FDRep.nonempty_iso_of_character_eq (_ : FDRep ℚ _)
  ext σ
  rw [FDRep.character_actionRes, ← spechtChar_cast, spechtChar_embedOfEmbedding_eq_sum hm lam e σ,
    Int.cast_sum, FDRep.character_of, Representation.char_directSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun _ _ ↦
    (FDRep.character_ρ (spechtModule (R := ℚ) μ) σ).symm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, spechtChar_cast]

/-- **Iterated branching rule over $\mathbb{C}$**: for $m \le n$,
$\lambda \vdash n$, and any injection $e : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$,
restricting $S_{\mathbb{C}}^\lambda$ along `Equiv.Perm.embedOfEmbedding e` decomposes in
`FDRep ℂ (Equiv.Perm (Fin m))` as the direct sum of $f^{\lambda / \mu}$ copies of
$S_{\mathbb{C}}^\mu$ over $\mu \vdash m$. -/
theorem nonempty_iso_res_spechtModuleℂ_embedOfEmbedding {m n : ℕ} (hm : m ≤ n) (lam : n.Partition)
    (e : Fin m ↪ Fin n) :
    Nonempty (((Action.res (FGModuleCat ℂ) (Equiv.Perm.embedOfEmbedding e)).obj
      (spechtModuleℂ lam)) ≅
      FDRep.of (Representation.directSum fun p :
          (μ : m.Partition) × Fin (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam))) ↦
        (spechtModuleℂ p.1).ρ)) := by
  apply FDRep.nonempty_iso_of_character_eq (_ : FDRep ℂ _)
  ext σ
  rw [FDRep.character_actionRes, character_spechtModuleℂ_intCast,
    spechtChar_embedOfEmbedding_eq_sum hm lam e σ, Int.cast_sum, FDRep.character_of,
    Representation.char_directSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun _ _ ↦ (FDRep.character_ρ (spechtModuleℂ μ) σ).symm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, character_spechtModuleℂ_intCast]

/-- **Hook-length formula for the degree of the complex Specht module**: for
$\lambda \vdash n$,
$$\dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda =
  \frac{n!}{\prod_{u \in [\lambda]} h_\lambda(u)}.$$ -/
theorem finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ (spechtModuleℂ lam) =
      n ! / ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (YoungDiagram.ofPartition lam).hookLength c := by
  rw [finrank_spechtModuleℂ, finrank_spechtModule_eq_factorial_div_prod_hookLength]

/-- **Field-valued Frame--Robinson--Thrall hook-length formula**: in any
characteristic-zero field $K$, for $\lambda \vdash n$,
$$f^\lambda = \frac{n!}{\prod_{u \in [\lambda]} h_\lambda(u)}.$$ -/
theorem standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (lam : n.Partition) :
    (standardCount (YoungDiagram.ofPartition lam) : K) =
      (n ! : K) / ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        ((YoungDiagram.ofPartition lam).hookLength c : K) := by
  have hprod_pos := (YoungDiagram.ofPartition lam).prod_hookLength_pos
  have hne : (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
      ((YoungDiagram.ofPartition lam).hookLength c : K)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr hprod_pos.ne'
  rw [eq_div_iff hne, ← Nat.cast_prod, ← Nat.cast_mul, standardCount_mul_prod_hookLength,
    YoungDiagram.card_ofPartition]

end IteratedBranching

end Papers.arxiv_2302_00929
