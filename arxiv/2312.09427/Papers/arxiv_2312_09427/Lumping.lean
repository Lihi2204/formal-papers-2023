module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v1), https://arxiv.org/abs/2312.09427v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2312_09427.Stationary

/-!
# Strong Lumpability Chain and Stationary Distribution Identities for DASEP, CBP, and RRG

Formalizes the two-stage algebraic and real Markov-chain lumping hierarchy
$\mathrm{DASEP}(n, p, q) \to \mathrm{CBP}(n, p, q) \to \mathrm{RRG}(n, p, q)$, the closed-form
primitive stationary polynomials of $\mathrm{CBP}(n, p, q)$ and $\mathrm{RRG}(n, p, q)$, and the
steady-state proportionality theorems for $\mathrm{DASEP}(n, p, q)$ from
`dasep.tex` (`arXiv:2312.09427v1`, Sections 1–3), proved under
standard Lean axioms.

## Main declarations (in `Papers.arxiv_2312_09427`)
* Partition & padded tuples: `biUnion_partPermSet_eq_univ`, `RectDiagram.equivPaddedTuple`.
* DASEP to CBP lumping: `sum_dasepMatrix_fiber_eq_cbpMatrix`,
  `isRingStronglyLumpable_dasepMatrix`, `ringLumpedMatrix_dasepMatrix`,
  `isStronglyLumpable_dasepMatrix`, `lumpedMatrix_dasepMatrix`,
  `isStationaryMeasure_ringLumpedDist_dasepToCBP`, `isStationaryMeasure_lumpedDist_dasepToCBP`,
  `cbpStationaryPoly_mul_sum_alignedPermSet_eq`.
* CBP closed form & DASEP fiber sums: `cbpExplicitPoly`,
  `isPrimitiveStationaryPoly_cbpExplicitPoly`, `cbpStationaryPoly_apply`,
  `cbpStationaryPoly_trivialRectDiagram`, `cbpStationaryPoly_trivialRectDiagram_eq`,
  `cbpStationaryPoly_eq_mul_trivialRectDiagram`, `dasepStationaryPoly_toDASEPState_eq`,
  `sum_alignedPermSet_dasepStationaryPoly`, `sum_alignedPermSet_dasepStationaryPoly_multinomial`.
* Unordered lift, CBP to RRG lumping & ratios: `rectDiagram221`, `rectDiagram211`,
  `example_3_1_padded`, `example_3_1_cover`, `UnorderedBoxTuple`, `unorderedGrowthMatrix`,
  `unorderedToRRG`, `isRingStronglyLumpable_unorderedGrowthMatrix`,
  `ringLumpedMatrix_unorderedGrowthMatrix`, `isRingStronglyLumpable_cbpMatrix`,
  `ringLumpedMatrix_cbpMatrix`, `isStronglyLumpable_cbpMatrix`, `lumpedMatrix_cbpMatrix`,
  `rrgStationaryPoly_apply`, `sum_cbpStationaryPoly_eq_choose_mul_rrgStationaryPoly`,
  `rrgStationaryPoly_cross_mul_eq`, `rrgStationaryPoly_eval_div_eq`,
  `sum_partPermSet_dasepStationaryPoly`, `sum_partPermSet_dasepStationaryPoly_cross_mul_eq`,
  `sum_partPermSet_dasepStationaryPoly_eval_div_eq`.

## Source correspondence
`dasep.tex` (`arXiv:2312.09427v1`, Sections 1–3):
* Section 1 (`dasep.tex:102–118`), Theorem 1.4, Corollary 1.7.
* Section 2, Theorem 2.3, Proposition 2.4, Corollary 2.5, Theorem 2.6.
* Section 3, Example 3.1, Remark 3.2 & Figure 3,
  Theorem 3.3, Corollary 3.4, Theorem 3.5.
-/

public section
open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2312_09427

/-! ### 1. State-space partition and padded $n$-tuple equivalence -/

/-- Decomposition $\Gamma_n^{p,q} = \bigcup_{\lambda \in \chi^{p,q}} S_n(\lambda)$. -/
theorem biUnion_partPermSet_eq_univ (n p q : ℕ) :
    (Finset.univ : Finset (RectDiagram p q)).biUnion (partPermSet n p q) = Finset.univ := by
  ext μ; simp

private lemma trivialBinaryWord_val {n q : ℕ} (hq : q ≤ n) (i : Fin n) :
    (trivialBinaryWord n q hq).1 i = if (i : ℕ) < q then 1 else 0 := rfl

private lemma swapAdj_apply {n : ℕ} (r i : Fin n) :
    swapAdj r i = Equiv.swap r (cycNext r) i := rfl

private lemma dasepOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (μ ν : DASEPState n p q) :
    dasepOffDiag R u t n p q μ ν = stepScale R n *
      ((∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) +
        (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            ν = upgradeSiteDASEP r μ hpos hle then u else 0) +
        (∑ r : Fin n,
          if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0)) := rfl

private lemma rrgOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u : R) (n p q : ℕ)
    (ν lam : RectDiagram p q) :
    rrgOffDiag R u n p q ν lam = stepScale R n *
      ((∑ i ∈ Icc 1 p, if partCoverUp ν lam i then (partMult ν.1 i : R) * u else 0) +
        (∑ i ∈ Icc 1 p, if partCoverDown ν lam i then (partMult ν.1 i : R) else 0)) := rfl

private lemma cbpOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (x y : CBPState n p q) :
    cbpOffDiag R u t n p q x y =
      if x.1 = y.1 then rrgOffDiag R u n p q x.2 y.2
      else if x.2 = y.2 then stepScale R n * ∑ r : Fin n,
        if y.1 = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
          if x.1.1 (cycNext r) < x.1.1 r then t else 1 else 0
      else 0 := rfl

private lemma antitone_dasepState_pos_and_zero {n p q : ℕ} (hq : q ≤ n)
    {μ : DASEPState n p q} (hanti : Antitone μ.1) :
    (∀ r : Fin q, 1 ≤ μ.1 ⟨r.1, r.isLt.trans_le hq⟩) ∧
      ∀ i : Fin n, q ≤ (i : ℕ) → μ.1 i = 0 := by
  have h0 (i : Fin n) (hi : q ≤ (i : ℕ)) : μ.1 i = 0 := by
    by_contra hne
    have hle := card_le_card (show Iic i ⊆ univ.filter (fun j : Fin n ↦ 0 < μ.1 j) from fun j hj ↦
      mem_filter.mpr ⟨mem_univ j, (Nat.pos_of_ne_zero hne).trans_le (hanti (mem_Iic.mp hj))⟩)
    rw [Fin.card_Iic, μ.2.2] at hle; omega
  refine ⟨fun r ↦ ?_, h0⟩
  have hcard_lt : (univ.filter fun j : Fin n ↦ (j : ℕ) < q).card = q := by
    have hflt : (univ.filter fun j : Fin n ↦ (j : ℕ) < q) =
        univ.filter fun j : Fin n ↦ 0 < (trivialBinaryWord n q hq).1 j := by
      ext j; rw [mem_filter, mem_filter]
      by_cases hj : (j : ℕ) < q <;> simp [trivialBinaryWord_val, hj]
    rw [hflt, (trivialBinaryWord n q hq).2.2]
  have hEq := eq_of_subset_of_card_le (s := univ.filter fun j : Fin n ↦ 0 < μ.1 j)
    (t := univ.filter fun j : Fin n ↦ (j : ℕ) < q)
    (fun j hj ↦ mem_filter.mpr ⟨mem_univ j, by
      by_contra h; exact (mem_filter.mp hj).2.ne' (h0 j (by omega))⟩)
    (by rw [μ.2.2, hcard_lt])
  have hm : (⟨r.1, r.isLt.trans_le hq⟩ : Fin n) ∈ univ.filter fun j : Fin n ↦ (j : ℕ) < q :=
    mem_filter.mpr ⟨mem_univ _, r.isLt⟩
  rw [← hEq, mem_filter] at hm; exact hm.2

/-- Equivalence between $\chi^{p,q}$ and weakly decreasing $n$-tuples in $\Gamma_n^{p,q}$. -/
def RectDiagram.equivPaddedTuple {n p q : ℕ} (hq : q ≤ n) :
    RectDiagram p q ≃ { μ : DASEPState n p q // Antitone μ.1 } where
  toFun lam := ⟨⟨fun i ↦ lam.1.rowLen i, ⟨fun i ↦ RectDiagram.rowLen_le lam i, by
    calc (univ.filter fun i : Fin n ↦ 0 < lam.1.rowLen i).card
        = (univ.filter fun i : Fin n ↦ 0 < (trivialBinaryWord n q hq).1 i).card := by
          congr 1; ext i; rw [mem_filter, mem_filter, trivialBinaryWord_val]
          by_cases hi : (i : ℕ) < q
          · have h1 := RectDiagram.one_le_rowLen lam ⟨i.1, hi⟩
            dsimp at h1; simp only [mem_univ, true_and, hi, ↓reduceIte]; omega
          · rw [RectDiagram.rowLen_eq_zero_of_le lam (by omega)]; simp [hi]
      _ = q := (trivialBinaryWord n q hq).2.2⟩⟩,
    fun _ _ hij ↦ lam.1.rowLen_anti _ _ (Fin.le_def.mp hij)⟩
  invFun μ := (RectDiagram.equivAntitoneTuple p q).symm
    ⟨fun r ↦ μ.1.1 ⟨r.1, r.isLt.trans_le hq⟩, fun _ _ hab ↦ μ.2 (Fin.le_def.mpr hab),
     fun r ↦ ⟨(antitone_dasepState_pos_and_zero hq μ.2).1 r, μ.1.2.1 _⟩⟩
  left_inv lam := (RectDiagram.equivAntitoneTuple p q).injective (by ext r; simp)
  right_inv μ := by
    apply Subtype.ext; apply Subtype.ext; funext i; dsimp only; by_cases hi : (i : ℕ) < q
    · have h := RectDiagram.equivAntitoneTuple_apply p q ((RectDiagram.equivAntitoneTuple p q).symm
        ⟨fun r ↦ μ.1.1 ⟨r.1, r.isLt.trans_le hq⟩, fun _ _ hab ↦ μ.2 (Fin.le_def.mpr hab),
         fun r ↦ ⟨(antitone_dasepState_pos_and_zero hq μ.2).1 r, μ.1.2.1 _⟩⟩) ⟨i.1, hi⟩
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    · rw [RectDiagram.rowLen_eq_zero_of_le _ (by omega),
        (antitone_dasepState_pos_and_zero hq μ.2).2 i (by omega)]

@[simp, grind =] lemma RectDiagram.equivPaddedTuple_apply {n p q : ℕ} (hq : q ≤ n)
    (lam : RectDiagram p q) (i : Fin n) :
    ((RectDiagram.equivPaddedTuple hq lam).1 : DASEPState n p q).1 i = lam.1.rowLen i := by rfl

/-- Every diagram $\lambda \in \chi^{p,q}$ has at least $q$ cells. -/
lemma RectDiagram.le_card {p q : ℕ} (lam : RectDiagram p q) : q ≤ lam.1.card :=
  (sum_partMult_Icc lam).symm.trans_le <| (sum_le_sum fun _ hi ↦
    Nat.le_mul_of_pos_left _ (mem_Icc.mp hi).1).trans_eq (sum_mul_partMult_Icc lam)

/-! ### 2. Strong lumpability of DASEP onto CBP -/

section DasepToCbp
private lemma fiber_sum_of_ne_and_row_sum {S T R : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] [Ring R] {P : Matrix S S R} {Q : Matrix T T R} {φ : S → T}
    (hP : ∀ s, ∑ s', P s s' = 1) (hQ : ∀ y, ∑ y', Q y y' = 1) (s₀ : S)
    (hne : ∀ y, φ s₀ ≠ y → ∑ s ∈ univ.filter (fun s ↦ φ s = y), P s₀ s = Q (φ s₀) y)
    (y : T) : ∑ s ∈ univ.filter (fun s ↦ φ s = y), P s₀ s = Q (φ s₀) y := by
  by_cases hy : φ s₀ = y; swap; · exact hne y hy
  subst hy; let F : T → R := fun z ↦ ∑ s ∈ univ.filter (fun s ↦ φ s = z), P s₀ s
  have h1 : ∑ z : T, F z = 1 := by
    dsimp [F]; rw [sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _), hP s₀]
  have h2 : ∑ z : T, Q (φ s₀) z = 1 := hQ (φ s₀)
  rw [← add_sum_erase univ F (mem_univ (φ s₀))] at h1
  rw [← add_sum_erase univ _ (mem_univ (φ s₀))] at h2
  have hEq := h1.trans h2.symm
  rw [sum_congr rfl fun z hz ↦ hne z (ne_of_mem_erase hz).symm] at hEq; exact add_right_cancel hEq

private lemma partCoverUp_unique {p q : ℕ} {ν lam₁ lam₂ : RectDiagram p q} {i : ℕ}
    (h₁ : partCoverUp ν lam₁ i) (h₂ : partCoverUp ν lam₂ i) : lam₁ = lam₂ := by
  obtain ⟨_, _, _, hi₁, hs₁, ho₁⟩ := partMult_of_partCoverUp h₁
  obtain ⟨_, _, _, hi₂, hs₂, ho₂⟩ := partMult_of_partCoverUp h₂
  refine RectDiagram.eq_of_partMult_eq fun k _ ↦ ?_
  by_cases h1 : k = i; · subst h1; omega
  by_cases h2 : k = i + 1 <;> [(subst h2; omega); rw [ho₁ k h1 h2, ho₂ k h1 h2]]

private lemma partCoverDown_unique {p q : ℕ} {ν lam₁ lam₂ : RectDiagram p q} {i : ℕ}
    (h₁ : partCoverDown ν lam₁ i) (h₂ : partCoverDown ν lam₂ i) : lam₁ = lam₂ := by
  obtain ⟨_, _, _, hi₁, hs₁, ho₁⟩ := partMult_of_partCoverDown h₁
  obtain ⟨_, _, _, hi₂, hs₂, ho₂⟩ := partMult_of_partCoverDown h₂
  refine RectDiagram.eq_of_partMult_eq fun k _ ↦ ?_
  by_cases h1 : k = i; · subst h1; omega
  by_cases h2 : k = i - 1 <;> [(subst h2; omega); rw [ho₁ k h1 h2, ho₂ k h1 h2]]

private lemma exists_partCoverUp_of_partMult_pos {p q : ℕ} (ν : RectDiagram p q) {i : ℕ}
    (hmult : 0 < partMult ν.1 i) (hle : i ≤ p - 1) :
    ∃ lam : RectDiagram p q, partCoverUp ν lam i := by
  classical
  let S : Finset (Fin q) := univ.filter fun j : Fin q ↦ ν.1.rowLen j = i
  have hS : S.Nonempty := card_pos.mp (partMult_eq_card_filter ν i ▸ hmult)
  let j₀ : Fin q := S.min' hS
  have hj₀ : ν.1.rowLen j₀ = i := (mem_filter.mp (S.min'_mem hS)).2
  have hip : i + 1 ≤ p := by
    have := hj₀ ▸ RectDiagram.one_le_rowLen ν j₀; have := hj₀ ▸ RectDiagram.rowLen_le ν j₀; omega
  let f : Fin q → ℕ := Function.update (fun r : Fin q ↦ ν.1.rowLen r) j₀ (i + 1)
  have hf_anti : Antitone f := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    have hle_ab := ν.1.rowLen_anti _ _ hlt.le
    by_cases hb : b = j₀
    · subst hb; rw [hj₀] at hle_ab
      have hne : ν.1.rowLen a ≠ i := fun h ↦
        (S.min'_le a (mem_filter.mpr ⟨mem_univ a, h⟩)).not_gt hlt
      simp only [f, Function.update_self, Function.update_of_ne hlt.ne]; omega
    · by_cases ha : a = j₀
      · subst ha; rw [hj₀] at hle_ab
        simp only [f, Function.update_self, Function.update_of_ne hb]; omega
      · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb]; exact hle_ab
  have hf_bd : ∀ r : Fin q, 1 ≤ f r ∧ f r ≤ p := fun r ↦ by
    by_cases hr : r = j₀
    · subst hr; simp only [f, Function.update_self]; omega
    · simp only [f, Function.update_of_ne hr]
      exact ⟨RectDiagram.one_le_rowLen ν r, RectDiagram.rowLen_le ν r⟩
  let lam := (RectDiagram.equivAntitoneTuple p q).symm ⟨f, hf_anti, hf_bd⟩
  have hrow (r : Fin q) : lam.1.rowLen r = f r := by
    rw [← RectDiagram.equivAntitoneTuple_apply p q lam r]; simp [lam]
  refine ⟨lam, j₀, ⟨hj₀, by simp [hrow, f], fun k hk ↦ by simp [hrow, f, hk]⟩, ?_⟩
  rintro y ⟨hy1, hy2, _⟩; by_contra hne
  have : lam.1.rowLen y = ν.1.rowLen y := by simp [hrow, f, hne]
  omega

private lemma dasepToCBP_swapBondDASEP {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) :
    dasepToCBP (swapBondDASEP r μ) = (swapBondWord r (dasepToWord μ), dasepToPartition μ) := by
  rw [dasepToCBP_def]
  refine Prod.ext (by ext i; simp) (RectDiagram.eq_of_partMult_eq fun i hi ↦ ?_)
  rw [partMult_dasepToPartition _ hi, partMult_dasepToPartition _ hi, card_filter, card_filter]
  exact Fintype.sum_equiv (swapAdj r) _ _ fun k ↦ by simp

private lemma partCoverUp_upgrade {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q)
    (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1) :
    partCoverUp (dasepToPartition μ) (dasepToPartition (upgradeSiteDASEP r μ hpos hle))
      (μ.1 r) := by
  have hmult : 0 < partMult (dasepToPartition μ).1 (μ.1 r) := by
    rw [partMult_dasepToPartition μ hpos, card_pos]; exact ⟨r, mem_filter.mpr ⟨mem_univ r, rfl⟩⟩
  obtain ⟨lam', hcov⟩ := exists_partCoverUp_of_partMult_pos (dasepToPartition μ) hmult hle
  obtain ⟨_, _, _, hm_i, hm_succ, hm_other⟩ := partMult_of_partCoverUp hcov
  suffices hEq : dasepToPartition (upgradeSiteDASEP r μ hpos hle) = lam' by rwa [hEq]
  refine RectDiagram.eq_of_partMult_eq fun k hk ↦ ?_
  have hshift : partMult (dasepToPartition (upgradeSiteDASEP r μ hpos hle)).1 k +
      (if μ.1 r = k then 1 else 0) =
      partMult (dasepToPartition μ).1 k + (if μ.1 r + 1 = k then 1 else 0) := by
    have hrest : (∑ s ∈ univ.erase r, if (upgradeSiteDASEP r μ hpos hle).1 s = k then 1 else 0) =
        ∑ s ∈ univ.erase r, if μ.1 s = k then 1 else 0 :=
      sum_congr rfl fun s hs ↦ by simp [ne_of_mem_erase hs]
    rw [partMult_dasepToPartition _ hk, partMult_dasepToPartition _ hk, card_filter, card_filter,
      ← add_sum_erase univ (fun s ↦ if (upgradeSiteDASEP r μ hpos hle).1 s = k then 1 else 0)
        (mem_univ r),
      ← add_sum_erase univ (fun s ↦ if μ.1 s = k then 1 else 0) (mem_univ r), hrest]
    simp only [upgradeSiteDASEP_val, ↓reduceIte]; omega
  by_cases h1 : k = μ.1 r; · subst h1; simp at hshift; omega
  by_cases h2 : k = μ.1 r + 1; · subst h2; simp at hshift; omega
  have := hm_other k h1 h2; simp [Ne.symm h1, Ne.symm h2] at hshift; omega

private lemma partCoverDown_downgrade {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q)
    (hge : 2 ≤ μ.1 r) : partCoverDown (dasepToPartition μ)
      (dasepToPartition (downgradeSiteDASEP r μ hge)) (μ.1 r) := by
  let μ' := downgradeSiteDASEP r μ hge
  have hp' : 0 < μ'.1 r := by simp [μ']; omega
  have hl' : μ'.1 r ≤ p - 1 := by have := μ.2.1 r; simp [μ']; omega
  have hup : upgradeSiteDASEP r μ' hp' hl' = μ := by
    ext s; by_cases hs : s = r <;> simp [μ', hs]; omega
  have hcov := partCoverUp_upgrade r μ' hp' hl'
  rw [hup, show μ'.1 r = μ.1 r - 1 by simp [μ']] at hcov
  exact (partCoverDown_iff_partCoverUp _ _ (μ.1 r)).mpr ⟨by omega, hcov⟩

private lemma sum_pos_sites_eq_sum_Icc {R : Type*} [AddCommMonoid R] {n p q : ℕ}
    (μ : DASEPState n p q) (g : ℕ → R) : (∑ r : Fin n, if 0 < μ.1 r then g (μ.1 r) else 0) =
      ∑ i ∈ Icc 1 p, partMult (dasepToPartition μ).1 i • g i := by
  let posSet := univ.filter fun r : Fin n ↦ 0 < μ.1 r
  rw [← sum_filter (p := fun r : Fin n ↦ 0 < μ.1 r) (f := fun r : Fin n ↦ g (μ.1 r))]
  refine (sum_fiberwise_of_maps_to (s := posSet) (t := Icc 1 p) (g := μ.1)
    (fun r hr ↦ mem_Icc.mpr ⟨(mem_filter.mp hr).2, μ.2.1 r⟩) _).symm.trans
    (sum_congr rfl fun i hi ↦ ?_)
  have hfib : posSet.filter (fun r ↦ μ.1 r = i) = univ.filter (fun r ↦ μ.1 r = i) := by
    ext r; simp only [posSet, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (mem_Icc.mp hi).1, h⟩⟩
  rw [sum_congr rfl fun r hr ↦ congrArg g (mem_filter.mp hr).2, sum_const, hfib,
    ← partMult_dasepToPartition μ (mem_Icc.mp hi).1]

private lemma sum_site_step_fiber {R : Type*} [CommRing R] (c : R) {n p q : ℕ}
    (μ₀ : DASEPState n p q) (w₁ : BinaryWord n q) (lam₁ : RectDiagram p q)
    {P : Fin n → Prop} [DecidablePred P] {step : (r : Fin n) → P r → DASEPState n p q}
    {cov : RectDiagram p q → RectDiagram p q → ℕ → Prop} [∀ a b k, Decidable (cov a b k)]
    (hpos_of : ∀ r, P r → 0 < μ₀.1 r)
    (hP_of : ∀ r, 0 < μ₀.1 r → cov (dasepToPartition μ₀) lam₁ (μ₀.1 r) → P r)
    (hw_step : ∀ r (h : P r), dasepToWord (step r h) = dasepToWord μ₀)
    (hcov_step : ∀ r (h : P r), cov (dasepToPartition μ₀) (dasepToPartition (step r h)) (μ₀.1 r))
    (huniq : ∀ {ν l₁ l₂ k}, cov ν l₁ k → cov ν l₂ k → l₁ = l₂) :
    (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₁, lam₁)),
        ∑ r : Fin n, if ∃ h : P r, μ = step r h then c else 0) =
      if dasepToWord μ₀ = w₁ then ∑ i ∈ Icc 1 p,
        if cov (dasepToPartition μ₀) lam₁ i then
          (partMult (dasepToPartition μ₀).1 i : R) * c else 0 else 0 := by
  rw [sum_comm]
  have hstep (r : Fin n) : (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₁, lam₁)),
      if ∃ h : P r, μ = step r h then c else 0) =
      if dasepToWord μ₀ = w₁ ∧ 0 < μ₀.1 r ∧ cov (dasepToPartition μ₀) lam₁ (μ₀.1 r) then
        c else 0 := by
    by_cases hP : P r
    · have hex (μ) : (∃ h : P r, μ = step r h) ↔ μ = step r hP :=
        ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hP, h⟩⟩
      simp_rw [hex, sum_ite_eq', mem_filter, mem_univ, true_and, dasepToCBP_def, hw_step r hP,
        Prod.mk.injEq]
      exact if_congr (and_congr_right fun _ ↦ ⟨fun h ↦ ⟨hpos_of r hP, h ▸ hcov_step r hP⟩,
        fun ⟨_, h⟩ ↦ huniq (hcov_step r hP) h⟩) rfl rfl
    · rw [sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨h, _⟩ ↦ hP h]
      exact (ite_eq_right fun ⟨_, h0, hc⟩ ↦ hP (hP_of r h0 hc)).symm
  simp_rw [hstep]; split_ifs with hw
  · have hrew (r : Fin n) : (if dasepToWord μ₀ = w₁ ∧ 0 < μ₀.1 r ∧
        cov (dasepToPartition μ₀) lam₁ (μ₀.1 r) then c else 0) = if 0 < μ₀.1 r then
          (if cov (dasepToPartition μ₀) lam₁ (μ₀.1 r) then c else 0) else 0 := by
      by_cases h0 : 0 < μ₀.1 r <;> simp [hw, h0]
    simp_rw [hrew]
    exact (sum_pos_sites_eq_sum_Icc μ₀
      (fun i ↦ if cov (dasepToPartition μ₀) lam₁ i then c else 0)).trans
      (sum_congr rfl fun i _ ↦ by split_ifs <;> simp [nsmul_eq_mul])
  · exact sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hw h.1

private lemma sum_upgrade_fiber {R : Type*} [CommRing R] (u : R) {n p q : ℕ}
    (μ₀ : DASEPState n p q) (w₁ : BinaryWord n q) (lam₁ : RectDiagram p q) :
    (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₁, lam₁)),
        ∑ r : Fin n, if ∃ (hp : 0 < μ₀.1 r) (hl : μ₀.1 r ≤ p - 1),
            μ = upgradeSiteDASEP r μ₀ hp hl then u else 0) =
      if dasepToWord μ₀ = w₁ then ∑ i ∈ Icc 1 p, if partCoverUp (dasepToPartition μ₀) lam₁ i then
        (partMult (dasepToPartition μ₀).1 i : R) * u else 0 else 0 := by
  have heq (μ : DASEPState n p q) (r : Fin n) :
      (∃ (hp : 0 < μ₀.1 r) (hl : μ₀.1 r ≤ p - 1), μ = upgradeSiteDASEP r μ₀ hp hl) ↔
        ∃ h : 0 < μ₀.1 r ∧ μ₀.1 r ≤ p - 1, μ = upgradeSiteDASEP r μ₀ h.1 h.2 :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  simp_rw [heq]
  exact sum_site_step_fiber u μ₀ w₁ lam₁
    (P := fun r ↦ 0 < μ₀.1 r ∧ μ₀.1 r ≤ p - 1) (step := fun r h ↦ upgradeSiteDASEP r μ₀ h.1 h.2)
    (cov := partCoverUp) (fun _ h ↦ h.1) (fun _ h0 hc ↦ ⟨h0, (partMult_of_partCoverUp hc).2.1⟩)
    (fun r h ↦ by ext i; by_cases hi : i = r <;> simp [hi, h.1])
    (fun r h ↦ partCoverUp_upgrade r μ₀ h.1 h.2) partCoverUp_unique

private lemma sum_downgrade_fiber {R : Type*} [CommRing R] {n p q : ℕ}
    (μ₀ : DASEPState n p q) (w₁ : BinaryWord n q) (lam₁ : RectDiagram p q) :
    (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₁, lam₁)),
        ∑ r : Fin n, if ∃ (hge : 2 ≤ μ₀.1 r), μ = downgradeSiteDASEP r μ₀ hge then (1 : R)
          else 0) =
      if dasepToWord μ₀ = w₁ then ∑ i ∈ Icc 1 p,
        if partCoverDown (dasepToPartition μ₀) lam₁ i then
          (partMult (dasepToPartition μ₀).1 i : R) else 0 else 0 := by
  simpa only [mul_one] using sum_site_step_fiber (1 : R) μ₀ w₁ lam₁
    (P := fun r ↦ 2 ≤ μ₀.1 r) (step := fun r h ↦ downgradeSiteDASEP r μ₀ h)
    (cov := partCoverDown) (fun _ h ↦ by omega) (fun _ _ hc ↦ (partMult_of_partCoverDown hc).1)
    (fun r h ↦ by
      ext i; by_cases hi : i = r
      · subst hi; simp [show 0 < μ₀.1 i - 1 by omega, show 0 < μ₀.1 i by omega]
      · simp [hi])
    (fun r h ↦ partCoverDown_downgrade r μ₀ h) partCoverDown_unique

private lemma sum_swap_fiber {R : Type*} [CommRing R] (t : R) {n p q : ℕ}
    (μ₀ : DASEPState n p q) {x₁ : CBPState n p q} (hne : dasepToCBP μ₀ ≠ x₁) :
    (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = x₁),
        ∑ r : Fin n, if μ = swapBondDASEP r μ₀ ∧ μ₀.1 r ≠ μ₀.1 (cycNext r) then
          if μ₀.1 (cycNext r) < μ₀.1 r then t else 1 else 0) =
      if dasepToWord μ₀ = x₁.1 then 0 else if dasepToPartition μ₀ = x₁.2 then ∑ r : Fin n,
        if x₁.1 = swapBondWord r (dasepToWord μ₀) ∧
            (dasepToWord μ₀).1 r ≠ (dasepToWord μ₀).1 (cycNext r) then
          if (dasepToWord μ₀).1 (cycNext r) < (dasepToWord μ₀).1 r then t else 1 else 0
      else 0 := by
  rcases x₁ with ⟨w₁, lam₁⟩; rw [sum_comm]
  have hterm (r : Fin n) : (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₁, lam₁)),
      if μ = swapBondDASEP r μ₀ ∧ μ₀.1 r ≠ μ₀.1 (cycNext r) then
        if μ₀.1 (cycNext r) < μ₀.1 r then t else 1 else 0) =
      if swapBondWord r (dasepToWord μ₀) = w₁ ∧ dasepToPartition μ₀ = lam₁ ∧
          μ₀.1 r ≠ μ₀.1 (cycNext r) then
        if μ₀.1 (cycNext r) < μ₀.1 r then t else 1 else 0 := by
    by_cases hμr : μ₀.1 r ≠ μ₀.1 (cycNext r)
    · have hex (μ) : (μ = swapBondDASEP r μ₀ ∧ μ₀.1 r ≠ μ₀.1 (cycNext r)) ↔
          μ = swapBondDASEP r μ₀ := and_iff_left hμr
      simp_rw [hex, sum_ite_eq', mem_filter, mem_univ, true_and, dasepToCBP_swapBondDASEP,
        Prod.mk.injEq]
      exact if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hμr⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩ rfl rfl
    · push Not at hμr; simp [hμr]
  simp_rw [hterm]; by_cases hw : dasepToWord μ₀ = w₁
  · rw [ite_eq_left hw]
    exact sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨_, hl, _⟩ ↦ hne (Prod.ext hw hl)
  · rw [ite_eq_right hw]; by_cases hlam : dasepToPartition μ₀ = lam₁
    · rw [ite_eq_left hlam]; refine sum_congr rfl fun r _ ↦ ?_
      by_cases hsw : w₁ = swapBondWord r (dasepToWord μ₀)
      · have hne_w : (dasepToWord μ₀).1 r ≠ (dasepToWord μ₀).1 (cycNext r) := fun heq_w ↦ hw <| by
          ext i; rw [hsw, swapBondWord_val]
          change (dasepToWord μ₀).1 i = (dasepToWord μ₀).1 (Equiv.swap r (cycNext r) i)
          rcases eq_or_ne i r with rfl | h1; · rw [Equiv.swap_apply_left, heq_w]
          rcases eq_or_ne i (cycNext r) with rfl | h2
          exacts [by rw [Equiv.swap_apply_right, heq_w],
            by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]]
        have hne_μ : μ₀.1 r ≠ μ₀.1 (cycNext r) := fun heq_μ ↦ hne_w (by simp [heq_μ])
        have hlt_iff : μ₀.1 (cycNext r) < μ₀.1 r ↔
            (dasepToWord μ₀).1 (cycNext r) < (dasepToWord μ₀).1 r := by
          have := hne_w; simp only [dasepToWord_val] at this ⊢; split_ifs at this ⊢ <;> omega
        rw [ite_eq_left ⟨hsw.symm, hlam, hne_μ⟩]
        conv_rhs => rw [ite_eq_left ⟨hsw, hne_w⟩]
        exact if_congr hlt_iff rfl rfl
      · rw [ite_eq_right (fun h ↦ hsw h.1.symm), ite_eq_right (fun h ↦ hsw h.1)]
    · rw [ite_eq_right hlam]; exact sum_eq_zero fun _ _ ↦ by simp [hlam]

/-- Sum of `dasepMatrix` transition weights from $\mu_0$ (with `dasepToCBP μ₀ = x₀`) into the
fiber over $x_1 \in \Omega_n^{p,q}$ equals `cbpMatrix R u t n p q x₀ x₁`. -/
theorem sum_dasepMatrix_fiber_eq_cbpMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) (n p q : ℕ) {μ₀ : DASEPState n p q} {x₀ : CBPState n p q}
    (h₀ : dasepToCBP μ₀ = x₀) (x₁ : CBPState n p q) :
    ∑ μ ∈ Finset.univ.filter (fun μ ↦ dasepToCBP μ = x₁), dasepMatrix R u t n p q μ₀ μ =
      cbpMatrix R u t n p q x₀ x₁ := by
  subst h₀; refine fiber_sum_of_ne_and_row_sum (sum_dasepMatrix_row R u t n p q)
    (sum_cbpMatrix_row R u t n p q) μ₀ (fun y hne ↦ ?_) x₁
  have hoff : ∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = y), dasepMatrix R u t n p q μ₀ μ =
      ∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = y), dasepOffDiag R u t n p q μ₀ μ :=
    sum_congr rfl fun μ hμ ↦ dasepMatrix_apply_ne R fun hEq ↦ hne (hEq ▸ (mem_filter.mp hμ).2)
  rw [hoff, cbpMatrix_apply_ne R hne]
  simp_rw [dasepOffDiag_eq, ← mul_sum, sum_add_distrib]
  rw [sum_swap_fiber t μ₀ hne, sum_upgrade_fiber u μ₀ y.1 y.2, sum_downgrade_fiber μ₀ y.1 y.2,
    cbpOffDiag_eq, dasepToCBP_fst, dasepToCBP_snd]
  by_cases hw : dasepToWord μ₀ = y.1
  · simp only [hw, ↓reduceIte, zero_add]; rfl
  · simp only [hw, ↓reduceIte, add_zero]; by_cases hl : dasepToPartition μ₀ = y.2 <;> simp [hl]

/-- Algebraic strong lumpability of `dasepMatrix` onto `cbpMatrix` via `dasepToCBP`. -/
theorem isRingStronglyLumpable_dasepMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) (n p q : ℕ) : IsRingStronglyLumpable (dasepMatrix R u t n p q) dasepToCBP := by
  rw [isRingStronglyLumpable_iff]; intro μ₁ μ₂ hφ y
  rw [sum_dasepMatrix_fiber_eq_cbpMatrix R u t n p q rfl y,
    sum_dasepMatrix_fiber_eq_cbpMatrix R u t n p q hφ.symm y]

/-- Quotient matrix of `dasepMatrix` under `dasepToCBP` over $R$ equals `cbpMatrix`. -/
theorem ringLumpedMatrix_dasepMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) (n p q : ℕ) :
    ringLumpedMatrix (dasepMatrix R u t n p q) dasepToCBP surjective_dasepToCBP =
      cbpMatrix R u t n p q := by
  ext x₀ x₁; obtain ⟨μ₀, hμ₀⟩ := surjective_dasepToCBP x₀
  exact (ringLumpedMatrix_apply_eq (isRingStronglyLumpable_dasepMatrix R u t n p q)
    surjective_dasepToCBP hμ₀ x₁).trans (sum_dasepMatrix_fiber_eq_cbpMatrix R u t n p q hμ₀ x₁)

/-- Real strong lumpability of `dasepMatrix` with respect to `dasepToCBP`. -/
theorem isStronglyLumpable_dasepMatrix (u t : ℝ) (n p q : ℕ) :
    IsStronglyLumpable (dasepMatrix ℝ u t n p q) dasepToCBP :=
  (isRingStronglyLumpable_real_iff _ _).mp (isRingStronglyLumpable_dasepMatrix ℝ u t n p q)

/-- Real lumped matrix of `dasepMatrix` under `dasepToCBP` equals `cbpMatrix`. -/
theorem lumpedMatrix_dasepMatrix (u t : ℝ) (n p q : ℕ) :
    lumpedMatrix (dasepMatrix ℝ u t n p q) dasepToCBP surjective_dasepToCBP =
      cbpMatrix ℝ u t n p q := by
  rw [← ringLumpedMatrix_real_eq_lumpedMatrix, ringLumpedMatrix_dasepMatrix]

/-- Pushforward stationarity from `dasepMatrix` to `cbpMatrix` along `dasepToCBP`. -/
theorem isStationaryMeasure_ringLumpedDist_dasepToCBP {R : Type*} [CommRing R] [Algebra ℚ R]
    {u t : R} {n p q : ℕ} {π : DASEPState n p q → R}
    (hπ : IsStationaryMeasure (dasepMatrix R u t n p q) π) :
    IsStationaryMeasure (cbpMatrix R u t n p q) (ringLumpedDist π dasepToCBP) :=
  ringLumpedMatrix_dasepMatrix R u t n p q ▸
    isStationaryMeasure_ringLumpedDist_of_isRingStronglyLumpable
      (isRingStronglyLumpable_dasepMatrix R u t n p q) surjective_dasepToCBP hπ

/-- Real specialization of pushforward stationarity from `dasepMatrix` to `cbpMatrix`. -/
theorem isStationaryMeasure_lumpedDist_dasepToCBP {u t : ℝ} {n p q : ℕ}
    {π : DASEPState n p q → ℝ} (hπ : IsStationaryMeasure (dasepMatrix ℝ u t n p q) π) :
    IsStationaryMeasure (cbpMatrix ℝ u t n p q) (lumpedDist π dasepToCBP) :=
  ringLumpedDist_real_eq_lumpedDist π dasepToCBP ▸
    isStationaryMeasure_ringLumpedDist_dasepToCBP hπ

/-- Cross-proportionality between $\pi_{\mathrm{CBP}}$ and fiber sums
$\sum_{\mu \in S_n^w(\lambda)} \pi_{\mathrm{DASEP}}(\mu)$ in $\mathbb{Z}[u, t]$. -/
theorem cbpStationaryPoly_mul_sum_alignedPermSet_eq {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w w' : BinaryWord n q) (lam lam' : RectDiagram p q) :
    cbpStationaryPoly hp hqn (w, lam) *
        (∑ μ ∈ alignedPermSet n p q w' lam', dasepStationaryPoly hp hqn μ) =
      cbpStationaryPoly hp hqn (w', lam') *
        (∑ μ ∈ alignedPermSet n p q w lam, dasepStationaryPoly hp hqn μ) := by
  have hpush : IsStationaryMeasure (cbpMatrixPoly n p q)
      (ringLumpedDist (fun μ ↦ (dasepStationaryPoly hp hqn μ).map (algebraMap ℤ ℚ)) dasepToCBP) :=
    cbpMatrixPoly_def n p q ▸
      isStationaryMeasure_ringLumpedDist_dasepToCBP (dasepStationaryPoly_spec hp hqn).1
  have hbox_lt : ∀ i : Fin 2, dasepBoxLo i < dasepBoxHi i := fun i ↦ by
    simp only [dasepBoxLo_apply, dasepBoxHi_apply]; norm_num
  have hcross := MvPolynomial.stationary_cross_mul_eq_of_box hbox_lt
    (fun x hx ↦ by
      rw [map_aeval_cbpMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
      exact isStochasticMatrix_cbpMatrix (hx 0).1.le (hx 0).2.le (hx 1).1.le (hx 1).2.le hqn)
    (fun x hx ↦ by
      rw [map_aeval_cbpMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
      exact isIrreducible_cbpMatrix (hx 0).1 (hx 0).2.le (hx 1).1 (hx 1).2.le hp hqn)
    (cbpStationaryPoly_spec hp hqn).1 hpush (w, lam) (w', lam')
  have hfib (w₀ : BinaryWord n q) (l₀ : RectDiagram p q) :
      ringLumpedDist (fun μ ↦ (dasepStationaryPoly hp hqn μ).map (algebraMap ℤ ℚ))
        dasepToCBP (w₀, l₀) =
        (∑ μ ∈ alignedPermSet n p q w₀ l₀, dasepStationaryPoly hp hqn μ).map
          (algebraMap ℤ ℚ) := by
    rw [ringLumpedDist_apply, map_sum]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext μ; simp only [mem_filter, mem_univ, true_and]
    exact mem_alignedPermSet_iff_dasepToCBP.symm
  rw [hfib w lam, hfib w' lam',
    mul_comm _ ((cbpStationaryPoly hp hqn (w', lam')).map _)] at hcross
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  simpa only [map_mul] using hcross
end DasepToCbp

/-! ### 3. Closed-form stationary polynomial of CBP and consequences for DASEP -/

section CbpExplicit

/-- Explicit primitive stationary polynomial vector of $\mathrm{CBP}(n, p, q)$. -/
noncomputable def cbpExplicitPoly {n p q : ℕ} (x : CBPState n p q) : MvPolynomial (Fin 2) ℤ :=
  dasepUℤ ^ (x.2.1.card - q) *
    (Nat.multinomial (Icc 1 p) (partMult x.2.1) : MvPolynomial (Fin 2) ℤ)
lemma cbpExplicitPoly_def {n p q : ℕ} (x : CBPState n p q) : cbpExplicitPoly x =
    dasepUℤ ^ (x.2.1.card - q) *
      (Nat.multinomial (Icc 1 p) (partMult x.2.1) : MvPolynomial (Fin 2) ℤ) := by rfl
@[simp, grind =] lemma cbpExplicitPoly_apply {n p q : ℕ} (w : BinaryWord n q)
    (lam : RectDiagram p q) : cbpExplicitPoly (w, lam) = dasepUℤ ^ (lam.1.card - q) *
      (Nat.multinomial (Icc 1 p) (partMult lam.1) : MvPolynomial (Fin 2) ℤ) := by rfl

private lemma multinomial_partCoverUp {p q : ℕ} {ν lam : RectDiagram p q} {i : ℕ}
    (h : partCoverUp ν lam i) :
    partMult lam.1 (i + 1) * Nat.multinomial (Icc 1 p) (partMult lam.1) =
      partMult ν.1 i * Nat.multinomial (Icc 1 p) (partMult ν.1) := by
  obtain ⟨hi1, _, _, hm_i, hm_succ, hm_other⟩ := partMult_of_partCoverUp h
  obtain ⟨j, ⟨_, hjlam, _⟩, _⟩ := h
  have hip1 : i + 1 ≤ p := hjlam ▸ RectDiagram.rowLen_le lam j
  let s := Icc 1 p; let rest := (s.erase i).erase (i + 1)
  have hprod (g : ℕ → ℕ) : ∏ k ∈ s, (g k).factorial =
      (g i).factorial * (g (i + 1)).factorial * ∏ k ∈ rest, (g k).factorial := by
    rw [← mul_prod_erase s _ (mem_Icc.mpr ⟨hi1, by omega⟩),
      ← mul_prod_erase (s.erase i) _ (mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, hip1⟩⟩),
      mul_assoc]
  have hrest : ∏ k ∈ rest, (partMult lam.1 k).factorial =
      ∏ k ∈ rest, (partMult ν.1 k).factorial := prod_congr rfl fun k hk ↦
    congrArg Nat.factorial (hm_other k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)
  let F := (partMult lam.1 i).factorial * (partMult ν.1 (i + 1)).factorial *
    ∏ k ∈ rest, (partMult ν.1 k).factorial
  have hF : 0 < F := mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (prod_pos fun _ _ ↦ Nat.factorial_pos _)
  have hL : ∏ k ∈ s, (partMult lam.1 k).factorial = F * partMult lam.1 (i + 1) := by
    rw [hprod, hrest, show (partMult lam.1 (i + 1)).factorial =
      partMult lam.1 (i + 1) * (partMult ν.1 (i + 1)).factorial by
        conv_lhs => rw [hm_succ, Nat.factorial_succ]
        rw [hm_succ]]
    dsimp [F]; ring
  have hR : ∏ k ∈ s, (partMult ν.1 k).factorial = F * partMult ν.1 i := by
    rw [hprod, show (partMult ν.1 i).factorial = partMult ν.1 i * (partMult lam.1 i).factorial by
      conv_lhs => rw [← hm_i, Nat.factorial_succ]
      rw [hm_i]]
    dsimp [F]; ring
  exact Nat.mul_left_cancel hF (by
    linarith [hL ▸ sum_partMult_Icc lam ▸ Nat.multinomial_spec s (partMult lam.1),
      hR ▸ sum_partMult_Icc ν ▸ Nat.multinomial_spec s (partMult ν.1)])

private lemma rrgExplicit_mul_of_partCoverUp {R : Type*} [CommRing R] [Algebra ℚ R] (u : R)
    (n p q : ℕ) {ν lam : RectDiagram p q} {i : ℕ} (hi : partCoverUp ν lam i) :
    (u ^ (ν.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult ν.1) : R)) *
        rrgOffDiag R u n p q ν lam =
      (u ^ (lam.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult lam.1) : R)) *
        rrgOffDiag R u n p q lam ν := by
  have heq : ν ≠ lam := fun h ↦ by have := (partMult_of_partCoverUp (h ▸ hi)).2.2.1; omega
  have hdn : partCoverDown lam ν (i + 1) :=
    (partCoverDown_iff_partCoverUp lam ν (i + 1)).mpr ⟨by omega, by simpa using hi⟩
  have h1 := rrgMatrix_apply_ne R heq ▸ rrgMatrix_apply_of_partCoverUp R (u := u) (n := n) hi
  have h2 := rrgMatrix_apply_ne R (Ne.symm heq) ▸
    rrgMatrix_apply_of_partCoverDown R (u := u) (n := n) hdn
  have hcard : lam.1.card - q = (ν.1.card - q) + 1 := by
    have := (partMult_of_partCoverUp hi).2.2.1; have := RectDiagram.le_card ν; omega
  have hmult : (partMult lam.1 (i + 1) : R) * (Nat.multinomial (Icc 1 p) (partMult lam.1) : R) =
      (partMult ν.1 i : R) * (Nat.multinomial (Icc 1 p) (partMult ν.1) : R) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R)) (multinomial_partCoverUp hi)
  rw [h1, h2, hcard, pow_succ]
  linear_combination stepScale R n * u ^ (ν.1.card - q) * u * hmult.symm

private lemma rrgExplicit_detailed_balance {R : Type*} [CommRing R] [Algebra ℚ R] (u : R)
    (n p q : ℕ) (ν lam : RectDiagram p q) :
    (u ^ (ν.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult ν.1) : R)) *
        rrgOffDiag R u n p q ν lam =
      (u ^ (lam.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult lam.1) : R)) *
        rrgOffDiag R u n p q lam ν := by
  by_cases heq : ν = lam; · subst heq; rfl
  by_cases hup : ∃ i, partCoverUp ν lam i
  · rcases hup with ⟨i, hi⟩; exact rrgExplicit_mul_of_partCoverUp u n p q hi
  · by_cases hdn : ∃ i, partCoverDown ν lam i
    · rcases hdn with ⟨i, hi⟩
      exact (rrgExplicit_mul_of_partCoverUp u n p q
        ((partCoverDown_iff_partCoverUp ν lam i).mp hi).2).symm
    · push Not at hup hdn
      have z1 := rrgMatrix_apply_ne R heq ▸
        rrgMatrix_apply_of_not_cover R (u := u) (n := n) heq hup hdn
      have z2 := rrgMatrix_apply_ne R (Ne.symm heq) ▸
        rrgMatrix_apply_of_not_cover R (u := u) (n := n) (Ne.symm heq)
          (fun i hi ↦ hdn (i + 1) ((partCoverDown_iff_partCoverUp ν lam (i + 1)).mpr
            ⟨by omega, by simpa using hi⟩))
          (fun i hi ↦ hup (i - 1) ((partCoverDown_iff_partCoverUp lam ν i).mp hi).2)
      rw [z1, z2, mul_zero, mul_zero]

private lemma sum_word_swap_balance {R : Type*} [CommRing R] (t : R) {n q : ℕ}
    (w : BinaryWord n q) :
    (∑ w' : BinaryWord n q, ∑ r : Fin n,
        if w = swapBondWord r w' ∧ w'.1 r ≠ w'.1 (cycNext r) then
          if w'.1 (cycNext r) < w'.1 r then t else 1 else 0) =
      ∑ w' : BinaryWord n q, ∑ r : Fin n,
        if w' = swapBondWord r w ∧ w.1 r ≠ w.1 (cycNext r) then
          if w.1 (cycNext r) < w.1 r then t else 1 else 0 := by
  have hbal : (univ.filter fun r : Fin n ↦ w.1 r = 1 ∧ w.1 (cycNext r) = 0).card =
      (univ.filter fun r : Fin n ↦ w.1 r = 0 ∧ w.1 (cycNext r) = 1).card := by
    have htel : ∑ r : Fin n, ((w.1 (cycNext r) : ℤ) - (w.1 r : ℤ)) = 0 := by
      rw [sum_sub_distrib, Fintype.sum_equiv (cycPerm n) (fun r ↦ (w.1 (cycNext r) : ℤ))
        (fun r ↦ (w.1 r : ℤ)) fun _ ↦ rfl, sub_self]
    have hterm (r : Fin n) : ((w.1 (cycNext r) : ℤ) - (w.1 r : ℤ)) =
        (if w.1 r = 0 ∧ w.1 (cycNext r) = 1 then (1 : ℤ) else 0) -
          (if w.1 r = 1 ∧ w.1 (cycNext r) = 0 then (1 : ℤ) else 0) := by
      have := w.2.1 r; have := w.2.1 (cycNext r); split_ifs <;> omega
    simp_rw [hterm, sum_sub_distrib, sum_boole] at htel; omega
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  have hinv (r : Fin n) (x : BinaryWord n q) : swapBondWord r (swapBondWord r x) = x := by
    ext i; simp [swapBondWord_val, swapAdj_apply]
  have hL (r : Fin n) : (∑ w' : BinaryWord n q,
      if w = swapBondWord r w' ∧ w'.1 r ≠ w'.1 (cycNext r) then
        if w'.1 (cycNext r) < w'.1 r then t else 1 else 0) =
      (if w.1 r = 0 ∧ w.1 (cycNext r) = 1 then t else 0) +
        (if w.1 r = 1 ∧ w.1 (cycNext r) = 0 then (1 : R) else 0) := by
    have hiff (w') : w = swapBondWord r w' ↔ w' = swapBondWord r w :=
      ⟨fun h ↦ by rw [h, hinv], fun h ↦ by rw [h, hinv]⟩
    simp_rw [hiff]
    rw [sum_eq_single (swapBondWord r w) (fun w' _ hw' ↦ ite_eq_right fun h ↦ hw' h.1) (by simp)]
    have h1 : (swapBondWord r w).1 r = w.1 (cycNext r) := by
      simp [swapBondWord_val, swapAdj_apply]
    have h2 : (swapBondWord r w).1 (cycNext r) = w.1 r := by
      simp [swapBondWord_val, swapAdj_apply]
    simp only [true_and, h1, h2]
    rcases (by have := w.2.1 r; omega : w.1 r = 0 ∨ w.1 r = 1) with hr | hr <;>
      rcases (by have := w.2.1 (cycNext r); omega :
        w.1 (cycNext r) = 0 ∨ w.1 (cycNext r) = 1) with hc | hc <;> simp [hr, hc]
  have hR (r : Fin n) : (∑ w' : BinaryWord n q,
      if w' = swapBondWord r w ∧ w.1 r ≠ w.1 (cycNext r) then
        if w.1 (cycNext r) < w.1 r then t else 1 else 0) =
      (if w.1 r = 1 ∧ w.1 (cycNext r) = 0 then t else 0) +
        (if w.1 r = 0 ∧ w.1 (cycNext r) = 1 then (1 : R) else 0) := by
    rw [sum_eq_single (swapBondWord r w) (fun w' _ hw' ↦ ite_eq_right fun h ↦ hw' h.1) (by simp)]
    simp only [true_and]
    rcases (by have := w.2.1 r; omega : w.1 r = 0 ∨ w.1 r = 1) with hr | hr <;>
      rcases (by have := w.2.1 (cycNext r); omega :
        w.1 (cycNext r) = 0 ∨ w.1 (cycNext r) = 1) with hc | hc <;> simp [hr, hc]
  have hite (P : Fin n → Prop) [DecidablePred P] (c : R) :
      (∑ r : Fin n, if P r then c else 0) = ((univ.filter P).card : R) * c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [hL, hR, sum_add_distrib, hite, mul_one, hbal]

private lemma isStationaryMeasure_cbpExplicit {R : Type*} [CommRing R] [Algebra ℚ R]
    (u t : R) (n p q : ℕ) : IsStationaryMeasure (cbpMatrix R u t n p q) (fun x : CBPState n p q ↦
      u ^ (x.2.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult x.2.1) : R)) := by
  let π₀ : RectDiagram p q → R := fun ν ↦
    u ^ (ν.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult ν.1) : R)
  let sw (w₁ w₂ : BinaryWord n q) : R := stepScale R n * ∑ r : Fin n,
    if w₂ = swapBondWord r w₁ ∧ w₁.1 r ≠ w₁.1 (cycNext r) then
      if w₁.1 (cycNext r) < w₁.1 r then t else 1 else 0
  have hself (x : CBPState n p q) : cbpOffDiag R u t n p q x x = 0 := by
    rw [cbpOffDiag_eq, ite_eq_left rfl, rrgOffDiag_eq,
      sum_eq_zero fun _ _ ↦ ite_eq_right fun hc ↦ by
        have := (partMult_of_partCoverUp hc).2.2.1; omega,
      sum_eq_zero fun _ _ ↦ ite_eq_right fun hc ↦ by
        have := (partMult_of_partCoverDown hc).2.2.1; omega, add_zero, mul_zero]
  have hsw0 (w₀ : BinaryWord n q) : sw w₀ w₀ = 0 := by
    dsimp [sw]; rw [sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨hEq, hne⟩ ↦ hne <| by
      simpa [swapBondWord_val, swapAdj_apply] using
        congrArg (fun x : BinaryWord n q ↦ x.1 r) hEq,
      mul_zero]
  have hsplit (x y : CBPState n p q) : cbpOffDiag R u t n p q x y =
      (if x.1 = y.1 then rrgOffDiag R u n p q x.2 y.2 else 0) +
        (if x.2 = y.2 then sw x.1 y.1 else 0) := by
    rw [cbpOffDiag_eq]; by_cases hw : x.1 = y.1
    · rw [ite_eq_left hw, ite_eq_left hw, hw]; by_cases hl : x.2 = y.2 <;> simp [hl, hsw0]
    · rw [ite_eq_right hw, ite_eq_right hw, zero_add]
  rw [isStationaryMeasure_iff]; funext y; simp only [Matrix.vecMul, dotProduct]
  have her1 : ∑ x ∈ univ.erase y, π₀ x.2 * cbpMatrix R u t n p q x y =
      ∑ x : CBPState n p q, π₀ x.2 * cbpOffDiag R u t n p q x y := by
    rw [sum_congr rfl fun x hx ↦
        congrArg (π₀ x.2 * ·) (cbpMatrix_apply_ne R (ne_of_mem_erase hx)),
      ← add_sum_erase univ (fun x ↦ π₀ x.2 * cbpOffDiag R u t n p q x y) (mem_univ y),
      hself, mul_zero, zero_add]
  have her2 : ∑ z ∈ univ.erase y, cbpOffDiag R u t n p q y z =
      ∑ z : CBPState n p q, cbpOffDiag R u t n p q y z := by
    rw [← add_sum_erase univ (fun z ↦ cbpOffDiag R u t n p q y z) (mem_univ y), hself, zero_add]
  rw [← add_sum_erase univ _ (mem_univ y), cbpMatrix_apply_self, her1, her2]
  suffices hbal : ∑ x : CBPState n p q, π₀ x.2 * cbpOffDiag R u t n p q x y =
      π₀ y.2 * ∑ z : CBPState n p q, cbpOffDiag R u t n p q y z by rw [hbal]; ring
  rcases y with ⟨w, lam⟩; rw [mul_sum]
  simp_rw [hsplit, mul_add, mul_ite, mul_zero, sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte]
    exact rrgExplicit_detailed_balance u n p q ν lam
  · simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte, sw, ← mul_sum]
    rw [sum_word_swap_balance]

private lemma multinomial_trivialRectDiagram {p q : ℕ} (hp : 1 ≤ p) :
    Nat.multinomial (Icc 1 p) (partMult (trivialRectDiagram p q hp).1) = 1 := by
  rw [Nat.multinomial_congr (g := Pi.single 1 q) fun i _ ↦ by
    rw [partMult_trivialRectDiagram hp i]; by_cases hi : i = 1 <;> simp [hi],
    Nat.multinomial_single]

/-- `cbpExplicitPoly` is the primitive stationary vector of `cbpMatrixPoly n p q`. -/
theorem isPrimitiveStationaryPoly_cbpExplicitPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    MvPolynomial.IsPrimitiveStationaryPoly (cbpMatrixPoly n p q) dasepBasePt
      (cbpExplicitPoly (n := n) (p := p) (q := q)) := by
  rw [MvPolynomial.isPrimitiveStationaryPoly_iff]
  refine ⟨?_, fun d hd ↦ ?_, fun x ↦ ?_⟩
  · rw [cbpMatrixPoly_def]; convert isStationaryMeasure_cbpExplicit dasepUℚ dasepTℚ n p q using 1
    funext x; rw [cbpExplicitPoly_def, map_mul, map_pow, map_natCast, map_dasepUℤ]
  · let x₀ : CBPState n p q := (trivialBinaryWord n q hqn.le, trivialRectDiagram p q hp)
    have hx₀ : cbpExplicitPoly x₀ = 1 := by simp [x₀, multinomial_trivialRectDiagram hp]
    exact isUnit_of_dvd_one (hx₀ ▸ hd x₀)
  · rw [cbpExplicitPoly_def]; simp only [map_mul, map_pow, map_natCast, dasepUℤ_def,
      MvPolynomial.map_X, MvPolynomial.eval_X, dasepBasePt_apply]
    have : (0 : ℝ) < (Nat.multinomial (Icc 1 p) (partMult x.2.1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.multinomial_pos (Icc 1 p) (partMult x.2.1))
    positivity

/-- Closed-form formula for `cbpStationaryPoly`. -/
theorem cbpStationaryPoly_apply {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w : BinaryWord n q) (lam : RectDiagram p q) :
    cbpStationaryPoly hp hqn (w, lam) = dasepUℤ ^ (lam.1.card - q) *
      (Nat.multinomial (Finset.Icc 1 p) (partMult lam.1) : MvPolynomial (Fin 2) ℤ) := by
  rw [← cbpStationaryPoly_eq_of hp hqn (isPrimitiveStationaryPoly_cbpExplicitPoly hp hqn),
    cbpExplicitPoly_apply]

/-- At the trivial diagram $1^q \in \chi^{p,q}$, $\pi_{\mathrm{CBP}}(w, 1^q) = 1$. -/
@[simp, grind =] theorem cbpStationaryPoly_trivialRectDiagram {n p q : ℕ} (hp : 1 ≤ p)
    (hqn : q < n) (w : BinaryWord n q) :
    cbpStationaryPoly hp hqn (w, trivialRectDiagram p q hp) = 1 := by
  rw [cbpStationaryPoly_apply, card_trivialRectDiagram, Nat.sub_self, pow_zero,
    multinomial_trivialRectDiagram, Nat.cast_one, mul_one]

/-- Equal stationary weight $\pi_{\mathrm{CBP}}(w, 1^q) = \pi_{\mathrm{CBP}}(w', 1^q)$. -/
theorem cbpStationaryPoly_trivialRectDiagram_eq {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w w' : BinaryWord n q) : cbpStationaryPoly hp hqn (w, trivialRectDiagram p q hp) =
      cbpStationaryPoly hp hqn (w', trivialRectDiagram p q hp) := by simp

/-- Multinomial identity $\pi_{\mathrm{CBP}}(w, \lambda) = u^{|\lambda| - q}
\binom{q}{m_1(\lambda), \dots, m_p(\lambda)} \pi_{\mathrm{CBP}}(w, 1^q)$. -/
theorem cbpStationaryPoly_eq_mul_trivialRectDiagram {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w : BinaryWord n q) (lam : RectDiagram p q) :
    cbpStationaryPoly hp hqn (w, lam) = dasepUℤ ^ (lam.1.card - q) *
      (Nat.multinomial (Finset.Icc 1 p) (partMult lam.1) : MvPolynomial (Fin 2) ℤ) *
      cbpStationaryPoly hp hqn (w, trivialRectDiagram p q hp) := by
  rw [cbpStationaryPoly_trivialRectDiagram, mul_one, cbpStationaryPoly_apply]

/-- Fiber sum of $\pi_{\mathrm{DASEP}}$ over $S_n^w(\lambda)$ factored as
$\pi_{\mathrm{CBP}}(w, \lambda)\, \pi_{\mathrm{DASEP}}(w')$. -/
theorem sum_alignedPermSet_eq_cbpStationaryPoly_mul {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w w' : BinaryWord n q) (lam : RectDiagram p q) :
    ∑ μ ∈ alignedPermSet n p q w lam, dasepStationaryPoly hp hqn μ =
      cbpStationaryPoly hp hqn (w, lam) * dasepStationaryPoly hp hqn (w'.toDASEPState hp) := by
  have h :=
    cbpStationaryPoly_mul_sum_alignedPermSet_eq hp hqn w w' lam (trivialRectDiagram p q hp)
  simpa only [alignedPermSet_toDASEPState, sum_singleton, cbpStationaryPoly_trivialRectDiagram,
    one_mul] using h.symm

/-- Species-$1$ binary-word embeddings have equal stationary weights in $\mathrm{DASEP}$. -/
theorem dasepStationaryPoly_toDASEPState_eq {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w w' : BinaryWord n q) :
    dasepStationaryPoly hp hqn (w.toDASEPState hp) =
      dasepStationaryPoly hp hqn (w'.toDASEPState hp) := by
  simpa only [alignedPermSet_toDASEPState, sum_singleton, cbpStationaryPoly_trivialRectDiagram,
    one_mul] using
      sum_alignedPermSet_eq_cbpStationaryPoly_mul hp hqn w w' (trivialRectDiagram p q hp)

/-- Aligned-fiber sum $\sum_{\mu \in S_n^w(\lambda)} \pi_{\mathrm{DASEP}}(\mu) =
u^{|\lambda| - q} |S_n^w(\lambda)| \pi_{\mathrm{DASEP}}(w)$. -/
theorem sum_alignedPermSet_dasepStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w : BinaryWord n q) (lam : RectDiagram p q) :
    ∑ μ ∈ alignedPermSet n p q w lam, dasepStationaryPoly hp hqn μ = dasepUℤ ^ (lam.1.card - q) *
      ((alignedPermSet n p q w lam).card : MvPolynomial (Fin 2) ℤ) *
      dasepStationaryPoly hp hqn (w.toDASEPState hp) := by
  rw [sum_alignedPermSet_eq_cbpStationaryPoly_mul hp hqn w w lam, cbpStationaryPoly_apply,
    card_alignedPermSet]

/-- Multinomial form of the aligned-fiber stationary polynomial sum for $\mathrm{DASEP}$. -/
theorem sum_alignedPermSet_dasepStationaryPoly_multinomial {n p q : ℕ} (hp : 1 ≤ p)
    (hqn : q < n) (w : BinaryWord n q) (lam : RectDiagram p q) :
    ∑ μ ∈ alignedPermSet n p q w lam, dasepStationaryPoly hp hqn μ = dasepUℤ ^ (lam.1.card - q) *
      (Nat.multinomial (Finset.Icc 1 p) (partMult lam.1) : MvPolynomial (Fin 2) ℤ) *
      dasepStationaryPoly hp hqn (w.toDASEPState hp) := by
  rw [sum_alignedPermSet_dasepStationaryPoly, card_alignedPermSet]
end CbpExplicit

/-! ### 4. Covering example, unordered row-growth lift, and lumping from CBP to RRG -/

section CbpToRrg

/-- Rectangular Young diagram $(2, 2, 1) \in \chi^{2,3}$. -/
def rectDiagram221 : RectDiagram 2 3 := (RectDiagram.equivAntitoneTuple 2 3).symm
  ⟨![2, 2, 1], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩

/-- Rectangular Young diagram $(2, 1, 1) \in \chi^{2,3}$. -/
def rectDiagram211 : RectDiagram 2 3 := (RectDiagram.equivAntitoneTuple 2 3).symm
  ⟨![2, 1, 1], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩

private lemma rowLen_221 (j : Fin 3) : rectDiagram221.1.rowLen j = (![2, 2, 1] : Fin 3 → ℕ) j := by
  rw [← RectDiagram.equivAntitoneTuple_apply 2 3]; simp [rectDiagram221]
private lemma rowLen_211 (j : Fin 3) : rectDiagram211.1.rowLen j = (![2, 1, 1] : Fin 3 → ℕ) j := by
  rw [← RectDiagram.equivAntitoneTuple_apply 2 3]; simp [rectDiagram211]

/-- Padded length-$5$ tuples $(2, 2, 1, 0, 0)$ and $(2, 1, 1, 0, 0)$ for `rectDiagram221` and
`rectDiagram211`. -/
theorem example_3_1_padded :
    ((RectDiagram.equivPaddedTuple (by decide : 3 ≤ 5) rectDiagram221).1 : DASEPState 5 2 3).1 =
        ![2, 2, 1, 0, 0] ∧
      ((RectDiagram.equivPaddedTuple (by decide : 3 ≤ 5) rectDiagram211).1 :
        DASEPState 5 2 3).1 = ![2, 1, 1, 0, 0] := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    (rw [RectDiagram.equivPaddedTuple_apply]; fin_cases i)
  exacts [rowLen_221 0, rowLen_221 1, rowLen_221 2,
    RectDiagram.rowLen_eq_zero_of_le rectDiagram221 (by decide),
    RectDiagram.rowLen_eq_zero_of_le rectDiagram221 (by decide),
    rowLen_211 0, rowLen_211 1, rowLen_211 2,
    RectDiagram.rowLen_eq_zero_of_le rectDiagram211 (by decide),
    RectDiagram.rowLen_eq_zero_of_le rectDiagram211 (by decide)]

/-- Covering relations $(2, 2, 1) \gtrdot_2 (2, 1, 1)$ and $(2, 1, 1) \lessdot_1 (2, 2, 1)$. -/
theorem example_3_1_cover :
    partCoverDown rectDiagram221 rectDiagram211 2 ∧
      partCoverUp rectDiagram211 rectDiagram221 1 := by
  have hup : partCoverUp rectDiagram211 rectDiagram221 1 := by
    rw [partCoverUp_iff]
    refine ⟨1, ⟨rowLen_211 1, rowLen_221 1, fun k hk ↦ ?_⟩, fun y ⟨hy1, hy2, _⟩ ↦ ?_⟩
    · fin_cases k; exacts [(rowLen_221 0).trans (rowLen_211 0).symm, absurd rfl hk,
        (rowLen_221 2).trans (rowLen_211 2).symm]
    · fin_cases y
      · have h0 := rowLen_211 0; dsimp at hy1 h0; omega
      · rfl
      · have h2 := rowLen_221 2; dsimp at hy2 h2; omega
  exact ⟨(partCoverDown_iff_partCoverUp _ _ 2).mpr ⟨by decide, hup⟩, hup⟩

/-- Unordered $q$-row box configurations in $[1, p]^q$ prior to sorting row lengths. -/
abbrev UnorderedBoxTuple (p q : ℕ) : Type := { f : Fin q → ℕ // ∀ r, 1 ≤ f r ∧ f r ≤ p }

/-- Equivalence between `UnorderedBoxTuple p q` and `DASEPState q p q`. -/
def UnorderedBoxTuple.equivDASEPState (p q : ℕ) : UnorderedBoxTuple p q ≃ DASEPState q p q where
  toFun f := ⟨f.1, ⟨fun r ↦ (f.2 r).2, by
    rw [filter_true_of_mem fun r _ ↦ Nat.pos_of_ne_zero (by have := (f.2 r).1; omega),
      card_univ, Fintype.card_fin]⟩⟩
  invFun μ := ⟨μ.1, fun r ↦ ⟨by
    have hEq : (univ.filter fun i : Fin q ↦ 0 < μ.1 i) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, μ.2.2])
    exact (mem_filter.mp (hEq ▸ mem_univ r : r ∈ univ.filter _)).2, μ.2.1 r⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite state-space instance for `UnorderedBoxTuple p q`. -/
instance instFintypeUnorderedBoxTuple (p q : ℕ) : Fintype (UnorderedBoxTuple p q) :=
  Fintype.ofEquiv _ (UnorderedBoxTuple.equivDASEPState p q).symm

/-- Row-sorting projection from `UnorderedBoxTuple p q` onto `RectDiagram p q`. -/
def unorderedToRRG {p q : ℕ} (f : UnorderedBoxTuple p q) : RectDiagram p q :=
  dasepToPartition (UnorderedBoxTuple.equivDASEPState p q f)
lemma unorderedToRRG_def {p q : ℕ} (f : UnorderedBoxTuple p q) :
    unorderedToRRG f = dasepToPartition (UnorderedBoxTuple.equivDASEPState p q f) := by rfl

/-- Surjectivity of `unorderedToRRG`. -/
theorem surjective_unorderedToRRG {p q : ℕ} :
    Function.Surjective (unorderedToRRG (p := p) (q := q)) := fun lam ↦
  ⟨⟨fun r ↦ lam.1.rowLen r,
    fun r ↦ ⟨RectDiagram.one_le_rowLen lam r, RectDiagram.rowLen_le lam r⟩⟩,
    RectDiagram.eq_of_partMult_eq fun i hi ↦ by
      rw [unorderedToRRG_def, partMult_dasepToPartition _ hi, partMult_eq_card_filter]; rfl⟩

/-- Off-diagonal transition weight of the unordered $q$-row growth chain over $R$. -/
noncomputable def unorderedGrowthOffDiag (R : Type*) [CommRing R] [Algebra ℚ R] (u : R)
    (n p q : ℕ) (f g : UnorderedBoxTuple p q) : R :=
  stepScale R n * ∑ r : Fin q,
    ((if g.1 = Function.update f.1 r (f.1 r + 1) then u else 0) +
      (if g.1 = Function.update f.1 r (f.1 r - 1) then 1 else 0))

/-- Transition matrix of the unordered $q$-row growth model on `UnorderedBoxTuple p q`. -/
noncomputable def unorderedGrowthMatrix (R : Type*) [CommRing R] [Algebra ℚ R] (u : R)
    (n p q : ℕ) : Matrix (UnorderedBoxTuple p q) (UnorderedBoxTuple p q) R :=
  fun f g ↦ if f = g then 1 - ∑ g' ∈ univ.erase f, unorderedGrowthOffDiag R u n p q f g'
    else unorderedGrowthOffDiag R u n p q f g
lemma unorderedGrowthMatrix_def (R : Type*) [CommRing R] [Algebra ℚ R] (u : R) (n p q : ℕ) :
    unorderedGrowthMatrix R u n p q = fun f g ↦
      if f = g then 1 - ∑ g' ∈ univ.erase f, unorderedGrowthOffDiag R u n p q f g'
      else unorderedGrowthOffDiag R u n p q f g := by rfl

private lemma sum_unorderedGrowthMatrix_fiber (R : Type*) [CommRing R] [Algebra ℚ R] (u : R)
    (n p q : ℕ) (f₀ : UnorderedBoxTuple p q) (lam : RectDiagram p q) :
    ∑ g ∈ univ.filter (fun g ↦ unorderedToRRG g = lam), unorderedGrowthMatrix R u n p q f₀ g =
      rrgMatrix R u n p q (unorderedToRRG f₀) lam := by
  have hrow (f : UnorderedBoxTuple p q) : ∑ g, unorderedGrowthMatrix R u n p q f g = 1 := by
    rw [← add_sum_erase univ (fun g ↦ unorderedGrowthMatrix R u n p q f g) (mem_univ f)]
    simp only [unorderedGrowthMatrix_def, ↓reduceIte]
    rw [sum_congr rfl fun g hg ↦ ite_eq_right (ne_of_mem_erase hg).symm]; ring
  refine fiber_sum_of_ne_and_row_sum hrow (sum_rrgMatrix_row R u n p q) f₀ (fun lam' hne ↦ ?_) lam
  have hoff : ∑ g ∈ univ.filter (fun g ↦ unorderedToRRG g = lam'),
        unorderedGrowthMatrix R u n p q f₀ g =
      ∑ g ∈ univ.filter (fun g ↦ unorderedToRRG g = lam'),
        unorderedGrowthOffDiag R u n p q f₀ g :=
    sum_congr rfl fun g hg ↦ by
      have hfg : f₀ ≠ g := fun h ↦ hne (h ▸ (mem_filter.mp hg).2)
      rw [unorderedGrowthMatrix_def]; exact ite_eq_right hfg
  rw [hoff, rrgMatrix_apply_ne R hne, rrgOffDiag_eq]
  let e := UnorderedBoxTuple.equivDASEPState p q
  let μ₀ := e f₀; let w₀ := trivialBinaryWord q q le_rfl
  have hev (f : UnorderedBoxTuple p q) : (e f).1 = f.1 := rfl
  have hw_eq (f : UnorderedBoxTuple p q) : dasepToWord (e f) = w₀ := by
    ext r; have hr : 0 < (e f).1 r := (f.2 r).1
    simp [w₀, dasepToWord_val, hr, trivialBinaryWord_val, r.isLt]
  have hup_iff (g : UnorderedBoxTuple p q) (r : Fin q) :
      g.1 = Function.update f₀.1 r (f₀.1 r + 1) ↔
        ∃ (hp : 0 < μ₀.1 r) (hl : μ₀.1 r ≤ p - 1), e g = upgradeSiteDASEP r μ₀ hp hl := by
    refine ⟨fun hg ↦ ?_, fun ⟨_, _, hEq⟩ ↦ funext fun s ↦ ?_⟩
    · have hp0 : 0 < μ₀.1 r := by rw [hev]; exact (f₀.2 r).1
      have hl0 : μ₀.1 r ≤ p - 1 := by
        have hgr := (g.2 r).2; rw [hg, Function.update_self] at hgr; rw [hev]; omega
      refine ⟨hp0, hl0, Subtype.ext (funext fun s ↦ ?_)⟩
      rw [hev, hg, upgradeSiteDASEP_val, hev]; by_cases hs : s = r <;> simp [hs]
    · have hs := congrArg (fun x : DASEPState q p q ↦ x.1 s) hEq
      rw [hev, upgradeSiteDASEP_val, hev] at hs; by_cases hsr : s = r <;> simpa [hsr] using hs
  have hdn_iff (g : UnorderedBoxTuple p q) (r : Fin q) :
      g.1 = Function.update f₀.1 r (f₀.1 r - 1) ↔
        ∃ (hge : 2 ≤ μ₀.1 r), e g = downgradeSiteDASEP r μ₀ hge := by
    refine ⟨fun hg ↦ ?_, fun ⟨_, hEq⟩ ↦ funext fun s ↦ ?_⟩
    · have hge0 : 2 ≤ μ₀.1 r := by
        have hgr := (g.2 r).1; rw [hg, Function.update_self] at hgr; rw [hev]; omega
      refine ⟨hge0, Subtype.ext (funext fun s ↦ ?_)⟩
      rw [hev, hg, downgradeSiteDASEP_val, hev]; by_cases hs : s = r <;> simp [hs]
    · have hs := congrArg (fun x : DASEPState q p q ↦ x.1 s) hEq
      rw [hev, downgradeSiteDASEP_val, hev] at hs; by_cases hsr : s = r <;> simpa [hsr] using hs
  have hcBP (g : UnorderedBoxTuple p q) :
      unorderedToRRG g = lam' ↔ dasepToCBP (e g) = (w₀, lam') := by
    rw [unorderedToRRG_def, dasepToCBP_def, hw_eq g, Prod.mk.injEq]
    exact (and_iff_right rfl).symm
  have hbij : ∑ g ∈ univ.filter (fun g ↦ unorderedToRRG g = lam'),
        unorderedGrowthOffDiag R u n p q f₀ g =
      stepScale R n * ((∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₀, lam')),
          ∑ r : Fin q, if ∃ (hp : 0 < μ₀.1 r) (hl : μ₀.1 r ≤ p - 1),
            μ = upgradeSiteDASEP r μ₀ hp hl then u else 0) +
        (∑ μ ∈ univ.filter (fun μ ↦ dasepToCBP μ = (w₀, lam')),
          ∑ r : Fin q, if ∃ (hge : 2 ≤ μ₀.1 r),
            μ = downgradeSiteDASEP r μ₀ hge then 1 else 0)) := by
    classical
    simp_rw [unorderedGrowthOffDiag, ← mul_sum]; congr 1
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    simp_rw [hup_iff, hdn_iff, hcBP]
    refine Fintype.sum_equiv e _ _ fun g ↦ ?_
    split_ifs; exacts [sum_add_distrib, (add_zero 0).symm]
  rw [hbij, sum_upgrade_fiber u μ₀ w₀ lam', sum_downgrade_fiber μ₀ w₀ lam',
    ite_eq_left (hw_eq f₀), ite_eq_left (hw_eq f₀), ← unorderedToRRG_def]

/-- Algebraic strong lumpability of `unorderedGrowthMatrix` onto `rrgMatrix`. -/
theorem isRingStronglyLumpable_unorderedGrowthMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u : R) (n p q : ℕ) :
    IsRingStronglyLumpable (unorderedGrowthMatrix R u n p q) unorderedToRRG := by
  rw [isRingStronglyLumpable_iff]; intro f₁ f₂ hφ lam
  rw [sum_unorderedGrowthMatrix_fiber, sum_unorderedGrowthMatrix_fiber, hφ]

/-- Quotient matrix of `unorderedGrowthMatrix` under `unorderedToRRG` equals `rrgMatrix`. -/
theorem ringLumpedMatrix_unorderedGrowthMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u : R) (n p q : ℕ) :
    ringLumpedMatrix (unorderedGrowthMatrix R u n p q) unorderedToRRG surjective_unorderedToRRG =
      rrgMatrix R u n p q := by
  ext ν lam; obtain ⟨f₀, hf₀⟩ := surjective_unorderedToRRG ν
  exact (ringLumpedMatrix_apply_eq (isRingStronglyLumpable_unorderedGrowthMatrix R u n p q)
    surjective_unorderedToRRG hf₀ lam).trans
    (hf₀ ▸ sum_unorderedGrowthMatrix_fiber R u n p q f₀ lam)

/-- Real strong lumpability of `unorderedGrowthMatrix` via `unorderedToRRG`. -/
theorem isStronglyLumpable_unorderedGrowthMatrix (u : ℝ) (n p q : ℕ) :
    IsStronglyLumpable (unorderedGrowthMatrix ℝ u n p q) unorderedToRRG :=
  (isRingStronglyLumpable_real_iff _ _).mp
    (isRingStronglyLumpable_unorderedGrowthMatrix ℝ u n p q)

/-- Real lumped matrix of `unorderedGrowthMatrix` under `unorderedToRRG` equals `rrgMatrix`. -/
theorem lumpedMatrix_unorderedGrowthMatrix (u : ℝ) (n p q : ℕ) :
    lumpedMatrix (unorderedGrowthMatrix ℝ u n p q) unorderedToRRG surjective_unorderedToRRG =
      rrgMatrix ℝ u n p q := by
  rw [← ringLumpedMatrix_real_eq_lumpedMatrix, ringLumpedMatrix_unorderedGrowthMatrix]

/-- Sum of `cbpMatrix` weights from $(w, \nu)$ over the `cbpToRRG`-fiber above $\lambda$ equals
`rrgMatrix R u n p q ν lam`. -/
theorem sum_cbpMatrix_fiber_eq_rrgMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) (n p q : ℕ) (w : BinaryWord n q) (ν lam : RectDiagram p q) :
    ∑ y ∈ Finset.univ.filter (fun y : CBPState n p q ↦ cbpToRRG y = lam),
        cbpMatrix R u t n p q (w, ν) y = rrgMatrix R u n p q ν lam := by
  refine fiber_sum_of_ne_and_row_sum (sum_cbpMatrix_row R u t n p q)
    (sum_rrgMatrix_row R u n p q) (w, ν) (fun lam' hne ↦ ?_) lam
  rw [cbpToRRG_apply] at hne ⊢
  have hflt : (univ.filter fun y : CBPState n p q ↦ cbpToRRG y = lam') =
      univ.image (fun w' : BinaryWord n q ↦ (w', lam')) := by ext ⟨w', ν'⟩; simp [eq_comm]
  rw [hflt, sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h), sum_eq_single w (fun w' _ hw' ↦ by
    rw [cbpMatrix_apply_ne R (fun h ↦ hne (congrArg Prod.snd h)), cbpOffDiag_eq,
      ite_eq_right (Ne.symm hw'), ite_eq_right hne]) (by simp),
    cbpMatrix_apply_ne R (fun h ↦ hne (congrArg Prod.snd h)), cbpOffDiag_eq, ite_eq_left rfl,
    rrgMatrix_apply_ne R hne]

/-- Algebraic strong lumpability of `cbpMatrix` with respect to `cbpToRRG`. -/
theorem isRingStronglyLumpable_cbpMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) (n p q : ℕ) : IsRingStronglyLumpable (cbpMatrix R u t n p q) cbpToRRG := by
  rw [isRingStronglyLumpable_iff]; rintro ⟨w₁, ν₁⟩ ⟨w₂, ν₂⟩ hφ lam
  simp only [cbpToRRG_apply] at hφ; subst hφ
  rw [sum_cbpMatrix_fiber_eq_rrgMatrix, sum_cbpMatrix_fiber_eq_rrgMatrix]

/-- Quotient matrix of `cbpMatrix` under `cbpToRRG` over $R$ equals `rrgMatrix` when $q \le n$. -/
theorem ringLumpedMatrix_cbpMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) {n p q : ℕ} (hq : q ≤ n) :
    ringLumpedMatrix (cbpMatrix R u t n p q) cbpToRRG (surjective_cbpToRRG hq) =
      rrgMatrix R u n p q := by
  ext ν lam
  exact (ringLumpedMatrix_apply_eq (isRingStronglyLumpable_cbpMatrix R u t n p q)
    (surjective_cbpToRRG hq) (cbpToRRG_apply (trivialBinaryWord n q hq, ν)) lam).trans
    (sum_cbpMatrix_fiber_eq_rrgMatrix R u t n p q (trivialBinaryWord n q hq) ν lam)

/-- Real strong lumpability of `cbpMatrix` with respect to `cbpToRRG`. -/
theorem isStronglyLumpable_cbpMatrix (u t : ℝ) (n p q : ℕ) :
    IsStronglyLumpable (cbpMatrix ℝ u t n p q) cbpToRRG :=
  (isRingStronglyLumpable_real_iff _ _).mp (isRingStronglyLumpable_cbpMatrix ℝ u t n p q)

/-- Real lumped matrix of `cbpMatrix` under `cbpToRRG` equals `rrgMatrix` when $q \le n$. -/
theorem lumpedMatrix_cbpMatrix (u t : ℝ) {n p q : ℕ} (hq : q ≤ n) :
    lumpedMatrix (cbpMatrix ℝ u t n p q) cbpToRRG (surjective_cbpToRRG hq) =
      rrgMatrix ℝ u n p q := by
  rw [← ringLumpedMatrix_real_eq_lumpedMatrix, ringLumpedMatrix_cbpMatrix ℝ u t hq]

/-- Pushforward stationarity from `cbpMatrix` to `rrgMatrix` along `cbpToRRG`. -/
theorem isStationaryMeasure_ringLumpedDist_cbpToRRG {R : Type*} [CommRing R] [Algebra ℚ R]
    {u t : R} {n p q : ℕ} (hq : q ≤ n) {π : CBPState n p q → R}
    (hπ : IsStationaryMeasure (cbpMatrix R u t n p q) π) :
    IsStationaryMeasure (rrgMatrix R u n p q) (ringLumpedDist π cbpToRRG) :=
  ringLumpedMatrix_cbpMatrix R u t hq ▸
    isStationaryMeasure_ringLumpedDist_of_isRingStronglyLumpable
      (isRingStronglyLumpable_cbpMatrix R u t n p q) (surjective_cbpToRRG hq) hπ

/-- Closed-form formula for `rrgStationaryPoly`. -/
theorem rrgStationaryPoly_apply {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (lam : RectDiagram p q) :
    rrgStationaryPoly hp hqn lam = dasepUℤ ^ (lam.1.card - q) *
      (Nat.multinomial (Finset.Icc 1 p) (partMult lam.1) : MvPolynomial (Fin 2) ℤ) := by
  let πE : RectDiagram p q → MvPolynomial (Fin 2) ℤ := fun ν ↦
    dasepUℤ ^ (ν.1.card - q) * (Nat.multinomial (Icc 1 p) (partMult ν.1) : MvPolynomial (Fin 2) ℤ)
  have hprim : MvPolynomial.IsPrimitiveStationaryPoly (rrgMatrixPoly n p q) dasepBasePt πE := by
    rw [MvPolynomial.isPrimitiveStationaryPoly_iff]
    refine ⟨?_, fun d hd ↦ ?_, fun ν ↦ ?_⟩
    · rw [rrgMatrixPoly_def, isStationaryMeasure_iff]; funext y
      simp only [Matrix.vecMul, dotProduct]
      have hdb (ν : RectDiagram p q) :
          (πE ν).map (algebraMap ℤ ℚ) * rrgMatrix _ dasepUℚ n p q ν y =
            (πE y).map (algebraMap ℤ ℚ) * rrgMatrix _ dasepUℚ n p q y ν := by
        by_cases hνy : ν = y; · subst hνy; rfl
        rw [rrgMatrix_apply_ne _ hνy, rrgMatrix_apply_ne _ (Ne.symm hνy)]
        simpa only [πE, map_mul, map_pow, map_natCast, map_dasepUℤ] using
          rrgExplicit_detailed_balance dasepUℚ n p q ν y
      simp_rw [hdb, ← mul_sum, sum_rrgMatrix_row, mul_one]
    · have h1 : πE (trivialRectDiagram p q hp) = 1 := by
        simp [πE, multinomial_trivialRectDiagram hp]
      exact isUnit_of_dvd_one (h1 ▸ hd (trivialRectDiagram p q hp))
    · simp only [πE, map_mul, map_pow, map_natCast, dasepUℤ_def, MvPolynomial.map_X,
        MvPolynomial.eval_X, dasepBasePt_apply]
      have : (0 : ℝ) < (Nat.multinomial (Icc 1 p) (partMult ν.1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.multinomial_pos (Icc 1 p) (partMult ν.1))
      positivity
  exact (congrFun (rrgStationaryPoly_eq_of hp hqn hprim) lam).symm

/-- Proportionality $\sum_{w \in S_n(1^q 0^{n-q})} \pi_{\mathrm{CBP}}(w, \lambda) =
\binom{n}{q}\, \pi_{\mathrm{RRG}}(\lambda)$ in $\mathbb{Z}[u, t]$. -/
theorem sum_cbpStationaryPoly_eq_choose_mul_rrgStationaryPoly {n p q : ℕ} (hp : 1 ≤ p)
    (hqn : q < n) (lam : RectDiagram p q) :
    ∑ w : BinaryWord n q, cbpStationaryPoly hp hqn (w, lam) =
      (Nat.choose n q : MvPolynomial (Fin 2) ℤ) * rrgStationaryPoly hp hqn lam := by
  simp_rw [cbpStationaryPoly_apply hp hqn _ lam, rrgStationaryPoly_apply hp hqn lam]
  rw [sum_const, card_univ, card_binaryWord, nsmul_eq_mul]

/-- Polynomial cross-identity $|S_n(\mu)|\, u^{|\mu|}\, \pi_{\mathrm{RRG}}(\lambda) =
|S_n(\lambda)|\, u^{|\lambda|}\, \pi_{\mathrm{RRG}}(\mu)$. -/
theorem rrgStationaryPoly_cross_mul_eq {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (lam μ : RectDiagram p q) :
    ((partPermSet n p q μ).card : MvPolynomial (Fin 2) ℤ) *
        dasepUℤ ^ μ.1.card * rrgStationaryPoly hp hqn lam =
      ((partPermSet n p q lam).card : MvPolynomial (Fin 2) ℤ) *
        dasepUℤ ^ lam.1.card * rrgStationaryPoly hp hqn μ := by
  let w₀ := trivialBinaryWord n q hqn.le
  rw [card_partPermSet_eq_choose_mul_card_alignedPermSet w₀ μ,
    card_partPermSet_eq_choose_mul_card_alignedPermSet w₀ lam,
    card_alignedPermSet, card_alignedPermSet, rrgStationaryPoly_apply, rrgStationaryPoly_apply]
  have hexp : dasepUℤ ^ μ.1.card * dasepUℤ ^ (lam.1.card - q) =
      dasepUℤ ^ lam.1.card * dasepUℤ ^ (μ.1.card - q) := by
    rw [← pow_add, ← pow_add]; congr 1
    have := RectDiagram.le_card μ; have := RectDiagram.le_card lam; omega
  push_cast
  linear_combination (Nat.choose n q : MvPolynomial (Fin 2) ℤ) *
    (Nat.multinomial (Icc 1 p) (partMult μ.1) : MvPolynomial (Fin 2) ℤ) *
    (Nat.multinomial (Icc 1 p) (partMult lam.1) : MvPolynomial (Fin 2) ℤ) * hexp

private lemma partPermSet_nonempty {n p q : ℕ} (hq : q ≤ n) (lam : RectDiagram p q) :
    (partPermSet n p q lam).Nonempty := by
  obtain ⟨ν, hν⟩ := surjective_dasepToCBP (trivialBinaryWord n q hq, lam)
  exact ⟨ν, mem_partPermSet_iff.mpr (congrArg Prod.snd hν)⟩

private lemma real_ratio_of_cross_mul {u ca cb A B : ℝ} {ka kb : ℕ}
    (hu : 0 < u) (hcb : 0 < cb) (hB : 0 < B) (hcross : cb * u ^ kb * A = ca * u ^ ka * B) :
    A / B = ca / cb * u ^ ((ka : ℤ) - (kb : ℤ)) := by
  have hden : cb * u ^ kb ≠ 0 := mul_ne_zero hcb.ne' (pow_ne_zero _ hu.ne')
  rw [zpow_sub₀ hu.ne', zpow_natCast, zpow_natCast, div_eq_iff hB.ne']
  calc A = (cb * u ^ kb * A) / (cb * u ^ kb) := (mul_div_cancel_left₀ A hden).symm
    _ = (ca * u ^ ka * B) / (cb * u ^ kb) := by rw [hcross]
    _ = ca / cb * (u ^ ka / u ^ kb) * B := by ring

/-- Real steady-state ratio $\frac{\pi_{\mathrm{RRG}}(\lambda)}{\pi_{\mathrm{RRG}}(\mu)} =
\frac{|S_n(\lambda)|}{|S_n(\mu)|} u^{|\lambda| - |\mu|}$ for $u \in (0, 1]$, $t \in \mathbb{R}$. -/
theorem rrgStationaryPoly_eval_div_eq {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (t : ℝ) (lam μ : RectDiagram p q) :
    MvPolynomial.eval ![u, t] ((rrgStationaryPoly hp hqn lam).map (algebraMap ℤ ℝ)) /
        MvPolynomial.eval ![u, t] ((rrgStationaryPoly hp hqn μ).map (algebraMap ℤ ℝ)) =
      ((partPermSet n p q lam).card : ℝ) / ((partPermSet n p q μ).card : ℝ) *
        u ^ ((lam.1.card : ℤ) - (μ.1.card : ℤ)) := by
  refine real_ratio_of_cross_mul hu0
    (Nat.cast_pos.mpr (card_pos.mpr (partPermSet_nonempty hqn.le μ)))
    (rrgStationaryPoly_eval_pos hp hqn hu0 hu1 t μ) ?_
  simpa only [map_mul, map_pow, map_natCast, dasepUℤ_def, MvPolynomial.map_X,
    MvPolynomial.eval_X, Matrix.cons_val_zero] using congrArg
      (fun P : MvPolynomial (Fin 2) ℤ ↦ MvPolynomial.eval ![u, t] (P.map (algebraMap ℤ ℝ)))
      (rrgStationaryPoly_cross_mul_eq hp hqn lam μ)

/-- Full permutation-fiber stationary polynomial sum
$\sum_{\nu \in S_n(\lambda)} \pi_{\mathrm{DASEP}}(\nu) =
u^{|\lambda| - q} |S_n(\lambda)| \pi_{\mathrm{DASEP}}(1^q 0^{n-q})$. -/
theorem sum_partPermSet_dasepStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (lam : RectDiagram p q) :
    ∑ ν ∈ partPermSet n p q lam, dasepStationaryPoly hp hqn ν = dasepUℤ ^ (lam.1.card - q) *
      ((partPermSet n p q lam).card : MvPolynomial (Fin 2) ℤ) *
      dasepStationaryPoly hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  let w₀ := trivialBinaryWord n q hqn.le
  rw [← sum_fiberwise_of_maps_to (s := partPermSet n p q lam) (t := univ) (g := dasepToWord)
    (fun _ _ ↦ mem_univ _)]
  have hfib (w : BinaryWord n q) :
      ∑ ν ∈ (partPermSet n p q lam).filter (fun ν ↦ dasepToWord ν = w),
        dasepStationaryPoly hp hqn ν = dasepUℤ ^ (lam.1.card - q) *
        ((alignedPermSet n p q w₀ lam).card : MvPolynomial (Fin 2) ℤ) *
        dasepStationaryPoly hp hqn (w₀.toDASEPState hp) := by
    have hset : (partPermSet n p q lam).filter (fun ν ↦ dasepToWord ν = w) =
        alignedPermSet n p q w lam := by ext ν; simp [and_comm]
    rw [hset, sum_alignedPermSet_dasepStationaryPoly, card_alignedPermSet w lam,
      card_alignedPermSet w₀ lam, dasepStationaryPoly_toDASEPState_eq hp hqn w w₀]
  simp_rw [hfib]; rw [sum_const, card_univ, card_binaryWord,
    card_partPermSet_eq_choose_mul_card_alignedPermSet w₀ lam, nsmul_eq_mul]; push_cast; ring

/-- Polynomial cross-identity across full permutation fibers $S_n(\lambda)$ and $S_n(\mu)$ of
$\mathrm{DASEP}(n, p, q)$. -/
theorem sum_partPermSet_dasepStationaryPoly_cross_mul_eq {n p q : ℕ} (hp : 1 ≤ p)
    (hqn : q < n) (lam μ : RectDiagram p q) :
    ((partPermSet n p q μ).card : MvPolynomial (Fin 2) ℤ) * dasepUℤ ^ μ.1.card *
        (∑ ν ∈ partPermSet n p q lam, dasepStationaryPoly hp hqn ν) =
      ((partPermSet n p q lam).card : MvPolynomial (Fin 2) ℤ) * dasepUℤ ^ lam.1.card *
        (∑ ν ∈ partPermSet n p q μ, dasepStationaryPoly hp hqn ν) := by
  rw [sum_partPermSet_dasepStationaryPoly, sum_partPermSet_dasepStationaryPoly]
  have hexp : dasepUℤ ^ μ.1.card * dasepUℤ ^ (lam.1.card - q) =
      dasepUℤ ^ lam.1.card * dasepUℤ ^ (μ.1.card - q) := by
    rw [← pow_add, ← pow_add]; congr 1
    have := RectDiagram.le_card μ; have := RectDiagram.le_card lam; omega
  linear_combination ((partPermSet n p q μ).card : MvPolynomial (Fin 2) ℤ) *
    ((partPermSet n p q lam).card : MvPolynomial (Fin 2) ℤ) *
    dasepStationaryPoly hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) * hexp

/-- Real steady-state ratio across permutation fibers $S_n(\lambda)$ and $S_n(\mu)$ of
$\mathrm{DASEP}(n, p, q)$ for $(u, t) \in (0, 1]^2$. -/
theorem sum_partPermSet_dasepStationaryPoly_eval_div_eq {n p q : ℕ} (hp : 1 ≤ p)
    (hqn : q < n) {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (lam μ : RectDiagram p q) :
    (∑ ν ∈ partPermSet n p q lam,
        MvPolynomial.eval ![u, t] ((dasepStationaryPoly hp hqn ν).map (algebraMap ℤ ℝ))) /
      (∑ ν ∈ partPermSet n p q μ,
        MvPolynomial.eval ![u, t] ((dasepStationaryPoly hp hqn ν).map (algebraMap ℤ ℝ))) =
      ((partPermSet n p q lam).card : ℝ) / ((partPermSet n p q μ).card : ℝ) *
        u ^ ((lam.1.card : ℤ) - (μ.1.card : ℤ)) := by
  have hne_μ : (partPermSet n p q μ).Nonempty := partPermSet_nonempty hqn.le μ
  refine real_ratio_of_cross_mul hu0 (Nat.cast_pos.mpr (card_pos.mpr hne_μ))
    (sum_pos (fun ν _ ↦ dasepStationaryPoly_eval_pos hp hqn hu0 hu1 ht0 ht1 ν) hne_μ) ?_
  simpa only [map_mul, map_pow, map_natCast, map_sum, dasepUℤ_def, MvPolynomial.map_X,
    MvPolynomial.eval_X, Matrix.cons_val_zero] using congrArg
      (fun P : MvPolynomial (Fin 2) ℤ ↦ MvPolynomial.eval ![u, t] (P.map (algebraMap ℤ ℝ)))
      (sum_partPermSet_dasepStationaryPoly_cross_mul_eq hp hqn lam μ)

end CbpToRrg

end Papers.arxiv_2312_09427
