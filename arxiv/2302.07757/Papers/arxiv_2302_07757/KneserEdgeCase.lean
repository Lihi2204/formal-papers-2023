module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.Defs

import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.NullityBound
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2302_07757.KneserWhiteSets
import Papers.arxiv_2302_07757.KneserZeroForcing
import Papers.arxiv_2302_07757.Preliminaries

/-!
# Edge-Case Zero Forcing Number of Generalized Kneser Graphs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
extremal upper bound and tightness theorem  in Subsection 4.1 of
`arXiv:2302.07757` (*On the diameter and zero forcing number of some graph classes in the Johnson,
Grassmann and Hamming association scheme*), together with a boundary counterexample showing the
necessity of $t + 3 \le k$:

1. `zeroForcing_genKneserGraph_edgeCase`: for
   $S \subseteq \{0, \dots, k - 2\}$ nonempty with $t = \max(S)$, $t + 3 \le k$, and
   $n = 3k - 2t \ge 2k + 1$,
   $Z(J_S(n, k)) \le Z_t(J_S(n, k)) \le Z_c(J_S(n, k)) \le \binom{n}{k} - \binom{2k - 2t}{k - t}$,
   with equality throughout when $S = \{0, \dots, t\}$.
2. `zeroForcing_genKneserGraph_edgeCase_errata`: counterexample at $(n, k, S) = (6, 2, \{0\})$
   ($t = 0 = k - 2$, $n = 3k - 2t = 6 \ge 2k + 1 = 5$), proving
   $Z(K(6, 2)) \ge M^{\mathbb{F}_2}(K(6, 2)) \ge 10 > 9 = \binom{6}{2} - \binom{4}{2}$.

## Main declarations

- `Papers.arxiv_2302_07757.zeroForcing_genKneserGraph_edgeCase`
- `Papers.arxiv_2302_07757.zeroForcing_genKneserGraph_edgeCase_errata`

## Source correspondence

- `main.tex`, Subsection 4.1 (,
  lines 563–581).

## Formalization Notes

- In Theorem  (`main.tex` lines 563–568), the hypothesis
  $S \subseteq \{0, 1, \dots, k - 2\}$ allows $t = k - 2$, for which the proof's set
  $X = (T \cap [2k - t]) \setminus \{y\}$ has cardinality $k - t - 2 = 0$, $x$ and $y$ may fail
  to exist distinctly, and at $(n, k, S) = (6, 2, \{0\})$ (so $t = 0 = k - 2$,
  $n = 3k - 2t = 6 \ge 2k + 1 = 5$) the Kneser graph $K(6, 2)$ satisfies
  $Z(K(6, 2)) \ge 10 > 9 = \binom{6}{2} - \binom{4}{2}$
  (`zeroForcing_genKneserGraph_edgeCase_errata`). The theorem holds under `S.max' hS_ne + 3 ≤ k`.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Modified White and Black Sets for `n = 3k - 2t` -/

section EdgeCaseSets

private def edgeX (n k t : ℕ) : Finset (Fin n) :=
  (tailSet n k t ∩ finPrefix n (2 * k - t)).filter (·.1 ≠ k + 1)

private def edgeV0 (n k t : ℕ) : Finset (Fin n) :=
  finPrefix n (t + 1) ∪ (tailSet n k t ∩ finPrefix n (2 * k - t))

private def edgeVPrime (n k t : ℕ) : Finset (Fin n) :=
  finPrefix n t ∪ Finset.univ.filter (fun i : Fin n ↦ i.1 = t + 1 ∨ i.1 = 2 * k - t) ∪
    edgeX n k t

private def whiteEdge (n k t : ℕ) : Finset (Finset (Fin n)) :=
  (whiteOne n k t ∪ (whiteTwo n k t).erase (edgeV0 n k t)) ∪ {edgeVPrime n k t}

private def blackSetEdge (n k t : ℕ) : Set {v : Finset (Fin n) // v.card = k} :=
  {v | v.1 ∉ whiteEdge n k t}

private lemma mem_tailSet_edge {n k t : ℕ} (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {i : Fin n} : i ∈ tailSet n k t ↔ k + 1 ≤ i.1 := by rw [mem_tailSet]; omega

private lemma mem_edgeX {n k t : ℕ} (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {i : Fin n} : i ∈ edgeX n k t ↔ k + 1 < i.1 ∧ i.1 < 2 * k - t := by
  simp only [edgeX, Finset.mem_filter, Finset.mem_inter, mem_tailSet_edge hn hn2, mem_finPrefix]
  omega

private lemma mem_edgeVPrime {n k t : ℕ} (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {i : Fin n} : i ∈ edgeVPrime n k t ↔
      i.1 < t ∨ i.1 = t + 1 ∨ (k + 1 < i.1 ∧ i.1 < 2 * k - t) ∨ i.1 = 2 * k - t := by
  simp only [edgeVPrime, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_finPrefix, mem_edgeX hn hn2]; tauto

private lemma tailSet_inter_eq_insert {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    let y : Fin n := ⟨k + 1, by omega⟩
    tailSet n k t ∩ finPrefix n (2 * k - t) = insert y (edgeX n k t) ∧ y ∉ edgeX n k t := by
  intro y; refine ⟨?_, by rw [mem_edgeX hn hn2]; dsimp [y]; omega⟩
  ext i; simp only [Finset.mem_inter, mem_tailSet_edge hn hn2, mem_finPrefix, Finset.mem_insert,
    mem_edgeX hn hn2, Fin.ext_iff]; dsimp [y]; omega

private lemma tailSet_inter_card_edge {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    (tailSet n k t ∩ finPrefix n (2 * k - t)).card = k - t - 1 := by
  rw [show tailSet n k t ∩ finPrefix n (2 * k - t) =
      finPrefix n (2 * k - t) \ finPrefix n (k + 1) from by ext i; simp only
      [Finset.mem_inter, Finset.mem_sdiff, mem_tailSet_edge hn hn2, mem_finPrefix]; omega,
    Finset.card_sdiff_of_subset (finPrefix_mono (by omega)), finPrefix_card (by omega),
    finPrefix_card (by omega)]; omega

private lemma edgeX_card {n k t : ℕ} (htk3 : t + 3 ≤ k) (hn : n = 3 * k - 2 * t)
    (hn2 : 2 * k + 1 ≤ n) : (edgeX n k t).card = k - t - 2 := by
  obtain ⟨hins, hy_not⟩ := tailSet_inter_eq_insert htk3 hn hn2
  have hc := tailSet_inter_card_edge htk3 hn hn2
  rw [hins, Finset.card_insert_of_notMem hy_not] at hc; omega

private lemma tailSet_sdiff_card_edge {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    (tailSet n k t \ finPrefix n (2 * k - t)).card = k - t := by
  have heq : tailSet n k t \ finPrefix n (2 * k - t) = Finset.univ \ finPrefix n (2 * k - t) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_tailSet_edge hn hn2,
      mem_finPrefix]; omega
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    finPrefix_card (by omega)]; omega

private lemma edgeV0_mem_whiteTwo {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) : edgeV0 n k t ∈ whiteTwo n k t := by
  rw [mem_whiteTwo_iff (by omega) hn2]
  have hdisj : Disjoint (finPrefix n (t + 1)) (tailSet n k t ∩ finPrefix n (2 * k - t)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [mem_finPrefix] at h1; rw [Finset.mem_inter, mem_tailSet_edge hn hn2] at h2; omega
  refine ⟨?_, Finset.union_subset (finPrefix_mono (by omega)) Finset.inter_subset_right,
    Finset.subset_union_left⟩
  rw [edgeV0, Finset.card_union_of_disjoint hdisj, finPrefix_card (by omega),
    tailSet_inter_card_edge htk3 hn hn2]; omega

private lemma edgeVPrime_card {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) : (edgeVPrime n k t).card = k := by
  have heq : edgeVPrime n k t =
      insert ⟨t + 1, by omega⟩ (insert ⟨2 * k - t, by omega⟩ (finPrefix n t ∪ edgeX n k t)) := by
    ext i; simp only [mem_edgeVPrime hn hn2, Finset.mem_insert, Finset.mem_union, mem_finPrefix,
      mem_edgeX hn hn2, Fin.ext_iff]; tauto
  rw [heq, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_union,
      mem_finPrefix, mem_edgeX hn hn2, Fin.ext_iff]; omega), Finset.card_insert_of_notMem (by
      simp only [Finset.mem_union, mem_finPrefix, mem_edgeX hn hn2]; omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [mem_finPrefix] at h1; rw [mem_edgeX hn hn2] at h2; omega),
    finPrefix_card (by omega), edgeX_card htk3 hn hn2]; omega

private lemma notMem_whiteOne_of_val {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) {M : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ M) (hzt : t ≤ z.1) (hzk : z.1 ≤ k) : M ∉ whiteOne n k t := fun h1 ↦ by
  rcases Finset.mem_union.mp (((mem_whiteOne_iff_subset htk hn2).mp h1).2.2 hz) with hT | hP
  · rw [mem_tailSet_edge hn hn2] at hT; omega
  · rw [mem_finPrefix] at hP; omega

private lemma edgeVPrime_notMem_white {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    edgeVPrime n k t ∉ whiteOne n k t ∪ whiteTwo n k t := by
  rw [Finset.mem_union]; rintro (h1 | h2)
  · exact notMem_whiteOne_of_val (by omega) hn hn2
      ((mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inl rfl)) : (⟨t + 1, by omega⟩ : Fin n) ∈ _)
      (by dsimp; omega) (by dsimp; omega) h1
  · have hP := ((mem_whiteTwo_iff (by omega) hn2).mp h2).2.1
      ((mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inr rfl))) :
        (⟨2 * k - t, by omega⟩ : Fin n) ∈ _)
    rw [mem_finPrefix] at hP; dsimp at hP; omega

private lemma whiteEdge_card {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    (whiteEdge n k t).card = (2 * k - 2 * t).choose (k - t) := by
  have hv0 := edgeV0_mem_whiteTwo htk3 hn hn2
  have hv' := edgeVPrime_notMem_white htk3 hn hn2
  have hdisj := (disjoint_whiteOne_whiteTwo (n := n) (k := k) (t := t) (by omega) hn2).mono_right
    (Finset.erase_subset (edgeV0 n k t) (whiteTwo n k t))
  have hpos : 0 < (whiteTwo n k t).card := Finset.card_pos.mpr ⟨_, hv0⟩
  rw [whiteEdge, Finset.union_singleton, Finset.card_insert_of_notMem (fun h ↦ hv'
    ((Finset.mem_union.mp h).elim (Finset.mem_union_left _)
      fun h2 ↦ Finset.mem_union_right _ (Finset.mem_of_mem_erase h2))),
    Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv0]
  have hu := card_whiteOne_union_whiteTwo (n := n) (k := k) (t := t) (by omega) hn2
  rw [Finset.card_union_of_disjoint (disjoint_whiteOne_whiteTwo (by omega) hn2)] at hu; omega

private lemma blackSetEdge_ncard {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    (blackSetEdge n k t).ncard = n.choose k - (2 * k - 2 * t).choose (k - t) := by
  have hcard_mem : ∀ A ∈ whiteEdge n k t, A.card = k := fun A hA ↦ by
    rcases Finset.mem_union.mp hA with h12 | hv'
    · exact (Finset.mem_union.mp h12).elim
        (fun h1 ↦ ((mem_whiteOne_iff (by omega) hn2).mp h1).1)
        fun h2 ↦ ((mem_whiteTwo_iff (by omega) hn2).mp (Finset.mem_of_mem_erase h2)).1
    · rw [Finset.mem_singleton.mp hv']; exact edgeVPrime_card htk3 hn hn2
  let W : Finset {v : Finset (Fin n) // v.card = k} :=
    (whiteEdge n k t).attach.image fun A ↦ ⟨A.1, hcard_mem A.1 A.2⟩
  have hW_mem : ∀ v, v ∈ W ↔ v.1 ∈ whiteEdge n k t := fun v ↦
    Finset.mem_image.trans ⟨fun ⟨A, _, h⟩ ↦ h ▸ A.2,
      fun hv ↦ ⟨⟨v.1, hv⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  have hcompl : (W : Set {v : Finset (Fin n) // v.card = k})ᶜ = blackSetEdge n k t := by
    ext v; simp [blackSetEdge, hW_mem]
  have hcard : W.card = (2 * k - 2 * t).choose (k - t) := by
    dsimp only [W]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (by simpa using congrArg Subtype.val h)),
      Finset.card_attach, whiteEdge_card htk3 hn hn2]
  rw [← hcompl, Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    card_genJohnsonGraph_vert, hcard]

private lemma blackSetEdge_nonempty {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) : (blackSetEdge n k t).Nonempty := by
  have hv0 := edgeV0_mem_whiteTwo htk3 hn hn2
  refine ⟨⟨edgeV0 n k t, ((mem_whiteTwo_iff (by omega) hn2).mp hv0).1⟩, fun hm ↦ ?_⟩
  rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hm
  rcases hm with (h1 | h2) | h3
  · exact Finset.disjoint_left.mp (disjoint_whiteOne_whiteTwo (by omega) hn2) h1 hv0
  · exact Finset.notMem_erase _ _ h2
  · exact edgeVPrime_notMem_white htk3 hn hn2 (Finset.mem_union_right _ (h3 ▸ hv0))

end EdgeCaseSets

/-! ### 2. Five-Stage Zero Forcing Proof for `blackSetEdge` -/

section ZeroForcingProof

private lemma card_insert_finPrefix_ge {n t : ℕ} (htn : t ≤ n) {z : Fin n}
    {A B : Finset (Fin n)} (hzA : z ∈ A) (hzB : z ∉ finPrefix n t)
    (hPA : finPrefix n t ⊆ A) (hAB : A ⊆ B) : t + 1 ≤ B.card := by
  have hle := Finset.card_le_card ((Finset.insert_subset_iff.mpr ⟨hzA, hPA⟩).trans hAB)
  rwa [Finset.card_insert_of_notMem hzB, finPrefix_card htn] at hle

private lemma pivotOne_eq_edgeV0_of_mem_whiteTwo {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) {A : Finset (Fin n)}
    (hA1 : A ∈ whiteOne n k t) (hP2 : pivotOne n k t A ∈ whiteTwo n k t) :
    pivotOne n k t A = edgeV0 n k t := by
  have h2sub := ((mem_whiteTwo_iff (by omega) hn2).mp hP2).2.1
  have hts_eq : tailSet n k t \ finPrefix n (2 * k - t) = A ∩ tailSet n k t :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_inter.mpr ⟨by_contra fun hzv ↦
      (Finset.mem_sdiff.mp hz).2 (h2sub (pivotOne_def n k t A ▸ Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, hzv⟩))), (Finset.mem_sdiff.mp hz).1⟩)
      (by rw [tailSet_sdiff_card_edge htk3 hn hn2,
        ((mem_whiteOne_iff (by omega) hn2).mp hA1).2.1])
  rw [pivotOne_def, edgeV0, Finset.union_comm]; congr 1; ext z
  rw [Finset.mem_sdiff, Finset.mem_inter]
  refine ⟨fun ⟨hzT, hzv⟩ ↦ ⟨hzT, by_contra fun hzP ↦ hzv
    (Finset.mem_inter.mp (hts_eq ▸ Finset.mem_sdiff.mpr ⟨hzT, hzP⟩)).1⟩,
    fun ⟨hzT, hzP⟩ ↦ ⟨hzT, fun hzv ↦
      (Finset.mem_sdiff.mp (hts_eq.symm ▸ Finset.mem_inter.mpr ⟨hzv, hzT⟩)).2 hzP⟩⟩

private def edgeXPlus (n k t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 = 2 * k - t) ∪ edgeX n k t

private lemma edgeXPlus_eq_insert {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    edgeXPlus n k t = insert ⟨2 * k - t, by omega⟩ (edgeX n k t) := by
  ext i; simp only [edgeXPlus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Fin.ext_iff]

private lemma edgeX_subset_tailSet {n k t : ℕ} (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    edgeX n k t ⊆ tailSet n k t :=
  fun _ hz ↦ (mem_tailSet_edge hn hn2).mpr ((mem_edgeX hn hn2).mp hz).1.le

private lemma edgeX_subset_finPrefix {n k t : ℕ} (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    edgeX n k t ⊆ finPrefix n (2 * k - t) :=
  fun _ hz ↦ mem_finPrefix.mpr ((mem_edgeX hn hn2).mp hz).2

private lemma edgeX_subset_edgeVPrime {n k t : ℕ} (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    edgeX n k t ⊆ edgeVPrime n k t :=
  fun _ hz ↦ (mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inl ((mem_edgeX hn hn2).mp hz))))

private lemma finPrefix_subset_edgeVPrime {n k t : ℕ} (hn : n = 3 * k - 2 * t)
    (hn2 : 2 * k + 1 ≤ n) : finPrefix n t ⊆ edgeVPrime n k t :=
  fun _ hz ↦ (mem_edgeVPrime hn hn2).mpr (Or.inl (mem_finPrefix.mp hz))

private lemma notMem_y_of_edgeX_subset {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {C : Finset (Fin n)} (hC : C ∈ (whiteTwo n k t).erase (edgeV0 n k t))
    (hXC : edgeX n k t ⊆ C) : (⟨k + 1, by omega⟩ : Fin n) ∉ C := fun hyC ↦ by
  have hC2 := (mem_whiteTwo_iff (by omega) hn2).mp (Finset.mem_of_mem_erase hC)
  have hv0c := ((mem_whiteTwo_iff (by omega) hn2).mp (edgeV0_mem_whiteTwo htk3 hn hn2)).1
  have heq := Finset.eq_of_subset_of_card_le (Finset.union_subset hC2.2.2
    ((tailSet_inter_eq_insert htk3 hn hn2).1 ▸ Finset.insert_subset_iff.mpr ⟨hyC, hXC⟩))
    (by dsimp [edgeV0] at hv0c; rw [hv0c, hC2.1])
  exact Finset.notMem_erase _ _ (heq ▸ hC)

private def edgeB1 (n k t : ℕ) : Set {v : Finset (Fin n) // v.card = k} :=
  {v | v.1 ∉ (whiteTwo n k t).erase (edgeV0 n k t) ∧ v.1 ≠ edgeVPrime n k t ∧
    ¬ (v.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ v.1)}

private def edgeB2 (n k t : ℕ) : Set {v : Finset (Fin n) // v.card = k} :=
  {v | ¬ (v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ edgeX n k t ⊆ v.1) ∧
    v.1 ≠ edgeVPrime n k t ∧ ¬ (v.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ v.1)}

private def edgeB3 (n k t : ℕ) : Set {v : Finset (Fin n) // v.card = k} :=
  {v | v.1 ≠ edgeVPrime n k t ∧ ¬ (v.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ v.1)}

private def edgeB4 (n k t : ℕ) : Set {v : Finset (Fin n) // v.card = k} :=
  {v | ¬ (v.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ v.1)}

private lemma forcing_step {V : Type*} {G : SimpleGraph V} {B₀ B₁ B₂ : Set V}
    {A B : List (V × V)} (hA : G.IsForcingSeq B₀ A) (hAB : B₀ ∪ {v | v ∈ A.map Prod.snd} = B₁)
    (hB : G.IsForcingSeq B₁ B) (hBC : B₁ ∪ {v | v ∈ B.map Prod.snd} = B₂) :
    G.IsForcingSeq B₀ (A ++ B) ∧ B₀ ∪ {v | v ∈ (A ++ B).map Prod.snd} = B₂ :=
  ⟨isForcingSeq_append hA (hAB.symm ▸ hB), by
    rw [← hBC, ← hAB]; ext v; simp [List.map_append]; tauto⟩

private lemma edge_forcing_stage12 {n k t : ℕ} {S : Finset ℕ}
    (ht_mem : t ∈ S) (hle_t : ∀ m ∈ S, m ≤ t) (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    ∃ L : List ({v : Finset (Fin n) // v.card = k} × {v : Finset (Fin n) // v.card = k}),
      (genJohnsonGraph n k S).IsForcingSeq (blackSetEdge n k t) L ∧
      blackSetEdge n k t ∪ {v | v ∈ L.map Prod.snd} = edgeB2 n k t := by
  have htk : t + 2 ≤ k := by omega
  let V := {v : Finset (Fin n) // v.card = k}; let G := genJohnsonGraph n k S
  let xt : Fin n := ⟨t, by omega⟩; let x : Fin n := ⟨2 * k - t, by omega⟩
  have hXP : edgeXPlus n k t = insert x (edgeX n k t) := edgeXPlus_eq_insert htk3 hn hn2
  have hx_T : x ∈ tailSet n k t := (mem_tailSet_edge hn hn2).mpr (by dsimp [x]; omega)
  have hx_notP : x ∉ finPrefix n (2 * k - t) := by rw [mem_finPrefix]; dsimp [x]; omega
  have hxt_nv' : xt ∉ edgeVPrime n k t := by rw [mem_edgeVPrime hn hn2]; dsimp [xt]; omega
  have hx_v' : x ∈ edgeVPrime n k t := (mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨L₁, hL₁, hs1⟩ : ∃ L₁ : List (V × V), G.IsForcingSeq (blackSetEdge n k t) L₁ ∧
      blackSetEdge n k t ∪ {v | v ∈ L₁.map Prod.snd} = edgeB1 n k t := by
    let W₁a : Finset V := Finset.univ.filter fun v ↦
      v.1 ∈ whiteOne n k t ∧ ¬ edgeXPlus n k t ⊆ v.1
    let w₁ : V → V := fun v ↦
      if hv : v.1 ∈ whiteOne n k t then ⟨pivotOne n k t v.1, pivotOne_card htk hn2 hv⟩ else v
    let L₁ := W₁a.toList.map fun v ↦ (w₁ v, v)
    refine ⟨L₁, isForcingSeq_map_of_forall_zeroForces W₁a.nodup_toList w₁ fun v hv ↦ ?_, ?_⟩
    · rw [Finset.mem_toList, Finset.mem_filter] at hv; obtain ⟨hv1, hnsub⟩ := hv.2
      have hw_val : (w₁ v).1 = pivotOne n k t v.1 := by simp [w₁, hv1]
      have hxt_P : xt ∈ pivotOne n k t v.1 := pivotOne_def n k t v.1 ▸
        Finset.mem_union_right _ (mem_finPrefix.mpr (Nat.lt_succ_self t))
      have hwB : w₁ v ∈ blackSetEdge n k t := by
        change (w₁ v).1 ∉ whiteEdge n k t
        rw [hw_val, whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
        rintro ((h1 | h2) | h3)
        · exact notMem_whiteOne_of_val htk hn hn2 hxt_P le_rfl (by dsimp [xt]; omega) h1
        · exact Finset.notMem_erase _ _ (pivotOne_eq_edgeV0_of_mem_whiteTwo htk3 hn hn2 hv1
            (Finset.mem_of_mem_erase h2) ▸ h2)
        · exact hxt_nv' (h3 ▸ hxt_P)
      have hvB : v ∉ blackSetEdge n k t :=
        fun h ↦ h (Finset.mem_union_left _ (Finset.mem_union_left _ hv1))
      have hadj : G.Adj (w₁ v) v := ⟨fun h ↦ hvB (h ▸ hwB), by
        change ((w₁ v).1 ∩ v.1).card ∈ S
        rw [hw_val, pivotOne_inter_self htk hn2 hv1, finPrefix_card (by omega)]; exact ht_mem⟩
      refine (G.zeroForces_iff _ _ _).mpr ⟨hwB, hvB, hadj, fun u hadj_u huB ↦ ?_⟩
      simp only [blackSetEdge, Set.mem_ofPred_eq, not_not, whiteEdge, Finset.mem_union,
        Finset.mem_singleton] at huB
      have hle : (pivotOne n k t v.1 ∩ u.1).card ≤ t := by
        have hcard := hle_t _ ((genJohnsonGraph_adj _ _).mp hadj_u).2; rwa [hw_val] at hcard
      rcases huB with (h1 | h2) | hu_v'
      · exact Subtype.ext
          (eq_of_pivotOne_inter_card_le htk hn2 hv1 (Finset.mem_union_left _ h1) hle)
      · exact Subtype.ext (eq_of_pivotOne_inter_card_le htk hn2 hv1
          (Finset.mem_union_right _ (Finset.mem_of_mem_erase h2)) hle)
      · exfalso; rw [hXP] at hnsub; obtain ⟨z, hz_ins, hz_nv⟩ := Finset.not_subset.mp hnsub
        have hz_T : z ∈ tailSet n k t :=
          (Finset.mem_insert.mp hz_ins).elim (· ▸ hx_T) (edgeX_subset_tailSet hn hn2 ·)
        have := card_insert_finPrefix_ge (by omega)
          (Finset.mem_inter.mpr ⟨pivotOne_def n k t v.1 ▸ Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hz_T, hz_nv⟩), hu_v'.symm ▸ (Finset.mem_insert.mp hz_ins).elim
            (· ▸ hx_v') (edgeX_subset_edgeVPrime hn hn2 ·)⟩)
          (Finset.disjoint_right.mp (disjoint_finPrefix_tailSet (m := t) (by omega)) hz_T)
          (Finset.subset_inter (pivotOne_def n k t v.1 ▸ Finset.subset_union_right.trans'
            (finPrefix_mono (Nat.le_succ t)))
            (hu_v'.symm ▸ finPrefix_subset_edgeVPrime hn hn2))
          Finset.Subset.rfl; omega
    · ext v; have hmem : v ∈ L₁.map Prod.snd ↔ v.1 ∈ whiteOne n k t ∧ ¬ edgeXPlus n k t ⊆ v.1 :=
        by simp [L₁, W₁a, Function.comp_def]
      simp only [Set.mem_union, Set.mem_ofPred_eq, hmem, blackSetEdge, edgeB1, whiteEdge,
        Finset.mem_union, Finset.mem_singleton]
      by_cases h1 : v.1 ∈ whiteOne n k t
      · have hv2 : v.1 ∉ (whiteTwo n k t).erase (edgeV0 n k t) := fun h2 ↦
          Finset.disjoint_left.mp (disjoint_whiteOne_whiteTwo (by omega) hn2) h1
            (Finset.mem_of_mem_erase h2)
        have hv3 : v.1 ≠ edgeVPrime n k t := fun h3 ↦
          edgeVPrime_notMem_white htk3 hn hn2 (Finset.mem_union_left _ (h3 ▸ h1))
        tauto
      · tauto
  obtain ⟨L₂, hL₂, hs2⟩ : ∃ L₂ : List (V × V), G.IsForcingSeq (edgeB1 n k t) L₂ ∧
      edgeB1 n k t ∪ {v | v ∈ L₂.map Prod.snd} = edgeB2 n k t := by
    let W₂a : Finset V := Finset.univ.filter fun v ↦
      v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ ¬ edgeX n k t ⊆ v.1
    let w₂ : V → V := fun v ↦
      if hv : v.1 ∈ whiteTwo n k t then ⟨pivotTwo n k t v.1, pivotTwo_card htk hn2 hv⟩ else v
    let L₂ := W₂a.toList.map fun v ↦ (w₂ v, v)
    refine ⟨L₂, isForcingSeq_map_of_forall_zeroForces W₂a.nodup_toList w₂ fun v hv ↦ ?_, ?_⟩
    · rw [Finset.mem_toList, Finset.mem_filter] at hv; obtain ⟨hv2e, hnsub⟩ := hv.2
      have hv2 := Finset.mem_of_mem_erase hv2e
      have hw_val : (w₂ v).1 = pivotTwo n k t v.1 := by simp [w₂, hv2]
      have hP2_sub : pivotTwo n k t v.1 ⊆ finPrefix n (2 * k - t) := pivotTwo_def n k t v.1 ▸
        Finset.union_subset Finset.sdiff_subset (finPrefix_mono (by omega))
      have hwB : w₂ v ∈ edgeB1 n k t :=
        ⟨fun h ↦ pivotTwo_notMem_whiteTwo htk hn2 hv2 (hw_val ▸ Finset.mem_of_mem_erase h),
          fun heq ↦ hx_notP (hP2_sub (hw_val ▸ heq ▸ hx_v')), fun ⟨h1, _⟩ ↦ by
          have hAT := ((mem_whiteOne_iff htk hn2).mp (hw_val ▸ h1)).2.1
          have hle := (Finset.card_le_card (Finset.inter_subset_inter hP2_sub Finset.Subset.rfl :
            pivotTwo n k t v.1 ∩ tailSet n k t ⊆
              finPrefix n (2 * k - t) ∩ tailSet n k t)).trans
            (by rw [Finset.inter_comm, tailSet_inter_card_edge htk3 hn hn2]); omega⟩
      have hvB : v ∉ edgeB1 n k t := fun h ↦ h.1 hv2e
      have hadj : G.Adj (w₂ v) v := ⟨fun h ↦ hvB (h ▸ hwB), by
        change ((w₂ v).1 ∩ v.1).card ∈ S
        rw [hw_val, pivotTwo_inter_self htk hn2 hv2, finPrefix_card (by omega)]; exact ht_mem⟩
      refine (G.zeroForces_iff _ _ _).mpr ⟨hwB, hvB, hadj, fun u hadj_u huB ↦ ?_⟩
      dsimp only [edgeB1, Set.mem_ofPred_eq] at huB
      have hle : (pivotTwo n k t v.1 ∩ u.1).card ≤ t := by
        have hcard := hle_t _ ((genJohnsonGraph_adj _ _).mp hadj_u).2; rwa [hw_val] at hcard
      by_cases hu2 : u.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t)
      · exact Subtype.ext
          (eq_of_pivotTwo_inter_card_le htk hn2 hv2 (Finset.mem_of_mem_erase hu2) hle)
      · exfalso; obtain ⟨z, hzX, hz_nv⟩ := Finset.not_subset.mp hnsub
        have hz_u : z ∈ u.1 ∧ finPrefix n t ⊆ u.1 := by
          by_cases huv' : u.1 = edgeVPrime n k t
          · rw [huv']
            exact ⟨edgeX_subset_edgeVPrime hn hn2 hzX, finPrefix_subset_edgeVPrime hn hn2⟩
          · have hu1b : u.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ u.1 := by tauto
            rw [hXP] at hu1b
            exact ⟨hu1b.2 (Finset.mem_insert_of_mem hzX),
              ((mem_whiteOne_iff htk hn2).mp hu1b.1).2.2⟩
        have := card_insert_finPrefix_ge (by omega)
          (Finset.mem_inter.mpr ⟨pivotTwo_def n k t v.1 ▸ Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨edgeX_subset_finPrefix hn hn2 hzX, hz_nv⟩), hz_u.1⟩)
          (Finset.disjoint_right.mp (disjoint_finPrefix_tailSet (m := t) (by omega))
            (edgeX_subset_tailSet hn hn2 hzX))
          (Finset.subset_inter (pivotTwo_def n k t v.1 ▸ Finset.subset_union_right) hz_u.2)
          Finset.Subset.rfl; omega
    · ext v; have hmem : v ∈ L₂.map Prod.snd ↔
          v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ ¬ edgeX n k t ⊆ v.1 := by
        simp [L₂, W₂a, Function.comp_def]
      simp only [Set.mem_union, Set.mem_ofPred_eq, hmem, edgeB1, edgeB2]
      by_cases h2 : v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t)
      · have hv1 : v.1 ∉ whiteOne n k t := fun h1 ↦ Finset.disjoint_left.mp
          (disjoint_whiteOne_whiteTwo (by omega) hn2) h1 (Finset.mem_of_mem_erase h2)
        have hv3 : v.1 ≠ edgeVPrime n k t := fun h3 ↦ edgeVPrime_notMem_white htk3 hn hn2
          (Finset.mem_union_right _ (h3 ▸ Finset.mem_of_mem_erase h2))
        tauto
      · tauto
  exact ⟨_, forcing_step hL₁ hs1 hL₂ hs2⟩

private lemma edge_forcing_stage3 {n k t : ℕ} {S : Finset ℕ}
    (ht_mem : t ∈ S) (hle_t : ∀ m ∈ S, m ≤ t) (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    ∃ L : List ({v : Finset (Fin n) // v.card = k} × {v : Finset (Fin n) // v.card = k}),
      (genJohnsonGraph n k S).IsForcingSeq (edgeB2 n k t) L ∧
      edgeB2 n k t ∪ {v | v ∈ L.map Prod.snd} = edgeB3 n k t := by
  have htk : t + 2 ≤ k := by omega
  let V := {v : Finset (Fin n) // v.card = k}; let G := genJohnsonGraph n k S
  let y : Fin n := ⟨k + 1, by omega⟩; let x : Fin n := ⟨2 * k - t, by omega⟩
  have hXP : edgeXPlus n k t = insert x (edgeX n k t) := edgeXPlus_eq_insert htk3 hn hn2
  have hx_notP : x ∉ finPrefix n (2 * k - t) := by rw [mem_finPrefix]; dsimp [x]; omega
  have hx_v' : x ∈ edgeVPrime n k t := (mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inr rfl)))
  let W₂b : Finset V := Finset.univ.filter fun v ↦
    v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ edgeX n k t ⊆ v.1
  let w₃ : V → V := fun v ↦
    if hv : v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ edgeX n k t ⊆ v.1 then
      have hy_P2 : y ∈ pivotTwo n k t v.1 := pivotTwo_def n k t v.1 ▸ Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨mem_finPrefix.mpr (by dsimp [y]; omega),
          notMem_y_of_edgeX_subset htk3 hn hn2 hv.1 hv.2⟩)
      have hx_nP2 : x ∉ pivotTwo n k t v.1 := fun hxP ↦ by
        rw [pivotTwo_def] at hxP
        exact (Finset.mem_union.mp hxP).elim (fun h ↦ hx_notP (Finset.mem_sdiff.mp h).1)
          fun h ↦ hx_notP (finPrefix_mono (by omega) h)
      ⟨insert x ((pivotTwo n k t v.1).erase y), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hx_nP2 (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hy_P2, pivotTwo_card htk hn2 (Finset.mem_of_mem_erase hv.1)]
        omega⟩
    else v
  let L₃ := W₂b.toList.map fun v ↦ (w₃ v, v)
  refine ⟨L₃, isForcingSeq_map_of_forall_zeroForces W₂b.nodup_toList w₃ fun v hv ↦ ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_filter] at hv; obtain ⟨hv2e, hvX⟩ := hv.2
    have hv2 := Finset.mem_of_mem_erase hv2e
    have hw_val : (w₃ v).1 = insert x ((pivotTwo n k t v.1).erase y) := by
      dsimp only [w₃]; split_ifs with h; exacts [rfl, absurd ⟨hv2e, hvX⟩ h]
    have hX_disj : Disjoint (w₃ v).1 (edgeX n k t) := by
      rw [hw_val, Finset.disjoint_left]; intro z hz1 hzX
      rcases Finset.mem_insert.mp hz1 with rfl | hzP
      · exact hx_notP (edgeX_subset_finPrefix hn hn2 hzX)
      · rw [pivotTwo_def] at hzP
        exact (Finset.mem_union.mp (Finset.mem_of_mem_erase hzP)).elim
          (fun h ↦ (Finset.mem_sdiff.mp h).2 (hvX hzX))
          fun h ↦ Finset.disjoint_left.mp (disjoint_finPrefix_tailSet (m := t) (by omega))
            h (edgeX_subset_tailSet hn hn2 hzX)
    have hX_ne : (edgeX n k t).Nonempty :=
      Finset.card_pos.mp (by rw [edgeX_card htk3 hn hn2]; omega)
    have hx_w3 : x ∈ (w₃ v).1 := hw_val ▸ Finset.mem_insert_self _ _
    have hx_nv : x ∉ v.1 := fun h ↦ hx_notP (((mem_whiteTwo_iff htk hn2).mp hv2).2.1 h)
    have hPt_w3 : finPrefix n t ⊆ (w₃ v).1 := fun z hz ↦ by
      rw [hw_val]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ by
        have hy : z.1 = k + 1 := congrArg Fin.val h; rw [mem_finPrefix] at hz; omega,
        pivotTwo_def n k t v.1 ▸ Finset.mem_union_right _ hz⟩)
    have hwB : w₃ v ∈ edgeB2 n k t := ⟨fun ⟨h1, _⟩ ↦ hx_notP
      (((mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase h1)).2.1 hx_w3),
      fun heq ↦ let ⟨z, hzX⟩ := hX_ne
        Finset.disjoint_left.mp hX_disj (heq ▸ edgeX_subset_edgeVPrime hn hn2 hzX) hzX,
      fun ⟨_, hsub⟩ ↦ let ⟨z, hzX⟩ := hX_ne
        Finset.disjoint_left.mp hX_disj (hXP ▸ hsub <| Finset.mem_insert_of_mem hzX) hzX⟩
    have hvB : v ∉ edgeB2 n k t := fun h ↦ h.1 ⟨hv2e, hvX⟩
    have hadj : G.Adj (w₃ v) v := ⟨fun h ↦ hvB (h ▸ hwB), by
      have hinter : (w₃ v).1 ∩ v.1 = finPrefix n t := by
        rw [hw_val]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun ⟨h, hzv⟩ ↦ h.elim (fun hzx ↦ absurd (hzx ▸ hzv) hx_nv) fun ⟨_, hzP⟩ ↦
          pivotTwo_inter_self htk hn2 hv2 ▸ Finset.mem_inter.mpr ⟨hzP, hzv⟩, fun hzP ↦ ⟨?_,
            ((mem_whiteTwo_iff htk hn2).mp hv2).2.2 (finPrefix_mono (Nat.le_succ t) hzP)⟩⟩
        have h := hPt_w3 hzP; rw [hw_val, Finset.mem_insert, Finset.mem_erase] at h; exact h
      rw [hinter, finPrefix_card (by omega)]; exact ht_mem⟩
    refine (G.zeroForces_iff _ _ _).mpr ⟨hwB, hvB, hadj, fun u hadj_u huB ↦ ?_⟩
    dsimp only [edgeB2, Set.mem_ofPred_eq] at huB
    have hle : ((w₃ v).1 ∩ u.1).card ≤ t := hle_t _ ((genJohnsonGraph_adj _ _).mp hadj_u).2
    by_cases hu2 : u.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ edgeX n k t ⊆ u.1
    · have hu2m := Finset.mem_of_mem_erase hu2.1
      have hy_nu := notMem_y_of_edgeX_subset htk3 hn hn2 hu2.1 hu2.2
      have hx_nu : x ∉ u.1 := fun h ↦ hx_notP (((mem_whiteTwo_iff htk hn2).mp hu2m).2.1 h)
      have hinter_eq : (w₃ v).1 ∩ u.1 = pivotTwo n k t v.1 ∩ u.1 := by
        rw [hw_val]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h, hzu⟩ ↦ ⟨h.elim (fun hzx ↦ absurd (hzx ▸ hzu) hx_nu) (·.2), hzu⟩,
          fun ⟨hzP, hzu⟩ ↦ ⟨Or.inr ⟨fun hzy ↦ by subst hzy; exact hy_nu hzu, hzP⟩, hzu⟩⟩
      rw [hinter_eq] at hle
      exact Subtype.ext (eq_of_pivotTwo_inter_card_le htk hn2 hv2 hu2m hle)
    · exfalso; have hx_u : x ∈ u.1 ∧ finPrefix n t ⊆ u.1 := by
        by_cases huv' : u.1 = edgeVPrime n k t
        · rw [huv']; exact ⟨hx_v', finPrefix_subset_edgeVPrime hn hn2⟩
        · have hu1b : u.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ u.1 := by tauto
          rw [hXP] at hu1b
          exact ⟨hu1b.2 (Finset.mem_insert_self _ _),
            ((mem_whiteOne_iff htk hn2).mp hu1b.1).2.2⟩
      have := card_insert_finPrefix_ge (by omega) (Finset.mem_inter.mpr ⟨hx_w3, hx_u.1⟩)
        (fun h ↦ hx_notP (finPrefix_mono (by omega) h)) (Finset.subset_inter hPt_w3 hx_u.2)
        Finset.Subset.rfl; omega
  · ext v; have hmem : v ∈ L₃.map Prod.snd ↔
        v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t) ∧ edgeX n k t ⊆ v.1 := by
      simp [L₃, W₂b, Function.comp_def]
    simp only [Set.mem_union, Set.mem_ofPred_eq, edgeB2, edgeB3]
    by_cases h2 : v.1 ∈ (whiteTwo n k t).erase (edgeV0 n k t)
    · have hv1 : v.1 ∉ whiteOne n k t := fun h1 ↦ Finset.disjoint_left.mp
        (disjoint_whiteOne_whiteTwo (by omega) hn2) h1 (Finset.mem_of_mem_erase h2)
      have hv3 : v.1 ≠ edgeVPrime n k t := fun h3 ↦ edgeVPrime_notMem_white htk3 hn hn2
        (Finset.mem_union_right _ (h3 ▸ Finset.mem_of_mem_erase h2))
      tauto
    · tauto

private lemma edge_forcing_stage45 {n k t : ℕ} {S : Finset ℕ}
    (ht_mem : t ∈ S) (hle_t : ∀ m ∈ S, m ≤ t) (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    ∃ L : List ({v : Finset (Fin n) // v.card = k} × {v : Finset (Fin n) // v.card = k}),
      (genJohnsonGraph n k S).IsForcingSeq (edgeB3 n k t) L ∧
      edgeB3 n k t ∪ {v | v ∈ L.map Prod.snd} = Set.univ := by
  have htk : t + 2 ≤ k := by omega
  let V := {v : Finset (Fin n) // v.card = k}; let G := genJohnsonGraph n k S
  let xt : Fin n := ⟨t, by omega⟩; let y : Fin n := ⟨k + 1, by omega⟩
  let x : Fin n := ⟨2 * k - t, by omega⟩
  have hy_val : y.1 = k + 1 := rfl; have hx_val : x.1 = 2 * k - t := rfl
  have hXP : edgeXPlus n k t = insert x (edgeX n k t) := edgeXPlus_eq_insert htk3 hn hn2
  have hx_T : x ∈ tailSet n k t := (mem_tailSet_edge hn hn2).mpr (by omega)
  have hx_notP : x ∉ finPrefix n (2 * k - t) := by rw [mem_finPrefix]; omega
  have hx_v' : x ∈ edgeVPrime n k t := (mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨L₄, hL₄, hs4⟩ : ∃ L₄ : List (V × V), G.IsForcingSeq (edgeB3 n k t) L₄ ∧
      edgeB3 n k t ∪ {v | v ∈ L₄.map Prod.snd} = edgeB4 n k t := by
    let P₄ : Finset (Fin n) :=
      finPrefix n t ∪ ((tailSet n k t \ finPrefix n (2 * k - t)).erase x) ∪ {y}
    have hP₄_card : P₄.card = k := by
      dsimp only [P₄]; rw [Finset.union_singleton, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, mem_finPrefix]
          rintro (h | ⟨_, _, h⟩) <;> omega), Finset.card_union_of_disjoint
        ((disjoint_finPrefix_tailSet (m := t) (by omega)).mono_right
          ((Finset.erase_subset _ _).trans Finset.sdiff_subset)), finPrefix_card (by omega),
        Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx_T, hx_notP⟩),
        tailSet_sdiff_card_edge htk3 hn hn2]; omega
    let v'Vert : V := ⟨edgeVPrime n k t, edgeVPrime_card htk3 hn hn2⟩
    let w₄ : V → V := fun _ ↦ ⟨P₄, hP₄_card⟩; let L₄ := [v'Vert].map fun v ↦ (w₄ v, v)
    refine ⟨L₄, isForcingSeq_map_of_forall_zeroForces (List.nodup_singleton v'Vert) w₄
      fun v hv ↦ ?_, ?_⟩
    · rw [List.mem_singleton] at hv; subst hv
      have hx_nP4 : x ∉ P₄ := by
        simp only [P₄, Finset.mem_union, mem_finPrefix, Finset.mem_erase, Finset.mem_singleton,
          Fin.ext_iff]; rintro ((h | ⟨h, _⟩) | h) <;> omega
      have hwB : w₄ v'Vert ∈ edgeB3 n k t :=
        ⟨fun h ↦ hx_nP4 (by change P₄ = edgeVPrime n k t at h; exact h ▸ hx_v'),
        fun h ↦ hx_nP4 (h.2 (hXP ▸ Finset.mem_insert_self _ _))⟩
      have hvB : v'Vert ∉ edgeB3 n k t := fun h ↦ h.1 rfl
      have hadj : G.Adj (w₄ v'Vert) v'Vert := ⟨fun h ↦ hvB (h ▸ hwB), by
        have hinter_v' : P₄ ∩ edgeVPrime n k t = finPrefix n t := by
          ext z; simp only [Finset.mem_inter, P₄, Finset.mem_union, Finset.mem_erase,
            Finset.mem_sdiff, Finset.mem_singleton, mem_edgeVPrime hn hn2, mem_finPrefix,
            mem_tailSet_edge hn hn2, Fin.ext_iff]; omega
        change (P₄ ∩ edgeVPrime n k t).card ∈ S; rw [hinter_v', finPrefix_card (by omega)]
        exact ht_mem⟩
      refine (G.zeroForces_iff _ _ _).mpr ⟨hwB, hvB, hadj, fun u hadj_u huB ↦ ?_⟩
      dsimp only [edgeB3, Set.mem_ofPred_eq] at huB
      by_cases huv' : u.1 = edgeVPrime n k t
      · exact Subtype.ext huv'
      · exfalso
        have hle : (P₄ ∩ u.1).card ≤ t := hle_t _ ((genJohnsonGraph_adj _ _).mp hadj_u).2
        have hu1b : u.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ u.1 := by tauto
        rw [hXP] at hu1b; have hu_info := (mem_whiteOne_iff htk hn2).mp hu1b.1
        have hsdiff_pos : 0 < ((u.1 ∩ tailSet n k t) \ insert x (edgeX n k t)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_inter hu1b.2
            (Finset.insert_subset_iff.mpr ⟨hx_T, edgeX_subset_tailSet hn hn2⟩)), hu_info.2.1,
            Finset.card_insert_of_notMem (fun h ↦ hx_notP (edgeX_subset_finPrefix hn hn2 h)),
            edgeX_card htk3 hn hn2]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
        rw [Finset.mem_sdiff, Finset.mem_inter] at hz
        have hz_P4 : z ∈ P₄ := by
          by_cases hzP : z ∈ finPrefix n (2 * k - t)
          · rcases Finset.mem_insert.mp ((tailSet_inter_eq_insert htk3 hn hn2).1 ▸
              Finset.mem_inter.mpr ⟨hz.1.2, hzP⟩) with rfl | hzX
            exacts [Finset.mem_union_right _ (Finset.mem_singleton_self _),
              absurd (Finset.mem_insert_of_mem hzX) hz.2]
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨fun h ↦ hz.2 (h ▸ Finset.mem_insert_self _ _),
                Finset.mem_sdiff.mpr ⟨hz.1.2, hzP⟩⟩))
        have := card_insert_finPrefix_ge (by omega) (Finset.mem_inter.mpr ⟨hz_P4, hz.1.1⟩)
          (Finset.disjoint_right.mp (disjoint_finPrefix_tailSet (m := t) (by omega)) hz.1.2)
          (Finset.subset_inter
            (fun a ha ↦ Finset.mem_union_left _ (Finset.mem_union_left _ ha)) hu_info.2.2)
          Finset.Subset.rfl; omega
    · ext v; have hmem : v ∈ L₄.map Prod.snd ↔ v = v'Vert := by simp [L₄]
      simp only [Set.mem_union, Set.mem_ofPred_eq, hmem, edgeB3, edgeB4]
      refine ⟨fun h ↦ h.elim (·.2) fun hv h1 ↦ ?_, fun h ↦ ?_⟩
      · rw [hv] at h1; exact edgeVPrime_notMem_white htk3 hn hn2 (Finset.mem_union_left _ h1.1)
      · by_cases huv' : v.1 = edgeVPrime n k t
        exacts [Or.inr (Subtype.ext huv'), Or.inl ⟨huv', h⟩]
  obtain ⟨L₅, hL₅, hs5⟩ : ∃ L₅ : List (V × V), G.IsForcingSeq (edgeB4 n k t) L₅ ∧
      edgeB4 n k t ∪ {v | v ∈ L₅.map Prod.snd} = Set.univ := by
    let W₁b : Finset V := Finset.univ.filter fun v ↦
      v.1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ v.1
    let w₁ : V → V := fun v ↦
      if hv : v.1 ∈ whiteOne n k t then ⟨pivotOne n k t v.1, pivotOne_card htk hn2 hv⟩ else v
    let L₅ := W₁b.toList.map fun v ↦ (w₁ v, v)
    refine ⟨L₅, isForcingSeq_map_of_forall_zeroForces W₁b.nodup_toList w₁ fun v hv ↦ ?_, ?_⟩
    · rw [Finset.mem_toList, Finset.mem_filter] at hv; obtain ⟨hv1, hvX⟩ := hv.2
      have hw_val : (w₁ v).1 = pivotOne n k t v.1 := by simp [w₁, hv1]
      have hwB : w₁ v ∈ edgeB4 n k t := by
        change ¬ ((w₁ v).1 ∈ whiteOne n k t ∧ edgeXPlus n k t ⊆ (w₁ v).1)
        rw [hw_val]; rintro ⟨h1, _⟩
        exact notMem_whiteOne_of_val htk hn hn2 (z := xt) (pivotOne_def n k t v.1 ▸
          Finset.mem_union_right _ (mem_finPrefix.mpr (Nat.lt_succ_self t)))
          le_rfl (by dsimp [xt]; omega) h1
      have hvB : v ∉ edgeB4 n k t := fun h ↦ h ⟨hv1, hvX⟩
      have hadj : G.Adj (w₁ v) v := ⟨fun h ↦ hvB (h ▸ hwB), by
        change ((w₁ v).1 ∩ v.1).card ∈ S
        rw [hw_val, pivotOne_inter_self htk hn2 hv1, finPrefix_card (by omega)]; exact ht_mem⟩
      refine (G.zeroForces_iff _ _ _).mpr ⟨hwB, hvB, hadj, fun u hadj_u huB ↦ ?_⟩
      dsimp only [edgeB4, Set.mem_ofPred_eq] at huB; rw [not_not] at huB
      have hle : (pivotOne n k t v.1 ∩ u.1).card ≤ t := by
        have hcard := hle_t _ ((genJohnsonGraph_adj _ _).mp hadj_u).2; rwa [hw_val] at hcard
      exact Subtype.ext
        (eq_of_pivotOne_inter_card_le htk hn2 hv1 (Finset.mem_union_left _ huB.1) hle)
    · ext v; simp [L₅, W₁b, Function.comp_def, edgeB4]; tauto
  exact ⟨_, forcing_step hL₄ hs4 hL₅ hs5⟩

private lemma blackSetEdge_isZeroForcingSet {n k : ℕ} {S : Finset ℕ}
    (hS_ne : S.Nonempty) (htk3 : S.max' hS_ne + 3 ≤ k)
    (hn : n = 3 * k - 2 * S.max' hS_ne) (hn2 : 2 * k + 1 ≤ n) :
    (genJohnsonGraph n k S).IsZeroForcingSet (blackSetEdge n k (S.max' hS_ne)) := by
  let t := S.max' hS_ne; have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
  have hle_t : ∀ m ∈ S, m ≤ t := fun m hm ↦ Finset.le_max' S m hm
  obtain ⟨L₁, hL₁, hs1⟩ := edge_forcing_stage12 ht_mem hle_t htk3 hn hn2
  obtain ⟨L₂, hL₂, hs2⟩ := edge_forcing_stage3 ht_mem hle_t htk3 hn hn2
  obtain ⟨L₃, hL₃, hs3⟩ := edge_forcing_stage45 ht_mem hle_t htk3 hn hn2
  obtain ⟨h12, hb2⟩ := forcing_step hL₁ hs1 hL₂ hs2
  obtain ⟨h123, huniv⟩ := forcing_step h12 hb2 hL₃ hs3
  exact (genJohnsonGraph n k S).isZeroForcingSet_of_isForcingSeq h123 huniv

end ZeroForcingProof

/-! ### 3. Connectivity of `G[B_edge]` and Minimum Degree -/

section ConnectivityAndDegree

private lemma two_mul_pred_choose {m : ℕ} (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose m = (2 * m).choose m := by
  have hm1 : 2 * m = 2 * m - 1 + 1 := (by omega); have hm2 : m = m - 1 + 1 := by omega
  have hsym : (2 * m - 1).choose (m - 1) = (2 * m - 1).choose m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ 2 * m - 1)]; congr 1; omega
  conv_rhs => rw [hm1, hm2]
  rw [← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one, Nat.choose_succ_succ,
    Nat.succ_eq_add_one, ← hm2, hsym, two_mul]

private lemma three_le_choose_of_one_le {k t : ℕ} (ht : 1 ≤ t) (htk3 : t + 3 ≤ k) :
    3 ≤ (k - 1).choose t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [Nat.choose_one_right]; omega
  · have hle := Nat.choose_le_choose t (by omega : t + 2 ≤ k - 1)
    rw [← Nat.choose_symm (by omega : t ≤ t + 2), show t + 2 - t = 2 by omega,
      Nat.choose_two_right, show t + 2 - 1 = t + 1 by omega] at hle
    have hmul : 6 ≤ (t + 2) * (t + 1) := by nlinarith
    omega

private lemma mem_whiteTwo_erase_of_xt_mem_whiteEdge {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) {M : Finset (Fin n)} {xt : Fin n}
    (hxtv : xt.1 = t) (hxtM : xt ∈ M) (hM : M ∈ whiteEdge n k t) :
    M ∈ (whiteTwo n k t).erase (edgeV0 n k t) := by
  rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hM
  rcases hM with (h1 | h2) | h3
  · exact absurd h1 (notMem_whiteOne_of_val htk hn hn2 hxtM (by omega) (by omega))
  · exact h2
  · exfalso; rw [h3, mem_edgeVPrime hn hn2] at hxtM; omega

private lemma mem_whiteOne_or_v'_of_xt_notMem {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn2 : 2 * k + 1 ≤ n) {A : Finset (Fin n)} {a b xt : Fin n} (hxtv : xt.1 = t)
    (hxtnA : xt ∉ A) (hbxt : b ≠ xt) (hM : insert b (A.erase a) ∈ whiteEdge n k t) :
    insert b (A.erase a) ∈ whiteOne n k t ∨ insert b (A.erase a) = edgeVPrime n k t := by
  rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hM
  rcases hM with (h1 | h2) | h3
  · exact Or.inl h1
  · have hP := ((mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase h2)).2.2
      (mem_finPrefix.mpr (by omega : xt.1 < t + 1))
    exact False.elim ((Finset.mem_insert.mp hP).elim (fun heq ↦ hbxt heq.symm)
      fun h' ↦ hxtnA (Finset.mem_of_mem_erase h'))
  · exact Or.inr h3

private lemma mem_finPrefix_of_two_whiteOne {n k t : ℕ} (htk : t + 2 ≤ k) (hn2 : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hAc : A.card = k) (hA_nw : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    {a₀ a₁ b : Fin n} (hane : a₀ ≠ a₁)
    (hw0 : insert b (A.erase a₀) ∈ whiteOne n k t)
    (hw1 : insert b (A.erase a₁) ∈ whiteOne n k t) :
    A ⊆ tailSet n k t ∪ finPrefix n t ∧ b ∈ finPrefix n t := by
  have h0 := (mem_whiteOne_iff_subset htk hn2).mp hw0
  have h1 := (mem_whiteOne_iff_subset htk hn2).mp hw1
  have hAsub : A ⊆ tailSet n k t ∪ finPrefix n t := fun z hz ↦ by
    by_cases hza : z = a₀
    · exact h1.2.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza ▸ hane, hz⟩))
    · exact h0.2.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩))
  refine ⟨hAsub, by_contra fun hbnP ↦ ?_⟩
  have hPA : finPrefix n t ⊆ A := fun z hz ↦ (Finset.mem_insert.mp (h0.2.1 hz)).elim
    (fun h ↦ absurd (h ▸ hz) hbnP) Finset.mem_of_mem_erase
  exact hA_nw (Finset.mem_union_left _ ((mem_whiteOne_iff_subset htk hn2).mpr ⟨hAc, hPA, hAsub⟩))

private lemma finPrefix_succ_subset_of_two_whiteTwo {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn2 : 2 * k + 1 ≤ n) {A : Finset (Fin n)} {a b₀ b₁ : Fin n} (hbne : b₀ ≠ b₁)
    (hw0 : insert b₀ (A.erase a) ∈ whiteTwo n k t)
    (hw1 : insert b₁ (A.erase a) ∈ whiteTwo n k t) :
    finPrefix n (t + 1) ⊆ A := fun z hz ↦ by_contra fun hzA ↦ by
  rcases Finset.mem_insert.mp (((mem_whiteTwo_iff htk hn2).mp hw0).2.2 hz) with rfl | hz0
  · rcases Finset.mem_insert.mp (((mem_whiteTwo_iff htk hn2).mp hw1).2.2 hz) with hzb | hz1
    exacts [hbne hzb, hzA (Finset.mem_of_mem_erase hz1)]
  · exact hzA (Finset.mem_of_mem_erase hz0)

private lemma induce_blackSetEdge_diff_one_reachable
    {n k t : ℕ} {S : Finset ℕ} (htk3 : t + 3 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    (u v : {s : Finset (Fin n) // s.card = k})
    (hu : u ∈ blackSetEdge n k t) (hv : v ∈ blackSetEdge n k t) (hd : (u.1 \ v.1).card = 1) :
    ((genJohnsonGraph n k S).induce (blackSetEdge n k t)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have ht_mem : t ∈ S := ht_eq ▸ Finset.max'_mem S hS_ne
  have hinter_card : (u.1 ∩ v.1).card = k - 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1; rw [hd, u.2] at h; omega
  have hunion_card : (u.1 ∪ v.1).card = k + 1 := by
    have h := Finset.card_union_add_card_inter u.1 v.1; rw [u.2, v.2, hinter_card] at h; omega
  let R := Finset.univ \ (u.1 ∪ v.1)
  have hR_card : R.card = 2 * k - 2 * t - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hunion_card]; omega
  have mk_c0 : ∀ {A B : Finset (Fin n)}, Disjoint A B → (A ∩ B).card = 0 := fun h ↦
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h)
  have mk_adj : ∀ (w₁ w₂ : {s : Finset (Fin n) // s.card = k})
      (hw₁ : w₁ ∈ blackSetEdge n k t) (hw₂ : w₂ ∈ blackSetEdge n k t), (w₁.1 ∩ w₂.1).card = t →
      ((genJohnsonGraph n k S).induce (blackSetEdge n k t)).Adj ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ :=
    fun w₁ w₂ _ _ hc ↦ ⟨fun heq ↦ by
      have h1 : w₁.1 = w₂.1 := congrArg (fun z ↦ (z.1 : Finset (Fin n))) heq
      have hc' : (w₁.1 ∩ w₂.1).card = k := by rw [h1, Finset.inter_self, w₂.2]
      omega, by simpa [hc] using ht_mem⟩
  by_cases ht1 : 1 ≤ t
  · let P := ((u.1 ∩ v.1).powersetCard t) ×ˢ (R.powersetCard (k - t))
    let f : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun p ↦ p.1 ∪ p.2
    have hmul : (whiteEdge n k t).card < P.card := by
      have h3 := three_le_choose_of_one_le ht1 htk3
      have hpos : 0 < (2 * k - 2 * t - 1).choose (k - t) := Nat.choose_pos (by omega)
      have hm : 2 * (2 * k - 2 * t - 1).choose (k - t) = (2 * k - 2 * t).choose (k - t) := by
        simpa [show 2 * (k - t) = 2 * k - 2 * t by omega,
          show 2 * (k - t) - 1 = 2 * k - 2 * t - 1 by omega] using
          two_mul_pred_choose (m := k - t) (by omega)
      rw [whiteEdge_card htk3 hn hn2, Finset.card_product, Finset.card_powersetCard,
        Finset.card_powersetCard, hinter_card, hR_card]; nlinarith
    have hinj : Set.InjOn f P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hpart : ∀ p ∈ (P : Set (Finset (Fin n) × Finset (Fin n))),
          f p ∩ (u.1 ∪ v.1) = p.1 ∧ f p \ (u.1 ∪ v.1) = p.2 := fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          at hp
        have h1 : p.1 ⊆ u.1 ∪ v.1 := hp.1.1.trans (Finset.inter_subset_left.trans
          Finset.subset_union_left)
        have h2 : Disjoint p.2 (u.1 ∪ v.1) := Finset.disjoint_sdiff.symm.mono_left hp.2.1
        exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1,
            Finset.disjoint_iff_inter_eq_empty.mp h2, Finset.union_empty],
          by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr h1,
            Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr h2]⟩
      exact Prod.ext (by rw [← (hpart p₁ hp₁).1, ← (hpart p₂ hp₂).1, heq])
        (by rw [← (hpart p₁ hp₁).2, ← (hpart p₂ hp₂).2, heq])
    have hnot : ¬ ∀ p ∈ P, f p ∈ whiteEdge n k t := fun hAll ↦ by
      have := Finset.card_le_card_of_injOn f (fun p hp ↦ hAll p hp) hinj; omega
    push Not at hnot; obtain ⟨⟨I, J⟩, hIJ_mem, hIJ_nw⟩ := hnot
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hIJ_mem
    have hdisj : Disjoint I J := Finset.disjoint_sdiff.mono
      (hIJ_mem.1.1.trans (Finset.inter_subset_left.trans Finset.subset_union_left)) hIJ_mem.2.1
    let w : {s : Finset (Fin n) // s.card = k} :=
      ⟨I ∪ J, by rw [Finset.card_union_of_disjoint hdisj, hIJ_mem.1.2, hIJ_mem.2.2]; omega⟩
    have hJ_disj : Disjoint J (u.1 ∪ v.1) := Finset.disjoint_sdiff.symm.mono_left hIJ_mem.2.1
    have huw : (u.1 ∩ w.1).card = t := by
      rw [show u.1 ∩ w.1 = I from by
        rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr
          (hIJ_mem.1.1.trans Finset.inter_subset_left), Finset.disjoint_iff_inter_eq_empty.mp
          (hJ_disj.mono_right Finset.subset_union_left).symm, Finset.union_empty], hIJ_mem.1.2]
    have hwv : (w.1 ∩ v.1).card = t := by
      rw [show w.1 ∩ v.1 = I from by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr
          (hIJ_mem.1.1.trans Finset.inter_subset_right), Finset.disjoint_iff_inter_eq_empty.mp
          (hJ_disj.mono_right Finset.subset_union_right), Finset.union_empty], hIJ_mem.1.2]
    exact (Adj.reachable (mk_adj u w hu hIJ_nw huw)).trans
      (Adj.reachable (mk_adj w v hIJ_nw hv hwv))
  · have ht0 : t = 0 := by omega
    subst ht0; have hR_card0 : R.card = 2 * k - 1 := by omega
    have mk_disj : ∀ w : {s : Finset (Fin n) // s.card = k}, w ∈ blackSetEdge n k 0 → w.1 ⊆ R →
        ((genJohnsonGraph n k S).induce (blackSetEdge n k 0)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      fun w hw hwR ↦ (Adj.reachable (mk_adj u w hu hw (mk_c0
        (Finset.disjoint_sdiff.mono_right hwR |>.mono_left Finset.subset_union_left)))).trans
        (Adj.reachable (mk_adj w v hw hv (mk_c0
          (Finset.disjoint_sdiff.symm.mono_left hwR |>.mono_right Finset.subset_union_right))))
    have pick_ne : ∀ {F : Finset (Finset (Fin n))} {g : Finset (Fin n) → Finset (Fin n)},
        1 < F.card → Set.InjOn g F → ∃ S₀ ∈ F, g S₀ ≠ edgeVPrime n k 0 := by
      intro F g hgt hinj
      obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp hgt
      by_cases h : g S₁ = edgeVPrime n k 0
      exacts [⟨S₂, hS₂, fun heq ↦ hne (hinj hS₁ hS₂ (h.trans heq.symm))⟩, ⟨S₁, hS₁, h⟩]
    by_cases hR1 : (R ∩ finPrefix n (k + 1)).Nonempty
    · by_cases hR2 : (R \ finPrefix n (2 * k)).Nonempty
      · obtain ⟨a₁, ha₁⟩ := hR1; obtain ⟨a₂, ha₂⟩ := hR2
        rw [Finset.mem_inter, mem_finPrefix] at ha₁; rw [Finset.mem_sdiff, mem_finPrefix] at ha₂
        have hne : a₁ ≠ a₂ := fun h ↦ by omega
        let R' := (R.erase a₁).erase a₂
        have hgt : 1 < (R'.powersetCard (k - 2)).card := by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hne.symm, ha₂.1⟩), Finset.card_erase_of_mem ha₁.1, hR_card0]
          have hlt := choose_lt_choose_of_lt (r := k - 2) (a := k - 2) (b := 2 * k - 3)
            (by omega) le_rfl (by omega)
          rwa [Nat.choose_self] at hlt
        obtain ⟨S₀, hS₀, hW_ne⟩ := pick_ne (g := fun S' ↦ insert a₁ (insert a₂ S')) hgt
          fun S₁ hS₁ S₂ hS₂ heq ↦ by
            rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
            have hsub : ∀ S' ⊆ R', (insert a₁ (insert a₂ S')) ∩ R' = S' := fun S' hS' ↦ by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hz, hzR'⟩ ↦ hz.elim (fun h1 ↦ absurd (h1 ▸ hzR')
                (fun hm ↦ Finset.notMem_erase a₁ _ (Finset.mem_of_mem_erase hm)))
                (fun h2 ↦ h2.elim (fun h2' ↦ absurd (h2' ▸ hzR') (Finset.notMem_erase a₂ _)) id),
                fun hzS' ↦ ⟨Or.inr (Or.inr hzS'), hS' hzS'⟩⟩
            simpa [hsub S₁ hS₁.1, hsub S₂ hS₂.1] using congrArg (· ∩ R') heq
        rw [Finset.mem_powersetCard] at hS₀
        have ha₁_n : a₁ ∉ insert a₂ S₀ := fun h ↦ (Finset.mem_insert.mp h).elim hne
          fun hs ↦ Finset.notMem_erase a₁ _ (Finset.mem_of_mem_erase (hS₀.1 hs))
        have hW_card : (insert a₁ (insert a₂ S₀)).card = k := by
          rw [Finset.card_insert_of_notMem ha₁_n, Finset.card_insert_of_notMem
            (fun hs ↦ Finset.notMem_erase a₂ _ (hS₀.1 hs)), hS₀.2]; omega
        have hW_nw : insert a₁ (insert a₂ S₀) ∉ whiteEdge n k 0 := by
          rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
          rintro ((h1 | h2) | h3)
          · exact notMem_whiteOne_of_val (by omega) hn hn2 (Finset.mem_insert_self _ _)
              (Nat.zero_le _) (by omega) h1
          · exact ha₂.2 (mem_finPrefix.mp (((mem_whiteTwo_iff (by omega) hn2).mp
              (Finset.mem_of_mem_erase h2)).2.1 (Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _))))
          · exact hW_ne h3
        exact mk_disj ⟨insert a₁ (insert a₂ S₀), hW_card⟩ hW_nw (Finset.insert_subset_iff.mpr
          ⟨ha₁.1, Finset.insert_subset_iff.mpr ⟨ha₂.1,
            hS₀.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hR2
        let x0 : Fin n := ⟨0, by omega⟩
        have hgt : 1 < ((R.erase x0).powersetCard k).card := by
          rw [Finset.card_powersetCard]
          have hlt := choose_lt_choose_of_lt (r := k) (a := k) (b := 2 * k - 2) (by omega) le_rfl
            (by omega)
          rw [Nat.choose_self] at hlt
          exact hlt.trans_le (Nat.choose_le_choose k (by
            have := Finset.pred_card_le_card_erase (s := R) (a := x0); omega))
        obtain ⟨W, hWm, hW_ne⟩ := pick_ne (g := id) hgt (fun _ _ _ _ h ↦ h)
        rw [Finset.mem_powersetCard] at hWm
        have hW_nw : W ∉ whiteEdge n k 0 := by
          rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
          rintro ((h1 | h2) | h3)
          · have hsub := ((mem_whiteOne_iff_subset (by omega) hn2).mp h1).2.2
            have hW_T : W ⊆ tailSet n k 0 ∩ finPrefix n (2 * k - 0) := Finset.subset_inter
              (fun z hz ↦ (Finset.mem_union.mp (hsub hz)).elim id
                fun hP ↦ by rw [mem_finPrefix] at hP; omega)
              (hWm.1.trans ((Finset.erase_subset _ _).trans hR2))
            have := (Finset.card_le_card hW_T).trans (tailSet_inter_card_edge htk3 hn hn2).le
            omega
          · exact Finset.notMem_erase x0 R (hWm.1 (((mem_whiteTwo_iff (by omega) hn2).mp
              (Finset.mem_of_mem_erase h2)).2.2 (mem_finPrefix.mpr (by dsimp [x0]; omega))))
          · exact hW_ne h3
        exact mk_disj ⟨W, hWm.2⟩ hW_nw (hWm.1.trans (Finset.erase_subset _ _))
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
        Finset.disjoint_left] at hR1
      have hP_eq : u.1 ∪ v.1 = finPrefix n (k + 1) := (Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by_contra fun hnuv ↦ hR1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnuv⟩) hz)
        (by rw [hunion_card, finPrefix_card (by omega)])).symm
      have hR_eq : R = tailSet n k 0 := by
        dsimp [R]; rw [hP_eq]; ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_finPrefix, mem_tailSet_edge hn hn2]; omega
      let z₁ : Fin n := ⟨2 * k + 1, by omega⟩; let z₂ : Fin n := ⟨2 * k + 2, by omega⟩
      have hz12 : z₁ ≠ z₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [z₁, z₂] at this; omega
      have hz1_T : z₁ ∈ tailSet n k 0 := (mem_tailSet_edge hn hn2).mpr (by dsimp [z₁]; omega)
      have hz2_T : z₂ ∈ tailSet n k 0 := (mem_tailSet_edge hn hn2).mpr (by dsimp [z₂]; omega)
      have hT_card : (tailSet n k 0).card = 2 * k - 1 := by rw [← hR_eq, hR_card0]
      obtain ⟨T₁₀, hT₁₀_sub, hT₁₀_card⟩ := Finset.exists_subset_card_eq
        (s := ((tailSet n k 0).erase z₂).erase z₁) (n := k - 2) (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz12, hz1_T⟩),
            Finset.card_erase_of_mem hz2_T, hT_card]; omega)
      let T₁ := insert z₁ T₁₀
      have hT₁_sub : T₁ ⊆ tailSet n k 0 := Finset.insert_subset_iff.mpr ⟨hz1_T,
        hT₁₀_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
      have hT₁_card : T₁.card = k - 1 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase z₁ _ (hT₁₀_sub h)),
          hT₁₀_card]; omega
      have hz₂_nT₁ : z₂ ∉ T₁ := fun h ↦ (Finset.mem_insert.mp h).elim hz12.symm
        fun hs ↦ Finset.notMem_erase z₂ _ (Finset.mem_of_mem_erase (hT₁₀_sub hs))
      obtain ⟨T₂₀, hT₂₀_sub, hT₂₀_card⟩ := Finset.exists_subset_card_eq
        (s := (tailSet n k 0 \ T₁).erase z₂) (n := k - 2) (by
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hz2_T, hz₂_nT₁⟩),
            Finset.card_sdiff_of_subset hT₁_sub, hT_card, hT₁_card]; omega)
      let T₂ := insert z₂ T₂₀
      have hT₂_sub : T₂ ⊆ tailSet n k 0 \ T₁ := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hz2_T, hz₂_nT₁⟩, hT₂₀_sub.trans (Finset.erase_subset _ _)⟩
      have hT₂_card : T₂.card = k - 1 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase z₂ _ (hT₂₀_sub h)),
          hT₂₀_card]; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hd]; omega)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
        have h := Finset.card_sdiff_add_card_inter v.1 u.1
        rw [Finset.inter_comm, hinter_card, v.2] at h; omega : 0 < (v.1 \ u.1).card)
      have ha_uv := Finset.mem_sdiff.mp ha; have hb_uv := Finset.mem_sdiff.mp hb
      have h_nT : ∀ e ∈ u.1 ∪ v.1, e ∉ tailSet n k 0 := fun e he hT ↦ by
        have hp := mem_finPrefix.mp (hP_eq ▸ he); rw [mem_tailSet_edge hn hn2] at hT; omega
      have ha_T := h_nT a (Finset.mem_union_left _ ha_uv.1)
      have hb_T := h_nT b (Finset.mem_union_right _ hb_uv.1)
      have hmk_black : ∀ {e z : Fin n} {T : Finset (Fin n)}, e ∉ tailSet n k 0 →
          T ⊆ tailSet n k 0 → T.card = k - 1 → z ∈ T → 2 * k < z.1 →
          ∃ hw : (insert e T).card = k,
            (⟨insert e T, hw⟩ : {s : Finset (Fin n) // s.card = k}) ∈ blackSetEdge n k 0 :=
        fun heT hTsub hTcard hzT hzgt ↦
          ⟨by rw [Finset.card_insert_of_notMem (fun h ↦ heT (hTsub h)), hTcard]; omega, by
          rw [blackSetEdge, Set.mem_ofPred_eq, whiteEdge, Finset.mem_union, Finset.mem_union,
            Finset.mem_singleton]
          rintro ((h1 | h2) | h3)
          · exact heT ((Finset.mem_union.mp (((mem_whiteOne_iff_subset (by omega) hn2).mp h1).2.2
              (Finset.mem_insert_self _ _))).elim id fun h ↦ by rw [mem_finPrefix] at h; omega)
          · have hp := mem_finPrefix.mp (((mem_whiteTwo_iff (by omega) hn2).mp
              (Finset.mem_of_mem_erase h2)).2.1 (Finset.mem_insert_of_mem hzT)); omega
          · dsimp only at h3
            have := (mem_edgeVPrime hn hn2).mp (h3 ▸ Finset.mem_insert_of_mem hzT); omega⟩
      obtain ⟨hw1c, hw1b⟩ := hmk_black hb_T hT₁_sub hT₁_card (Finset.mem_insert_self z₁ _)
        (by dsimp [z₁]; omega)
      obtain ⟨hw2c, hw2b⟩ := hmk_black ha_T (hT₂_sub.trans Finset.sdiff_subset) hT₂_card
        (Finset.mem_insert_self z₂ _) (by dsimp [z₂]; omega)
      let w₁ : {s : Finset (Fin n) // s.card = k} := ⟨insert b T₁, hw1c⟩
      let w₂ : {s : Finset (Fin n) // s.card = k} := ⟨insert a T₂, hw2c⟩
      have hdisj_u1 := mk_c0 (Finset.disjoint_insert_right.mpr ⟨hb_uv.2,
        Finset.disjoint_left.mpr fun p hpu hpT ↦
          (Finset.mem_sdiff.mp (hR_eq ▸ hT₁_sub hpT)).2 (Finset.mem_union_left _ hpu)⟩)
      have hdisj_12 : (w₁.1 ∩ w₂.1).card = 0 := mk_c0 (Finset.disjoint_insert_left.mpr
        ⟨by rw [Finset.mem_insert, not_or]; exact ⟨fun h ↦ hb_uv.2 (h ▸ ha_uv.1),
            fun h ↦ hb_T (hT₂_sub.trans Finset.sdiff_subset h)⟩,
        Finset.disjoint_insert_right.mpr ⟨fun h ↦ ha_T (hT₁_sub h),
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (Finset.mem_sdiff.mp (hT₂_sub hz2)).2 hz1⟩⟩)
      have hdisj_2v := mk_c0 (Finset.disjoint_insert_left.mpr ⟨ha_uv.2,
        Finset.disjoint_left.mpr fun p hpT hpv ↦
          (Finset.mem_sdiff.mp (hR_eq ▸ (hT₂_sub.trans Finset.sdiff_subset) hpT)).2
            (Finset.mem_union_right _ hpv)⟩)
      exact ((Adj.reachable (mk_adj u w₁ hu hw1b hdisj_u1)).trans
        (Adj.reachable (mk_adj w₁ w₂ hw1b hw2b hdisj_12))).trans
        (Adj.reachable (mk_adj w₂ v hw2b hv hdisj_2v))

private lemma swap_notMem_whiteEdge_xt_mem {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA_nw : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    {a₁ : Fin n} (ha₁ : a₁ ∈ A \ A') {b₀ b₁ : Fin n} (hb₀ : b₀ ∈ A' \ A) (hb₁ : b₁ ∈ A' \ A)
    (hbne : b₀ ≠ b₁) {xt : Fin n} (hxtv : xt.1 = t) (hxtA : xt ∈ A) (ha1xt : a₁ ≠ xt)
    (h00 : insert b₀ (A.erase xt) ∈ whiteEdge n k t)
    (h01 : insert b₁ (A.erase xt) ∈ whiteEdge n k t)
    (h10 : insert b₀ (A.erase a₁) ∈ whiteEdge n k t)
    (h11 : insert b₁ (A.erase a₁) ∈ whiteEdge n k t) : False := by
  have htk : t + 2 ≤ k := by omega
  let xt1 : Fin n := ⟨t + 1, by omega⟩; let y : Fin n := ⟨k + 1, by omega⟩
  let x : Fin n := ⟨2 * k - t, by omega⟩
  have hxt1v : xt1.1 = t + 1 := rfl; have hy_val : y.1 = k + 1 := rfl
  have hx_val : x.1 = 2 * k - t := rfl
  have hW10e := mem_whiteTwo_erase_of_xt_mem_whiteEdge htk hn hn2 hxtv
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha1xt.symm, hxtA⟩)) h10
  have hW11e := mem_whiteTwo_erase_of_xt_mem_whiteEdge htk hn hn2 hxtv
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha1xt.symm, hxtA⟩)) h11
  have hW10 := (mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase hW10e)
  have hW11 := (mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase hW11e)
  have hPA := finPrefix_succ_subset_of_two_whiteTwo htk hn2 hbne
    (Finset.mem_of_mem_erase hW10e) (Finset.mem_of_mem_erase hW11e)
  have ha₁A := (Finset.mem_sdiff.mp ha₁).1
  have hb₀nA := (Finset.mem_sdiff.mp hb₀).2; have hb₁nA := (Finset.mem_sdiff.mp hb₁).2
  have ha1nP : a₁ ∉ finPrefix n (2 * k - t) := fun haP ↦ hA_nw (Finset.mem_union_right _
    ((mem_whiteTwo_iff htk hn2).mpr ⟨hAc, fun z hz ↦ if hza : z = a₁ then hza ▸ haP
      else hW10.2.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩)), hPA⟩))
  have not_w2 : ∀ {b : Fin n}, insert b (A.erase xt) ∉ (whiteTwo n k t).erase (edgeV0 n k t) :=
    fun hb ↦ ha1nP (((mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase hb)).2.1
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha1xt, ha₁A⟩)))
  have hM0_ne : insert b₀ (A.erase xt) ≠ insert b₁ (A.erase xt) := fun h ↦
    (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self b₀ _)).elim hbne
      fun h' ↦ hb₀nA (Finset.mem_of_mem_erase h')
  have case_w1_v' : ∀ {b₀' b₁' : Fin n}, b₀' ∈ A' \ A → b₁' ∈ A' \ A →
      insert b₀' (A.erase xt) ∈ whiteOne n k t → insert b₁' (A.erase xt) = edgeVPrime n k t →
      insert b₀' (A.erase a₁) ∈ (whiteTwo n k t).erase (edgeV0 n k t) → False := by
    intro b₀' b₁' hb₀' _ hw1 hv'eq hW10'
    have hxt1_nA : xt1 ∉ A := fun h ↦ notMem_whiteOne_of_val htk hn hn2
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ by
        have := congrArg Fin.val heq; omega, h⟩)) (by omega) (by omega) hw1
    have hb1_eq : b₁' = xt1 := (Finset.mem_insert.mp (hv'eq ▸ (mem_edgeVPrime hn hn2).mpr
      (Or.inr (Or.inl rfl)) : xt1 ∈ insert b₁' (A.erase xt))).elim Eq.symm
      fun h ↦ absurd (Finset.mem_of_mem_erase h) hxt1_nA
    have her_eq : A.erase xt = (edgeVPrime n k t).erase xt1 := by
      rw [hb1_eq] at hv'eq; have h := congrArg (·.erase xt1) hv'eq
      rwa [Finset.erase_insert (fun hm ↦ hxt1_nA (Finset.mem_of_mem_erase hm))] at h
    have ha1_eq : a₁ = x := by
      have hm := (mem_edgeVPrime hn hn2).mp (Finset.mem_of_mem_erase
        (her_eq ▸ Finset.mem_erase.mpr ⟨ha1xt, ha₁A⟩))
      have hlt : ¬ a₁.1 < 2 * k - t := fun h ↦ ha1nP (mem_finPrefix.mpr h)
      exact Fin.ext (by omega)
    have hb0_T : b₀' ∈ tailSet n k t := (Finset.mem_union.mp
      (((mem_whiteOne_iff_subset htk hn2).mp hw1).2.2 (Finset.mem_insert_self _ _))).elim id
      fun hP ↦ absurd (hPA (finPrefix_mono (Nat.le_succ t) hP)) (Finset.mem_sdiff.mp hb₀').2
    have hb0_ins : b₀' ∈ insert y (edgeX n k t) := by
      rw [← (tailSet_inter_eq_insert htk3 hn hn2).1]
      exact Finset.mem_inter.mpr ⟨hb0_T, ((mem_whiteTwo_iff htk hn2).mp
        (Finset.mem_of_mem_erase hW10')).2.1 (Finset.mem_insert_self _ _)⟩
    have hb0_eq : b₀' = y := (Finset.mem_insert.mp hb0_ins).elim id fun hX ↦ by
      have hb0_mem : b₀' ∈ (edgeVPrime n k t).erase xt1 := Finset.mem_erase.mpr ⟨fun h ↦ by
        have hX' := (mem_edgeX hn hn2).mp (h ▸ hX); omega,
        (mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inl ((mem_edgeX hn hn2).mp hX))))⟩
      exact False.elim ((Finset.mem_sdiff.mp hb₀').2 (Finset.mem_of_mem_erase (her_eq ▸ hb0_mem)))
    have hM10_eq : insert b₀' (A.erase a₁) = edgeV0 n k t := by
      rw [hb0_eq, ha1_eq, ← Finset.insert_erase hxtA, her_eq]
      ext z; simp only [edgeV0, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
        Finset.mem_inter, mem_edgeVPrime hn hn2, mem_finPrefix, mem_tailSet_edge hn hn2,
        Fin.ext_iff]; omega
    exact Finset.notMem_erase _ _ (hM10_eq ▸ hW10')
  have to_w1_v' : ∀ {b : Fin n}, insert b (A.erase xt) ∈ whiteEdge n k t →
      insert b (A.erase xt) ∈ whiteOne n k t ∨ insert b (A.erase xt) = edgeVPrime n k t := by
    intro b hM; rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hM
    rcases hM with (h1 | h2) | h3
    exacts [Or.inl h1, absurd h2 not_w2, Or.inr h3]
  rcases to_w1_v' h00 with hW00 | hv'0
  · rcases to_w1_v' h01 with hW01 | hv'1
    · have hW00_sub := ((mem_whiteOne_iff_subset htk hn2).mp hW00).2.2
      have hW01_sub := ((mem_whiteOne_iff_subset htk hn2).mp hW01).2.2
      let R := insert b₀ (insert b₁ (((A.erase xt).erase a₁) \ finPrefix n t))
      have hR_sub : R ⊆ tailSet n k t ∩ finPrefix n (2 * k - t) := fun z hz ↦ by
        simp only [R, Finset.mem_insert, Finset.mem_sdiff] at hz
        rcases hz with rfl | rfl | ⟨hzA, hzP⟩
        · exact (Finset.mem_union.mp (hW00_sub (Finset.mem_insert_self _ _))).elim
            (fun hT ↦ Finset.mem_inter.mpr ⟨hT, hW10.2.1 (Finset.mem_insert_self _ _)⟩)
            fun hP ↦ absurd (hPA (finPrefix_mono (Nat.le_succ t) hP)) hb₀nA
        · exact (Finset.mem_union.mp (hW01_sub (Finset.mem_insert_self _ _))).elim
            (fun hT ↦ Finset.mem_inter.mpr ⟨hT, hW11.2.1 (Finset.mem_insert_self _ _)⟩)
            fun hP ↦ absurd (hPA (finPrefix_mono (Nat.le_succ t) hP)) hb₁nA
        · exact (Finset.mem_union.mp (hW00_sub (Finset.mem_insert_of_mem
            (Finset.mem_of_mem_erase hzA)))).elim (fun hT ↦ Finset.mem_inter.mpr ⟨hT, hW10.2.1
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hzA,
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzA)⟩))⟩) fun hP ↦ absurd hP hzP
      have hP_sub : finPrefix n t ⊆ (A.erase xt).erase a₁ := fun z hz ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ ha1nP (h ▸ finPrefix_mono (by omega : t ≤ 2 * k - t) hz),
          Finset.mem_erase.mpr ⟨fun h ↦ by rw [mem_finPrefix] at hz; subst h; omega,
            hPA (finPrefix_mono (Nat.le_succ t) hz)⟩⟩
      have hR_card : R.card = k - t := by
        rw [Finset.card_insert_of_notMem (fun h ↦ by
          simp only [Finset.mem_insert, Finset.mem_sdiff] at h
          rcases h with h01' | ⟨hA, _⟩
          exacts [hbne h01', hb₀nA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))]),
          Finset.card_insert_of_notMem (fun h ↦
            hb₁nA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1))),
          Finset.card_sdiff_of_subset hP_sub, Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨ha1xt, ha₁A⟩), Finset.card_erase_of_mem hxtA, hAc,
          finPrefix_card (by omega)]; omega
      have := (Finset.card_le_card hR_sub).trans (tailSet_inter_card_edge htk3 hn hn2).le; omega
    · exact case_w1_v' hb₀ hb₁ hW00 hv'1 hW10e
  · rcases to_w1_v' h01 with hW01 | hv'1
    exacts [case_w1_v' hb₁ hb₀ hW01 hv'0 hW11e, hM0_ne (hv'0.trans hv'1.symm)]

private lemma swap_notMem_whiteEdge_xt_notMem {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA_nw : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    {a₀ a₁ : Fin n} (ha₀ : a₀ ∈ A \ A') (ha₁ : a₁ ∈ A \ A') (hane : a₀ ≠ a₁)
    {b₀ b₁ : Fin n} (hb₁ : b₁ ∈ A' \ A) (hbne : b₀ ≠ b₁)
    {xt : Fin n} (hxtv : xt.1 = t) (hxtnA : xt ∉ A) (hb0xt : b₀ = xt)
    (h00 : insert b₀ (A.erase a₀) ∈ whiteEdge n k t)
    (h10 : insert b₀ (A.erase a₁) ∈ whiteEdge n k t)
    (h01 : insert b₁ (A.erase a₀) ∈ whiteEdge n k t)
    (h11 : insert b₁ (A.erase a₁) ∈ whiteEdge n k t) : False := by
  have htk : t + 2 ≤ k := by omega
  let xt1 : Fin n := ⟨t + 1, by omega⟩; let y : Fin n := ⟨k + 1, by omega⟩
  let x : Fin n := ⟨2 * k - t, by omega⟩
  have hxt1v : xt1.1 = t + 1 := rfl; have hy_val : y.1 = k + 1 := rfl
  have hx_val : x.1 = 2 * k - t := rfl
  have hb1xt : b₁ ≠ xt := fun h ↦ hbne (hb0xt.trans h.symm)
  have hW00e := mem_whiteTwo_erase_of_xt_mem_whiteEdge htk hn hn2 hxtv
    (Finset.mem_insert_self xt _) (hb0xt ▸ h00)
  have hW10e := mem_whiteTwo_erase_of_xt_mem_whiteEdge htk hn hn2 hxtv
    (Finset.mem_insert_self xt _) (hb0xt ▸ h10)
  have hM01_ne : insert b₁ (A.erase a₀) ≠ insert b₁ (A.erase a₁) := fun h ↦
    (Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hane.symm, (Finset.mem_sdiff.mp ha₁).1⟩))).elim
      (fun heq ↦ (Finset.mem_sdiff.mp hb₁).2 (by rw [← heq]; exact (Finset.mem_sdiff.mp ha₁).1))
      (Finset.notMem_erase a₁ A)
  have case_w1_w1 : insert b₁ (A.erase a₀) ∈ whiteOne n k t →
      insert b₁ (A.erase a₁) ∈ whiteOne n k t → False := fun hw0 hw1 ↦ by
    have hb₁P := (mem_finPrefix_of_two_whiteOne htk hn2 hAc hA_nw hane hw0 hw1).2
    exact (Finset.mem_insert.mp (((mem_whiteTwo_iff htk hn2).mp
      (Finset.mem_of_mem_erase hW00e)).2.2 (finPrefix_mono (Nat.le_succ t) hb₁P))).elim
      (fun heq ↦ by have hb₁P' := mem_finPrefix.mp hb₁P; rw [heq] at hb₁P'; omega)
      fun hb₁A ↦ (Finset.mem_sdiff.mp hb₁).2 (Finset.mem_of_mem_erase hb₁A)
  have case_w1_v' : ∀ {a₀' a₁' : Fin n}, a₀' ∈ A \ A' → a₁' ∈ A \ A' → a₀' ≠ a₁' →
      insert b₁ (A.erase a₀') ∈ whiteOne n k t → insert b₁ (A.erase a₁') = edgeVPrime n k t →
      insert xt (A.erase a₀') ∈ (whiteTwo n k t).erase (edgeV0 n k t) → False := by
    intro a₀' a₁' _ ha₁' hne' hw1 hv'eq hw2e
    have hb₁nA := (Finset.mem_sdiff.mp hb₁).2
    have hw2 := (mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase hw2e)
    have hxt1_not_w1 : xt1 ∉ insert b₁ (A.erase a₀') := fun h ↦
      notMem_whiteOne_of_val htk hn hn2 h (by omega) (by omega) hw1
    have hxt1_A : xt1 ∈ A := ((Finset.mem_insert.mp (hv'eq ▸ (mem_edgeVPrime hn hn2).mpr
      (Or.inr (Or.inl rfl)) : xt1 ∈ insert b₁ (A.erase a₁'))).elim
      (fun h ↦ absurd (h ▸ Finset.mem_insert_self _ _) hxt1_not_w1) Finset.mem_of_mem_erase)
    have ha0_eq : a₀' = xt1 := by_contra fun hne0 ↦ hxt1_not_w1
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hne0 h.symm, hxt1_A⟩))
    have hx_notP : x ∉ finPrefix n (2 * k - t) := by rw [mem_finPrefix]; omega
    have hb1_eq : b₁ = x := (Finset.mem_insert.mp (hv'eq ▸ (mem_edgeVPrime hn hn2).mpr
      (Or.inr (Or.inr (Or.inr rfl))) : x ∈ insert b₁ (A.erase a₁'))).elim Eq.symm fun hx_e ↦
      absurd (hw2.2.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val (h.trans ha0_eq); omega, Finset.mem_of_mem_erase hx_e⟩))) hx_notP
    have her1_eq : A.erase a₁' = (edgeVPrime n k t).erase x := by
      rw [hb1_eq] at hv'eq; have h := congrArg (·.erase x) hv'eq
      rwa [Finset.erase_insert (fun hm ↦ hb₁nA (hb1_eq ▸ Finset.mem_of_mem_erase hm))] at h
    have ha1_in : a₁' ∈ A.erase a₀' :=
      Finset.mem_erase.mpr ⟨hne'.symm, (Finset.mem_sdiff.mp ha₁').1⟩
    have ha1_nPt : a₁' ∉ finPrefix n t := fun h ↦
      Finset.notMem_erase a₁' A (her1_eq ▸ Finset.mem_erase.mpr ⟨fun hx ↦ by
        rw [hx, mem_finPrefix] at h; omega,
        (mem_edgeVPrime hn hn2).mpr (Or.inl (mem_finPrefix.mp h))⟩)
    have ha1_ins : a₁' ∈ insert y (edgeX n k t) := by
      rw [← (tailSet_inter_eq_insert htk3 hn hn2).1]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp (((mem_whiteOne_iff_subset htk hn2).mp
        hw1).2.2 (Finset.mem_insert_of_mem ha1_in))).elim id (fun h ↦ absurd h ha1_nPt),
        hw2.2.1 (Finset.mem_insert_of_mem ha1_in)⟩
    have ha1_eq : a₁' = y := (Finset.mem_insert.mp ha1_ins).elim id fun hX ↦
      absurd (her1_eq ▸ Finset.mem_erase.mpr ⟨fun hx ↦ by
        have hX' := (mem_edgeX hn hn2).mp (hx ▸ hX); omega,
        (mem_edgeVPrime hn hn2).mpr (Or.inr (Or.inr (Or.inl ((mem_edgeX hn hn2).mp hX))))⟩)
      (Finset.notMem_erase a₁' A)
    have hM00_eq : insert xt (A.erase a₀') = edgeV0 n k t := by
      rw [ha0_eq, ← Finset.insert_erase (Finset.mem_sdiff.mp ha₁').1, her1_eq, ha1_eq]
      ext z; simp only [edgeV0, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
        Finset.mem_inter, mem_edgeVPrime hn hn2, mem_finPrefix, mem_tailSet_edge hn hn2,
        Fin.ext_iff]; omega
    exact Finset.notMem_erase _ _ (hM00_eq ▸ hw2e)
  rcases mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtnA hb1xt h01 with hw01 | hv'01
  · rcases mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtnA hb1xt h11 with hw11 | hv'11
    exacts [case_w1_w1 hw01 hw11, case_w1_v' ha₀ ha₁ hane hw01 hv'11 hW00e]
  · rcases mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtnA hb1xt h11 with hw11 | hv'11
    exacts [case_w1_v' ha₁ ha₀ hane.symm hw11 hv'01 hW10e, hM01_ne (hv'01.trans hv'11.symm)]

private lemma exists_swap_mem_blackSetEdge {n k t : ℕ} (htk3 : t + 3 ≤ k)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA'c : A'.card = k)
    (hA_b : A ∉ whiteEdge n k t) (hA'_b : A' ∉ whiteEdge n k t) (hdiff : 2 ≤ (A \ A').card) :
    ∃ a ∈ A \ A', ∃ b ∈ A' \ A, insert b (A.erase a) ∉ whiteEdge n k t := by
  have htk : t + 2 ≤ k := by omega
  let xt : Fin n := ⟨t, by omega⟩; have hxtv : xt.1 = t := rfl
  have hdiff' : 2 ≤ (A' \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A A'
    have h2 := Finset.card_sdiff_add_card_inter A' A; rw [Finset.inter_comm] at h2; omega
  by_cases hAv0 : A = edgeV0 n k t
  · by_cases hA'P : A' ⊆ finPrefix n (2 * k - t)
    · have hnsub : ¬ finPrefix n (t + 1) ⊆ A' := fun hPA' ↦ hA'_b (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun heq ↦ by
          rw [hAv0, heq] at hdiff; simp at hdiff,
          (mem_whiteTwo_iff htk hn2).mpr ⟨hA'c, hA'P, hPA'⟩⟩)))
      obtain ⟨c, hcP, hcA'⟩ := Finset.not_subset.mp hnsub
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (A' \ A).card)
      have hb_sdiff := Finset.mem_sdiff.mp hb
      have hb_nP : b ∉ finPrefix n (t + 1) :=
        fun h ↦ hb_sdiff.2 (hAv0 ▸ Finset.mem_union_left _ h)
      have hM_sub : insert b (A.erase c) ⊆ finPrefix n (2 * k - t) := fun z hz ↦
        (Finset.mem_insert.mp hz).elim (· ▸ hA'P hb_sdiff.1) fun hzc ↦
          ((mem_whiteTwo_iff htk hn2).mp (edgeV0_mem_whiteTwo htk3 hn hn2)).2.1
            (hAv0 ▸ Finset.mem_of_mem_erase hzc)
      refine ⟨c, Finset.mem_sdiff.mpr ⟨hAv0 ▸ Finset.mem_union_left _ hcP, hcA'⟩, b, hb, ?_⟩
      rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
      rintro ((h1 | h2) | h3)
      · have hAT := ((mem_whiteOne_iff htk hn2).mp h1).2.1
        have := (Finset.card_le_card (fun z hz ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).2, hM_sub (Finset.mem_inter.mp hz).1⟩ :
          insert b (A.erase c) ∩ tailSet n k t ⊆ tailSet n k t ∩ finPrefix n (2 * k - t))).trans
          (tailSet_inter_card_edge htk3 hn hn2).le; omega
      · exact (Finset.mem_insert.mp (((mem_whiteTwo_iff htk hn2).mp
          (Finset.mem_of_mem_erase h2)).2.2 hcP)).elim (fun h ↦ hb_nP (h ▸ hcP))
          (Finset.notMem_erase c A)
      · have := mem_finPrefix.mp (hM_sub (h3 ▸ (mem_edgeVPrime hn hn2
          (i := ⟨2 * k - t, by omega⟩)).mpr (Or.inr (Or.inr (Or.inr rfl)))))
        dsimp at this; omega
    · obtain ⟨b, hbA', hbP⟩ := Finset.not_subset.mp hA'P
      have hb_nA : b ∉ A := fun h ↦ hbP
        (((mem_whiteTwo_iff htk hn2).mp (edgeV0_mem_whiteTwo htk3 hn hn2)).2.1 (hAv0 ▸ h))
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by
        by_cases hxt : xt ∈ A \ A'
        · rw [Finset.card_erase_of_mem hxt]; omega
        · rw [Finset.erase_eq_of_notMem hxt]; omega : 0 < ((A \ A').erase xt).card)
      refine ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_sdiff.mpr ⟨hbA', hb_nA⟩, ?_⟩
      have hxt_M : xt ∈ insert b (A.erase a) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨(Finset.ne_of_mem_erase ha).symm, hAv0 ▸ Finset.mem_union_left _
          (mem_finPrefix.mpr (by dsimp [xt]; omega))⟩)
      rw [whiteEdge, Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
      rintro ((h1 | h2) | h3)
      · exact notMem_whiteOne_of_val htk hn hn2 hxt_M le_rfl (by dsimp [xt]; omega) h1
      · exact hbP (((mem_whiteTwo_iff htk hn2).mp (Finset.mem_of_mem_erase h2)).2.1
          (Finset.mem_insert_self _ _))
      · rw [h3, mem_edgeVPrime hn hn2] at hxt_M; dsimp [xt] at hxt_M; omega
  · have hA_nw : A ∉ whiteOne n k t ∪ whiteTwo n k t := fun h ↦ hA_b (Finset.mem_union_left _
      ((Finset.mem_union.mp h).elim (Finset.mem_union_left _)
        fun h2 ↦ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hAv0, h2⟩)))
    obtain ⟨a₀, ha₀, a₁, ha₁, hane⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ A').card)
    obtain ⟨b₀, hb₀, b₁, hb₁, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A' \ A).card)
    by_contra hAll; push Not at hAll
    have hM00 := hAll a₀ ha₀ b₀ hb₀; have hM01 := hAll a₀ ha₀ b₁ hb₁
    have hM10 := hAll a₁ ha₁ b₀ hb₀; have hM11 := hAll a₁ ha₁ b₁ hb₁
    by_cases hxtA : xt ∈ A
    · by_cases ha0xt : a₀ = xt
      · exact swap_notMem_whiteEdge_xt_mem htk3 hn hn2 hAc hA_nw ha₁ hb₀ hb₁ hbne hxtv hxtA
          (fun h ↦ hane (ha0xt.trans h.symm)) (ha0xt ▸ hM00) (ha0xt ▸ hM01) hM10 hM11
      · by_cases ha1xt : a₁ = xt
        · exact swap_notMem_whiteEdge_xt_mem htk3 hn hn2 hAc hA_nw ha₀ hb₀ hb₁ hbne hxtv hxtA
            ha0xt (ha1xt ▸ hM10) (ha1xt ▸ hM11) hM00 hM01
        · have to_w2 : ∀ a ∈ A \ A', a ≠ xt → ∀ b ∈ A' \ A,
              insert b (A.erase a) ∈ whiteTwo n k t :=
            fun a ha haxt b hb ↦ Finset.mem_of_mem_erase (mem_whiteTwo_erase_of_xt_mem_whiteEdge
              htk hn hn2 hxtv (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haxt.symm, hxtA⟩))
              (hAll a ha b hb))
          have hW00 := (mem_whiteTwo_iff htk hn2).mp (to_w2 a₀ ha₀ ha0xt b₀ hb₀)
          have hW10 := (mem_whiteTwo_iff htk hn2).mp (to_w2 a₁ ha₁ ha1xt b₀ hb₀)
          have hPA := finPrefix_succ_subset_of_two_whiteTwo htk hn2 hbne
            (to_w2 a₀ ha₀ ha0xt b₀ hb₀) (to_w2 a₀ ha₀ ha0xt b₁ hb₁)
          have ha0nP : a₀ ∉ finPrefix n (2 * k - t) := fun haP ↦ hA_nw (Finset.mem_union_right _
            ((mem_whiteTwo_iff htk hn2).mpr ⟨hAc, fun z hz ↦ if hza : z = a₀ then hza ▸ haP
              else hW00.2.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩)), hPA⟩))
          exact ha0nP (hW10.2.1 (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hane, (Finset.mem_sdiff.mp ha₀).1⟩)))
    · by_cases hb0xt : b₀ = xt
      · exact swap_notMem_whiteEdge_xt_notMem htk3 hn hn2 hAc hA_nw ha₀ ha₁ hane hb₁ hbne
          hxtv hxtA hb0xt hM00 hM10 hM01 hM11
      · by_cases hb1xt : b₁ = xt
        · exact swap_notMem_whiteEdge_xt_notMem htk3 hn hn2 hAc hA_nw ha₀ ha₁ hane
            hb₀ hbne.symm hxtv hxtA hb1xt hM01 hM11 hM00 hM10
        · have h00' := mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtA hb0xt hM00
          have h01' := mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtA hb1xt hM01
          have h10' := mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtA hb0xt hM10
          have h11' := mem_whiteOne_or_v'_of_xt_notMem htk hn2 hxtv hxtA hb1xt hM11
          have ha1_A := (Finset.mem_sdiff.mp ha₁).1; have hb0_nA := (Finset.mem_sdiff.mp hb₀).2
          have hb1_nA := (Finset.mem_sdiff.mp hb₁).2
          have contra3 : ∀ {a₀' a₁' b₀' b₁' : Fin n}, a₀' ≠ a₁' → b₀' ∉ A → b₀' ≠ b₁' →
              insert b₀' (A.erase a₀') ∈ whiteOne n k t →
              insert b₀' (A.erase a₁') ∈ whiteOne n k t →
              insert b₁' (A.erase a₀') ∈ whiteOne n k t → False :=
            fun hane' hb0nA hbne' hw00 hw10 hw01 ↦ by
              have hb0P := (mem_finPrefix_of_two_whiteOne htk hn2 hAc hA_nw hane' hw00 hw10).2
              exact (Finset.mem_insert.mp (((mem_whiteOne_iff_subset htk hn2).mp hw01).2.1
                hb0P)).elim hbne' fun hz' ↦ hb0nA (Finset.mem_of_mem_erase hz')
          have hne_b : ∀ {a a' b b' : Fin n}, b ∉ A → b ≠ b' →
              insert b (A.erase a) ≠ insert b' (A.erase a') := fun {_ _ b _} hb hbb h ↦
            (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self b _)).elim hbb
              fun he ↦ hb (Finset.mem_of_mem_erase he)
          have hne_a : ∀ {a a' b : Fin n}, a' ∈ A → a ≠ a' → b ∉ A →
              insert b (A.erase a) ≠ insert b (A.erase a') := fun {_ a' b} ha' haa hb h ↦
            (Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨haa.symm, ha'⟩))).elim (fun heq ↦ hb (by rw [← heq]; exact ha'))
              (Finset.notMem_erase a' A)
          rcases h00' with w00 | v00
          · rcases h01' with w01 | v01
            · rcases h10' with w10 | v10
              · exact contra3 hane hb0_nA hbne w00 w10 w01
              · have w11 := h11'.resolve_right fun v11 ↦ hne_b hb0_nA hbne (v10.trans v11.symm)
                exact contra3 hane hb1_nA hbne.symm w01 w11 w00
            · have w10 := h10'.resolve_right fun v10 ↦ hne_b hb1_nA hbne.symm (v01.trans v10.symm)
              have w11 := h11'.resolve_right fun v11 ↦
                hne_a ha1_A hane hb1_nA (v01.trans v11.symm)
              exact contra3 hane.symm hb0_nA hbne w10 w00 w11
          · have w01 := h01'.resolve_right fun v01 ↦ hne_b hb0_nA hbne (v00.trans v01.symm)
            have w10 := h10'.resolve_right fun v10 ↦ hne_a ha1_A hane hb0_nA (v00.trans v10.symm)
            have w11 := h11'.resolve_right fun v11 ↦ hne_b hb0_nA hbne (v00.trans v11.symm)
            exact contra3 hane.symm hb1_nA hbne.symm w11 w01 w10

private lemma induce_blackSetEdge_connected
    {n k t : ℕ} {S : Finset ℕ} (htk3 : t + 3 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : n = 3 * k - 2 * t) (hn2 : 2 * k + 1 ≤ n) :
    ((genJohnsonGraph n k S).induce (blackSetEdge n k t)).Connected := by
  have hreach : ∀ d : ℕ, ∀ u v : {s : Finset (Fin n) // s.card = k},
      ∀ (hu : u ∈ blackSetEdge n k t) (hv : v ∈ blackSetEdge n k t), (u.1 \ v.1).card = d →
      ((genJohnsonGraph n k S).induce (blackSetEdge n k t)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u v hu hv hd; rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
      · have huv : u = v := Subtype.ext <| Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega)))
          (by rw [u.2, v.2])
        subst huv; exact Reachable.refl _
      · exact induce_blackSetEdge_diff_one_reachable htk3 hS_ne ht_eq hn hn2 u v hu hv hd
      · obtain ⟨a, ha, b, hb, hu'_b⟩ := exists_swap_mem_blackSetEdge htk3 hn hn2 u.2 v.2 hu hv
          (by omega : 2 ≤ (u.1 \ v.1).card)
        have hau := (Finset.mem_sdiff.mp ha).1
        have hbv := (Finset.mem_sdiff.mp hb).1; have hbu := (Finset.mem_sdiff.mp hb).2
        let u' : {s : Finset (Fin n) // s.card = k} := ⟨insert b (u.1.erase a), by
          rw [Finset.card_insert_of_notMem (fun h ↦ hbu (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hau, u.2]; omega⟩
        have hdiff_uu' : (u.1 \ u'.1).card = 1 := by
          rw [show u.1 \ u'.1 = {a} from by
            ext z; simp only [u', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton]
            exact ⟨fun ⟨hz, hnot⟩ ↦ by_contra fun hza ↦ hnot (Or.inr ⟨hza, hz⟩),
              by rintro rfl; exact ⟨hau, fun h ↦ h.elim (fun h ↦ hbu (h ▸ hau)) (·.1 rfl)⟩⟩,
            Finset.card_singleton]
        have hdiff_u'v : (u'.1 \ v.1).card = d - 1 := by
          rw [show u'.1 \ v.1 = (u.1 \ v.1).erase a from by
            ext z; simp only [u', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            exact ⟨fun ⟨h, hzv⟩ ↦ h.elim (fun hzb ↦ absurd (hzb ▸ hbv) hzv)
              fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hzv⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, h3⟩⟩,
            Finset.card_erase_of_mem ha, hd]
        exact (induce_blackSetEdge_diff_one_reachable htk3 hS_ne ht_eq hn hn2
          u u' hu hu'_b hdiff_uu').trans (ih (d - 1) (by omega) u' v hu'_b hv hdiff_u'v)
  obtain ⟨b₀, hb₀⟩ := blackSetEdge_nonempty htk3 hn hn2
  exact { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ hreach (u.1 \ v.1).card u v hu hv rfl
          nonempty := ⟨⟨b₀, hb₀⟩⟩ }

private lemma edgeCase_deg_ge_two {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne) (hn2 : 2 * k + 1 ≤ n)
    (v : {s : Finset (Fin n) // s.card = k}) :
    ∃ w₁ w₂ : {s : Finset (Fin n) // s.card = k},
      w₁ ≠ w₂ ∧ (genJohnsonGraph n k S).Adj v w₁ ∧ (genJohnsonGraph n k S).Adj v w₂ := by
  have ht_mem : t ∈ S := ht_eq ▸ Finset.max'_mem S hS_ne
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (by omega : t ≤ v.1.card)
  have hcomp_gt : 1 < ((Finset.univ \ v.1).powersetCard (k - t)).card := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ v.1),
      Finset.card_univ, Fintype.card_fin, v.2]
    have hlt := choose_lt_choose_of_lt (r := k - t) (a := k - t) (b := n - k) (by omega) le_rfl
      (by omega); rwa [Nat.choose_self] at hlt
  obtain ⟨C₁, hC₁m, C₂, hC₂m, hCne⟩ := Finset.one_lt_card.mp hcomp_gt
  rw [Finset.mem_powersetCard] at hC₁m hC₂m
  let mk : ∀ {C : Finset (Fin n)}, C ⊆ Finset.univ \ v.1 → C.card = k - t →
      {s : Finset (Fin n) // s.card = k} := fun {C} hC hc ↦
    ⟨A ∪ C, by rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono hA_sub hC),
      hA_card, hc]; omega⟩
  have hdiff : ∀ {C}, C ⊆ Finset.univ \ v.1 → (A ∪ C) \ v.1 = C := fun hC ↦ by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA_sub,
      Finset.empty_union,
      Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_sdiff.symm.mono_left hC)]
  have hint : ∀ {C}, C ⊆ Finset.univ \ v.1 → (A ∪ C) ∩ v.1 = A := fun hC ↦ by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA_sub,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_sdiff.symm.mono_left hC),
      Finset.union_empty]
  have hadj : ∀ {C} (hC : C ⊆ Finset.univ \ v.1) (hc : C.card = k - t),
      (genJohnsonGraph n k S).Adj v (mk hC hc) := fun {C} hC hc ↦
    ⟨fun heq ↦ by
      have h : (v.1 ∩ (A ∪ C)).card = k := by
        change (v.1 ∩ (mk hC hc).1).card = k; rw [← heq, Finset.inter_self, v.2]
      rw [Finset.inter_comm, hint hC, hA_card] at h; omega,
     by change (v.1 ∩ (A ∪ C)).card ∈ S; rw [Finset.inter_comm, hint hC, hA_card]; exact ht_mem⟩
  refine ⟨mk hC₁m.1 hC₁m.2, mk hC₂m.1 hC₂m.2, fun heq ↦ hCne ?_, hadj hC₁m.1 hC₁m.2,
    hadj hC₂m.1 hC₂m.2⟩
  have h1 := congrArg (fun z : {s : Finset (Fin n) // s.card = k} ↦ z.1 \ v.1) heq
  dsimp only [mk] at h1; rwa [hdiff hC₁m.1, hdiff hC₂m.1] at h1

end ConnectivityAndDegree

/-! ### 4. Main Extremal Upper Bound and Tightness Theorem -/

section MainTheorem

/-- **Theorem **: for `S ⊆ Finset.range (k - 1)` nonempty with
`t = S.max' hS_ne`, `t + 3 ≤ k`, and `n = 3 * k - 2 * t` (`2 * k + 1 ≤ n`),
`Z(G) ≤ Z_t(G) ≤ Z_c(G) ≤ n.choose k - (2 * k - 2 * t).choose (k - t)` where
`G = genJohnsonGraph n k S`, and equality holds throughout when `S = Finset.range (t + 1)`. -/
theorem zeroForcing_genKneserGraph_edgeCase {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range (k - 1)) (hS_ne : S.Nonempty)
    (htk3 : S.max' hS_ne + 3 ≤ k)
    (hn : n = 3 * k - 2 * S.max' hS_ne) (hn2 : 2 * k + 1 ≤ n) :
    let t := S.max' hS_ne
    let G := genJohnsonGraph n k S
    let bound := n.choose k - (2 * k - 2 * t).choose (k - t)
    (G.zeroForcingNumber ≤ totalZeroForcingNumber G ∧
      totalZeroForcingNumber G ≤ connectedZeroForcingNumber G ∧
      connectedZeroForcingNumber G ≤ bound) ∧
      (S = Finset.range (t + 1) →
        G.zeroForcingNumber = bound ∧
        totalZeroForcingNumber G = bound ∧
        connectedZeroForcingNumber G = bound) := by
  intro t G bound
  have htk : t + 2 ≤ k := by have := Finset.mem_range.mp (hS_sub (Finset.max'_mem S hS_ne)); omega
  let B := blackSetEdge n k t
  have hB_zf : G.IsZeroForcingSet B := blackSetEdge_isZeroForcingSet hS_ne htk3 hn hn2
  have hB_conn : (G.induce B).Connected := induce_blackSetEdge_connected htk3 hS_ne rfl hn hn2
  have hB_ne : B.Nonempty := blackSetEdge_nonempty htk3 hn hn2
  have hB_card : B.ncard = bound := blackSetEdge_ncard htk3 hn hn2
  have : Nonempty {v : Finset (Fin n) // v.card = k} := let ⟨v, _⟩ := hB_ne; ⟨v⟩
  have hdeg := edgeCase_deg_ge_two (n := n) (k := k) (t := t) htk hS_ne rfl hn2
  have hnoiso : ∀ v : {v : Finset (Fin n) // v.card = k}, ∃ w, G.Adj v w := fun v ↦
    let ⟨w₁, _, _, hw₁, _⟩ := hdeg v; ⟨w₁, hw₁⟩
  have h1 : G.zeroForcingNumber ≤ totalZeroForcingNumber G :=
    zeroForcingNumber_le_totalZeroForcingNumber hnoiso
  have h2 : totalZeroForcingNumber G ≤ connectedZeroForcingNumber G :=
    totalZeroForcingNumber_le_connectedZeroForcingNumber
      (connected_of_isZeroForcingSet_of_induce_connected hB_ne hB_zf hB_conn) fun C hC ↦
        two_le_ncard_of_isZeroForcingSet_of_deg_ge_two hdeg C
          ((isConnectedZeroForcingSet_iff G C).mp hC).1
  have h3 : connectedZeroForcingNumber G ≤ bound := hB_card ▸
    connectedZeroForcingNumber_le_of_isConnectedZeroForcingSet
      ((isConnectedZeroForcingSet_iff G B).mpr ⟨hB_zf, hB_conn⟩)
  refine ⟨⟨h1, h2, h3⟩, fun hS_eq ↦ ?_⟩
  have hge := zeroForcing_genKneserGraph_ge (n := n) (k := k) (t := t) (by omega) hn2
  rw [← hS_eq] at hge; change bound ≤ G.zeroForcingNumber at hge
  exact ⟨by omega, by omega, by omega⟩

end MainTheorem

/-! ### 5. Boundary Counterexample at `(n, k, S) = (6, 2, {0})` (`K(6, 2)`) -/

section ErrataWitness

open scoped Matrix

private def errataMatN : Matrix {s : Finset (Fin 6) // s.card = 2} (Fin 5) (ZMod 2) :=
  Matrix.of fun u i ↦ if (0 ∈ u.1 ↔ i.succ ∈ u.1) then 1 else 0

private def errataMatM :
    Matrix {s : Finset (Fin 6) // s.card = 2} {s : Finset (Fin 6) // s.card = 2} (ZMod 2) :=
  errataMatN * errataMatNᵀ

private lemma errataMatM_entry_aux :
    ∀ u ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
    ∀ v ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
    (∑ i : Fin 5, (if (0 ∈ u ↔ i.succ ∈ u) then (1 : ZMod 2) else 0) *
      (if (0 ∈ v ↔ i.succ ∈ v) then 1 else 0)) =
      if u = v ∨ (u ≠ v ∧ (u ∩ v).card = 0) then 1 else 0 := by decide

private lemma errataMatM_entry (u v : {s : Finset (Fin 6) // s.card = 2}) :
    errataMatM u v = if u = v ∨ (genJohnsonGraph 6 2 {0}).Adj u v then 1 else 0 := by
  simpa [errataMatM, Matrix.mul_apply, errataMatN, Subtype.ext_iff] using
    errataMatM_entry_aux u.1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.2⟩)
      v.1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, v.2⟩)

private lemma errataMatM_mem_symmPattern :
    errataMatM ∈ (genJohnsonGraph 6 2 {0}).symmPattern (ZMod 2) := by
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨by rw [errataMatM, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose],
    fun u v huv ↦ by rw [errataMatM_entry]; simp [huv]⟩

/-- **Errata witness for **: at `(n, k, S) = (6, 2, {0})`
(`t = 0 = k - 2`, `n = 3 * k - 2 * t = 6 ≥ 2 * k + 1 = 5`), the Kneser graph $K(6, 2)$
satisfies `10 ≤ Z(K(6, 2))` (via the $\mathbb{F}_2$-nullity lower bound of
`errataMatN * errataMatNᵀ` of rank at most `5`), exceeding the Theorem
 bound `(6).choose 2 - 4.choose 2 = 9`. -/
theorem zeroForcing_genKneserGraph_edgeCase_errata :
    let G := genJohnsonGraph 6 2 {0}
    10 ≤ G.zeroForcingNumber ∧
      (6).choose 2 - (2 * 2 - 2 * 0).choose (2 - 0) = 9 ∧
      G.zeroForcingNumber > (6).choose 2 - (2 * 2 - 2 * 0).choose (2 - 0) := by
  intro G
  have hrn := LinearMap.finrank_range_add_finrank_ker errataMatNᵀ.mulVecLin
  have hdom : Module.finrank (ZMod 2) ({s : Finset (Fin 6) // s.card = 2} → ZMod 2) = 15 := by
    rw [Module.finrank_fintype_fun_eq_card, card_genJohnsonGraph_vert]; decide
  have hran : Module.finrank (ZMod 2) (LinearMap.range errataMatNᵀ.mulVecLin) ≤ 5 :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hker_le : LinearMap.ker errataMatNᵀ.mulVecLin ≤ LinearMap.ker errataMatM.mulVecLin := by
    intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    rw [errataMatM, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hnull : 10 ≤ Module.finrank (ZMod 2) (LinearMap.ker errataMatM.mulVecLin) := by
    have := Submodule.finrank_mono hker_le; rw [hdom] at hrn; omega
  have hzf : 10 ≤ G.zeroForcingNumber := hnull.trans
    ((PaperLib.SimpleGraph.le_maxNullity errataMatM_mem_symmPattern).trans
      (PaperLib.SimpleGraph.maxNullity_le_zeroForcingNumber G (ZMod 2)))
  exact ⟨hzf, by decide, Nat.lt_of_lt_of_le (by decide) hzf⟩

end ErrataWitness

end Papers.arxiv_2302_07757
