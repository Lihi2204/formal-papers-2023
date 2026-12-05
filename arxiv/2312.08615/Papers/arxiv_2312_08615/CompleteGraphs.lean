module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615,
   https://arxiv.org/abs/2312.08615, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_08615.Obstructions

import Mathlib.Tactic.Abel

/-!
# Matrix Product Factorization of Complete Graphs

This module formalizes the constructions, complete classification, non-uniqueness results, and
regular factorization conjecture for matrix product factorizable (MPF) complete graphs from
Section 1 and Subsection 3.1 of Farzad Maghsoudi, Babak Miraftab, and Sho Suda,
*On Matrix Product Factorization of Graphs*, Journal of Algebraic Combinatorics (2024),
`arXiv:2312.08615` (`Matrix_multiplication.tex`).

All declarations live in `Papers.arxiv_2312_08615`. All theorems in this module are proved
unconditionally under standard Lean axioms, and the open conjecture at the end of Subsection 3.1
is formalized as a `Prop` definition together with unconditional proofs of its verified infinite
families:

1. **First $K_9$ Cayley factorization**: `exampleNineOddCirculant` (`4`-regular) and
   `exampleNineCycleCirculant` (`2`-regular, isomorphic to `cycleGraph 9`) form a loopless
   graphical pair on `ZMod 9` factoring `⊤`.
2. **General $(2n, 2)$-regular Cayley factorization of $K_{4n+1}$**:
   `completeOddCirculantSet` ($\pm\{2k + 1 \mid 0 \le k < n\}$) and
   `completeCycleCirculantSet` ($\{2n, 2n + 1\}$) factor `⊤` on `ZMod (4 * n + 1)` for all
   $n \in \mathbb{N}$, proving `isMPF_completeGraph_four_mul_add_one`, whereas the literal
   `k = 0, ..., n - 1` set `completeOddCirculantSetLiteral` has degree `2` at $n = 2$ and fails
   to factor $K_9$.
3. **Complete classification of MPF complete graphs**: `isMPF_completeGraph_iff` on `Fin n`
   ($n \ge 1$) and `isMPF_top_iff` on any nonempty finite vertex type (with the empty `Fin 0`
   boundary case `isMPF_completeGraph_zero` imported from `Obstructions.lean`).
4. **General $(4, n)$-regular Cayley factorization for even $n$ and second $K_9$ example**:
   `completeFourRegCirculantSet` and `completeStepFourCirculantSet` factor `⊤` on
   `ZMod (4 * n + 1)` for every even $n$, specializing at $n = 2$ to the second displayed $K_9$
   factorization and yielding genuinely non-isomorphic factor graphs for every even $n \ge 4$.
5. **Regular MPF factorization conjecture for $K_{4n+1}$**:
   `CompleteGraphRegularMPFConjecture`, verified unconditionally for
   $(m_1, m_2) \in \{(2n, 2), (2, 2n)\}$ ($n \ge 1$) and $(m_1, m_2) \in \{(4, n), (n, 4)\}$
   (even $n \ge 2$).

## Main declarations

- `exampleNineOddCirculant`, `exampleNineCycleCirculant`,
  `isRegularOfDegree_exampleNineOddCirculant`,
  `isRegularOfDegree_exampleNineCycleCirculant`,
  `nonempty_exampleNineCycleCirculant_iso_cycleGraph`,
  `isGraphicalPair_exampleNineOddCirculant`, `isLoopless_exampleNineOddCirculant`,
  `graphicalMatrixProduct_exampleNineOddCirculant`
- `completeOddCirculantSet`, `completeCycleCirculantSet`,
  `isRegularOfDegree_completeOddCirculant`, `isRegularOfDegree_completeCycleCirculant`,
  `nonempty_completeCycleCirculant_iso_cycleGraph`, `isGraphicalPair_completeOddCirculant`,
  `isLoopless_completeOddCirculant`, `graphicalMatrixProduct_completeOddCirculant`,
  `classicalAdjMatrix_mul_completeOddCirculant`, `isMPF_completeGraph_four_mul_add_one`
- `completeOddCirculantSetLiteral`, `isRegularOfDegree_completeOddCirculantLiteral_two`,
  `graphicalMatrixProduct_completeOddCirculantLiteral_two_ne_top`
- `isMPF_completeGraph_iff`, `isMPF_top_iff`
- `completeFourRegCirculantSet`, `completeStepFourCirculantSet`,
  `isRegularOfDegree_completeFourRegCirculant`,
  `isRegularOfDegree_completeStepFourCirculant`,
  `isGraphicalPair_completeFourRegCirculant`, `isLoopless_completeFourRegCirculant`,
  `graphicalMatrixProduct_completeFourRegCirculant`, `graphicalMatrixProduct_exampleNineSecond`,
  `nonempty_circulantGraph_three_four_five_six_iso_exampleNineOddCirculant`,
  `isRegularOfDegree_circulantGraph_pm_four_five_zmod_nine`,
  `graphicalMatrixProduct_circulantGraph_pm_four_five_zmod_nine_ne_top`,
  `isEmpty_completeFourRegCirculant_iso_completeOddCirculant`,
  `isEmpty_completeFourRegCirculant_iso_completeCycleCirculant`
- `CompleteGraphRegularMPFConjecture`, `exists_regular_mpf_completeGraph_two_mul_two`,
  `exists_regular_mpf_completeGraph_two_two_mul`,
  `exists_regular_mpf_completeGraph_four_even`, `exists_regular_mpf_completeGraph_even_four`

## Source correspondence

- `Matrix_multiplication.tex`:
  - Section 1 & Subsection 3.1 (`\label{thm:completegraphs}`, lines 176–179 & 732–736):
    `isMPF_completeGraph_iff`, `isMPF_top_iff`.
  - Subsection 3.1 (`\label{example 10}`, lines 597–699): `exampleNineOddCirculant`,
    `exampleNineCycleCirculant`, `isRegularOfDegree_exampleNineOddCirculant`,
    `isRegularOfDegree_exampleNineCycleCirculant`,
    `nonempty_exampleNineCycleCirculant_iso_cycleGraph`,
    `isGraphicalPair_exampleNineOddCirculant`, `isLoopless_exampleNineOddCirculant`,
    `graphicalMatrixProduct_exampleNineOddCirculant`.
  - Subsection 3.1 (`\label{thm 12}`, lines 708–730): `completeOddCirculantSet`,
    `completeCycleCirculantSet`, `isRegularOfDegree_completeOddCirculant`,
    `isRegularOfDegree_completeCycleCirculant`,
    `nonempty_completeCycleCirculant_iso_cycleGraph`,
    `graphicalMatrixProduct_completeOddCirculant`, `isMPF_completeGraph_four_mul_add_one`,
    `completeOddCirculantSetLiteral`,
    `graphicalMatrixProduct_completeOddCirculantLiteral_two_ne_top`.
  - Subsection 3.1, second $K_9$ example (lines 740–840) and even-$n$ Cayley construction
    (lines 842–903): `completeFourRegCirculantSet`, `completeStepFourCirculantSet`,
    `isRegularOfDegree_completeFourRegCirculant`,
    `isRegularOfDegree_completeStepFourCirculant`,
    `graphicalMatrixProduct_completeFourRegCirculant`,
    `graphicalMatrixProduct_exampleNineSecond`,
    `circulantGraph_three_four_five_six_ne_exampleNineOddCirculant`,
    `nonempty_circulantGraph_three_four_five_six_iso_exampleNineOddCirculant`,
    `isRegularOfDegree_circulantGraph_pm_four_five_zmod_nine`,
    `graphicalMatrixProduct_circulantGraph_pm_four_five_zmod_nine_ne_top`,
    `isEmpty_completeFourRegCirculant_iso_completeOddCirculant`,
    `isEmpty_completeFourRegCirculant_iso_completeCycleCirculant`.
  - Subsection 3.1, regular factorization conjecture (lines 905–909):
    `CompleteGraphRegularMPFConjecture`, `exists_regular_mpf_completeGraph_two_mul_two`,
    `exists_regular_mpf_completeGraph_two_two_mul`,
    `exists_regular_mpf_completeGraph_four_even`, `exists_regular_mpf_completeGraph_even_four`.

## Formalization Notes

- In `\label{thm 12}` (line 709), the connection set is written
  $S = \pm\{2k - 1 \mid k = 0, \ldots, n - 1\}$ rather than
  $S = \pm\{2k + 1 \mid k = 0, \ldots, n - 1\} = \pm\{2k - 1 \mid k = 1, \ldots, n\}$ (as in
  `\label{example 10}`, line 598). With $k = 0, \ldots, n - 1$, the indices $k = 0$ ($-1$) and
  $k = 1$ ($+1$) coincide up to sign, so at $n = 2$ on `ZMod 9` the literal set
  `completeOddCirculantSetLiteral 2` equals `{1, 8}` (`2`-regular) and its product with
  `circulantGraph (completeCycleCirculantSet 2)` is `4`-regular rather than $K_9$
  (`isRegularOfDegree_completeOddCirculantLiteral_two`,
  `graphicalMatrixProduct_completeOddCirculantLiteral_two_ne_top`). Shifting to
  `completeOddCirculantSet` gives a $2n$-regular factor and yields $K_{4n+1}$ for all
  $n \in \mathbb{N}$ (`graphicalMatrixProduct_completeOddCirculant`).
- In the unlabelled second $K_9$ example (lines 738–768), line 741 writes $\{\pm 4, \pm 5\}$ in
  prose, which in $\mathbb{Z}_9$ equals $\{4, 5\}$ (`2`-regular,
  `isRegularOfDegree_circulantGraph_pm_four_five_zmod_nine`), and its product with
  $\mathrm{Cay}(\mathbb{Z}_9; \{\pm 2\})$ is not $K_9$
  (`graphicalMatrixProduct_circulantGraph_pm_four_five_zmod_nine_ne_top`), whereas the displayed
  matrix $A(G)$ (lines 745–755) and figure depict the $n = 2$ specialization
  $\{\pm 4, \pm 3\} = \{3, 4, 5, 6\}$ (`4`-regular) paired with $\{\pm 2\} = \{2, 7\}$. At $n = 2$,
  multiplication by $4 \in \mathbb{Z}_9^\times$ maps $\{1, 3, 6, 8\}$ onto $\{3, 4, 5, 6\}$ and
  $\{4, 5\}$ onto $\{2, 7\}$, so the two $K_9$ examples are distinct labeled factorizations whose
  underlying factor graphs are isomorphic
  (`nonempty_circulantGraph_three_four_five_six_iso_exampleNineOddCirculant`), whereas for every
  even $n \ge 4$ the $(4, n)$-regular and $(2n, 2)$-regular constructions produce non-isomorphic
  factor graphs (`isEmpty_completeFourRegCirculant_iso_completeOddCirculant`,
  `isEmpty_completeFourRegCirculant_iso_completeCycleCirculant`).
-/

public section

namespace Papers.arxiv_2312_08615

open Finset Function SimpleGraph
open scoped Matrix

/-! ### Internal Circulant Graph and `ZMod` Sum-Partition Helpers -/

section CirculantHelpers

private lemma circulantGraph_adj_iff_sub_mem {A : Type*} [AddCommGroup A] {S : Set A}
    (h0 : (0 : A) ∉ S) (hsym : ∀ {x : A}, x ∈ S → -x ∈ S) (u v : A) :
    (circulantGraph S).Adj u v ↔ v - u ∈ S := by
  rw [circulantGraph_adj]
  refine ⟨?_, fun hvu ↦ ⟨fun heq ↦ h0 (by rwa [heq, sub_self] at hvu), .inr hvu⟩⟩
  rintro ⟨_, huv | hvu⟩
  · simpa [neg_sub] using hsym huv
  · exact hvu

private lemma isRegularOfDegree_circulantGraph_of_equiv {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] {S : Set A} [DecidablePred (· ∈ S)] (h0 : (0 : A) ∉ S)
    (hsym : ∀ {x : A}, x ∈ S → -x ∈ S) {d : ℕ} (f : Fin d → A)
    (hf_mem : ∀ i, f i ∈ S) (hf_inj : Function.Injective f)
    (hf_surj : ∀ x ∈ S, ∃ i, f i = x) :
    (circulantGraph S).IsRegularOfDegree d := by
  intro u
  rw [← card_neighborFinset_eq_degree]
  have hnbhd : (circulantGraph S).neighborFinset u =
      (Finset.univ.filter (· ∈ S)).map ⟨fun s ↦ u + s, add_right_injective u⟩ := by
    ext v
    simp only [mem_neighborFinset, circulantGraph_adj_iff_sub_mem h0 hsym, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Embedding.coeFn_mk]
    exact ⟨fun hv ↦ ⟨v - u, hv, add_sub_cancel u v⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩
  rw [hnbhd, Finset.card_map]
  refine (Eq.symm (Finset.card_bij (fun (i : Fin d) _ ↦ f i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem i⟩)
    (fun _ _ _ _ h ↦ hf_inj h)
    (fun x hx ↦ ?_))).trans (Fintype.card_fin d)
  obtain ⟨i, rfl⟩ := hf_surj x (Finset.mem_filter.mp hx).2
  exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma matrixProductAdj_eq_top_of_card_le_one {A : Type*} [Fintype A]
    (hcard : Fintype.card A ≤ 1) (G H : SimpleGraph A) :
    matrixProductAdj G (Equiv.refl A) H (Equiv.refl A) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph A) := by
  classical
  have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hcard
  ext u v
  cases hsub.elim u v
  rw [matrixProductAdj_apply_eq_card_filter, classicalAdjMatrix_apply_self, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro k _ ⟨hkG, _⟩
  exact False.elim ((relabel G (Equiv.refl A)).ne_of_adj hkG (hsub.elim u k))

private lemma matrixProductAdj_circulantGraph_eq_top {A : Type*} [AddCommGroup A] [Fintype A]
    {S R : Set A} (h0S : (0 : A) ∉ S) (hsymS : ∀ {x : A}, x ∈ S → -x ∈ S)
    (h0R : (0 : A) ∉ R) (hsymR : ∀ {x : A}, x ∈ R → -x ∈ R)
    (hzero : ∀ {s r : A}, s ∈ S → r ∈ R → s + r ≠ 0)
    (huniq : ∀ d : A, d ≠ 0 → ∃! s : A, s ∈ S ∧ d - s ∈ R) :
    matrixProductAdj (circulantGraph S) (Equiv.refl A) (circulantGraph R) (Equiv.refl A) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph A) := by
  classical
  ext u v
  rw [matrixProductAdj_apply_eq_card_filter]
  by_cases huv : u = v
  · subst huv
    rw [classicalAdjMatrix_apply_of_not_adj ℕ (by simp), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro k _ ⟨hkS, hkR⟩
    rw [relabel_refl, circulantGraph_adj_iff_sub_mem h0S hsymS] at hkS
    rw [relabel_refl, circulantGraph_adj_iff_sub_mem h0R hsymR] at hkR
    exact hzero hkS hkR (by abel)
  · have hutop : (⊤ : SimpleGraph A).Adj u v := by simpa using huv
    rw [classicalAdjMatrix_apply_of_adj ℕ hutop, Finset.card_eq_one]
    obtain ⟨s, ⟨hsS, hsR⟩, hsu⟩ := huniq (v - u) (sub_ne_zero.mpr (Ne.symm huv))
    refine ⟨u + s, Finset.ext fun k ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, relabel_refl,
      circulantGraph_adj_iff_sub_mem h0S hsymS, circulantGraph_adj_iff_sub_mem h0R hsymR,
      Finset.mem_singleton]
    have hsub : v - k = v - u - (k - u) := by abel
    refine ⟨fun ⟨hkS, hkR⟩ ↦ ?_, ?_⟩
    · have heq : k - u = s := hsu (k - u) ⟨hkS, hsub ▸ hkR⟩
      calc k = u + (k - u) := (add_sub_cancel u k).symm
        _ = u + s := by rw [heq]
    · rintro rfl
      have hsub' : v - (u + s) = v - u - s := by abel
      exact ⟨by simpa using hsS, hsub' ▸ hsR⟩

private lemma graphicalPair_and_product_eq_top_of_matrixProductAdj {A : Type*} [Fintype A]
    {G H : SimpleGraph A}
    (hmat : matrixProductAdj G (Equiv.refl A) H (Equiv.refl A) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph A)) :
    IsGraphicalPair G (Equiv.refl A) H (Equiv.refl A) ∧
    (graphicalProductDigraph G (Equiv.refl A) H (Equiv.refl A)).IsLoopless ∧
    graphicalMatrixProduct G (Equiv.refl A) H (Equiv.refl A) = ⊤ ∧
    classicalAdjMatrix ℕ G * classicalAdjMatrix ℕ H =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph A) := by
  have hpair : IsGraphicalPair G (Equiv.refl A) H (Equiv.refl A) := by
    rw [isGraphicalPair_iff, hmat]
    exact ⟨isSymm_classicalAdjMatrix ℕ (⊤ : SimpleGraph A),
      isZeroOneMatrix_classicalAdjMatrix ℕ (⊤ : SimpleGraph A)⟩
  have hloop : (graphicalProductDigraph G (Equiv.refl A) H (Equiv.refl A)).IsLoopless := by
    rw [hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero]
    intro i; rw [hmat, classicalAdjMatrix_apply_self]
  have hprod : graphicalMatrixProduct G (Equiv.refl A) H (Equiv.refl A) = ⊤ := by
    ext i j
    rw [hpair.graphicalMatrixProduct_adj_iff hloop i j, hmat, SimpleGraph.top_adj]
    by_cases hij : i = j
    · subst hij
      rw [classicalAdjMatrix_apply_self]
      simp
    · have hadj : (⊤ : SimpleGraph A).Adj i j := by simpa using hij
      rw [classicalAdjMatrix_apply_of_adj ℕ hadj]
      exact ⟨fun _ ↦ hij, fun _ ↦ rfl⟩
  exact ⟨hpair, hloop, hprod, by simpa [matrixProductAdj_def, relabel_refl] using hmat⟩

private lemma nonempty_circulantGraph_pair_iso_cycleGraph {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {a b c : ZMod N} (hac : a * c = 1) (hb : b = -a) :
    Nonempty (circulantGraph ({a, b} : Set (ZMod N)) ≃g cycleGraph N) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  subst hb
  have hca : c * a = 1 := mul_comm a c ▸ hac
  let u : (ZMod (k + 2))ˣ := ⟨a, c, hac, hca⟩
  have hnt : Nontrivial (ZMod (k + 2)) := ZMod.nontrivial_iff.mpr (by omega)
  have ha0 : a ≠ 0 := u.ne_zero
  let mulInv : ZMod (k + 2) ≃ ZMod (k + 2) :=
    { toFun := fun x ↦ (u⁻¹ : (ZMod (k + 2))ˣ) * x
      invFun := fun x ↦ (u : ZMod (k + 2)) * x
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  let φ : ZMod (k + 2) ≃ Fin (k + 2) := mulInv.trans (ZMod.finEquiv (k + 2)).symm.toEquiv
  refine ⟨{ toEquiv := φ, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  rw [cycleGraph_adj, circulantGraph_adj]
  have hφ_sub : ∀ p q : ZMod (k + 2), φ p - φ q = 1 ↔ p - q = a := fun p q ↦ by
    change (ZMod.finEquiv (k + 2)).symm ((u⁻¹ : (ZMod (k + 2))ˣ) * p) -
        (ZMod.finEquiv (k + 2)).symm ((u⁻¹ : (ZMod (k + 2))ˣ) * q) = 1 ↔ p - q = a
    rw [← map_sub, ← (ZMod.finEquiv (k + 2)).injective.eq_iff,
      RingEquiv.apply_symm_apply, map_one, ← mul_sub]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ u.inv_mul⟩
    calc p - q = (u : ZMod (k + 2)) * ((u⁻¹ : (ZMod (k + 2))ˣ) * (p - q)) := by simp
      _ = a := by rw [h, mul_one]
  rw [hφ_sub x y, hφ_sub y x]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hxy | hyx)
    · exact ⟨fun h ↦ ha0 (by rw [h, sub_self] at hxy; exact hxy.symm), .inl (.inl hxy)⟩
    · exact ⟨fun h ↦ ha0 (by rw [h, sub_self] at hyx; exact hyx.symm), .inr (.inl hyx)⟩
  · rintro ⟨_, (hxy | hxy) | (hyx | hyx)⟩
    · exact .inl hxy
    · exact .inr ((neg_sub x y).symm.trans (by rw [hxy, neg_neg]))
    · exact .inr hyx
    · exact .inl ((neg_sub y x).symm.trans (by rw [hyx, neg_neg]))

private lemma zmod_sub_eq_iff_val_add {N : ℕ} [NeZero N] (d s r : ZMod N) :
    d - s = r ↔ s.val + r.val = d.val ∨ s.val + r.val = d.val + N := by
  rw [sub_eq_iff_eq_add, ← (ZMod.val_injective N).eq_iff, ZMod.val_add, add_comm r.val s.val]
  have hs := s.val_lt
  have hr := r.val_lt
  have hd := d.val_lt
  by_cases hlt : s.val + r.val < N
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma zmod_val_neg_natCast {N m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < N) :
    (-((m : ℕ) : ZMod N)).val = N - m := by
  have hsum : ((N - m : ℕ) : ZMod N) + ((m : ℕ) : ZMod N) = 0 := by
    norm_cast
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have hneg : -((m : ℕ) : ZMod N) = ((N - m : ℕ) : ZMod N) :=
    (eq_neg_of_add_eq_zero_left hsum).symm
  rw [hneg, ZMod.val_natCast_of_lt (by omega)]

end CirculantHelpers

/-! ### 1. First $K_9$ Cayley Factorization -/

section FirstExampleNine

/-- The `4`-regular odd-step circulant graph $\mathrm{Cay}(\mathbb{Z}_9; \{1, 3, 6, 8\})$ on
`ZMod 9`. -/
def exampleNineOddCirculant : SimpleGraph (ZMod 9) :=
  circulantGraph ({1, 3, 6, 8} : Set (ZMod 9))

/-- Definitional unfolding of `exampleNineOddCirculant`. -/
lemma exampleNineOddCirculant_def :
    exampleNineOddCirculant = circulantGraph ({1, 3, 6, 8} : Set (ZMod 9)) := by rfl

/-- Decidable adjacency on `exampleNineOddCirculant`. -/
instance instDecidableRelExampleNineOddCirculantAdj : DecidableRel exampleNineOddCirculant.Adj :=
  fun u v ↦ by rw [exampleNineOddCirculant_def]; exact inferInstance

/-- Adjacency characterization for `exampleNineOddCirculant`. -/
@[simp, grind =]
theorem exampleNineOddCirculant_adj (u v : ZMod 9) :
    exampleNineOddCirculant.Adj u v ↔
      v - u = 1 ∨ v - u = 3 ∨ v - u = 6 ∨ v - u = 8 := by
  rw [exampleNineOddCirculant_def, circulantGraph_adj_iff_sub_mem]
  · simp
  · decide
  · intro x hx; revert x hx; decide

/-- The `2`-regular step-`4` circulant cycle $\mathrm{Cay}(\mathbb{Z}_9; \{4, 5\})$ on `ZMod 9`. -/
def exampleNineCycleCirculant : SimpleGraph (ZMod 9) :=
  circulantGraph ({4, 5} : Set (ZMod 9))

/-- Definitional unfolding of `exampleNineCycleCirculant`. -/
lemma exampleNineCycleCirculant_def :
    exampleNineCycleCirculant = circulantGraph ({4, 5} : Set (ZMod 9)) := by rfl

/-- Decidable adjacency on `exampleNineCycleCirculant`. -/
instance instDecidableRelExampleNineCycleCirculantAdj :
    DecidableRel exampleNineCycleCirculant.Adj :=
  fun u v ↦ by rw [exampleNineCycleCirculant_def]; exact inferInstance

/-- Adjacency characterization for `exampleNineCycleCirculant`. -/
@[simp, grind =]
theorem exampleNineCycleCirculant_adj (u v : ZMod 9) :
    exampleNineCycleCirculant.Adj u v ↔ v - u = 4 ∨ v - u = 5 := by
  rw [exampleNineCycleCirculant_def, circulantGraph_adj_iff_sub_mem]
  · simp
  · decide
  · intro x hx; revert x hx; decide

/-- `exampleNineOddCirculant` is `4`-regular. -/
theorem isRegularOfDegree_exampleNineOddCirculant :
    exampleNineOddCirculant.IsRegularOfDegree 4 := by
  intro v; revert v; decide

/-- `exampleNineCycleCirculant` is `2`-regular. -/
theorem isRegularOfDegree_exampleNineCycleCirculant :
    exampleNineCycleCirculant.IsRegularOfDegree 2 := by
  intro v; revert v; decide

/-- `exampleNineCycleCirculant` is isomorphic to `cycleGraph 9`. -/
theorem nonempty_exampleNineCycleCirculant_iso_cycleGraph :
    Nonempty (exampleNineCycleCirculant ≃g cycleGraph 9) :=
  nonempty_circulantGraph_pair_iso_cycleGraph (c := 7) (by omega) (by decide) (by decide)

private lemma matrixProductAdj_exampleNineOddCirculant :
    matrixProductAdj exampleNineOddCirculant (Equiv.refl (ZMod 9))
      exampleNineCycleCirculant (Equiv.refl (ZMod 9)) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod 9)) := by
  ext i j
  simp only [matrixProductAdj_apply_eq_card_filter, relabel_refl,
    classicalAdjMatrix_eq_adjMatrix, adjMatrix_apply]
  revert i j; decide

/-- `exampleNineOddCirculant` and `exampleNineCycleCirculant` form a graphical pair under identity
labelings on `ZMod 9`. -/
theorem isGraphicalPair_exampleNineOddCirculant :
    IsGraphicalPair exampleNineOddCirculant (Equiv.refl (ZMod 9))
      exampleNineCycleCirculant (Equiv.refl (ZMod 9)) :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    matrixProductAdj_exampleNineOddCirculant).1

/-- The graphical product digraph of `exampleNineOddCirculant` and `exampleNineCycleCirculant` under
identity labelings is loopless. -/
theorem isLoopless_exampleNineOddCirculant :
    (graphicalProductDigraph exampleNineOddCirculant (Equiv.refl (ZMod 9))
      exampleNineCycleCirculant (Equiv.refl (ZMod 9))).IsLoopless :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    matrixProductAdj_exampleNineOddCirculant).2.1

/-- The graphical matrix product of `exampleNineOddCirculant` and `exampleNineCycleCirculant` under
identity labelings is the complete graph `⊤` on `ZMod 9`. -/
theorem graphicalMatrixProduct_exampleNineOddCirculant :
    graphicalMatrixProduct exampleNineOddCirculant (Equiv.refl (ZMod 9))
      exampleNineCycleCirculant (Equiv.refl (ZMod 9)) = ⊤ :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    matrixProductAdj_exampleNineOddCirculant).2.2.1

/-- The `ℕ`-adjacency matrix product of `exampleNineOddCirculant` and `exampleNineCycleCirculant`
equals `classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod 9))`. -/
theorem classicalAdjMatrix_mul_exampleNineOddCirculant :
    classicalAdjMatrix ℕ exampleNineOddCirculant *
      classicalAdjMatrix ℕ exampleNineCycleCirculant =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod 9)) :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    matrixProductAdj_exampleNineOddCirculant).2.2.2

end FirstExampleNine

/-! ### 2. General $(2n, 2)$-Regular Cayley Factorization and Literal Indexing Check -/

section OddAndCycleCirculantFamily

/-- Repaired odd-step connection set $\pm\{2k + 1 \mid 0 \le k < n\}$ in `ZMod (4 * n + 1)`. -/
def completeOddCirculantSet (n : ℕ) : Set (ZMod (4 * n + 1)) :=
  {x | ∃ k < n,
    x = ((2 * k + 1 : ℕ) : ZMod (4 * n + 1)) ∨ x = -((2 * k + 1 : ℕ) : ZMod (4 * n + 1))}

/-- Definitional unfolding of `completeOddCirculantSet`. -/
lemma completeOddCirculantSet_def (n : ℕ) :
    completeOddCirculantSet n =
      {x | ∃ k < n,
        x = ((2 * k + 1 : ℕ) : ZMod (4 * n + 1)) ∨
          x = -((2 * k + 1 : ℕ) : ZMod (4 * n + 1))} := by rfl

/-- Membership characterization for `completeOddCirculantSet`. -/
@[simp, grind =]
theorem mem_completeOddCirculantSet_iff {n : ℕ} {x : ZMod (4 * n + 1)} :
    x ∈ completeOddCirculantSet n ↔
      ∃ k < n,
        x = ((2 * k + 1 : ℕ) : ZMod (4 * n + 1)) ∨
          x = -((2 * k + 1 : ℕ) : ZMod (4 * n + 1)) := .rfl

/-- Decidable membership in `completeOddCirculantSet`. -/
instance instDecidableMemCompleteOddCirculantSet (n : ℕ) :
    DecidablePred (· ∈ completeOddCirculantSet n) :=
  fun x ↦ inferInstanceAs (Decidable
    (∃ k < n,
      x = ((2 * k + 1 : ℕ) : ZMod (4 * n + 1)) ∨
        x = -((2 * k + 1 : ℕ) : ZMod (4 * n + 1))))

/-- Two-element cycle connection set $\{2n, 2n + 1\}$ in `ZMod (4 * n + 1)`. -/
def completeCycleCirculantSet (n : ℕ) : Set (ZMod (4 * n + 1)) :=
  {((2 * n : ℕ) : ZMod (4 * n + 1)), ((2 * n + 1 : ℕ) : ZMod (4 * n + 1))}

/-- Definitional unfolding of `completeCycleCirculantSet`. -/
lemma completeCycleCirculantSet_def (n : ℕ) :
    completeCycleCirculantSet n =
      {((2 * n : ℕ) : ZMod (4 * n + 1)), ((2 * n + 1 : ℕ) : ZMod (4 * n + 1))} := by rfl

/-- Membership characterization for `completeCycleCirculantSet`. -/
@[simp, grind =]
theorem mem_completeCycleCirculantSet_iff {n : ℕ} {x : ZMod (4 * n + 1)} :
    x ∈ completeCycleCirculantSet n ↔
      x = ((2 * n : ℕ) : ZMod (4 * n + 1)) ∨
        x = ((2 * n + 1 : ℕ) : ZMod (4 * n + 1)) := by
  simp [completeCycleCirculantSet_def]

/-- Decidable membership in `completeCycleCirculantSet`. -/
instance instDecidableMemCompleteCycleCirculantSet (n : ℕ) :
    DecidablePred (· ∈ completeCycleCirculantSet n) :=
  fun x ↦ by rw [completeCycleCirculantSet_def]; exact inferInstance

private lemma mem_completeOddCirculantSet_iff_val {n : ℕ} (x : ZMod (4 * n + 1)) :
    x ∈ completeOddCirculantSet n ↔
      (1 ≤ x.val ∧ x.val ≤ 2 * n - 1 ∧ x.val % 2 = 1) ∨
        (2 * n + 2 ≤ x.val ∧ x.val ≤ 4 * n ∧ x.val % 2 = 0) := by
  rw [mem_completeOddCirculantSet_iff]
  have hxlt := x.val_lt
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]
      exact .inl ⟨by omega, by omega, by omega⟩
    · rw [zmod_val_neg_natCast (by omega) (by omega)]
      exact .inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨h1, h2, hodd⟩ | ⟨h1, h2, heven⟩)
    · refine ⟨x.val / 2, by omega, .inl (ZMod.val_injective _ ?_)⟩
      rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · refine ⟨(4 * n - x.val) / 2, by omega, .inr (ZMod.val_injective _ ?_)⟩
      rw [zmod_val_neg_natCast (by omega) (by omega)]; omega

private lemma mem_completeCycleCirculantSet_iff_val {n : ℕ} (hn : 1 ≤ n)
    (x : ZMod (4 * n + 1)) :
    x ∈ completeCycleCirculantSet n ↔ x.val = 2 * n ∨ x.val = 2 * n + 1 := by
  rw [mem_completeCycleCirculantSet_iff,
    ← (ZMod.val_injective (4 * n + 1)).eq_iff, ← (ZMod.val_injective (4 * n + 1)).eq_iff,
    ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]

private lemma zero_notMem_completeOddCirculantSet (n : ℕ) :
    (0 : ZMod (4 * n + 1)) ∉ completeOddCirculantSet n := by
  rw [mem_completeOddCirculantSet_iff_val, ZMod.val_zero]; omega

private lemma neg_mem_completeOddCirculantSet {n : ℕ} {x : ZMod (4 * n + 1)}
    (hx : x ∈ completeOddCirculantSet n) : -x ∈ completeOddCirculantSet n := by
  rcases hx with ⟨k, hk, rfl | rfl⟩
  · exact ⟨k, hk, .inr rfl⟩
  · exact ⟨k, hk, .inl (neg_neg _)⟩

private lemma neg_two_mul_eq_two_mul_add_one (n : ℕ) :
    -((2 * n : ℕ) : ZMod (4 * n + 1)) = ((2 * n + 1 : ℕ) : ZMod (4 * n + 1)) := by
  refine (eq_neg_of_add_eq_zero_left ?_).symm
  norm_cast
  rw [show 2 * n + 1 + 2 * n = 4 * n + 1 by omega, ZMod.natCast_self]

private lemma zero_notMem_completeCycleCirculantSet {n : ℕ} (hn : 1 ≤ n) :
    (0 : ZMod (4 * n + 1)) ∉ completeCycleCirculantSet n := by
  rw [mem_completeCycleCirculantSet_iff_val hn, ZMod.val_zero]; omega

private lemma neg_mem_completeCycleCirculantSet {n : ℕ} {x : ZMod (4 * n + 1)}
    (hx : x ∈ completeCycleCirculantSet n) : -x ∈ completeCycleCirculantSet n := by
  rw [mem_completeCycleCirculantSet_iff] at hx ⊢
  rcases hx with rfl | rfl
  · exact .inr (neg_two_mul_eq_two_mul_add_one n)
  · exact .inl (neg_eq_iff_eq_neg.mpr (neg_two_mul_eq_two_mul_add_one n).symm)

/-- For every `n : ℕ`, `circulantGraph (completeOddCirculantSet n)` is `(2 * n)`-regular. -/
theorem isRegularOfDegree_completeOddCirculant (n : ℕ) :
    (circulantGraph (completeOddCirculantSet n)).IsRegularOfDegree (2 * n) := by
  refine isRegularOfDegree_circulantGraph_of_equiv (zero_notMem_completeOddCirculantSet n)
    neg_mem_completeOddCirculantSet
    (fun i : Fin (2 * n) ↦
      if i.val < n then ((2 * i.val + 1 : ℕ) : ZMod (4 * n + 1))
      else ((4 * n - 2 * (i.val - n) : ℕ) : ZMod (4 * n + 1)))
    (fun i ↦ ?_) (fun i₁ i₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_completeOddCirculantSet_iff_val]
    split_ifs with hlt <;> rw [ZMod.val_natCast_of_lt (by omega)]
    · exact .inl ⟨by omega, by omega, by omega⟩
    · exact .inr ⟨by omega, by omega, by omega⟩
  · have hval := congrArg ZMod.val heq
    beta_reduce at hval
    split_ifs at hval with h1 h2 h2 <;>
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)
  · rw [mem_completeOddCirculantSet_iff_val] at hx
    rcases hx with ⟨h1, h2, hodd⟩ | ⟨h1, h2, heven⟩
    · refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
      dsimp only
      split_ifs with hlt
      · apply ZMod.val_injective; rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · omega
    · refine ⟨⟨n + (4 * n - x.val) / 2, by omega⟩, ?_⟩
      dsimp only
      split_ifs with hlt
      · omega
      · apply ZMod.val_injective; rw [ZMod.val_natCast_of_lt (by omega)]; omega

/-- For every `1 ≤ n`, `circulantGraph (completeCycleCirculantSet n)` is `2`-regular. -/
theorem isRegularOfDegree_completeCycleCirculant {n : ℕ} (hn : 1 ≤ n) :
    (circulantGraph (completeCycleCirculantSet n)).IsRegularOfDegree 2 := by
  refine isRegularOfDegree_circulantGraph_of_equiv (zero_notMem_completeCycleCirculantSet hn)
    neg_mem_completeCycleCirculantSet
    (fun i : Fin 2 ↦ ((2 * n + i.val : ℕ) : ZMod (4 * n + 1)))
    (fun i ↦ ?_) (fun i₁ i₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_completeCycleCirculantSet_iff_val hn, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have hval := congrArg ZMod.val heq
    beta_reduce at hval
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  · rw [mem_completeCycleCirculantSet_iff_val hn] at hx
    refine ⟨⟨x.val - 2 * n, by omega⟩, ZMod.val_injective _ ?_⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt (by omega)]; omega

/-- For every `1 ≤ n`, `circulantGraph (completeCycleCirculantSet n)` is isomorphic to
`cycleGraph (4 * n + 1)`. -/
theorem nonempty_completeCycleCirculant_iso_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (circulantGraph (completeCycleCirculantSet n) ≃g cycleGraph (4 * n + 1)) := by
  rw [completeCycleCirculantSet_def]
  refine nonempty_circulantGraph_pair_iso_cycleGraph (c := -2) (by omega) ?_
    (neg_two_mul_eq_two_mul_add_one n).symm
  have h4n : ((4 * n : ℕ) : ZMod (4 * n + 1)) + 1 = 0 := by
    norm_cast; exact ZMod.natCast_self (4 * n + 1)
  calc ((2 * n : ℕ) : ZMod (4 * n + 1)) * (-2)
      = -(((2 * n : ℕ) : ZMod (4 * n + 1)) * ((2 : ℕ) : ZMod (4 * n + 1))) := by simp [mul_neg]
    _ = -((4 * n : ℕ) : ZMod (4 * n + 1)) := by norm_cast; ring_nf
    _ = 1 := (eq_neg_of_add_eq_zero_right h4n).symm

private lemma matrixProductAdj_completeOddCirculant (n : ℕ) :
    matrixProductAdj (circulantGraph (completeOddCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeCycleCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1))) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod (4 * n + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact matrixProductAdj_eq_top_of_card_le_one (by rw [ZMod.card]) _ _
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    refine matrixProductAdj_circulantGraph_eq_top
      (zero_notMem_completeOddCirculantSet n) neg_mem_completeOddCirculantSet
      (zero_notMem_completeCycleCirculantSet hn) neg_mem_completeCycleCirculantSet
      (fun {s r} hs hr hsr ↦ ?_) (fun d hd ↦ ?_)
    · have hsR : s ∈ completeCycleCirculantSet n :=
        (eq_neg_of_add_eq_zero_left hsr) ▸ neg_mem_completeCycleCirculantSet hr
      rw [mem_completeOddCirculantSet_iff_val] at hs
      rw [mem_completeCycleCirculantSet_iff_val hn] at hsR
      omega
    · have hd0 : d.val ≠ 0 := fun h0 ↦ hd (ZMod.val_injective _ (h0.trans ZMod.val_zero.symm))
      have hdlt := d.val_lt
      let sv : ℕ :=
        if 2 * n + 1 ≤ d.val then
          if d.val % 2 = 1 then d.val - 2 * n else d.val - 2 * n - 1
        else
          if d.val % 2 = 1 then d.val + 2 * n + 1 else d.val + 2 * n
      have hsv_lt : sv < 4 * n + 1 := by dsimp only [sv]; split_ifs <;> omega
      let s₀ : ZMod (4 * n + 1) := (sv : ZMod (4 * n + 1))
      have hs₀_val : s₀.val = sv := ZMod.val_natCast_of_lt hsv_lt
      have hs₀_mem : s₀ ∈ completeOddCirculantSet n ∧ d - s₀ ∈ completeCycleCirculantSet n := by
        refine ⟨?_, ?_⟩
        · rw [mem_completeOddCirculantSet_iff_val, hs₀_val]
          dsimp only [sv]; split_ifs <;> omega
        · rw [mem_completeCycleCirculantSet_iff_val hn]
          by_cases hge : 2 * n + 1 ≤ d.val
          · have hrv_lt : d.val - sv < 4 * n + 1 := by dsimp only [sv]; split_ifs <;> omega
            have hsub : d - s₀ = ((d.val - sv : ℕ) : ZMod (4 * n + 1)) := by
              rw [zmod_sub_eq_iff_val_add, hs₀_val, ZMod.val_natCast_of_lt hrv_lt]
              dsimp only [sv]; split_ifs <;> omega
            rw [hsub, ZMod.val_natCast_of_lt hrv_lt]
            dsimp only [sv]; split_ifs <;> omega
          · have hrv_lt : d.val + (4 * n + 1) - sv < 4 * n + 1 := by
              dsimp only [sv]; split_ifs <;> omega
            have hsub : d - s₀ = ((d.val + (4 * n + 1) - sv : ℕ) : ZMod (4 * n + 1)) := by
              rw [zmod_sub_eq_iff_val_add, hs₀_val, ZMod.val_natCast_of_lt hrv_lt]
              dsimp only [sv]; split_ifs <;> omega
            rw [hsub, ZMod.val_natCast_of_lt hrv_lt]
            dsimp only [sv]; split_ifs <;> omega
      refine ⟨s₀, hs₀_mem, fun s' ⟨hs'S, hs'R⟩ ↦ ZMod.val_injective _ ?_⟩
      have hr₀ := hs₀_mem.2
      have hS₀ := hs₀_mem.1
      rw [mem_completeOddCirculantSet_iff_val] at hS₀ hs'S
      rw [mem_completeCycleCirculantSet_iff_val hn] at hr₀ hs'R
      have hadd₀ := (zmod_sub_eq_iff_val_add d s₀ (d - s₀)).mp rfl
      have hadd' := (zmod_sub_eq_iff_val_add d s' (d - s')).mp rfl
      omega

/-- For every `n : ℕ`, `circulantGraph (completeOddCirculantSet n)` and
`circulantGraph (completeCycleCirculantSet n)` form a graphical pair under identity labelings on
`ZMod (4 * n + 1)`. -/
theorem isGraphicalPair_completeOddCirculant (n : ℕ) :
    IsGraphicalPair (circulantGraph (completeOddCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeCycleCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1))) :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeOddCirculant n)).1

/-- For every `n : ℕ`, the graphical product digraph of
`circulantGraph (completeOddCirculantSet n)` and `circulantGraph (completeCycleCirculantSet n)`
under identity labelings is loopless. -/
theorem isLoopless_completeOddCirculant (n : ℕ) :
    (graphicalProductDigraph (circulantGraph (completeOddCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeCycleCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))).IsLoopless :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeOddCirculant n)).2.1

/-- For every `n : ℕ`, the graphical matrix product of
`circulantGraph (completeOddCirculantSet n)` and `circulantGraph (completeCycleCirculantSet n)`
under identity labelings is the complete graph `⊤` on `ZMod (4 * n + 1)`. -/
theorem graphicalMatrixProduct_completeOddCirculant (n : ℕ) :
    graphicalMatrixProduct (circulantGraph (completeOddCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeCycleCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1))) = ⊤ :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeOddCirculant n)).2.2.1

/-- For every `n : ℕ`, the `ℕ`-adjacency matrices of `circulantGraph (completeOddCirculantSet n)`
and `circulantGraph (completeCycleCirculantSet n)` multiply to the adjacency matrix of `⊤` on
`ZMod (4 * n + 1)`. -/
theorem classicalAdjMatrix_mul_completeOddCirculant (n : ℕ) :
    classicalAdjMatrix ℕ (circulantGraph (completeOddCirculantSet n)) *
      classicalAdjMatrix ℕ (circulantGraph (completeCycleCirculantSet n)) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod (4 * n + 1))) :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeOddCirculant n)).2.2.2

/-- Every complete graph `⊤ : SimpleGraph (Fin (4 * n + 1))` is MPF. -/
theorem isMPF_completeGraph_four_mul_add_one (n : ℕ) :
    IsMPF (⊤ : SimpleGraph (Fin (4 * n + 1))) := by
  let iso : (⊤ : SimpleGraph (Fin (4 * n + 1))) ≃g (⊤ : SimpleGraph (ZMod (4 * n + 1))) :=
    { toEquiv := (ZMod.finEquiv (4 * n + 1)).toEquiv, map_rel_iff' := by simp }
  rw [iso_isMPF_iff iso, isMPF_iff_exists_mul_classicalAdjMatrix]
  exact ⟨circulantGraph (completeOddCirculantSet n),
    circulantGraph (completeCycleCirculantSet n),
    classicalAdjMatrix_mul_completeOddCirculant n⟩

/-- Literal `k = 0, ..., n - 1` connection set $\pm\{2k - 1 \mid 0 \le k < n\}$ in
`ZMod (4 * n + 1)`. -/
def completeOddCirculantSetLiteral (n : ℕ) : Set (ZMod (4 * n + 1)) :=
  {x | ∃ k < n,
    x = (2 * (k : ZMod (4 * n + 1)) - 1) ∨ x = -(2 * (k : ZMod (4 * n + 1)) - 1)}

/-- Definitional unfolding of `completeOddCirculantSetLiteral`. -/
lemma completeOddCirculantSetLiteral_def (n : ℕ) :
    completeOddCirculantSetLiteral n =
      {x | ∃ k < n,
        x = (2 * (k : ZMod (4 * n + 1)) - 1) ∨ x = -(2 * (k : ZMod (4 * n + 1)) - 1)} := by rfl

/-- Membership characterization for `completeOddCirculantSetLiteral`. -/
@[simp, grind =]
theorem mem_completeOddCirculantSetLiteral_iff {n : ℕ} {x : ZMod (4 * n + 1)} :
    x ∈ completeOddCirculantSetLiteral n ↔
      ∃ k < n,
        x = (2 * (k : ZMod (4 * n + 1)) - 1) ∨ x = -(2 * (k : ZMod (4 * n + 1)) - 1) := .rfl

/-- Decidable membership in `completeOddCirculantSetLiteral`. -/
instance instDecidableMemCompleteOddCirculantSetLiteral (n : ℕ) :
    DecidablePred (· ∈ completeOddCirculantSetLiteral n) :=
  fun x ↦ inferInstanceAs (Decidable
    (∃ k < n,
      x = (2 * (k : ZMod (4 * n + 1)) - 1) ∨ x = -(2 * (k : ZMod (4 * n + 1)) - 1)))

/-- At `n = 2` (`ZMod 9`), `completeOddCirculantSetLiteral 2` collapses to `{1, 8}` because `k = 0`
(`-1`) and `k = 1` (`+1`) differ only by a sign. -/
theorem completeOddCirculantSetLiteral_two :
    completeOddCirculantSetLiteral 2 = ({1, 8} : Set (ZMod 9)) := by
  ext x
  simp only [mem_completeOddCirculantSetLiteral_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- At `n = 2`, `circulantGraph (completeOddCirculantSetLiteral 2)` is `2`-regular rather than
`4`-regular. -/
theorem isRegularOfDegree_completeOddCirculantLiteral_two :
    (circulantGraph (completeOddCirculantSetLiteral 2)).IsRegularOfDegree 2 := by
  intro v; revert v; decide

/-- At `n = 2`, the graphical matrix product of `circulantGraph (completeOddCirculantSetLiteral 2)`
with `circulantGraph (completeCycleCirculantSet 2)` is `4`-regular rather than `8`-regular. -/
theorem isRegularOfDegree_product_completeOddCirculantLiteral_two :
    (graphicalMatrixProduct (circulantGraph (completeOddCirculantSetLiteral 2))
      (Equiv.refl (ZMod 9))
      (circulantGraph (completeCycleCirculantSet 2))
      (Equiv.refl (ZMod 9))).IsRegularOfDegree 4 := by
  intro v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp only [graphicalMatrixProduct_adj, matrixProductAdj_apply_eq_card_filter, relabel_refl]
  revert v; decide

/-- At `n = 2`, the graphical matrix product using `completeOddCirculantSetLiteral 2` is not equal
to the complete graph `⊤` on `ZMod 9`. -/
theorem graphicalMatrixProduct_completeOddCirculantLiteral_two_ne_top :
    graphicalMatrixProduct (circulantGraph (completeOddCirculantSetLiteral 2))
      (Equiv.refl (ZMod 9))
      (circulantGraph (completeCycleCirculantSet 2))
      (Equiv.refl (ZMod 9)) ≠ ⊤ := by
  intro htop
  have hadj := congrArg (fun G : SimpleGraph (ZMod 9) ↦ G.Adj 0 1) htop
  simp only [graphicalMatrixProduct_adj, matrixProductAdj_apply_eq_card_filter, relabel_refl,
    SimpleGraph.top_adj] at hadj
  revert hadj; decide

end OddAndCycleCirculantFamily

/-! ### 3. Complete Classification of MPF Complete Graphs -/

section CompleteGraphClassification

/-- For `1 ≤ n`, the complete graph `(⊤ : SimpleGraph (Fin n))` is MPF if and only if
`n = 4 * k + 1` for some `k : ℕ`. -/
theorem isMPF_completeGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsMPF (⊤ : SimpleGraph (Fin n)) ↔ ∃ k : ℕ, n = 4 * k + 1 := by
  refine ⟨fun hMPF ↦ ?_, ?_⟩
  · have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hm : 1 ≤ n / 2 := by omega
      let iso : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin (2 * (n / 2)))) :=
        { toEquiv := finCongr (by omega), map_rel_iff' := by simp }
      exact False.elim (not_isMPF_completeGraph_even hm ((iso_isMPF_iff iso).mp hMPF))
    · exact ⟨n / 4, by omega⟩
    · have hm : 1 ≤ n / 2 := by omega
      let iso : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin (2 * (n / 2)))) :=
        { toEquiv := finCongr (by omega), map_rel_iff' := by simp }
      exact False.elim (not_isMPF_completeGraph_even hm ((iso_isMPF_iff iso).mp hMPF))
    · let iso : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin (4 * (n / 4) + 3))) :=
        { toEquiv := finCongr (by omega), map_rel_iff' := by simp }
      exact False.elim (not_isMPF_completeGraph_four_mul_add_three (n / 4)
        ((iso_isMPF_iff iso).mp hMPF))
  · rintro ⟨k, rfl⟩
    exact isMPF_completeGraph_four_mul_add_one k

/-- On any nonempty finite vertex type `V`, `(⊤ : SimpleGraph V)` is MPF if and only if
`Fintype.card V = 4 * k + 1` for some `k : ℕ`. -/
theorem isMPF_top_iff {V : Type*} [Fintype V] [Nonempty V] :
    IsMPF (⊤ : SimpleGraph V) ↔ ∃ k : ℕ, Fintype.card V = 4 * k + 1 := by
  let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }
  rw [iso_isMPF_iff iso, isMPF_completeGraph_iff Fintype.card_pos]

end CompleteGraphClassification

/-! ### 4. $(4, n)$-Regular Cayley Factorization for Even $n$ and Second $K_9$ Example -/

section EvenFourRegularFamily

/-- Four-element consecutive connection set $\{\pm 2n, \pm(2n - 1)\}$ in `ZMod (4 * n + 1)`. -/
def completeFourRegCirculantSet (n : ℕ) : Set (ZMod (4 * n + 1)) :=
  {(2 * n : ZMod (4 * n + 1)), -(2 * n : ZMod (4 * n + 1)),
    ((2 * n - 1 : ℕ) : ZMod (4 * n + 1)), -((2 * n - 1 : ℕ) : ZMod (4 * n + 1))}

/-- Definitional unfolding of `completeFourRegCirculantSet`. -/
lemma completeFourRegCirculantSet_def (n : ℕ) :
    completeFourRegCirculantSet n =
      {(2 * n : ZMod (4 * n + 1)), -(2 * n : ZMod (4 * n + 1)),
        ((2 * n - 1 : ℕ) : ZMod (4 * n + 1)), -((2 * n - 1 : ℕ) : ZMod (4 * n + 1))} := by rfl

/-- Membership characterization for `completeFourRegCirculantSet`. -/
@[simp, grind =]
theorem mem_completeFourRegCirculantSet_iff {n : ℕ} {x : ZMod (4 * n + 1)} :
    x ∈ completeFourRegCirculantSet n ↔
      x = (2 * n : ZMod (4 * n + 1)) ∨ x = -(2 * n : ZMod (4 * n + 1)) ∨
        x = ((2 * n - 1 : ℕ) : ZMod (4 * n + 1)) ∨
        x = -((2 * n - 1 : ℕ) : ZMod (4 * n + 1)) := by
  simp [completeFourRegCirculantSet_def]

/-- Decidable membership in `completeFourRegCirculantSet`. -/
instance instDecidableMemCompleteFourRegCirculantSet (n : ℕ) :
    DecidablePred (· ∈ completeFourRegCirculantSet n) :=
  fun x ↦ by rw [completeFourRegCirculantSet_def]; exact inferInstance

/-- Step-`4` connection set $\{\pm(2 + 4k) \mid 0 \le k < n / 2\}$ in `ZMod (4 * n + 1)`. -/
def completeStepFourCirculantSet (n : ℕ) : Set (ZMod (4 * n + 1)) :=
  {x | ∃ k < n / 2,
    x = ((2 + 4 * k : ℕ) : ZMod (4 * n + 1)) ∨ x = -((2 + 4 * k : ℕ) : ZMod (4 * n + 1))}

/-- Definitional unfolding of `completeStepFourCirculantSet`. -/
lemma completeStepFourCirculantSet_def (n : ℕ) :
    completeStepFourCirculantSet n =
      {x | ∃ k < n / 2,
        x = ((2 + 4 * k : ℕ) : ZMod (4 * n + 1)) ∨
          x = -((2 + 4 * k : ℕ) : ZMod (4 * n + 1))} := by rfl

/-- Membership characterization for `completeStepFourCirculantSet`. -/
@[simp, grind =]
theorem mem_completeStepFourCirculantSet_iff {n : ℕ} {x : ZMod (4 * n + 1)} :
    x ∈ completeStepFourCirculantSet n ↔
      ∃ k < n / 2,
        x = ((2 + 4 * k : ℕ) : ZMod (4 * n + 1)) ∨
          x = -((2 + 4 * k : ℕ) : ZMod (4 * n + 1)) := .rfl

/-- Decidable membership in `completeStepFourCirculantSet`. -/
instance instDecidableMemCompleteStepFourCirculantSet (n : ℕ) :
    DecidablePred (· ∈ completeStepFourCirculantSet n) :=
  fun x ↦ inferInstanceAs (Decidable
    (∃ k < n / 2,
      x = ((2 + 4 * k : ℕ) : ZMod (4 * n + 1)) ∨
        x = -((2 + 4 * k : ℕ) : ZMod (4 * n + 1))))

private lemma mem_completeFourRegCirculantSet_iff_val {n : ℕ} (hn : 1 ≤ n)
    (x : ZMod (4 * n + 1)) :
    x ∈ completeFourRegCirculantSet n ↔ 2 * n - 1 ≤ x.val ∧ x.val ≤ 2 * n + 2 := by
  have hcast : (2 * n : ZMod (4 * n + 1)) = ((2 * n : ℕ) : ZMod (4 * n + 1)) := by norm_cast
  rw [mem_completeFourRegCirculantSet_iff, hcast]
  have hv1 : (((2 * n : ℕ) : ZMod (4 * n + 1))).val = 2 * n := ZMod.val_natCast_of_lt (by omega)
  have hv2 : (-((2 * n : ℕ) : ZMod (4 * n + 1))).val = 2 * n + 1 := by
    rw [zmod_val_neg_natCast (by omega) (by omega)]; omega
  have hv3 : (((2 * n - 1 : ℕ) : ZMod (4 * n + 1))).val = 2 * n - 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hv4 : (-((2 * n - 1 : ℕ) : ZMod (4 * n + 1))).val = 2 * n + 2 := by
    rw [zmod_val_neg_natCast (by omega) (by omega)]; omega
  rw [← (ZMod.val_injective (4 * n + 1)).eq_iff, ← (ZMod.val_injective (4 * n + 1)).eq_iff,
    ← (ZMod.val_injective (4 * n + 1)).eq_iff, ← (ZMod.val_injective (4 * n + 1)).eq_iff,
    hv1, hv2, hv3, hv4]
  omega

private lemma mem_completeStepFourCirculantSet_iff_val {n m : ℕ} (hnm : n = 2 * m) (hm : 1 ≤ m)
    (x : ZMod (4 * n + 1)) :
    x ∈ completeStepFourCirculantSet n ↔
      (2 ≤ x.val ∧ x.val ≤ 4 * m - 2 ∧ x.val % 4 = 2) ∨
        (4 * m + 3 ≤ x.val ∧ x.val ≤ 8 * m - 1 ∧ x.val % 4 = 3) := by
  rw [mem_completeStepFourCirculantSet_iff, show n / 2 = m by omega]
  have hxlt := x.val_lt
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]
      exact .inl ⟨by omega, by omega, by omega⟩
    · rw [zmod_val_neg_natCast (by omega) (by omega)]
      exact .inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩)
    · refine ⟨x.val / 4, by omega, .inl (ZMod.val_injective _ ?_)⟩
      rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · refine ⟨(8 * m - 1 - x.val) / 4, by omega, .inr (ZMod.val_injective _ ?_)⟩
      rw [zmod_val_neg_natCast (by omega) (by omega)]; omega

private lemma zero_notMem_completeFourRegCirculantSet {n : ℕ} (hn : 1 ≤ n) :
    (0 : ZMod (4 * n + 1)) ∉ completeFourRegCirculantSet n := by
  rw [mem_completeFourRegCirculantSet_iff_val hn, ZMod.val_zero]; omega

private lemma neg_mem_completeFourRegCirculantSet {n : ℕ} {x : ZMod (4 * n + 1)}
    (hx : x ∈ completeFourRegCirculantSet n) : -x ∈ completeFourRegCirculantSet n := by
  rw [mem_completeFourRegCirculantSet_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inl (neg_neg _)
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl (neg_neg _)))

private lemma zero_notMem_completeStepFourCirculantSet {n : ℕ} (heven : Even n) :
    (0 : ZMod (4 * n + 1)) ∉ completeStepFourCirculantSet n := by
  obtain ⟨m, hm⟩ := heven
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hm, completeStepFourCirculantSet_def]
  · rw [mem_completeStepFourCirculantSet_iff_val (by omega) (Nat.pos_of_ne_zero hm0),
      ZMod.val_zero]
    omega

private lemma neg_mem_completeStepFourCirculantSet {n : ℕ} {x : ZMod (4 * n + 1)}
    (hx : x ∈ completeStepFourCirculantSet n) : -x ∈ completeStepFourCirculantSet n := by
  rcases hx with ⟨k, hk, rfl | rfl⟩
  · exact ⟨k, hk, .inr rfl⟩
  · exact ⟨k, hk, .inl (neg_neg _)⟩

/-- For every `1 ≤ n`, `circulantGraph (completeFourRegCirculantSet n)` is `4`-regular. -/
theorem isRegularOfDegree_completeFourRegCirculant {n : ℕ} (hn : 1 ≤ n) :
    (circulantGraph (completeFourRegCirculantSet n)).IsRegularOfDegree 4 := by
  refine isRegularOfDegree_circulantGraph_of_equiv (zero_notMem_completeFourRegCirculantSet hn)
    neg_mem_completeFourRegCirculantSet
    (fun i : Fin 4 ↦ ((2 * n - 1 + i.val : ℕ) : ZMod (4 * n + 1)))
    (fun i ↦ ?_) (fun i₁ i₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_completeFourRegCirculantSet_iff_val hn, ZMod.val_natCast_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  · have hval := congrArg ZMod.val heq
    beta_reduce at hval
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  · rw [mem_completeFourRegCirculantSet_iff_val hn] at hx
    refine ⟨⟨x.val - (2 * n - 1), by omega⟩, ZMod.val_injective _ ?_⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt (by omega)]; omega

/-- For every even `n : ℕ`, `circulantGraph (completeStepFourCirculantSet n)` is `n`-regular. -/
theorem isRegularOfDegree_completeStepFourCirculant {n : ℕ} (heven : Even n) :
    (circulantGraph (completeStepFourCirculantSet n)).IsRegularOfDegree n := by
  obtain ⟨m, hm_eq⟩ := heven
  have hnm : n = 2 * m := by omega
  rcases eq_or_ne m 0 with rfl | hm0
  · subst hnm
    exact isRegularOfDegree_circulantGraph_of_equiv
      (zero_notMem_completeStepFourCirculantSet Even.zero) neg_mem_completeStepFourCirculantSet
      Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)
      (fun x hx ↦ by simp [completeStepFourCirculantSet_def] at hx)
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    refine isRegularOfDegree_circulantGraph_of_equiv
      (zero_notMem_completeStepFourCirculantSet ⟨m, hm_eq⟩) neg_mem_completeStepFourCirculantSet
      (fun i : Fin n ↦
        if i.val < m then ((2 + 4 * i.val : ℕ) : ZMod (4 * n + 1))
        else ((8 * m - 1 - 4 * (i.val - m) : ℕ) : ZMod (4 * n + 1)))
      (fun i ↦ ?_) (fun i₁ i₂ heq ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_completeStepFourCirculantSet_iff_val hnm hm]
      split_ifs with hlt <;> rw [ZMod.val_natCast_of_lt (by omega)]
      · exact .inl ⟨by omega, by omega, by omega⟩
      · exact .inr ⟨by omega, by omega, by omega⟩
    · have hval := congrArg ZMod.val heq
      beta_reduce at hval
      split_ifs at hval with h1 h2 h2 <;>
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    · rw [mem_completeStepFourCirculantSet_iff_val hnm hm] at hx
      rcases hx with ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩
      · refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        dsimp only
        split_ifs with hlt
        · apply ZMod.val_injective; rw [ZMod.val_natCast_of_lt (by omega)]; omega
        · omega
      · refine ⟨⟨m + (8 * m - 1 - x.val) / 4, by omega⟩, ?_⟩
        dsimp only
        split_ifs with hlt
        · omega
        · apply ZMod.val_injective; rw [ZMod.val_natCast_of_lt (by omega)]; omega

private lemma matrixProductAdj_completeFourRegCirculant {n : ℕ} (heven : Even n) :
    matrixProductAdj (circulantGraph (completeFourRegCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeStepFourCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1))) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod (4 * n + 1))) := by
  obtain ⟨m, hm_eq⟩ := heven
  have hnm : n = 2 * m := by omega
  rcases eq_or_ne m 0 with rfl | hm0
  · exact matrixProductAdj_eq_top_of_card_le_one (by rw [ZMod.card]; omega) _ _
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hn : 1 ≤ n := by omega
    refine matrixProductAdj_circulantGraph_eq_top
      (zero_notMem_completeFourRegCirculantSet hn) neg_mem_completeFourRegCirculantSet
      (zero_notMem_completeStepFourCirculantSet ⟨m, hm_eq⟩) neg_mem_completeStepFourCirculantSet
      (fun {s r} hs hr hsr ↦ ?_) (fun d hd ↦ ?_)
    · have hsR : s ∈ completeStepFourCirculantSet n :=
        (eq_neg_of_add_eq_zero_left hsr) ▸ neg_mem_completeStepFourCirculantSet hr
      rw [mem_completeFourRegCirculantSet_iff_val hn] at hs
      rw [mem_completeStepFourCirculantSet_iff_val hnm hm] at hsR
      omega
    · have hd0 : d.val ≠ 0 := fun h0 ↦ hd (ZMod.val_injective _ (h0.trans ZMod.val_zero.symm))
      have hdlt := d.val_lt
      let sv : ℕ := if (d.val + 2) % 4 = 3 then 4 * m - 1 else 4 * m + (d.val + 2) % 4
      have hsv_lt : sv < 4 * n + 1 := by dsimp only [sv]; split_ifs <;> omega
      let s₀ : ZMod (4 * n + 1) := (sv : ZMod (4 * n + 1))
      have hs₀_val : s₀.val = sv := ZMod.val_natCast_of_lt hsv_lt
      have hs₀_mem :
          s₀ ∈ completeFourRegCirculantSet n ∧ d - s₀ ∈ completeStepFourCirculantSet n := by
        refine ⟨?_, ?_⟩
        · rw [mem_completeFourRegCirculantSet_iff_val hn, hs₀_val]
          dsimp only [sv]; split_ifs <;> omega
        · rw [mem_completeStepFourCirculantSet_iff_val hnm hm]
          by_cases hge : 4 * m + 1 ≤ d.val
          · left
            have hrv_lt : d.val - sv < 4 * n + 1 := by dsimp only [sv]; split_ifs <;> omega
            have hsub : d - s₀ = ((d.val - sv : ℕ) : ZMod (4 * n + 1)) := by
              rw [zmod_sub_eq_iff_val_add, hs₀_val, ZMod.val_natCast_of_lt hrv_lt]
              dsimp only [sv]; split_ifs <;> omega
            rw [hsub, ZMod.val_natCast_of_lt hrv_lt]
            dsimp only [sv]; split_ifs <;> omega
          · right
            have hrv_lt : d.val + (4 * n + 1) - sv < 4 * n + 1 := by
              dsimp only [sv]; split_ifs <;> omega
            have hsub : d - s₀ = ((d.val + (4 * n + 1) - sv : ℕ) : ZMod (4 * n + 1)) := by
              rw [zmod_sub_eq_iff_val_add, hs₀_val, ZMod.val_natCast_of_lt hrv_lt]
              dsimp only [sv]; split_ifs <;> omega
            rw [hsub, ZMod.val_natCast_of_lt hrv_lt]
            dsimp only [sv]; split_ifs <;> omega
      refine ⟨s₀, hs₀_mem, fun s' ⟨hs'S, hs'R⟩ ↦ ZMod.val_injective _ ?_⟩
      have hr₀ := hs₀_mem.2
      have hS₀ := hs₀_mem.1
      rw [mem_completeFourRegCirculantSet_iff_val hn] at hS₀ hs'S
      rw [mem_completeStepFourCirculantSet_iff_val hnm hm] at hr₀ hs'R
      have hadd₀ := (zmod_sub_eq_iff_val_add d s₀ (d - s₀)).mp rfl
      have hadd' := (zmod_sub_eq_iff_val_add d s' (d - s')).mp rfl
      omega

/-- For every even `n : ℕ`, `circulantGraph (completeFourRegCirculantSet n)` and
`circulantGraph (completeStepFourCirculantSet n)` form a graphical pair under identity labelings on
`ZMod (4 * n + 1)`. -/
theorem isGraphicalPair_completeFourRegCirculant {n : ℕ} (heven : Even n) :
    IsGraphicalPair (circulantGraph (completeFourRegCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeStepFourCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1))) :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeFourRegCirculant heven)).1

/-- For every even `n : ℕ`, the graphical product digraph of
`circulantGraph (completeFourRegCirculantSet n)` and
`circulantGraph (completeStepFourCirculantSet n)` under identity labelings is loopless. -/
theorem isLoopless_completeFourRegCirculant {n : ℕ} (heven : Even n) :
    (graphicalProductDigraph (circulantGraph (completeFourRegCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeStepFourCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))).IsLoopless :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeFourRegCirculant heven)).2.1

/-- For every even `n : ℕ`, the graphical matrix product of
`circulantGraph (completeFourRegCirculantSet n)` and
`circulantGraph (completeStepFourCirculantSet n)` under identity labelings is `⊤` on
`ZMod (4 * n + 1)`. -/
theorem graphicalMatrixProduct_completeFourRegCirculant {n : ℕ} (heven : Even n) :
    graphicalMatrixProduct (circulantGraph (completeFourRegCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1)))
      (circulantGraph (completeStepFourCirculantSet n))
      (Equiv.refl (ZMod (4 * n + 1))) = ⊤ :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeFourRegCirculant heven)).2.2.1

/-- For every even `n : ℕ`, the `ℕ`-adjacency matrices of
`circulantGraph (completeFourRegCirculantSet n)` and
`circulantGraph (completeStepFourCirculantSet n)` multiply to the adjacency matrix of `⊤`. -/
theorem classicalAdjMatrix_mul_completeFourRegCirculant {n : ℕ} (heven : Even n) :
    classicalAdjMatrix ℕ (circulantGraph (completeFourRegCirculantSet n)) *
      classicalAdjMatrix ℕ (circulantGraph (completeStepFourCirculantSet n)) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod (4 * n + 1))) :=
  (graphicalPair_and_product_eq_top_of_matrixProductAdj
    (matrixProductAdj_completeFourRegCirculant heven)).2.2.2

/-- At `n = 2`, `completeFourRegCirculantSet 2` equals `{3, 4, 5, 6}` in `ZMod 9`. -/
theorem completeFourRegCirculantSet_two :
    completeFourRegCirculantSet 2 = ({3, 4, 5, 6} : Set (ZMod 9)) := by
  ext x
  simp only [mem_completeFourRegCirculantSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- At `n = 2`, `completeStepFourCirculantSet 2` equals `{2, 7}` in `ZMod 9`. -/
theorem completeStepFourCirculantSet_two :
    completeStepFourCirculantSet 2 = ({2, 7} : Set (ZMod 9)) := by
  ext x
  simp only [mem_completeStepFourCirculantSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Second displayed $K_9$ factorization on `ZMod 9`: `circulantGraph {3, 4, 5, 6}` and
`circulantGraph {2, 7}` form a loopless graphical pair whose graphical matrix product is `⊤` and
whose second factor is isomorphic to `cycleGraph 9`. -/
theorem graphicalMatrixProduct_exampleNineSecond :
    IsGraphicalPair (circulantGraph ({3, 4, 5, 6} : Set (ZMod 9))) (Equiv.refl (ZMod 9))
      (circulantGraph ({2, 7} : Set (ZMod 9))) (Equiv.refl (ZMod 9)) ∧
    (graphicalProductDigraph (circulantGraph ({3, 4, 5, 6} : Set (ZMod 9))) (Equiv.refl (ZMod 9))
      (circulantGraph ({2, 7} : Set (ZMod 9))) (Equiv.refl (ZMod 9))).IsLoopless ∧
    graphicalMatrixProduct (circulantGraph ({3, 4, 5, 6} : Set (ZMod 9))) (Equiv.refl (ZMod 9))
      (circulantGraph ({2, 7} : Set (ZMod 9))) (Equiv.refl (ZMod 9)) = ⊤ ∧
    Nonempty (circulantGraph ({2, 7} : Set (ZMod 9)) ≃g cycleGraph 9) := by
  have heven2 : Even (2 : ℕ) := ⟨1, rfl⟩
  rw [← completeFourRegCirculantSet_two, ← completeStepFourCirculantSet_two]
  exact ⟨isGraphicalPair_completeFourRegCirculant heven2,
    isLoopless_completeFourRegCirculant heven2,
    graphicalMatrixProduct_completeFourRegCirculant heven2,
    completeStepFourCirculantSet_two ▸
      nonempty_circulantGraph_pair_iso_cycleGraph (c := 5) (by omega) (by decide) (by decide)⟩

/-- As labeled simple graphs on `ZMod 9`, `circulantGraph {3, 4, 5, 6}` and
`exampleNineOddCirculant` are distinct. -/
theorem circulantGraph_three_four_five_six_ne_exampleNineOddCirculant :
    circulantGraph ({3, 4, 5, 6} : Set (ZMod 9)) ≠ exampleNineOddCirculant := by
  intro heq
  have hadj := congrArg (fun G : SimpleGraph (ZMod 9) ↦ G.Adj 0 1) heq
  simp only [circulantGraph_adj, exampleNineOddCirculant_adj] at hadj
  revert hadj; decide

/-- Multiplication by the unit `7 : ZMod 9` (`4 * 7 = 1`) induces a simultaneous graph isomorphism
from `circulantGraph {3, 4, 5, 6}` to `exampleNineOddCirculant` and from `circulantGraph {2, 7}` to
`exampleNineCycleCirculant`. -/
theorem nonempty_circulantGraph_three_four_five_six_iso_exampleNineOddCirculant :
    Nonempty (circulantGraph ({3, 4, 5, 6} : Set (ZMod 9)) ≃g exampleNineOddCirculant) ∧
      Nonempty (circulantGraph ({2, 7} : Set (ZMod 9)) ≃g exampleNineCycleCirculant) := by
  let mulSeven : ZMod 9 ≃ ZMod 9 :=
    { toFun := (7 * ·), invFun := (4 * ·), left_inv := by decide, right_inv := by decide }
  refine ⟨⟨{ toEquiv := mulSeven, map_rel_iff' := fun {x y} ↦ ?_ }⟩,
    ⟨{ toEquiv := mulSeven, map_rel_iff' := fun {x y} ↦ ?_ }⟩⟩
  · change exampleNineOddCirculant.Adj (7 * x) (7 * y) ↔ _
    revert x y; decide
  · change exampleNineCycleCirculant.Adj (7 * x) (7 * y) ↔ _
    revert x y; decide

/-- In `ZMod 9`, the prose set `{4, -4, 5, -5}` equals `{4, 5}`, so its circulant graph is
`2`-regular rather than the `4`-regular graph `circulantGraph {3, 4, 5, 6}`. -/
theorem isRegularOfDegree_circulantGraph_pm_four_five_zmod_nine :
    ({(4 : ZMod 9), -4, 5, -5} : Set (ZMod 9)) = {4, 5} ∧
      (circulantGraph ({(4 : ZMod 9), -4, 5, -5} : Set (ZMod 9))).IsRegularOfDegree 2 := by
  refine ⟨?_, fun v ↦ by revert v; decide⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- In `ZMod 9`, pairing the prose circulant graph `circulantGraph {4, -4, 5, -5}` with
`circulantGraph {2, -2}` does not yield `⊤` (`K_9`). -/
theorem graphicalMatrixProduct_circulantGraph_pm_four_five_zmod_nine_ne_top :
    graphicalMatrixProduct (circulantGraph ({(4 : ZMod 9), -4, 5, -5} : Set (ZMod 9)))
      (Equiv.refl (ZMod 9))
      (circulantGraph ({(2 : ZMod 9), -2} : Set (ZMod 9)))
      (Equiv.refl (ZMod 9)) ≠ ⊤ := by
  intro htop
  have hadj := congrArg (fun G : SimpleGraph (ZMod 9) ↦ G.Adj 0 1) htop
  simp only [graphicalMatrixProduct_adj, matrixProductAdj_apply_eq_card_filter, relabel_refl,
    SimpleGraph.top_adj] at hadj
  revert hadj; decide

/-- For every `n ≥ 4`, the `4`-regular factor `circulantGraph (completeFourRegCirculantSet n)` is
not isomorphic to the `(2 * n)`-regular factor `circulantGraph (completeOddCirculantSet n)`. -/
theorem isEmpty_completeFourRegCirculant_iso_completeOddCirculant {n : ℕ} (hn4 : 4 ≤ n) :
    IsEmpty (circulantGraph (completeFourRegCirculantSet n) ≃g
      circulantGraph (completeOddCirculantSet n)) := by
  refine ⟨fun iso ↦ ?_⟩
  have hdeg4 := isRegularOfDegree_completeFourRegCirculant (by omega) (0 : ZMod (4 * n + 1))
  have hdeg2n := isRegularOfDegree_completeOddCirculant n (iso 0)
  have heq := iso.degree_eq 0
  omega

/-- For every `1 ≤ n`, the `4`-regular factor `circulantGraph (completeFourRegCirculantSet n)` is
not isomorphic to the `2`-regular factor `circulantGraph (completeCycleCirculantSet n)`. -/
theorem isEmpty_completeFourRegCirculant_iso_completeCycleCirculant {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (circulantGraph (completeFourRegCirculantSet n) ≃g
      circulantGraph (completeCycleCirculantSet n)) := by
  refine ⟨fun iso ↦ ?_⟩
  have hdeg4 := isRegularOfDegree_completeFourRegCirculant hn (0 : ZMod (4 * n + 1))
  have hdeg2 := isRegularOfDegree_completeCycleCirculant hn (iso 0)
  have heq := iso.degree_eq 0
  omega

end EvenFourRegularFamily

/-! ### 5. Regular Factorization Conjecture for $K_{4n+1}$ and Verified Infinite Families -/

section RegularMPFConjecture

/-- Conjecture that for every `1 ≤ n` and every factorization `4 * n = m₁ * m₂` into even numbers
`m₁` and `m₂`, the complete graph `(⊤ : SimpleGraph (Fin (4 * n + 1)))` admits a loopless graphical
matrix product factorization into an `m₁`-regular graph `G` and an `m₂`-regular graph `H`. -/
def CompleteGraphRegularMPFConjecture : Prop :=
  ∀ n m₁ m₂ : ℕ, 1 ≤ n → 4 * n = m₁ * m₂ → Even m₁ → Even m₂ →
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree m₁ ∧
      H.IsRegularOfDegree m₂ ∧
      graphicalMatrixProduct G g H h = ⊤

/-- Definitional unfolding of `CompleteGraphRegularMPFConjecture`. -/
lemma completeGraphRegularMPFConjecture_def :
    CompleteGraphRegularMPFConjecture =
      ∀ n m₁ m₂ : ℕ, 1 ≤ n → 4 * n = m₁ * m₂ → Even m₁ → Even m₂ →
        ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
          (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
          IsGraphicalPair G g H h ∧
          (graphicalProductDigraph G g H h).IsLoopless ∧
          G.IsRegularOfDegree m₁ ∧
          H.IsRegularOfDegree m₂ ∧
          graphicalMatrixProduct G g H h = ⊤ := by rfl

/-- Characterization of `CompleteGraphRegularMPFConjecture`. -/
@[simp, grind =]
theorem completeGraphRegularMPFConjecture_iff :
    CompleteGraphRegularMPFConjecture ↔
      ∀ n m₁ m₂ : ℕ, 1 ≤ n → 4 * n = m₁ * m₂ → Even m₁ → Even m₂ →
        ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
          (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
          IsGraphicalPair G g H h ∧
          (graphicalProductDigraph G g H h).IsLoopless ∧
          G.IsRegularOfDegree m₁ ∧
          H.IsRegularOfDegree m₂ ∧
          graphicalMatrixProduct G g H h = ⊤ := .rfl

private lemma exists_regular_mpf_fin_of_zmod {n m₁ m₂ : ℕ}
    {G₀ H₀ : SimpleGraph (ZMod (4 * n + 1))} [DecidableRel G₀.Adj] [DecidableRel H₀.Adj]
    (hmat₀ : matrixProductAdj G₀ (Equiv.refl (ZMod (4 * n + 1)))
      H₀ (Equiv.refl (ZMod (4 * n + 1))) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod (4 * n + 1))))
    (hregG : G₀.IsRegularOfDegree m₁) (hregH : H₀.IsRegularOfDegree m₂) :
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree m₁ ∧
      H.IsRegularOfDegree m₂ ∧
      graphicalMatrixProduct G g H h = ⊤ := by
  let e : ZMod (4 * n + 1) ≃ Fin (4 * n + 1) := (ZMod.finEquiv (4 * n + 1)).symm.toEquiv
  let G : SimpleGraph (Fin (4 * n + 1)) := relabel G₀ e
  let H : SimpleGraph (Fin (4 * n + 1)) := relabel H₀ e
  have htop_rel : relabel (⊤ : SimpleGraph (ZMod (4 * n + 1))) e =
      (⊤ : SimpleGraph (Fin (4 * n + 1))) := by ext i j; simp
  have hmat : matrixProductAdj G (Equiv.refl (Fin (4 * n + 1)))
      H (Equiv.refl (Fin (4 * n + 1))) =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin (4 * n + 1))) := by
    calc matrixProductAdj G (Equiv.refl (Fin (4 * n + 1))) H (Equiv.refl (Fin (4 * n + 1)))
        = matrixProductAdj G₀ ((Equiv.refl (ZMod (4 * n + 1))).trans e)
            H₀ ((Equiv.refl (ZMod (4 * n + 1))).trans e) := by
          rw [matrixProductAdj_def, matrixProductAdj_def, relabel_refl, relabel_refl,
            Equiv.refl_trans]
      _ = (matrixProductAdj G₀ (Equiv.refl (ZMod (4 * n + 1)))
            H₀ (Equiv.refl (ZMod (4 * n + 1)))).reindex e e :=
          matrixProductAdj_relabel_trans G₀ _ H₀ _ e
      _ = (classicalAdjMatrix ℕ (⊤ : SimpleGraph (ZMod (4 * n + 1)))).reindex e e := by rw [hmat₀]
      _ = classicalAdjMatrix ℕ (relabel (⊤ : SimpleGraph (ZMod (4 * n + 1))) e) :=
          (classicalAdjMatrix_relabel ℕ _ e).symm
      _ = classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin (4 * n + 1))) := by rw [htop_rel]
  obtain ⟨hpair, hloop, hprod, _⟩ := graphicalPair_and_product_eq_top_of_matrixProductAdj hmat
  exact ⟨G, H, inferInstance, inferInstance, Equiv.refl _, Equiv.refl _,
    hpair, hloop, isRegularOfDegree_relabel hregG e, isRegularOfDegree_relabel hregH e, hprod⟩

private lemma exists_regular_mpf_swap {n m₁ m₂ : ℕ}
    (hex : ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj)
      (_ : DecidableRel H.Adj) (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree m₁ ∧
      H.IsRegularOfDegree m₂ ∧
      graphicalMatrixProduct G g H h = ⊤) :
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree m₂ ∧
      H.IsRegularOfDegree m₁ ∧
      graphicalMatrixProduct G g H h = ⊤ := by
  obtain ⟨G, H, hGdec, hHdec, g, h, hpair, hloop, hregG, hregH, hprod⟩ := hex
  refine ⟨H, G, hHdec, hGdec, h, g, hpair.symm, ?_, hregH, hregG, ?_⟩
  · rwa [graphicalProductDigraph_comm hpair.symm]
  · exact (graphicalMatrixProduct_comm H h G g).trans hprod

/-- Unconditional verification of `CompleteGraphRegularMPFConjecture` for `(m₁, m₂) = (2 * n, 2)`
for every `1 ≤ n`. -/
theorem exists_regular_mpf_completeGraph_two_mul_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree (2 * n) ∧
      H.IsRegularOfDegree 2 ∧
      graphicalMatrixProduct G g H h = ⊤ :=
  exists_regular_mpf_fin_of_zmod (matrixProductAdj_completeOddCirculant n)
    (isRegularOfDegree_completeOddCirculant n) (isRegularOfDegree_completeCycleCirculant hn)

/-- Unconditional verification of `CompleteGraphRegularMPFConjecture` for `(m₁, m₂) = (2, 2 * n)`
for every `1 ≤ n`. -/
theorem exists_regular_mpf_completeGraph_two_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree 2 ∧
      H.IsRegularOfDegree (2 * n) ∧
      graphicalMatrixProduct G g H h = ⊤ :=
  exists_regular_mpf_swap (exists_regular_mpf_completeGraph_two_mul_two hn)

/-- Unconditional verification of `CompleteGraphRegularMPFConjecture` for `(m₁, m₂) = (4, n)` for
every even `n` with `1 ≤ n`. -/
theorem exists_regular_mpf_completeGraph_four_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree 4 ∧
      H.IsRegularOfDegree n ∧
      graphicalMatrixProduct G g H h = ⊤ :=
  exists_regular_mpf_fin_of_zmod (matrixProductAdj_completeFourRegCirculant heven)
    (isRegularOfDegree_completeFourRegCirculant hn)
    (isRegularOfDegree_completeStepFourCirculant heven)

/-- Unconditional verification of `CompleteGraphRegularMPFConjecture` for `(m₁, m₂) = (n, 4)` for
every even `n` with `1 ≤ n`. -/
theorem exists_regular_mpf_completeGraph_even_four {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    ∃ (G H : SimpleGraph (Fin (4 * n + 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (g h : Fin (4 * n + 1) ≃ Fin (4 * n + 1)),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      G.IsRegularOfDegree n ∧
      H.IsRegularOfDegree 4 ∧
      graphicalMatrixProduct G g H h = ⊤ :=
  exists_regular_mpf_swap (exists_regular_mpf_completeGraph_four_even hn heven)

end RegularMPFConjecture

end Papers.arxiv_2312_08615
