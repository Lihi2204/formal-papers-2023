module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "$\phi$-$(k,n)$-absorbing
   and $\phi$-$(k,n)$-absorbing primary hyperideals in a krasner $(m,n)$-hyperring",
   arXiv:2305.00364v1, https://arxiv.org/abs/2305.00364. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00364.Defs

import Mathlib.Tactic.FinCases

/-!
# Quotient Weakly Primary Reduction, Annihilation, and Radical Stability

This module formalizes the second part of Section 4 of Mahdi Anbarloei,
"$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in a Krasner
$(m,n)$-hyperring" (`arXiv:2305.00364v1`), together with direct proofs under standard Lean axioms
of the two cited external results on weakly $(k, n)$-absorbing primary hyperideals and radicals.

## Main declarations

- `Papers.arxiv_2305_00364.weaklyAbsorbingPrimary_zeroPrimary_annihilate`: direct proof of the
  annihilation property for $(k, n)$-zero primary tuples of a weakly $(k, n)$-absorbing primary
  hyperideal (Davvaz--Ulucak--Tekir, Theorems 4.9--4.10).
- `Papers.arxiv_2305_00364.isAbsorbingPrimary_succ_of_radical_isAbsorbing`: direct proof that
  a proper hyperideal whose radical is $(k, n)$-absorbing ($k \ge 1$) is
  $(k + 1, n)$-absorbing primary (Hila--Naka--Davvaz, Theorem 4.9).
- `Papers.arxiv_2305_00364.exists_isPhiPrimary_of_not_isAbsorbingPrimary`,
  `Papers.arxiv_2305_00364.not_isAbsorbingPrimary_iff_exists_isPhiPrimary`,
  `Papers.arxiv_2305_00364.not_isAbsorbingPrimary_two_iff_exists_isPhiPrimary22`:
  characterization of non-$(k, n)$-absorbing primary hyperideals via $\phi$-$(k, n)$ primary
  tuples.
- `Papers.arxiv_2305_00364.isPhiAbsorbingPrimary_iff_quotient_weakly`,
  `Papers.arxiv_2305_00364.isPhiAbsorbingPrimary_two_iff_quotient_weakly`,
  `Papers.arxiv_2305_00364.isPhiPrimary_iff_quotient_zeroPrimary`,
  `Papers.arxiv_2305_00364.isPhiPrimary22_iff_quotient_zeroPrimary22`:
  quotient reduction to weakly $(k, n)$-absorbing primary hyperideals and $(k, n)$-zero primary
  tuples.
- `Papers.arxiv_2305_00364.isPhiPrimary_replace_ideal_subset`,
  `Papers.arxiv_2305_00364.isPhiPrimary22_mul_ideal_subset`,
  `Papers.arxiv_2305_00364.isPhiPrimary22_mul_ideal_sq_subset`,
  `Papers.arxiv_2305_00364.isPhiPrimary22_ideal_cube_subset`:
  annihilation into $\phi(Q)$ when replacing entries of a $\phi$-$(k, n)$ primary tuple by
  elements of $Q$.
- `Papers.arxiv_2305_00364.gIter_ideal_subset_of_not_isAbsorbingPrimary`,
  `Papers.arxiv_2305_00364.isAbsorbingPrimary_of_not_gIter_ideal_subset`,
  `Papers.arxiv_2305_00364.radical_eq_phi_radical_of_not_isAbsorbingPrimary`,
  `Papers.arxiv_2305_00364.isPhiAbsorbingPrimary_succ_iff_of_radical_phi_isAbsorbing`:
  power inclusion, radical equality, and lifting criterion.

## Source correspondence

- `main.tex` (`arXiv:2305.00364v1`):
  - Section 4, Theorem 4.9 (`\label{weak}`, L319):
    `isPhiAbsorbingPrimary_two_iff_quotient_weakly`.
  - Section 4, inline remark (L407):
    `exists_isPhiPrimary_of_not_isAbsorbingPrimary`,
    `not_isAbsorbingPrimary_iff_exists_isPhiPrimary`,
    `not_isAbsorbingPrimary_two_iff_exists_isPhiPrimary22`.
  - Section 4, Theorem 4.10 (`\label{weak2}`, L408):
    `isPhiPrimary22_iff_quotient_zeroPrimary22`.
  - Section 4, Theorem 4.11 (`\label{weak3}`, L422):
    `isPhiPrimary22_mul_ideal_subset`, `isPhiPrimary22_mul_ideal_sq_subset`,
    `isPhiPrimary22_ideal_cube_subset`.
  - Section 4, Theorem 4.12 (`\label{kweak}`, L445):
    `isPhiAbsorbingPrimary_iff_quotient_weakly`.
  - Section 4, Theorem 4.13 (`\label{kweak2}`, L466):
    `isPhiPrimary_iff_quotient_zeroPrimary`.
  - Section 4, Theorem 4.14 (`\label{weak4}`, L476):
    `isPhiPrimary_replace_ideal_subset`.
  - Section 4, Theorem 4.15 (`\label{weak5}`, L487):
    `gIter_ideal_subset_of_not_isAbsorbingPrimary`.
  - Section 4, Corollary 4.16 (L494):
    `isAbsorbingPrimary_of_not_gIter_ideal_subset`.
  - Section 4, Corollary 4.17 (`\label{weak6}`, L497):
    `radical_eq_phi_radical_of_not_isAbsorbingPrimary`.
  - Section 4, Corollary 4.18 (L503):
    `isPhiAbsorbingPrimary_succ_iff_of_radical_phi_isAbsorbing`.

## Formalization Notes

Theorems 4.9--4.14 and Corollaries 4.17--4.18 require `φ Q = some P` with `P ≤ Q` so that the
quotient `Q / φ(Q)` is well-defined and the correspondence of hyperideals applies; Theorem 4.13
also generalizes the source's `(m, 2)` typo to `(m, n)`, and Corollary 4.18 requires `1 ≤ k`.
Theorem 4.15 and Corollary 4.16 hold unconditionally for arbitrary `φ` by passing to `Q ⊓ P`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_00364

open Hyperstructure

/-! ### Section 1: Cited External Prerequisites -/

section ExternalPrerequisites

/-- If `I` is a weakly `(k, n)`-absorbing primary hyperideal and `r` is a `(k, n)`-zero primary
tuple of `I`, then replacing any subset `T` of entries of `r` by elements of `I` yields an
iterated product equal to `0`. -/
theorem weaklyAbsorbingPrimary_zeroPrimary_annihilate {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {I : Hyperideal m n R}
    (hI : IsWeaklyAbsorbingPrimary k I) {r : Fin (k * (n - 1) + 1) → R}
    (hr : IsZeroPrimary k I r) (T : Finset (Fin (k * (n - 1) + 1)))
    (q : Fin (k * (n - 1) + 1) → R) (hq : ∀ i ∈ T, q i ∈ I) :
    gIter (m := m) (n := n) k (fun i ↦ if i ∈ T then q i else r i) = 0 := by
  have hI' := isWeaklyAbsorbingPrimary_iff.mp hI
  have hr' := isZeroPrimary_iff.mp hr
  suffices h : ∀ c : ℕ, ∀ (T : Finset (Fin (k * (n - 1) + 1))), T.card = c →
      ∀ (q : Fin (k * (n - 1) + 1) → R), (∀ i ∈ T, q i ∈ I) →
        gIter (m := m) (n := n) k (fun i ↦ if i ∈ T then q i else r i) = 0 from
    h T.card T rfl q hq
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro T hcard q hq
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using hr'.1
    · by_contra hwne
      set w := gIter (m := m) (n := n) k (fun i ↦ if i ∈ T then q i else r i)
      rcases hne with ⟨i₀, hi₀⟩
      have hwI : w ∈ I := by
        refine I.gIter_mem_of_mem i₀ ?_
        simpa [hi₀] using hq i₀ hi₀
      have hy_ex : ∀ i, ∃ y, y ∈ binAdd (m := m) (r i) (q i) :=
        fun i ↦ CanonicalMAryHypergroup.binAdd_nonempty (r i) (q i)
      choose y hy using hy_ex
      let u : Fin (k * (n - 1) + 1) → R := fun i ↦ if i ∈ T then y i else r i
      have hu_eq : gIter (m := m) (n := n) k u = w := by
        dsimp only [w]
        rw [CommKrasnerMNHyperring.gIter_eq_finsetProd,
          CommKrasnerMNHyperring.gIter_eq_finsetProd]
        refine CommKrasnerMNHyperring.finsetProd_eq_of_perturb_zero Finset.univ T
          (Finset.subset_univ T) r q u (fun i hi ↦ by simp [u, hi, hy i])
          (fun i hi ↦ by simp [u, (Finset.mem_sdiff.mp hi).2]) fun B hB ↦ ?_
        rw [← CommKrasnerMNHyperring.gIter_eq_finsetProd]
        exact ih B.card (hcard ▸ Finset.card_lt_card hB) B rfl q
          (fun i hi ↦ hq i (hB.subset hi))
      have hpert : ∀ (J : Hyperideal m n R), I ≤ J →
          ∀ (S : Finset (Fin (k * (n - 1) + 1))) (i : Fin (k * (n - 1) + 1)), i ∈ S →
            ∃ q' ∈ J, u i ∈ binAdd (m := m) (r i) q' := by
        intro J hIJ _ i _
        by_cases hiT : i ∈ T
        · exact ⟨q i, hIJ (hq i hiT), by simp [u, hiT, hy i]⟩
        · exact ⟨0, J.zero_mem, by simp [u, hiT, CanonicalMAryHypergroup.binAdd_zero]⟩
      rcases hI'.2 u (hu_eq ▸ hwne) (hu_eq ▸ hwI) with hfirst | ⟨S, hScard, hSne, hSmem⟩
      · exact hr'.2.1 (I.finsetProd_mem_of_perturb_mem (firstSub k n) r u
          (hpert I le_rfl (firstSub k n)) hfirst)
      · exact hr'.2.2 S hScard hSne (I.radical.finsetProd_mem_of_perturb_mem S r u
          (hpert I.radical I.le_radical S) hSmem)

private lemma card_filter_ge_fin {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ a ≤ i.1).card = N - a := by
  let f : Fin (N - a) → Fin N := fun j ↦ ⟨a + j.1, by have := j.2; omega⟩
  have himg : (Finset.univ : Finset (Fin (N - a))).image f =
      Finset.univ.filter fun i : Fin N ↦ a ≤ i.1 := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj⟩; omega
    · intro hi; exact ⟨⟨i.1 - a, by have := i.2; omega⟩, by dsimp; omega⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    simp only [f, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- If `1 ≤ k` and `Q` is a proper hyperideal whose radical `Q.radical` is `(k, n)`-absorbing,
then `Q` is `(k + 1, n)`-absorbing primary. -/
theorem isAbsorbingPrimary_succ_of_radical_isAbsorbing {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] (hk : 1 ≤ k) {Q : Hyperideal m n R}
    (hQ : Q ≠ ⊤) (hrad : IsAbsorbing k Q.radical) :
    IsAbsorbingPrimary (k + 1) Q := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  have hrad' := isAbsorbing_iff.mp hrad
  rw [isAbsorbingPrimary_iff]
  refine ⟨hQ, fun r hrQ ↦ ?_⟩
  have hmul_eq : (k + 1) * (n - 1) = k * (n - 1) + (n - 1) := Nat.succ_mul k (n - 1)
  have hkmul : (k - 1) * (n - 1) + (n - 1) = k * (n - 1) := by
    calc (k - 1) * (n - 1) + (n - 1)
      _ = (k - 1 + 1) * (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = k * (n - 1) := by rw [Nat.sub_add_cancel hk]
  let tail : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
    Finset.univ.filter fun i ↦ k * (n - 1) ≤ i.1
  let head : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
    Finset.univ.filter fun i ↦ i.1 < k * (n - 1)
  let a : R := CommKrasnerMNHyperring.finsetProd (m := m) (n := n) tail r
  let emb : Fin (k * (n - 1) + 1) → Fin ((k + 1) * (n - 1) + 1) :=
    fun j ↦ ⟨j.1, by have := j.2; omega⟩
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h
    exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let last : Fin (k * (n - 1) + 1) := ⟨k * (n - 1), Nat.lt_succ_self _⟩
  let r' : Fin (k * (n - 1) + 1) → R := fun j ↦ if j = last then a else r (emb j)
  have hr'_eq : gIter (m := m) (n := n) k r' = gIter (m := m) (n := n) (k + 1) r := by
    rw [CommKrasnerMNHyperring.gIter_eq_finsetProd,
      CommKrasnerMNHyperring.gIter_eq_finsetProd]
    have huniv : (Finset.univ : Finset (Fin (k * (n - 1) + 1))) =
        insert last (Finset.univ.erase last) := (Finset.insert_erase (Finset.mem_univ last)).symm
    rw [huniv, CommKrasnerMNHyperring.finsetProd_insert (Finset.notMem_erase last _)]
    have hrlast : r' last = a := by simp [r']
    rw [hrlast]
    have himg : (Finset.univ.erase last).image emb = head := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and, head,
        Finset.mem_filter, emb, last]
      constructor
      · rintro ⟨j, hjne, hjx⟩
        have hjlt := j.2
        have hval : j.1 ≠ k * (n - 1) := fun h ↦ hjne (Fin.ext h)
        have hxj : j.1 = x.1 := congrArg Fin.val hjx
        omega
      · intro hx
        refine ⟨⟨x.1, by omega⟩, ?_, Fin.ext rfl⟩
        intro heq
        have hval : x.1 = k * (n - 1) := congrArg Fin.val heq
        omega
    have herase : CommKrasnerMNHyperring.finsetProd (m := m) (n := n)
        (Finset.univ.erase last) r' =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) head r := by
      rw [← himg, CommKrasnerMNHyperring.finsetProd_image (hemb_inj.injOn)]
      refine CommKrasnerMNHyperring.finsetProd_congr rfl fun j hj ↦ ?_
      simp [r', (Finset.mem_erase.mp hj).1]
    have hdisj : Disjoint tail head := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hth : tail ∪ head = Finset.univ := by
      ext i; simp only [tail, head, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [herase, ← CommKrasnerMNHyperring.finsetProd_union hdisj, hth]
  have hr'rad : gIter (m := m) (n := n) k r' ∈ Q.radical := hr'_eq ▸ Q.le_radical hrQ
  rcases hrad'.2 r' hr'rad with ⟨S', hS'card, hS'mem⟩
  let topIdx : Fin ((k + 1) * (n - 1) + 1) := ⟨(k + 1) * (n - 1), Nat.lt_succ_self _⟩
  have htop_not_first : topIdx ∉ firstSub (k + 1) n := by
    rw [mem_firstSub, Nat.add_sub_cancel]
    dsimp only [topIdx]
    omega
  right
  by_cases hlast : last ∈ S'
  · let S : Finset (Fin ((k + 1) * (n - 1) + 1)) := (S'.erase last).image emb ∪ tail
    have hdisj : Disjoint ((S'.erase last).image emb) tail := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, hj, rfl⟩
      have hjne : j.1 ≠ k * (n - 1) := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hjlt : j.1 < k * (n - 1) := by have := j.2; omega
      have hge : k * (n - 1) ≤ (emb j).1 := (Finset.mem_filter.mp hx2).2
      dsimp [emb] at hge
      omega
    have htail_card : tail.card = n := by
      have hle : k * (n - 1) ≤ (k + 1) * (n - 1) + 1 := by omega
      rw [show tail = Finset.univ.filter (fun i : Fin ((k + 1) * (n - 1) + 1) ↦
          k * (n - 1) ≤ i.1) from rfl, card_filter_ge_fin hle]
      omega
    have hScard : S.card = (k + 1 - 1) * (n - 1) + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hemb_inj,
        Finset.card_erase_of_mem hlast, hS'card, htail_card, Nat.add_sub_cancel k 1]
      omega
    have hSne : S ≠ firstSub (k + 1) n := by
      intro heq
      apply htop_not_first
      rw [← heq]
      refine Finset.mem_union_right _ ?_
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, topIdx]
      omega
    have hSprod : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S' r' := by
      rw [CommKrasnerMNHyperring.finsetProd_union hdisj,
        CommKrasnerMNHyperring.finsetProd_image hemb_inj.injOn,
        CommKrasnerMNHyperring.binMul_comm]
      have herase : CommKrasnerMNHyperring.finsetProd (m := m) (n := n)
          (S'.erase last) (fun j ↦ r (emb j)) =
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (S'.erase last) r' :=
        CommKrasnerMNHyperring.finsetProd_congr rfl fun j hj ↦ by
          simp [r', (Finset.mem_erase.mp hj).1]
      have hrlast : r' last = CommKrasnerMNHyperring.finsetProd (m := m) (n := n) tail r := by
        simp [r', a]
      rw [herase, ← hrlast,
        ← CommKrasnerMNHyperring.finsetProd_insert (Finset.notMem_erase last S'),
        Finset.insert_erase hlast]
    exact ⟨S, hScard, hSne, hSprod ▸ hS'mem⟩
  · let strictTail : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
      Finset.univ.filter fun i ↦ k * (n - 1) + 1 ≤ i.1
    let S : Finset (Fin ((k + 1) * (n - 1) + 1)) := S'.image emb ∪ strictTail
    have hdisj : Disjoint (S'.image emb) strictTail := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, hj, rfl⟩
      have hge : k * (n - 1) + 1 ≤ (emb j).1 := (Finset.mem_filter.mp hx2).2
      have hjlt : j.1 < k * (n - 1) + 1 := j.2
      dsimp [emb] at hge
      omega
    have hst_card : strictTail.card = n - 1 := by
      have hle : k * (n - 1) + 1 ≤ (k + 1) * (n - 1) + 1 := by omega
      rw [show strictTail = Finset.univ.filter (fun i : Fin ((k + 1) * (n - 1) + 1) ↦
          k * (n - 1) + 1 ≤ i.1) from rfl, card_filter_ge_fin hle]
      omega
    have hScard : S.card = (k + 1 - 1) * (n - 1) + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hemb_inj,
        hS'card, hst_card, Nat.add_sub_cancel]
      omega
    have hSne : S ≠ firstSub (k + 1) n := by
      intro heq
      apply htop_not_first
      rw [← heq]
      refine Finset.mem_union_right _ ?_
      simp only [strictTail, Finset.mem_filter, Finset.mem_univ, true_and, topIdx]
      omega
    have hS'eq : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (S'.image emb) r =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S' r' := by
      rw [CommKrasnerMNHyperring.finsetProd_image hemb_inj.injOn]
      refine CommKrasnerMNHyperring.finsetProd_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ last := fun h ↦ hlast (h ▸ hj)
      simp [r', hjne]
    refine ⟨S, hScard, hSne, ?_⟩
    rw [CommKrasnerMNHyperring.finsetProd_union hdisj, hS'eq]
    exact Q.radical.binMul_mem_right _ hS'mem

end ExternalPrerequisites

/-! ### Section 2: Characterization via $\phi$-$(k, n)$ Primary Tuples -/

section PhiPrimaryCharacterization

/-- If `Q` is `φ-(k, n)`-absorbing primary but not `(k, n)`-absorbing primary, then there exists
a `φ-(k, n)` primary tuple `r` of `Q` whose iterated product also belongs to `Q`. -/
theorem exists_isPhiPrimary_of_not_isAbsorbingPrimary {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hQ : IsPhiAbsorbingPrimary φ k Q) (hnot : ¬ IsAbsorbingPrimary k Q) :
    ∃ r : Fin (k * (n - 1) + 1) → R,
      gIter (m := m) (n := n) k r ∈ Q ∧ IsPhiPrimary φ k Q r := by
  have hQ' := isPhiAbsorbingPrimary_iff.mp hQ
  rw [isAbsorbingPrimary_iff] at hnot
  push Not at hnot
  rcases hnot hQ'.1 with ⟨r, hrQ, hrfirst, hrS⟩
  have hrφ : gIter (m := m) (n := n) k r ∈ evalSet φ Q := by
    by_contra hnotφ
    rcases hQ'.2 r hrQ hnotφ with h1 | ⟨S, hScard, hSne, hSmem⟩
    · exact hrfirst h1
    · exact hrS S hScard hSne hSmem
  exact ⟨r, hrQ, isPhiPrimary_iff.mpr ⟨hrφ, hrfirst, hrS⟩⟩

/-- When `Q` is `φ-(k, n)`-absorbing primary and `evalSet φ Q ⊆ Q`, `Q` fails to be
`(k, n)`-absorbing primary if and only if `Q` admits a `φ-(k, n)` primary tuple. -/
theorem not_isAbsorbingPrimary_iff_exists_isPhiPrimary {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hQ : IsPhiAbsorbingPrimary φ k Q) (hsub : evalSet φ Q ⊆ (Q : Set R)) :
    ¬ IsAbsorbingPrimary k Q ↔ ∃ r : Fin (k * (n - 1) + 1) → R, IsPhiPrimary φ k Q r := by
  constructor
  · intro hnot
    rcases exists_isPhiPrimary_of_not_isAbsorbingPrimary hQ hnot with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩ habs
    have hr' := isPhiPrimary_iff.mp hr
    have habs' := isAbsorbingPrimary_iff.mp habs
    rcases habs'.2 r (hsub hr'.1) with h1 | ⟨S, hScard, hSne, hSmem⟩
    · exact hr'.2.1 h1
    · exact hr'.2.2 S hScard hSne hSmem

/-- Binary specialization: when `Q` is `φ-(2, 2)`-absorbing primary and `evalSet φ Q ⊆ Q`,
`Q` fails to be `(2, 2)`-absorbing primary if and only if `Q` admits a `φ-(2, 2)` primary
triple `(x, y, z)`. -/
theorem not_isAbsorbingPrimary_two_iff_exists_isPhiPrimary22 {m : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m 2 R] {φ : HyperidealFn m 2 R} {Q : Hyperideal m 2 R}
    (hQ : IsPhiAbsorbingPrimary φ 2 Q) (hsub : evalSet φ Q ⊆ (Q : Set R)) :
    ¬ IsAbsorbingPrimary 2 Q ↔ ∃ x y z : R, IsPhiPrimary22 φ Q x y z := by
  rw [not_isAbsorbingPrimary_iff_exists_isPhiPrimary hQ hsub]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r 0, r 1, r 2, isPhiPrimary22_iff_isPhiPrimary.mpr ?_⟩
    have heq : ![r 0, r 1, r 2] = r := by
      funext i
      fin_cases i <;> rfl
    rwa [heq]
  · rintro ⟨x, y, z, h⟩
    exact ⟨![x, y, z], isPhiPrimary22_iff_isPhiPrimary.mp h⟩

end PhiPrimaryCharacterization

/-! ### Section 3: Quotient Reduction to Weakly Absorbing Primary Hyperideals -/

section QuotientReduction

/-- Quotient characterization of `φ-(k, n)`-absorbing primary hyperideals: when `φ Q = some P`
with `P ≤ Q`, `Q` is `φ-(k, n)`-absorbing primary in `R` if and only if `Q / P` is weakly
`(k, n)`-absorbing primary in `R / P`. -/
theorem isPhiAbsorbingPrimary_iff_quotient_weakly {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q P : Hyperideal m n R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q) :
    IsPhiAbsorbingPrimary φ k Q ↔
      IsWeaklyAbsorbingPrimary k (QuotientHyperring.mapIdeal P Q) := by
  rw [isPhiAbsorbingPrimary_iff, isWeaklyAbsorbingPrimary_iff]
  have hPrad : P ≤ Q.radical := hPQ.trans Q.le_radical
  constructor
  · rintro ⟨hQtop, hQ⟩
    refine ⟨(QuotientHyperring.mapIdeal_ne_top_iff_of_le hPQ).mpr hQtop, fun q hq0 hqmem ↦ ?_⟩
    choose r hr using fun i ↦ QuotientHyperring.mkHom_surjective P (q i)
    have hq_eq : q = fun i ↦ QuotientHyperring.mkHom P (r i) := funext fun i ↦ (hr i).symm
    rw [hq_eq, ← (QuotientHyperring.mkHom P).map_gIter] at hq0 hqmem
    have hrQ : gIter (m := m) (n := n) k r ∈ Q :=
      (QuotientHyperring.mem_mapIdeal_iff_of_le hPQ).mp hqmem
    have hrnotφ : gIter (m := m) (n := n) k r ∉ evalSet φ Q := by
      rw [evalSet_eq_coe_of_some hφQ, SetLike.mem_coe, ← QuotientHyperring.mkHom_eq_zero_iff]
      exact hq0
    rcases hQ r hrQ hrnotφ with hfirst | ⟨S, hScard, hSne, hSmem⟩
    · left
      rw [hq_eq, ← (QuotientHyperring.mkHom P).map_finsetProd]
      exact (QuotientHyperring.mem_mapIdeal_iff_of_le hPQ).mpr hfirst
    · right
      refine ⟨S, hScard, hSne, ?_⟩
      rw [hq_eq, ← (QuotientHyperring.mkHom P).map_finsetProd,
        QuotientHyperring.radical_mapIdeal_of_le hPQ]
      exact (QuotientHyperring.mem_mapIdeal_iff_of_le hPrad).mpr hSmem
  · rintro ⟨hWtop, hW⟩
    refine ⟨(QuotientHyperring.mapIdeal_ne_top_iff_of_le hPQ).mp hWtop, fun r hrQ hrnotφ ↦ ?_⟩
    let q : Fin (k * (n - 1) + 1) → QuotientHyperring P :=
      fun i ↦ QuotientHyperring.mkHom P (r i)
    have hq0 : gIter (m := m) (n := n) k q ≠ 0 := by
      rw [← (QuotientHyperring.mkHom P).map_gIter, ne_eq, QuotientHyperring.mkHom_eq_zero_iff]
      intro hmemP
      apply hrnotφ
      rw [evalSet_eq_coe_of_some hφQ]
      exact hmemP
    have hqmem : gIter (m := m) (n := n) k q ∈ QuotientHyperring.mapIdeal P Q := by
      rw [← (QuotientHyperring.mkHom P).map_gIter]
      exact (QuotientHyperring.mem_mapIdeal_iff_of_le hPQ).mpr hrQ
    rcases hW q hq0 hqmem with hfirst | ⟨S, hScard, hSne, hSmem⟩
    · left
      rw [← (QuotientHyperring.mkHom P).map_finsetProd] at hfirst
      exact (QuotientHyperring.mem_mapIdeal_iff_of_le hPQ).mp hfirst
    · right
      refine ⟨S, hScard, hSne, ?_⟩
      rw [← (QuotientHyperring.mkHom P).map_finsetProd,
        QuotientHyperring.radical_mapIdeal_of_le hPQ] at hSmem
      exact (QuotientHyperring.mem_mapIdeal_iff_of_le hPrad).mp hSmem

/-- Binary specialization of the quotient characterization: for `φ Q = some P` with `P ≤ Q`,
`Q` is `φ-(2, 2)`-absorbing primary in `R` if and only if `Q / P` is weakly `(2, 2)`-absorbing
primary in `R / P`. -/
theorem isPhiAbsorbingPrimary_two_iff_quotient_weakly {m : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m 2 R] {φ : HyperidealFn m 2 R} {Q P : Hyperideal m 2 R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q) :
    IsPhiAbsorbingPrimary φ 2 Q ↔
      IsWeaklyAbsorbingPrimary 2 (QuotientHyperring.mapIdeal P Q) :=
  isPhiAbsorbingPrimary_iff_quotient_weakly hφQ hPQ

/-- Quotient characterization of `φ-(k, n)` primary tuples: for `φ Q = some P` with `P ≤ Q`,
a tuple `r` is a `φ-(k, n)` primary of `Q` if and only if its quotient image is a `(k, n)`-zero
primary of `Q / P`. -/
theorem isPhiPrimary_iff_quotient_zeroPrimary {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q P : Hyperideal m n R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q) (r : Fin (k * (n - 1) + 1) → R) :
    IsPhiPrimary φ k Q r ↔
      IsZeroPrimary k (QuotientHyperring.mapIdeal P Q) (QuotientHyperring.mk P ∘ r) := by
  have hPrad : P ≤ Q.radical := hPQ.trans Q.le_radical
  have hcomp : QuotientHyperring.mk P ∘ r = fun i ↦ QuotientHyperring.mkHom P (r i) :=
    funext fun i ↦ (QuotientHyperring.mkHom_apply P (r i)).symm
  rw [isPhiPrimary_iff, isZeroPrimary_iff, hcomp, ← (QuotientHyperring.mkHom P).map_gIter,
    ← (QuotientHyperring.mkHom P).map_finsetProd, evalSet_eq_coe_of_some hφQ, SetLike.mem_coe,
    QuotientHyperring.mkHom_eq_zero_iff, QuotientHyperring.mem_mapIdeal_iff_of_le hPQ,
    QuotientHyperring.radical_mapIdeal_of_le hPQ]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun S ↦
    imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
  rw [← (QuotientHyperring.mkHom P).map_finsetProd,
    QuotientHyperring.mem_mapIdeal_iff_of_le hPrad]

/-- Binary specialization of the quotient characterization of `φ-(2, 2)` primary triples. -/
theorem isPhiPrimary22_iff_quotient_zeroPrimary22 {m : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m 2 R] {φ : HyperidealFn m 2 R} {Q P : Hyperideal m 2 R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q) (x y z : R) :
    IsPhiPrimary22 φ Q x y z ↔
      IsZeroPrimary22 (QuotientHyperring.mapIdeal P Q)
        (QuotientHyperring.mk P x) (QuotientHyperring.mk P y) (QuotientHyperring.mk P z) := by
  rw [isPhiPrimary22_iff_isPhiPrimary, isZeroPrimary22_iff_isZeroPrimary]
  have h := isPhiPrimary_iff_quotient_zeroPrimary (k := 2) hφQ hPQ ![x, y, z]
  have heq : QuotientHyperring.mk P ∘ ![x, y, z] =
      ![QuotientHyperring.mk P x, QuotientHyperring.mk P y, QuotientHyperring.mk P z] := by
    funext i
    fin_cases i <;> rfl
  rwa [heq] at h

end QuotientReduction

/-! ### Section 4: Annihilation into $\phi(Q)$ and Binary Consequences -/

section Annihilation

/-- If `Q` is `φ-(k, n)`-absorbing primary with `φ Q = some P` and `P ≤ Q`, and `r` is a
`φ-(k, n)` primary tuple of `Q`, then replacing any subset `T` of entries of `r` by elements of
`Q` produces an iterated product in `evalSet φ Q`. -/
theorem isPhiPrimary_replace_ideal_subset {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q P : Hyperideal m n R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q)
    (hQ : IsPhiAbsorbingPrimary φ k Q) {r : Fin (k * (n - 1) + 1) → R}
    (hr : IsPhiPrimary φ k Q r) (T : Finset (Fin (k * (n - 1) + 1)))
    (q : Fin (k * (n - 1) + 1) → R) (hq : ∀ i ∈ T, q i ∈ Q) :
    gIter (m := m) (n := n) k (fun i ↦ if i ∈ T then q i else r i) ∈ evalSet φ Q := by
  have hW : IsWeaklyAbsorbingPrimary k (QuotientHyperring.mapIdeal P Q) :=
    (isPhiAbsorbingPrimary_iff_quotient_weakly hφQ hPQ).mp hQ
  have hzp : IsZeroPrimary k (QuotientHyperring.mapIdeal P Q) (QuotientHyperring.mk P ∘ r) :=
    (isPhiPrimary_iff_quotient_zeroPrimary hφQ hPQ r).mp hr
  have hqbar : ∀ i ∈ T, (QuotientHyperring.mk P ∘ q) i ∈ QuotientHyperring.mapIdeal P Q := by
    intro i hi
    rw [Function.comp_apply, ← QuotientHyperring.mkHom_apply]
    exact (QuotientHyperring.mem_mapIdeal_iff_of_le hPQ).mpr (hq i hi)
  have h0 := weaklyAbsorbingPrimary_zeroPrimary_annihilate hW hzp T
    (QuotientHyperring.mk P ∘ q) hqbar
  have hfun : (fun i ↦ if i ∈ T then (QuotientHyperring.mk P ∘ q) i
      else (QuotientHyperring.mk P ∘ r) i) =
      fun i ↦ QuotientHyperring.mkHom P (if i ∈ T then q i else r i) := by
    funext i
    split_ifs <;> simp [QuotientHyperring.mkHom_apply]
  rw [hfun, ← (QuotientHyperring.mkHom P).map_gIter, QuotientHyperring.mkHom_eq_zero_iff] at h0
  rw [evalSet_eq_coe_of_some hφQ]
  exact h0

private lemma gIter_two_two {m : ℕ} {R : Type*} [CommKrasnerMNHyperring m 2 R] (x y z : R) :
    gIter (m := m) (n := 2) 2 ![x, y, z] =
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z := by
  rw [CommKrasnerMNHyperring.gIter_eq_finsetProd]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, CommKrasnerMNHyperring.finsetProd_insert (by decide),
    CommKrasnerMNHyperring.finsetProd_insert (by decide),
    CommKrasnerMNHyperring.finsetProd_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [CommKrasnerMNHyperring.binMul_assoc]

/-- Replacing one entry of a `φ-(2, 2)` primary triple `(x, y, z)` of `Q` by an element `a ∈ Q`
sends the triple product into `evalSet φ Q`. -/
theorem isPhiPrimary22_mul_ideal_subset {m : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m 2 R] {φ : HyperidealFn m 2 R} {Q P : Hyperideal m 2 R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q)
    (hQ : IsPhiAbsorbingPrimary φ 2 Q) {x y z : R} (hr : IsPhiPrimary22 φ Q x y z)
    {a : R} (ha : a ∈ Q) :
    binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) a ∈ evalSet φ Q ∧
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) y z) a ∈ evalSet φ Q ∧
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x z) a ∈ evalSet φ Q := by
  have hr' : IsPhiPrimary φ 2 Q ![x, y, z] := isPhiPrimary22_iff_isPhiPrimary.mp hr
  refine ⟨?_, ?_, ?_⟩
  · have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' ({2} : Finset (Fin 3))
      (fun _ ↦ a) (fun _ _ ↦ ha)
    have hf : (fun i : Fin 3 ↦ if i ∈ ({2} : Finset (Fin 3)) then a else ![x, y, z] i) =
        ![x, y, a] := by funext i; fin_cases i <;> rfl
    rwa [hf, gIter_two_two] at h
  · have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' ({0} : Finset (Fin 3))
      (fun _ ↦ a) (fun _ _ ↦ ha)
    have hf : (fun i : Fin 3 ↦ if i ∈ ({0} : Finset (Fin 3)) then a else ![x, y, z] i) =
        ![a, y, z] := by funext i; fin_cases i <;> rfl
    rw [hf, gIter_two_two, CommKrasnerMNHyperring.binMul_assoc,
      CommKrasnerMNHyperring.binMul_comm a] at h
    exact h
  · have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' ({1} : Finset (Fin 3))
      (fun _ ↦ a) (fun _ _ ↦ ha)
    have hf : (fun i : Fin 3 ↦ if i ∈ ({1} : Finset (Fin 3)) then a else ![x, y, z] i) =
        ![x, a, z] := by funext i; fin_cases i <;> rfl
    rw [hf, gIter_two_two, CommKrasnerMNHyperring.binMul_assoc,
      CommKrasnerMNHyperring.binMul_comm a z, ← CommKrasnerMNHyperring.binMul_assoc] at h
    exact h

/-- Replacing two entries of a `φ-(2, 2)` primary triple `(x, y, z)` of `Q` by elements `a, b ∈ Q`
sends the triple product into `evalSet φ Q`. -/
theorem isPhiPrimary22_mul_ideal_sq_subset {m : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m 2 R] {φ : HyperidealFn m 2 R} {Q P : Hyperideal m 2 R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q)
    (hQ : IsPhiAbsorbingPrimary φ 2 Q) {x y z : R} (hr : IsPhiPrimary22 φ Q x y z)
    {a b : R} (ha : a ∈ Q) (hb : b ∈ Q) :
    binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x a) b ∈ evalSet φ Q ∧
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) y a) b ∈ evalSet φ Q ∧
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) z a) b ∈ evalSet φ Q := by
  have hr' : IsPhiPrimary φ 2 Q ![x, y, z] := isPhiPrimary22_iff_isPhiPrimary.mp hr
  refine ⟨?_, ?_, ?_⟩
  · have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' ({1, 2} : Finset (Fin 3))
      ![a, a, b] (fun i _ ↦ by fin_cases i <;> assumption)
    have hf : (fun i : Fin 3 ↦ if i ∈ ({1, 2} : Finset (Fin 3)) then ![a, a, b] i
        else ![x, y, z] i) = ![x, a, b] := by funext i; fin_cases i <;> rfl
    rwa [hf, gIter_two_two] at h
  · have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' ({0, 2} : Finset (Fin 3))
      ![a, a, b] (fun i _ ↦ by fin_cases i <;> assumption)
    have hf : (fun i : Fin 3 ↦ if i ∈ ({0, 2} : Finset (Fin 3)) then ![a, a, b] i
        else ![x, y, z] i) = ![a, y, b] := by funext i; fin_cases i <;> rfl
    rw [hf, gIter_two_two, CommKrasnerMNHyperring.binMul_comm a y] at h
    exact h
  · have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' ({0, 1} : Finset (Fin 3))
      ![a, b, b] (fun i _ ↦ by fin_cases i <;> assumption)
    have hf : (fun i : Fin 3 ↦ if i ∈ ({0, 1} : Finset (Fin 3)) then ![a, b, b] i
        else ![x, y, z] i) = ![a, b, z] := by funext i; fin_cases i <;> rfl
    rw [hf, gIter_two_two, CommKrasnerMNHyperring.binMul_comm _ z,
      ← CommKrasnerMNHyperring.binMul_assoc] at h
    exact h

/-- Replacing all three entries of a `φ-(2, 2)` primary triple `(x, y, z)` of `Q` by elements
`a, b, c ∈ Q` sends their product into `evalSet φ Q`. -/
theorem isPhiPrimary22_ideal_cube_subset {m : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m 2 R] {φ : HyperidealFn m 2 R} {Q P : Hyperideal m 2 R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q)
    (hQ : IsPhiAbsorbingPrimary φ 2 Q) {x y z : R} (hr : IsPhiPrimary22 φ Q x y z)
    {a b c : R} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) :
    binMul (m := m) (n := 2) (binMul (m := m) (n := 2) a b) c ∈ evalSet φ Q := by
  have hr' : IsPhiPrimary φ 2 Q ![x, y, z] := isPhiPrimary22_iff_isPhiPrimary.mp hr
  have h := isPhiPrimary_replace_ideal_subset hφQ hPQ hQ hr' Finset.univ ![a, b, c]
    (fun i _ ↦ by fin_cases i <;> assumption)
  have hf : (fun i : Fin 3 ↦ if i ∈ (Finset.univ : Finset (Fin 3)) then ![a, b, c] i
      else ![x, y, z] i) = ![a, b, c] := by funext i; simp
  rwa [hf, gIter_two_two] at h

end Annihilation

/-! ### Section 5: Power Inclusion, Radical Equality, and Lifting Criterion -/

section PowerAndRadical

/-- Unconditional power inclusion: if `Q` is `φ-(k, n)`-absorbing primary but not
`(k, n)`-absorbing primary, then the `(k, n)`-iterated product of `Q` with itself is contained
in `evalSet φ Q`. -/
theorem gIter_ideal_subset_of_not_isAbsorbingPrimary {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hQ : IsPhiAbsorbingPrimary φ k Q) (hnot : ¬ IsAbsorbingPrimary k Q) :
    gIterSet (m := m) (n := n) k (fun _ ↦ (Q : Set R)) ⊆ evalSet φ Q := by
  rcases exists_isPhiPrimary_of_not_isAbsorbingPrimary hQ hnot with ⟨r, hrQ, hr⟩
  have hr' := isPhiPrimary_iff.mp hr
  rcases mem_evalSet_iff.mp hr'.1 with ⟨P, hφQ, hrP⟩
  let J : Hyperideal m n R := Q ⊓ P
  let φ' : HyperidealFn m n R := fun _ ↦ some J
  have hφ'Q : φ' Q = some J := rfl
  have hQ' : IsPhiAbsorbingPrimary φ' k Q := by
    have hQraw := isPhiAbsorbingPrimary_iff.mp hQ
    rw [isPhiAbsorbingPrimary_iff]
    refine ⟨hQraw.1, fun u huQ huJ ↦ hQraw.2 u huQ fun huφ ↦ huJ ?_⟩
    rw [evalSet_eq_coe_of_some hφ'Q, SetLike.mem_coe, Hyperideal.mem_inf]
    rw [evalSet_eq_coe_of_some hφQ] at huφ
    exact ⟨huQ, huφ⟩
  have hr'' : IsPhiPrimary φ' k Q r := by
    rw [isPhiPrimary_iff]
    refine ⟨?_, hr'.2.1, hr'.2.2⟩
    rw [evalSet_eq_coe_of_some hφ'Q, SetLike.mem_coe, Hyperideal.mem_inf]
    exact ⟨hrQ, hrP⟩
  intro z hz
  rcases mem_gIterSet.mp hz with ⟨q, hq, rfl⟩
  have hmemJ := isPhiPrimary_replace_ideal_subset hφ'Q inf_le_left
    hQ' hr'' Finset.univ q (fun i _ ↦ hq i)
  have hcongr : (fun i : Fin (k * (n - 1) + 1) ↦ if i ∈ Finset.univ then q i else r i) = q := by
    funext i; simp
  rw [hcongr, evalSet_eq_coe_of_some hφ'Q, SetLike.mem_coe, Hyperideal.mem_inf] at hmemJ
  rw [evalSet_eq_coe_of_some hφQ]
  exact hmemJ.2

/-- Contrapositive criterion: if `Q` is `φ-(k, n)`-absorbing primary and the `(k, n)`-iterated
product of `Q` with itself is not contained in `evalSet φ Q`, then `Q` is `(k, n)`-absorbing
primary. -/
theorem isAbsorbingPrimary_of_not_gIter_ideal_subset {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hQ : IsPhiAbsorbingPrimary φ k Q)
    (hnsub : ¬ gIterSet (m := m) (n := n) k (fun _ ↦ (Q : Set R)) ⊆ evalSet φ Q) :
    IsAbsorbingPrimary k Q := by
  by_contra hnot
  exact hnsub (gIter_ideal_subset_of_not_isAbsorbingPrimary hQ hnot)

/-- If `φ Q = some P` with `P ≤ Q`, and `Q` is `φ-(k, n)`-absorbing primary but not
`(k, n)`-absorbing primary, then `Q.radical = P.radical`. -/
theorem radical_eq_phi_radical_of_not_isAbsorbingPrimary {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] {φ : HyperidealFn m n R} {Q P : Hyperideal m n R}
    (hφQ : φ Q = some P) (hPQ : P ≤ Q)
    (hQ : IsPhiAbsorbingPrimary φ k Q) (hnot : ¬ IsAbsorbingPrimary k Q) :
    Q.radical = P.radical := by
  refine le_antisymm ?_ (Hyperideal.radical_mono hPQ)
  have hQle : Q ≤ P.radical := by
    intro a ha
    have hsub := gIter_ideal_subset_of_not_isAbsorbingPrimary hQ hnot
    have hga : gIter (m := m) (n := n) k (fun _ ↦ a) ∈ evalSet φ Q :=
      hsub (mem_gIterSet.mpr ⟨fun _ ↦ a, fun _ ↦ ha, rfl⟩)
    rw [evalSet_eq_coe_of_some hφQ, CommKrasnerMNHyperring.gIter_const] at hga
    exact Hyperideal.mem_radical_iff_binPow.mpr ⟨k * (n - 1) + 1, Nat.succ_pos _, hga⟩
  simpa only [Hyperideal.radical_radical] using Hyperideal.radical_mono hQle

/-- If `1 ≤ k`, `φ Q = some P` with `P ≤ Q`, `Q` is proper, and `P.radical` is `(k, n)`-absorbing,
then `Q` is `φ-(k + 1, n)`-absorbing primary if and only if `Q` is `(k + 1, n)`-absorbing
primary. -/
theorem isPhiAbsorbingPrimary_succ_iff_of_radical_phi_isAbsorbing {m n k : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] (hk : 1 ≤ k) {φ : HyperidealFn m n R}
    {Q P : Hyperideal m n R} (hφQ : φ Q = some P) (hPQ : P ≤ Q)
    (hQproper : Q ≠ ⊤) (hPrad : IsAbsorbing k P.radical) :
    IsPhiAbsorbingPrimary φ (k + 1) Q ↔ IsAbsorbingPrimary (k + 1) Q := by
  constructor
  · intro hQ
    by_contra hnot
    have hrad_eq := radical_eq_phi_radical_of_not_isAbsorbingPrimary hφQ hPQ hQ hnot
    exact hnot (isAbsorbingPrimary_succ_of_radical_isAbsorbing hk hQproper (hrad_eq ▸ hPrad))
  · intro hQ
    exact hQ.isPhiAbsorbingPrimary φ

end PowerAndRadical

end Papers.arxiv_2305_00364
