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

/-!
# Structural Properties of $\phi$-$(k, n)$-Absorbing Primary Hyperideals

This module formalizes the first part of Section 4 of Mahdi Anbarloei,
"$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in a Krasner
$(m,n)$-hyperring" (`arXiv:2305.00364v1`), proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00364.IsPhiAbsorbing.isPhiAbsorbingPrimary`: every $\phi$-$(k, n)$-absorbing
  hyperideal is $\phi$-$(k, n)$-absorbing primary.
- `Papers.arxiv_2305_00364.isAbsorbingPrimary_of_phi`: lifting $(k, n)$-absorbing primary from
  $\phi(Q)$ to $Q$ for a reduction function $\phi$.
- `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.radical_isPhiAbsorbing`: if
  $\mathbf{r}^{(m, n)}(\phi(Q)) = \phi(\mathbf{r}^{(m, n)}(Q))$, then the radical of a
  $\phi$-$(k, n)$-absorbing primary hyperideal is $\phi$-$(k, n)$-absorbing.
- `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.succ_k`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.mono_k`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.mono_phi`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.one_to_two`: monotonicity in $k$ and $\phi$.
- `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.comap`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.map`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.quotient`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbingPrimary.of_piHyperideal_succ`: stability under
  $\phi_1$-$\phi_2$-homomorphisms, quotients, and finite direct products.

## Source correspondence

- `main.tex` (`arXiv:2305.00364v1`):
  - Section 4, Example 4.2 (`\label{exa}`, L275): `IsPhiAbsorbing.isPhiAbsorbingPrimary`.
  - Section 4, Theorem 4.4 (L286): `isAbsorbingPrimary_of_phi`.
  - Section 4, Theorem 4.5 (L293): `IsPhiAbsorbingPrimary.radical_isPhiAbsorbing`.
  - Section 4, Theorem 4.6 (L299): `IsPhiAbsorbingPrimary.succ_k`, `IsPhiAbsorbingPrimary.mono_k`.
  - Section 4, Theorem 4.7 (L305): `IsPhiAbsorbingPrimary.mono_phi`.
  - Section 4, Theorem 4.8 (L311): `IsPhiAbsorbingPrimary.one_to_two`.
  - Section 4, Theorem 4.19 (`\label{homo}`, L511): `IsPhiAbsorbingPrimary.comap`,
    `IsPhiAbsorbingPrimary.map`.
  - Section 4, Theorem 4.20 (L534): `IsPhiAbsorbingPrimary.quotient`.
  - Section 4, Theorem 4.21 (L537): `IsPhiAbsorbingPrimary.of_piHyperideal_succ`.

## Formalization Notes

- Theorem 4.21 (L537) in the source states $Q_i \neq R_i$ as a conclusion rather than a
  hypothesis; `IsPhiAbsorbingPrimary.of_piHyperideal_succ` takes `∀ j, Q j ≠ ⊤` as a hypothesis
  (see `README.md#formalization-notes`).
- Theorem 4.19 (`\label{homo}`, L511) uses unital homomorphisms `KrasnerMNHom` (preserving `0`
  and `1`), and neither Theorem 4.19 nor Theorem 4.20 requires `IsReductionFn`.
-/

public section

namespace Papers.arxiv_2305_00364

open Hyperstructure

/-! ### Section 1: Basic Implications, Radicals, and Monotonicity -/

section BasicProperties

variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- Every `φ-(k, n)`-absorbing hyperideal is `φ-(k, n)`-absorbing primary. -/
theorem IsPhiAbsorbing.isPhiAbsorbingPrimary {k : ℕ} {φ : HyperidealFn m n R}
    {Q : Hyperideal m n R} (hQ : IsPhiAbsorbing φ k Q) :
    IsPhiAbsorbingPrimary φ k Q := by
  rw [isPhiAbsorbing_iff] at hQ
  rw [isPhiAbsorbingPrimary_iff]
  refine ⟨hQ.1, fun r hr hnot ↦ ?_⟩
  rcases hQ.2 r hr hnot with ⟨S, hScard, hSmem⟩
  by_cases hS : S = firstSub k n
  · left
    rwa [← hS]
  · right
    exact ⟨S, hScard, hS, Q.le_radical hSmem⟩

/-- If `φ` is a reduction function, `φ Q = some P`, `P` is `(k, n)`-absorbing primary, and `Q` is
`φ-(k, n)`-absorbing primary, then `Q` is `(k, n)`-absorbing primary. -/
theorem isAbsorbingPrimary_of_phi {k : ℕ} {φ : HyperidealFn m n R} {Q P : Hyperideal m n R}
    (hφ : IsReductionFn φ) (hφQ : φ Q = some P)
    (hP : IsAbsorbingPrimary k P) (hQ : IsPhiAbsorbingPrimary φ k Q) :
    IsAbsorbingPrimary k Q := by
  rw [isReductionFn_iff] at hφ
  rw [isAbsorbingPrimary_iff] at hP ⊢
  rw [isPhiAbsorbingPrimary_iff] at hQ
  have hPQ : P ≤ Q := fun x hx ↦ hφ.1 Q (by rwa [evalSet_eq_coe_of_some hφQ])
  have hPrad : P.radical ≤ Q.radical := Hyperideal.radical_mono hPQ
  refine ⟨hQ.1, fun r hr ↦ ?_⟩
  by_cases hmem : gIter (m := m) (n := n) k r ∈ P
  · rcases hP.2 r hmem with hfirst | ⟨S, hScard, hSne, hSrad⟩
    · exact Or.inl (hPQ hfirst)
    · exact Or.inr ⟨S, hScard, hSne, hPrad hSrad⟩
  · have hnot : gIter (m := m) (n := n) k r ∉ evalSet φ Q := by
      rw [evalSet_eq_coe_of_some hφQ]
      exact hmem
    exact hQ.2 r hr hnot

/-- If `phiRadical φ Q = φ Q.radical` and `Q` is `φ-(k, n)`-absorbing primary, then `Q.radical`
is `φ-(k, n)`-absorbing. -/
theorem IsPhiAbsorbingPrimary.radical_isPhiAbsorbing {k : ℕ} {φ : HyperidealFn m n R}
    {Q : Hyperideal m n R} (hcomm : phiRadical φ Q = φ Q.radical)
    (hQ : IsPhiAbsorbingPrimary φ k Q) :
    IsPhiAbsorbing φ k Q.radical := by
  rw [isPhiAbsorbingPrimary_iff] at hQ
  rw [isPhiAbsorbing_iff]
  refine ⟨Hyperideal.radical_ne_top_iff.mpr hQ.1, fun r hr hnot ↦ ?_⟩
  rcases Hyperideal.mem_radical_iff_binPow.mp hr with ⟨t, ht, hpow⟩
  let r' : Fin (k * (n - 1) + 1) → R := fun i ↦ binPow (m := m) (n := n) (r i) t
  have hgEq : gIter (m := m) (n := n) k r' =
      binPow (m := m) (n := n) (gIter (m := m) (n := n) k r) t :=
    (CommKrasnerMNHyperring.binPow_gIter k r t).symm
  have hr' : gIter (m := m) (n := n) k r' ∈ Q := hgEq ▸ hpow
  have hnot' : gIter (m := m) (n := n) k r' ∉ evalSet φ Q := by
    intro hmem
    rcases mem_evalSet_iff.mp hmem with ⟨J, hφQ, hJ⟩
    have hradJ : gIter (m := m) (n := n) k r ∈ J.radical :=
      Hyperideal.mem_radical_iff_binPow.mpr ⟨t, ht, hgEq ▸ hJ⟩
    have hφrad : φ Q.radical = some J.radical := by
      rw [← hcomm, phiRadical_some hφQ]
    exact hnot (by rw [evalSet_eq_coe_of_some hφrad]; exact hradJ)
  rcases hQ.2 r' hr' hnot' with hfirst | ⟨S, hScard, _, hSrad⟩
  · refine ⟨firstSub k n, card_firstSub k n, ?_⟩
    rw [← CommKrasnerMNHyperring.finsetProd_binPow] at hfirst
    exact Hyperideal.mem_radical_iff_binPow.mpr ⟨t, ht, hfirst⟩
  · refine ⟨S, hScard, ?_⟩
    rw [← CommKrasnerMNHyperring.finsetProd_binPow] at hSrad
    have hmem : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical.radical :=
      Hyperideal.mem_radical_iff_binPow.mpr ⟨t, ht, hSrad⟩
    rwa [Hyperideal.radical_radical] at hmem

/-- Step increase in `k`: for `1 ≤ k`, every `φ-(k, n)`-absorbing primary hyperideal is
`φ-(k + 1, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.succ_k {k : ℕ} {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hk : 1 ≤ k) (hQ : IsPhiAbsorbingPrimary φ k Q) :
    IsPhiAbsorbingPrimary φ (k + 1) Q := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  have hmul : (k + 1) * (n - 1) = k * (n - 1) + (n - 1) := Nat.succ_mul k (n - 1)
  have hkmul : k * (n - 1) = (k - 1) * (n - 1) + (n - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    exact Nat.succ_mul (k - 1) (n - 1)
  rw [isPhiAbsorbingPrimary_iff] at hQ ⊢
  refine ⟨hQ.1, fun r hr hnot ↦ ?_⟩
  let B : Finset (Fin ((k + 1) * (n - 1) + 1)) := Finset.univ.filter fun i ↦ i.1 < n
  let a₀ : R := CommKrasnerMNHyperring.finsetProd (m := m) (n := n) B r
  let shift : Fin (k * (n - 1) + 1) → Fin ((k + 1) * (n - 1) + 1) :=
    fun j ↦ ⟨j.1 + (n - 1), by have := j.2; omega⟩
  have hshift_inj : Function.Injective shift := by
    intro a b h
    exact Fin.ext (by simpa [shift, Fin.ext_iff] using h)
  let r' : Fin (k * (n - 1) + 1) → R := fun j ↦
    if j.1 = 0 then a₀ else r (shift j)
  let z0 : Fin (k * (n - 1) + 1) := ⟨0, by omega⟩
  have hBcard : B.card = n := by
    have himg : (Finset.univ : Finset (Fin n)).image
        (fun i : Fin n ↦
          (⟨i.1, by have := i.2; omega⟩ : Fin ((k + 1) * (n - 1) + 1))) = B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter, Fin.ext_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
  have hdisj_hi : ∀ T : Finset (Fin (k * (n - 1) + 1)),
      Disjoint B ((T.erase z0).image shift) := by
    intro T
    rw [Finset.disjoint_left]
    intro x hxB hxI
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
    rcases Finset.mem_image.mp hxI with ⟨j, hj, rfl⟩
    have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    dsimp [shift] at hxB
    omega
  have hprod_mem0 : ∀ S' : Finset (Fin (k * (n - 1) + 1)), z0 ∈ S' →
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S' r' =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (B ∪ (S'.erase z0).image shift) r := by
    intro S' h0
    have hins : S' = insert z0 (S'.erase z0) := (Finset.insert_erase h0).symm
    conv_lhs => rw [hins]
    rw [CommKrasnerMNHyperring.finsetProd_insert (Finset.notMem_erase z0 S'),
      CommKrasnerMNHyperring.finsetProd_union (hdisj_hi S'),
      CommKrasnerMNHyperring.finsetProd_image (fun _ _ _ _ h ↦ hshift_inj h)]
    have hz : r' z0 = a₀ := by simp [r', z0]
    rw [hz]
    congr 1
    refine CommKrasnerMNHyperring.finsetProd_congr rfl fun j hj ↦ ?_
    have hj0 : j.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0')
    simp only [r', hj0, ↓reduceIte]
  have huniv_eq : B ∪ ((Finset.univ : Finset (Fin (k * (n - 1) + 1))).erase z0).image shift =
      Finset.univ := by
    ext x
    simp only [Finset.mem_union, B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase, and_true, iff_true]
    by_cases hx : x.1 < n
    · exact Or.inl hx
    · right
      refine ⟨⟨x.1 - (n - 1), by have := x.2; omega⟩, ?_, Fin.ext (by dsimp [shift]; omega)⟩
      intro h0
      have := congrArg Fin.val h0
      dsimp [z0] at this
      omega
  have hgEq : gIter (m := m) (n := n) k r' = gIter (m := m) (n := n) (k + 1) r := by
    rw [CommKrasnerMNHyperring.gIter_eq_finsetProd, CommKrasnerMNHyperring.gIter_eq_finsetProd,
      hprod_mem0 Finset.univ (Finset.mem_univ z0), huniv_eq]
  have hfirst_eq : B ∪ ((firstSub k n).erase z0).image shift = firstSub (k + 1) n := by
    ext x
    simp only [Finset.mem_union, B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase, mem_firstSub, Nat.add_sub_cancel]
    constructor
    · rintro (hx | ⟨j, ⟨_, hj⟩, rfl⟩)
      · omega
      · dsimp [shift]; omega
    · intro hx
      by_cases hxn : x.1 < n
      · exact Or.inl hxn
      · right
        refine ⟨⟨x.1 - (n - 1), by omega⟩, ⟨?_, by dsimp; omega⟩,
          Fin.ext (by dsimp [shift]; omega)⟩
        intro h0
        have := congrArg Fin.val h0
        dsimp [z0] at this
        omega
  have hprod_first : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r' =
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub (k + 1) n) r := by
    have h0 : z0 ∈ firstSub k n := by simp [z0]
    rw [hprod_mem0 (firstSub k n) h0, hfirst_eq]
  rcases hQ.2 r' (hgEq.symm ▸ hr) (hgEq.symm ▸ hnot) with hfirst | ⟨S', hS'card, hS'ne, hS'rad⟩
  · left
    rwa [← hprod_first]
  · right
    by_cases h0 : z0 ∈ S'
    · let S := B ∪ (S'.erase z0).image shift
      refine ⟨S, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint (hdisj_hi S'),
          Finset.card_image_of_injective _ hshift_inj, Finset.card_erase_of_mem h0, hBcard,
          hS'card]
        simp only [Nat.add_sub_cancel]
        omega
      · intro hSeq
        apply hS'ne
        refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [card_firstSub, hS'card])
        by_cases hj0 : j = z0
        · subst hj0; simp [z0]
        · have hsj : shift j ∈ S :=
            Finset.mem_union_right B
              (Finset.mem_image_of_mem shift (Finset.mem_erase.mpr ⟨hj0, hj⟩))
          rw [hSeq, mem_firstSub, Nat.add_sub_cancel] at hsj
          rw [mem_firstSub]
          dsimp [shift] at hsj
          omega
      · rwa [← hprod_mem0 S' h0]
    · have hj_ne0 : ∀ j ∈ S', j.1 ≠ 0 := fun j hj h0' ↦ by
        have hjz : j = z0 := Fin.ext h0'
        exact h0 (hjz ▸ hj)
      let B' : Finset (Fin ((k + 1) * (n - 1) + 1)) := Finset.univ.filter fun i ↦ i.1 < n - 1
      let S₀ := S'.image shift
      have hdisj' : Disjoint B' S₀ := by
        rw [Finset.disjoint_left]
        intro x hxB' hxS₀
        simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hxB'
        rcases Finset.mem_image.mp hxS₀ with ⟨j, hj, rfl⟩
        have hj0 := hj_ne0 j hj
        dsimp [shift] at hxB'
        omega
      have hB'card : B'.card = n - 1 := by
        have himg : (Finset.univ : Finset (Fin (n - 1))).image
            (fun i : Fin (n - 1) ↦
              (⟨i.1, by have := i.2; omega⟩ : Fin ((k + 1) * (n - 1) + 1))) = B' := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, B', Finset.mem_filter,
            Fin.ext_iff]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
        rw [← himg, Finset.card_image_of_injective]
        · simp
        · intro a b h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      refine ⟨B' ∪ S₀, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj', hB'card,
          Finset.card_image_of_injective _ hshift_inj, hS'card, Nat.add_sub_cancel]
        omega
      · intro hSeq
        let w : Fin ((k + 1) * (n - 1) + 1) := ⟨n - 1, by omega⟩
        have hw1 : w ∈ firstSub (k + 1) n := by
          rw [mem_firstSub, Nat.add_sub_cancel]
          dsimp [w]
          omega
        rw [← hSeq, Finset.mem_union] at hw1
        rcases hw1 with hwB' | hwS₀
        · simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, w] at hwB'
          omega
        · rcases Finset.mem_image.mp hwS₀ with ⟨j, hj, hjw⟩
          have hj0 := hj_ne0 j hj
          have hval := congrArg Fin.val hjw
          dsimp [shift, w] at hval
          omega
      · rw [CommKrasnerMNHyperring.finsetProd_union hdisj']
        refine Q.radical.binMul_mem_left _ ?_
        rw [CommKrasnerMNHyperring.finsetProd_image (fun _ _ _ _ h ↦ hshift_inj h)]
        have hcongr : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S'
              (fun j ↦ r (shift j)) =
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S' r' := by
          refine CommKrasnerMNHyperring.finsetProd_congr rfl fun j hj ↦ ?_
          have hj0 := hj_ne0 j hj
          simp only [r', hj0, ↓reduceIte]
        rwa [hcongr]

/-- Monotonicity in `k`: for `1 ≤ k ≤ s`, every `φ-(k, n)`-absorbing primary hyperideal is
`φ-(s, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.mono_k {k s : ℕ} {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hk : 1 ≤ k) (hks : k ≤ s) (hQ : IsPhiAbsorbingPrimary φ k Q) :
    IsPhiAbsorbingPrimary φ s Q := by
  induction hks with
  | refl => exact hQ
  | @step t hkt ih => exact ih.succ_k (le_trans hk hkt)

/-- Monotonicity in `φ`: if `evalSet φ₁ I ⊆ evalSet φ₂ I` for all hyperideals `I`, then every
`φ₁-(k, n)`-absorbing primary hyperideal is `φ₂-(k, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.mono_phi {k : ℕ} {φ₁ φ₂ : HyperidealFn m n R}
    {Q : Hyperideal m n R} (hle : ∀ I : Hyperideal m n R, evalSet φ₁ I ⊆ evalSet φ₂ I)
    (hQ : IsPhiAbsorbingPrimary φ₁ k Q) :
    IsPhiAbsorbingPrimary φ₂ k Q := by
  rw [isPhiAbsorbingPrimary_iff] at hQ ⊢
  exact ⟨hQ.1, fun r hr hnot ↦ hQ.2 r hr fun hmem ↦ hnot (hle Q hmem)⟩

/-- Every `φ-(1, n)`-absorbing primary hyperideal is `φ-(2, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.one_to_two {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hQ : IsPhiAbsorbingPrimary φ 1 Q) :
    IsPhiAbsorbingPrimary φ 2 Q :=
  hQ.mono_k le_rfl (by omega)

end BasicProperties

/-! ### Section 2: Homomorphisms, Quotients, and Direct Products -/

section Constructions

/-- The preimage of a `φ₂-(k, n)`-absorbing primary hyperideal under a `φ₁`-`φ₂`-homomorphism is
`φ₁-(k, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.comap {m n k : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    {h : KrasnerMNHom m n R₁ R₂}
    {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂}
    (hh : IsPhiHom h φ₁ φ₂) {Q₂ : Hyperideal m n R₂}
    (hQ₂ : IsPhiAbsorbingPrimary φ₂ k Q₂) :
    IsPhiAbsorbingPrimary φ₁ k (h.comap Q₂) := by
  rw [isPhiAbsorbingPrimary_iff] at hQ₂ ⊢
  refine ⟨h.comap_ne_top hQ₂.1, fun r hr hnot ↦ ?_⟩
  have hr₂ : gIter (m := m) (n := n) k (fun i ↦ h (r i)) ∈ Q₂ := by
    rw [← h.map_gIter]
    exact KrasnerMNHom.mem_comap.mp hr
  have hnot₂ : gIter (m := m) (n := n) k (fun i ↦ h (r i)) ∉ evalSet φ₂ Q₂ := by
    rw [← h.map_gIter]
    intro hmem
    exact hnot (by rw [hh.evalSet_comap Q₂]; exact hmem)
  rcases hQ₂.2 (fun i ↦ h (r i)) hr₂ hnot₂ with hfirst | ⟨S, hScard, hSne, hSrad⟩
  · left
    rw [KrasnerMNHom.mem_comap, h.map_finsetProd]
    exact hfirst
  · right
    refine ⟨S, hScard, hSne, ?_⟩
    rw [← h.comap_radical, KrasnerMNHom.mem_comap, h.map_finsetProd]
    exact hSrad

/-- The surjective image of a `φ₁-(k, n)`-absorbing primary hyperideal containing `h.ker` under a
`φ₁`-`φ₂`-homomorphism is `φ₂-(k, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.map {m n k : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    {h : KrasnerMNHom m n R₁ R₂} (hs : Function.Surjective h)
    {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂}
    (hh : IsPhiHom h φ₁ φ₂) {Q₁ : Hyperideal m n R₁}
    (hker : h.ker ≤ Q₁) (hQ₁ : IsPhiAbsorbingPrimary φ₁ k Q₁) :
    IsPhiAbsorbingPrimary φ₂ k (h.map hs Q₁) := by
  rw [isPhiAbsorbingPrimary_iff] at hQ₁ ⊢
  refine ⟨h.map_ne_top_of_ker_le hs hker hQ₁.1, fun s hs_mem hs_not ↦ ?_⟩
  choose r hr using fun i ↦ hs (s i)
  have hg : h (gIter (m := m) (n := n) k r) = gIter (m := m) (n := n) k s := by
    rw [h.map_gIter]
    congr 1
    funext i
    exact hr i
  have hcomap : h.comap (h.map hs Q₁) = Q₁ := h.comap_map_eq_of_ker_le hs hker
  have hr_mem : gIter (m := m) (n := n) k r ∈ Q₁ := by
    rw [← hcomap, KrasnerMNHom.mem_comap, hg]
    exact hs_mem
  have hr_not : gIter (m := m) (n := n) k r ∉ evalSet φ₁ Q₁ := by
    intro hmem
    rw [← hcomap, hh.evalSet_comap (h.map hs Q₁)] at hmem
    exact hs_not (hg ▸ hmem)
  rcases hQ₁.2 r hr_mem hr_not with hfirst | ⟨S, hScard, hSne, hSrad⟩
  · left
    rw [KrasnerMNHom.mem_map]
    refine ⟨CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r, hfirst, ?_⟩
    rw [h.map_finsetProd]
    exact CommKrasnerMNHyperring.finsetProd_congr rfl fun i _ ↦ hr i
  · right
    refine ⟨S, hScard, hSne, h.map_radical_le hs Q₁ (KrasnerMNHom.mem_map.mpr
      ⟨CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r, hSrad, ?_⟩)⟩
    rw [h.map_finsetProd]
    exact CommKrasnerMNHyperring.finsetProd_congr rfl fun i _ ↦ hr i

/-- If `Q` is `φ-(k, n)`-absorbing primary and `P ≤ Q`, then `Q / P` is
`(quotientFn P φ)-(k, n)`-absorbing primary in `R / P`. Note that the containment hypothesis
`P ≤ Q` strictly generalizes assuming `P ⊆ φ(Q) ⊆ Q` and `IsReductionFn φ` (and also handles
`φ Q = none`). -/
theorem IsPhiAbsorbingPrimary.quotient {m n k : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]
    {φ : HyperidealFn m n R} {P Q : Hyperideal m n R} (hPQ : P ≤ Q)
    (hQ : IsPhiAbsorbingPrimary φ k Q) :
    IsPhiAbsorbingPrimary (quotientFn P φ) k (QuotientHyperring.mapIdeal P Q) := by
  rw [isPhiAbsorbingPrimary_iff] at hQ ⊢
  refine ⟨(QuotientHyperring.mapIdeal_ne_top_iff_of_le hPQ).mpr hQ.1, fun s hs_mem hs_not ↦ ?_⟩
  let π := QuotientHyperring.mkHom P
  choose r hr using fun i ↦ QuotientHyperring.mkHom_surjective P (s i)
  have hg : π (gIter (m := m) (n := n) k r) = gIter (m := m) (n := n) k s := by
    rw [π.map_gIter]
    congr 1
    funext i
    exact hr i
  have hr_mem : gIter (m := m) (n := n) k r ∈ Q := by
    rw [← QuotientHyperring.mem_mapIdeal_iff_of_le hPQ, hg]
    exact hs_mem
  have hr_not : gIter (m := m) (n := n) k r ∉ evalSet φ Q := by
    intro hmem
    rcases mem_evalSet_iff.mp hmem with ⟨J, hφQ, hJ⟩
    have hqφ : quotientFn P φ (QuotientHyperring.mapIdeal P Q) =
        some (QuotientHyperring.mapIdeal P J) := by
      rw [quotientFn_mapIdeal hPQ, hφQ]
      rfl
    have hmem' : gIter (m := m) (n := n) k s ∈ QuotientHyperring.mapIdeal P J :=
      hg ▸ QuotientHyperring.mkHom_mem_mapIdeal hJ
    exact hs_not (by rw [evalSet_eq_coe_of_some hqφ]; exact hmem')
  rcases hQ.2 r hr_mem hr_not with hfirst | ⟨S, hScard, hSne, hSrad⟩
  · left
    have hprod : π (CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r) =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) s := by
      rw [π.map_finsetProd]
      exact CommKrasnerMNHyperring.finsetProd_congr rfl fun i _ ↦ hr i
    rw [← hprod, QuotientHyperring.mem_mapIdeal_iff_of_le hPQ]
    exact hfirst
  · right
    refine ⟨S, hScard, hSne, ?_⟩
    rw [QuotientHyperring.radical_mapIdeal_of_le hPQ]
    have hprod : π (CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r) =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S s := by
      rw [π.map_finsetProd]
      exact CommKrasnerMNHyperring.finsetProd_congr rfl fun i _ ↦ hr i
    rw [← hprod, QuotientHyperring.mem_mapIdeal_iff_of_le (le_trans hPQ Q.le_radical)]
    exact hSrad

/-- Coordinate projection for finite direct products: if every coordinate hyperideal `Q j` is
proper and `piHyperideal Q` is `(piFn φ)-(k + 1, n)`-absorbing primary, then each `Q i` is
`(φ i)-(k, n)`-absorbing primary. -/
theorem IsPhiAbsorbingPrimary.of_piHyperideal_succ {m n k : ℕ}
    {R : Fin (k * (n - 1) + 1) → Type*}
    [∀ j, CommKrasnerMNHyperring m n (R j)]
    {φ : ∀ j, HyperidealFn m n (R j)}
    {Q : ∀ j, Hyperideal m n (R j)}
    (hproper : ∀ j, Q j ≠ ⊤)
    (hpi : IsPhiAbsorbingPrimary (piFn φ) (k + 1) (piHyperideal Q))
    (i : Fin (k * (n - 1) + 1)) :
    IsPhiAbsorbingPrimary (φ i) k (Q i) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R i)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isPhiAbsorbingPrimary_iff]
    refine ⟨hproper i, fun r hr _ ↦ Or.inl ?_⟩
    have hfirst_univ : firstSub 0 n = Finset.univ := by
      ext t
      simp only [mem_firstSub, Finset.mem_univ, iff_true]
      have := t.2
      omega
    rwa [hfirst_univ, ← CommKrasnerMNHyperring.gIter_eq_finsetProd]
  · rw [isPhiAbsorbingPrimary_iff] at hpi ⊢
    refine ⟨hproper i, fun r hr hnot ↦ ?_⟩
    let N : ℕ := k * (n - 1) + 1
    let L : ℕ := (k - 1) * (n - 1) + 1
    have hNL : N = L + (n - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      dsimp [N, L]
      conv_lhs => rw [hk']
      rw [Nat.succ_mul]
      omega
    have hNsucc : (k + 1) * (n - 1) + 1 = N + (n - 1) := by
      dsimp [N]
      rw [Nat.succ_mul]
      omega
    let bucket : Fin N → Option (Fin (n - 1)) := fun j ↦
      if j = i then none
      else
        let idx := if j.1 < i.1 then j.1 else j.1 - 1
        some ⟨idx % (n - 1), Nat.mod_lt _ (by omega)⟩
    have hbucket_i : bucket i = none := by simp [bucket]
    have hbucket_surj : ∀ u : Fin (n - 1), ∃ j : Fin N, j ≠ i ∧ bucket j = some u := by
      intro u
      have hiN : i.1 < N := i.2
      by_cases hu : u.1 < i.1
      · have hne : (⟨u.1, by omega⟩ : Fin N) ≠ i := fun h ↦ by
          have := congrArg Fin.val h
          dsimp at this
          omega
        refine ⟨⟨u.1, by omega⟩, hne, ?_⟩
        simp only [bucket, hne, ↓reduceIte, hu]
        exact congrArg some (Fin.ext (Nat.mod_eq_of_lt u.2))
      · have hlt : u.1 + 1 < N := by
          have : 1 * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right (n - 1) hk
          have := u.2
          dsimp [N]
          omega
        have hne : (⟨u.1 + 1, hlt⟩ : Fin N) ≠ i := fun h ↦ by
          have := congrArg Fin.val h
          dsimp at this
          omega
        refine ⟨⟨u.1 + 1, hlt⟩, hne, ?_⟩
        simp only [bucket, hne, ↓reduceIte, show ¬ (u.1 + 1 < i.1) by omega, Nat.add_sub_cancel]
        exact congrArg some (Fin.ext (Nat.mod_eq_of_lt u.2))
    let a : Fin ((k + 1) * (n - 1) + 1) → ∀ j : Fin N, R j := fun t j ↦
      if h1 : t.1 < L then
        if hji : j = i then hji ▸ r ⟨t.1, by omega⟩ else 1
      else if h2 : t.1 < N then
        if bucket j = some ⟨t.1 - L, by omega⟩ then 0 else 1
      else
        if hji : j = i then hji ▸ r ⟨t.1 - (n - 1), by have := t.2; omega⟩ else 1
    let B2 : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
      Finset.univ.filter fun t ↦ L ≤ t.1 ∧ t.1 < N
    let proj : Fin ((k + 1) * (n - 1) + 1) → Fin N := fun t ↦
      if h : t.1 < L then ⟨t.1, by omega⟩ else ⟨t.1 - (n - 1), by have := t.2; omega⟩
    have hproj_inj : Set.InjOn proj {t | t ∉ B2} := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Set.mem_ofPred_eq, B2, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have hval := congrArg Fin.val heq
      by_cases h1 : t₁.1 < L <;> by_cases h2 : t₂.1 < L
      · simp only [proj, h1, h2, ↓reduceDIte] at hval
        exact Fin.ext hval
      · simp only [proj, h1, h2, ↓reduceDIte] at hval
        omega
      · simp only [proj, h1, h2, ↓reduceDIte] at hval
        omega
      · simp only [proj, h1, h2, ↓reduceDIte] at hval
        exact Fin.ext (by omega)
    have hcoord_i : ∀ S : Finset (Fin ((k + 1) * (n - 1) + 1)),
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S a i =
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) ((S \ B2).image proj) r := by
      intro S
      rw [Pi.finsetProd_apply]
      have hsplit : S = (S ∩ B2) ∪ (S \ B2) := by
        ext t
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (S ∩ B2) (S \ B2) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hsplit]
      rw [CommKrasnerMNHyperring.finsetProd_union hdisj]
      have hB2_one : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (S ∩ B2)
          (fun t ↦ a t i) = 1 := by
        calc
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (S ∩ B2) (fun t ↦ a t i)
            = CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (S ∩ B2)
                (fun _ ↦ (1 : R i)) := by
              refine CommKrasnerMNHyperring.finsetProd_congr rfl fun t ht ↦ ?_
              have htB := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2
              simp [a, hbucket_i, show ¬ (t.1 < L) by omega, htB.2]
          _ = 1 := CommKrasnerMNHyperring.finsetProd_const_one _
      rw [hB2_one, CommKrasnerMNHyperring.one_binMul,
        CommKrasnerMNHyperring.finsetProd_image (fun t₁ ht₁ t₂ ht₂ h ↦
          hproj_inj (Finset.mem_sdiff.mp ht₁).2 (Finset.mem_sdiff.mp ht₂).2 h)]
      refine CommKrasnerMNHyperring.finsetProd_congr rfl fun t ht ↦ ?_
      have htB : ¬ (L ≤ t.1 ∧ t.1 < N) := by
        simpa [B2] using (Finset.mem_sdiff.mp ht).2
      by_cases h1 : t.1 < L
      · simp [a, proj, h1]
      · simp [a, proj, h1, show ¬ (t.1 < N) by omega]
    have hg_i : gIter (m := m) (n := n) (k + 1) a i = gIter (m := m) (n := n) k r := by
      rw [CommKrasnerMNHyperring.gIter_eq_finsetProd, CommKrasnerMNHyperring.gIter_eq_finsetProd,
        hcoord_i]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, B2,
        Finset.mem_filter, iff_true]
      by_cases hx : x.1 < L
      · refine ⟨⟨x.1, by omega⟩, by dsimp; omega, ?_⟩
        simp [proj, hx]
      · refine ⟨⟨x.1 + (n - 1), by have := x.2; omega⟩, by dsimp; omega, ?_⟩
        simp only [proj, show ¬ (x.1 + (n - 1) < L) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    have hga_mem : gIter (m := m) (n := n) (k + 1) a ∈ piHyperideal Q := by
      rw [mem_piHyperideal]
      intro j
      by_cases hji : j = i
      · subst hji
        rwa [hg_i]
      · let idx := if j.1 < i.1 then j.1 else j.1 - 1
        let u : Fin (n - 1) := ⟨idx % (n - 1), Nat.mod_lt _ (by omega)⟩
        let t₀ : Fin ((k + 1) * (n - 1) + 1) := ⟨L + u.1, by have := u.2; omega⟩
        have hat₀ : a t₀ j = 0 := by
          have hb : bucket j = some u := by simp [bucket, hji, u, idx]
          have hsub : (⟨t₀.1 - L, by have := u.2; dsimp [t₀]; omega⟩ : Fin (n - 1)) = u :=
            Fin.ext (by dsimp [t₀]; omega)
          simp only [a, show ¬ (t₀.1 < L) by dsimp [t₀]; omega,
            show t₀.1 < N by have := u.2; dsimp [t₀]; omega, ↓reduceDIte, hb, hsub, ↓reduceIte]
        rw [Pi.gIter_apply]
        exact (Q j).gIter_mem_of_mem t₀ (hat₀.symm ▸ (Q j).zero_mem)
    have hga_not : gIter (m := m) (n := n) (k + 1) a ∉ evalSet (piFn φ) (piHyperideal Q) := by
      intro hmem
      have hi := (mem_evalSet_piFn_piHyperideal φ Q _).mp hmem i
      exact hnot (hg_i ▸ hi)
    rcases hpi.2 a hga_mem hga_not with hfirst | ⟨S, hScard, hSne, hSrad⟩
    · left
      have hi := (mem_piHyperideal.mp hfirst) i
      rw [hcoord_i] at hi
      have himg : (firstSub (k + 1) n \ B2).image proj = firstSub k n := by
        ext x
        simp only [Finset.mem_image, Finset.mem_sdiff, mem_firstSub, B2, Finset.mem_filter,
          Finset.mem_univ, true_and, Nat.add_sub_cancel]
        constructor
        · rintro ⟨t, ⟨htN, htB⟩, rfl⟩
          have htL : t.1 < L := by dsimp [N] at htB; omega
          simp [proj, htL, L]
        · intro hx
          have hxL : x.1 < L := hx
          refine ⟨⟨x.1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
          simp [proj, hxL]
      rwa [himg] at hi
    · right
      rw [radical_piHyperideal, mem_piHyperideal] at hSrad
      have hB2_sub : B2 ⊆ S := by
        intro t ht
        have htB := (Finset.mem_filter.mp ht).2
        let u : Fin (n - 1) := ⟨t.1 - L, by omega⟩
        rcases hbucket_surj u with ⟨j, hji, hbj⟩
        by_contra htS
        have hall1 : ∀ s ∈ S, a s j = 1 := by
          intro s hs
          have hst : s ≠ t := fun heq ↦ htS (heq ▸ hs)
          by_cases h1 : s.1 < L
          · simp [a, h1, hji]
          · by_cases h2 : s.1 < N
            · have hne_u : bucket j ≠ some ⟨s.1 - L, by omega⟩ := by
                rw [hbj]
                intro heq
                have hval := congrArg Fin.val (Option.some.inj heq)
                dsimp [u] at hval
                exact hst (Fin.ext (by omega))
              simp [a, h1, h2, hne_u]
            · simp [a, h1, h2, hji]
        have h1mem : (1 : R j) ∈ (Q j).radical := by
          have hj := hSrad j
          rw [Pi.finsetProd_apply,
            CommKrasnerMNHyperring.finsetProd_congr rfl hall1,
            CommKrasnerMNHyperring.finsetProd_const_one] at hj
          exact hj
        exact (Hyperideal.radical_ne_top_iff.mpr (hproper j))
          (Hyperideal.eq_top_iff_one_mem.mpr h1mem)
      have hB2_card : B2.card = n - 1 := by
        have himg : (Finset.univ : Finset (Fin (n - 1))).image
            (fun u : Fin (n - 1) ↦
              (⟨L + u.1, by have := u.2; omega⟩ : Fin ((k + 1) * (n - 1) + 1))) = B2 := by
          ext t
          simp only [Finset.mem_image, Finset.mem_univ, true_and, B2, Finset.mem_filter]
          constructor
          · rintro ⟨u, rfl⟩
            exact ⟨by dsimp; omega, by have := u.2; dsimp; omega⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨t.1 - L, by omega⟩, Fin.ext (by dsimp; omega)⟩
        rw [← himg, Finset.card_image_of_injective]
        · simp
        · intro u₁ u₂ h
          exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      let T := (S \ B2).image proj
      refine ⟨T, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ h ↦
            hproj_inj (Finset.mem_sdiff.mp ht₁).2 (Finset.mem_sdiff.mp ht₂).2 h),
          Finset.card_sdiff, Finset.inter_eq_left.mpr hB2_sub, hScard, hB2_card]
        simp only [Nat.add_sub_cancel]
        dsimp [N, L] at hNL ⊢
        omega
      · intro hTeq
        apply hSne
        refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_)
          (by rw [card_firstSub, hScard])
        rw [mem_firstSub, Nat.add_sub_cancel]
        by_cases htB : t ∈ B2
        · exact (Finset.mem_filter.mp htB).2.2
        · have hpt : proj t ∈ T := Finset.mem_image_of_mem proj (Finset.mem_sdiff.mpr ⟨ht, htB⟩)
          rw [hTeq, mem_firstSub] at hpt
          have htB' : ¬ (L ≤ t.1 ∧ t.1 < N) := by simpa [B2] using htB
          by_cases h1 : t.1 < L
          · dsimp [N] at hNL; omega
          · simp only [proj, h1, ↓reduceDIte] at hpt
            dsimp [N, L] at hNL htB' ⊢
            omega
      · have hi := hSrad i
        rwa [hcoord_i] at hi

end Constructions

end Papers.arxiv_2305_00364
