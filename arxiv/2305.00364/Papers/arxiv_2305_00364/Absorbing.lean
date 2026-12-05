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
# Structural Properties of $\phi$-$(k, n)$-Absorbing Hyperideals

This module formalizes Section 3 of Mahdi Anbarloei,
"$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in a Krasner
$(m,n)$-hyperring" (`arXiv:2305.00364v1`), proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00364.IsPhiAbsorbing.mono_phi`: monotonicity of $\phi$-$(k, n)$-absorbing
  hyperideals in $\phi$.
- `Papers.arxiv_2305_00364.IsPhiAbsorbing.succ_k`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbing.mono_k`: monotonicity of $\phi$-$(k, n)$-absorbing
  hyperideals in $k \ge 1$.
- `Papers.arxiv_2305_00364.IsPhiAbsorbing.of_piHyperideal_succ`: coordinate projection for
  $\phi$-$(k + 1, n)$-absorbing product hyperideals in finite direct products.
- `Papers.arxiv_2305_00364.IsPhiHom.map_eq`,
  `Papers.arxiv_2305_00364.isPhiHom_emptyFn`: forward compatibility of $\phi_1$-$\phi_2$
  epimorphisms and the empty-function example.
- `Papers.arxiv_2305_00364.IsPhiAbsorbing.comap`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbing.map`: preimage and surjective image stability of
  $\phi$-$(k, n)$-absorbing hyperideals under $\phi_1$-$\phi_2$-homomorphisms.
- `Papers.arxiv_2305_00364.IsReductionFn.quotientFn`,
  `Papers.arxiv_2305_00364.IsPhiAbsorbing.quotient`: quotient reduction functions and stability
  of $\phi$-$(k, n)$-absorbing hyperideals under quotients.

## Source correspondence

- `main.tex` (`arXiv:2305.00364v1`):
  - Section 3, Theorem 3.3 (L201): `IsPhiAbsorbing.mono_phi`.
  - Section 3, Theorem 3.4 (L207): `IsPhiAbsorbing.succ_k`, `IsPhiAbsorbing.mono_k`.
  - Section 3, Theorem 3.5 (L222): `IsPhiAbsorbing.of_piHyperideal_succ`.
  - Section 3, L246 inline lemma: `IsPhiHom.map_eq`.
  - Section 3, Example 3.6 (L247): `isPhiHom_emptyFn`.
  - Section 3, Theorem 3.7 (L250): `IsPhiAbsorbing.comap`, `IsPhiAbsorbing.map`.
  - Section 3, L264 inline lemma: `IsReductionFn.quotientFn`.
  - Section 3, Theorem 3.8 (L265): `IsPhiAbsorbing.quotient`.

In Theorem 3.5, `IsPhiAbsorbing.of_piHyperideal_succ` takes factorwise properness `∀ j, Q j ≠ ⊤`
as a hypothesis (see `README.md#formalization-notes`). In Theorem 3.7, `KrasnerMNHom` denotes
good unital homomorphisms (preserving `0` and `1`), and neither Theorem 3.7 nor Theorem 3.8
requires `IsReductionFn` (Theorem 3.8 holds under `P ≤ Q` alone, strictly generalizing
`P ⊆ φ(Q) ⊆ Q` and `IsReductionFn φ`).
-/

public section

namespace Papers.arxiv_2305_00364

open Hyperstructure

/-! ### Section 1: Monotonicity in $\phi$ and in $k$ -/

section Monotonicity

variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- Monotonicity in `φ`: if `evalSet φ₁ I ⊆ evalSet φ₂ I` for all hyperideals `I`, then every
`φ₁-(k, n)`-absorbing hyperideal is `φ₂-(k, n)`-absorbing. -/
theorem IsPhiAbsorbing.mono_phi {k : ℕ} {φ₁ φ₂ : HyperidealFn m n R}
    {Q : Hyperideal m n R}
    (hφ : ∀ I : Hyperideal m n R, evalSet φ₁ I ⊆ evalSet φ₂ I)
    (hQ : IsPhiAbsorbing φ₁ k Q) :
    IsPhiAbsorbing φ₂ k Q := by
  rw [isPhiAbsorbing_iff] at hQ ⊢
  exact ⟨hQ.1, fun r hr hnot ↦ hQ.2 r hr fun hmem ↦ hnot (hφ Q hmem)⟩

/-- Step increase in `k`: for `1 ≤ k`, every `φ-(k, n)`-absorbing hyperideal is
`φ-(k + 1, n)`-absorbing. -/
theorem IsPhiAbsorbing.succ_k {k : ℕ} {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hk : 1 ≤ k) (hQ : IsPhiAbsorbing φ k Q) :
    IsPhiAbsorbing φ (k + 1) Q := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  have hmul : (k + 1) * (n - 1) = k * (n - 1) + (n - 1) := Nat.succ_mul k (n - 1)
  have hkmul : k * (n - 1) = (k - 1) * (n - 1) + (n - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]
  rw [isPhiAbsorbing_iff] at hQ ⊢
  refine ⟨hQ.1, fun r hr hnot ↦ ?_⟩
  let tail : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
    Finset.univ.filter fun i ↦ k * (n - 1) ≤ i.1
  let emb : Fin (k * (n - 1) + 1) → Fin ((k + 1) * (n - 1) + 1) :=
    fun i ↦ ⟨i.1, by have := i.2; omega⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let last : Fin (k * (n - 1) + 1) := ⟨k * (n - 1), by omega⟩
  let r' : Fin (k * (n - 1) + 1) → R := fun i ↦
    if h : i.1 < k * (n - 1) then r ⟨i.1, by omega⟩
    else CommKrasnerMNHyperring.finsetProd (m := m) (n := n) tail r
  have htail_card : tail.card = n := by
    let f : Fin n → Fin ((k + 1) * (n - 1) + 1) := fun j ↦
      ⟨k * (n - 1) + j.1, by have := j.2; omega⟩
    have hf_inj : Function.Injective f := fun a b h ↦ by
      have hv := congrArg Fin.val h
      dsimp [f] at hv
      exact Fin.ext (by omega)
    have himg : Finset.univ.image f = tail := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, tail, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        dsimp [f]
        omega
      · intro hx
        refine ⟨⟨x.1 - k * (n - 1), by have := x.2; omega⟩, ?_⟩
        exact Fin.ext (by dsimp [f]; omega)
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj_tail : ∀ T : Finset (Fin (k * (n - 1) + 1)),
      Disjoint tail ((T.erase last).image emb) := by
    intro T
    rw [Finset.disjoint_left]
    intro x hxt hximg
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hxt
    rcases Finset.mem_image.mp hximg with ⟨i, hi, rfl⟩
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hlt : i.1 < k * (n - 1) := by
      have hi2 := i.2
      have hv : i.1 ≠ k * (n - 1) := fun h ↦ hne (Fin.ext h)
      omega
    dsimp [emb] at hxt
    omega
  have hprod_erase : ∀ T : Finset (Fin (k * (n - 1) + 1)),
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (T.erase last) r' =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) ((T.erase last).image emb) r := by
    intro T
    rw [CommKrasnerMNHyperring.finsetProd_image (fun _ _ _ _ h ↦ hemb_inj h)]
    refine CommKrasnerMNHyperring.finsetProd_congr rfl fun i hi ↦ ?_
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hlt : i.1 < k * (n - 1) := by
      have hi2 := i.2
      have hv : i.1 ≠ k * (n - 1) := fun h ↦ hne (Fin.ext h)
      omega
    simp only [r', hlt, ↓reduceDIte, emb]
  have hprod_mem_last : ∀ T : Finset (Fin (k * (n - 1) + 1)), last ∈ T →
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) T r' =
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n)
          (tail ∪ (T.erase last).image emb) r := by
    intro T hmem
    have hins : T = insert last (T.erase last) := (Finset.insert_erase hmem).symm
    conv_lhs => rw [hins]
    rw [CommKrasnerMNHyperring.finsetProd_insert (Finset.notMem_erase last T),
      CommKrasnerMNHyperring.finsetProd_union (hdisj_tail T), ← hprod_erase T]
    have hrl : r' last = CommKrasnerMNHyperring.finsetProd (m := m) (n := n) tail r := by
      simp only [r', last, lt_irrefl, ↓reduceDIte]
    rw [hrl]
  have huniv_eq : tail ∪ (Finset.univ.erase last).image emb = Finset.univ := by
    ext x
    simp only [Finset.mem_union, tail, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase, and_true, iff_true]
    by_cases hx : k * (n - 1) ≤ x.1
    · exact Or.inl hx
    · right
      refine ⟨⟨x.1, by omega⟩, fun h ↦ ?_, Fin.ext rfl⟩
      have hv := congrArg Fin.val h
      dsimp [last] at hv
      omega
  have hgEq : gIter (m := m) (n := n) k r' = gIter (m := m) (n := n) (k + 1) r := by
    rw [CommKrasnerMNHyperring.gIter_eq_finsetProd, CommKrasnerMNHyperring.gIter_eq_finsetProd,
      hprod_mem_last Finset.univ (Finset.mem_univ last), huniv_eq]
  rcases hQ.2 r' (hgEq.symm ▸ hr) (hgEq.symm ▸ hnot) with ⟨S', hS'card, hS'mem⟩
  by_cases hlast : last ∈ S'
  · refine ⟨tail ∪ (S'.erase last).image emb, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hdisj_tail S'),
        Finset.card_image_of_injective _ hemb_inj, Finset.card_erase_of_mem hlast,
        htail_card, hS'card]
      simp only [Nat.add_sub_cancel]
      omega
    · rwa [← hprod_mem_last S' hlast]
  · let extra : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
      Finset.univ.filter fun i ↦ k * (n - 1) + 1 ≤ i.1
    have hextra_card : extra.card = n - 1 := by
      let f : Fin (n - 1) → Fin ((k + 1) * (n - 1) + 1) := fun j ↦
        ⟨k * (n - 1) + 1 + j.1, by have := j.2; omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦ by
        have hv := congrArg Fin.val h
        dsimp [f] at hv
        exact Fin.ext (by omega)
      have himg : Finset.univ.image f = extra := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, extra, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          dsimp [f]
          omega
        · intro hx
          refine ⟨⟨x.1 - (k * (n - 1) + 1), by have := x.2; omega⟩, ?_⟩
          exact Fin.ext (by dsimp [f]; omega)
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hS'er : S'.erase last = S' := Finset.erase_eq_of_notMem hlast
    have hdisj_extra : Disjoint (S'.image emb) extra := by
      rw [Finset.disjoint_left]
      intro x hximg hxex
      rcases Finset.mem_image.mp hximg with ⟨i, _, rfl⟩
      simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and, emb] at hxex
      have hi2 := i.2
      omega
    refine ⟨S'.image emb ∪ extra, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj_extra,
        Finset.card_image_of_injective _ hemb_inj, hS'card, hextra_card, Nat.add_sub_cancel]
      omega
    · rw [CommKrasnerMNHyperring.finsetProd_union hdisj_extra]
      refine Q.binMul_mem_right _ ?_
      rw [← hS'er, ← hprod_erase S', hS'er]
      exact hS'mem

/-- Monotonicity in `k`: for `1 ≤ k ≤ s`, every `φ-(k, n)`-absorbing hyperideal is
`φ-(s, n)`-absorbing. -/
theorem IsPhiAbsorbing.mono_k {k s : ℕ} {φ : HyperidealFn m n R} {Q : Hyperideal m n R}
    (hk : 1 ≤ k) (hks : k ≤ s) (hQ : IsPhiAbsorbing φ k Q) :
    IsPhiAbsorbing φ s Q :=
  Nat.le_induction hQ (fun _ hkt ih ↦ ih.succ_k (le_trans hk hkt)) s hks

end Monotonicity

/-! ### Section 2: Direct Products and $\phi_1$-$\phi_2$-Homomorphisms -/

section ProductsAndHoms

/-- Coordinate projection for finite direct products: if every coordinate hyperideal `Q j` is
proper and `piHyperideal Q` is `(piFn φ)-(k + 1, n)`-absorbing, then each `Q i` is
`(φ i)-(k, n)`-absorbing. -/
theorem IsPhiAbsorbing.of_piHyperideal_succ {m n k : ℕ}
    {R : Fin (k * (n - 1) + 1) → Type*}
    [∀ j, CommKrasnerMNHyperring m n (R j)]
    {φ : ∀ j, HyperidealFn m n (R j)}
    {Q : ∀ j, Hyperideal m n (R j)}
    (hproper : ∀ j, Q j ≠ ⊤)
    (hpi : IsPhiAbsorbing (piFn φ) (k + 1) (piHyperideal Q))
    (i : Fin (k * (n - 1) + 1)) :
    IsPhiAbsorbing (φ i) k (Q i) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R i)
  cases k with
  | zero =>
    rw [isPhiAbsorbing_iff]
    refine ⟨hproper i, fun r hr _ ↦ ⟨Finset.univ, by simp, ?_⟩⟩
    rwa [← CommKrasnerMNHyperring.gIter_eq_finsetProd]
  | succ k =>
    rw [isPhiAbsorbing_iff] at hpi ⊢
    refine ⟨hproper i, fun r hr hnot ↦ ?_⟩
    let N : ℕ := (k + 1) * (n - 1) + 1
    let N' : ℕ := (k + 1 + 1) * (n - 1) + 1
    have hN_eq : N = k * (n - 1) + (n - 1) + 1 := by
      dsimp [N]
      rw [Nat.succ_mul]
    have hN'_eq : N' = N + (n - 1) := by
      dsimp [N', N]
      rw [Nat.succ_mul]
      omega
    let rank : Fin N → ℕ := fun j ↦ if j.1 < i.1 then j.1 else j.1 - 1
    let bucket : Fin N → Option (Fin (n - 1)) := fun j ↦
      if j = i then none else some ⟨min (rank j) (n - 2), by omega⟩
    have hbucket_i : bucket i = none := by simp [bucket]
    have hbucket_surj : ∀ u : Fin (n - 1), ∃ j : Fin N, j ≠ i ∧ bucket j = some u := by
      intro u
      have hu2 := u.2
      have hi2 := i.2
      by_cases hu : u.1 < i.1
      · let j : Fin N := ⟨u.1, by omega⟩
        have hjne : j ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [j] at hv
          omega
        have hrank : rank j = u.1 := by simp only [rank, j, hu, ↓reduceIte]
        refine ⟨j, hjne, ?_⟩
        simp only [bucket, hjne, ↓reduceIte, hrank]
        congr 1
        exact Fin.ext (by dsimp; omega)
      · let j : Fin N := ⟨u.1 + 1, by omega⟩
        have hjne : j ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [j] at hv
          omega
        have hrank : rank j = u.1 := by
          simp only [rank, j, show ¬ (u.1 + 1 < i.1) by omega, ↓reduceIte, Nat.add_sub_cancel]
        refine ⟨j, hjne, ?_⟩
        simp only [bucket, hjne, ↓reduceIte, hrank]
        congr 1
        exact Fin.ext (by dsimp; omega)
    let a : Fin N' → ∀ j : Fin N, R j := fun t j ↦
      if ht : t.1 < N then
        if hj : j = i then hj ▸ r ⟨t.1, ht⟩ else 1
      else
        if bucket j = some ⟨t.1 - N, by have := t.2; omega⟩ then 0 else 1
    let emb : Fin N → Fin N' := fun x ↦ ⟨x.1, by have := x.2; omega⟩
    have hemb_inj : Function.Injective emb := fun x y h ↦
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    let lowOf (S : Finset (Fin N')) : Finset (Fin N) :=
      Finset.univ.filter fun x ↦ emb x ∈ S
    have himg_low : ∀ S : Finset (Fin N'),
        (lowOf S).image emb = S.filter fun t : Fin N' ↦ t.1 < N := by
      intro S
      ext t
      simp only [Finset.mem_image, lowOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨hxS, x.2⟩
      · rintro ⟨htS, htlt⟩
        exact ⟨⟨t.1, htlt⟩, htS, Fin.ext rfl⟩
    have hcoord_i : ∀ S : Finset (Fin N'),
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S a i =
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (lowOf S) r := by
      intro S
      rw [Pi.finsetProd_apply]
      let S_lo : Finset (Fin N') := S.filter fun t ↦ t.1 < N
      let S_hi : Finset (Fin N') := S.filter fun t ↦ ¬ t.1 < N
      have hdisj : Disjoint S_lo S_hi := by
        rw [Finset.disjoint_filter]
        intro _ _ h1 h2
        exact h2 h1
      have hunion : S_lo ∪ S_hi = S := by
        ext t
        simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
        by_cases ht : t.1 < N <;> simp [ht]
      conv_lhs => rw [← hunion]
      rw [CommKrasnerMNHyperring.finsetProd_union hdisj]
      have hhi_one : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S_hi
          (fun t ↦ a t i) = 1 := by
        calc
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S_hi (fun t ↦ a t i)
            = CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S_hi (fun _ ↦ (1 : R i)) := by
                refine CommKrasnerMNHyperring.finsetProd_congr rfl fun t ht ↦ ?_
                have hnotlt : ¬ t.1 < N := (Finset.mem_filter.mp ht).2
                simp [a, hnotlt, hbucket_i]
          _ = 1 := CommKrasnerMNHyperring.finsetProd_const_one S_hi
      rw [hhi_one, CommKrasnerMNHyperring.binMul_one, show S_lo = (lowOf S).image emb from
        (himg_low S).symm, CommKrasnerMNHyperring.finsetProd_image (fun _ _ _ _ h ↦ hemb_inj h)]
      refine CommKrasnerMNHyperring.finsetProd_congr rfl fun x _ ↦ ?_
      simp [a, emb, x.2]
    have hlow_univ : lowOf Finset.univ = Finset.univ := by
      ext x
      simp [lowOf]
    have hg_i : gIter (m := m) (n := n) (k + 1 + 1) a i =
        gIter (m := m) (n := n) (k + 1) r := by
      rw [CommKrasnerMNHyperring.gIter_eq_finsetProd, CommKrasnerMNHyperring.gIter_eq_finsetProd,
        hcoord_i Finset.univ, hlow_univ]
    have hga_mem : gIter (m := m) (n := n) (k + 1 + 1) a ∈ piHyperideal Q := by
      rw [mem_piHyperideal]
      intro j
      by_cases hji : j = i
      · subst hji
        rwa [hg_i]
      · let u : Fin (n - 1) := ⟨min (rank j) (n - 2), by omega⟩
        let t₀ : Fin N' := ⟨N + u.1, by have := u.2; omega⟩
        have hat₀ : a t₀ j = 0 := by
          have hb : bucket j = some u := by simp [bucket, hji, u]
          have hsub : (⟨t₀.1 - N, by have := t₀.2; omega⟩ : Fin (n - 1)) = u :=
            Fin.ext (by dsimp [t₀]; omega)
          have hnotlt : ¬ t₀.1 < N := by dsimp [t₀]; omega
          simp [a, hnotlt, hb, hsub]
        rw [Pi.gIter_apply]
        exact (Q j).gIter_mem_of_mem t₀ (hat₀.symm ▸ (Q j).zero_mem)
    have hga_not : gIter (m := m) (n := n) (k + 1 + 1) a ∉
        evalSet (piFn φ) (piHyperideal Q) := by
      intro hmem
      have hi := (mem_evalSet_piFn_piHyperideal φ Q _).mp hmem i
      exact hnot (hg_i ▸ hi)
    rcases hpi.2 a hga_mem hga_not with ⟨S, hScard, hSmem⟩
    have hhi_sub : ∀ t : Fin N', ¬ t.1 < N → t ∈ S := by
      intro t ht
      by_contra htS
      let u : Fin (n - 1) := ⟨t.1 - N, by have := t.2; omega⟩
      rcases hbucket_surj u with ⟨j, hji, hbj⟩
      have hall1 : ∀ s ∈ S, a s j = 1 := by
        intro s hs
        have hst : s ≠ t := fun heq ↦ htS (heq ▸ hs)
        by_cases hs1 : s.1 < N
        · simp [a, hs1, hji]
        · have hne_u : bucket j ≠ some ⟨s.1 - N, by have := s.2; omega⟩ := by
            rw [hbj]
            intro heq
            have hval := congrArg Fin.val (Option.some.inj heq)
            dsimp [u] at hval
            exact hst (Fin.ext (by omega))
          simp [a, hs1, hne_u]
      have h1mem : (1 : R j) ∈ Q j := by
        have hj := (mem_piHyperideal.mp hSmem) j
        rw [Pi.finsetProd_apply,
          CommKrasnerMNHyperring.finsetProd_congr rfl hall1,
          CommKrasnerMNHyperring.finsetProd_const_one] at hj
        exact hj
      exact (Hyperideal.ne_top_iff_one_not_mem.mp (hproper j)) h1mem
    let S_lo : Finset (Fin N') := S.filter fun t ↦ t.1 < N
    let S_hi : Finset (Fin N') := S.filter fun t ↦ ¬ t.1 < N
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2 h1
    have hunion : S_lo ∪ S_hi = S := by
      ext t
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      by_cases ht : t.1 < N <;> simp [ht]
    have hShi_card : S_hi.card = n - 1 := by
      let f : Fin (n - 1) → Fin N' := fun u ↦ ⟨N + u.1, by have := u.2; omega⟩
      have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
        have hv := congrArg Fin.val h
        dsimp [f] at hv
        exact Fin.ext (by omega)
      have himg : Finset.univ.image f = S_hi := by
        ext t
        simp only [Finset.mem_image, Finset.mem_univ, true_and, S_hi, Finset.mem_filter]
        constructor
        · rintro ⟨u, rfl⟩
          have hnotlt : ¬ (f u).1 < N := by dsimp [f]; omega
          exact ⟨hhi_sub (f u) hnotlt, hnotlt⟩
        · rintro ⟨_, hnotlt⟩
          refine ⟨⟨t.1 - N, by have := t.2; omega⟩, ?_⟩
          exact Fin.ext (by dsimp [f]; omega)
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    refine ⟨lowOf S, ?_, ?_⟩
    · have hSlo_card : S_lo.card = (lowOf S).card := by
        rw [show S_lo = (lowOf S).image emb from (himg_low S).symm,
          Finset.card_image_of_injective _ hemb_inj]
      have hsum : S_lo.card + S_hi.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [Nat.add_sub_cancel] at hScard ⊢
      dsimp [N] at hN_eq hScard
      omega
    · rw [← hcoord_i S]
      exact (mem_piHyperideal.mp hSmem) i

private lemma map_comap_eq {m n : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h) (K : Hyperideal m n R₂) :
    h.map hs (h.comap K) = K := by
  ext y
  rcases hs y with ⟨x, rfl⟩
  simp only [KrasnerMNHom.mem_map, KrasnerMNHom.mem_comap]
  exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Forward compatibility of a `φ₁`-`φ₂`-epimorphism on hyperideals containing `h.ker`. -/
theorem IsPhiHom.map_eq {m n : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    {h : KrasnerMNHom m n R₁ R₂} (hs : Function.Surjective h)
    {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂}
    (hh : IsPhiHom h φ₁ φ₂) {I₁ : Hyperideal m n R₁} (hker : h.ker ≤ I₁) :
    φ₂ (h.map hs I₁) = (φ₁ I₁).map (h.map hs) := by
  have h1 : φ₁ I₁ = (φ₂ (h.map hs I₁)).map h.comap := by
    have := (isPhiHom_iff.mp hh) (h.map hs I₁)
    rwa [h.comap_map_eq_of_ker_le hs hker] at this
  rw [h1]
  cases φ₂ (h.map hs I₁) with
  | none => rfl
  | some K => simp [map_comap_eq h hs K]

/-- Every good unital homomorphism is an `emptyFn`-`emptyFn`-homomorphism. -/
theorem isPhiHom_emptyFn {m n : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    (h : KrasnerMNHom m n R₁ R₂) :
    IsPhiHom h (emptyFn m n R₁) (emptyFn m n R₂) := by
  rw [isPhiHom_iff]
  intro I₂
  simp

/-- The preimage of a `φ₂-(k, n)`-absorbing hyperideal under a `φ₁`-`φ₂`-homomorphism is
`φ₁-(k, n)`-absorbing. -/
theorem IsPhiAbsorbing.comap {m n k : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    {h : KrasnerMNHom m n R₁ R₂}
    {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂}
    (hh : IsPhiHom h φ₁ φ₂) {Q₂ : Hyperideal m n R₂}
    (hQ₂ : IsPhiAbsorbing φ₂ k Q₂) :
    IsPhiAbsorbing φ₁ k (h.comap Q₂) := by
  rw [isPhiAbsorbing_iff] at hQ₂ ⊢
  refine ⟨h.comap_ne_top hQ₂.1, fun r hr hnot ↦ ?_⟩
  have hr₂ : gIter (m := m) (n := n) k (fun i ↦ h (r i)) ∈ Q₂ := by
    rw [← h.map_gIter]
    exact KrasnerMNHom.mem_comap.mp hr
  have hnot₂ : gIter (m := m) (n := n) k (fun i ↦ h (r i)) ∉ evalSet φ₂ Q₂ := by
    rw [← h.map_gIter]
    intro hmem
    exact hnot (by rw [hh.evalSet_comap Q₂]; exact hmem)
  rcases hQ₂.2 (fun i ↦ h (r i)) hr₂ hnot₂ with ⟨S, hScard, hSmem⟩
  refine ⟨S, hScard, ?_⟩
  rw [KrasnerMNHom.mem_comap, h.map_finsetProd]
  exact hSmem

/-- The surjective image of a `φ₁-(k, n)`-absorbing hyperideal containing `h.ker` under a
`φ₁`-`φ₂`-homomorphism is `φ₂-(k, n)`-absorbing. -/
theorem IsPhiAbsorbing.map {m n k : ℕ} {R₁ R₂ : Type*}
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    {h : KrasnerMNHom m n R₁ R₂} (hs : Function.Surjective h)
    {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂}
    (hh : IsPhiHom h φ₁ φ₂) {Q₁ : Hyperideal m n R₁}
    (hker : h.ker ≤ Q₁) (hQ₁ : IsPhiAbsorbing φ₁ k Q₁) :
    IsPhiAbsorbing φ₂ k (h.map hs Q₁) := by
  rw [isPhiAbsorbing_iff] at hQ₁ ⊢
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
  rcases hQ₁.2 r hr_mem hr_not with ⟨S, hScard, hSmem⟩
  refine ⟨S, hScard, ?_⟩
  rw [KrasnerMNHom.mem_map]
  refine ⟨CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r, hSmem, ?_⟩
  rw [h.map_finsetProd]
  exact CommKrasnerMNHyperring.finsetProd_congr rfl fun i _ ↦ hr i

end ProductsAndHoms

/-! ### Section 3: Quotient Krasner $(m, n)$-Hyperrings -/

section Quotients

variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- If `φ` is a reduction function on `R`, then `quotientFn P φ` is a reduction function on
`QuotientHyperring P`. -/
theorem IsReductionFn.quotientFn {φ : HyperidealFn m n R} (hφ : IsReductionFn φ)
    (P : Hyperideal m n R) :
    IsReductionFn (quotientFn P φ) := by
  rw [isReductionFn_iff] at hφ ⊢
  refine ⟨fun J x hx ↦ ?_, fun J₁ J₂ hJ x hx ↦ ?_⟩
  · let I := (QuotientHyperring.mkHom P).comap J
    rcases mem_evalSet_iff.mp hx with ⟨M, hM, hxM⟩
    rw [quotientFn_def, Option.map_eq_some_iff] at hM
    rcases hM with ⟨K, hφI, rfl⟩
    have hKI : K ≤ I := fun r hr ↦ hφ.1 I (by rw [evalSet_eq_coe_of_some hφI]; exact hr)
    have hxI : x ∈ QuotientHyperring.mapIdeal P I := QuotientHyperring.mapIdeal_mono P hKI hxM
    rwa [QuotientHyperring.mapIdeal_comap P J] at hxI
  · let I₁ := (QuotientHyperring.mkHom P).comap J₁
    let I₂ := (QuotientHyperring.mkHom P).comap J₂
    have hI₁₂ : I₁ ≤ I₂ := (QuotientHyperring.mkHom P).comap_mono hJ
    rcases mem_evalSet_iff.mp hx with ⟨M₁, hM₁, hxM₁⟩
    rw [quotientFn_def, Option.map_eq_some_iff] at hM₁
    rcases hM₁ with ⟨K₁, hφI₁, rfl⟩
    have hsub : evalSet φ I₁ ⊆ evalSet φ I₂ := hφ.2 I₁ I₂ hI₁₂
    rw [evalSet_eq_coe_of_some hφI₁] at hsub
    have hnonempty : (evalSet φ I₂).Nonempty :=
      ⟨0, hsub K₁.zero_mem⟩
    rcases hnonempty with ⟨y, hy⟩
    rcases mem_evalSet_iff.mp hy with ⟨K₂, hφI₂, _⟩
    have hK₁₂ : K₁ ≤ K₂ := fun r hr ↦ by
      have hr' := hsub hr
      rwa [evalSet_eq_coe_of_some hφI₂] at hr'
    refine mem_evalSet_iff.mpr
      ⟨QuotientHyperring.mapIdeal P K₂, ?_, QuotientHyperring.mapIdeal_mono P hK₁₂ hxM₁⟩
    rw [quotientFn_def, hφI₂]
    rfl

/-- If `Q` is `φ-(k, n)`-absorbing and `P ≤ Q`, then `Q / P` is
`(quotientFn P φ)-(k, n)`-absorbing in `R / P`. Note that the containment hypothesis `P ≤ Q`
strictly generalizes assuming `P ⊆ φ(Q) ⊆ Q` and `IsReductionFn φ`. -/
theorem IsPhiAbsorbing.quotient {k : ℕ} {φ : HyperidealFn m n R} {P Q : Hyperideal m n R}
    (hPQ : P ≤ Q) (hQ : IsPhiAbsorbing φ k Q) :
    IsPhiAbsorbing (quotientFn P φ) k (QuotientHyperring.mapIdeal P Q) := by
  rw [isPhiAbsorbing_iff] at hQ ⊢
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
  rcases hQ.2 r hr_mem hr_not with ⟨S, hScard, hSmem⟩
  refine ⟨S, hScard, ?_⟩
  have hprod : π (CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r) =
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S s := by
    rw [π.map_finsetProd]
    exact CommKrasnerMNHyperring.finsetProd_congr rfl fun i _ ↦ hr i
  rw [← hprod, QuotientHyperring.mem_mapIdeal_iff_of_le hPQ]
  exact hSmem

end Quotients

end Papers.arxiv_2305_00364
