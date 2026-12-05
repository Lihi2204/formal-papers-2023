module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "(weakly) (s,n)-closed
   hyperideals", arXiv:2305.13502, https://arxiv.org/abs/2305.13502. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13502.Defs

import Papers.arxiv_2305_13502.WeaklyClosed

/-!
# Cartesian Products of `(weakly) (s,n)-Closed Hyperideals`

This module formalizes the Cartesian product results from Section 3 of Mahdi Anbarloei,
*"(weakly) $(s,n)$-closed hyperideals"* (`arXiv:2305.13502`, lines 346–396).

## Main declarations

- `thm25_prod_univ_iff`, `thm25_univ_prod_iff`: `Q₁ × G₂` is weakly `(s, n)`-closed if and only
  if `Q₁` is `(s, n)`-closed if and only if `Q₁ × G₂` is `(s, n)`-closed (and symmetrically for
  `G₁ × Q₂`).
- `lem26_prod_isCHyperideal_iff`: `I₁ × I₂` is a `C`-hyperideal of `G₁ × G₂` if and only if
  both `I₁` and `I₂` are `C`-hyperideals.
- `hyperideal_eq_prod_of_isScalarHyperringIdentity`: canonical decomposition `Q = Q₁ × Q₂` of any
  hyperideal in `G₁ × G₂` when `G₁` and `G₂` have scalar identities.
- `thm27_prod_isWeaklySNClosed_not_isSNClosed_iff`: full characterization of weakly
  `(s, n)`-closed `C`-hyperideals of `G₁ × G₂` that fail to be `(s, n)`-closed.

## Source correspondence

- `main.tex`: Section 3 (L346–L396).

## Formalization Notes

None in this module (Theorem 25 holds without assuming `Q₁.IsCHyperideal`).
-/

public section

namespace Papers.arxiv_2305_13502

open PaperLib.Hyperring

section ProjectionsAndEmbeddings

private def fstGoodHom (G₁ G₂ : Type*) [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] : HyperringGoodHom (G₁ × G₂) G₁ where
  toAddMonoidHom := AddMonoidHom.fst G₁ G₂
  image_hmul' x y := by
    ext z
    change (∃ p ∈ HyperMul.hmul x y, p.1 = z) ↔ z ∈ HyperMul.hmul x.1 y.1
    simp only [Prod.mem_hmul_iff, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, _⟩, rfl⟩
      exact ha
    · intro hz
      obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty x.2 y.2
      exact ⟨z, w, ⟨hz, hw⟩, rfl⟩

private lemma fstGoodHom_surjective (G₁ G₂ : Type*) [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] : Function.Surjective (fstGoodHom G₁ G₂) :=
  fun x ↦ ⟨(x, 0), rfl⟩

private def sndGoodHom (G₁ G₂ : Type*) [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] : HyperringGoodHom (G₁ × G₂) G₂ where
  toAddMonoidHom := AddMonoidHom.snd G₁ G₂
  image_hmul' x y := by
    ext z
    change (∃ p ∈ HyperMul.hmul x y, p.2 = z) ↔ z ∈ HyperMul.hmul x.2 y.2
    simp only [Prod.mem_hmul_iff, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨_, hb⟩, rfl⟩
      exact hb
    · intro hz
      obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty x.1 y.1
      exact ⟨w, z, ⟨hw, hz⟩, rfl⟩

private lemma sndGoodHom_surjective (G₁ G₂ : Type*) [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] : Function.Surjective (sndGoodHom G₁ G₂) :=
  fun y ↦ ⟨(0, y), rfl⟩

private def inlGoodHom (G₁ G₂ : Type*) [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] [HyperringZeroAbsorb G₂] :
    HyperringGoodHom G₁ (G₁ × G₂) where
  toAddMonoidHom := AddMonoidHom.inl G₁ G₂
  image_hmul' x y := by
    ext ⟨a, b⟩
    change (∃ u ∈ HyperMul.hmul x y, (u, (0 : G₂)) = (a, b)) ↔
      a ∈ HyperMul.hmul x y ∧ b ∈ HyperMul.hmul (0 : G₂) 0
    rw [HyperringZeroAbsorb.zero_hmul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, heq⟩
      cases heq
      exact ⟨hu, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨a, ha, rfl⟩

private def inrGoodHom (G₁ G₂ : Type*) [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] [HyperringZeroAbsorb G₁] :
    HyperringGoodHom G₂ (G₁ × G₂) where
  toAddMonoidHom := AddMonoidHom.inr G₁ G₂
  image_hmul' x y := by
    ext ⟨a, b⟩
    change (∃ v ∈ HyperMul.hmul x y, ((0 : G₁), v) = (a, b)) ↔
      a ∈ HyperMul.hmul (0 : G₁) 0 ∧ b ∈ HyperMul.hmul x y
    rw [HyperringZeroAbsorb.zero_hmul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, heq⟩
      cases heq
      exact ⟨rfl, hv⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨b, hb, rfl⟩

private lemma prod_top_map_fst {G₁ G₂ : Type*} [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] (Q₁ : Hyperideal G₁) :
    (Q₁.prod (⊤ : Hyperideal G₂)).mapOfSurjective (fstGoodHom G₁ G₂)
      (fstGoodHom_surjective G₁ G₂) = Q₁ := by
  refine SetLike.ext fun x ↦ ?_
  rw [Hyperideal.mem_mapOfSurjective_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hxa⟩
    have ha : a ∈ Q₁ := (Hyperideal.mem_prod.mp hab).1
    change a = x at hxa
    rwa [← hxa]
  · intro hx
    refine ⟨(x, 0), Hyperideal.mem_prod.mpr ⟨hx, Hyperideal.mem_top 0⟩, rfl⟩

private lemma top_prod_map_snd {G₁ G₂ : Type*} [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] (Q₂ : Hyperideal G₂) :
    ((⊤ : Hyperideal G₁).prod Q₂).mapOfSurjective (sndGoodHom G₁ G₂)
      (sndGoodHom_surjective G₁ G₂) = Q₂ := by
  refine SetLike.ext fun y ↦ ?_
  rw [Hyperideal.mem_mapOfSurjective_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hyb⟩
    have hb : b ∈ Q₂ := (Hyperideal.mem_prod.mp hab).2
    change b = y at hyb
    rwa [← hyb]
  · intro hy
    refine ⟨(0, y), Hyperideal.mem_prod.mpr ⟨Hyperideal.mem_top 0, hy⟩, rfl⟩

private lemma one_ne_zero_of_nontrivial {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [Nontrivial G] : (1 : G) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  intro h10
  have hsing := IsScalarHyperringIdentity.one_hmul x
  rw [h10, HyperringZeroAbsorb.zero_hmul, Set.singleton_eq_singleton_iff] at hsing
  exact hx hsing.symm

end ProjectionsAndEmbeddings

section Theorem25

/-- Theorem 25 (, L357–L364): for a commutative multiplicative hyperring `G₁` and a
nontrivial commutative multiplicative hyperring `G₂` with scalar identity `1`, the following are
equivalent for any hyperideal `Q₁` of `G₁`:
1. `Q₁ × G₂` is weakly `(s, n)`-closed in `G₁ × G₂`;
2. `Q₁` is `(s, n)`-closed in `G₁`;
3. `Q₁ × G₂` is `(s, n)`-closed in `G₁ × G₂`.
(Notice `Q₁.IsCHyperideal` from L358 is not required.) -/
theorem thm25_prod_univ_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [CommMultiplicativeHyperring G₁]
    [AddCommGroup G₂] [CommMultiplicativeHyperring G₂] [One G₁] [IsScalarHyperringIdentity G₁]
    [One G₂] [IsScalarHyperringIdentity G₂] [Nontrivial G₂]
    (Q₁ : Hyperideal G₁) (s n : ℕ+) :
    (IsWeaklySNClosed (Q₁.prod (⊤ : Hyperideal G₂)) s n ↔ IsSNClosed Q₁ s n) ∧
      (IsSNClosed Q₁ s n ↔ IsSNClosed (Q₁.prod (⊤ : Hyperideal G₂)) s n) := by
  have h1ne0 : (1 : G₂) ≠ 0 := one_ne_zero_of_nontrivial
  have himp12 : IsWeaklySNClosed (Q₁.prod (⊤ : Hyperideal G₂)) s n → IsSNClosed Q₁ s n := by
    intro hQw
    have hker : ∀ p : G₁ × G₂, fstGoodHom G₁ G₂ p = 0 → p ∈ Q₁.prod (⊤ : Hyperideal G₂) := by
      rintro ⟨a, b⟩ ha0
      change a = 0 at ha0
      rw [Hyperideal.mem_prod]
      exact ⟨ha0 ▸ Q₁.zero_mem, Hyperideal.mem_top b⟩
    have hQ₁w : IsWeaklySNClosed Q₁ s n := by
      simpa [prod_top_map_fst] using
        thmHomo_right (fstGoodHom G₁ G₂) (fstGoodHom_surjective G₁ G₂) hQw hker
    refine isSNClosed_iff.mpr ⟨(isWeaklySNClosed_iff.mp hQ₁w).1, fun x hxs ↦ ?_⟩
    have h0mem : ((0 : G₁), (0 : G₂)) ∉ hpow (x, (1 : G₂)) s := by
      rw [hpow_prod, hpow_one_scalar, Set.mem_prod, Set.mem_singleton_iff]
      intro h0
      exact h1ne0 h0.2.symm
    have hsub : hpow (x, (1 : G₂)) s ⊆ ((Q₁.prod (⊤ : Hyperideal G₂) : Hyperideal (G₁ × G₂)) :
        Set (G₁ × G₂)) := by
      rw [hpow_prod]
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod] at huv
      exact Hyperideal.mem_prod.mpr ⟨hxs huv.1, Hyperideal.mem_top v⟩
    have hres := (isWeaklySNClosed_iff.mp hQw).2 (x, (1 : G₂)) h0mem hsub
    rw [hpow_prod, hpow_one_scalar] at hres
    intro u hu
    have hmem : (u, (1 : G₂)) ∈ Q₁.prod (⊤ : Hyperideal G₂) :=
      hres (Set.mk_mem_prod hu (Set.mem_singleton (1 : G₂)))
    exact (Hyperideal.mem_prod.mp hmem).1
  have himp23 : IsSNClosed Q₁ s n → IsSNClosed (Q₁.prod (⊤ : Hyperideal G₂)) s n := by
    intro hQ₁
    rcases isSNClosed_iff.mp hQ₁ with ⟨hQ₁p, hQ₁impl⟩
    refine isSNClosed_iff.mpr ⟨Hyperideal.isProper_prod_iff.mpr (Or.inl hQ₁p), fun ⟨a₁, a₂⟩ ha ↦ ?_⟩
    rw [hpow_prod] at ha ⊢
    have h1s : hpow a₁ s ⊆ (Q₁ : Set G₁) := by
      obtain ⟨w, hw⟩ := hpow_nonempty a₂ s
      intro u hu
      exact (Hyperideal.mem_prod.mp (ha (Set.mk_mem_prod hu hw))).1
    have h1n : hpow a₁ n ⊆ (Q₁ : Set G₁) := hQ₁impl a₁ h1s
    rintro ⟨u, v⟩ huv
    rw [Set.mem_prod] at huv
    exact Hyperideal.mem_prod.mpr ⟨h1n huv.1, Hyperideal.mem_top v⟩
  have himp31 : IsSNClosed (Q₁.prod (⊤ : Hyperideal G₂)) s n →
      IsWeaklySNClosed (Q₁.prod (⊤ : Hyperideal G₂)) s n :=
    IsSNClosed.isWeaklySNClosed
  exact ⟨⟨himp12, fun h ↦ himp31 (himp23 h)⟩, ⟨himp23, fun h ↦ himp12 (himp31 h)⟩⟩

/-- Symmetric version of Theorem 25 for `G₁ × Q₂` when `G₁` is nontrivial with scalar identity. -/
theorem thm25_univ_prod_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [CommMultiplicativeHyperring G₁]
    [AddCommGroup G₂] [CommMultiplicativeHyperring G₂] [One G₁] [IsScalarHyperringIdentity G₁]
    [Nontrivial G₁]
    [One G₂] [IsScalarHyperringIdentity G₂] (Q₂ : Hyperideal G₂) (s n : ℕ+) :
    (IsWeaklySNClosed ((⊤ : Hyperideal G₁).prod Q₂) s n ↔ IsSNClosed Q₂ s n) ∧
      (IsSNClosed Q₂ s n ↔ IsSNClosed ((⊤ : Hyperideal G₁).prod Q₂) s n) := by
  have h1ne0 : (1 : G₁) ≠ 0 := one_ne_zero_of_nontrivial
  have himp12 : IsWeaklySNClosed ((⊤ : Hyperideal G₁).prod Q₂) s n → IsSNClosed Q₂ s n := by
    intro hQw
    have hker : ∀ p : G₁ × G₂, sndGoodHom G₁ G₂ p = 0 → p ∈ (⊤ : Hyperideal G₁).prod Q₂ := by
      rintro ⟨a, b⟩ hb0
      change b = 0 at hb0
      rw [Hyperideal.mem_prod]
      exact ⟨Hyperideal.mem_top a, hb0 ▸ Q₂.zero_mem⟩
    have hQ₂w : IsWeaklySNClosed Q₂ s n := by
      simpa [top_prod_map_snd] using
        thmHomo_right (sndGoodHom G₁ G₂) (sndGoodHom_surjective G₁ G₂) hQw hker
    refine isSNClosed_iff.mpr ⟨(isWeaklySNClosed_iff.mp hQ₂w).1, fun y hys ↦ ?_⟩
    have h0mem : ((0 : G₁), (0 : G₂)) ∉ hpow ((1 : G₁), y) s := by
      rw [hpow_prod, hpow_one_scalar, Set.mem_prod, Set.mem_singleton_iff]
      intro h0
      exact h1ne0 h0.1.symm
    have hsub : hpow ((1 : G₁), y) s ⊆ (((⊤ : Hyperideal G₁).prod Q₂ : Hyperideal (G₁ × G₂)) :
        Set (G₁ × G₂)) := by
      rw [hpow_prod]
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod] at huv
      exact Hyperideal.mem_prod.mpr ⟨Hyperideal.mem_top u, hys huv.2⟩
    have hres := (isWeaklySNClosed_iff.mp hQw).2 ((1 : G₁), y) h0mem hsub
    rw [hpow_prod, hpow_one_scalar] at hres
    intro v hv
    have hmem : ((1 : G₁), v) ∈ (⊤ : Hyperideal G₁).prod Q₂ :=
      hres (Set.mk_mem_prod (Set.mem_singleton (1 : G₁)) hv)
    exact (Hyperideal.mem_prod.mp hmem).2
  have himp23 : IsSNClosed Q₂ s n → IsSNClosed ((⊤ : Hyperideal G₁).prod Q₂) s n := by
    intro hQ₂
    rcases isSNClosed_iff.mp hQ₂ with ⟨hQ₂p, hQ₂impl⟩
    refine isSNClosed_iff.mpr ⟨Hyperideal.isProper_prod_iff.mpr (Or.inr hQ₂p), fun ⟨a₁, a₂⟩ ha ↦ ?_⟩
    rw [hpow_prod] at ha ⊢
    have h2s : hpow a₂ s ⊆ (Q₂ : Set G₂) := by
      obtain ⟨w, hw⟩ := hpow_nonempty a₁ s
      intro v hv
      exact (Hyperideal.mem_prod.mp (ha (Set.mk_mem_prod hw hv))).2
    have h2n : hpow a₂ n ⊆ (Q₂ : Set G₂) := hQ₂impl a₂ h2s
    rintro ⟨u, v⟩ huv
    rw [Set.mem_prod] at huv
    exact Hyperideal.mem_prod.mpr ⟨Hyperideal.mem_top u, h2n huv.2⟩
  have himp31 : IsSNClosed ((⊤ : Hyperideal G₁).prod Q₂) s n →
      IsWeaklySNClosed ((⊤ : Hyperideal G₁).prod Q₂) s n :=
    IsSNClosed.isWeaklySNClosed
  exact ⟨⟨himp12, fun h ↦ himp31 (himp23 h)⟩, ⟨himp23, fun h ↦ himp12 (himp31 h)⟩⟩

end Theorem25

section Lemma26AndDecomposition

private lemma hmulList₁_prod_eq {G₁ G₂ : Type*} [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] :
    ∀ (l₁ : List G₁) (l₂ : List G₂), l₁.length = l₂.length →
      ∀ (r₁ : G₁) (r₂ : G₂),
        hmulList₁ (r₁, r₂) (List.zipWith Prod.mk l₁ l₂) = hmulList₁ r₁ l₁ ×ˢ hmulList₁ r₂ l₂
  | [], [], _, r₁, r₂ => by
    ext ⟨a, b⟩
    simp [hmulList₁_nil, Prod.ext_iff]
  | a :: as, b :: bs, hlen, r₁, r₂ => by
    have htail : as.length = bs.length := Nat.succ.inj hlen
    have ih := hmulList₁_prod_eq as bs htail a b
    rw [List.zipWith_cons_cons, hmulList₁_cons, hmulList₁_cons, hmulList₁_cons, ih]
    ext ⟨u, v⟩
    simp only [mem_hmulLeft_iff, Set.mem_prod, Prod.mem_hmul_iff, Prod.exists]
    constructor
    · rintro ⟨w₁, w₂, ⟨hw₁, hw₂⟩, hu, hv⟩
      exact ⟨⟨w₁, hw₁, hu⟩, ⟨w₂, hw₂, hv⟩⟩
    · rintro ⟨⟨w₁, hw₁, hu⟩, ⟨w₂, hw₂, hv⟩⟩
      exact ⟨w₁, w₂, ⟨hw₁, hw₂⟩, hu, hv⟩
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen

private lemma hmulList₁_zero_replicate_subset {G : Type*} [AddCommGroup G]
    [MultiplicativeHyperring G]
    (I : Hyperideal G) : ∀ (k : ℕ), hmulList₁ (0 : G) (List.replicate k (0 : G)) ⊆ (I : Set G)
  | 0 => by simp [hmulList₁_nil, Set.singleton_subset_iff]
  | k + 1 => by
    rw [List.replicate_succ, hmulList₁_cons]
    rintro z hz
    rcases mem_hmulLeft_iff.mp hz with ⟨w, _, hzw⟩
    exact I.hmul_subset_right I.zero_mem w hzw

/-- Lemma 26 (, L372–L374): `I₁ × I₂` is a `C`-hyperideal of `G₁ × G₂` if and only if
`I₁` is a `C`-hyperideal of `G₁` and `I₂` is a `C`-hyperideal of `G₂`. -/
theorem lem26_prod_isCHyperideal_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] (I₁ : Hyperideal G₁) (I₂ : Hyperideal G₂) :
    (I₁.IsCHyperideal ∧ I₂.IsCHyperideal) ↔ (I₁.prod I₂).IsCHyperideal := by
  constructor
  · rintro ⟨h1, h2⟩
    exact Hyperideal.IsCHyperideal.prod h1 h2
  · intro hprod
    refine ⟨?_, ?_⟩
    · rintro r₁ l₁ ⟨x₁, hx₁l, hx₁I⟩
      have hzero_ne : (hmulList₁ (0 : G₂) (List.replicate l₁.length (0 : G₂))).Nonempty :=
        hmulList₁_nonempty 0 (List.replicate l₁.length 0)
      obtain ⟨y₂, hy₂⟩ := hzero_ne
      have hy₂I : y₂ ∈ I₂ := hmulList₁_zero_replicate_subset I₂ l₁.length hy₂
      have hprod_eq := hmulList₁_prod_eq l₁ (List.replicate l₁.length (0 : G₂))
        (by simp) r₁ (0 : G₂)
      have hinter : (hmulList₁ (r₁, (0 : G₂))
          (List.zipWith Prod.mk l₁ (List.replicate l₁.length (0 : G₂))) ∩
            ((I₁.prod I₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂))).Nonempty := by
        refine ⟨(x₁, y₂), ?_, Hyperideal.mem_prod.mpr ⟨hx₁I, hy₂I⟩⟩
        rw [hprod_eq]
        exact Set.mk_mem_prod hx₁l hy₂
      have hsub := hprod (r₁, (0 : G₂))
        (List.zipWith Prod.mk l₁ (List.replicate l₁.length (0 : G₂))) hinter
      rw [hprod_eq] at hsub
      intro w hw
      exact (Hyperideal.mem_prod.mp (hsub (Set.mk_mem_prod hw hy₂))).1
    · rintro r₂ l₂ ⟨x₂, hx₂l, hx₂I⟩
      have hzero_ne : (hmulList₁ (0 : G₁) (List.replicate l₂.length (0 : G₁))).Nonempty :=
        hmulList₁_nonempty 0 (List.replicate l₂.length 0)
      obtain ⟨y₁, hy₁⟩ := hzero_ne
      have hy₁I : y₁ ∈ I₁ := hmulList₁_zero_replicate_subset I₁ l₂.length hy₁
      have hprod_eq := hmulList₁_prod_eq (List.replicate l₂.length (0 : G₁)) l₂
        (by simp) (0 : G₁) r₂
      have hinter : (hmulList₁ ((0 : G₁), r₂)
          (List.zipWith Prod.mk (List.replicate l₂.length (0 : G₁)) l₂) ∩
            ((I₁.prod I₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂))).Nonempty := by
        refine ⟨(y₁, x₂), ?_, Hyperideal.mem_prod.mpr ⟨hy₁I, hx₂I⟩⟩
        rw [hprod_eq]
        exact Set.mk_mem_prod hy₁ hx₂l
      have hsub := hprod ((0 : G₁), r₂)
        (List.zipWith Prod.mk (List.replicate l₂.length (0 : G₁)) l₂) hinter
      rw [hprod_eq] at hsub
      intro w hw
      exact (Hyperideal.mem_prod.mp (hsub (Set.mk_mem_prod hy₁ hw))).2

/-- In a product of multiplicative hyperrings with scalar identities, every hyperideal `Q`
decomposes canonically as `Q₁ × Q₂`. -/
theorem hyperideal_eq_prod_of_isScalarHyperringIdentity {G₁ G₂ : Type*}
    [AddCommGroup G₁] [MultiplicativeHyperring G₁] [AddCommGroup G₂] [MultiplicativeHyperring G₂]
    [One G₁]
    [IsScalarHyperringIdentity G₁] [One G₂] [IsScalarHyperringIdentity G₂]
    (Q : Hyperideal (G₁ × G₂)) :
    ∃ (Q₁ : Hyperideal G₁) (Q₂ : Hyperideal G₂), Q = Q₁.prod Q₂ := by
  refine ⟨Q.comap (inlGoodHom G₁ G₂), Q.comap (inrGoodHom G₁ G₂), SetLike.ext fun ⟨a, b⟩ ↦ ?_⟩
  rw [Hyperideal.mem_prod, Hyperideal.mem_comap_iff, Hyperideal.mem_comap_iff]
  change (a, b) ∈ Q ↔ (a, (0 : G₂)) ∈ Q ∧ ((0 : G₁), b) ∈ Q
  constructor
  · intro hab
    have hleft : ((a, (0 : G₂)) : G₁ × G₂) ∈ HyperMul.hmul (a, b) ((1 : G₁), (0 : G₂)) := by
      rw [Prod.mem_hmul_iff, IsScalarHyperringIdentity.hmul_one, HyperringZeroAbsorb.hmul_zero]
      exact ⟨Set.mem_singleton a, Set.mem_singleton (0 : G₂)⟩
    have hright : (((0 : G₁), b) : G₁ × G₂) ∈ HyperMul.hmul (a, b) ((0 : G₁), (1 : G₂)) := by
      rw [Prod.mem_hmul_iff, HyperringZeroAbsorb.hmul_zero, IsScalarHyperringIdentity.hmul_one]
      exact ⟨Set.mem_singleton (0 : G₁), Set.mem_singleton b⟩
    exact ⟨Q.hmul_subset_right hab ((1 : G₁), (0 : G₂)) hleft,
      Q.hmul_subset_right hab ((0 : G₁), (1 : G₂)) hright⟩
  · rintro ⟨ha0, h0b⟩
    have hsum : (a, (0 : G₂)) + ((0 : G₁), b) = (a, b) := by
      ext <;> simp
    rw [← hsum]
    exact Q.add_mem ha0 h0b

end Lemma26AndDecomposition

section Theorem27

private lemma prod_weakly_not_closed_left_of_tough {G₁ G₂ : Type*}
    [AddCommGroup G₁] [CommMultiplicativeHyperring G₁] [AddCommGroup G₂]
    [CommMultiplicativeHyperring G₂]
    [One G₂] [IsScalarHyperringIdentity G₂]
    {Q₁ : Hyperideal G₁} {Q₂ : Hyperideal G₂} {s n : ℕ+}
    (hQw : IsWeaklySNClosed (Q₁.prod Q₂) s n) (hQ₁p : Q₁.IsProper) (hQ₂p : Q₂.IsProper)
    {x : G₁} (hxs : hpow x s ⊆ (Q₁ : Set G₁))
    (hxn : ¬ hpow x n ⊆ (Q₁ : Set G₁)) :
    IsWeaklySNClosed Q₁ s n ∧ ¬ IsSNClosed Q₁ s n ∧
      (∀ b : G₂, hpow b s ⊆ (Q₂ : Set G₂) → (0 : G₂) ∈ hpow b s) ∧
      ((∃ a : G₁, (0 : G₁) ∉ hpow a s ∧ hpow a s ⊆ (Q₁ : Set G₁)) → IsSNClosed Q₂ s n) := by
  have hQ₁_not : ¬ IsSNClosed Q₁ s n := fun hcl ↦ hxn ((isSNClosed_iff.mp hcl).2 x hxs)
  have hQ₁_weak : IsWeaklySNClosed Q₁ s n := by
    refine isWeaklySNClosed_iff.mpr ⟨hQ₁p, fun a ha0 has ↦ ?_⟩
    have h0mem : ((0 : G₁), (0 : G₂)) ∉ hpow (a, (0 : G₂)) s := by
      rw [hpow_prod, Set.mem_prod]
      intro h0
      exact ha0 h0.1
    have hsub : hpow (a, (0 : G₂)) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
      rw [hpow_prod, hpow_zero]
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod, Set.mem_singleton_iff] at huv
      exact Hyperideal.mem_prod.mpr ⟨has huv.1, huv.2 ▸ Q₂.zero_mem⟩
    have hres := (isWeaklySNClosed_iff.mp hQw).2 (a, (0 : G₂)) h0mem hsub
    rw [hpow_prod, hpow_zero] at hres
    intro u hu
    exact (Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod hu (Set.mem_singleton (0 : G₂))))).1
  have hQ₂_nil : ∀ b : G₂, hpow b s ⊆ (Q₂ : Set G₂) → (0 : G₂) ∈ hpow b s := by
    intro b hbs
    have hsub : hpow (x, b) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
      rw [hpow_prod]
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod] at huv
      exact Hyperideal.mem_prod.mpr ⟨hxs huv.1, hbs huv.2⟩
    have hnot : ¬ hpow (x, b) n ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
      rw [hpow_prod]
      intro hres
      apply hxn
      intro u hu
      obtain ⟨v, hv⟩ := hpow_nonempty b n
      exact (Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod hu hv))).1
    by_contra hb0
    have h0mem : ((0 : G₁), (0 : G₂)) ∉ hpow (x, b) s := by
      rw [hpow_prod, Set.mem_prod]
      intro h0
      exact hb0 h0.2
    exact hnot ((isWeaklySNClosed_iff.mp hQw).2 (x, b) h0mem hsub)
  have hQ₂_cl : (∃ a : G₁, (0 : G₁) ∉ hpow a s ∧ hpow a s ⊆ (Q₁ : Set G₁)) →
      IsSNClosed Q₂ s n := by
    rintro ⟨a, ha0, has⟩
    refine isSNClosed_iff.mpr ⟨hQ₂p, fun b hbs ↦ ?_⟩
    have h0mem : ((0 : G₁), (0 : G₂)) ∉ hpow (a, b) s := by
      rw [hpow_prod, Set.mem_prod]
      intro h0
      exact ha0 h0.1
    have hsub : hpow (a, b) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
      rw [hpow_prod]
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod] at huv
      exact Hyperideal.mem_prod.mpr ⟨has huv.1, hbs huv.2⟩
    have hres := (isWeaklySNClosed_iff.mp hQw).2 (a, b) h0mem hsub
    rw [hpow_prod] at hres
    obtain ⟨wa, hwa⟩ := hpow_nonempty a n
    intro v hv
    exact (Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod hwa hv))).2
  exact ⟨hQ₁_weak, hQ₁_not, hQ₂_nil, hQ₂_cl⟩

private lemma prod_weakly_not_closed_of_left_cond {G₁ G₂ : Type*}
    [AddCommGroup G₁] [CommMultiplicativeHyperring G₁] [AddCommGroup G₂]
    [CommMultiplicativeHyperring G₂]
    [One G₂] [IsScalarHyperringIdentity G₂]
    {Q₁ : Hyperideal G₁} {Q₂ : Hyperideal G₂} {s n : ℕ+}
    (hQ₁C : Q₁.IsCHyperideal) (hQ₂C : Q₂.IsCHyperideal)
    (hQ₁w : IsWeaklySNClosed Q₁ s n) (hQ₁not : ¬ IsSNClosed Q₁ s n)
    (hQ₂nil : ∀ b : G₂, hpow b s ⊆ (Q₂ : Set G₂) → (0 : G₂) ∈ hpow b s)
    (hQ₂cl : (∃ a : G₁, (0 : G₁) ∉ hpow a s ∧ hpow a s ⊆ (Q₁ : Set G₁)) → IsSNClosed Q₂ s n) :
    IsWeaklySNClosed (Q₁.prod Q₂) s n ∧ (Q₁.prod Q₂).IsCHyperideal ∧
      ¬ IsSNClosed (Q₁.prod Q₂) s n := by
  have hQ₁p : Q₁.IsProper := (isWeaklySNClosed_iff.mp hQ₁w).1
  have hQp : (Q₁.prod Q₂).IsProper := Hyperideal.isProper_prod_iff.mpr (Or.inl hQ₁p)
  have hQC : (Q₁.prod Q₂).IsCHyperideal := (lem26_prod_isCHyperideal_iff Q₁ Q₂).mp ⟨hQ₁C, hQ₂C⟩
  have hnot : ¬ IsSNClosed (Q₁.prod Q₂) s n := by
    have hex : ∃ x : G₁, hpow x s ⊆ (Q₁ : Set G₁) ∧ ¬ hpow x n ⊆ (Q₁ : Set G₁) := by
      by_contra hnone
      push Not at hnone
      exact hQ₁not (isSNClosed_iff.mpr ⟨hQ₁p, hnone⟩)
    rcases hex with ⟨x, hxs, hxn⟩
    intro hcl
    have hsub : hpow (x, (0 : G₂)) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
      rw [hpow_prod, hpow_zero]
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod, Set.mem_singleton_iff] at huv
      exact Hyperideal.mem_prod.mpr ⟨hxs huv.1, huv.2 ▸ Q₂.zero_mem⟩
    have hres := (isSNClosed_iff.mp hcl).2 (x, (0 : G₂)) hsub
    rw [hpow_prod, hpow_zero] at hres
    apply hxn
    intro u hu
    exact (Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod hu (Set.mem_singleton (0 : G₂))))).1
  have hweak : IsWeaklySNClosed (Q₁.prod Q₂) s n := by
    refine isWeaklySNClosed_iff.mpr ⟨hQp, fun ⟨a, b⟩ hab0 habs ↦ ?_⟩
    rw [hpow_prod] at hab0 habs ⊢
    obtain ⟨wa, hwa⟩ := hpow_nonempty a s
    obtain ⟨wb, hwb⟩ := hpow_nonempty b s
    have has : hpow a s ⊆ (Q₁ : Set G₁) := fun u hu ↦
      (Hyperideal.mem_prod.mp (habs (Set.mk_mem_prod hu hwb))).1
    have hbs : hpow b s ⊆ (Q₂ : Set G₂) := fun v hv ↦
      (Hyperideal.mem_prod.mp (habs (Set.mk_mem_prod hwa hv))).2
    have hb0 : (0 : G₂) ∈ hpow b s := hQ₂nil b hbs
    have ha0 : (0 : G₁) ∉ hpow a s := fun h0 ↦ hab0 (Set.mk_mem_prod h0 hb0)
    have han : hpow a n ⊆ (Q₁ : Set G₁) := (isWeaklySNClosed_iff.mp hQ₁w).2 a ha0 has
    have hbn : hpow b n ⊆ (Q₂ : Set G₂) := (isSNClosed_iff.mp (hQ₂cl ⟨a, ha0, has⟩)).2 b hbs
    rintro ⟨u, v⟩ huv
    rw [Set.mem_prod] at huv
    exact Hyperideal.mem_prod.mpr ⟨han huv.1, hbn huv.2⟩
  exact ⟨hweak, hQC, hnot⟩

/-- Theorem 27 (, L380–L390): let `G₁` and `G₂` be nontrivial commutative
multiplicative hyperrings with scalar identities. For any hyperideal `Q` of `G₁ × G₂` and
`s, n : ℕ+`, `Q` is a weakly `(s, n)`-closed `C`-hyperideal of `G₁ × G₂` that is not
`(s, n)`-closed if and only if `Q = Q₁ × Q₂` for `C`-hyperideals `Q₁, Q₂` satisfying one of
the two symmetric product criteria. -/
theorem thm27_prod_isWeaklySNClosed_not_isSNClosed_iff {G₁ G₂ : Type*}
    [AddCommGroup G₁] [CommMultiplicativeHyperring G₁] [AddCommGroup G₂]
    [CommMultiplicativeHyperring G₂]
    [One G₁] [IsScalarHyperringIdentity G₁] [Nontrivial G₁]
    [One G₂] [IsScalarHyperringIdentity G₂] [Nontrivial G₂]
    (Q : Hyperideal (G₁ × G₂)) (s n : ℕ+) :
    (IsWeaklySNClosed Q s n ∧ Q.IsCHyperideal ∧ ¬ IsSNClosed Q s n) ↔
      ∃ (Q₁ : Hyperideal G₁) (Q₂ : Hyperideal G₂),
        Q = Q₁.prod Q₂ ∧ Q₁.IsCHyperideal ∧ Q₂.IsCHyperideal ∧
          ((IsWeaklySNClosed Q₁ s n ∧ ¬ IsSNClosed Q₁ s n ∧
            (∀ b : G₂, hpow b s ⊆ (Q₂ : Set G₂) → (0 : G₂) ∈ hpow b s) ∧
            ((∃ a : G₁, (0 : G₁) ∉ hpow a s ∧ hpow a s ⊆ (Q₁ : Set G₁)) → IsSNClosed Q₂ s n)) ∨
          (IsWeaklySNClosed Q₂ s n ∧ ¬ IsSNClosed Q₂ s n ∧
            (∀ b : G₁, hpow b s ⊆ (Q₁ : Set G₁) → (0 : G₁) ∈ hpow b s) ∧
            ((∃ a : G₂, (0 : G₂) ∉ hpow a s ∧ hpow a s ⊆ (Q₂ : Set G₂)) → IsSNClosed Q₁ s n))) := by
  constructor
  · rintro ⟨hQw, hQC, hQnot⟩
    obtain ⟨Q₁, Q₂, rfl⟩ := hyperideal_eq_prod_of_isScalarHyperringIdentity Q
    obtain ⟨hQ₁C, hQ₂C⟩ := (lem26_prod_isCHyperideal_iff Q₁ Q₂).mpr hQC
    have hQ₁p : Q₁.IsProper := by
      by_contra htop
      have hQ₁top : Q₁ = ⊤ := by
        by_contra hne
        exact htop hne
      rw [hQ₁top] at hQw hQnot
      have hcl2 := (thm25_univ_prod_iff (G₁ := G₁) Q₂ s n).1.mp hQw
      have hcl_prod := (thm25_univ_prod_iff (G₁ := G₁) Q₂ s n).2.mp hcl2
      exact hQnot hcl_prod
    have hQ₂p : Q₂.IsProper := by
      by_contra htop
      have hQ₂top : Q₂ = ⊤ := by
        by_contra hne
        exact htop hne
      rw [hQ₂top] at hQw hQnot
      have hcl1 := (thm25_prod_univ_iff (G₂ := G₂) Q₁ s n).1.mp hQw
      have hcl_prod := (thm25_prod_univ_iff (G₂ := G₂) Q₁ s n).2.mp hcl1
      exact hQnot hcl_prod
    have hex : ∃ (x : G₁) (y : G₂),
        hpow (x, y) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) ∧
        ¬ hpow (x, y) n ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
      by_contra hnone
      push Not at hnone
      exact hQnot (isSNClosed_iff.mpr ⟨(isWeaklySNClosed_iff.mp hQw).1, fun ⟨x, y⟩ ↦ hnone x y⟩)
    rcases hex with ⟨x, y, hxs_prod, hxn_prod⟩
    rw [hpow_prod] at hxs_prod hxn_prod
    obtain ⟨wx, hwx⟩ := hpow_nonempty x s
    obtain ⟨wy, hwy⟩ := hpow_nonempty y s
    have hxs : hpow x s ⊆ (Q₁ : Set G₁) := fun u hu ↦
      (Hyperideal.mem_prod.mp (hxs_prod (Set.mk_mem_prod hu hwy))).1
    have hys : hpow y s ⊆ (Q₂ : Set G₂) := fun v hv ↦
      (Hyperideal.mem_prod.mp (hxs_prod (Set.mk_mem_prod hwx hv))).2
    have hsplit : ¬ hpow x n ⊆ (Q₁ : Set G₁) ∨ ¬ hpow y n ⊆ (Q₂ : Set G₂) := by
      by_contra hboth
      push Not at hboth
      apply hxn_prod
      rintro ⟨u, v⟩ huv
      rw [Set.mem_prod] at huv
      exact Hyperideal.mem_prod.mpr ⟨hboth.1 huv.1, hboth.2 huv.2⟩
    refine ⟨Q₁, Q₂, rfl, hQ₁C, hQ₂C, ?_⟩
    rcases hsplit with hxn | hyn
    · exact Or.inl (prod_weakly_not_closed_left_of_tough hQw hQ₁p hQ₂p hxs hxn)
    · refine Or.inr ?_
      have hswap : IsWeaklySNClosed (Q₂.prod Q₁) s n := by
        refine isWeaklySNClosed_iff.mpr
          ⟨Hyperideal.isProper_prod_iff.mpr (Or.inl hQ₂p), fun ⟨b, a⟩ hba0 hbas ↦ ?_⟩
        rw [hpow_prod] at hba0 hbas ⊢
        have h0' : ((0 : G₁), (0 : G₂)) ∉ hpow (a, b) s := by
          rw [hpow_prod, Set.mem_prod]
          intro h0
          exact hba0 (Set.mk_mem_prod h0.2 h0.1)
        have hsub' : hpow (a, b) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
          rw [hpow_prod]
          rintro ⟨u, v⟩ huv
          rw [Set.mem_prod] at huv
          have hmem := Hyperideal.mem_prod.mp (hbas (Set.mk_mem_prod huv.2 huv.1))
          exact Hyperideal.mem_prod.mpr ⟨hmem.2, hmem.1⟩
        have hres := (isWeaklySNClosed_iff.mp hQw).2 (a, b) h0' hsub'
        rw [hpow_prod] at hres
        rintro ⟨v, u⟩ hvu
        rw [Set.mem_prod] at hvu
        have hmem := Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod hvu.2 hvu.1))
        exact Hyperideal.mem_prod.mpr ⟨hmem.2, hmem.1⟩
      exact prod_weakly_not_closed_left_of_tough hswap hQ₂p hQ₁p hys hyn
  · rintro ⟨Q₁, Q₂, rfl, hQ₁C, hQ₂C, hcond | hcond⟩
    · rcases hcond with ⟨hQ₁w, hQ₁not, hQ₂nil, hQ₂cl⟩
      exact prod_weakly_not_closed_of_left_cond hQ₁C hQ₂C hQ₁w hQ₁not hQ₂nil hQ₂cl
    · rcases hcond with ⟨hQ₂w, hQ₂not, hQ₁nil, hQ₁cl⟩
      have hswap := prod_weakly_not_closed_of_left_cond hQ₂C hQ₁C hQ₂w hQ₂not hQ₁nil hQ₁cl
      rcases hswap with ⟨hsw_w, _, hsw_not⟩
      have hQC : (Q₁.prod Q₂).IsCHyperideal := (lem26_prod_isCHyperideal_iff Q₁ Q₂).mp ⟨hQ₁C, hQ₂C⟩
      have hQp : (Q₁.prod Q₂).IsProper :=
        Hyperideal.isProper_prod_iff.mpr (Or.inr (isWeaklySNClosed_iff.mp hQ₂w).1)
      have hnot : ¬ IsSNClosed (Q₁.prod Q₂) s n := by
        intro hcl
        apply hsw_not
        refine isSNClosed_iff.mpr ⟨(isWeaklySNClosed_iff.mp hsw_w).1, fun ⟨b, a⟩ hba ↦ ?_⟩
        rw [hpow_prod] at hba ⊢
        have hsub : hpow (a, b) s ⊆ ((Q₁.prod Q₂ : Hyperideal (G₁ × G₂)) : Set (G₁ × G₂)) := by
          rw [hpow_prod]
          rintro ⟨u, v⟩ huv
          rw [Set.mem_prod] at huv
          have hmem := Hyperideal.mem_prod.mp (hba (Set.mk_mem_prod huv.2 huv.1))
          exact Hyperideal.mem_prod.mpr ⟨hmem.2, hmem.1⟩
        have hres := (isSNClosed_iff.mp hcl).2 (a, b) hsub
        rw [hpow_prod] at hres
        rintro ⟨v, u⟩ hvu
        rw [Set.mem_prod] at hvu
        have hmem := Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod hvu.2 hvu.1))
        exact Hyperideal.mem_prod.mpr ⟨hmem.2, hmem.1⟩
      have hweak : IsWeaklySNClosed (Q₁.prod Q₂) s n := by
        refine isWeaklySNClosed_iff.mpr ⟨hQp, fun ⟨a, b⟩ hab0 habs ↦ ?_⟩
        rw [hpow_prod] at hab0 habs ⊢
        have h0' : ((0 : G₂), (0 : G₁)) ∉ hpow (b, a) s := by
          rw [hpow_prod, Set.mem_prod]
          intro h0
          exact hab0 (Set.mk_mem_prod h0.2 h0.1)
        have hsub' : hpow (b, a) s ⊆ ((Q₂.prod Q₁ : Hyperideal (G₂ × G₁)) : Set (G₂ × G₁)) := by
          rw [hpow_prod]
          rintro ⟨v, u⟩ hvu
          rw [Set.mem_prod] at hvu
          have hmem := Hyperideal.mem_prod.mp (habs (Set.mk_mem_prod hvu.2 hvu.1))
          exact Hyperideal.mem_prod.mpr ⟨hmem.2, hmem.1⟩
        have hres := (isWeaklySNClosed_iff.mp hsw_w).2 (b, a) h0' hsub'
        rw [hpow_prod] at hres
        rintro ⟨u, v⟩ huv
        rw [Set.mem_prod] at huv
        have hmem := Hyperideal.mem_prod.mp (hres (Set.mk_mem_prod huv.2 huv.1))
        exact Hyperideal.mem_prod.mpr ⟨hmem.2, hmem.1⟩
      exact ⟨hweak, hQC, hnot⟩

end Theorem27

end Papers.arxiv_2305_13502

end
