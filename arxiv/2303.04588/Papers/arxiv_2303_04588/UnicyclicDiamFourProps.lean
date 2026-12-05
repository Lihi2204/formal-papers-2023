module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_04588.UnicyclicSmallDiam

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Diameter-4 Unicyclic Graph Family `H_1` and `stemHubCore` API (`arXiv:2303.04588v2`)

Formalizes the `stemHubCore` + `attachPendants` API and the `A`-vertex magic and group vertex
magic characterizations for the diameter-4 unicyclic family `unicyclicH1` in Section 3 of Qianfen
Liao and Weijun Liu, *The group vertex magicness of unicyclic graphs and bicyclic graphs*
(`arXiv:2303.04588v2`). The remaining diameter-4 families live in
`Papers.arxiv_2303_04588.UnicyclicDiamFourH2` (`H_2`),
`Papers.arxiv_2303_04588.UnicyclicDiamFourSun` (`H_3`–`H_9`), and
`Papers.arxiv_2303_04588.UnicyclicDiamFourClass` (Theorem 3.12). All results are proved under
standard Lean axioms.

## Main declarations

- **`stemHubCore` + `attachPendants` API**: `stemHubCoreIsoAttachPendants`,
  `isUnicyclic_stemHubCore_iff`, `degree_stemHubCore_inl`, `degree_stemHubCore_inr`,
  `neighborSum_stemHub_inl_hub`, `neighborSum_stemHub_inl_ne`, `neighborSum_stemHub_inr`,
  `degree_stemHub_inl`, `degree_stemHub_inr`, `isSupportVertex_attachPendants_inl_iff_of_two_le`,
  `isWeakSupportVertex_attachPendants_inl_iff_of_two_le`,
  `isStrongSupportVertex_attachPendants_inl_iff_of_two_le`.
- **Group helpers**: `exists_ne_zero_ne_of_three_le_card`, `exists_pair_or_iso_zmod_two'`.
- **`unicyclicH1` characterizations**: `prop_3_4_unicyclicH1_zero_isVertexMagic_iff`,
  `prop_3_5_unicyclicH1_pos_isVertexMagic_iff`, `cor_3_6_unicyclicH1_not_isGroupVertexMagic`.

## Source correspondence

Section 3 (lines 281–341) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`):
- Proposition 3.4 (`\label{pro3.4}`, lines 281–306):
  `prop_3_4_unicyclicH1_zero_isVertexMagic_iff`.
- Proposition 3.5 (`\label{pro3.5}`, lines 308–335):
  `prop_3_5_unicyclicH1_pos_isVertexMagic_iff`.
- Corollary 3.6 (lines 339–341): `cor_3_6_unicyclicH1_not_isGroupVertexMagic`.

## Formalization Notes

None in `H_1` (lines 281–341); see `README.md#formalization-notes` for `H_2` (Proposition 3.7)
and Theorem 3.12.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

/-! ### 1. Group Congruence Helpers and `stemHubCore` + `attachPendants` API -/

private lemma not_modEq_addOrderOf_iff_zsmul_ne_zero {A : Type*} [AddCommGroup A]
    (g : A) (a b : ℤ) :
    ¬ (a ≡ b [ZMOD (addOrderOf g : ℤ)]) ↔ (a - b) • g ≠ 0 := by
  rw [Int.modEq_iff_dvd]
  have hdvd : ((addOrderOf g : ℤ) ∣ b - a) ↔ ((addOrderOf g : ℤ) ∣ a - b) := by
    rw [← dvd_neg, neg_sub]
  rw [hdvd, addOrderOf_dvd_iff_zsmul_eq_zero]

/-- In a finite additive abelian group `A` with `|A| ≥ 3`, every element `x` admits a nonzero
element `y ≠ x`. -/
theorem exists_ne_zero_ne_of_three_le_card {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) (x : A) : ∃ y : A, y ≠ 0 ∧ y ≠ x := by
  obtain ⟨a, b, ha0, hb0, hab⟩ := exists_pair_ne_zero_of_three_le_card hA
  by_cases hax : a = x
  · exact ⟨b, hb0, fun hbx ↦ hab (hax.trans hbx.symm)⟩
  · exact ⟨a, ha0, hax⟩

/-- Every nontrivial additive abelian group `A` either contains two distinct nonzero elements or is
isomorphic to `ZMod 2`. -/
theorem exists_pair_or_iso_zmod_two' (A : Type*) [AddCommGroup A] [Nontrivial A] :
    (∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∨ Nonempty (ZMod 2 ≃+ A) := by
  classical
  obtain ⟨a, ha0⟩ := exists_ne (0 : A)
  by_cases hall : ∀ x : A, x ≠ 0 → x = a
  · right
    have h2 : a + a = 0 := by
      by_contra hne
      exact ha0 (by simpa using congrArg (· - a) (hall (a + a) hne))
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    let toA : ZMod 2 → A := fun z ↦ z.val • a
    refine ⟨{
      toFun := toA
      invFun := fun x ↦ if x = 0 then 0 else 1
      left_inv := fun z ↦ by
        have hlt := z.val_lt
        rcases (by omega : z.val = 0 ∨ z.val = 1) with hz0 | hz1
        · have hz : z = 0 := ZMod.val_injective 2 (hz0.trans hv0.symm)
          subst hz
          simp [toA, hv0]
        · have hz : z = 1 := ZMod.val_injective 2 (hz1.trans hv1.symm)
          subst hz
          simp [toA, hv1, ha0]
      right_inv := fun x ↦ by
        by_cases hx : x = 0
        · subst hx
          simp [toA, hv0]
        · rw [hall x hx]
          simp [toA, hv1, ha0]
      map_add' := fun z₁ z₂ ↦ by
        have hlt1 := z₁.val_lt
        have hlt2 := z₂.val_lt
        rcases (by omega : z₁.val = 0 ∨ z₁.val = 1) with hz₁ | hz₁ <;>
          rcases (by omega : z₂.val = 0 ∨ z₂.val = 1) with hz₂ | hz₂
        · have h1 : z₁ = 0 := ZMod.val_injective 2 (hz₁.trans hv0.symm)
          have h2' : z₂ = 0 := ZMod.val_injective 2 (hz₂.trans hv0.symm)
          subst h1; subst h2'; simp [toA, hv0]
        · have h1 : z₁ = 0 := ZMod.val_injective 2 (hz₁.trans hv0.symm)
          subst h1; simp [toA, hv0]
        · have h2' : z₂ = 0 := ZMod.val_injective 2 (hz₂.trans hv0.symm)
          subst h2'; simp [toA, hv0]
        · have h1 : z₁ = 1 := ZMod.val_injective 2 (hz₁.trans hv1.symm)
          have h2' : z₂ = 1 := ZMod.val_injective 2 (hz₂.trans hv1.symm)
          subst h1; subst h2'
          have h11 : (1 + 1 : ZMod 2) = 0 := rfl
          simp [toA, h11, hv0, hv1, h2] }⟩
  · left
    push Not at hall
    obtain ⟨b, hb0, hba⟩ := hall
    exact ⟨a, b, ha0, hb0, hba.symm⟩

private lemma sum_fin_eq_zero_of_eq_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 0)
    (f : Fin n → α) : ∑ i : Fin n, f i = 0 := by
  subst hn
  simp

private lemma sum_fin_eq_single_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : ∑ i : Fin n, f i = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  subst hn
  simp

private lemma sum_fin_cast_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n)
    (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    ∑ i : Fin m, f i = ∑ j : Fin n, g j := by
  subst h
  exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma not_isLeaf_attachPendants_inl_of_two_le {W : Type*} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] {count : W → ℕ}
    (hDeg : ∀ w : W, 2 ≤ C.degree w + count w) (w : W) :
    ¬ (C.attachPendants count).IsLeaf (Sum.inl w) := by
  classical
  rw [isLeaf_iff_degree_eq_one, C.degree_attachPendants_inl count w]
  have := hDeg w
  omega

/-- When every base vertex of `C.attachPendants count` has degree at least `2`, `Sum.inl w` is a
support vertex if and only if `0 < count w`. -/
theorem isSupportVertex_attachPendants_inl_iff_of_two_le {W : Type*} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] {count : W → ℕ}
    (hDeg : ∀ w : W, 2 ≤ C.degree w + count w) (w : W) :
    (C.attachPendants count).IsSupportVertex (Sum.inl w) ↔ 0 < count w := by
  rw [isSupportVertex_iff]
  refine ⟨fun ⟨x, hadj, hleaf⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · rcases x with u | ⟨u, i⟩
    · exact absurd hleaf (not_isLeaf_attachPendants_inl_of_two_le hDeg u)
    · rw [attachPendants_adj_inl_inr] at hadj
      subst hadj; exact i.pos
  · exact ⟨Sum.inr ⟨w, ⟨0, hpos⟩⟩, (attachPendants_adj_inl_inr C count w _).mpr rfl,
      isLeaf_attachPendants_inr C count _⟩

/-- When every base vertex of `C.attachPendants count` has degree at least `2`, `Sum.inl w` is a
weak support vertex if and only if `count w = 1`. -/
theorem isWeakSupportVertex_attachPendants_inl_iff_of_two_le {W : Type*} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] {count : W → ℕ}
    (hDeg : ∀ w : W, 2 ≤ C.degree w + count w) (w : W) :
    (C.attachPendants count).IsWeakSupportVertex (Sum.inl w) ↔ count w = 1 := by
  rw [isWeakSupportVertex_iff]
  refine ⟨fun ⟨x, ⟨hadj, hleaf⟩, huniq⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · rcases x with u | ⟨u, i⟩
    · exact absurd hleaf (not_isLeaf_attachPendants_inl_of_two_le hDeg u)
    · rw [attachPendants_adj_inl_inr] at hadj
      subst hadj
      by_contra hne1
      have hpos : 0 < count w := i.pos
      have heq := huniq (Sum.inr ⟨w, ⟨0, by omega⟩⟩)
        ⟨(attachPendants_adj_inl_inr C count w _).mpr rfl, isLeaf_attachPendants_inr C count _⟩
      have heq' := huniq (Sum.inr ⟨w, ⟨1, by omega⟩⟩)
        ⟨(attachPendants_adj_inl_inr C count w _).mpr rfl, isLeaf_attachPendants_inr C count _⟩
      have h01 : (⟨w, ⟨0, by omega⟩⟩ : Σ u : W, Fin (count u)) = ⟨w, ⟨1, by omega⟩⟩ :=
        Sum.inr.inj (heq.trans heq'.symm)
      cases h01
  · refine ⟨Sum.inr ⟨w, ⟨0, by omega⟩⟩,
      ⟨(attachPendants_adj_inl_inr C count w _).mpr rfl, isLeaf_attachPendants_inr C count _⟩, ?_⟩
    rintro (u | ⟨u, i⟩) ⟨hadj, hleaf⟩
    · exact absurd hleaf (not_isLeaf_attachPendants_inl_of_two_le hDeg u)
    · rw [attachPendants_adj_inl_inr] at hadj
      subst hadj; congr 2; ext; omega

/-- When every base vertex of `C.attachPendants count` has degree at least `2`, `Sum.inl w` is a
strong support vertex if and only if `2 ≤ count w`. -/
theorem isStrongSupportVertex_attachPendants_inl_iff_of_two_le {W : Type*} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] {count : W → ℕ}
    (hDeg : ∀ w : W, 2 ≤ C.degree w + count w) (w : W) :
    (C.attachPendants count).IsStrongSupportVertex (Sum.inl w) ↔ 2 ≤ count w := by
  have hsup := isSupportVertex_attachPendants_inl_iff_of_two_le hDeg w
  have hweak := isWeakSupportVertex_attachPendants_inl_iff_of_two_le hDeg w
  refine ⟨fun hs ↦ ?_, fun h2 ↦ ?_⟩
  · have hpos : 0 < count w := hsup.mp hs.isSupportVertex
    have hne1 : count w ≠ 1 := fun h1 ↦ (hweak.mpr h1).not_isStrongSupportVertex hs
    omega
  · rcases isSupportVertex_iff_weak_or_strong.mp (hsup.mpr (by omega)) with hw | hs
    · have := hweak.mp hw; omega
    · exact hs

/-- Graph isomorphism identifying `stemHubCore B hub k` with `B` having `k` pendants attached at
`hub` and `0` elsewhere. -/
def stemHubCoreIsoAttachPendants {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n) (k : ℕ) :
    stemHubCore B hub k ≃g B.attachPendants (fun u ↦ if u = hub then k else 0) where
  toFun
    | Sum.inl u => Sum.inl u
    | Sum.inr i => Sum.inr ⟨hub, ⟨i.1, by simp [i.2]⟩⟩
  invFun
    | Sum.inl u => Sum.inl u
    | Sum.inr ⟨u, j⟩ => Sum.inr (by
        by_cases h : u = hub
        · subst h; exact ⟨j.1, by simpa using j.2⟩
        · exfalso; simp [h] at j; exact j.elim0)
  left_inv := by
    rintro (u | i)
    · rfl
    · simp
  right_inv := by
    rintro (u | ⟨u, j⟩)
    · rfl
    · by_cases h : u = hub
      · subst h; simp
      · exfalso; simp [h] at j; exact j.elim0
  map_rel_iff' := by
    rintro (u | i) (v | j) <;>
      simp [attachPendants_adj_inl_inl, attachPendants_adj_inl_inr,
        attachPendants_adj_inr_inl, attachPendants_adj_inr_inr]

@[simp]
theorem stemHubCoreIsoAttachPendants_inl {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n)
    (k : ℕ) (u : Fin n) :
    stemHubCoreIsoAttachPendants B hub k (Sum.inl u) = Sum.inl u := by
  rfl

@[simp]
theorem stemHubCoreIsoAttachPendants_inr {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n)
    (k : ℕ) (i : Fin k) :
    stemHubCoreIsoAttachPendants B hub k (Sum.inr i) =
      Sum.inr ⟨hub, ⟨i.1, by simp [i.2]⟩⟩ := by
  rfl

/-- Attaching `k` stem vertices to `hub` preserves unicyclicity. -/
theorem isUnicyclic_stemHubCore_iff {n : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (hub : Fin n) (k : ℕ) :
    (stemHubCore B hub k).IsUnicyclic ↔ B.IsUnicyclic :=
  (stemHubCoreIsoAttachPendants B hub k).isUnicyclic_iff.trans
    (B.isUnicyclic_attachPendants_iff _)

private lemma stemHubCore_neighborFinset_inl_hub {n : ℕ} (B : SimpleGraph (Fin n))
    [DecidableRel B.Adj] (hub : Fin n) (k : ℕ) :
    (stemHubCore B hub k).neighborFinset (Sum.inl hub) =
      (B.neighborFinset hub).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin k)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext x
  rcases x with u | i <;> simp

private lemma stemHubCore_neighborFinset_inl_ne {n : ℕ} (B : SimpleGraph (Fin n))
    [DecidableRel B.Adj] {hub u : Fin n} (hu : u ≠ hub) (k : ℕ) :
    (stemHubCore B hub k).neighborFinset (Sum.inl u) =
      (B.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext x
  rcases x with v | i <;> simp [hu]

private lemma stemHubCore_neighborFinset_inr {n : ℕ} (B : SimpleGraph (Fin n))
    [DecidableRel B.Adj] (hub : Fin n) (k : ℕ) (i : Fin k) :
    (stemHubCore B hub k).neighborFinset (Sum.inr i) = {Sum.inl hub} := by
  ext x
  rcases x with v | j <;> simp [eq_comm]

/-- Degree of a base vertex `Sum.inl u` in `stemHubCore B hub k`. -/
theorem degree_stemHubCore_inl {n : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (hub : Fin n) (k : ℕ) (u : Fin n) :
    (stemHubCore B hub k).degree (Sum.inl u) = B.degree u + if u = hub then k else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hu : u = hub
  · subst hu
    rw [stemHubCore_neighborFinset_inl_hub, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, h⟩ := hx₂
      cases h
  · simp [hu, stemHubCore_neighborFinset_inl_ne B hu k]

/-- Degree of a stem vertex `Sum.inr i` in `stemHubCore B hub k`. -/
theorem degree_stemHubCore_inr {n : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (hub : Fin n) (k : ℕ) (i : Fin k) :
    (stemHubCore B hub k).degree (Sum.inr i) = 1 := by
  rw [← card_neighborFinset_eq_degree, stemHubCore_neighborFinset_inr]
  rfl

/-- Neighborhood sum at the hub vertex `Sum.inl (Sum.inl hub)` in
`(stemHubCore B hub k).attachPendants (Sum.elim p q)`. -/
theorem neighborSum_stemHub_inl_hub {n k : ℕ} {A : Type*} [AddCommMonoid A]
    (B : SimpleGraph (Fin n)) [DecidableRel B.Adj] (hub : Fin n) (p : Fin n → ℕ) (q : Fin k → ℕ)
    (ℓ : ((Fin n ⊕ Fin k) ⊕ Σ w : Fin n ⊕ Fin k, Fin (Sum.elim p q w)) → A) :
    ((stemHubCore B hub k).attachPendants (Sum.elim p q)).neighborSum ℓ (Sum.inl (Sum.inl hub)) =
      B.neighborSum (fun v ↦ ℓ (Sum.inl (Sum.inl v))) hub +
        (∑ i : Fin k, ℓ (Sum.inl (Sum.inr i))) +
        ∑ j : Fin (Sum.elim p q (Sum.inl hub)), ℓ (Sum.inr ⟨Sum.inl hub, j⟩) := by
  rw [neighborSum_attachPendants_inl]
  congr 1
  rw [neighborSum_def, neighborSum_def, stemHubCore_neighborFinset_inl_hub,
    Finset.sum_union]
  · simp
  · rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, h⟩ := hx₂
    cases h

/-- Neighborhood sum at a non-hub base vertex `Sum.inl (Sum.inl u)` (`u ≠ hub`) in
`(stemHubCore B hub k).attachPendants (Sum.elim p q)`. -/
theorem neighborSum_stemHub_inl_ne {n k : ℕ} {A : Type*} [AddCommMonoid A]
    (B : SimpleGraph (Fin n)) [DecidableRel B.Adj] {hub u : Fin n} (hu : u ≠ hub)
    (p : Fin n → ℕ) (q : Fin k → ℕ)
    (ℓ : ((Fin n ⊕ Fin k) ⊕ Σ w : Fin n ⊕ Fin k, Fin (Sum.elim p q w)) → A) :
    ((stemHubCore B hub k).attachPendants (Sum.elim p q)).neighborSum ℓ (Sum.inl (Sum.inl u)) =
      B.neighborSum (fun v ↦ ℓ (Sum.inl (Sum.inl v))) u +
        ∑ j : Fin (Sum.elim p q (Sum.inl u)), ℓ (Sum.inr ⟨Sum.inl u, j⟩) := by
  rw [neighborSum_attachPendants_inl]
  congr 1
  rw [neighborSum_def, neighborSum_def, stemHubCore_neighborFinset_inl_ne B hu k]
  simp

/-- Neighborhood sum at a stem vertex `Sum.inl (Sum.inr i)` in
`(stemHubCore B hub k).attachPendants (Sum.elim p q)`. -/
theorem neighborSum_stemHub_inr {n k : ℕ} {A : Type*} [AddCommMonoid A]
    (B : SimpleGraph (Fin n)) [DecidableRel B.Adj] (hub : Fin n) (p : Fin n → ℕ) (q : Fin k → ℕ)
    (ℓ : ((Fin n ⊕ Fin k) ⊕ Σ w : Fin n ⊕ Fin k, Fin (Sum.elim p q w)) → A) (i : Fin k) :
    ((stemHubCore B hub k).attachPendants (Sum.elim p q)).neighborSum ℓ (Sum.inl (Sum.inr i)) =
      ℓ (Sum.inl (Sum.inl hub)) +
        ∑ j : Fin (Sum.elim p q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) := by
  rw [neighborSum_attachPendants_inl]
  congr 1
  rw [neighborSum_def, stemHubCore_neighborFinset_inr]
  simp

/-- Sum over `Fin (Sum.elim p q (Sum.inl u))` vanishes when `p u = 0`. -/
theorem sum_elim_inl_eq_zero {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {p : Fin n → ℕ} {q : Fin k → ℕ} {u : Fin n} (hu : p u = 0)
    (f : Fin (Sum.elim p q (Sum.inl u)) → α) :
    ∑ j : Fin (Sum.elim p q (Sum.inl u)), f j = 0 :=
  sum_fin_eq_zero_of_eq_zero (by simpa using hu) f

/-- Sum over `Fin (Sum.elim p q (Sum.inl u))` collapses to its single term when `p u = 1`. -/
theorem sum_elim_inl_eq_single_zero {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {p : Fin n → ℕ} {q : Fin k → ℕ} {u : Fin n} (hu : p u = 1)
    (f : Fin (Sum.elim p q (Sum.inl u)) → α) :
    ∑ j : Fin (Sum.elim p q (Sum.inl u)), f j =
      f ⟨0, (by simpa using hu : Sum.elim p q (Sum.inl u) = 1) ▸ Nat.zero_lt_one⟩ :=
  sum_fin_eq_single_zero (by simpa using hu) f

/-- Sum over `Fin (Sum.elim p q (Sum.inr i))` collapses to its single term when `q i = 1`. -/
theorem sum_elim_inr_eq_single_zero {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {p : Fin n → ℕ} {q : Fin k → ℕ} {i : Fin k} (hi : q i = 1)
    (f : Fin (Sum.elim p q (Sum.inr i)) → α) :
    ∑ j : Fin (Sum.elim p q (Sum.inr i)), f j =
      f ⟨0, (by simpa using hi : Sum.elim p q (Sum.inr i) = 1) ▸ Nat.zero_lt_one⟩ :=
  sum_fin_eq_single_zero (by simpa using hi) f

/-- Degree of a base vertex `Sum.inl (Sum.inl u)` in
`(stemHubCore B hub k).attachPendants (Sum.elim p q)`. -/
theorem degree_stemHub_inl {n k : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (hub : Fin n) (p : Fin n → ℕ) (q : Fin k → ℕ) (u : Fin n) :
    ((stemHubCore B hub k).attachPendants (Sum.elim p q)).degree (Sum.inl (Sum.inl u)) =
      B.degree u + (if u = hub then k else 0) + p u := by
  rw [(stemHubCore B hub k).degree_attachPendants_inl (Sum.elim p q) (Sum.inl u),
    degree_stemHubCore_inl]
  rfl

/-- Degree of a stem vertex `Sum.inl (Sum.inr i)` in
`(stemHubCore B hub k).attachPendants (Sum.elim p q)`. -/
theorem degree_stemHub_inr {n k : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (hub : Fin n) (p : Fin n → ℕ) (q : Fin k → ℕ) (i : Fin k) :
    ((stemHubCore B hub k).attachPendants (Sum.elim p q)).degree (Sum.inl (Sum.inr i)) =
      1 + q i := by
  rw [(stemHubCore B hub k).degree_attachPendants_inl (Sum.elim p q) (Sum.inr i),
    degree_stemHubCore_inr]
  rfl

/-! ### 2. Family `H_1(p_1, p_2)`: Propositions 3.4, 3.5, and Corollary 3.6 -/

private lemma g2Core_neighborSum_zero {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    g2Core.neighborSum f 0 = f 1 := by
  have hnb : g2Core.neighborFinset 0 = {1} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb, Finset.sum_singleton]

private lemma g2Core_neighborSum_one {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    g2Core.neighborSum f 1 = f 0 + f 2 + f 3 := by
  have hnb : g2Core.neighborFinset 1 = {0, 2, 3} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]
  simp [add_assoc]

private lemma g2Core_neighborSum_two {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    g2Core.neighborSum f 2 = f 1 + f 3 := by
  have hnb : g2Core.neighborFinset 2 = {1, 3} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]
  simp

private lemma g2Core_neighborSum_three {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    g2Core.neighborSum f 3 = f 1 + f 2 := by
  have hnb : g2Core.neighborFinset 3 = {1, 2} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]
  simp

private lemma unicyclicH1_two_le_deg {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ}
    (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ : ℕ)
    (w : Fin 4 ⊕ Fin k) :
    2 ≤ (stemHubCore g2Core 0 k).degree w + Sum.elim ![p₁, p₂, 0, 0] q w := by
  rcases w with u | i
  · rw [degree_stemHubCore_inl]
    fin_cases u
    · have : g2Core.degree 0 = 1 := by decide
      simp [this]; omega
    · have : g2Core.degree 1 = 3 := by decide
      simp [this]; omega
    · have : g2Core.degree 2 = 2 := by decide
      simp [this]
    · have : g2Core.degree 3 = 2 := by decide
      simp [this]
  · rw [degree_stemHubCore_inr]
    have := hq i
    simp; omega

/-- For a finite additive abelian group `A` of order at least `3`, `1 ≤ k`, and `∀ i, 1 ≤ q i`,
`unicyclicH1 k q 0 p₂` is `A`-vertex magic if and only if `p₂ = 0` and there exists a nonzero
`g : A` avoiding the congruence obstructions modulo `addOrderOf g` determined by whether `v₁` has a
weak support neighbor among `u_i` or only strong support neighbors. -/
theorem prop_3_4_unicyclicH1_zero_isVertexMagic_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i) (p₂ : ℕ) :
    let G := unicyclicH1 k q 0 p₂
    let d := G.degree (Sum.inl (Sum.inl 0))
    G.IsVertexMagic A ↔
      p₂ = 0 ∧
      ((∃ i : Fin k, G.IsWeakSupportVertex (Sum.inl (Sum.inr i))) →
        ∃ g : A, g ≠ 0 ∧
          ¬ ((d : ℤ) ≡ 1 [ZMOD (addOrderOf g : ℤ)]) ∧
          ¬ ((d : ℤ) ≡ 2 [ZMOD (addOrderOf g : ℤ)]) ∧
          ¬ (2 * (d : ℤ) ≡ 2 [ZMOD (addOrderOf g : ℤ)]) ∧
          ¬ (2 * (d : ℤ) ≡ 3 [ZMOD (addOrderOf g : ℤ)])) ∧
      ((∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i))) →
        ∃ g : A, g ≠ 0 ∧
          ¬ ((d : ℤ) ≡ 1 [ZMOD (addOrderOf g : ℤ)]) ∧
          ¬ ((d : ℤ) ≡ 2 [ZMOD (addOrderOf g : ℤ)]) ∧
          ¬ (2 * (d : ℤ) ≡ 3 [ZMOD (addOrderOf g : ℤ)])) := by
  intro G d
  have hDeg := unicyclicH1_two_le_deg hk hq 0 p₂
  have hd_eq : d = 1 + k := by
    have hg0 : g2Core.degree 0 = 1 := by decide
    simpa [G, d, hg0] using degree_stemHub_inl g2Core 0 ![0, p₂, 0, 0] q 0
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₂, hWeakImp, hStrongImp⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hu_sup : ∀ i : Fin k, G.IsSupportVertex (Sum.inl (Sum.inr i)) := fun i ↦
      (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr (hq i)
    have hg_ne0 : g ≠ 0 := hℓ.magicConstant_ne_zero_of_isSupportVertex (hu_sup ⟨0, hk⟩)
    have hℓ_u : ∀ i : Fin k, ℓ (Sum.inl (Sum.inr i)) = g := fun i ↦
      hℓ.apply_eq_of_isSupportVertex (hu_sup i)
    have hp₂0 : p₂ = 0 := by
      by_contra hp₂_ne
      have hv₂_sup : G.IsSupportVertex (Sum.inl (Sum.inl 1)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)).mpr
          (by change 0 < p₂; omega)
      have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = g := hℓ.apply_eq_of_isSupportVertex hv₂_sup
      have hs₃ := hsum (Sum.inl (Sum.inl 2))
      rw [neighborSum_stemHub_inl_ne g2Core (by decide : (2 : Fin 4) ≠ 0) ![0, p₂, 0, 0] q,
        g2Core_neighborSum_two, sum_elim_inl_eq_zero (p := ![0, p₂, 0, 0]) (u := 2) rfl,
        add_zero, hℓ_v₂] at hs₃
      exact hne0 (Sum.inl (Sum.inl 3)) (by simpa using congrArg (fun x ↦ -g + x) hs₃)
    have hs₀ := hsum (Sum.inl (Sum.inl 0))
    rw [neighborSum_stemHub_inl_hub, g2Core_neighborSum_zero,
      sum_elim_inl_eq_zero (p := ![0, p₂, 0, 0]) (u := 0) rfl, add_zero] at hs₀
    simp only [hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₀
    have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = (2 - (d : ℤ)) • g := by
      rw [hd_eq]; push_cast
      have hs₀' : ℓ (Sum.inl (Sum.inl 1)) + (k : ℤ) • g = g := by
        simpa [natCast_zsmul] using hs₀
      calc ℓ (Sum.inl (Sum.inl 1)) = g - (k : ℤ) • g := eq_sub_of_add_eq hs₀'
        _ = (1 : ℤ) • g - (k : ℤ) • g := by rw [one_zsmul]
        _ = (2 - (1 + (k : ℤ))) • g := by
            rw [sub_eq_add_neg, ← sub_zsmul]
            congr 1; omega
    have hs₃ := hsum (Sum.inl (Sum.inl 3))
    rw [neighborSum_stemHub_inl_ne g2Core (by decide : (3 : Fin 4) ≠ 0) ![0, p₂, 0, 0] q,
      g2Core_neighborSum_three, sum_elim_inl_eq_zero (p := ![0, p₂, 0, 0]) (u := 3) rfl,
      add_zero] at hs₃
    have hℓ_v₃ : ℓ (Sum.inl (Sum.inl 2)) = ((d : ℤ) - 1) • g := by
      calc ℓ (Sum.inl (Sum.inl 2)) = g - (2 - (d : ℤ)) • g := by
            rw [hℓ_v₂] at hs₃; exact eq_sub_of_add_eq' hs₃
        _ = (1 : ℤ) • g - (2 - (d : ℤ)) • g := by rw [one_zsmul]
        _ = ((d : ℤ) - 1) • g := by
            rw [sub_eq_add_neg, ← sub_zsmul]
            congr 1; omega
    have hs₂ := hsum (Sum.inl (Sum.inl 2))
    rw [neighborSum_stemHub_inl_ne g2Core (by decide : (2 : Fin 4) ≠ 0) ![0, p₂, 0, 0] q,
      g2Core_neighborSum_two, sum_elim_inl_eq_zero (p := ![0, p₂, 0, 0]) (u := 2) rfl,
      add_zero] at hs₂
    have hℓ_v₄ : ℓ (Sum.inl (Sum.inl 3)) = ((d : ℤ) - 1) • g :=
      (add_left_cancel (hs₂.trans hs₃.symm)).trans hℓ_v₃
    have hs₁ := hsum (Sum.inl (Sum.inl 1))
    rw [neighborSum_stemHub_inl_ne g2Core (by decide : (1 : Fin 4) ≠ 0) ![0, p₂, 0, 0] q,
      g2Core_neighborSum_one] at hs₁
    subst hp₂0
    rw [sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 1) rfl, add_zero, hℓ_v₃, hℓ_v₄] at hs₁
    have hℓ_v₁ : ℓ (Sum.inl (Sum.inl 0)) = (3 - 2 * (d : ℤ)) • g := by
      rw [add_assoc, ← add_zsmul] at hs₁
      calc ℓ (Sum.inl (Sum.inl 0)) = g - (((d : ℤ) - 1) + ((d : ℤ) - 1)) • g :=
            eq_sub_of_add_eq hs₁
        _ = (1 : ℤ) • g - (((d : ℤ) - 1) + ((d : ℤ) - 1)) • g := by rw [one_zsmul]
        _ = (3 - 2 * (d : ℤ)) • g := by
            rw [sub_eq_add_neg, ← sub_zsmul]; congr 1; omega
    have hd1 : ¬ ((d : ℤ) ≡ 1 [ZMOD (addOrderOf g : ℤ)]) := by
      rw [not_modEq_addOrderOf_iff_zsmul_ne_zero]
      exact hℓ_v₃ ▸ hne0 (Sum.inl (Sum.inl 2))
    have hd2 : ¬ ((d : ℤ) ≡ 2 [ZMOD (addOrderOf g : ℤ)]) := by
      rw [not_modEq_addOrderOf_iff_zsmul_ne_zero]
      intro h0
      apply hne0 (Sum.inl (Sum.inl 1))
      rw [hℓ_v₂, show (2 - (d : ℤ)) = -((d : ℤ) - 2) by omega, neg_zsmul, h0, neg_zero]
    have h2d3 : ¬ (2 * (d : ℤ) ≡ 3 [ZMOD (addOrderOf g : ℤ)]) := by
      rw [not_modEq_addOrderOf_iff_zsmul_ne_zero]
      intro h0
      apply hne0 (Sum.inl (Sum.inl 0))
      rw [hℓ_v₁, show (3 - 2 * (d : ℤ)) = -(2 * (d : ℤ) - 3) by omega, neg_zsmul, h0, neg_zero]
    refine ⟨rfl, fun ⟨i, hi_weak⟩ ↦ ?_, fun _ ↦ ⟨g, hg_ne0, hd1, hd2, h2d3⟩⟩
    have hqi1 : q i = 1 := by
      have h' := (isWeakSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mp hi_weak
      exact h'
    have hsu := hsum (Sum.inl (Sum.inr i))
    rw [neighborSum_stemHub_inr, hℓ_v₁] at hsu
    let y : (Fin 4 ⊕ Fin k) ⊕ Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![0, 0, 0, 0] q w) :=
      Sum.inr ⟨Sum.inr i, ⟨0, (by simp [hqi1] :
        0 < Sum.elim ![0, 0, 0, 0] q (Sum.inr i))⟩⟩
    rw [sum_elim_inr_eq_single_zero (p := ![0, 0, 0, 0]) hqi1] at hsu
    have hℓ_y : ℓ y = (2 * (d : ℤ) - 2) • g := by
      calc ℓ y = g - (3 - 2 * (d : ℤ)) • g := eq_sub_of_add_eq' hsu
        _ = (1 : ℤ) • g - (3 - 2 * (d : ℤ)) • g := by rw [one_zsmul]
        _ = (2 * (d : ℤ) - 2) • g := by
          rw [sub_eq_add_neg, ← sub_zsmul]
          congr 1; omega
    have h2d2 : ¬ (2 * (d : ℤ) ≡ 2 [ZMOD (addOrderOf g : ℤ)]) := by
      rw [not_modEq_addOrderOf_iff_zsmul_ne_zero]
      exact hℓ_y ▸ hne0 y
    exact ⟨g, hg_ne0, hd1, hd2, h2d2, h2d3⟩
  · subst hp₂
    have hcases : (∃ i : Fin k, G.IsWeakSupportVertex (Sum.inl (Sum.inr i))) ∨
        (∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i))) := by
      by_cases hex : ∃ i : Fin k, q i = 1
      · obtain ⟨i, hi⟩ := hex
        exact Or.inl ⟨i,
          (isWeakSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr hi⟩
      · push Not at hex
        refine Or.inr fun i ↦
          (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr ?_
        change 2 ≤ q i
        have := hq i; have := hex i; omega
    have hex_g : ∃ g : A, g ≠ 0 ∧ ((d : ℤ) - 1) • g ≠ 0 ∧ ((d : ℤ) - 2) • g ≠ 0 ∧
        (2 * (d : ℤ) - 3) • g ≠ 0 ∧
        ∀ i : Fin k, q i = 1 → (2 * (d : ℤ) - 2) • g ≠ 0 := by
      rcases hcases with hw | hs
      · obtain ⟨g, hg0, hd1, hd2, h2d2, h2d3⟩ := hWeakImp hw
        rw [not_modEq_addOrderOf_iff_zsmul_ne_zero] at hd1 hd2 h2d2 h2d3
        exact ⟨g, hg0, hd1, hd2, h2d3, fun _ _ ↦ h2d2⟩
      · obtain ⟨g, hg0, hd1, hd2, h2d3⟩ := hStrongImp hs
        rw [not_modEq_addOrderOf_iff_zsmul_ne_zero] at hd1 hd2 h2d3
        refine ⟨g, hg0, hd1, hd2, h2d3, fun i hqi1 ↦ ?_⟩
        have hqi2 : 2 ≤ q i :=
          (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mp (hs i)
        omega
    obtain ⟨g, hg0, hd1, hd2, h2d3, h2d2_weak⟩ := hex_g
    have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A,
        (∀ j, f j ≠ 0) ∧ ∑ j, f j = (2 * (d : ℤ) - 2) • g := by
      intro i
      rcases eq_or_lt_of_le (hq i) with h1 | hgt
      · exact ⟨fun _ ↦ (2 * (d : ℤ) - 2) • g, fun _ ↦ h2d2_weak i h1.symm, by
          rw [sum_fin_eq_single_zero h1.symm]⟩
      · exact lemma_2_4_exists_nonzero_sum_of_two_le hA _ hgt
    choose fq hfq_ne hfq_sum using hex_fq
    let baseLbl : Fin 4 → A :=
      ![(3 - 2 * (d : ℤ)) • g, (2 - (d : ℤ)) • g, ((d : ℤ) - 1) • g, ((d : ℤ) - 1) • g]
    let ℓ : ((Fin 4 ⊕ Fin k) ⊕
        Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![0, 0, 0, 0] q w)) → A := fun x ↦
      match x with
      | Sum.inl (Sum.inl u) => baseLbl u
      | Sum.inl (Sum.inr _) => g
      | Sum.inr ⟨Sum.inl u, j⟩ => by exfalso; fin_cases u <;> exact j.elim0
      | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
    refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · rintro ((u | i) | ⟨u | i, j⟩)
      · fin_cases u
        · change (3 - 2 * (d : ℤ)) • g ≠ 0
          intro h0; apply h2d3
          rw [show 2 * (d : ℤ) - 3 = -(3 - 2 * (d : ℤ)) by omega, neg_zsmul, h0, neg_zero]
        · change (2 - (d : ℤ)) • g ≠ 0
          intro h0; apply hd2
          rw [show (d : ℤ) - 2 = -(2 - (d : ℤ)) by omega, neg_zsmul, h0, neg_zero]
        · exact hd1
        · exact hd1
      · exact hg0
      · fin_cases u <;> exact j.elim0
      · exact hfq_ne i j
    · rintro ((u | i) | ⟨w, j⟩)
      · fin_cases u
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
          rw [neighborSum_stemHub_inl_hub, g2Core_neighborSum_zero,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 0) rfl, add_zero]
          change (2 - (d : ℤ)) • g + ∑ _ : Fin k, g = g
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd_eq, ← natCast_zsmul,
            ← add_zsmul]
          have : (2 - ((1 + k : ℕ) : ℤ)) + (k : ℤ) = 1 := by omega
          rw [this, one_zsmul]
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
          rw [neighborSum_stemHub_inl_ne g2Core (by decide : (1 : Fin 4) ≠ 0),
            g2Core_neighborSum_one,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 1) rfl, add_zero]
          change (3 - 2 * (d : ℤ)) • g + ((d : ℤ) - 1) • g + ((d : ℤ) - 1) • g = g
          rw [← add_zsmul, ← add_zsmul]
          have : (3 - 2 * (d : ℤ)) + ((d : ℤ) - 1) + ((d : ℤ) - 1) = 1 := by omega
          rw [this, one_zsmul]
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
          rw [neighborSum_stemHub_inl_ne g2Core (by decide : (2 : Fin 4) ≠ 0),
            g2Core_neighborSum_two,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 2) rfl, add_zero]
          change (2 - (d : ℤ)) • g + ((d : ℤ) - 1) • g = g
          rw [← add_zsmul]
          have : (2 - (d : ℤ)) + ((d : ℤ) - 1) = 1 := by omega
          rw [this, one_zsmul]
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 3)) = g
          rw [neighborSum_stemHub_inl_ne g2Core (by decide : (3 : Fin 4) ≠ 0),
            g2Core_neighborSum_three,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 3) rfl, add_zero]
          change (2 - (d : ℤ)) • g + ((d : ℤ) - 1) • g = g
          rw [← add_zsmul]
          have : (2 - (d : ℤ)) + ((d : ℤ) - 1) = 1 := by omega
          rw [this, one_zsmul]
      · rw [neighborSum_stemHub_inr]
        have hq_sum :
            ∑ j : Fin (Sum.elim ![0, 0, 0, 0] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
              ∑ j : Fin (q i), fq i j :=
          sum_fin_cast_eq rfl _ _ fun _ ↦ rfl
        rw [hq_sum, hfq_sum i]
        change (3 - 2 * (d : ℤ)) • g + (2 * (d : ℤ) - 2) • g = g
        rw [← add_zsmul]
        have : (3 - 2 * (d : ℤ)) + (2 * (d : ℤ) - 2) = 1 := by omega
        rw [this, one_zsmul]
      · rw [neighborSum_attachPendants_inr]
        rcases w with u | i
        · exfalso; fin_cases u <;> exact j.elim0
        · rfl

/-- For a finite additive abelian group `A` of order at least `3`, `1 ≤ k`, `∀ i, 1 ≤ q i`, and
`p₁ ≠ 0`, `unicyclicH1 k q p₁ p₂` is `A`-vertex magic if and only if `p₂ = 0`, every stem vertex
`u_i` is a strong support vertex, and either `p₁ = 1` with an involution `h` and `g ∉ {0, h}`
satisfying `h ≠ (d(v₁) - 2) • g`, or `2 ≤ p₁` with `Even (Fintype.card A)`. -/
theorem prop_3_5_unicyclicH1_pos_isVertexMagic_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    {p₁ : ℕ} (hp₁ : p₁ ≠ 0) (p₂ : ℕ) :
    let G := unicyclicH1 k q p₁ p₂
    let d := G.degree (Sum.inl (Sum.inl 0))
    G.IsVertexMagic A ↔
      p₂ = 0 ∧
      (∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i))) ∧
      (p₁ = 1 → ∃ h g : A, IsInvolution h ∧ g ≠ 0 ∧ g ≠ h ∧ h ≠ ((d : ℤ) - 2) • g) ∧
      (2 ≤ p₁ → Even (Fintype.card A)) := by
  intro G d
  have hDeg := unicyclicH1_two_le_deg hk hq p₁ p₂
  have hd_eq : d = 1 + k + p₁ := by
    have hg0 : g2Core.degree 0 = 1 := by decide
    simpa [G, d, hg0] using degree_stemHub_inl g2Core 0 ![p₁, p₂, 0, 0] q 0
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₂, hStrong, hCase1, hCase2⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hv₁_sup : G.IsSupportVertex (Sum.inl (Sum.inl 0)) :=
      (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
        (by change 0 < p₁; omega)
    have hu_sup : ∀ i : Fin k, G.IsSupportVertex (Sum.inl (Sum.inr i)) := fun i ↦
      (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr (hq i)
    have hg_ne0 : g ≠ 0 := hℓ.magicConstant_ne_zero_of_isSupportVertex hv₁_sup
    have hℓ_v₁ : ℓ (Sum.inl (Sum.inl 0)) = g := hℓ.apply_eq_of_isSupportVertex hv₁_sup
    have hℓ_u : ∀ i : Fin k, ℓ (Sum.inl (Sum.inr i)) = g := fun i ↦
      hℓ.apply_eq_of_isSupportVertex (hu_sup i)
    have hp₂0 : p₂ = 0 := by
      by_contra hp₂_ne
      have hv₂_sup : G.IsSupportVertex (Sum.inl (Sum.inl 1)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)).mpr
          (by change 0 < p₂; omega)
      have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = g := hℓ.apply_eq_of_isSupportVertex hv₂_sup
      have hs₃ := hsum (Sum.inl (Sum.inl 2))
      rw [neighborSum_stemHub_inl_ne g2Core (by decide : (2 : Fin 4) ≠ 0) ![p₁, p₂, 0, 0] q,
        g2Core_neighborSum_two,
        sum_elim_inl_eq_zero (p := ![p₁, p₂, 0, 0]) (u := 2) rfl, add_zero, hℓ_v₂] at hs₃
      exact hne0 (Sum.inl (Sum.inl 3)) (by simpa using congrArg (fun x ↦ -g + x) hs₃)
    have hStrong_u : ∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i)) := by
      intro i
      rw [isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)]
      change 2 ≤ q i
      by_contra hlt2
      have hqi1 : q i = 1 := by have := hq i; omega
      have hsu := hsum (Sum.inl (Sum.inr i))
      rw [neighborSum_stemHub_inr, hℓ_v₁,
        sum_elim_inr_eq_single_zero (p := ![p₁, p₂, 0, 0]) hqi1] at hsu
      exact hne0 _ (by simpa using congrArg (fun x ↦ -g + x) hsu)
    subst hp₂0
    have hs₂ := hsum (Sum.inl (Sum.inl 2))
    rw [neighborSum_stemHub_inl_ne g2Core (by decide : (2 : Fin 4) ≠ 0) ![p₁, 0, 0, 0] q,
      g2Core_neighborSum_two,
      sum_elim_inl_eq_zero (p := ![p₁, 0, 0, 0]) (u := 2) rfl, add_zero] at hs₂
    have hs₃ := hsum (Sum.inl (Sum.inl 3))
    rw [neighborSum_stemHub_inl_ne g2Core (by decide : (3 : Fin 4) ≠ 0) ![p₁, 0, 0, 0] q,
      g2Core_neighborSum_three,
      sum_elim_inl_eq_zero (p := ![p₁, 0, 0, 0]) (u := 3) rfl, add_zero] at hs₃
    set h := ℓ (Sum.inl (Sum.inl 2))
    have hh_ne0 : h ≠ 0 := hne0 (Sum.inl (Sum.inl 2))
    have hℓ_v₄ : ℓ (Sum.inl (Sum.inl 3)) = h := add_left_cancel (hs₂.trans hs₃.symm)
    have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = g - h := eq_sub_of_add_eq hs₃
    have hg_ne_h : g ≠ h := fun heq ↦ hne0 (Sum.inl (Sum.inl 1)) (by rw [hℓ_v₂, heq, sub_self])
    have hs₁ := hsum (Sum.inl (Sum.inl 1))
    rw [neighborSum_stemHub_inl_ne g2Core (by decide : (1 : Fin 4) ≠ 0) ![p₁, 0, 0, 0] q,
      g2Core_neighborSum_one,
      sum_elim_inl_eq_zero (p := ![p₁, 0, 0, 0]) (u := 1) rfl, add_zero, hℓ_v₁, hℓ_v₄] at hs₁
    have h2h : 2 • h = 0 := by
      rw [two_nsmul]
      have : g + (h + h) = g := by simpa [add_assoc] using hs₁
      simpa using congrArg (fun x ↦ -g + x) this
    have hh_inv : IsInvolution h := isInvolution_iff.mpr ⟨hh_ne0, h2h⟩
    refine ⟨rfl, hStrong_u, fun hp₁1 ↦ ?_, fun _ ↦
      exists_isInvolution_iff_even_card.mp ⟨h, hh_inv⟩⟩
    refine ⟨h, g, hh_inv, hg_ne0, hg_ne_h, fun hcontra ↦ ?_⟩
    have hs₀ := hsum (Sum.inl (Sum.inl 0))
    rw [neighborSum_stemHub_inl_hub, g2Core_neighborSum_zero, hℓ_v₂] at hs₀
    simp only [hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₀
    let z : (Fin 4 ⊕ Fin k) ⊕ Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, 0, 0, 0] q w) :=
      Sum.inr ⟨Sum.inl 0, ⟨0, (by simp [hp₁1] :
        Sum.elim ![p₁, 0, 0, 0] q (Sum.inl 0) = 1) ▸ Nat.zero_lt_one⟩⟩
    rw [sum_elim_inl_eq_single_zero (p := ![p₁, 0, 0, 0]) (q := q) (u := 0) hp₁1] at hs₀
    have hk_eq : ((d : ℤ) - 2) • g = k • g := by
      have : (d : ℤ) - 2 = (k : ℤ) := by omega
      rw [this, natCast_zsmul]
    rw [← hk_eq, ← hcontra] at hs₀
    exact hne0 z (by
      have : g + ℓ z = g := by rw [sub_add_cancel] at hs₀; exact hs₀
      simpa using congrArg (fun x ↦ -g + x) this)
  · subst hp₂
    have hq2 : ∀ i : Fin k, 2 ≤ q i := fun i ↦
      (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mp (hStrong i)
    have hex_hg : ∃ (h g : A) (fp₁ : Fin p₁ → A),
        IsInvolution h ∧ g ≠ 0 ∧ g ≠ h ∧ (∀ j, fp₁ j ≠ 0) ∧ ∑ j, fp₁ j = h - k • g := by
      rcases (by omega : p₁ = 1 ∨ 2 ≤ p₁) with hp₁1 | hp₁2
      · obtain ⟨h, g, hh, hg0, hgh, hne⟩ := hCase1 hp₁1
        have hdk : (d : ℤ) - 2 = (k : ℤ) := by omega
        have hdiff_ne : h - k • g ≠ 0 := by
          rw [← natCast_zsmul, ← hdk]
          exact sub_ne_zero.mpr hne
        exact ⟨h, g, fun _ ↦ h - k • g, hh, hg0, hgh, fun _ ↦ hdiff_ne, by
          rw [sum_fin_eq_single_zero hp₁1]⟩
      · obtain ⟨h, hh⟩ := exists_isInvolution_iff_even_card.mpr (hCase2 hp₁2)
        obtain ⟨g, hg0, hgh⟩ := exists_ne_zero_ne_of_three_le_card hA h
        obtain ⟨fp₁, hfp₁_ne, hfp₁_sum⟩ :=
          lemma_2_4_exists_nonzero_sum_of_two_le hA (h - k • g) hp₁2
        exact ⟨h, g, fp₁, hh, hg0, hgh, hfp₁_ne, hfp₁_sum⟩
    obtain ⟨h, g, fp₁, hh, hg0, hgh, hfp₁_ne, hfp₁_sum⟩ := hex_hg
    obtain ⟨hh0, h2h⟩ := isInvolution_iff.mp hh
    have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = 0 :=
      fun i ↦ lemma_2_4_exists_nonzero_sum_of_two_le hA 0 (hq2 i)
    choose fq hfq_ne hfq_sum using hex_fq
    let baseLbl : Fin 4 → A := ![g, g - h, h, h]
    let ℓ : ((Fin 4 ⊕ Fin k) ⊕
        Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, 0, 0, 0] q w)) → A := fun x ↦
      match x with
      | Sum.inl (Sum.inl u) => baseLbl u
      | Sum.inl (Sum.inr _) => g
      | Sum.inr ⟨Sum.inl u, j⟩ =>
          if hu0 : u = 0 then fp₁ ⟨j.1, by simpa [hu0] using j.2⟩
          else by
            exfalso; fin_cases u
            · exact hu0 rfl
            · exact j.elim0
            · exact j.elim0
            · exact j.elim0
      | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
    refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · rintro ((u | i) | ⟨u | i, j⟩)
      · fin_cases u
        · exact hg0
        · exact sub_ne_zero.mpr hgh
        · exact hh0
        · exact hh0
      · exact hg0
      · fin_cases u
        · exact hfp₁_ne j
        · exact j.elim0
        · exact j.elim0
        · exact j.elim0
      · exact hfq_ne i j
    · rintro ((u | i) | ⟨w, j⟩)
      · fin_cases u
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
          rw [neighborSum_stemHub_inl_hub, g2Core_neighborSum_zero]
          have hp_sum :
              ∑ j : Fin (Sum.elim ![p₁, 0, 0, 0] q (Sum.inl 0)), ℓ (Sum.inr ⟨Sum.inl 0, j⟩) =
                ∑ j : Fin p₁, fp₁ j :=
            sum_fin_cast_eq rfl _ _ fun _ ↦ by dsimp only [ℓ]; simp
          rw [hp_sum, hfp₁_sum]
          change (g - h) + (∑ _ : Fin k, g) + (h - k • g) = g
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          abel
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
          rw [neighborSum_stemHub_inl_ne g2Core (by decide : (1 : Fin 4) ≠ 0),
            g2Core_neighborSum_one,
            sum_elim_inl_eq_zero (p := ![p₁, 0, 0, 0]) (u := 1) rfl, add_zero]
          change g + h + h = g
          rw [add_assoc, ← two_nsmul, h2h, add_zero]
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
          rw [neighborSum_stemHub_inl_ne g2Core (by decide : (2 : Fin 4) ≠ 0),
            g2Core_neighborSum_two,
            sum_elim_inl_eq_zero (p := ![p₁, 0, 0, 0]) (u := 2) rfl, add_zero]
          change (g - h) + h = g
          abel
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 3)) = g
          rw [neighborSum_stemHub_inl_ne g2Core (by decide : (3 : Fin 4) ≠ 0),
            g2Core_neighborSum_three,
            sum_elim_inl_eq_zero (p := ![p₁, 0, 0, 0]) (u := 3) rfl, add_zero]
          change (g - h) + h = g
          abel
      · rw [neighborSum_stemHub_inr]
        have hq_sum :
            ∑ j : Fin (Sum.elim ![p₁, 0, 0, 0] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
              ∑ j : Fin (q i), fq i j :=
          sum_fin_cast_eq rfl _ _ fun _ ↦ rfl
        rw [hq_sum, hfq_sum i, add_zero]
        rfl
      · rw [neighborSum_attachPendants_inr]
        rcases w with u | i
        · fin_cases u
          · rfl
          · exact j.elim0
          · exact j.elim0
          · exact j.elim0
        · rfl

/-- For `1 ≤ k` and `∀ i, 1 ≤ q i`, `unicyclicH1 k q p₁ p₂` is never group vertex magic. -/
theorem cor_3_6_unicyclicH1_not_isGroupVertexMagic {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ}
    (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ : ℕ) :
    ¬ (unicyclicH1 k q p₁ p₂).IsGroupVertexMagic := by
  intro hG
  have hZ2 := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
    (Sum.inl (Sum.inl 2)) (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩)
  have hd2 : (unicyclicH1 k q p₁ p₂).degree (Sum.inl (Sum.inl 2)) = 2 := by
    have hg2 : g2Core.degree 2 = 2 := by decide
    simpa [hg2] using degree_stemHub_inl g2Core 0 ![p₁, p₂, 0, 0] q 2
  have hd1 : (unicyclicH1 k q p₁ p₂).degree
      (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩) = 1 :=
    degree_attachPendants_inr _ _ _
  rw [hd2, hd1] at hZ2
  omega

end Papers.arxiv_2303_04588
