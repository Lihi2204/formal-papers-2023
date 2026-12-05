module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Reset
   thresholds of transformation monoids", arXiv:2309.08321, https://arxiv.org/abs/2309.08321,
   DOI: https://doi.org/10.1007/s10559-024-00660-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Papers.arxiv_2309_08321.OnePoint

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Automata and Transformation Monoids with a Primitive Permutation Group

First part of Section 7 of Rystsov and Szykuła, *Reset thresholds of transformation monoids*
(`arXiv:2309.08321`): primitive permutation groups, the Higman–Sims orbital criterion (Theorem 11),
transitivity of primitive groups (Proposition 12), quadratic reset threshold bounds for one-point
and weakly singular automata with a primitive group (Theorem 13, Corollary 14), maximal singular
rank (Lemma 15), and quadratic bounds for transformation monoids (Theorem 16 and the full
transformation monoid corollary).

## Main definitions

- `IsGroupCongruence`: a `G`-invariant equivalence relation on `S`.
- `IsPrimitivePermGroup`: congruence-based primitivity of a permutation group on `S`.
- `permSubgroupOfSubmonoid`: the corresponding `Subgroup (Equiv.Perm S)` for a finite permutation
  submonoid, together with the equivalence `isPrimitivePermGroup_iff_mulAction_isPreprimitive`
  connecting to Mathlib's `MulAction.IsPreprimitive`.
- `maxSingularRank`: maximal rank `sr(M)` among singular transformations in `M`.

## Main results

- `isPrimitivePermGroup_iff_orbital_stronglyConnected` (Theorem 11, Higman–Sims).
- `isTransitive_of_isPrimitivePermGroup` (Proposition 12).
- `onePoint_primitive_stronglyConnected_and_resetThreshold_le` (Theorem 13).
- `weaklySingular_primitive_completelyReachable_and_resetThreshold_le` (Corollary 14).
- `exists_onePointSingular_mem_of_closure_eq` (Lemma 15).
- `monoidResetThreshold_le_of_onePoint_and_primitive` (Theorem 16).
- `monoidResetThreshold_top_le`: `rt(End_n(S)) ≤ 2(n - 1)(n - 2) + 1` for `n > 2`.
-/

public section

namespace Papers.arxiv_2309_08321

universe u

section PrimitiveGroups

/-- A congruence of a transformation submonoid `G` on `S`: an equivalence relation `r` preserved
by every `g ∈ G` (Section 7). -/
def IsGroupCongruence {S : Type u} (G : Submonoid (Transform S)) (r : S → S → Prop) : Prop :=
  Equivalence r ∧ ∀ g ∈ G, ∀ s t : S, r s t → r (eval g s) (eval g t)

theorem isGroupCongruence_iff {S : Type u} {G : Submonoid (Transform S)} {r : S → S → Prop} :
    IsGroupCongruence G r ↔
      Equivalence r ∧ ∀ g ∈ G, ∀ s t : S, r s t → r (eval g s) (eval g t) :=
  Iff.rfl

/-- A permutation group `G` on `S` is primitive if its only congruences are the diagonal `Δ_S`
and the universal relation `S × S` (Section 7). -/
def IsPrimitivePermGroup {S : Type u} (G : Submonoid (Transform S)) : Prop :=
  IsPermSubmonoid G ∧
    ∀ r : S → S → Prop, IsGroupCongruence G r →
      (∀ s t : S, r s t ↔ s = t) ∨ (∀ s t : S, r s t)

theorem isPrimitivePermGroup_iff {S : Type u} {G : Submonoid (Transform S)} :
    IsPrimitivePermGroup G ↔
      IsPermSubmonoid G ∧
        ∀ r : S → S → Prop, IsGroupCongruence G r →
          (∀ s t : S, r s t ↔ s = t) ∨ (∀ s t : S, r s t) :=
  Iff.rfl

/-- A non-diagonal equivalence relation relates at least one pair of distinct elements. -/
private theorem exists_ne_of_not_diag {S : Type u} {r : S → S → Prop} (hreqv : Equivalence r)
    (hdiag : ¬ ∀ s t : S, r s t ↔ s = t) :
    ∃ s t : S, s ≠ t ∧ r s t := by
  push Not at hdiag
  obtain ⟨s, t, hne⟩ := hdiag
  rcases hne with ⟨hrst, hst⟩ | ⟨hnrst, rfl⟩
  · exact ⟨s, t, hst, hrst⟩
  · exact absurd (hreqv.refl s) hnrst

/-- If `G ≤ H` are permutation submonoids and `G` is primitive, then `H` is primitive. -/
theorem isPrimitivePermGroup_of_le {S : Type u} {G H : Submonoid (Transform S)}
    (hGH : G ≤ H) (hHperm : IsPermSubmonoid H) (hGprim : IsPrimitivePermGroup G) :
    IsPrimitivePermGroup H := by
  refine isPrimitivePermGroup_iff.mpr ⟨hHperm, fun r hr ↦ ?_⟩
  obtain ⟨hreqv, hrH⟩ := isGroupCongruence_iff.mp hr
  exact (isPrimitivePermGroup_iff.mp hGprim).2 r
    (isGroupCongruence_iff.mpr ⟨hreqv, fun g hg ↦ hrH g (hGH hg)⟩)

/-- Theorem 11 (Higman–Sims): a finite transitive permutation group `G` on `S` is primitive
if and only if every orbital digraph `(S, (s, t)G)` (`s ≠ t`) is strongly connected. -/
theorem isPrimitivePermGroup_iff_orbital_stronglyConnected {S : Type u} [Finite S]
    {G : Submonoid (Transform S)} (hperm : IsPermSubmonoid G) (htrans : IsTransitive G) :
    IsPrimitivePermGroup G ↔ ∀ s t : S, s ≠ t → IsStronglyConnected (orbital G s t) := by
  constructor
  · intro hprim s t hst
    set ρ := orbital G s t
    have hinv : ∀ g ∈ G, ∀ u v : S,
        Relation.ReflTransGen ρ u v → Relation.ReflTransGen ρ (eval g u) (eval g v) := by
      intro g hgG u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        obtain ⟨h, hhG, rfl, rfl⟩ := orbital_iff.mp hxy
        refine ih.tail (orbital_iff.mpr ⟨h * g, G.mul_mem hhG hgG, eval_mul h g s, eval_mul h g t⟩)
    let reach : S → Set S := fun x ↦ { y : S | Relation.ReflTransGen ρ x y }
    have hreach_image : ∀ g ∈ G, ∀ x : S, reach (eval g x) = eval g '' reach x := by
      intro g hgG x
      have hg_perm : IsPermutation g := (isPermSubmonoid_iff.mp hperm) g hgG
      have hg_inv_mem : permInv hg_perm ∈ G := permInv_mem_submonoid hgG hg_perm
      ext y
      simp only [reach, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hxy
        refine ⟨eval (permInv hg_perm) y, ?_, eval_eval_permInv hg_perm y⟩
        have hstep := hinv (permInv hg_perm) hg_inv_mem (eval g x) y hxy
        rwa [eval_permInv_eval hg_perm x] at hstep
      · rintro ⟨z, hxz, rfl⟩
        exact hinv g hgG x z hxz
    have hreach_card_eq : ∀ x y : S, (reach x).ncard = (reach y).ncard := by
      intro x y
      obtain ⟨g, hgG, hgx⟩ := (isTransitive_iff.mp htrans) x y
      have hg_perm : IsPermutation g := (isPermSubmonoid_iff.mp hperm) g hgG
      rw [← hgx, hreach_image g hgG x,
        Set.ncard_image_of_injective _ (isPermutation_iff.mp hg_perm).1]
    have hsymm : ∀ x y : S, Relation.ReflTransGen ρ x y → Relation.ReflTransGen ρ y x := by
      intro x y hxy
      have hsub : reach y ⊆ reach x := fun z hz ↦ hxy.trans hz
      have heq : reach y = reach x :=
        Set.eq_of_subset_of_ncard_le hsub (le_of_eq (hreach_card_eq x y)) (Set.toFinite _)
      have hx : x ∈ reach y := by
        rw [heq]
        exact Relation.ReflTransGen.refl
      exact hx
    have hcong : IsGroupCongruence G (Relation.ReflTransGen ρ) :=
      isGroupCongruence_iff.mpr
        ⟨⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ hsymm _ _ h, fun h₁ h₂ ↦ h₁.trans h₂⟩, hinv⟩
    rcases (isPrimitivePermGroup_iff.mp hprim).2 _ hcong with hdiag | huniv
    · exfalso
      have hst_rel : Relation.ReflTransGen ρ s t :=
        Relation.ReflTransGen.single (orbital_iff.mpr ⟨1, G.one_mem, eval_one s, eval_one t⟩)
      exact hst ((hdiag s t).mp hst_rel)
    · exact isStronglyConnected_iff.mpr huniv
  · intro horb
    refine isPrimitivePermGroup_iff.mpr ⟨hperm, fun r hr ↦ ?_⟩
    obtain ⟨hreqv, hrG⟩ := isGroupCongruence_iff.mp hr
    by_cases hdiag : ∀ s t : S, r s t ↔ s = t
    · exact Or.inl hdiag
    · right
      obtain ⟨s, t, hst, hrst⟩ := exists_ne_of_not_diag hreqv hdiag
      have hsc := horb s t hst
      intro u v
      have hpath := (isStronglyConnected_iff.mp hsc) u v
      induction hpath with
      | refl => exact hreqv.refl u
      | @tail x y _ hxy ih =>
        obtain ⟨g, hgG, rfl, rfl⟩ := orbital_iff.mp hxy
        exact hreqv.trans ih (hrG g hgG s t hrst)

/-- Proposition 12: every primitive permutation group `G` on a finite state set `S` with
`|S| > 2` is transitive. -/
theorem isTransitive_of_isPrimitivePermGroup {S : Type u} [Finite S]
    (hcard : 2 < Nat.card S) {G : Submonoid (Transform S)} (hprim : IsPrimitivePermGroup G) :
    IsTransitive G := by
  have hperm : IsPermSubmonoid G := (isPrimitivePermGroup_iff.mp hprim).1
  rw [isTransitive_iff]
  intro s t
  set U : Set S := { x : S | ∃ g ∈ G, eval g s = x }
  have hsU : s ∈ U := ⟨1, G.one_mem, eval_one s⟩
  have hU_inv : ∀ g ∈ G, ∀ x : S, x ∈ U ↔ eval g x ∈ U := by
    intro g hgG x
    have hg_perm : IsPermutation g := (isPermSubmonoid_iff.mp hperm) g hgG
    have hg_inv_mem : permInv hg_perm ∈ G := permInv_mem_submonoid hgG hg_perm
    constructor
    · rintro ⟨h, hhG, rfl⟩
      exact ⟨h * g, G.mul_mem hhG hgG, eval_mul h g s⟩
    · rintro ⟨h, hhG, hhx⟩
      refine ⟨h * permInv hg_perm, G.mul_mem hhG hg_inv_mem, ?_⟩
      rw [eval_mul, hhx, eval_permInv_eval]
  have hU_nontriv : ∃ u ∈ U, u ≠ s := by
    by_contra hsingle
    push Not at hsingle
    have hfix : ∀ g ∈ G, eval g s = s := fun g hgG ↦ hsingle (eval g s) ⟨g, hgG, rfl⟩
    let τ : S → S → Prop := fun x y ↦ (x = s ↔ y = s)
    have hτ_cong : IsGroupCongruence G τ := by
      refine isGroupCongruence_iff.mpr ⟨⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩,
        fun g hgG x y hxy ↦ ?_⟩
      have hinj := (isPermutation_iff.mp ((isPermSubmonoid_iff.mp hperm) g hgG)).1
      have hgs : eval g s = s := hfix g hgG
      have hgx : eval g x = s ↔ x = s := by
        conv_lhs => rw [← hgs]
        exact hinj.eq_iff
      have hgy : eval g y = s ↔ y = s := by
        conv_lhs => rw [← hgs]
        exact hinj.eq_iff
      exact hgx.trans (hxy.trans hgy.symm)
    have hdiff_card : 2 ≤ (Set.univ \ ({s} : Set S)).ncard := by
      have h := Set.ncard_sdiff_singleton_add_one (Set.mem_univ s) (Set.toFinite _)
      rw [Set.ncard_univ] at h
      omega
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (by omega : 0 < (Set.univ \ ({s} : Set S)).ncard)
    have hdiff2 : 0 < ((Set.univ \ ({s} : Set S)) \ {x}).ncard := by
      have h := Set.ncard_sdiff_singleton_add_one hx (Set.toFinite _)
      omega
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff2
    have hxs : x ≠ s := hx.2
    have hys : y ≠ s := hy.1.2
    have hyx : y ≠ x := hy.2
    rcases (isPrimitivePermGroup_iff.mp hprim).2 τ hτ_cong with hdiag | huniv
    · have hτxy : τ x y := iff_of_false hxs hys
      exact hyx ((hdiag x y).mp hτxy).symm
    · exact hxs ((huniv s x).mp rfl)
  obtain ⟨u, huU, hus⟩ := hU_nontriv
  let σ : S → S → Prop := fun x y ↦ (x ∈ U ∧ y ∈ U) ∨ x = y
  have hσ_cong : IsGroupCongruence G σ := by
    refine isGroupCongruence_iff.mpr ⟨⟨fun _ ↦ Or.inr rfl, ?_, ?_⟩, ?_⟩
    · rintro x y (⟨hx, hy⟩ | rfl)
      · exact Or.inl ⟨hy, hx⟩
      · exact Or.inr rfl
    · rintro x y z (⟨hx, hy⟩ | rfl) (⟨hy', hz⟩ | rfl)
      · exact Or.inl ⟨hx, hz⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inl ⟨hy', hz⟩
      · exact Or.inr rfl
    · rintro g hgG x y (⟨hx, hy⟩ | rfl)
      · exact Or.inl ⟨(hU_inv g hgG x).mp hx, (hU_inv g hgG y).mp hy⟩
      · exact Or.inr rfl
  rcases (isPrimitivePermGroup_iff.mp hprim).2 σ hσ_cong with hdiag | huniv
  · exact absurd ((hdiag u s).mp (Or.inl ⟨huU, hsU⟩)) hus
  · rcases huniv s t with ⟨_, htU⟩ | rfl
    · exact htU
    · exact hsU

/-- The subgroup of `Equiv.Perm S` corresponding to a finite permutation submonoid `G`. -/
noncomputable def permSubgroupOfSubmonoid {S : Type u} [Finite S]
    {G : Submonoid (Transform S)} (hperm : IsPermSubmonoid G) : Subgroup (Equiv.Perm S) where
  carrier := { p : Equiv.Perm S | ofFun (p : S → S) ∈ G }
  one_mem' := by
    change ofFun ((1 : Equiv.Perm S) : S → S) ∈ G
    have heq : ofFun ((1 : Equiv.Perm S) : S → S) = (1 : Transform S) :=
      transform_ext fun s ↦ by rw [eval_ofFun, eval_one]; rfl
    rw [heq]
    exact G.one_mem
  mul_mem' {p q} hp hq := by
    change ofFun ((p * q : Equiv.Perm S) : S → S) ∈ G
    have heq : ofFun ((p * q : Equiv.Perm S) : S → S) =
        ofFun (q : S → S) * ofFun (p : S → S) :=
      transform_ext fun s ↦ by rw [eval_ofFun, eval_mul, eval_ofFun, eval_ofFun]; rfl
    rw [heq]
    exact G.mul_mem hq hp
  inv_mem' {p} hp := by
    change ofFun ((p⁻¹ : Equiv.Perm S) : S → S) ∈ G
    have hpp : IsPermutation (ofFun (p : S → S)) := (isPermSubmonoid_iff.mp hperm) _ hp
    have heq : ofFun ((p⁻¹ : Equiv.Perm S) : S → S) = permInv hpp := by
      refine transform_ext fun s ↦ ?_
      have h1 : eval (ofFun (p : S → S)) (eval (permInv hpp) s) = s := eval_eval_permInv hpp s
      rw [eval_ofFun] at h1 ⊢
      have h2 := congrArg (p⁻¹ : Equiv.Perm S) h1
      simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h2.symm
    rw [heq]
    exact permInv_mem_submonoid hp hpp

/-- Equivalence between the paper's congruence-based primitivity definition (`IsPrimitivePermGroup`)
and Mathlib's `MulAction.IsPreprimitive` on `S` when `|S| > 2`. -/
theorem isPrimitivePermGroup_iff_mulAction_isPreprimitive {S : Type u} [Finite S]
    (hcard : 2 < Nat.card S) {G : Submonoid (Transform S)} (hperm : IsPermSubmonoid G) :
    IsPrimitivePermGroup G ↔ MulAction.IsPreprimitive (permSubgroupOfSubmonoid hperm) S := by
  open scoped Pointwise in
  have hmem_perm : ∀ g ∈ G, ∃ p : permSubgroupOfSubmonoid hperm,
      ∀ s, (p : Equiv.Perm S) s = eval g s := by
    intro g hgG
    let p : Equiv.Perm S :=
      Equiv.ofBijective (eval g) (isPermutation_iff.mp ((isPermSubmonoid_iff.mp hperm) g hgG))
    have hp_mem : p ∈ permSubgroupOfSubmonoid hperm := by
      change ofFun (p : S → S) ∈ G
      have heq : ofFun (p : S → S) = g := transform_ext fun s ↦ eval_ofFun _ s
      rwa [heq]
    exact ⟨⟨p, hp_mem⟩, fun _ ↦ rfl⟩
  have hmem_sub : ∀ p : permSubgroupOfSubmonoid hperm, ofFun ((p : Equiv.Perm S) : S → S) ∈ G :=
    fun p ↦ p.2
  constructor
  · intro hprim
    have htransG : IsTransitive G := isTransitive_of_isPrimitivePermGroup hcard hprim
    have htransP : MulAction.IsPretransitive (permSubgroupOfSubmonoid hperm) S := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨g, hgG, hgx⟩ := (isTransitive_iff.mp htransG) x y
      obtain ⟨p, hp⟩ := hmem_perm g hgG
      exact ⟨p, by change (p : Equiv.Perm S) x = y; rw [hp x, hgx]⟩
    refine @MulAction.IsPreprimitive.mk _ _ _ htransP fun {B} hB ↦ ?_
    by_cases hBempty : B = ∅
    · exact Or.inl (hBempty ▸ Set.subsingleton_empty)
    · obtain ⟨b₀, hb₀⟩ := Set.nonempty_iff_ne_empty.mpr hBempty
      let r : S → S → Prop :=
        fun x y ↦ ∃ p : permSubgroupOfSubmonoid hperm, x ∈ p • B ∧ y ∈ p • B
      have hreqv : Equivalence r := by
        refine ⟨?_, ?_, ?_⟩
        · intro x
          obtain ⟨p, hp⟩ := htransP.exists_smul_eq b₀ x
          exact ⟨p, hp ▸ Set.smul_mem_smul_set hb₀, hp ▸ Set.smul_mem_smul_set hb₀⟩
        · rintro x y ⟨p, hx, hy⟩
          exact ⟨p, hy, hx⟩
        · rintro x y z ⟨p, hx, hy⟩ ⟨q, hy', hz⟩
          have heq : p • B = q • B :=
            (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mp hB) ⟨y, hy, hy'⟩
          exact ⟨p, hx, heq ▸ hz⟩
      have hrG : ∀ g ∈ G, ∀ x y, r x y → r (eval g x) (eval g y) := by
        rintro g hgG x y ⟨p, hx, hy⟩
        obtain ⟨q, hq⟩ := hmem_perm g hgG
        refine ⟨q * p, ?_, ?_⟩
        · rw [mul_smul, ← hq x]
          exact Set.smul_mem_smul_set hx
        · rw [mul_smul, ← hq y]
          exact Set.smul_mem_smul_set hy
      rcases (isPrimitivePermGroup_iff.mp hprim).2 r (isGroupCongruence_iff.mpr ⟨hreqv, hrG⟩) with
        hdiag | huniv
      · left
        intro x hx y hy
        exact (hdiag x y).mp ⟨1, by rwa [one_smul], by rwa [one_smul]⟩
      · right
        ext x
        simp only [Set.mem_univ, iff_true]
        obtain ⟨p, hb₀p, hxp⟩ := huniv b₀ x
        have heq : p • B = (1 : permSubgroupOfSubmonoid hperm) • B :=
          (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mp hB) ⟨b₀, hb₀p, by rwa [one_smul]⟩
        rw [heq, one_smul] at hxp
        exact hxp
  · intro hpre
    refine isPrimitivePermGroup_iff.mpr ⟨hperm, fun r hr ↦ ?_⟩
    obtain ⟨hreqv, hrG⟩ := isGroupCongruence_iff.mp hr
    by_cases hdiag : ∀ s t : S, r s t ↔ s = t
    · exact Or.inl hdiag
    · right
      obtain ⟨s, t, hst, hrst⟩ := exists_ne_of_not_diag hreqv hdiag
      let B : Set S := { x : S | r s x }
      have hB_block : MulAction.IsBlock (permSubgroupOfSubmonoid hperm) B := by
        rw [MulAction.isBlock_iff_smul_eq_of_mem]
        intro p a haB hpaB
        have hpa : r s ((p : Equiv.Perm S) a) := hpaB
        have hpa' : r ((p : Equiv.Perm S) s) ((p : Equiv.Perm S) a) := by
          simpa only [eval_ofFun] using hrG _ (hmem_sub p) s a haB
        have hps : r s ((p : Equiv.Perm S) s) := hreqv.trans hpa (hreqv.symm hpa')
        ext y
        simp only [Set.mem_smul_set, B, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hpx : r ((p : Equiv.Perm S) s) ((p : Equiv.Perm S) x) := by
            simpa only [eval_ofFun] using hrG _ (hmem_sub p) s x hx
          exact hreqv.trans hps hpx
        · intro hy
          refine ⟨(p⁻¹ : permSubgroupOfSubmonoid hperm) • y, ?_, smul_inv_smul p y⟩
          have h1 : r (((p⁻¹ : permSubgroupOfSubmonoid hperm) : Equiv.Perm S)
                ((p : Equiv.Perm S) s))
              (((p⁻¹ : permSubgroupOfSubmonoid hperm) : Equiv.Perm S) y) := by
            simpa only [eval_ofFun] using
              hrG _ (hmem_sub p⁻¹) _ _ (hreqv.trans (hreqv.symm hps) hy)
          have hcancel : (((p⁻¹ : permSubgroupOfSubmonoid hperm) : Equiv.Perm S)
              ((p : Equiv.Perm S) s)) = s := by
            change ((p : Equiv.Perm S)⁻¹) ((p : Equiv.Perm S) s) = s
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          rw [hcancel] at h1
          exact h1
      rcases MulAction.IsBlock.subsingleton_or_eq_univ hB_block with hsub | huniv
      · exact absurd (hsub (hreqv.refl s) hrst) hst
      · intro u v
        have hu : u ∈ B := by rw [huniv]; trivial
        have hv : v ∈ B := by rw [huniv]; trivial
        exact hreqv.trans (hreqv.symm hu) hv

/-- Theorem 13: for a one-point automaton `A = (S, {f} ∪ Y)` on `n > 2` states whose permutation
group `G = ⟨Y⟩` is primitive, its singular relation `π_A` is strongly connected and
`rt(A) ≤ 2(n - 1)(n - 2) + 1`. -/
theorem onePoint_primitive_stronglyConnected_and_resetThreshold_le {S : Type u} [Finite S]
    (hcard : 2 < Nat.card S) {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hop : IsOnePointAutomaton A f Y)
    (hprim : IsPrimitivePermGroup (Submonoid.closure Y)) :
    IsStronglyConnected (singularRel (isOnePointAutomaton_iff.mp hop).1 Y) ∧
      resetThreshold A ≤ 2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 := by
  obtain ⟨hf, hY, _⟩ := isOnePointAutomaton_iff.mp hop
  have htrans : IsTransitive (Submonoid.closure Y) :=
    isTransitive_of_isPrimitivePermGroup hcard hprim
  have hco_ne : (coimageSet f).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ← corank_eq_ncard_coimageSet]
    have hsing := isSingular_iff_corank_ne_zero.mp (isOnePointSingular_iff.mp hf).1
    omega
  obtain ⟨e, he_co⟩ := hco_ne
  have hed : e ≠ duplicateState hf := by
    intro heq
    rw [heq, coimageSet_eq_compl_imageSet, Set.mem_compl_iff] at he_co
    exact he_co (duplicateState_mem_imageSet hf)
  have horb_sc : IsStronglyConnected (orbital (Submonoid.closure Y) e (duplicateState hf)) :=
    (isPrimitivePermGroup_iff_orbital_stronglyConnected
      (isPermSubmonoid_closure hY) htrans).mp hprim e (duplicateState hf) hed
  have hsc : IsStronglyConnected (singularRel hf Y) := by
    refine isStronglyConnected_mono ?_ horb_sc
    intro u v huv
    obtain ⟨g, hgG, rfl, rfl⟩ := orbital_iff.mp huv
    exact (singularRel_iff hf).mpr ⟨e, he_co, g, hgG, rfl, rfl⟩
  exact ⟨hsc, resetThreshold_le_of_isOnePoint_transitive_stronglyConnected hop htrans hsc⟩

/-- Corollary 14: a weakly singular automaton `A = (S, {f} ∪ Y)` on `n > 2` states with a primitive
permutation group `G = ⟨Y⟩` is completely reachable and satisfies
`rt(A) ≤ 2(n - 1)(n - 2) + 1`. -/
theorem weaklySingular_primitive_completelyReachable_and_resetThreshold_le {S : Type u} [Finite S]
    (hcard : 2 < Nat.card S) {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hws : IsWeaklySingularAutomaton A f Y)
    (hprim : IsPrimitivePermGroup (Submonoid.closure Y)) :
    IsCompletelyReachable A ∧
      resetThreshold A ≤ 2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 := by
  have hop := hws.toIsOnePointAutomaton
  obtain ⟨hsc, hrt⟩ := onePoint_primitive_stronglyConnected_and_resetThreshold_le hcard hop hprim
  exact ⟨isCompletelyReachable_of_isWeaklySingular hws hsc, hrt⟩

end PrimitiveGroups

section TransformationMonoids

/-- The maximal rank `sr(M) = max { rk(f) : f ∈ M \ Aut_n(S) }` of singular transformations in a
monoid `M` on `S` (Section 7). -/
noncomputable def maxSingularRank {S : Type u} (M : Submonoid (Transform S)) : ℕ :=
  sSup { r : ℕ | ∃ f ∈ M, IsSingular f ∧ rank f = r }

theorem rank_le_maxSingularRank {S : Type u} [Finite S] {M : Submonoid (Transform S)}
    {f : Transform S} (hfM : f ∈ M) (hfsing : IsSingular f) :
    rank f ≤ maxSingularRank M := by
  apply le_csSup
  · refine ⟨Nat.card S, ?_⟩
    rintro r ⟨g, _, _, rfl⟩
    exact rank_le_card g
  · exact ⟨f, hfM, hfsing, rfl⟩

theorem maxSingularRank_le {S : Type u} {M : Submonoid (Transform S)} {k : ℕ}
    (hk : ∀ f ∈ M, IsSingular f → rank f ≤ k) :
    maxSingularRank M ≤ k := by
  by_cases hne : ({ r : ℕ | ∃ f ∈ M, IsSingular f ∧ rank f = r }).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨f, hfM, hfsing, rfl⟩
    exact hk f hfM hfsing
  · rw [maxSingularRank, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

/-- Splitting a list of generators whose product is singular at its first singular element. -/
private theorem exists_first_singular_split {S : Type u} {X : Set (Transform S)}
    {w : List (Transform S)} (hw : ∀ x ∈ w, x ∈ X) (hsing : IsSingular w.prod) :
    ∃ (p f₁ q : Transform S), IsPermutation p ∧ f₁ ∈ X ∧ IsSingular f₁ ∧
      w.prod = p * f₁ * q := by
  induction w with
  | nil => exact absurd isPermutation_one (isSingular_iff.mp hsing)
  | cons a t ih =>
    have haX : a ∈ X := hw a (List.mem_cons_self ..)
    have htX : ∀ x ∈ t, x ∈ X := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    by_cases ha_perm : IsPermutation a
    · have ht_sing : IsSingular t.prod := by
        rw [isSingular_iff]
        intro ht_perm
        exact (isSingular_iff.mp hsing)
          (by rw [List.prod_cons]; exact isPermutation_mul ha_perm ht_perm)
      obtain ⟨p, f₁, q, hp, hf₁X, hf₁_sing, hprod⟩ := ih htX ht_sing
      refine ⟨a * p, f₁, q, isPermutation_mul ha_perm hp, hf₁X, hf₁_sing, ?_⟩
      rw [List.prod_cons, hprod, ← mul_assoc, ← mul_assoc]
    · exact ⟨1, a, t.prod, isPermutation_one, haX, isSingular_iff.mpr ha_perm, by
        rw [List.prod_cons, one_mul]⟩

/-- Lemma 15: if a transformation monoid `M` on finite `S` contains a one-point singular of
maximal singular rank `sr(M)`, then every generating set `X` of `M` contains a one-point singular
of rank `sr(M)`. -/
theorem exists_onePointSingular_mem_of_closure_eq {S : Type u} [Finite S]
    {M : Submonoid (Transform S)} {X : Set (Transform S)} (hX : Submonoid.closure X = M)
    (hM : ∃ f ∈ M, IsOnePointSingular f ∧ rank f = maxSingularRank M) :
    ∃ f₁ ∈ X, IsOnePointSingular f₁ ∧ rank f₁ = maxSingularRank M := by
  obtain ⟨f, hfM, hf_op, hf_rank⟩ := hM
  rw [← hX] at hfM
  obtain ⟨w, hwX, hprod⟩ := mem_closure_iff_exists_list.mp hfM
  have hw_sing : IsSingular w.prod := hprod.symm ▸ (isOnePointSingular_iff.mp hf_op).1
  obtain ⟨p, f₁, q, hp_perm, hf₁X, hf₁_sing, hsplit⟩ := exists_first_singular_split hwX hw_sing
  have hf_eq : f = p * f₁ * q := hprod.symm.trans hsplit
  have hf₁M : f₁ ∈ M := by
    rw [← hX]
    exact Submonoid.subset_closure hf₁X
  have him_pf₁ : imageSet (p * f₁) = imageSet f₁ := by
    rw [imageSet_mul, isPermutation_iff_imageSet_eq_univ.mp hp_perm]
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, mem_imageSet_iff]
  have hrank_le₁ : rank f ≤ rank f₁ := by
    rw [hf_eq]
    calc
      rank (p * f₁ * q) ≤ rank (p * f₁) := rank_mul_le_left (p * f₁) q
      _ = rank f₁ := by rw [rank_eq_ncard_imageSet, him_pf₁, rank_eq_ncard_imageSet]
  have hrank_le₂ : rank f₁ ≤ rank f := by
    rw [hf_rank]
    exact rank_le_maxSingularRank hf₁M hf₁_sing
  have hrank_eq : rank f₁ = maxSingularRank M := by omega
  have hq_injOn : Set.InjOn (eval q) (imageSet f₁) := by
    apply Set.injOn_of_ncard_image_eq _ (Set.toFinite _)
    have him_eq : eval q '' imageSet f₁ = imageSet f := by
      rw [hf_eq, imageSet_mul, him_pf₁]
    rw [him_eq, ← rank_eq_ncard_imageSet, ← rank_eq_ncard_imageSet]
    omega
  have hd_im : duplicateState hf_op ∈ eval q '' imageSet f₁ := by
    have him_eq : eval q '' imageSet f₁ = imageSet f := by
      rw [hf_eq, imageSet_mul, him_pf₁]
    rw [him_eq]
    exact duplicateState_mem_imageSet hf_op
  obtain ⟨d₁, hd₁_im, hqd₁⟩ := hd_im
  refine ⟨f₁, hf₁X, isOnePointSingular_iff.mpr ⟨hf₁_sing, d₁, ?_⟩, hrank_eq⟩
  intro u v huv hne
  set s := eval (permInv hp_perm) u
  set t := eval (permInv hp_perm) v
  have hst : s ≠ t := by
    intro h
    apply hne
    have := congrArg (eval p) h
    simpa only [s, t, eval_eval_permInv] using this
  have hfs_ft : eval f s = eval f t := by
    rw [hf_eq, eval_mul, eval_mul, eval_mul, eval_mul, eval_eval_permInv, eval_eval_permInv, huv]
  have hfs_d : eval f s = duplicateState hf_op := eval_eq_duplicateState hf_op hfs_ft hst
  have hqu : eval q (eval f₁ u) = eval q d₁ := by
    rw [hqd₁, ← hfs_d, hf_eq, eval_mul, eval_mul, eval_eval_permInv]
  exact hq_injOn (mem_imageSet_iff.mpr ⟨u, rfl⟩) hd₁_im hqu

/-- Every permutation in `⟨X⟩` on finite `S` lies in `⟨{ g ∈ X | IsPermutation g }⟩`. -/
private theorem mem_closure_perm_of_isPermutation {S : Type u} [Finite S]
    {X : Set (Transform S)} {g : Transform S} (hgX : g ∈ Submonoid.closure X)
    (hg_perm : IsPermutation g) :
    g ∈ Submonoid.closure { x ∈ X | IsPermutation x } := by
  obtain ⟨w, hwX, rfl⟩ := mem_closure_iff_exists_list.mp hgX
  clear hgX
  refine mem_closure_iff_exists_list.mpr ⟨w, ?_, rfl⟩
  induction w with
  | nil => intro _ h; exact False.elim (List.not_mem_nil h)
  | cons a t ih =>
    rw [List.prod_cons] at hg_perm
    have ha_perm : IsPermutation a := isPermutation_of_isPermutation_mul_left hg_perm
    have ht_perm : IsPermutation t.prod := isPermutation_of_isPermutation_mul_right hg_perm
    have ht_mem := ih (fun x hx ↦ hwX x (List.mem_cons_of_mem a hx)) ht_perm
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hwX x (List.mem_cons_self ..), ha_perm⟩
    · exact ht_mem x hx

/-- Theorem 16: if a transformation monoid `M` on `n > 2` states contains a one-point singular of
maximal singular rank `sr(M)` and a primitive permutation group `G ≤ M`, then `M` is synchronizing
and satisfies `rt(M) ≤ 2(n - 1)(n - 2) + 1`. -/
theorem monoidResetThreshold_le_of_onePoint_and_primitive {S : Type u} [Finite S]
    (hcard : 2 < Nat.card S) {M : Submonoid (Transform S)}
    (hone : ∃ f ∈ M, IsOnePointSingular f ∧ rank f = maxSingularRank M)
    (hprim : ∃ G : Submonoid (Transform S), G ≤ M ∧ IsPrimitivePermGroup G) :
    IsSynchronizing M ∧
      monoidResetThreshold M ≤ 2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 := by
  obtain ⟨G, hGM, hGprim⟩ := hprim
  have hgen_bound : ∀ X : Set (Transform S), Submonoid.closure X = M →
      IsSynchronizing M ∧ resetThreshold ⟨X⟩ ≤ 2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 := by
    intro X hX
    set Y : Set (Transform S) := { g ∈ X | IsPermutation g }
    have hYperm : ∀ g ∈ Y, IsPermutation g := fun _ hg ↦ hg.2
    have hGY : G ≤ Submonoid.closure Y := by
      intro g hgG
      have hgX : g ∈ Submonoid.closure X := hX.symm ▸ hGM hgG
      have hg_perm : IsPermutation g :=
        (isPermSubmonoid_iff.mp (isPrimitivePermGroup_iff.mp hGprim).1) g hgG
      exact mem_closure_perm_of_isPermutation hgX hg_perm
    have hYprim : IsPrimitivePermGroup (Submonoid.closure Y) :=
      isPrimitivePermGroup_of_le hGY (isPermSubmonoid_closure hYperm) hGprim
    obtain ⟨f, hfX, hf_op, _⟩ := exists_onePointSingular_mem_of_closure_eq hX hone
    set B : MonoidalAutomaton S := ⟨insert f Y⟩
    have hB_op : IsOnePointAutomaton B f Y := isOnePointAutomaton_iff.mpr ⟨hf_op, hYperm, rfl⟩
    obtain ⟨hsc, hrtB⟩ :=
      onePoint_primitive_stronglyConnected_and_resetThreshold_le hcard hB_op hYprim
    have hB_dir : B.IsDirectable := isDirectable_of_isStronglyConnected_singularRel hB_op hsc
    have : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
    have hB_sync : B.IsSynchronizing :=
      MonoidalAutomaton.isSynchronizing_iff.mpr
        ((isDirectable_iff_isSynchronizing_and_isTransitive B.transitionMonoid).mp
          (MonoidalAutomaton.isDirectable_iff.mp hB_dir)).1
    have hsub : insert f Y ⊆ X := by
      intro x hx
      rcases hx with rfl | hxY
      · exact hfX
      · exact hxY.1
    have hM_sync : IsSynchronizing M := by
      obtain ⟨c, hcB, hc_const⟩ :=
        isSynchronizing_iff.mp (MonoidalAutomaton.isSynchronizing_iff.mp hB_sync)
      exact isSynchronizing_iff.mpr ⟨c, hX ▸ Submonoid.closure_mono hsub hcB, hc_const⟩
    have hrtX : resetThreshold ⟨X⟩ ≤ resetThreshold B := resetThreshold_anti hsub hB_sync
    exact ⟨hM_sync, hrtX.trans hrtB⟩
  have hsync : IsSynchronizing M :=
    (hgen_bound (M : Set (Transform S)) (Submonoid.closure_eq M)).1
  exact ⟨hsync, monoidResetThreshold_le fun X hX ↦ (hgen_bound X hX).2⟩

/-- Corollary (Section 7): for `|S| = n > 2`, the full transformation monoid `End_n(S)` satisfies
`rt(End_n(S)) ≤ 2(n - 1)(n - 2) + 1`. -/
theorem monoidResetThreshold_top_le {S : Type u} [Finite S] (hcard : 2 < Nat.card S) :
    monoidResetThreshold (⊤ : Submonoid (Transform S)) ≤
      2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 := by
  classical
  let G : Submonoid (Transform S) :=
    { carrier := { g : Transform S | IsPermutation g }
      mul_mem' := fun ha hb ↦ isPermutation_mul ha hb
      one_mem' := isPermutation_one }
  have hGperm : IsPermSubmonoid G := isPermSubmonoid_iff.mpr fun _ hg ↦ hg
  have hGprim : IsPrimitivePermGroup G := by
    refine isPrimitivePermGroup_iff.mpr ⟨hGperm, fun r hr ↦ ?_⟩
    obtain ⟨hreqv, hrG⟩ := isGroupCongruence_iff.mp hr
    by_cases hdiag : ∀ s t : S, r s t ↔ s = t
    · exact Or.inl hdiag
    · right
      obtain ⟨s, t, hst, hrst⟩ := exists_ne_of_not_diag hreqv hdiag
      intro u v
      by_cases huv : u = v
      · subst huv
        exact hreqv.refl u
      · have hpair_map : ∃ g ∈ G, eval g s = u ∧ eval g t = v := by
          let p₁ : Equiv.Perm S := Equiv.swap s u
          have hp₁_t : p₁ t ≠ u := by
            intro h
            have h' := congrArg p₁.symm h
            simp only [Equiv.symm_apply_apply] at h'
            have hsu : p₁.symm u = s := by
              simp only [p₁, Equiv.symm_swap, Equiv.swap_apply_right]
            exact hst (h'.trans hsu).symm
          let p₂ : Equiv.Perm S := Equiv.swap (p₁ t) v
          let p : Equiv.Perm S := p₂ * p₁
          have hp_perm : IsPermutation (ofFun (p : S → S)) := by
            rw [isPermutation_iff]
            have heq : eval (ofFun (p : S → S)) = (p : S → S) := funext fun x ↦ eval_ofFun _ x
            rw [heq]
            exact p.bijective
          refine ⟨ofFun (p : S → S), hp_perm, ?_, ?_⟩
          · rw [eval_ofFun]
            change p₂ (p₁ s) = u
            have hp₁s : p₁ s = u := Equiv.swap_apply_left s u
            rw [hp₁s]
            exact Equiv.swap_apply_of_ne_of_ne hp₁_t.symm huv
          · rw [eval_ofFun]
            change p₂ (p₁ t) = v
            exact Equiv.swap_apply_left (p₁ t) v
        obtain ⟨g, hgG, hgs, hgt⟩ := hpair_map
        rw [← hgs, ← hgt]
        exact hrG g hgG s t hrst
  have : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨a⟩ := ‹Nonempty S›
  have hne_compl : (Set.univ \ ({a} : Set S)).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have h := Set.ncard_sdiff_singleton_add_one (Set.mem_univ a) (Set.toFinite _)
    rw [Set.ncard_univ] at h
    omega
  obtain ⟨b, hb⟩ := hne_compl
  have hba : b ≠ a := hb.2
  let f : Transform S := ofFun (fun x ↦ if x = b then a else x)
  have hf_im : imageSet f = Set.univ \ {b} := by
    ext y
    simp only [mem_imageSet_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      f, eval_ofFun]
    constructor
    · rintro ⟨x, rfl⟩
      split_ifs with hxb
      · exact Ne.symm hba
      · exact hxb
    · intro hyb
      exact ⟨y, by simp only [hyb, ↓reduceIte]⟩
  have hf_coim : coimageSet f = {b} := by
    rw [coimageSet_eq_compl_imageSet, hf_im]
    ext y
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      not_not]
  have hf_simple : IsSimpleSingular f := by
    rw [isSimpleSingular_iff, corank_eq_ncard_coimageSet, hf_coim, Set.ncard_singleton]
  have hf_op : IsOnePointSingular f := isOnePointSingular_of_isSimpleSingular hf_simple
  have hf_rank : rank f = Nat.card S - 1 := by
    have hrc := rank_add_corank f
    rw [isSimpleSingular_iff.mp hf_simple] at hrc
    omega
  have hsr_eq : maxSingularRank (⊤ : Submonoid (Transform S)) = Nat.card S - 1 := by
    apply le_antisymm
    · refine maxSingularRank_le fun g _ hgsing ↦ ?_
      have hlt := isSingular_iff_rank_lt_card.mp hgsing
      omega
    · rw [← hf_rank]
      exact rank_le_maxSingularRank trivial (isOnePointSingular_iff.mp hf_op).1
  exact (monoidResetThreshold_le_of_onePoint_and_primitive hcard
    ⟨f, trivial, hf_op, hf_rank.trans hsr_eq.symm⟩ ⟨G, le_top, hGprim⟩).2

end TransformationMonoids

end Papers.arxiv_2309_08321
