module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113v2 (submitted 2023-03-07, revised 2023-12-12), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Cycle Decomposition and Canonical Minimum-Element Cycle Ordering

This module formalizes the disjoint cycle finset representation of finite permutations, the
orbit-count bridge to `TauCeti.orbitCount`, subset-stabilizing cycle enumeration in terms of
unsigned Stirling numbers of the first kind, and the canonical ordering of cycles by increasing
minimum element used in Section 2 of Daniel McGinnis, *Ehrhart positivity for a certain class of
panhandle matroids* (`arXiv:2303.04113`).

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.permCycleOfElem`,
  `Papers.arxiv_2303_04113.Combinatorics.permCycles`,
  `Papers.arxiv_2303_04113.Combinatorics.card_permCycles_eq_orbitCount`,
  `Papers.arxiv_2303_04113.Combinatorics.card_filter_permCycles_subset_eq`:
  cycle finsets, orbit-count bridge, and subset-stabilizing cycle enumeration.
- `Papers.arxiv_2303_04113.Combinatorics.permCycleMins`,
  `Papers.arxiv_2303_04113.Combinatorics.permCycleMinOrderEmb`,
  `Papers.arxiv_2303_04113.Combinatorics.permSortedCycle`,
  `Papers.arxiv_2303_04113.Combinatorics.permSortedCycleEquiv`:
  canonical minimum-element cycle ordering on `Fin n`.

## Source correspondence

In `main.tex` (Section 2, lines 184–203 and 245):

- Cycle notation $C(\sigma)$ and minimum-element ordering: `Combinatorics.permCycleOfElem`,
  `Combinatorics.permCycles`, `Combinatorics.permCycleMins`,
  `Combinatorics.permCycleMinOrderEmb`, `Combinatorics.permSortedCycle`.
- Subset-partitioning cycle count
  $\genfrac{[}{]}{0pt}{}{i}{i-j}\genfrac{[}{]}{0pt}{}{n-i}{m+1-i+j}$:
  `Combinatorics.card_filter_permCycles_subset_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Equiv (Perm)
open Equiv.Perm
open scoped Finset

namespace Combinatorics

section GeneralCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cycle (orbit) of `x : α` under `σ : Equiv.Perm α`, as the finset `{y | σ.SameCycle x y}`. -/
def permCycleOfElem (σ : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (σ.SameCycle x)

/-- Unfolded filter definition of `Combinatorics.permCycleOfElem`. -/
theorem permCycleOfElem_def (σ : Equiv.Perm α) (x : α) :
    permCycleOfElem σ x = Finset.univ.filter (σ.SameCycle x) := rfl

@[simp, grind =]
theorem mem_permCycleOfElem_iff (σ : Equiv.Perm α) {x y : α} :
    y ∈ permCycleOfElem σ x ↔ σ.SameCycle x y := by simp [permCycleOfElem_def]

/-- Every element belongs to its own cycle `permCycleOfElem σ x`. -/
theorem self_mem_permCycleOfElem (σ : Equiv.Perm α) (x : α) : x ∈ permCycleOfElem σ x :=
  (mem_permCycleOfElem_iff σ).mpr (SameCycle.refl σ x)

/-- Every cycle `permCycleOfElem σ x` is nonempty. -/
theorem permCycleOfElem_nonempty (σ : Equiv.Perm α) (x : α) : (permCycleOfElem σ x).Nonempty :=
  ⟨x, self_mem_permCycleOfElem σ x⟩

/-- Two elements generate the same cycle finset iff they lie in the same cycle of `σ`. -/
theorem permCycleOfElem_eq_iff (σ : Equiv.Perm α) {x y : α} :
    permCycleOfElem σ x = permCycleOfElem σ y ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ (mem_permCycleOfElem_iff σ).mp (h ▸ self_mem_permCycleOfElem σ y), fun hxy ↦ ?_⟩
  ext z; simp only [mem_permCycleOfElem_iff]
  exact ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩

@[simp, grind =]
theorem permCycleOfElem_apply_self (σ : Equiv.Perm α) (x : α) :
    permCycleOfElem σ (σ x) = permCycleOfElem σ x :=
  (permCycleOfElem_eq_iff σ).mpr ⟨-1, by simp⟩

/-- Membership in `permCycleOfElem σ x` is invariant under `σ`. -/
theorem apply_mem_permCycleOfElem_iff (σ : Equiv.Perm α) {x y : α} :
    σ y ∈ permCycleOfElem σ x ↔ y ∈ permCycleOfElem σ x := by
  simp [mem_permCycleOfElem_iff, sameCycle_apply_right]

/-- The finset $C(\sigma)$ of all disjoint cycles (including fixed-point `1`-cycles) of
`σ : Equiv.Perm α`. -/
def permCycles (σ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (permCycleOfElem σ)

/-- Unfolded image definition of `Combinatorics.permCycles`. -/
theorem permCycles_def (σ : Equiv.Perm α) :
    permCycles σ = Finset.univ.image (permCycleOfElem σ) := rfl

@[simp, grind =]
theorem mem_permCycles_iff (σ : Equiv.Perm α) {c : Finset α} :
    c ∈ permCycles σ ↔ ∃ x : α, permCycleOfElem σ x = c := by simp [permCycles_def]

/-- The cycle generated by `x` belongs to `permCycles σ`. -/
theorem permCycleOfElem_mem_permCycles (σ : Equiv.Perm α) (x : α) :
    permCycleOfElem σ x ∈ permCycles σ :=
  (mem_permCycles_iff σ).mpr ⟨x, rfl⟩

/-- Every cycle in `permCycles σ` is nonempty. -/
theorem nonempty_of_mem_permCycles {σ : Equiv.Perm α} {c : Finset α} (hc : c ∈ permCycles σ) :
    c.Nonempty := by
  obtain ⟨x, rfl⟩ := (mem_permCycles_iff σ).mp hc; exact permCycleOfElem_nonempty σ x

/-- If `c ∈ permCycles σ` and `x ∈ c`, then `c = permCycleOfElem σ x`. -/
theorem eq_permCycleOfElem_of_mem {σ : Equiv.Perm α} {c : Finset α} (hc : c ∈ permCycles σ)
    {x : α} (hx : x ∈ c) : c = permCycleOfElem σ x := by
  obtain ⟨y, rfl⟩ := (mem_permCycles_iff σ).mp hc
  exact (permCycleOfElem_eq_iff σ).mpr ((mem_permCycleOfElem_iff σ).mp hx)

/-- Distinct cycles in `permCycles σ` are pairwise disjoint. -/
theorem disjoint_of_mem_permCycles {σ : Equiv.Perm α} {c₁ c₂ : Finset α}
    (hc₁ : c₁ ∈ permCycles σ) (hc₂ : c₂ ∈ permCycles σ) (hne : c₁ ≠ c₂) : Disjoint c₁ c₂ :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((eq_permCycleOfElem_of_mem hc₁ hx₁).trans (eq_permCycleOfElem_of_mem hc₂ hx₂).symm)

/-- The disjoint union of `permCycles σ` is `Finset.univ`. -/
@[simp]
theorem biUnion_permCycles (σ : Equiv.Perm α) : (permCycles σ).biUnion id = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨permCycleOfElem σ x, permCycleOfElem_mem_permCycles σ x, self_mem_permCycleOfElem σ x⟩

/-- The cardinalities of the cycles in `permCycles σ` sum to `Fintype.card α`. -/
@[simp]
theorem sum_card_permCycles (σ : Equiv.Perm α) : ∑ c ∈ permCycles σ, #c = Fintype.card α := by
  have hp : ((permCycles σ : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id :=
    fun _ hc₁ _ hc₂ hne ↦ disjoint_of_mem_permCycles hc₁ hc₂ hne
  have hcard := Finset.card_biUnion hp
  rw [biUnion_permCycles σ, Finset.card_univ] at hcard; exact hcard.symm

/-- The number of cycles `#(permCycles σ)` coincides with `TauCeti.orbitCount σ`. -/
@[simp, grind =]
theorem card_permCycles_eq_orbitCount (σ : Equiv.Perm α) :
    #(permCycles σ) = TauCeti.orbitCount σ := by
  rw [TauCeti.orbitCount_def]
  let e : Quotient (SameCycle.setoid σ) ≃ permCycles σ :=
    Equiv.ofBijective
      (Quotient.lift (fun x ↦ ⟨permCycleOfElem σ x, permCycleOfElem_mem_permCycles σ x⟩)
        fun x y hxy ↦ Subtype.ext ((permCycleOfElem_eq_iff σ).mpr hxy))
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦
          Quotient.sound ((permCycleOfElem_eq_iff σ).mp (congr_arg Subtype.val hxy))) h,
       fun ⟨c, hc⟩ ↦ by
         obtain ⟨x, rfl⟩ := (mem_permCycles_iff σ).mp hc; exact ⟨Quotient.mk _ x, rfl⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- On a nonempty finite type, every permutation has at least one cycle. -/
theorem permCycles_pos [Nonempty α] (σ : Equiv.Perm α) : 0 < #(permCycles σ) := by
  rw [card_permCycles_eq_orbitCount]; exact σ.orbitCount_pos

end GeneralCycles

section FinCycles

private lemma permCycleOfElem_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (σ : Perm α) (e : α ≃ β) (x : α) :
    permCycleOfElem (e.permCongr σ) (e x) = (permCycleOfElem σ x).map e.toEmbedding := by
  ext y; simp only [mem_permCycleOfElem_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun h ↦ ⟨e.symm y, (σ.sameCycle_permCongr e).mp (by simpa using h), e.apply_symm_apply y⟩,
    by rintro ⟨z, hxz, rfl⟩; exact (σ.sameCycle_permCongr e).mpr hxz⟩

private lemma sumCongr_zpow {α β : Type*} (σ₁ : Perm α) (σ₂ : Perm β) (k : ℤ) :
    (σ₁.sumCongr σ₂) ^ k = (σ₁ ^ k).sumCongr (σ₂ ^ k) :=
  (map_zpow (sumCongrHom α β) (σ₁, σ₂) k).symm

/-- Enumeration of permutations `σ : Equiv.Perm (Fin n)` whose cycles refine the partition
`A ⊔ Aᶜ`, having `s` cycles inside `A` and `t` cycles disjoint from `A`. -/
theorem card_filter_permCycles_subset_eq {n : ℕ} (A : Finset (Fin n)) (s t : ℕ) :
    #{σ : Equiv.Perm (Fin n) |
        (∀ c ∈ permCycles σ, c ⊆ A ∨ Disjoint c A) ∧
        #{c ∈ permCycles σ | c ⊆ A} = s ∧
        #{c ∈ permCycles σ | Disjoint c A} = t} =
      (#A).stirlingFirst s * (n - #A).stirlingFirst t := by
  let B : Finset (Fin n) := Aᶜ
  let eSum : A ⊕ B ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦
        if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := by rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> [simp [hx]; simp [Finset.mem_compl.mp hx]]
      right_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx] }
  let Φ : Perm A × Perm B → Perm (Fin n) := fun p ↦ eSum.permCongr (Perm.sumCongr p.1 p.2)
  have hΦ_inj : Function.Injective Φ := fun p q h ↦ by
    have hsum := (Equiv.permCongr eSum).injective h
    exact Prod.ext
      (Equiv.ext fun a ↦ Sum.inl.inj (congr_fun (congr_arg DFunLike.coe hsum) (Sum.inl a)))
      (Equiv.ext fun b ↦ Sum.inr.inj (congr_fun (congr_arg DFunLike.coe hsum) (Sum.inr b)))
  have hΦ_inl : ∀ (p : Perm A × Perm B) (a : A),
      permCycleOfElem (Φ p) a.1 = (permCycleOfElem p.1 a).map (Function.Embedding.subtype _) :=
    fun p a ↦ by
      have h1 : permCycleOfElem (Φ p) (eSum (Sum.inl a)) =
          (permCycleOfElem (p.1.sumCongr p.2) (Sum.inl a)).map eSum.toEmbedding :=
        permCycleOfElem_permCongr (p.1.sumCongr p.2) eSum (Sum.inl a)
      have h2 : permCycleOfElem (p.1.sumCongr p.2) (Sum.inl a) =
          (permCycleOfElem p.1 a).map Function.Embedding.inl := by
        ext (u | v) <;>
          simp only [mem_permCycleOfElem_iff, Finset.mem_map, Function.Embedding.inl_apply]
        · refine ⟨fun ⟨k, hk⟩ ↦ ⟨u, ⟨k, ?_⟩, rfl⟩, ?_⟩
          · rw [sumCongr_zpow, sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hk; exact hk
          · rintro ⟨_, ⟨k, rfl⟩, h⟩; cases Sum.inl.inj h
            exact ⟨k, by rw [sumCongr_zpow, sumCongr_apply]; rfl⟩
        · simp only [reduceCtorEq, and_false, exists_false, iff_false]
          rintro ⟨k, hk⟩; rw [sumCongr_zpow, sumCongr_apply, Sum.map_inl] at hk
          exact Sum.inl_ne_inr hk
      rw [show eSum (Sum.inl a) = a.1 from rfl, h2, Finset.map_map] at h1
      exact h1.trans (congr_arg (Finset.map · (permCycleOfElem p.1 a))
        (Function.Embedding.ext fun _ ↦ rfl))
  have hΦ_inr : ∀ (p : Perm A × Perm B) (b : B),
      permCycleOfElem (Φ p) b.1 = (permCycleOfElem p.2 b).map (Function.Embedding.subtype _) :=
    fun p b ↦ by
      have h1 : permCycleOfElem (Φ p) (eSum (Sum.inr b)) =
          (permCycleOfElem (p.1.sumCongr p.2) (Sum.inr b)).map eSum.toEmbedding :=
        permCycleOfElem_permCongr (p.1.sumCongr p.2) eSum (Sum.inr b)
      have h2 : permCycleOfElem (p.1.sumCongr p.2) (Sum.inr b) =
          (permCycleOfElem p.2 b).map Function.Embedding.inr := by
        ext (u | v) <;>
          simp only [mem_permCycleOfElem_iff, Finset.mem_map, Function.Embedding.inr_apply]
        · simp only [reduceCtorEq, and_false, exists_false, iff_false]
          rintro ⟨k, hk⟩; rw [sumCongr_zpow, sumCongr_apply, Sum.map_inr] at hk
          exact Sum.inr_ne_inl hk
        · refine ⟨fun ⟨k, hk⟩ ↦ ⟨v, ⟨k, ?_⟩, rfl⟩, ?_⟩
          · rw [sumCongr_zpow, sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hk; exact hk
          · rintro ⟨_, ⟨k, rfl⟩, h⟩; cases Sum.inr.inj h
            exact ⟨k, by rw [sumCongr_zpow, sumCongr_apply]; rfl⟩
      rw [show eSum (Sum.inr b) = b.1 from rfl, h2, Finset.map_map] at h1
      exact h1.trans (congr_arg (Finset.map · (permCycleOfElem p.2 b))
        (Function.Embedding.ext fun _ ↦ rfl))
  have hΦ_subA : ∀ p : Perm A × Perm B, ((permCycles (Φ p)).filter (· ⊆ A)) =
      (permCycles p.1).image (fun c ↦ c.map (Function.Embedding.subtype _)) := fun p ↦ by
    ext c; simp only [Finset.mem_filter, mem_permCycles_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, rfl⟩, hsub⟩
      by_cases hxA : x ∈ A
      · exact ⟨permCycleOfElem p.1 ⟨x, hxA⟩, ⟨⟨x, hxA⟩, rfl⟩, (hΦ_inl p ⟨x, hxA⟩).symm⟩
      · exact absurd (hsub (self_mem_permCycleOfElem (Φ p) x)) hxA
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨⟨a.1, hΦ_inl p a⟩, fun y hy ↦ ?_⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hy; exact u.2
  have hΦ_disjA : ∀ p : Perm A × Perm B, ((permCycles (Φ p)).filter fun c ↦ Disjoint c A) =
      (permCycles p.2).image (fun c ↦ c.map (Function.Embedding.subtype _)) := fun p ↦ by
    ext c; simp only [Finset.mem_filter, mem_permCycles_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, rfl⟩, hdisj⟩
      by_cases hxA : x ∈ A
      · exact absurd hxA (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem (Φ p) x))
      · let b : B := ⟨x, Finset.mem_compl.mpr hxA⟩
        exact ⟨permCycleOfElem p.2 b, ⟨b, rfl⟩, (hΦ_inr p b).symm⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨⟨b.1, hΦ_inr p b⟩, Finset.disjoint_left.mpr fun y hy hyA ↦ ?_⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hy; exact (Finset.mem_compl.mp v.2) hyA
  have hcard1 : ∀ p : Perm A × Perm B, #{c ∈ permCycles (Φ p) | c ⊆ A} = TauCeti.orbitCount p.1 :=
    fun p ↦ by
      rw [hΦ_subA p, Finset.card_image_of_injective _
        (fun c₁ c₂ h ↦ by ext a; simpa using congr_arg (a.1 ∈ ·) h),
        card_permCycles_eq_orbitCount]
  have hcard2 : ∀ p : Perm A × Perm B,
      #{c ∈ permCycles (Φ p) | Disjoint c A} = TauCeti.orbitCount p.2 := fun p ↦ by
    rw [hΦ_disjA p, Finset.card_image_of_injective _
      (fun c₁ c₂ h ↦ by ext b; simpa using congr_arg (b.1 ∈ ·) h),
      card_permCycles_eq_orbitCount]
  have hbij_card :
      #{σ : Perm (Fin n) |
          (∀ c ∈ permCycles σ, c ⊆ A ∨ Disjoint c A) ∧
          #{c ∈ permCycles σ | c ⊆ A} = s ∧
          #{c ∈ permCycles σ | Disjoint c A} = t} =
        #(({σ₁ : Perm A | TauCeti.orbitCount σ₁ = s} : Finset (Perm A)) ×ˢ
          ({σ₂ : Perm B | TauCeti.orbitCount σ₂ = t} : Finset (Perm B))) := by
    symm
    refine Finset.card_bij (fun p _ ↦ Φ p) ?_ (fun _ _ _ _ h ↦ hΦ_inj h) ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨fun c hc ↦ ?_, (hcard1 p).trans hp.1, (hcard2 p).trans hp.2⟩
      obtain ⟨x, rfl⟩ := (mem_permCycles_iff (Φ p)).mp hc
      by_cases hxA : x ∈ A
      · left; rw [hΦ_inl p ⟨x, hxA⟩]; intro y hy
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hy; exact u.2
      · right; rw [hΦ_inr p ⟨x, Finset.mem_compl.mpr hxA⟩, Finset.disjoint_left]
        intro y hy hyA; obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_compl.mp v.2) hyA
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hstabA : ∀ x : Fin n, σ x ∈ A ↔ x ∈ A := by
        have hfwd : ∀ x ∈ A, σ x ∈ A := fun x hx ↦ by
          rcases hσ.1 (permCycleOfElem σ x) (permCycleOfElem_mem_permCycles σ x) with hsub | hdisj
          · exact hsub ((apply_mem_permCycleOfElem_iff σ).mpr (self_mem_permCycleOfElem σ x))
          · exact absurd hx (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem σ x))
        have hbijA : Function.Bijective (fun x : A ↦ (⟨σ x.1, hfwd x.1 x.2⟩ : A)) :=
          Finite.injective_iff_bijective.mp fun _ _ h ↦
            Subtype.ext (σ.injective (congr_arg Subtype.val h))
        refine fun x ↦ ⟨fun hσx ↦ ?_, hfwd x⟩
        obtain ⟨a, ha⟩ := hbijA.2 ⟨σ x, hσx⟩
        exact σ.injective (congr_arg Subtype.val ha).symm ▸ a.2
      let σ₁ : Perm A := σ.subtypePerm hstabA
      let σ₂ : Perm B := σ.subtypePerm fun x ↦ by simp [B, hstabA]
      have hΦeq : Φ (σ₁, σ₂) = σ := by
        ext1 x
        change eSum ((Perm.sumCongr σ₁ σ₂) (eSum.symm x)) = σ x
        by_cases hxA : x ∈ A
        · have he : eSum.symm x = Sum.inl ⟨x, hxA⟩ := dite_eq_left hxA
          rw [he, sumCongr_apply, Sum.map_inl]; rfl
        · have he : eSum.symm x = Sum.inr ⟨x, Finset.mem_compl.mpr hxA⟩ := dite_eq_right hxA
          rw [he, sumCongr_apply, Sum.map_inr]; rfl
      refine ⟨(σ₁, σ₂), ?_, hΦeq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hcard1 (σ₁, σ₂), ← hcard2 (σ₁, σ₂), hΦeq]; exact ⟨hσ.2.1, hσ.2.2⟩
  rw [hbij_card, Finset.card_product, Equiv.Perm.card_filter_orbitCount_eq,
    Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_coe, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin]

/-- The finset of cycle minima of `σ : Equiv.Perm (Fin n)`: elements `x : Fin n` that are minimal
in their cycle `permCycleOfElem σ x`. -/
def permCycleMins {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ ∀ y ∈ permCycleOfElem σ x, x ≤ y

/-- Unfolded filter definition of `Combinatorics.permCycleMins`. -/
theorem permCycleMins_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permCycleMins σ = Finset.univ.filter fun x : Fin n ↦ ∀ y ∈ permCycleOfElem σ x, x ≤ y := rfl

@[simp, grind =]
theorem mem_permCycleMins_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n} :
    x ∈ permCycleMins σ ↔ ∀ y ∈ permCycleOfElem σ x, x ≤ y := by simp [permCycleMins_def]

/-- For every `c ∈ permCycles σ`, its minimum element belongs to `permCycleMins σ`. -/
theorem min'_mem_permCycleMins {n : ℕ} {σ : Equiv.Perm (Fin n)} {c : Finset (Fin n)}
    (hc : c ∈ permCycles σ) : c.min' (nonempty_of_mem_permCycles hc) ∈ permCycleMins σ := by
  rw [mem_permCycleMins_iff]; intro y hy
  have hceq := eq_permCycleOfElem_of_mem hc (Finset.min'_mem c (nonempty_of_mem_permCycles hc))
  exact Finset.min'_le c y (hceq.symm ▸ hy)

/-- Every cycle has a unique minimum, so `#(permCycleMins σ) = #(permCycles σ)`. -/
@[simp, grind =]
theorem card_permCycleMins {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    #(permCycleMins σ) = #(permCycles σ) :=
  Finset.card_bij (fun x _ ↦ permCycleOfElem σ x) (fun x _ ↦ permCycleOfElem_mem_permCycles σ x)
    (fun x₁ hx₁ x₂ hx₂ h ↦ le_antisymm
      ((mem_permCycleMins_iff σ |>.mp hx₁) x₂ (h ▸ self_mem_permCycleOfElem σ x₂))
      ((mem_permCycleMins_iff σ |>.mp hx₂) x₁ (h.symm ▸ self_mem_permCycleOfElem σ x₁)))
    (fun c hc ↦ ⟨c.min' (nonempty_of_mem_permCycles hc), min'_mem_permCycleMins hc,
      (eq_permCycleOfElem_of_mem hc (Finset.min'_mem c (nonempty_of_mem_permCycles hc))).symm⟩)

/-- When `0 < n`, `0 : Fin n` (`1` in `1`-indexed `[n]`) is always a cycle minimum. -/
theorem zero_mem_permCycleMins {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    (⟨0, hn⟩ : Fin n) ∈ permCycleMins σ :=
  (mem_permCycleMins_iff σ).mpr fun y _ ↦ Fin.le_def.mpr (Nat.zero_le y.1)

/-- Strict order embedding listing the cycle minima of `σ : Equiv.Perm (Fin n)` in increasing
order. -/
def permCycleMinOrderEmb {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin #(permCycles σ) ↪o Fin n :=
  (permCycleMins σ).orderEmbOfFin (card_permCycleMins σ)

/-- Unfolded definition of `Combinatorics.permCycleMinOrderEmb`. -/
theorem permCycleMinOrderEmb_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permCycleMinOrderEmb σ = (permCycleMins σ).orderEmbOfFin (card_permCycleMins σ) := rfl

/-- The `0`-th cycle minimum of `σ` on `Fin n` (`0 < n`) is `0 : Fin n`. -/
@[simp]
theorem permCycleMinOrderEmb_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    (h : 0 < #(permCycles σ)) : permCycleMinOrderEmb σ ⟨0, h⟩ = ⟨0, hn⟩ := by
  rw [permCycleMinOrderEmb_def, Finset.orderEmbOfFin_zero (card_permCycleMins σ) h]
  exact le_antisymm (Finset.min'_le _ _ (zero_mem_permCycleMins σ hn))
    (Fin.le_def.mpr (Nat.zero_le _))

/-- The `i`-th cycle of `σ : Equiv.Perm (Fin n)` when cycles are ordered by increasing minimum
element. -/
def permSortedCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin #(permCycles σ)) : Finset (Fin n) :=
  permCycleOfElem σ (permCycleMinOrderEmb σ i)

/-- Unfolded definition of `Combinatorics.permSortedCycle`. -/
theorem permSortedCycle_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin #(permCycles σ)) :
    permSortedCycle σ i = permCycleOfElem σ (permCycleMinOrderEmb σ i) := rfl

/-- The `i`-th sorted cycle belongs to `permCycles σ`. -/
theorem permSortedCycle_mem_permCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin #(permCycles σ)) :
    permSortedCycle σ i ∈ permCycles σ :=
  permCycleOfElem_mem_permCycles σ _

/-- The minimum element of `permSortedCycle σ i` is `permCycleMinOrderEmb σ i`. -/
@[simp]
theorem min'_permSortedCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin #(permCycles σ)) :
    (permSortedCycle σ i).min' (nonempty_of_mem_permCycles (permSortedCycle_mem_permCycles σ i)) =
      permCycleMinOrderEmb σ i := by
  have hmem : permCycleMinOrderEmb σ i ∈ permCycleMins σ :=
    Finset.orderEmbOfFin_mem (permCycleMins σ) (card_permCycleMins σ) i
  exact le_antisymm (Finset.min'_le _ _ (self_mem_permCycleOfElem σ _))
    (Finset.le_min' _ _ _ fun y hy ↦ ((mem_permCycleMins_iff σ).mp hmem) y hy)

/-- `permSortedCycle σ` is injective. -/
theorem permSortedCycle_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permSortedCycle σ) := by
  intro i j h
  have hmin := congr_arg
    (fun c : Finset (Fin n) ↦ if hc : c.Nonempty then (c.min' hc : ℕ) else 0) h
  simp only [nonempty_of_mem_permCycles (permSortedCycle_mem_permCycles σ _), ↓reduceDIte,
    min'_permSortedCycle] at hmin
  exact (permCycleMinOrderEmb σ).injective (Fin.ext hmin)

/-- Computable bijection `Fin #(permCycles σ) ≃ permCycles σ` induced by `permSortedCycle`. -/
def permSortedCycleEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin #(permCycles σ) ≃ permCycles σ :=
  ((permCycleMins σ).orderIsoOfFin (card_permCycleMins σ)).toEquiv.trans
    { toFun := fun x ↦ ⟨permCycleOfElem σ x.1, permCycleOfElem_mem_permCycles σ x.1⟩
      invFun := fun c ↦ ⟨c.1.min' (nonempty_of_mem_permCycles c.2), min'_mem_permCycleMins c.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| le_antisymm
        (Finset.min'_le (s := permCycleOfElem σ x) (x := x) (H2 := self_mem_permCycleOfElem σ x))
        (Finset.le_min' (permCycleOfElem σ x) (permCycleOfElem_nonempty σ x) x
          fun y hy ↦ ((mem_permCycleMins_iff σ).mp hx) y hy)
      right_inv := fun ⟨c, hc⟩ ↦
        Subtype.ext (eq_permCycleOfElem_of_mem hc
          (Finset.min'_mem c (nonempty_of_mem_permCycles hc))).symm }

@[simp]
theorem permSortedCycleEquiv_apply_coe {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin #(permCycles σ)) :
    (permSortedCycleEquiv σ i : Finset (Fin n)) = permSortedCycle σ i := by
  dsimp only [permSortedCycleEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, permSortedCycle_def,
    permCycleMinOrderEmb_def]
  rfl

/-- When `0 < n`, `permSortedCycle σ 0` is the cycle `permCycleOfElem σ 0` containing
`0 : Fin n`. -/
@[simp]
theorem permSortedCycle_zero_eq_permCycleOfElem_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    (h : 0 < #(permCycles σ)) : permSortedCycle σ ⟨0, h⟩ = permCycleOfElem σ ⟨0, hn⟩ := by
  rw [permSortedCycle_def, permCycleMinOrderEmb_zero σ hn h]

end FinCycles

end Combinatorics

end Papers.arxiv_2303_04113
