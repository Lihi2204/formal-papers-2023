module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schröder, "Small Representations of
   Permutation Groups by Embedding the Domain in an Ordered Set", arXiv:2308.10394,
   https://arxiv.org/abs/2308.10394v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10394.Fence
public import Papers.arxiv_2308_10394.BlockPartition
public import Papers.arxiv_2308_10394.PosetConstruction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cardinality Formula for `U_{G ⋊ ℬ}` (Proposition `size`)

Formalizes Proposition `size` of Bernd Schröder, *Small Representations of Permutation Groups by
Embedding the Domain in an Ordered Set* (`arXiv:2308.10394v3`): the cardinality of
`restrictedSet G B` (`|G|_B| = m_B * |G ↺ B|`), the general orbit-cut cardinality formula for
`RepElem G ℬ.toPartitions` (both for the canonical `ℬ.orbitCut` and any `Fin ℓ`-indexed orbit cut,
as well as the trivial block system `trivialBlockSystem`), the rational and real formulas when `G`
acts transitively on blocks, and the upper bound when `G` acts transitively on `Fin n`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_10394

open scoped Pointwise

section RestrictedSetCardinality

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}

private theorem range_eq_smul_of_mem_restrictedSet {B : Set (Fin n)} {μ : B → Fin n}
    {θ : Equiv.Perm (Fin n)} (h : ∀ x : B, μ x = θ x.1) :
    Set.range μ = θ • B := by
  ext y
  rw [Set.mem_range, Set.mem_smul_set]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, ?_⟩⟩
  · simpa [Equiv.Perm.smul_def, h x] using hx
  · simpa [Equiv.Perm.smul_def, h ⟨x, hx⟩] using hy

/-- Each range fiber `{ μ ∈ G|_B : range μ = C }` for `C ∈ G · B` has cardinality `|G ↺ B|`. -/
theorem card_restrictedSet_fiber_eq {B C : Set (Fin n)} (hC : C ∈ MulAction.orbit G B) :
    Nat.card { μ : ↥(restrictedSet G B) // Set.range μ.1 = C } =
      Nat.card (blockInducedGroup G B) := by
  obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp hC
  have hτ_smul : τ.1 • B = C := hτ
  let toFun : { μ : ↥(restrictedSet G B) // Set.range μ.1 = C } → blockInducedGroup G B :=
    fun ⟨μ, hμ⟩ ↦
      let hmem := mem_restrictedSet_iff.mp μ.2
      let θ := hmem.choose
      have hθ : θ ∈ G := hmem.choose_spec.1
      have hθeq : ∀ x : B, μ.1 x = θ x.1 := hmem.choose_spec.2
      have hstab : (τ.1⁻¹ * θ) • B = B := by
        rw [mul_smul, ← range_eq_smul_of_mem_restrictedSet hθeq, hμ, ← hτ_smul, inv_smul_smul]
      ⟨blockStabilizerHom G B ⟨⟨τ.1⁻¹ * θ, G.mul_mem (G.inv_mem τ.2) hθ⟩, hstab⟩,
        mem_blockInducedGroup_iff.mpr
          ⟨τ.1⁻¹ * θ, G.mul_mem (G.inv_mem τ.2) hθ, hstab,
            fun x ↦ blockStabilizerHom_apply G B _ x⟩⟩
  let invFun : blockInducedGroup G B → { μ : ↥(restrictedSet G B) // Set.range μ.1 = C } :=
    fun π ↦
      let hmem := mem_blockInducedGroup_iff.mp π.2
      let σ := hmem.choose
      have hσ : σ ∈ G := hmem.choose_spec.1
      have hstab : σ • B = B := hmem.choose_spec.2.1
      have hσeq : ∀ x : B, (π.1 x : Fin n) = σ x.1 := hmem.choose_spec.2.2
      have hμeq : ∀ x : B, τ.1 (π.1 x : Fin n) = (τ.1 * σ) x.1 := by
        intro x; simp [hσeq x]
      ⟨⟨fun x : B ↦ τ.1 (π.1 x : Fin n),
          mem_restrictedSet_iff.mpr ⟨τ.1 * σ, G.mul_mem τ.2 hσ, hμeq⟩⟩,
        by rw [range_eq_smul_of_mem_restrictedSet hμeq, mul_smul, hstab, hτ_smul]⟩
  refine Nat.card_congr
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨μ, hμ⟩ ↦ by
        refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
        dsimp only [toFun, invFun]
        have hθeq := (mem_restrictedSet_iff.mp μ.2).choose_spec.2 x
        simp only [blockStabilizerHom_apply, Equiv.Perm.mul_apply]
        rw [← hθeq]
        exact τ.1.apply_symm_apply (μ.1 x)
      right_inv := fun π ↦ by
        refine Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_)
        dsimp only [toFun, invFun]
        have hθeq := (mem_restrictedSet_iff.mp (invFun π).1.2).choose_spec.2 x
        simp only [blockStabilizerHom_apply, Equiv.Perm.mul_apply]
        rw [← hθeq]
        dsimp only [invFun]
        exact τ.1.symm_apply_apply (π.1 x : Fin n) }

/-- The restricted permutation set satisfies `|G|_B| = |G · B| * |G ↺ B|`. -/
theorem card_restrictedSet_eq (B : Set (Fin n)) :
    Nat.card (restrictedSet G B) =
      blockOrbitSize G B * Nat.card (blockInducedGroup G B) := by
  let e : ↥(restrictedSet G B) ≃
      Σ C : ↥(MulAction.orbit G B), { μ : ↥(restrictedSet G B) // Set.range μ.1 = C.1 } :=
    { toFun := fun μ ↦ ⟨⟨Set.range μ.1, restrictedSet_range_mem_orbit μ.2⟩, ⟨μ, rfl⟩⟩
      invFun := fun ⟨_, ⟨μ, _⟩⟩ ↦ μ
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, h⟩⟩ ↦ by cases h; rfl }
  let _ : Fintype ↥(MulAction.orbit G B) := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [fun C : ↥(MulAction.orbit G B) ↦ card_restrictedSet_fiber_eq C.2]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← blockOrbitSize_eq]

end RestrictedSetCardinality

section GeneralCardinality

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}

/-- Decomposition of `|RepElem G ℬ.toPartitions|` into `|G| + 3n` plus the restricted-fiber
sum over all blocks of `ℬ`. -/
theorem repElem_card_eq_add_sigma (ℬ : InvariantBlockSystem G) :
    Nat.card (RepElem G ℬ.toPartitions) =
      Nat.card G + 3 * n +
        Nat.card (Σ B : ↥ℬ.blocks, ↥(restrictedSet G B.1) × ↥B.1) := by
  have hS :
      Nat.card (Σ B : ↥ℬ.toPartitions.1, ↥(restrictedSet G B.1) × ↥B.1) =
        Nat.card (Σ B : ↥ℬ.blocks, ↥(restrictedSet G B.1) × ↥B.1) := by
    rw [InvariantBlockSystem.coe_toPartitions]
  rw [Nat.card_congr (repElemEquivSum G ℬ.toPartitions), Nat.card_sum, Nat.card_sum,
    Nat.card_sum, card_fence n, Nat.card_fin n, hS]
  omega

/-- For any family of blocks `cut : ι → ↥ℬ.blocks` whose `G`-orbits are pairwise disjoint and
cover `ℬ.blocks`, the restricted-fiber sum equals `∑ i, |cut i| * m_i^2 * |G ↺ cut i|`. -/
theorem card_restrict_sigma_eq_sum_orbit {ℬ : InvariantBlockSystem G}
    {ι : Type*} [Fintype ι] (cut : ι → ↥ℬ.blocks)
    (hdisj : Pairwise fun i j ↦
      Disjoint (MulAction.orbit G (cut i : Set (Fin n)))
        (MulAction.orbit G (cut j : Set (Fin n))))
    (hcov : (⋃ i : ι, MulAction.orbit G (cut i : Set (Fin n))) = ℬ.blocks) :
    Nat.card (Σ B : ↥ℬ.blocks, ↥(restrictedSet G B.1) × ↥B.1) =
      ∑ i : ι, Nat.card (cut i : Set (Fin n)) *
        (blockOrbitSize G (cut i : Set (Fin n))) ^ 2 *
        Nat.card (blockInducedGroup G (cut i : Set (Fin n))) := by
  have hmem : ∀ B : ↥ℬ.blocks, ∃ i : ι, B.1 ∈ MulAction.orbit G (cut i : Set (Fin n)) := by
    intro B
    have hB : B.1 ∈ ⋃ i : ι, MulAction.orbit G (cut i : Set (Fin n)) := by
      rw [hcov]; exact B.2
    exact Set.mem_iUnion.mp hB
  have hmk :
      ∀ {i₁ i₂ : ι} (h : i₁ = i₂)
        (B₁ : ↥(MulAction.orbit G (cut i₁ : Set (Fin n))))
        (B₂ : ↥(MulAction.orbit G (cut i₂ : Set (Fin n))))
        (hB : B₁.1 = B₂.1) (p : ↥(restrictedSet G B₁.1) × ↥B₁.1),
        (⟨i₁, B₁, p⟩ :
          Σ i : ι, Σ B : ↥(MulAction.orbit G (cut i : Set (Fin n))),
            ↥(restrictedSet G B.1) × ↥B.1) =
          ⟨i₂, B₂, hB ▸ p⟩ := by
    rintro i₁ _ rfl B₁ B₂ hB p
    have : B₁ = B₂ := Subtype.ext hB
    subst this; rfl
  let eSig :
      (Σ B : ↥ℬ.blocks, ↥(restrictedSet G B.1) × ↥B.1) ≃
        Σ i : ι,
          Σ B : ↥(MulAction.orbit G (cut i : Set (Fin n))),
            ↥(restrictedSet G B.1) × ↥B.1 :=
    { toFun := fun ⟨B, p⟩ ↦ ⟨(hmem B).choose, ⟨⟨B.1, (hmem B).choose_spec⟩, p⟩⟩
      invFun := fun ⟨i, B, p⟩ ↦ ⟨⟨B.1, ℬ.orbit_subset (cut i).2 B.2⟩, p⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨i, B, p⟩ ↦ by
        dsimp only
        have hi' :
            B.1 ∈ MulAction.orbit G
              (cut (hmem ⟨B.1, ℬ.orbit_subset (cut i).2 B.2⟩).choose : Set (Fin n)) :=
          (hmem _).choose_spec
        have heq : (hmem ⟨B.1, ℬ.orbit_subset (cut i).2 B.2⟩).choose = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hi' B.2
        exact hmk heq ⟨B.1, hi'⟩ B rfl p }
  rw [Nat.card_congr eSig, Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ : Fintype ↥(MulAction.orbit G (cut i : Set (Fin n))) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hterm :
      ∀ B : ↥(MulAction.orbit G (cut i : Set (Fin n))),
        Nat.card (↥(restrictedSet G B.1) × ↥B.1) =
          blockOrbitSize G (cut i : Set (Fin n)) *
            Nat.card (blockInducedGroup G (cut i : Set (Fin n))) *
            Nat.card (cut i : Set (Fin n)) := by
    intro B
    rw [Nat.card_prod, card_restrictedSet_eq B.1,
      blockOrbitSize_eq_of_mem_orbit B.2,
      card_blockInducedGroup_eq_of_mem_orbit B.2,
      card_eq_of_mem_orbit B.2]
  simp_rw [hterm]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← blockOrbitSize_eq]
  ring

/-- General orbit-cut cardinality formula for an `InvariantBlockSystem G` indexed by `ι`. -/
theorem repElem_card_eq_sum_orbit (ℬ : InvariantBlockSystem G)
    {ι : Type*} [Fintype ι] (cut : ι → ↥ℬ.blocks)
    (hdisj : Pairwise fun i j ↦
      Disjoint (MulAction.orbit G (cut i : Set (Fin n)))
        (MulAction.orbit G (cut j : Set (Fin n))))
    (hcov : (⋃ i : ι, MulAction.orbit G (cut i : Set (Fin n))) = ℬ.blocks) :
    Nat.card (RepElem G ℬ.toPartitions) =
      Nat.card G + 3 * n +
        ∑ i : ι, Nat.card (cut i : Set (Fin n)) *
          (blockOrbitSize G (cut i : Set (Fin n))) ^ 2 *
          Nat.card (blockInducedGroup G (cut i : Set (Fin n))) := by
  rw [repElem_card_eq_add_sigma, card_restrict_sigma_eq_sum_orbit cut hdisj hcov]

private theorem mem_orbit_smul {z x : Fin n} (g : G) (hx : x ∈ MulAction.orbit G z) :
    g • x ∈ MulAction.orbit G z := by
  obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hx
  exact MulAction.mem_orbit_iff.mpr ⟨g * k, mul_smul g k z⟩

private theorem orbit_disjoint_of_subset_orbitPartition {ℬ : BlockPartition G}
    {O₁ O₂ : OrbitPartition G} {B₁ B₂ : ↥ℬ.blocks} (hne : O₁ ≠ O₂)
    (h₁ : (B₁ : Set (Fin n)) ⊆ (O₁ : Set (Fin n)))
    (h₂ : (B₂ : Set (Fin n)) ⊆ (O₂ : Set (Fin n))) :
    Disjoint (MulAction.orbit G (B₁ : Set (Fin n))) (MulAction.orbit G (B₂ : Set (Fin n))) := by
  rw [Set.disjoint_left]
  rintro B ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
  obtain ⟨x, hx⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem B₁.2
  have hxO₁ : g₁ • x ∈ (O₁ : Set (Fin n)) := by
    obtain ⟨z₁, hz₁⟩ := (mem_orbitPartition_iff G).mp O₁.2
    rw [← hz₁]
    exact mem_orbit_smul g₁ (hz₁.symm ▸ h₁ hx)
  have hxB : g₁ • x ∈ B := by rw [← hg₁]; exact Set.smul_mem_smul_set hx
  have hxB₂ : (g₂⁻¹ * g₁) • x ∈ (B₂ : Set (Fin n)) := by
    rw [mul_smul]
    exact Set.mem_smul_set_iff_inv_smul_mem.mp (by rw [← hg₂] at hxB; exact hxB)
  have hxO₂ : g₁ • x ∈ (O₂ : Set (Fin n)) := by
    obtain ⟨z₂, hz₂⟩ := (mem_orbitPartition_iff G).mp O₂.2
    rw [← hz₂]
    have hg := mem_orbit_smul g₂ (hz₂.symm ▸ h₂ hxB₂ : (g₂⁻¹ * g₁) • x ∈ MulAction.orbit G z₂)
    rwa [← mul_smul, mul_inv_cancel_left] at hg
  have hOeq : (O₁ : Set (Fin n)) = (O₂ : Set (Fin n)) :=
    Setoid.eq_of_mem_eqv_class (isPartition_orbitPartition G).2 O₁.2 hxO₁ O₂.2 hxO₂
  exact hne (Subtype.ext hOeq)

private theorem iUnion_orbit_eq_blocks_of_surjective {ℬ : BlockPartition G}
    {ι : Type*} (orb : ι → OrbitPartition G) (hsurj : Function.Surjective orb)
    (cut : ι → ↥ℬ.blocks)
    (hsub : ∀ j : ι, (cut j : Set (Fin n)) ⊆ (orb j : Set (Fin n))) :
    (⋃ j : ι, MulAction.orbit G (cut j : Set (Fin n))) = ℬ.blocks := by
  ext B
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩; exact ℬ.toInvariantBlockSystem.orbit_subset (cut j).2 hj
  · intro hB
    obtain ⟨x, hx⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem hB
    let O : OrbitPartition G := ⟨MulAction.orbit G x, (mem_orbitPartition_iff G).mpr ⟨x, rfl⟩⟩
    obtain ⟨j, hj⟩ := hsurj O
    obtain ⟨y, hy⟩ := ℬ.toInvariantBlockSystem.nonempty_of_mem (cut j).2
    have hyO : y ∈ (O : Set (Fin n)) := by rw [← hj]; exact hsub j hy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hyO
    have heq : g • B = (cut j : Set (Fin n)) :=
      ℬ.toInvariantBlockSystem.eq_of_mem (ℬ.smul_mem g hB)
        (hg ▸ Set.smul_mem_smul_set hx) (cut j).2 hy
    exact ⟨j, MulAction.mem_orbit_iff.mpr ⟨g⁻¹, by rw [← heq, inv_smul_smul]⟩⟩

/-- Proposition `size` (general formula) using the canonical orbit cut `ℬ.orbitCut`. -/
theorem repElem_card_eq_orbitCut (ℬ : BlockPartition G) [Fintype (OrbitPartition G)] :
    Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) =
      Nat.card G + 3 * n +
        ∑ O : OrbitPartition G,
          Nat.card (ℬ.orbitCut O : Set (Fin n)) *
            (blockOrbitSize G (ℬ.orbitCut O : Set (Fin n))) ^ 2 *
            Nat.card (blockInducedGroup G (ℬ.orbitCut O : Set (Fin n))) :=
  repElem_card_eq_sum_orbit ℬ.toInvariantBlockSystem ℬ.orbitCut
    (fun _ _ hne ↦ orbit_disjoint_of_subset_orbitPartition hne (ℬ.orbitCut_subset _)
      (ℬ.orbitCut_subset _))
    (ℬ.blocks_eq_iUnion_orbit_orbitCut).symm

/-- Proposition `size` (general formula) for an explicit `Fin ℓ`-indexed orbit cut
`{B_1, ..., B_ℓ}` matching the orbits `{O_1, ..., O_ℓ}` of `G` on `Fin n`. -/
theorem repElem_card_eq_fin_orbitCut (ℬ : BlockPartition G) {ℓ : ℕ}
    (orb : Fin ℓ → OrbitPartition G) (horb : Function.Bijective orb)
    (cut : Fin ℓ → ↥ℬ.blocks)
    (hsub : ∀ j : Fin ℓ, (cut j : Set (Fin n)) ⊆ (orb j : Set (Fin n))) :
    Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) =
      Nat.card G + 3 * n +
        ∑ j : Fin ℓ,
          Nat.card (cut j : Set (Fin n)) *
            (blockOrbitSize G (cut j : Set (Fin n))) ^ 2 *
            Nat.card (blockInducedGroup G (cut j : Set (Fin n))) :=
  repElem_card_eq_sum_orbit ℬ.toInvariantBlockSystem cut
    (fun _ _ hne ↦ orbit_disjoint_of_subset_orbitPartition (fun h ↦ hne (horb.injective h))
      (hsub _) (hsub _))
    (iUnion_orbit_eq_blocks_of_surjective orb horb.surjective cut hsub)

/-- Cardinality of the representation poset for the trivial block system `{Set.univ}`:
`|U_{G ⋊ {univ}}| = (n + 1) * |G| + 3 * n`. -/
theorem repElem_card_trivial (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    Nat.card (RepElem G (trivialBlockSystem hn G).toPartitions) =
      (n + 1) * Nat.card G + 3 * n := by
  rw [repElem_card_eq_add_sigma]
  let B₀ : ↥(trivialBlockSystem hn G).blocks :=
    ⟨Set.univ, by rw [trivialBlockSystem_blocks]; exact Set.mem_singleton _⟩
  have huniv : ∀ B : ↥(trivialBlockSystem hn G).blocks, B.1 = Set.univ := fun ⟨_, hB⟩ ↦ by
    rw [trivialBlockSystem_blocks] at hB; exact hB
  let eSig :
      (Σ B : ↥(trivialBlockSystem hn G).blocks, ↥(restrictedSet G B.1) × ↥B.1) ≃
        ↥(restrictedSet G Set.univ) × ↥(Set.univ : Set (Fin n)) :=
    { toFun := fun ⟨B, μ, j⟩ ↦ ⟨(huniv B) ▸ μ, (huniv B) ▸ j⟩
      invFun := fun ⟨μ, j⟩ ↦ ⟨B₀, μ, j⟩
      left_inv := fun ⟨⟨B, hB⟩, μ, j⟩ ↦ by cases huniv ⟨B, hB⟩; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr eSig, Nat.card_prod, ← Nat.card_congr (trivialRestrictEquiv G),
    Nat.card_congr (Equiv.Set.univ (Fin n)), Nat.card_fin]
  ring

end GeneralCardinality

section TransitiveBlockCardinality

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}

private theorem card_subgroup_pos {α : Type*} [Group α] [Finite α] (H : Subgroup α) :
    0 < Nat.card H :=
  Nat.card_pos

/-- Exact natural-number cardinality formula when `G` acts transitively on the blocks of `ℬ`. -/
theorem repElem_card_of_isTransitiveOnBlocks_nat (hn : 0 < n) (ℬ : BlockPartition G)
    (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem) (B₁ : ↥ℬ.blocks) :
    Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) =
      Nat.card G + 3 * n +
        Nat.card ↥ℬ.blocks * n * Nat.card (blockInducedGroup G B₁.1) := by
  let _ : Fintype (OrbitPartition G) := Fintype.ofFinite _
  rw [repElem_card_eq_orbitCut ℬ]
  have horb : ∀ O : OrbitPartition G, (ℬ.orbitCut O : Set (Fin n)) ∈ MulAction.orbit G B₁.1 := by
    intro O
    rw [orbit_eq_blocks_of_isTransitiveOnBlocks htrans B₁.2]
    exact (ℬ.orbitCut O).2
  have hterm :
      ∀ O : OrbitPartition G,
        Nat.card (ℬ.orbitCut O : Set (Fin n)) *
            (blockOrbitSize G (ℬ.orbitCut O : Set (Fin n))) ^ 2 *
            Nat.card (blockInducedGroup G (ℬ.orbitCut O : Set (Fin n))) =
          Nat.card B₁.1 * (blockOrbitSize G B₁.1) ^ 2 *
            Nat.card (blockInducedGroup G B₁.1) := by
    intro O
    rw [card_eq_of_mem_orbit (horb O), blockOrbitSize_eq_of_mem_orbit (horb O),
      card_blockInducedGroup_eq_of_mem_orbit (horb O)]
  simp_rw [hterm]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_orbitPartition_eq_one hn ℬ htrans, one_mul,
    blockOrbitSize_eq_card_blocks htrans B₁.2]
  have hmul : Nat.card B₁.1 * Nat.card ↥ℬ.blocks = n :=
    card_block_mul_card_blocks_eq ℬ htrans B₁.2
  calc
    Nat.card G + 3 * n +
        Nat.card B₁.1 * (Nat.card ↥ℬ.blocks) ^ 2 * Nat.card (blockInducedGroup G B₁.1)
      = Nat.card G + 3 * n +
          Nat.card ↥ℬ.blocks * (Nat.card B₁.1 * Nat.card ↥ℬ.blocks) *
            Nat.card (blockInducedGroup G B₁.1) := by ring
    _ = Nat.card G + 3 * n +
          Nat.card ↥ℬ.blocks * n * Nat.card (blockInducedGroup G B₁.1) := by rw [hmul]

/-- Proposition `size` (transitive action on `ℬ`) over `ℚ`:
`|U_{G ⋊ ℬ}| = |G| * (1 + 3n / |G| + (|G ↺ B₁| / |N|) * (|ℬ| * n / |G ↺ ℬ|))`. -/
theorem repElem_card_of_isTransitiveOnBlocks (hn : 0 < n) (ℬ : BlockPartition G)
    (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem) (B₁ : ↥ℬ.blocks) :
    (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℚ) =
      (Nat.card G : ℚ) *
        (1 + (3 * (n : ℚ)) / (Nat.card G : ℚ) +
          ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
            (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) *
            (((Nat.card ↥ℬ.blocks : ℚ) * (n : ℚ)) /
              (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ))) := by
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr (card_subgroup_pos G)
  have hNpos : (0 : ℚ) < Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) :=
    Nat.cast_pos.mpr (card_subgroup_pos _)
  have hIpos : (0 : ℚ) < Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) :=
    Nat.cast_pos.mpr (card_subgroup_pos _)
  have hcardG :
      (Nat.card G : ℚ) =
        (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ) *
          (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ) := by
    exact_mod_cast
      card_eq_card_partitionKernel_mul_card_partitionInducedGroup G ℬ.toInvariantBlockSystem
  rw [repElem_card_of_isTransitiveOnBlocks_nat hn ℬ htrans B₁]
  push_cast
  field_simp [hGpos.ne', hNpos.ne', hIpos.ne']
  rw [hcardG]
  ring

/-- Proposition `size` (transitive action on `ℬ`) over `ℝ`. -/
theorem repElem_card_of_isTransitiveOnBlocks_real (hn : 0 < n) (ℬ : BlockPartition G)
    (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem) (B₁ : ↥ℬ.blocks) :
    (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℝ) =
      (Nat.card G : ℝ) *
        (1 + (3 * (n : ℝ)) / (Nat.card G : ℝ) +
          ((Nat.card (blockInducedGroup G B₁.1) : ℝ) /
            (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℝ)) *
            (((Nat.card ↥ℬ.blocks : ℝ) * (n : ℝ)) /
              (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℝ))) := by
  have hq := repElem_card_of_isTransitiveOnBlocks hn ℬ htrans B₁
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_ofNat] using congrArg ((↑) : ℚ → ℝ) hq

end TransitiveBlockCardinality

section TransitiveDomainBound

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}

/-- Proposition `size` (transitive `G` upper bound) over `ℚ`:
`|U_{G ⋊ ℬ}| ≤ |G| * (1 + (|G ↺ B₁| / |N|) * (n + 3))`. -/
theorem repElem_card_le_of_isPretransitive (hn : 0 < n) (ℬ : BlockPartition G)
    [MulAction.IsPretransitive G (Fin n)] (B₁ : ↥ℬ.blocks) :
    (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℚ) ≤
      (Nat.card G : ℚ) *
        (1 + ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
            (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) * ((n : ℚ) + 3)) := by
  have htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem :=
    (isTransitiveOnBlocks_iff_isPretransitive ℬ).mpr ‹_›
  rw [repElem_card_of_isTransitiveOnBlocks hn ℬ htrans B₁]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr (card_subgroup_pos G)
  have hNpos : (0 : ℚ) < Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) :=
    Nat.cast_pos.mpr (card_subgroup_pos _)
  have hIpos : (0 : ℚ) < Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) :=
    Nat.cast_pos.mpr (card_subgroup_pos _)
  have hBI : Nat.card ↥ℬ.blocks ≤ Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) :=
    card_blocks_le_card_partitionInducedGroup ℬ.toInvariantBlockSystem htrans
  have hBK : Nat.card B₁.1 ≤ Nat.card (blockInducedGroup G B₁.1) :=
    card_block_le_card_blockInducedGroup ℬ htrans B₁.2
  have hmul : Nat.card B₁.1 * Nat.card ↥ℬ.blocks = n :=
    card_block_mul_card_blocks_eq ℬ htrans B₁.2
  have hcardG :
      Nat.card G =
        Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) *
          Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) :=
    card_eq_card_partitionKernel_mul_card_partitionInducedGroup G ℬ.toInvariantBlockSystem
  have hnat1 :
      n * Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) ≤
        Nat.card (blockInducedGroup G B₁.1) * Nat.card G := by
    calc
      n * Nat.card (partitionKernel G ℬ.toInvariantBlockSystem)
        = (Nat.card B₁.1 * Nat.card ↥ℬ.blocks) *
            Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) := by rw [hmul]
      _ ≤ (Nat.card (blockInducedGroup G B₁.1) *
              Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem)) *
            Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) := by
          gcongr
      _ = Nat.card (blockInducedGroup G B₁.1) * Nat.card G := by rw [hcardG]; ring
  have hterm1 :
      (3 * (n : ℚ)) / (Nat.card G : ℚ) ≤
        ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
          (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) * 3 := by
    have hq1 :
        (n : ℚ) * (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ) ≤
          (Nat.card (blockInducedGroup G B₁.1) : ℚ) * (Nat.card G : ℚ) := by
      exact_mod_cast hnat1
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hGpos hNpos]
    linarith
  have hterm2 :
      ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
          (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) *
          (((Nat.card ↥ℬ.blocks : ℚ) * (n : ℚ)) /
            (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ)) ≤
        ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
          (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) * (n : ℚ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hIpos]
    have hBIq :
        (Nat.card ↥ℬ.blocks : ℚ) ≤
          (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ) := by
      exact_mod_cast hBI
    rw [mul_comm (n : ℚ)]
    exact mul_le_mul_of_nonneg_right hBIq (Nat.cast_nonneg n)
  linarith

/-- Proposition `size` (transitive `G` upper bound) over `ℝ`. -/
theorem repElem_card_le_of_isPretransitive_real (hn : 0 < n) (ℬ : BlockPartition G)
    [MulAction.IsPretransitive G (Fin n)] (B₁ : ↥ℬ.blocks) :
    (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℝ) ≤
      (Nat.card G : ℝ) *
        (1 + ((Nat.card (blockInducedGroup G B₁.1) : ℝ) /
            (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℝ)) * ((n : ℝ) + 3)) := by
  have hq := repElem_card_le_of_isPretransitive hn ℬ B₁
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq

end TransitiveDomainBound

end Papers.arxiv_2308_10394
