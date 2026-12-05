module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schröder, "Small Representations of
   Permutation Groups by Embedding the Domain in an Ordered Set", arXiv:2308.10394,
   https://arxiv.org/abs/2308.10394v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10394.Fence
public import Papers.arxiv_2308_10394.BlockPartition
public import Papers.arxiv_2308_10394.PosetConstruction
public import Papers.arxiv_2308_10394.AutomorphismGroup
public import Papers.arxiv_2308_10394.Cardinality
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Discussion: Compactness, Asymptotics, and Trivial Partitions

Formalizes Section 3 (`Discussion`, `main.tex:1221-1377`) of Bernd Schröder, *Small
Representations of Permutation Groups by Embedding the Domain in an Ordered Set*
(`arXiv:2308.10394v1`):

1. Compactness corollaries showing `|U_{G ⋊ ℬ}| < 2|G|` under mild bounds on Proposition `size`.
2. An explicit counterexample (`S₃` acting regularly on itself with a `2`-element block) to the
   unqualified prose inequality `|G ↺ B₁| / |N| ≤ 1` (`main.tex:1243`).
3. The asymptotic family `asympGroup hk H` (`G_k`) of imprimitive groups on `Fin (k * k)`
   satisfying `1 ≤ |U_{G_k ⋊ ℬ_k}| / |G_k| ≤ 1 + k / k^k * (k^2 + 3) → 1` as `k → ∞`, together
   with the `|N| ≥ k^4` refinement.
4. Summary of the trivial block system representation (`|U_{G ⋊ {univ}}| = (n + 1)|G| + 3n > 3|G|`
   with automorphism group `G`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_10394

open scoped Pointwise

section Compactness

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}

/-- Compactness criterion (`main.tex:1258-1280`): for a transitive block action `G ↺ ℬ`, if
`3n / |G| + (|G ↺ B₁| / |N|) * (|ℬ| * n / |G ↺ ℬ|) < 1`, then `|U_{G ⋊ ℬ}| < 2|G|`. -/
theorem card_lt_two_mul_of_sum_lt_one (hn : 0 < n) (ℬ : BlockPartition G)
    (htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem) (B₁ : ↥ℬ.blocks)
    (hlt :
      (3 * (n : ℚ)) / (Nat.card G : ℚ) +
        ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
          (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) *
          (((Nat.card ↥ℬ.blocks : ℚ) * (n : ℚ)) /
            (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ)) < 1) :
    Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) < 2 * Nat.card G := by
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hq :
      (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℚ) < 2 * Nat.card G := by
    rw [repElem_card_of_isTransitiveOnBlocks hn ℬ htrans B₁]
    nlinarith
  exact_mod_cast hq

/-- Compactness criterion (`main.tex:1281-1293`): for transitive `G` on `Fin n`, if
`(|G ↺ B₁| / |N|) * (n + 3) < 1`, then `|U_{G ⋊ ℬ}| < 2|G|`. -/
theorem card_lt_two_mul_of_isPretransitive (hn : 0 < n) (ℬ : BlockPartition G)
    [MulAction.IsPretransitive G (Fin n)] (B₁ : ↥ℬ.blocks)
    (hlt :
      ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
        (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) * ((n : ℚ) + 3) < 1) :
    Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) < 2 * Nat.card G := by
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hle := repElem_card_le_of_isPretransitive hn ℬ B₁
  have hq :
      (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℚ) < 2 * Nat.card G := by
    nlinarith
  exact_mod_cast hq

end Compactness

section KernelCounterexample

private noncomputable def s3EquivFin6 : Equiv.Perm (Fin 3) ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)

private noncomputable def s3RegHom : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 6) where
  toFun g := s3EquivFin6.permCongr (Equiv.mulLeft g)
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' _ _ := Equiv.ext fun _ ↦ by simp

private theorem s3RegHom_apply (g x : Equiv.Perm (Fin 3)) :
    s3RegHom g (s3EquivFin6 x) = s3EquivFin6 (g * x) := by
  change s3EquivFin6.permCongr (Equiv.mulLeft g) (s3EquivFin6 x) = _
  simp

private noncomputable def s3RegGroup : Subgroup (Equiv.Perm (Fin 6)) := s3RegHom.range

private def s3K : Set (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}

private noncomputable def s3RegBlock : Set (Fin 6) := s3EquivFin6 '' s3K

private theorem s3K_mem_iff {g : Equiv.Perm (Fin 3)} :
    g ∈ s3K ↔ g = 1 ∨ g = Equiv.swap 0 1 := by rfl

private theorem s3RegBlock_mem_iff {x : Equiv.Perm (Fin 3)} :
    s3EquivFin6 x ∈ s3RegBlock ↔ x = 1 ∨ x = Equiv.swap 0 1 := by
  simp only [s3RegBlock, Set.mem_image, s3EquivFin6.apply_eq_iff_eq, exists_eq_right, s3K_mem_iff]

private theorem s3RegHom_smul_block_mem_iff {g x : Equiv.Perm (Fin 3)} :
    s3EquivFin6 x ∈ s3RegHom g • s3RegBlock ↔ x = g * 1 ∨ x = g * Equiv.swap 0 1 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, ← map_inv, s3RegHom_apply,
    s3RegBlock_mem_iff]
  exact ⟨Or.imp eq_mul_of_inv_mul_eq eq_mul_of_inv_mul_eq,
    Or.imp inv_mul_eq_of_eq_mul inv_mul_eq_of_eq_mul⟩

private theorem s3RegHom_smul_block_eq_self {g : Equiv.Perm (Fin 3)} (hg : g ∈ s3K) :
    s3RegHom g • s3RegBlock = s3RegBlock := by
  ext y
  obtain ⟨x, rfl⟩ := s3EquivFin6.surjective y
  rw [s3RegHom_smul_block_mem_iff, s3RegBlock_mem_iff]
  rcases s3K_mem_iff.mp hg with rfl | rfl
  · simp
  · simp [mul_one, Equiv.swap_mul_self, or_comm]

private theorem s3RegGroup_isPretransitive : MulAction.IsPretransitive s3RegGroup (Fin 6) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := s3EquivFin6.surjective a
  obtain ⟨y, rfl⟩ := s3EquivFin6.surjective b
  refine ⟨⟨s3RegHom (y * x⁻¹), ⟨y * x⁻¹, rfl⟩⟩, ?_⟩
  change s3RegHom (y * x⁻¹) (s3EquivFin6 x) = s3EquivFin6 y
  rw [s3RegHom_apply, inv_mul_cancel_right]

private theorem s3RegBlock_isBlock : MulAction.IsBlock s3RegGroup s3RegBlock := by
  rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
  rintro ⟨σ, g, rfl⟩ ⟨y, hy1, hy2⟩
  obtain ⟨x, rfl⟩ := s3EquivFin6.surjective y
  rw [show (⟨s3RegHom g, ⟨g, rfl⟩⟩ : s3RegGroup) • s3RegBlock = s3RegHom g • s3RegBlock from rfl,
    s3RegHom_smul_block_mem_iff] at hy1
  rw [s3RegBlock_mem_iff] at hy2
  have hgK : g ∈ s3K := by
    rcases hy1 with rfl | rfl <;> rcases hy2 with h | h
    · rw [mul_one] at h; exact s3K_mem_iff.mpr (Or.inl h)
    · rw [mul_one] at h; exact s3K_mem_iff.mpr (Or.inr h)
    · have : g = Equiv.swap 0 1 := by simpa using (eq_mul_inv_of_mul_eq h)
      exact s3K_mem_iff.mpr (Or.inr this)
    · have : g = Equiv.swap 0 1 * (Equiv.swap 0 1)⁻¹ := eq_mul_inv_of_mul_eq h
      rw [mul_inv_cancel] at this; exact s3K_mem_iff.mpr (Or.inl this)
  exact s3RegHom_smul_block_eq_self hgK

private noncomputable def s3RegBlockPartition : BlockPartition s3RegGroup :=
  let _ : MulAction.IsPretransitive s3RegGroup (Fin 6) := s3RegGroup_isPretransitive
  BlockPartition.ofOrbitCut s3RegGroup (fun _ ↦ s3RegBlock) fun O ↦ by
    refine ⟨⟨s3EquivFin6 1, s3RegBlock_mem_iff.mpr (Or.inl rfl)⟩, ?_, s3RegBlock_isBlock⟩
    obtain ⟨z, hz⟩ := (mem_orbitPartition_iff s3RegGroup).mp O.2
    rw [← hz, MulAction.orbit_eq_univ s3RegGroup z]
    exact Set.subset_univ _

private theorem s3RegBlock_mem_blocks : s3RegBlock ∈ s3RegBlockPartition.blocks := by
  let O₀ : OrbitPartition s3RegGroup :=
    ⟨MulAction.orbit s3RegGroup 0, (mem_orbitPartition_iff s3RegGroup).mpr ⟨0, rfl⟩⟩
  rw [s3RegBlockPartition, BlockPartition.mem_ofOrbitCut_blocks_iff]
  exact ⟨O₀, 1, one_smul s3RegGroup s3RegBlock⟩

private theorem card_blockInducedGroup_s3Reg :
    Nat.card (blockInducedGroup s3RegGroup s3RegBlock) = 2 := by
  have hstabSwap :
      (⟨s3RegHom (Equiv.swap 0 1), ⟨_, rfl⟩⟩ : s3RegGroup).1 • s3RegBlock = s3RegBlock :=
    s3RegHom_smul_block_eq_self (s3K_mem_iff.mpr (Or.inr rfl))
  let τSwap : blockInducedGroup s3RegGroup s3RegBlock :=
    ⟨blockStabilizerHom s3RegGroup s3RegBlock ⟨⟨s3RegHom (Equiv.swap 0 1), ⟨_, rfl⟩⟩, hstabSwap⟩,
      mem_blockInducedGroup_iff.mpr
        ⟨s3RegHom (Equiv.swap 0 1), ⟨_, rfl⟩, hstabSwap,
          fun x ↦ blockStabilizerHom_apply s3RegGroup s3RegBlock _ x⟩⟩
  have hbij : Function.Bijective (fun b : Bool ↦ if b then τSwap else 1) := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h0 := congrArg
          (fun τ : blockInducedGroup s3RegGroup s3RegBlock ↦
            (τ.1 ⟨s3EquivFin6 1, s3RegBlock_mem_iff.mpr (Or.inl rfl)⟩ : Fin 6)) h
        simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq,
          τSwap, blockStabilizerHom_apply, s3RegHom_apply, mul_one] at h0
        exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) (s3EquivFin6.injective h0).symm
      · exfalso
        have h0 := congrArg
          (fun τ : blockInducedGroup s3RegGroup s3RegBlock ↦
            (τ.1 ⟨s3EquivFin6 1, s3RegBlock_mem_iff.mpr (Or.inl rfl)⟩ : Fin 6)) h
        simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq,
          τSwap, blockStabilizerHom_apply, s3RegHom_apply, mul_one] at h0
        exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) (s3EquivFin6.injective h0)
      · rfl
    · intro τ
      obtain ⟨σ, hσ, hstab, hτ⟩ := mem_blockInducedGroup_iff.mp τ.2
      obtain ⟨g, rfl⟩ := hσ
      have hmem : s3RegHom g (s3EquivFin6 1) ∈ s3RegBlock := by
        rw [← hstab]; exact Set.smul_mem_smul_set (s3RegBlock_mem_iff.mpr (Or.inl rfl))
      rw [s3RegHom_apply, mul_one, s3RegBlock_mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨false, Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (by simp [hτ x]))⟩
      · exact ⟨true, Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (by simp [τSwap, hτ x]))⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem card_partitionKernel_s3Reg :
    Nat.card (partitionKernel s3RegGroup s3RegBlockPartition.toInvariantBlockSystem) = 1 := by
  have hsub :
      Subsingleton (partitionKernel s3RegGroup s3RegBlockPartition.toInvariantBlockSystem) := ⟨by
    intro σ₁ σ₂
    have huniq :
        ∀ σ ∈ partitionKernel s3RegGroup s3RegBlockPartition.toInvariantBlockSystem,
          σ = (1 : s3RegGroup) := by
      intro σ hσ
      rw [mem_partitionKernel_iff] at hσ
      obtain ⟨g, hg⟩ := σ.2
      have h1 : s3RegHom g • s3RegBlock = s3RegBlock := by
        simpa [hg] using hσ s3RegBlock s3RegBlock_mem_blocks
      have hg1 : g = 1 ∨ g = Equiv.swap 0 1 := by
        have hpt := Set.smul_mem_smul_set (a := s3RegHom g) (s3RegBlock_mem_iff.mpr (Or.inl rfl))
        rw [h1, Equiv.Perm.smul_def, s3RegHom_apply, mul_one, s3RegBlock_mem_iff] at hpt
        exact hpt
      rcases hg1 with rfl | rfl
      · exact Subtype.ext (by rw [← hg]; exact map_one s3RegHom)
      · exfalso
        let σ₀₂ : s3RegGroup := ⟨s3RegHom (Equiv.swap 0 2), ⟨_, rfl⟩⟩
        have hB₂ : σ₀₂.1 • s3RegBlock ∈ s3RegBlockPartition.blocks :=
          s3RegBlockPartition.smul_mem σ₀₂ s3RegBlock_mem_blocks
        have h2 := hσ (σ₀₂.1 • s3RegBlock) hB₂
        rw [← hg] at h2
        have hx : s3EquivFin6 (Equiv.swap 0 2 * 1) ∈ s3RegHom (Equiv.swap 0 2) • s3RegBlock := by
          rw [← s3RegHom_apply]
          exact Set.smul_mem_smul_set (s3RegBlock_mem_iff.mpr (Or.inl rfl))
        have hfx :
            s3EquivFin6 (Equiv.swap 0 1 * (Equiv.swap 0 2 * 1)) ∈
              s3RegHom (Equiv.swap 0 2) • s3RegBlock := by
          rw [← s3RegHom_apply]
          have hmem :
              s3RegHom (Equiv.swap 0 1) • s3EquivFin6 (Equiv.swap 0 2 * 1) ∈
                s3RegHom (Equiv.swap 0 1) • (σ₀₂.1 • s3RegBlock) :=
            Set.smul_mem_smul_set (s := σ₀₂.1 • s3RegBlock) hx
          rw [h2] at hmem
          exact hmem
        rw [s3RegHom_smul_block_mem_iff] at hfx
        rcases hfx with heq | heq
        · exact (by decide :
            Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 2 * 1) ≠ Equiv.swap 0 2 * 1) heq
        · exact (by decide :
            Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 2 * 1) ≠
              Equiv.swap 0 2 * Equiv.swap 0 1) heq
    exact Subtype.ext ((huniq σ₁.1 σ₁.2).trans (huniq σ₂.1 σ₂.2).symm)⟩
  exact Nat.card_unique

private theorem card_s3RegBlock : Nat.card s3RegBlock = 2 := by
  have hbij : Function.Bijective (fun b : Bool ↦
      (⟨s3EquivFin6 (if b then Equiv.swap 0 1 else 1),
        s3RegBlock_mem_iff.mpr (by cases b <;> simp)⟩ : s3RegBlock)) := by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have heq := s3EquivFin6.injective (Subtype.ext_iff.mp h)
        exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1) heq
      · exfalso
        have heq := s3EquivFin6.injective (Subtype.ext_iff.mp h)
        exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) heq
      · rfl
    · obtain ⟨x, rfl⟩ := s3EquivFin6.surjective y
      rcases s3RegBlock_mem_iff.mp hy with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem card_s3RegBlockPartition_blocks :
    Nat.card ↥s3RegBlockPartition.blocks = 3 := by
  let _ : MulAction.IsPretransitive s3RegGroup (Fin 6) := s3RegGroup_isPretransitive
  have htrans : IsTransitiveOnBlocks s3RegBlockPartition.toInvariantBlockSystem :=
    (isTransitiveOnBlocks_iff_isPretransitive s3RegBlockPartition).mpr s3RegGroup_isPretransitive
  have hmul := card_block_mul_card_blocks_eq s3RegBlockPartition htrans s3RegBlock_mem_blocks
  rw [card_s3RegBlock] at hmul
  omega

/-- Counterexample to the prose inequality `|G ↺ B₁| / |N| ≤ 1` (`main.tex:1243`): taking `S₃`
acting regularly on itself (`n = 6`) with nontrivial block `B₁ = {1, (0 1)}` (three blocks of size
`2`), the induced action on `B₁` has order `2` while the partition kernel `N` is trivial
(`|N| = 1 < 2 = |G ↺ B₁|`). -/
theorem exists_transitive_blockPartition_blockInduced_gt_kernel :
    ∃ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : BlockPartition G)
      (B₁ : ↥ℬ.blocks),
      MulAction.IsPretransitive G (Fin n) ∧
        1 < Nat.card B₁.1 ∧ 1 < Nat.card ↥ℬ.blocks ∧
        Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) <
          Nat.card (blockInducedGroup G B₁.1) := by
  refine ⟨6, by decide, s3RegGroup, s3RegBlockPartition, ⟨s3RegBlock, s3RegBlock_mem_blocks⟩,
    s3RegGroup_isPretransitive, ?_, ?_, ?_⟩
  · rw [card_s3RegBlock]; decide
  · rw [card_s3RegBlockPartition_blocks]; decide
  · rw [card_partitionKernel_s3Reg, card_blockInducedGroup_s3Reg]; decide

/-- Rational inequality form of the counterexample to `|G ↺ B₁| / |N| ≤ 1` (`main.tex:1243`). -/
theorem exists_transitive_blockPartition_blockInduced_div_kernel_gt_one :
    ∃ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (ℬ : BlockPartition G)
      (B₁ : ↥ℬ.blocks),
      MulAction.IsPretransitive G (Fin n) ∧
        1 < Nat.card B₁.1 ∧ 1 < Nat.card ↥ℬ.blocks ∧
        (1 : ℚ) <
          (Nat.card (blockInducedGroup G B₁.1) : ℚ) /
            (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ) := by
  refine ⟨6, by decide, s3RegGroup, s3RegBlockPartition, ⟨s3RegBlock, s3RegBlock_mem_blocks⟩,
    s3RegGroup_isPretransitive, ?_, ?_, ?_⟩
  · rw [card_s3RegBlock]; decide
  · rw [card_s3RegBlockPartition_blocks]; decide
  · rw [card_partitionKernel_s3Reg, card_blockInducedGroup_s3Reg]; norm_num

end KernelCounterexample

section AsymptoticFamily

private def wreathPerm {k : ℕ} [NeZero k] (h : Equiv.Perm (Fin k)) (a : Fin k → Fin k) :
    Equiv.Perm (Fin (k * k)) :=
  finProdFinEquiv.permCongr
    { toFun := fun p ↦ (h p.1, p.2 + a p.1)
      invFun := fun p ↦ (h⁻¹ p.1, p.2 - a (h⁻¹ p.1))
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }

@[simp] private theorem wreathPerm_apply {k : ℕ} [NeZero k] (h : Equiv.Perm (Fin k))
    (a : Fin k → Fin k) (ℓ i : Fin k) :
    wreathPerm h a (finProdFinEquiv (ℓ, i)) = finProdFinEquiv (h ℓ, i + a ℓ) := by
  simp [wreathPerm]

private theorem wreathPerm_one {k : ℕ} [NeZero k] :
    wreathPerm (1 : Equiv.Perm (Fin k)) (0 : Fin k → Fin k) = 1 := by
  ext z
  obtain ⟨⟨ℓ, i⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [wreathPerm_apply]

private theorem wreathPerm_mul {k : ℕ} [NeZero k] (h₁ h₂ : Equiv.Perm (Fin k))
    (a₁ a₂ : Fin k → Fin k) :
    wreathPerm h₁ a₁ * wreathPerm h₂ a₂ =
      wreathPerm (h₁ * h₂) (fun x ↦ a₂ x + a₁ (h₂ x)) := by
  ext z
  obtain ⟨⟨ℓ, i⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [Equiv.Perm.mul_apply, wreathPerm_apply, add_assoc]

private theorem wreathPerm_inv {k : ℕ} [NeZero k] (h : Equiv.Perm (Fin k)) (a : Fin k → Fin k) :
    (wreathPerm h a)⁻¹ = wreathPerm h⁻¹ (fun x ↦ -a (h⁻¹ x)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [wreathPerm_mul]
  simp only [mul_inv_cancel, neg_add_cancel]
  exact wreathPerm_one

private theorem wreathPerm_injective {k : ℕ} [NeZero k] {h₁ h₂ : Equiv.Perm (Fin k)}
    {a₁ a₂ : Fin k → Fin k} (heq : wreathPerm h₁ a₁ = wreathPerm h₂ a₂) :
    h₁ = h₂ ∧ a₁ = a₂ := by
  have hfun : ∀ ℓ : Fin k, h₁ ℓ = h₂ ℓ ∧ a₁ ℓ = a₂ ℓ := by
    intro ℓ
    have hz := congrArg (fun π : Equiv.Perm (Fin (k * k)) ↦ π (finProdFinEquiv (ℓ, 0))) heq
    rw [wreathPerm_apply, wreathPerm_apply] at hz
    have hp := finProdFinEquiv.injective hz
    exact ⟨congrArg Prod.fst hp, by simpa using congrArg Prod.snd hp⟩
  exact ⟨Equiv.ext fun ℓ ↦ (hfun ℓ).1, funext fun ℓ ↦ (hfun ℓ).2⟩

/-- The `k`-cycle on block `ℓ` of `Fin (k * k)` shifting `(ℓ, i) ↦ (ℓ, i + 1)` and fixing
all other blocks. -/
def blockCycle {k : ℕ} (hk : 0 < k) (ℓ : Fin k) : Equiv.Perm (Fin (k * k)) :=
  let _ : NeZero k := ⟨hk.ne'⟩
  wreathPerm 1 fun x ↦ if x = ℓ then 1 else 0

@[simp] theorem blockCycle_apply {k : ℕ} (hk : 0 < k) (ℓ x i : Fin k) :
    blockCycle hk ℓ (finProdFinEquiv (x, i)) =
      finProdFinEquiv (x, if x = ℓ then i + ⟨1 % k, Nat.mod_lt 1 hk⟩ else i) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  change wreathPerm 1 (fun y ↦ if y = ℓ then 1 else 0) (finProdFinEquiv (x, i)) = _
  rw [wreathPerm_apply]
  split_ifs <;> simp [Fin.ext_iff]

/-- Rigid permutation of the `k` blocks of `Fin (k * k)` acting via `(ℓ, i) ↦ (h ℓ, i)`. -/
def rigidBlockPerm {k : ℕ} (h : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k * k)) :=
  finProdFinEquiv.permCongr (Equiv.prodCongr h (Equiv.refl (Fin k)))

@[simp] theorem rigidBlockPerm_apply {k : ℕ} (h : Equiv.Perm (Fin k)) (ℓ i : Fin k) :
    rigidBlockPerm h (finProdFinEquiv (ℓ, i)) = finProdFinEquiv (h ℓ, i) := by
  simp [rigidBlockPerm]

private theorem blockCycle_eq_wreathPerm {k : ℕ} [NeZero k] (hk : 0 < k) (ℓ : Fin k) :
    blockCycle hk ℓ = wreathPerm 1 (fun x ↦ if x = ℓ then 1 else 0) := by
  ext z
  obtain ⟨⟨x, i⟩, rfl⟩ := finProdFinEquiv.surjective z
  have h1 : (⟨1 % k, Nat.mod_lt 1 hk⟩ : Fin k) = 1 := Fin.ext (by simp)
  rw [blockCycle_apply, wreathPerm_apply]
  split_ifs <;> simp [h1]

private theorem rigidBlockPerm_eq_wreathPerm {k : ℕ} [NeZero k] (h : Equiv.Perm (Fin k)) :
    rigidBlockPerm h = wreathPerm h 0 := by
  ext z
  obtain ⟨⟨x, i⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [rigidBlockPerm_apply, wreathPerm_apply]

/-- The asymptotic family `G_k` (`main.tex:1316-1324`) generated by the block `k`-cycles
`blockCycle hk ℓ` and the rigid block permutations `rigidBlockPerm h` for `h ∈ H`. -/
def asympGroup {k : ℕ} (hk : 0 < k) (H : Subgroup (Equiv.Perm (Fin k))) :
    Subgroup (Equiv.Perm (Fin (k * k))) :=
  Subgroup.closure (Set.range (blockCycle hk) ∪ Set.range (fun h : H ↦ rigidBlockPerm h.1))

private theorem blockCycle_pow {k : ℕ} [NeZero k] (hk : 0 < k) (ℓ : Fin k) (c : ℕ) :
    (blockCycle hk ℓ) ^ c = wreathPerm 1 (fun x ↦ if x = ℓ then c • (1 : Fin k) else 0) := by
  induction c with
  | zero =>
    rw [pow_zero, ← wreathPerm_one (k := k)]
    congr 1; ext x; split_ifs <;> simp
  | succ c ih =>
    rw [pow_succ, ih, blockCycle_eq_wreathPerm hk ℓ, wreathPerm_mul]
    simp only [mul_one, Equiv.Perm.coe_one, id_eq]
    congr 1
    ext x
    split_ifs with hx <;> simp [hx, succ_nsmul, add_comm]

private theorem nsmul_one_eq_mod {k : ℕ} [NeZero k] :
    ∀ c : ℕ, c • (1 : Fin k) = ⟨c % k, Nat.mod_lt c (NeZero.pos k)⟩
  | 0 => Fin.ext (by simp)
  | c + 1 => by
    rw [succ_nsmul, nsmul_one_eq_mod c]
    exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])

private theorem wreathPerm_one_mem_asympGroup {k : ℕ} [NeZero k] (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) (a : Fin k → Fin k) :
    wreathPerm 1 a ∈ asympGroup hk H := by
  have hsingle : ∀ (ℓ v : Fin k),
      wreathPerm 1 (fun x ↦ if x = ℓ then v else 0) ∈ asympGroup hk H := by
    intro ℓ v
    have hgen : blockCycle hk ℓ ∈ asympGroup hk H :=
      Subgroup.subset_closure (Or.inl ⟨ℓ, rfl⟩)
    have hpow := Subgroup.pow_mem (asympGroup hk H) hgen v.val
    rw [blockCycle_pow hk ℓ v.val] at hpow
    have hv : v.val • (1 : Fin k) = v := by
      rw [nsmul_one_eq_mod]
      exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simpa [hv] using hpow
  have hfinset : ∀ s : Finset (Fin k),
      wreathPerm 1 (fun x ↦ if x ∈ s then a x else 0) ∈ asympGroup hk H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : wreathPerm 1 (fun _ : Fin k ↦ (0 : Fin k)) = 1 := wreathPerm_one
      simp [h0]
    | @insert ℓ s hℓ ih =>
      have heq :
          (fun x ↦ if x ∈ insert ℓ s then a x else 0) =
            fun x ↦ (if x ∈ s then a x else 0) + (if x = ℓ then a ℓ else 0) := by
        ext x
        by_cases hx : x = ℓ
        · subst hx; simp [hℓ]
        · simp [Finset.mem_insert, hx]
      have hmul :
          wreathPerm 1 (fun x ↦ if x = ℓ then a ℓ else 0) *
              wreathPerm 1 (fun x ↦ if x ∈ s then a x else 0) =
            wreathPerm 1 (fun x ↦ if x ∈ insert ℓ s then a x else 0) := by
        rw [wreathPerm_mul, mul_one, heq]
        rfl
      rw [← hmul]
      exact (asympGroup hk H).mul_mem (hsingle ℓ (a ℓ)) ih
  simpa using hfinset Finset.univ

private theorem mem_asympGroup_iff_wreathPerm {k : ℕ} [NeZero k] (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) {π : Equiv.Perm (Fin (k * k))} :
    π ∈ asympGroup hk H ↔
      ∃ (h : Equiv.Perm (Fin k)) (_ : h ∈ H) (a : Fin k → Fin k), π = wreathPerm h a := by
  constructor
  · intro hπ
    let W : Subgroup (Equiv.Perm (Fin (k * k))) :=
      { carrier := { π | ∃ h ∈ H, ∃ a, π = wreathPerm h a }
        one_mem' := ⟨1, H.one_mem, 0, wreathPerm_one.symm⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, a₁, rfl⟩ ⟨h₂, hh₂, a₂, rfl⟩
          exact ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, fun x ↦ a₂ x + a₁ (h₂ x), wreathPerm_mul _ _ _ _⟩
        inv_mem' := by
          rintro _ ⟨h, hh, a, rfl⟩
          exact ⟨h⁻¹, H.inv_mem hh, fun x ↦ -a (h⁻¹ x), wreathPerm_inv h a⟩ }
    have hle : asympGroup hk H ≤ W := by
      refine (Subgroup.closure_le W).mpr ?_
      rintro π (⟨ℓ, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨1, H.one_mem, fun x ↦ if x = ℓ then 1 else 0, blockCycle_eq_wreathPerm hk ℓ⟩
      · exact ⟨h.1, h.2, 0, rigidBlockPerm_eq_wreathPerm h.1⟩
    obtain ⟨h, hh, a, ha⟩ := hle hπ
    exact ⟨h, hh, a, ha⟩
  · rintro ⟨h, hh, a, rfl⟩
    have hrig : rigidBlockPerm h ∈ asympGroup hk H :=
      Subgroup.subset_closure (Or.inr ⟨⟨h, hh⟩, rfl⟩)
    have hshift : wreathPerm 1 a ∈ asympGroup hk H := wreathPerm_one_mem_asympGroup hk H a
    have hmul : rigidBlockPerm h * wreathPerm 1 a = wreathPerm h a := by
      rw [rigidBlockPerm_eq_wreathPerm h, wreathPerm_mul, mul_one]
      simp
    rw [← hmul]
    exact (asympGroup hk H).mul_mem hrig hshift

/-- Membership characterization for `asympGroup hk H`: elements act on `Fin k × Fin k` as
`(ℓ, i) ↦ (h ℓ, i + a ℓ)` for some `h ∈ H` and `a : Fin k → Fin k`. -/
theorem mem_asympGroup_iff {k : ℕ} (hk : 0 < k) (H : Subgroup (Equiv.Perm (Fin k)))
    {π : Equiv.Perm (Fin (k * k))} :
    π ∈ asympGroup hk H ↔
      ∃ (h : Equiv.Perm (Fin k)), h ∈ H ∧
        ∃ a : Fin k → Fin k,
          ∀ ℓ i : Fin k, π (finProdFinEquiv (ℓ, i)) = finProdFinEquiv (h ℓ, i + a ℓ) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  rw [mem_asympGroup_iff_wreathPerm hk H]
  constructor
  · rintro ⟨h, hh, a, rfl⟩
    exact ⟨h, hh, a, fun ℓ i ↦ wreathPerm_apply h a ℓ i⟩
  · rintro ⟨h, hh, a, hπ⟩
    refine ⟨h, hh, a, Equiv.ext fun z ↦ ?_⟩
    obtain ⟨⟨ℓ, i⟩, rfl⟩ := finProdFinEquiv.surjective z
    exact (hπ ℓ i).trans (wreathPerm_apply h a ℓ i).symm

/-- The `ℓ`-th block `{ e_k (ℓ, i) | i : Fin k }` of `Fin (k * k)`. -/
def asympBlock {k : ℕ} (ℓ : Fin k) : Set (Fin (k * k)) :=
  Set.range fun i : Fin k ↦ finProdFinEquiv (ℓ, i)

theorem mem_asympBlock_iff {k : ℕ} {ℓ : Fin k} {z : Fin (k * k)} :
    z ∈ asympBlock ℓ ↔ (finProdFinEquiv.symm z).1 = ℓ := by
  constructor
  · rintro ⟨i, rfl⟩; simp
  · intro h
    refine ⟨(finProdFinEquiv.symm z).2, ?_⟩
    conv_rhs => rw [← finProdFinEquiv.apply_symm_apply z]
    rw [← h]

theorem asympBlock_inj {k : ℕ} (hk : 0 < k) {ℓ₁ ℓ₂ : Fin k}
    (h : asympBlock ℓ₁ = asympBlock ℓ₂) : ℓ₁ = ℓ₂ := by
  have hz : finProdFinEquiv (ℓ₁, ⟨0, hk⟩) ∈ asympBlock ℓ₂ := by
    rw [← h]; exact ⟨⟨0, hk⟩, rfl⟩
  simpa [mem_asympBlock_iff] using hz

private theorem wreathPerm_smul_asympBlock {k : ℕ} [NeZero k] (h : Equiv.Perm (Fin k))
    (a : Fin k → Fin k) (ℓ : Fin k) :
    wreathPerm h a • asympBlock ℓ = asympBlock (h ℓ) := by
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i + a ℓ, (wreathPerm_apply h a ℓ i).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨finProdFinEquiv (ℓ, j - a ℓ), ⟨j - a ℓ, rfl⟩, ?_⟩
    simp [wreathPerm_apply]

/-- When `H` acts transitively on `Fin k`, `asympGroup hk H` acts transitively on
`Fin (k * k)`. -/
instance instIsPretransitiveAsympGroup {k : ℕ} (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) [MulAction.IsPretransitive H (Fin k)] :
    MulAction.IsPretransitive (asympGroup hk H) (Fin (k * k)) where
  exists_smul_eq z₁ z₂ := by
    let _ : NeZero k := ⟨hk.ne'⟩
    obtain ⟨⟨ℓ₁, i₁⟩, rfl⟩ := finProdFinEquiv.surjective z₁
    obtain ⟨⟨ℓ₂, i₂⟩, rfl⟩ := finProdFinEquiv.surjective z₂
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H ℓ₁ ℓ₂
    refine ⟨⟨wreathPerm h.1 (fun _ ↦ i₂ - i₁),
      (mem_asympGroup_iff_wreathPerm hk H).mpr ⟨h.1, h.2, fun _ ↦ i₂ - i₁, rfl⟩⟩, ?_⟩
    change wreathPerm h.1 (fun _ ↦ i₂ - i₁) (finProdFinEquiv (ℓ₁, i₁)) =
      finProdFinEquiv (ℓ₂, i₂)
    rw [wreathPerm_apply]
    have hℓ : h.1 ℓ₁ = ℓ₂ := hh
    rw [hℓ, add_sub_cancel]

/-- The canonical block partition `ℬ_k = { asympBlock ℓ | ℓ : Fin k }` for `asympGroup hk H`. -/
def asympBlockPartition {k : ℕ} (hk : 0 < k) (H : Subgroup (Equiv.Perm (Fin k)))
    [MulAction.IsPretransitive H (Fin k)] : BlockPartition (asympGroup hk H) where
  blocks := Set.range (asympBlock (k := k))
  isPartition := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro ⟨ℓ, hℓ⟩
      have hz : finProdFinEquiv (ℓ, ⟨0, hk⟩) ∈ asympBlock ℓ := ⟨⟨0, hk⟩, rfl⟩
      rw [hℓ] at hz
      exact hz
    · refine ⟨asympBlock (finProdFinEquiv.symm z).1,
        ⟨⟨_, rfl⟩, mem_asympBlock_iff.mpr rfl⟩, ?_⟩
      rintro B ⟨⟨ℓ, rfl⟩, hz⟩
      rw [mem_asympBlock_iff.mp hz]
  isBlock := by
    let _ : NeZero k := ⟨hk.ne'⟩
    rintro B ⟨ℓ, rfl⟩
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
    rintro π ⟨y, hy1, hy2⟩
    obtain ⟨h, _, a, hπ⟩ := (mem_asympGroup_iff_wreathPerm hk H).mp π.2
    have hsmul : π • asympBlock ℓ = wreathPerm h a • asympBlock ℓ :=
      congrArg (· • asympBlock ℓ) hπ
    rw [hsmul, wreathPerm_smul_asympBlock] at hy1 ⊢
    rw [(mem_asympBlock_iff.mp hy1).symm.trans (mem_asympBlock_iff.mp hy2)]
  smul_mem := by
    let _ : NeZero k := ⟨hk.ne'⟩
    rintro π B ⟨ℓ, rfl⟩
    obtain ⟨h, _, a, hπ⟩ := (mem_asympGroup_iff_wreathPerm hk H).mp π.2
    change π.1 • asympBlock ℓ ∈ _
    rw [hπ, wreathPerm_smul_asympBlock]
    exact ⟨h ℓ, rfl⟩
  subset_orbit := by
    rintro B ⟨ℓ, rfl⟩
    refine ⟨finProdFinEquiv (ℓ, ⟨0, hk⟩), fun z _ ↦ ?_⟩
    rw [MulAction.orbit_eq_univ]
    exact Set.mem_univ z

@[simp] theorem asympBlockPartition_blocks {k : ℕ} (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) [MulAction.IsPretransitive H (Fin k)] :
    (asympBlockPartition hk H).blocks = Set.range (asympBlock (k := k)) := by rfl

/-- Each block `asympBlock ℓ` of `Fin (k * k)` has cardinality `k`. -/
theorem card_asympBlock {k : ℕ} (ℓ : Fin k) : Nat.card (asympBlock ℓ) = k := by
  have hinj : Function.Injective (fun i : Fin k ↦ finProdFinEquiv (ℓ, i)) :=
    fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)
  rw [asympBlock, ← Nat.card_congr (Equiv.ofInjective _ hinj), Nat.card_fin]

/-- The block partition `asympBlockPartition hk H` consists of `k` blocks. -/
theorem card_asympBlockPartition_blocks {k : ℕ} (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) [MulAction.IsPretransitive H (Fin k)] :
    Nat.card ↥(asympBlockPartition hk H).blocks = k := by
  have hinj : Function.Injective (asympBlock (k := k)) := fun _ _ h ↦ asympBlock_inj hk h
  rw [asympBlockPartition_blocks, ← Nat.card_congr (Equiv.ofInjective _ hinj), Nat.card_fin]

/-- For `2 ≤ k` and transitive `H`, `asympGroup hk H` acts imprimitively (not preprimitively) on
`Fin (k * k)`, as witnessed by the nontrivial block `asympBlock ⟨0, hk⟩`. -/
theorem not_isPreprimitive_asympGroup {k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    (H : Subgroup (Equiv.Perm (Fin k))) [MulAction.IsPretransitive H (Fin k)] :
    ¬ MulAction.IsPreprimitive (asympGroup hk H) (Fin (k * k)) := by
  intro hprim
  have hblock : MulAction.IsBlock (asympGroup hk H) (asympBlock ⟨0, hk⟩) :=
    (asympBlockPartition hk H).isBlock (asympBlock ⟨0, hk⟩) ⟨⟨0, hk⟩, rfl⟩
  rcases hblock.subsingleton_or_eq_univ with hsub | huniv
  · have h0 : finProdFinEquiv (⟨0, hk⟩, ⟨0, hk⟩) ∈ asympBlock ⟨0, hk⟩ := ⟨⟨0, hk⟩, rfl⟩
    have h1 : finProdFinEquiv (⟨0, hk⟩, ⟨1, by omega⟩) ∈ asympBlock ⟨0, hk⟩ :=
      ⟨⟨1, by omega⟩, rfl⟩
    have heq := congrArg (fun p : Fin k × Fin k ↦ p.2.val) (finProdFinEquiv.injective (hsub h0 h1))
    dsimp only at heq
    omega
  · have hmem : finProdFinEquiv (⟨1, by omega⟩, ⟨0, hk⟩) ∈ asympBlock ⟨0, hk⟩ := by
      rw [huniv]
      trivial
    rw [mem_asympBlock_iff, Equiv.symm_apply_apply] at hmem
    have heq := congrArg Fin.val hmem
    dsimp only at heq
    omega

/-- `|G_k| = k ^ k * |H|`. -/
theorem card_asympGroup {k : ℕ} (hk : 0 < k) (H : Subgroup (Equiv.Perm (Fin k))) :
    Nat.card (asympGroup hk H) = k ^ k * Nat.card H := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hmem : ∀ π : asympGroup hk H,
      ∃ (h : Equiv.Perm (Fin k)) (_ : h ∈ H) (a : Fin k → Fin k), π.1 = wreathPerm h a :=
    fun π ↦ (mem_asympGroup_iff_wreathPerm hk H).mp π.2
  let invFun : H × (Fin k → Fin k) → asympGroup hk H :=
    fun p ↦ ⟨wreathPerm p.1.1 p.2,
      (mem_asympGroup_iff_wreathPerm hk H).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
  let e : asympGroup hk H ≃ H × (Fin k → Fin k) :=
    { toFun := fun π ↦ (⟨(hmem π).choose, (hmem π).choose_spec.1⟩,
        (hmem π).choose_spec.2.choose)
      invFun := invFun
      left_inv := fun π ↦ Subtype.ext ((hmem π).choose_spec.2.choose_spec).symm
      right_inv := fun ⟨⟨h, hh⟩, a⟩ ↦ by
        dsimp only
        have hinj := wreathPerm_injective
          ((hmem (invFun (⟨h, hh⟩, a))).choose_spec.2.choose_spec).symm
        exact Prod.ext (Subtype.ext hinj.1) hinj.2 }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm]

/-- The group order `|G_k|` of `asympGroup (Nat.succ_pos k) (H k)` diverges to infinity as
`k → ∞`, for any sequence of block-permuting subgroups `H k ≤ S_{k + 1}`. -/
theorem tendsto_card_asympGroup (H : ∀ k : ℕ, Subgroup (Equiv.Perm (Fin (k + 1)))) :
    Filter.Tendsto (fun k : ℕ ↦ Nat.card (asympGroup (Nat.succ_pos k) (H k)))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_) Filter.tendsto_id
  change k ≤ Nat.card (asympGroup (Nat.succ_pos k) (H k))
  rw [card_asympGroup (Nat.succ_pos k) (H k)]
  calc
    k ≤ k + 1 := Nat.le_succ k
    _ ≤ (k + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) (k + 1)
    _ ≤ (k + 1) ^ (k + 1) * Nat.card (H k) := Nat.le_mul_of_pos_right _ Nat.card_pos

/-- `|N_k| = k ^ k` for the partition action kernel on `asympBlockPartition hk H`. -/
theorem card_partitionKernel_asympBlockPartition {k : ℕ} (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) [MulAction.IsPretransitive H (Fin k)] :
    Nat.card
        (partitionKernel (asympGroup hk H) (asympBlockPartition hk H).toInvariantBlockSystem) =
      k ^ k := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hmem :
      ∀ σ : partitionKernel (asympGroup hk H) (asympBlockPartition hk H).toInvariantBlockSystem,
        ∃ a : Fin k → Fin k, σ.1.1 = wreathPerm 1 a := by
    intro σ
    obtain ⟨h, _, a, hσ⟩ := (mem_asympGroup_iff_wreathPerm hk H).mp σ.1.2
    have hfix : ∀ ℓ : Fin k, h ℓ = ℓ := by
      intro ℓ
      have hB := (mem_partitionKernel_iff.mp σ.2) (asympBlock ℓ) ⟨ℓ, rfl⟩
      rw [hσ, wreathPerm_smul_asympBlock] at hB
      exact asympBlock_inj hk hB
    have h1 : h = 1 := Equiv.ext hfix
    subst h1
    exact ⟨a, hσ⟩
  let invFun :
      (Fin k → Fin k) →
        partitionKernel (asympGroup hk H) (asympBlockPartition hk H).toInvariantBlockSystem :=
    fun a ↦
      ⟨⟨wreathPerm 1 a, (mem_asympGroup_iff_wreathPerm hk H).mpr ⟨1, H.one_mem, a, rfl⟩⟩,
        mem_partitionKernel_iff.mpr fun B ⟨ℓ, hB⟩ ↦ by
          subst hB
          change wreathPerm 1 a • asympBlock ℓ = asympBlock ℓ
          rw [wreathPerm_smul_asympBlock]
          rfl⟩
  let e :
      partitionKernel (asympGroup hk H) (asympBlockPartition hk H).toInvariantBlockSystem ≃
        (Fin k → Fin k) :=
    { toFun := fun σ ↦ (hmem σ).choose
      invFun := invFun
      left_inv := fun σ ↦ Subtype.ext (Subtype.ext ((hmem σ).choose_spec).symm)
      right_inv := fun a ↦ (wreathPerm_injective ((hmem (invFun a)).choose_spec).symm).2 }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- `|G_k ↺ B_ℓ| = k` for every block `asympBlock ℓ`. -/
theorem card_blockInducedGroup_asympBlock {k : ℕ} (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) (ℓ : Fin k) :
    Nat.card (blockInducedGroup (asympGroup hk H) (asympBlock ℓ)) = k := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hmem0 : finProdFinEquiv (ℓ, (0 : Fin k)) ∈ asympBlock ℓ := ⟨0, rfl⟩
  let toFun : blockInducedGroup (asympGroup hk H) (asympBlock ℓ) → Fin k :=
    fun τ ↦ (finProdFinEquiv.symm (τ.1 ⟨finProdFinEquiv (ℓ, 0), hmem0⟩ : Fin (k * k))).2
  let invFun : Fin k → blockInducedGroup (asympGroup hk H) (asympBlock ℓ) :=
    fun c ↦
      have hstab :
          (⟨wreathPerm 1 (fun _ ↦ c),
            (mem_asympGroup_iff_wreathPerm hk H).mpr
              ⟨1, H.one_mem, fun _ ↦ c, rfl⟩⟩ : asympGroup hk H) •
            asympBlock ℓ = asympBlock ℓ := by
        change wreathPerm 1 (fun _ ↦ c) • asympBlock ℓ = asympBlock ℓ
        rw [wreathPerm_smul_asympBlock]; rfl
      ⟨blockStabilizerHom (asympGroup hk H) (asympBlock ℓ)
          ⟨⟨wreathPerm 1 (fun _ ↦ c),
            (mem_asympGroup_iff_wreathPerm hk H).mpr ⟨1, H.one_mem, fun _ ↦ c, rfl⟩⟩, hstab⟩,
        mem_blockInducedGroup_iff.mpr
          ⟨wreathPerm 1 (fun _ ↦ c),
            (mem_asympGroup_iff_wreathPerm hk H).mpr ⟨1, H.one_mem, fun _ ↦ c, rfl⟩,
            hstab, fun x ↦ blockStabilizerHom_apply _ _ _ x⟩⟩
  let e : blockInducedGroup (asympGroup hk H) (asympBlock ℓ) ≃ Fin k :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun τ ↦ by
        obtain ⟨π, hπG, hstab, hτ⟩ := mem_blockInducedGroup_iff.mp τ.2
        obtain ⟨h, _, a, rfl⟩ := (mem_asympGroup_iff_wreathPerm hk H).mp hπG
        have hhℓ : h ℓ = ℓ := by
          rw [wreathPerm_smul_asympBlock] at hstab
          exact asympBlock_inj hk hstab
        have hto : toFun τ = a ℓ := by
          simp only [toFun, hτ ⟨finProdFinEquiv (ℓ, 0), hmem0⟩, wreathPerm_apply, hhℓ, zero_add,
            Equiv.symm_apply_apply]
        refine Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_)
        obtain ⟨i, hi⟩ := x.2
        have hx : x.1 = finProdFinEquiv (ℓ, i) := hi.symm
        simp only [invFun, blockStabilizerHom_apply, hτ x, hx, wreathPerm_apply, hto, hhℓ,
          Equiv.Perm.coe_one, id_eq]
      right_inv := fun c ↦ by
        dsimp only [toFun, invFun]
        simp only [blockStabilizerHom_apply, wreathPerm_apply, Equiv.Perm.coe_one, id_eq,
          zero_add]
        rw [Equiv.symm_apply_apply] }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Explicit ratio bounds (`main.tex:1325-1343`) for `G_k = asympGroup hk H`:
`1 ≤ |U_{G_k ⋊ ℬ_k}| / |G_k| ≤ 1 + k / k^k * (k^2 + 3)`. -/
theorem asympGroup_card_ratio_bounds {k : ℕ} (hk : 0 < k)
    (H : Subgroup (Equiv.Perm (Fin k))) [MulAction.IsPretransitive H (Fin k)] :
    let ℬ := asympBlockPartition hk H
    1 ≤ (Nat.card (RepElem (asympGroup hk H) ℬ.toInvariantBlockSystem.toPartitions) : ℝ) /
        (Nat.card (asympGroup hk H) : ℝ) ∧
      (Nat.card (RepElem (asympGroup hk H) ℬ.toInvariantBlockSystem.toPartitions) : ℝ) /
        (Nat.card (asympGroup hk H) : ℝ) ≤
        1 + (k : ℝ) / (k : ℝ) ^ k * ((k : ℝ) ^ 2 + 3) := by
  intro ℬ
  have hGpos : (0 : ℝ) < Nat.card (asympGroup hk H) := Nat.cast_pos.mpr Nat.card_pos
  refine ⟨?_, ?_⟩
  · rw [one_le_div hGpos]
    have hle :
        Nat.card (asympGroup hk H) ≤
          Nat.card (RepElem (asympGroup hk H) ℬ.toInvariantBlockSystem.toPartitions) := by
      rw [repElem_card_eq_add_sigma]
      omega
    exact_mod_cast hle
  · let B₀ : ↥ℬ.blocks := ⟨asympBlock ⟨0, hk⟩, ⟨0, hk⟩, rfl⟩
    have hbound := repElem_card_le_of_isPretransitive_real (Nat.mul_pos hk hk) ℬ B₀
    rw [card_blockInducedGroup_asympBlock hk H ⟨0, hk⟩,
      card_partitionKernel_asympBlockPartition hk H] at hbound
    rw [div_le_iff₀ hGpos, mul_comm _ (Nat.card (asympGroup hk H) : ℝ)]
    push_cast at hbound ⊢
    simpa [pow_two] using hbound

private theorem tendsto_zero_of_mul_add_three_div_pow_ge_four (f : ℕ → ℝ)
    (hnonneg : ∀ k : ℕ, 0 ≤ f k)
    (hle : ∀ k : ℕ, 3 ≤ k →
      f k ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 + 3)) /
        ((k + 1 : ℕ) : ℝ) ^ 4) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero' (Filter.Eventually.of_forall hnonneg) ?_ hlim
  rw [Filter.eventually_atTop]
  refine ⟨3, fun k hk ↦ ?_⟩
  have hm3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have : (3 : ℕ) ≤ (k + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  calc
    f k ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 + 3)) / ((k + 1 : ℕ) : ℝ) ^ 4 :=
      hle k hk
    _ ≤ (((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) / ((k + 1 : ℕ) : ℝ) ^ 4 := by
      gcongr
      linarith
    _ = (2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hmpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      field_simp [hmpos.ne']

/-- Asymptotic compactness for any transitive block-permuting sequence `H k ≤ S_{k + 1}`:
for `G_k = asympGroup (Nat.succ_pos k) (H k)`, the ratio `|U_{G_k ⋊ ℬ_k}| / |G_k| → 1` as
`k → ∞`. -/
theorem tendsto_asympGroup_card_ratio_of_isPretransitive
    (H : ∀ k : ℕ, Subgroup (Equiv.Perm (Fin (k + 1))))
    [∀ k, MulAction.IsPretransitive (H k) (Fin (k + 1))] :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Nat.card (RepElem (asympGroup (Nat.succ_pos k) (H k))
          (asympBlockPartition (Nat.succ_pos k) (H k)).toInvariantBlockSystem.toPartitions) : ℝ) /
          (Nat.card (asympGroup (Nat.succ_pos k) (H k)) : ℝ))
      Filter.atTop (nhds 1) := by
  let g : ℕ → ℝ := fun k ↦
    ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) ^ 2 + 3)
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_mul_add_three_div_pow_ge_four g (fun k ↦ by positivity) ?_
    intro k hk
    have hm1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hpow : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ hm1 (by omega)
    dsimp only [g]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hupper : Filter.Tendsto (fun k : ℕ ↦ 1 + g k) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun k ↦
      (asympGroup_card_ratio_bounds (Nat.succ_pos k) (H k)).1
  · exact Filter.Eventually.of_forall fun k ↦
      (asympGroup_card_ratio_bounds (Nat.succ_pos k) (H k)).2

/-- Asymptotic compactness (`main.tex:1306-1343`): for `G_k = asympGroup (Nat.succ_pos k) ⊤`,
the ratio `|U_{G_k ⋊ ℬ_k}| / |G_k| → 1` as `k → ∞`. -/
theorem tendsto_asympGroup_card_ratio :
    Filter.Tendsto
      (fun k : ℕ ↦
        let _ : MulAction.IsPretransitive
            (⊤ : Subgroup (Equiv.Perm (Fin (k + 1)))) (Fin (k + 1)) :=
          ⟨fun x y ↦ ⟨⟨Equiv.swap x y, trivial⟩, Equiv.swap_apply_left x y⟩⟩
        (Nat.card (RepElem (asympGroup (Nat.succ_pos k) ⊤)
          (asympBlockPartition (Nat.succ_pos k) ⊤).toInvariantBlockSystem.toPartitions) : ℝ) /
          (Nat.card (asympGroup (Nat.succ_pos k)
            (⊤ : Subgroup (Equiv.Perm (Fin (k + 1))))) : ℝ))
      Filter.atTop (nhds 1) := by
  let _ : ∀ k : ℕ, MulAction.IsPretransitive
      (⊤ : Subgroup (Equiv.Perm (Fin (k + 1)))) (Fin (k + 1)) :=
    fun _ ↦ ⟨fun x y ↦ ⟨⟨Equiv.swap x y, trivial⟩, Equiv.swap_apply_left x y⟩⟩
  exact tendsto_asympGroup_card_ratio_of_isPretransitive
    (fun k ↦ (⊤ : Subgroup (Equiv.Perm (Fin (k + 1)))))

/-- Kernel-size remark (`main.tex:1348-1349`): whenever `k ≥ 1`, `n = k * k`, `|G ↺ B₁| = k`,
and `|N| ≥ k^4`, the Proposition `size` bound is at most `1 + k * (k^2 + 3) / k^4`. -/
theorem asymp_bound_of_pow_four_le_kernel {k n : ℕ} (hk : 0 < k) (hn : n = k * k)
    {G : Subgroup (Equiv.Perm (Fin n))} (ℬ : BlockPartition G)
    [MulAction.IsPretransitive G (Fin n)] (B₁ : ↥ℬ.blocks)
    (hB₁ : Nat.card (blockInducedGroup G B₁.1) = k)
    (hN : k ^ 4 ≤ Nat.card (partitionKernel G ℬ.toInvariantBlockSystem)) :
    (Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) : ℝ) / (Nat.card G : ℝ) ≤
      1 + (k : ℝ) * ((k : ℝ) ^ 2 + 3) / (k : ℝ) ^ 4 := by
  have hGpos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hnpos : 0 < n := by rw [hn]; exact Nat.mul_pos hk hk
  have hle := repElem_card_le_of_isPretransitive_real hnpos ℬ B₁
  rw [hB₁] at hle
  have hNge : (k : ℝ) ^ 4 ≤ (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℝ) := by
    exact_mod_cast hN
  have hnr : (n : ℝ) = (k : ℝ) ^ 2 := by rw [hn, Nat.cast_mul, pow_two]
  have hfrac :
      ((k : ℝ) / (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℝ)) *
          ((n : ℝ) + 3) ≤
        (k : ℝ) * ((k : ℝ) ^ 2 + 3) / (k : ℝ) ^ 4 := by
    rw [hnr, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hNge
  rw [div_le_iff₀ hGpos, mul_comm _ (Nat.card G : ℝ)]
  nlinarith

/-- The `|N| ≥ k^4` upper bound `1 + (k + 1) * ((k + 1)^2 + 3) / (k + 1)^4` converges to `1` as
`k → ∞`. -/
theorem tendsto_one_add_mul_div_pow_four :
    Filter.Tendsto
      (fun k : ℕ ↦
        1 + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 + 3) / ((k + 1 : ℕ) : ℝ) ^ 4)
      Filter.atTop (nhds 1) := by
  have hg :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 + 3) / ((k + 1 : ℕ) : ℝ) ^ 4)
        Filter.atTop (nhds 0) :=
    tendsto_zero_of_mul_add_three_div_pow_ge_four _ (fun k ↦ by positivity) fun _ _ ↦ le_rfl
  simpa using tendsto_const_nhds.add hg

/-- Unconditional non-vacuity witness for the compactness criteria, the `|N| ≥ k^4` bound, and
the automorphism-group representation theorem at `k = 4`, `n = 16`, and `H = S_4`. -/
theorem witness_compactness_and_pow_four :
    let H : Subgroup (Equiv.Perm (Fin 4)) := ⊤
    let _ : MulAction.IsPretransitive H (Fin 4) :=
      ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
    let G : Subgroup (Equiv.Perm (Fin 16)) := asympGroup (by decide : 0 < 4) H
    let ℬ : BlockPartition G := asympBlockPartition (by decide : 0 < 4) H
    let B₁ : ↥ℬ.blocks :=
      ⟨asympBlock (k := 4) 0, by rw [asympBlockPartition_blocks]; exact ⟨0, rfl⟩⟩
    MulAction.IsPretransitive G (Fin 16) ∧
      ¬ MulAction.IsPreprimitive G (Fin 16) ∧
      IsTransitiveOnBlocks ℬ.toInvariantBlockSystem ∧
      (1 < Nat.card B₁.1 ∧ 1 < Nat.card ↥ℬ.blocks) ∧
      Nat.card (blockInducedGroup G B₁.1) = 4 ∧
      4 ^ 4 ≤ Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) ∧
      (3 * (16 : ℚ)) / (Nat.card G : ℚ) +
        ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
          (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) *
          (((Nat.card ↥ℬ.blocks : ℚ) * (16 : ℚ)) /
            (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ)) < 1 ∧
      ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
        (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) * ((16 : ℚ) + 3) < 1 ∧
      Nat.card (RepElem G ℬ.toInvariantBlockSystem.toPartitions) < 2 * Nat.card G ∧
      Nonempty
        ((RepElem G ℬ.toInvariantBlockSystem.toPartitions ≃o
          RepElem G ℬ.toInvariantBlockSystem.toPartitions) ≃* G) := by
  intro H _ G ℬ B₁
  have hpre : MulAction.IsPretransitive G (Fin 16) :=
    instIsPretransitiveAsympGroup (by decide : 0 < 4) H
  have htrans : IsTransitiveOnBlocks ℬ.toInvariantBlockSystem :=
    (isTransitiveOnBlocks_iff_isPretransitive ℬ).mpr hpre
  have hcardB₁ : Nat.card (blockInducedGroup G B₁.1) = 4 :=
    card_blockInducedGroup_asympBlock (by decide : 0 < 4) H 0
  have hcardN : Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) = 4 ^ 4 :=
    card_partitionKernel_asympBlockPartition (by decide : 0 < 4) H
  have hlt2 :
      ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
        (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) * ((16 : ℚ) + 3) < 1 := by
    rw [hcardB₁, hcardN]
    norm_num
  have hlt1 :
      (3 * (16 : ℚ)) / (Nat.card G : ℚ) +
        ((Nat.card (blockInducedGroup G B₁.1) : ℚ) /
          (Nat.card (partitionKernel G ℬ.toInvariantBlockSystem) : ℚ)) *
          (((Nat.card ↥ℬ.blocks : ℚ) * (16 : ℚ)) /
            (Nat.card (partitionInducedGroup G ℬ.toInvariantBlockSystem) : ℚ)) < 1 := by
    have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have heq := repElem_card_of_isTransitiveOnBlocks (by decide : 0 < 16) ℬ htrans B₁
    have hle := repElem_card_le_of_isPretransitive (by decide : 0 < 16) ℬ B₁
    rw [heq] at hle
    nlinarith
  refine ⟨hpre, not_isPreprimitive_asympGroup (by decide) (by decide) H, htrans, ?_,
    hcardB₁, le_of_eq hcardN.symm, hlt1, hlt2,
    card_lt_two_mul_of_isPretransitive (by decide : 0 < 16) ℬ B₁ hlt2,
    ⟨invariantBlockSystemRepEquiv ℬ.toInvariantBlockSystem⟩⟩
  refine ⟨?_, ?_⟩
  · change 1 < Nat.card (asympBlock (k := 4) 0)
    rw [card_asympBlock]
    decide
  · change 1 < Nat.card ↥(asympBlockPartition (by decide : 0 < 4) H).blocks
    rw [card_asympBlockPartition_blocks]
    decide

end AsymptoticFamily

section TrivialSummary

/-- Summary for the trivial block system `{Set.univ}` (`main.tex:1352-1377`): its poset has
automorphism group isomorphic to `G` and cardinality `(n + 1)|G| + 3n > 3|G|` for all `n > 0`. -/
theorem trivial_rep_summary {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    Nonempty
        ((RepElem G (trivialBlockSystem hn G).toPartitions ≃o
            RepElem G (trivialBlockSystem hn G).toPartitions) ≃* G) ∧
      Nat.card (RepElem G (trivialBlockSystem hn G).toPartitions) =
        (n + 1) * Nat.card G + 3 * n ∧
      3 * Nat.card G < Nat.card (RepElem G (trivialBlockSystem hn G).toPartitions) := by
  refine ⟨⟨invariantBlockSystemRepEquiv (trivialBlockSystem hn G)⟩,
    repElem_card_trivial hn G, ?_⟩
  rw [repElem_card_trivial hn G]
  by_cases hn1 : n = 1
  · subst hn1
    have hsub : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
    have hG1 : Nat.card G = 1 := Nat.card_unique
    omega
  · have hn2 : 2 ≤ n := by omega
    nlinarith

end TrivialSummary

end Papers.arxiv_2308_10394
