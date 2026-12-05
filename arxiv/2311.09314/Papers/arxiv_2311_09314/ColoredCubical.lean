module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.ColoredNormalComplex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pseudo-Cubical and Cubical Characterization on `Σ^π`

Formalizes the second half of Section 3.2 of Clader, Damiolini, Eur, Huang, and Li,
*Multimatroids and Rational Curves with Cyclic Action* (`arXiv:2311.09314`, compiled source
`CDEHLV2.tex`): Lemma 3.8 (`lem:DMpseudocubical`, `eq:coeff`) characterizing pseudo-cubical and
cubical divisors on `Σ^π` via chain concavity and monotonicity, and Corollary 3.10
(`cor:NR23-application-Sr`) identifying `∫_{Σ^π} D(c)^n` with `volPi π hfib c`.

## Main declarations

- `cExt`, `IsChainConcaveMono`, `IsStrictChainConcaveMono`, `isChainConcaveMono_iff_steps`,
  `isStrictChainConcaveMono_iff_steps`.
- `starProjection_facePoint_of_subset`, `starProjection_mem_coneOf_of_subset`,
  `starProjection_mem_coneInterior_of_subset`, `facePoint_maxChain_eq_sum_eBar`,
  `facePoint_maxChain_eq_sum_ray`.
- `isPseudoCubical_coloredRealizedFan_iff`, `isCubical_coloredRealizedFan_iff`
  (`lem:DMpseudocubical`, `eq:coeff`).
- `divisorClass_hCoordEquiv_symm`, `coloredDeg_divisorClass_pow_eq_volPi`,
  `coloredDeg_divisorClass_pow_eq_volPi_of_isChainConcaveMono` (`cor:NR23-application-Sr`).
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan
open scoped InnerProductSpace

/-! ### 1. Chain Concavity and Monotonicity (`eq:coeff`) -/

section ChainConcaveMono

variable {E ι : Type*}

/-- Extension of `c : NonemptyColored π → ℝ` to all `ColoredFinset π` by `c(∅) = 0`. -/
def cExt {π : E → ι} (c : NonemptyColored π → ℝ) (S : ColoredFinset π) : ℝ :=
  if h : S.1.Nonempty then c ⟨S, h⟩ else 0

@[simp] theorem cExt_bot {π : E → ι} (c : NonemptyColored π → ℝ) : cExt c ⊥ = 0 := by
  simp [cExt]

@[simp] theorem cExt_of_nonempty {π : E → ι} (c : NonemptyColored π → ℝ) (S : NonemptyColored π) :
    cExt c S.1 = c S := by
  simp [cExt, S.2]

/-- The chain concavity and monotonicity inequalities (`eq:coeff`) characterizing pseudo-cubical
divisors on `Σ^π`. -/
def IsChainConcaveMono [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) (c : NonemptyColored π → ℝ) : Prop :=
  ∀ (σ : Finset (NonemptyColored π)) (hσ : σ ∈ maxChains π),
    (∀ i : ℕ, 1 ≤ i → i + 1 ≤ Fintype.card ι →
      cExt c (chainSet hσ (i - 1)) + cExt c (chainSet hσ (i + 1)) ≤
        2 * cExt c (chainSet hσ i)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card ι →
      cExt c (chainSet hσ (j - 1)) ≤ cExt c (chainSet hσ j))

/-- The strict chain concavity and monotonicity inequalities (`eq:coeff`) characterizing cubical
divisors on `Σ^π`. -/
def IsStrictChainConcaveMono [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) (c : NonemptyColored π → ℝ) : Prop :=
  ∀ (σ : Finset (NonemptyColored π)) (hσ : σ ∈ maxChains π),
    (∀ i : ℕ, 1 ≤ i → i + 1 ≤ Fintype.card ι →
      cExt c (chainSet hσ (i - 1)) + cExt c (chainSet hσ (i + 1)) <
        2 * cExt c (chainSet hσ i)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card ι →
      cExt c (chainSet hσ (j - 1)) < cExt c (chainSet hσ j))

private lemma exists_maxChain_containing_step [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} (hπ : Function.Surjective π)
    {S₀ S₁ : ColoredFinset π} (h01 : S₀ ≤ S₁) (hc1 : S₁.1.card = S₀.1.card + 1) :
    ∃ (σ : Finset (NonemptyColored π)) (hσ : σ ∈ maxChains π),
      chainSet hσ S₀.1.card = S₀ ∧ chainSet hσ S₁.1.card = S₁ := by
  have hS1ne : S₁.1.Nonempty := Finset.card_pos.mp (by omega)
  let N₁ : NonemptyColored π := ⟨S₁, hS1ne⟩
  by_cases hS0ne : S₀.1.Nonempty
  · let N₀ : NonemptyColored π := ⟨S₀, hS0ne⟩
    have hch : IsColoredChain π {N₀, N₁} := fun A hA B hB ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA' <;>
        rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Or.inl Finset.Subset.rfl
      · rw [Finset.mem_singleton.mp hB']; exact Or.inl h01
      · rw [Finset.mem_singleton.mp hA']; exact Or.inr h01
      · rw [Finset.mem_singleton.mp hA', Finset.mem_singleton.mp hB']
        exact Or.inl Finset.Subset.rfl
    obtain ⟨σ, hσch, hsub, hcard⟩ := hch.exists_maxChain hπ
    have hσ : σ ∈ maxChains π := mem_maxChains_iff.mpr ⟨hσch, hcard⟩
    refine ⟨σ, hσ, ?_, ?_⟩
    · have hpos0 : 1 ≤ S₀.1.card := Finset.card_pos.mpr hS0ne
      have hle0 : S₀.1.card ≤ Fintype.card ι := S₀.isColored.card_le
      have heq := chainMem_unique hσ (hsub (Finset.mem_insert_self N₀ {N₁}))
        (k := ⟨S₀.1.card - 1, by omega⟩) (by change S₀.1.card = (S₀.1.card - 1) + 1; omega)
      rw [show S₀.1.card = (S₀.1.card - 1) + 1 by omega, chainSet_succ hσ ⟨S₀.1.card - 1, by omega⟩]
      exact (congrArg Subtype.val heq).symm
    · have hle1 : S₁.1.card ≤ Fintype.card ι := S₁.isColored.card_le
      have heq := chainMem_unique hσ
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self N₁)))
        (k := ⟨S₁.1.card - 1, by omega⟩) (by change S₁.1.card = (S₁.1.card - 1) + 1; omega)
      rw [show S₁.1.card = (S₁.1.card - 1) + 1 by omega, chainSet_succ hσ ⟨S₁.1.card - 1, by omega⟩]
      exact (congrArg Subtype.val heq).symm
  · have hS0bot : S₀ = ⊥ := ColoredFinset.ext (Finset.not_nonempty_iff_eq_empty.mp hS0ne)
    obtain ⟨σ, hσch, hsub, hcard⟩ := (isColoredChain_singleton π N₁).exists_maxChain hπ
    have hσ : σ ∈ maxChains π := mem_maxChains_iff.mpr ⟨hσch, hcard⟩
    refine ⟨σ, hσ, ?_, ?_⟩
    · simp [hS0bot]
    · have hle1 : S₁.1.card ≤ Fintype.card ι := S₁.isColored.card_le
      have heq := chainMem_unique hσ (hsub (Finset.mem_singleton_self N₁))
        (k := ⟨S₁.1.card - 1, by omega⟩) (by change S₁.1.card = (S₁.1.card - 1) + 1; omega)
      rw [show S₁.1.card = (S₁.1.card - 1) + 1 by omega, chainSet_succ hσ ⟨S₁.1.card - 1, by omega⟩]
      exact (congrArg Subtype.val heq).symm

private lemma exists_maxChain_containing_triple [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} (hπ : Function.Surjective π)
    {S₀ S₁ S₂ : ColoredFinset π} (h01 : S₀ ≤ S₁) (h12 : S₁ ≤ S₂)
    (hc1 : S₁.1.card = S₀.1.card + 1) (hc2 : S₂.1.card = S₁.1.card + 1) :
    ∃ (σ : Finset (NonemptyColored π)) (hσ : σ ∈ maxChains π),
      chainSet hσ S₀.1.card = S₀ ∧ chainSet hσ S₁.1.card = S₁ ∧ chainSet hσ S₂.1.card = S₂ := by
  have hS1ne : S₁.1.Nonempty := Finset.card_pos.mp (by omega)
  have hS2ne : S₂.1.Nonempty := Finset.card_pos.mp (by omega)
  let N₁ : NonemptyColored π := ⟨S₁, hS1ne⟩
  let N₂ : NonemptyColored π := ⟨S₂, hS2ne⟩
  have hmk : ∀ (τ : Finset (NonemptyColored π)), IsColoredChain π τ → N₁ ∈ τ → N₂ ∈ τ →
      (∀ h0 : S₀.1.Nonempty, (⟨S₀, h0⟩ : NonemptyColored π) ∈ τ) →
      ∃ (σ : Finset (NonemptyColored π)) (hσ : σ ∈ maxChains π),
        chainSet hσ S₀.1.card = S₀ ∧ chainSet hσ S₁.1.card = S₁ ∧ chainSet hσ S₂.1.card = S₂ := by
    intro τ hτ h1 h2 h0
    obtain ⟨σ, hσch, hsub, hcard⟩ := hτ.exists_maxChain hπ
    have hσ : σ ∈ maxChains π := mem_maxChains_iff.mpr ⟨hσch, hcard⟩
    have hle1 : S₁.1.card ≤ Fintype.card ι := S₁.isColored.card_le
    have hle2 : S₂.1.card ≤ Fintype.card ι := S₂.isColored.card_le
    refine ⟨σ, hσ, ?_, ?_, ?_⟩
    · by_cases hS0ne : S₀.1.Nonempty
      · have hpos0 : 1 ≤ S₀.1.card := Finset.card_pos.mpr hS0ne
        have heq := chainMem_unique hσ (hsub (h0 hS0ne)) (k := ⟨S₀.1.card - 1, by omega⟩)
          (by change S₀.1.card = (S₀.1.card - 1) + 1; omega)
        rw [show S₀.1.card = (S₀.1.card - 1) + 1 by omega,
          chainSet_succ hσ ⟨S₀.1.card - 1, by omega⟩]
        exact (congrArg Subtype.val heq).symm
      · have hS0bot : S₀ = ⊥ := ColoredFinset.ext (Finset.not_nonempty_iff_eq_empty.mp hS0ne)
        simp [hS0bot]
    · have heq := chainMem_unique hσ (hsub h1) (k := ⟨S₁.1.card - 1, by omega⟩)
        (by change S₁.1.card = (S₁.1.card - 1) + 1; omega)
      rw [show S₁.1.card = (S₁.1.card - 1) + 1 by omega, chainSet_succ hσ ⟨S₁.1.card - 1, by omega⟩]
      exact (congrArg Subtype.val heq).symm
    · have heq := chainMem_unique hσ (hsub h2) (k := ⟨S₂.1.card - 1, by omega⟩)
        (by change S₂.1.card = (S₂.1.card - 1) + 1; omega)
      rw [show S₂.1.card = (S₂.1.card - 1) + 1 by omega, chainSet_succ hσ ⟨S₂.1.card - 1, by omega⟩]
      exact (congrArg Subtype.val heq).symm
  by_cases hS0ne : S₀.1.Nonempty
  · let N₀ : NonemptyColored π := ⟨S₀, hS0ne⟩
    refine hmk {N₀, N₁, N₂} (fun A hA B hB ↦ ?_) (by simp) (by simp) (fun _ ↦ by simp [N₀])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inl h01
    · exact Or.inl (h01.trans h12)
    · exact Or.inr h01
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inl h12
    · exact Or.inr (h01.trans h12)
    · exact Or.inr h12
    · exact Or.inl Finset.Subset.rfl
  · refine hmk {N₁, N₂} (fun A hA B hB ↦ ?_) (by simp) (by simp) (fun h ↦ absurd h hS0ne)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inl h12
    · exact Or.inr h12
    · exact Or.inl Finset.Subset.rfl

/-- Chain-free characterization of `IsChainConcaveMono` by consecutive-size triples and steps. -/
theorem isChainConcaveMono_iff_steps [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} (hπ : Function.Surjective π) (c : NonemptyColored π → ℝ) :
    IsChainConcaveMono π c ↔
      (∀ S₀ S₁ S₂ : ColoredFinset π, S₀ ≤ S₁ → S₁ ≤ S₂ →
        S₁.1.card = S₀.1.card + 1 → S₂.1.card = S₁.1.card + 1 →
        cExt c S₀ + cExt c S₂ ≤ 2 * cExt c S₁) ∧
      (∀ S₀ S₁ : ColoredFinset π, S₀ ≤ S₁ → S₁.1.card = S₀.1.card + 1 →
        cExt c S₀ ≤ cExt c S₁) := by
  constructor
  · intro hcm
    refine ⟨fun S₀ S₁ S₂ h01 h12 hc1 hc2 ↦ ?_, fun S₀ S₁ h01 hc1 ↦ ?_⟩
    · obtain ⟨σ, hσ, h0, h1, h2⟩ := exists_maxChain_containing_triple hπ h01 h12 hc1 hc2
      have hconc := (hcm σ hσ).1 S₁.1.card (by omega) (by rw [← hc2]; exact S₂.isColored.card_le)
      rwa [show S₁.1.card - 1 = S₀.1.card by omega, ← hc2, h0, h1, h2] at hconc
    · obtain ⟨σ, hσ, h0, h1⟩ := exists_maxChain_containing_step hπ h01 hc1
      have hmono := (hcm σ hσ).2 S₁.1.card (by omega) S₁.isColored.card_le
      rwa [show S₁.1.card - 1 = S₀.1.card by omega, h0, h1] at hmono
  · rintro ⟨hconc, hmono⟩ σ hσ
    refine ⟨fun i hi1 hi2 ↦ hconc _ _ _
        (chainSet_mono hσ (by omega) (by omega)) (chainSet_mono hσ (by omega) hi2)
        (by rw [chainSet_card hσ (by omega), chainSet_card hσ (by omega)]; omega)
        (by rw [chainSet_card hσ hi2, chainSet_card hσ (by omega)]),
      fun j hj1 hj2 ↦ hmono _ _ (chainSet_mono hσ (by omega) hj2)
        (by rw [chainSet_card hσ hj2, chainSet_card hσ (by omega)]; omega)⟩

/-- Chain-free characterization of `IsStrictChainConcaveMono` by consecutive-size triples and
steps. -/
theorem isStrictChainConcaveMono_iff_steps [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} (hπ : Function.Surjective π) (c : NonemptyColored π → ℝ) :
    IsStrictChainConcaveMono π c ↔
      (∀ S₀ S₁ S₂ : ColoredFinset π, S₀ ≤ S₁ → S₁ ≤ S₂ →
        S₁.1.card = S₀.1.card + 1 → S₂.1.card = S₁.1.card + 1 →
        cExt c S₀ + cExt c S₂ < 2 * cExt c S₁) ∧
      (∀ S₀ S₁ : ColoredFinset π, S₀ ≤ S₁ → S₁.1.card = S₀.1.card + 1 →
        cExt c S₀ < cExt c S₁) := by
  constructor
  · intro hcm
    refine ⟨fun S₀ S₁ S₂ h01 h12 hc1 hc2 ↦ ?_, fun S₀ S₁ h01 hc1 ↦ ?_⟩
    · obtain ⟨σ, hσ, h0, h1, h2⟩ := exists_maxChain_containing_triple hπ h01 h12 hc1 hc2
      have hconc := (hcm σ hσ).1 S₁.1.card (by omega) (by rw [← hc2]; exact S₂.isColored.card_le)
      rwa [show S₁.1.card - 1 = S₀.1.card by omega, ← hc2, h0, h1, h2] at hconc
    · obtain ⟨σ, hσ, h0, h1⟩ := exists_maxChain_containing_step hπ h01 hc1
      have hmono := (hcm σ hσ).2 S₁.1.card (by omega) S₁.isColored.card_le
      rwa [show S₁.1.card - 1 = S₀.1.card by omega, h0, h1] at hmono
  · rintro ⟨hconc, hmono⟩ σ hσ
    refine ⟨fun i hi1 hi2 ↦ hconc _ _ _
        (chainSet_mono hσ (by omega) (by omega)) (chainSet_mono hσ (by omega) hi2)
        (by rw [chainSet_card hσ (by omega), chainSet_card hσ (by omega)]; omega)
        (by rw [chainSet_card hσ hi2, chainSet_card hσ (by omega)]),
      fun j hj1 hj2 ↦ hmono _ _ (chainSet_mono hσ (by omega) hj2)
        (by rw [chainSet_card hσ hj2, chainSet_card hσ (by omega)]; omega)⟩

end ChainConcaveMono

/-! ### 2. Projections and Lemma 3.8 (`lem:DMpseudocubical`) -/

section Lemma38

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- For any subcone `τ ⊆ σ`, orthogonal projection onto `coneSpan τ` maps `facePoint hσ c` to
`facePoint hτ c`. -/
theorem starProjection_facePoint_of_subset (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ τ : Finset (NonemptyColored π)} (hσ : σ ∈ (coloredRealizedFan π hfib).fan.cones)
    (hτσ : τ ⊆ σ) [((coloredRealizedFan π hfib).coneSpan τ).HasOrthogonalProjection]
    (c : NonemptyColored π → ℝ) :
    ((coloredRealizedFan π hfib).coneSpan τ).starProjection
        ((coloredRealizedFan π hfib).facePoint hσ c) =
      (coloredRealizedFan π hfib).facePoint ((coloredRealizedFan π hfib).fan.down_closed hσ hτσ)
        c := by
  let F := coloredRealizedFan π hfib
  refine F.eq_facePoint_of_mem_coneSpan (F.fan.down_closed hσ hτσ)
    ((F.coneSpan τ).starProjection_apply_mem _) fun S hSτ ↦ ?_
  have hSspan : F.ray S ∈ F.coneSpan τ := Submodule.subset_span ⟨⟨S, hSτ⟩, rfl⟩
  have h0 : ⟪F.facePoint hσ c - (F.coneSpan τ).starProjection (F.facePoint hσ c), F.ray S⟫_ℝ = 0 :=
    (F.coneSpan τ).starProjection_inner_eq_zero _ _ hSspan
  rw [inner_sub_left, F.inner_facePoint_ray hσ c (hτσ hSτ), sub_eq_zero] at h0
  exact h0.symm

private lemma starProjection_cone_aux (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ τ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π) (hτσ : τ ⊆ σ)
    [((coloredRealizedFan π hfib).coneSpan τ).HasOrthogonalProjection]
    {m : NpiSpace π hfib} (c : ↥σ → ℝ) (hm : m = ∑ S : ↥σ, c S • eBarSet π hfib S.1.1.1) :
    ∃ γ : ↥τ → ℝ,
      ((coloredRealizedFan π hfib).coneSpan τ).starProjection m =
        ∑ S : ↥τ, γ S • eBarSet π hfib S.1.1.1 ∧
      ((∀ S, 0 ≤ c S) → ∀ S, 0 ≤ γ S) ∧
      ((∀ S, 0 < c S) → ∀ S, 0 < γ S) := by
  let F := coloredRealizedFan π hfib
  by_cases hτ0 : τ = ∅
  · subst hτ0
    have hbot : F.coneSpan ∅ = ⊥ := by
      change Submodule.span ℝ (Set.range fun v : ↥(∅ : Finset (NonemptyColored π)) ↦ _) = ⊥
      rw [Set.range_eq_empty, Submodule.span_empty]
    have hP0 : (F.coneSpan ∅).starProjection m = 0 := by
      have hm_mem := (F.coneSpan ∅).starProjection_apply_mem m
      exact (Submodule.mem_bot ℝ).mp (hbot ▸ hm_mem)
    exact ⟨fun S ↦ False.elim (Finset.notMem_empty S.1 S.2), by rw [hP0]; simp,
      fun _ S ↦ False.elim (Finset.notMem_empty S.1 S.2),
      fun _ S ↦ False.elim (Finset.notMem_empty S.1 S.2)⟩
  · let n := Fintype.card ι
    let eσ : Fin n ≃ ↥σ := chainMemEquiv hσ
    let I : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ (eσ r).1 ∈ τ
    let k := I.card
    let idx : Fin k ↪o Fin n := I.orderEmbOfFin rfl
    have hidx_mem : ∀ p : Fin k, (eσ (idx p)).1 ∈ τ := fun p ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I rfl p)).2
    have hIcard : k = τ.card := by
      have hbij : I.card = τ.card := Finset.card_bij
        (fun r _ ↦ (eσ r).1) (fun r hr ↦ (Finset.mem_filter.mp hr).2)
        (fun r₁ _ r₂ _ h ↦ eσ.injective (Subtype.ext h))
        (fun S hS ↦ ⟨eσ.symm ⟨S, hτσ hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hS]⟩, by simp⟩)
      exact hbij
    let eτ : Fin k ≃ ↥τ := Equiv.ofBijective (fun p ↦ ⟨(eσ (idx p)).1, hidx_mem p⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun p₁ p₂ h ↦ idx.injective (eσ.injective (Subtype.ext (congrArg (fun x : ↥τ ↦ x.1) h))),
          by simp [hIcard]⟩)
    let s : ℕ → ℕ := fun p ↦ if hp : 1 ≤ p ∧ p ≤ k then (idx ⟨p - 1, by omega⟩).1 + 1 else 0
    have hs_zero : s 0 = 0 := by simp [s]
    have hs_succ : ∀ p : Fin k, s (p.1 + 1) = (idx p).1 + 1 := fun p ↦ by
      have hp : 1 ≤ p.1 + 1 ∧ p.1 + 1 ≤ k := ⟨Nat.succ_pos _, p.2⟩
      simp [s, hp]
    have hs_strict : ∀ p : Fin k, s p.1 < s (p.1 + 1) := fun p ↦ by
      rw [hs_succ p]
      cases hp : p.1 with
      | zero => rw [hs_zero]; omega
      | succ q =>
        have hlt : idx ⟨q, by omega⟩ < idx p := idx.strictMono (by simp [Fin.lt_def, hp])
        rw [hs_succ ⟨q, by omega⟩]; exact Nat.succ_lt_succ hlt
    let B : Fin k → Finset (Fin n) := fun p ↦
      Finset.univ.filter fun r : Fin n ↦ s p.1 ≤ r.1 ∧ r.1 < s (p.1 + 1)
    have hB_ne : ∀ p : Fin k, (B p).Nonempty := fun p ↦ ⟨idx p, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [hs_succ p]; omega⟩
      have := hs_strict p; rw [hs_succ p] at this; omega⟩
    have hB_pos : ∀ p : Fin k, (0 : ℝ) < ((B p).card : ℝ) := fun p ↦
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hB_ne p))
    have hB_disj : ∀ p q : Fin k, p ≠ q → Disjoint (B p) (B q) := by
      intro p q hpq
      rw [Finset.disjoint_left]; intro r hrp hrq
      obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hrp).2
      obtain ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hrq).2
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have hle : s (p.1 + 1) ≤ s q.1 := by
          have hqpos : 1 ≤ q.1 := by omega
          rw [hs_succ p, show q.1 = (q.1 - 1) + 1 by omega, hs_succ ⟨q.1 - 1, by omega⟩]
          have : p ≤ ⟨q.1 - 1, by omega⟩ := by simp [Fin.le_def]; omega
          exact Nat.succ_le_succ (idx.monotone this)
        omega
      · have hle : s (q.1 + 1) ≤ s p.1 := by
          have hppos : 1 ≤ p.1 := by omega
          rw [hs_succ q, show p.1 = (p.1 - 1) + 1 by omega, hs_succ ⟨p.1 - 1, by omega⟩]
          have : q ≤ ⟨p.1 - 1, by omega⟩ := by simp [Fin.le_def]; omega
          exact Nat.succ_le_succ (idx.monotone this)
        omega
    let j : Fin n → E := chainElem hσ
    let Ttop : ColoredFinset π := chainSet hσ n
    have hj_mem : ∀ r : Fin n, j r ∈ Ttop.1 := fun r ↦
      chainSet_mono hσ r.2 le_rfl (chainElem_mem_succ hσ r)
    have hj_orth : ∀ r₁ r₂ : Fin n, ⟪eBar π hfib (j r₁), eBar π hfib (j r₂)⟫_ℝ =
        if r₁ = r₂ then 1 else 0 := fun r₁ r₂ ↦ by
      by_cases h : r₁ = r₂
      · subst h; simp only [ite_true]; exact inner_eBar_self π hfib (j r₁)
      · simp only [h, ite_false]
        exact inner_eBar_of_ne_color π hfib fun hπ ↦
          h (chainElem_injective hσ (Ttop.isColored (hj_mem r₁) (hj_mem r₂) hπ))
    let w : Fin k → NpiSpace π hfib := fun p ↦ ∑ r ∈ B p, eBar π hfib (j r)
    have hw_inner : ∀ p q : Fin k, ⟪w p, w q⟫_ℝ = if p = q then ((B p).card : ℝ) else 0 := by
      intro p q
      dsimp only [w]; rw [sum_inner]
      by_cases hpq : p = q
      · subst hpq; simp only [ite_true]
        calc ∑ r ∈ B p, ⟪eBar π hfib (j r), ∑ t ∈ B p, eBar π hfib (j t)⟫_ℝ
            = ∑ r ∈ B p, (1 : ℝ) := Finset.sum_congr rfl fun r hr ↦ by
                rw [inner_sum, Finset.sum_eq_single r (fun t _ hne ↦ by simp [hj_orth, hne.symm])
                  (fun h ↦ absurd hr h), inner_eBar_self]
          _ = ((B p).card : ℝ) := by simp
      · simp only [hpq, ite_false]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [inner_sum]; exact Finset.sum_eq_zero fun t ht ↦ by
            have hne : r ≠ t := fun h ↦
              Finset.disjoint_left.mp (hB_disj p q hpq) hr (h ▸ ht)
            simp [hj_orth, hne]
    have hray_eq : ∀ p : Fin k, F.ray (eτ p).1 = ∑ q : Fin k with q ≤ p, w q := fun p ↦ by
      change eBarSet π hfib (chainMem hσ (idx p)).1.1 = _
      rw [eBarSet_eq_sum, chainMem_eq_image_chainElem hσ (idx p),
        Finset.sum_image (fun a _ b _ h ↦ chainElem_injective hσ h)]
      dsimp only [w]
      rw [← Finset.sum_biUnion (fun q₁ _ q₂ _ hne ↦ hB_disj q₁ q₂ hne)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, B]
      constructor
      · intro hr
        have hlex : r.1 < s (p.1 + 1) := by rw [hs_succ p]; exact Nat.lt_succ_of_le hr
        have hex : (Finset.univ.filter fun q : Fin k ↦ r.1 < s (q.1 + 1)).Nonempty :=
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlex⟩⟩
        let q := (Finset.univ.filter fun q : Fin k ↦ r.1 < s (q.1 + 1)).min' hex
        have hqp : q ≤ p := Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlex⟩)
        have hqhi : r.1 < s (q.1 + 1) := (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
        have hqlo : s q.1 ≤ r.1 := by
          cases hq0 : q.1 with
          | zero => rw [hs_zero]; exact Nat.zero_le _
          | succ m =>
            by_contra hlt; push Not at hlt
            let q' : Fin k := ⟨m, by omega⟩
            have hle' := Finset.min'_le (Finset.univ.filter fun q : Fin k ↦ r.1 < s (q.1 + 1)) q'
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show r.1 < s (q'.1 + 1) from hlt⟩)
            have : q.1 ≤ m := hle'
            omega
        exact ⟨q, hqp, hqlo, hqhi⟩
      · rintro ⟨q, hqp, _, hqhi⟩
        rw [hs_succ q] at hqhi
        exact (Nat.le_of_lt_succ hqhi).trans (idx.monotone hqp)
    have hspan_eq : F.coneSpan τ = Submodule.span ℝ (Set.range w) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨S, rfl⟩
        obtain ⟨p, rfl⟩ := eτ.surjective S
        change F.ray (eτ p).1 ∈ _
        rw [hray_eq p]
        exact Submodule.sum_mem _ fun q _ ↦ Submodule.subset_span ⟨q, rfl⟩
      · rintro _ ⟨p, rfl⟩
        cases hp : p.1 with
        | zero =>
          have h0 : w p = F.ray (eτ p).1 := by
            rw [hray_eq p, show Finset.univ.filter (fun q : Fin k ↦ q ≤ p) = {p} by
              ext q; simp [Fin.le_def, Fin.ext_iff, hp], Finset.sum_singleton]
          rw [h0]; exact Submodule.subset_span ⟨eτ p, rfl⟩
        | succ m =>
          let pm : Fin k := ⟨m, by omega⟩
          have hdiff : w p = F.ray (eτ p).1 - F.ray (eτ pm).1 := by
            rw [hray_eq p, hray_eq pm]
            have hfil : Finset.univ.filter (fun q : Fin k ↦ q ≤ p) =
                insert p (Finset.univ.filter (fun q : Fin k ↦ q ≤ pm)) := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.le_def, Fin.ext_iff, pm]; omega
            have hnot : p ∉ Finset.univ.filter (fun q : Fin k ↦ q ≤ pm) := by
              simp [Fin.le_def, pm, hp]
            rw [hfil, Finset.sum_insert hnot, add_sub_cancel_right]
          rw [hdiff]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨eτ p, rfl⟩)
            (Submodule.subset_span ⟨eτ pm, rfl⟩)
    let β : Fin k → ℝ := fun p ↦ ⟪m, w p⟫_ℝ / ((B p).card : ℝ)
    have hproj_eq : (F.coneSpan τ).starProjection m = ∑ p : Fin k, β p • w p := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (hspan_eq.symm ▸ Submodule.sum_mem _ fun p _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)) fun u hu ↦ ?_
      rw [hspan_eq] at hu
      refine Submodule.span_induction
        (fun _ ⟨q, hEq⟩ ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hu
      rw [← hEq, inner_sub_left, sum_inner]
      simp_rw [real_inner_smul_left, hw_inner, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ q]
      simp only [Finset.mem_univ, ite_true, β, div_mul_cancel₀ _ (hB_pos q).ne', sub_self]
    let γf : Fin k → ℝ := fun p ↦
      if hp : p.1 + 1 < k then β p - β ⟨p.1 + 1, hp⟩ else β p
    have hproj_ray : (F.coneSpan τ).starProjection m = ∑ S : ↥τ, γf (eτ.symm S) • F.ray S.1 := by
      rw [hproj_eq, ← eτ.sum_comp]
      simp_rw [Equiv.symm_apply_apply, hray_eq, sum_smul_prefix_eq_sum_tail]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [sum_tail_diff_fin β p]
    let Stail : Fin n → ℝ := fun t ↦ ∑ r : Fin n with t ≤ r, c (eσ r)
    have hm_j : ∀ t : Fin n, ⟪m, eBar π hfib (j t)⟫_ℝ = Stail t := fun t ↦ by
      rw [hm, sum_inner, ← eσ.sum_comp]
      have hterm : ∀ r : Fin n, ⟪c (eσ r) • eBarSet π hfib (eσ r).1.1.1, eBar π hfib (j t)⟫_ℝ =
          if t ≤ r then c (eσ r) else 0 := fun r ↦ by
        have hsub_r : (eσ r).1.1.1 ⊆ Ttop.1 := by
          have h1 : chainSet hσ (r.1 + 1) ≤ Ttop := chainSet_mono hσ r.2 le_rfl
          rw [chainSet_succ hσ r, ColoredFinset.le_iff] at h1
          exact h1
        rw [real_inner_smul_left, inner_eBarSet_eBar_of_subset π hfib hsub_r (hj_mem t)]
        have hmem_iff : j t ∈ (eσ r).1.1.1 ↔ t ≤ r := by
          change chainElem hσ t ∈ (chainMem hσ r).1.1 ↔ t ≤ r
          rw [chainMem_eq_image_chainElem hσ r, Finset.mem_image]
          exact ⟨fun ⟨i, hi, hEq⟩ ↦ (chainElem_injective hσ hEq) ▸ (Finset.mem_filter.mp hi).2,
            fun htr ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, rfl⟩⟩
        by_cases htr : t ≤ r
        · have hm' : j t ∈ (eσ r).1.1.1 := hmem_iff.mpr htr
          simp only [htr, hm', ↓reduceIte, mul_one]
        · have hm' : j t ∉ (eσ r).1.1.1 := fun h ↦ htr (hmem_iff.mp h)
          simp only [htr, hm', ↓reduceIte, mul_zero]
      simp_rw [hterm]
      dsimp only [Stail]
      rw [Finset.sum_filter]
    have hβ_eq : ∀ p : Fin k, β p = (∑ t ∈ B p, Stail t) / ((B p).card : ℝ) := fun p ↦ by
      dsimp only [β, w]; rw [inner_sum]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ hm_j t
    have hdiff_id : ∀ (p : Fin k) (hp : p.1 + 1 < k),
        ((B p).card : ℝ) * ((B ⟨p.1 + 1, hp⟩).card : ℝ) * (β p - β ⟨p.1 + 1, hp⟩) =
          ∑ t ∈ B p, ∑ u ∈ B ⟨p.1 + 1, hp⟩, (Stail t - Stail u) := fun p hp ↦ by
      let p' : Fin k := ⟨p.1 + 1, hp⟩
      rw [hβ_eq p, hβ_eq p']
      have hpa : ((B p).card : ℝ) ≠ 0 := (hB_pos p).ne'
      have hpb : ((B p').card : ℝ) ≠ 0 := (hB_pos p').ne'
      calc ((B p).card : ℝ) * ((B p').card : ℝ) *
            ((∑ t ∈ B p, Stail t) / ((B p).card : ℝ) - (∑ u ∈ B p', Stail u) / ((B p').card : ℝ))
          = ((B p').card : ℝ) * (∑ t ∈ B p, Stail t) -
              ((B p).card : ℝ) * (∑ u ∈ B p', Stail u) := by field_simp
        _ = (∑ t ∈ B p, ∑ _u ∈ B p', Stail t) - (∑ _t ∈ B p, ∑ u ∈ B p', Stail u) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ = ∑ t ∈ B p, ∑ u ∈ B p', (Stail t - Stail u) := by
            simp_rw [← Finset.sum_sub_distrib]
    have htu_lt : ∀ (p : Fin k) (hp : p.1 + 1 < k),
        ∀ t ∈ B p, ∀ u ∈ B ⟨p.1 + 1, hp⟩, t < u := fun p hp t ht u hu ↦ by
      have ht' := (Finset.mem_filter.mp ht).2.2
      have hu' := (Finset.mem_filter.mp hu).2.1
      exact Fin.lt_def.mpr (lt_of_lt_of_le ht' hu')
    refine ⟨fun S ↦ γf (eτ.symm S), hproj_ray, fun hc S ↦ ?_, fun hc S ↦ ?_⟩
    · let p := eτ.symm S; dsimp only [γf]; split_ifs with hp
      · have hsum_nn : 0 ≤ ∑ t ∈ B p, ∑ u ∈ B ⟨p.1 + 1, hp⟩, (Stail t - Stail u) :=
          Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun u hu ↦ sub_nonneg.mpr
            (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (htu_lt p hp t ht u hu).le.trans (Finset.mem_filter.mp hr).2⟩)
              fun r _ _ ↦ hc _)
        rw [← hdiff_id p hp] at hsum_nn
        exact nonneg_of_mul_nonneg_right hsum_nn (mul_pos (hB_pos p) (hB_pos ⟨p.1 + 1, hp⟩))
      · rw [hβ_eq p]
        exact div_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun r _ ↦ hc _)
          (hB_pos p).le
    · let p := eτ.symm S; dsimp only [γf]; split_ifs with hp
      · have hsum_pos : 0 < ∑ t ∈ B p, ∑ u ∈ B ⟨p.1 + 1, hp⟩, (Stail t - Stail u) := by
          refine Finset.sum_pos (fun t ht ↦ Finset.sum_pos (fun u hu ↦ ?_) (hB_ne _)) (hB_ne p)
          have hlt := htu_lt p hp t ht u hu
          have hsub : Finset.univ.filter (fun r : Fin n ↦ u ≤ r) ⊆
              Finset.univ.filter (fun r : Fin n ↦ t ≤ r) := fun r hr ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le.trans (Finset.mem_filter.mp hr).2⟩
          have ht_in : t ∈ (Finset.univ.filter (fun r : Fin n ↦ t ≤ r)) \
              (Finset.univ.filter (fun r : Fin n ↦ u ≤ r)) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
              fun h ↦ not_le.mpr hlt (Finset.mem_filter.mp h).2⟩
          have hdiff_eq : Stail t - Stail u =
              ∑ r ∈ (Finset.univ.filter (fun r : Fin n ↦ t ≤ r)) \
                (Finset.univ.filter (fun r : Fin n ↦ u ≤ r)), c (eσ r) :=
            eq_sub_of_add_eq (Finset.sum_sdiff hsub) |>.symm
          rw [hdiff_eq]
          exact Finset.sum_pos (fun r _ ↦ hc _) ⟨t, ht_in⟩
        rw [← hdiff_id p hp] at hsum_pos
        exact pos_of_mul_pos_right hsum_pos (mul_pos (hB_pos p) (hB_pos ⟨p.1 + 1, hp⟩)).le
      · rw [hβ_eq p]
        refine div_pos (Finset.sum_pos (fun t _ ↦ Finset.sum_pos (fun r _ ↦ hc _)
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) (hB_ne p)) (hB_pos p)

/-- Orthogonal projection from a maximal cone `σ` onto `coneSpan τ` (`τ ⊆ σ`) sends `coneOf σ` into
`coneOf τ` (proof of Lemma 3.8). -/
theorem starProjection_mem_coneOf_of_subset (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ τ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π) (hτσ : τ ⊆ σ)
    [((coloredRealizedFan π hfib).coneSpan τ).HasOrthogonalProjection]
    {m : NpiSpace π hfib} (hm : m ∈ (coloredRealizedFan π hfib).coneOf σ) :
    ((coloredRealizedFan π hfib).coneSpan τ).starProjection m ∈
      (coloredRealizedFan π hfib).coneOf τ := by
  obtain ⟨c, hc, rfl⟩ := hm
  obtain ⟨γ, hEq, hnn, _⟩ := starProjection_cone_aux π hfib hσ hτσ c rfl
  exact ⟨γ, hnn hc, hEq⟩

/-- Orthogonal projection from a maximal cone `σ` onto `coneSpan τ` (`τ ⊆ σ`) sends
`coneInterior σ` into `coneInterior τ` (proof of Lemma 3.8). -/
theorem starProjection_mem_coneInterior_of_subset (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {σ τ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (hτσ : τ ⊆ σ)
    [((coloredRealizedFan π hfib).coneSpan τ).HasOrthogonalProjection]
    {m : NpiSpace π hfib} (hm : m ∈ (coloredRealizedFan π hfib).coneInterior σ) :
    ((coloredRealizedFan π hfib).coneSpan τ).starProjection m ∈
      (coloredRealizedFan π hfib).coneInterior τ := by
  obtain ⟨c, hc, rfl⟩ := hm
  obtain ⟨γ, hEq, _, hpos⟩ := starProjection_cone_aux π hfib hσ hτσ c rfl
  exact ⟨γ, hpos hc, hEq⟩

/-- Explicit expansion of the face point of a maximal chain `σ` in the orthonormal basis
`{ē_{j_1}, …, ē_{j_n}}` (proof of Lemma 3.8). -/
theorem facePoint_maxChain_eq_sum_eBar (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π) (c : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).facePoint
        ((mem_coloredFan_cones_iff π hfib).mpr (mem_maxChains_iff.mp hσ).1) c =
      ∑ k : Fin (Fintype.card ι),
        (cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)) •
          eBar π hfib (chainElem hσ k) := by
  let F := coloredRealizedFan π hfib
  let n := Fintype.card ι
  let eσ := chainMemEquiv hσ
  let d : Fin n → ℝ := fun k ↦ cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)
  let α : Fin n → ℝ := fun k ↦ if hk : k.1 + 1 < n then d k - d ⟨k.1 + 1, hk⟩ else d k
  have hsum_eq : ∑ k : Fin n, α k • F.ray (eσ k).1 =
      ∑ i : Fin n, d i • eBar π hfib (chainElem hσ i) := by
    have hray : ∀ k : Fin n, F.ray (eσ k).1 =
        ∑ i : Fin n with i ≤ k, eBar π hfib (chainElem hσ i) := fun k ↦ by
      change eBarSet π hfib (chainMem hσ k).1.1 = _
      rw [eBarSet_eq_sum, chainMem_eq_image_chainElem hσ k,
        Finset.sum_image (fun a _ b _ h ↦ chainElem_injective hσ h)]
    simp_rw [hray, sum_smul_prefix_eq_sum_tail]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_tail_diff_fin d i]
  have hmem : ∑ i : Fin n, d i • eBar π hfib (chainElem hσ i) ∈ F.coneSpan σ := by
    rw [← hsum_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨eσ k, rfl⟩)
  refine (F.eq_facePoint_of_mem_coneSpan
    ((mem_coloredFan_cones_iff π hfib).mpr (mem_maxChains_iff.mp hσ).1) hmem fun S hS ↦ ?_).symm
  obtain ⟨r, hr⟩ := eσ.surjective ⟨S, hS⟩
  have hSr : S = chainMem hσ r := (congrArg Subtype.val hr).symm
  rw [hSr]; change ⟪∑ i : Fin n, d i • eBar π hfib (chainElem hσ i),
    eBarSet π hfib (chainMem hσ r).1.1⟫_ℝ = c (chainMem hσ r)
  let Ttop := chainSet hσ n
  have hmem_top : ∀ i : Fin n, chainElem hσ i ∈ Ttop.1 := fun i ↦
    chainSet_mono hσ i.2 le_rfl (chainElem_mem_succ hσ i)
  rw [sum_inner]
  have hterm : ∀ i : Fin n,
      ⟪d i • eBar π hfib (chainElem hσ i), eBarSet π hfib (chainMem hσ r).1.1⟫_ℝ =
        if i.1 < r.1 + 1 then d i else 0 := fun i ↦ by
    rw [real_inner_smul_left, real_inner_comm,
      inner_eBarSet_eBar_of_subset π hfib (by
        have := chainSet_mono hσ r.2 le_rfl; rwa [chainSet_succ hσ r] at this) (hmem_top i)]
    have hmem_iff : chainElem hσ i ∈ (chainMem hσ r).1.1 ↔ i.1 < r.1 + 1 := by
      rw [chainMem_eq_image_chainElem hσ r, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hEq⟩ ↦ (chainElem_injective hσ hEq) ▸
          Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2,
        fun hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hi⟩, rfl⟩⟩
    by_cases hlt : i.1 < r.1 + 1
    · have hm' : chainElem hσ i ∈ (chainMem hσ r).1.1 := hmem_iff.mpr hlt
      simp only [hlt, hm', ↓reduceIte, mul_one]
    · have hm' : chainElem hσ i ∉ (chainMem hσ r).1.1 := fun h ↦ hlt (hmem_iff.mp h)
      simp only [hlt, hm', ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter,
    sum_prefix_succ_sub (fun m ↦ cExt c (chainSet hσ m)) (r.1 + 1) r.2,
    chainSet_zero, cExt_bot, sub_zero, chainSet_succ hσ r, cExt_of_nonempty]

/-- Explicit expansion of the face point of a maximal chain `σ` in the ray basis
`{ē_S | S ∈ σ}` (proof of Lemma 3.8). -/
theorem facePoint_maxChain_eq_sum_ray (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π) (c : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).facePoint
        ((mem_coloredFan_cones_iff π hfib).mpr (mem_maxChains_iff.mp hσ).1) c =
      ∑ k : Fin (Fintype.card ι),
        (if _hk : k.1 + 1 < Fintype.card ι then
            2 * cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1) -
              cExt c (chainSet hσ (k.1 + 2))
          else
            cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)) •
          (coloredRealizedFan π hfib).ray (chainMem hσ k) := by
  rw [facePoint_maxChain_eq_sum_eBar π hfib hσ c]
  let n := Fintype.card ι
  let d : Fin n → ℝ := fun k ↦ cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)
  have hcoef : ∀ k : Fin n,
      (if _hk : k.1 + 1 < n then
          2 * cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1) -
            cExt c (chainSet hσ (k.1 + 2))
        else
          cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)) =
        if hk : k.1 + 1 < n then d k - d ⟨k.1 + 1, hk⟩ else d k := fun k ↦ by
    by_cases hk : k.1 + 1 < n
    · simp only [hk, ↓reduceDIte, d]; ring
    · simp only [hk, ↓reduceDIte, d]
  have hray : ∀ k : Fin n, (coloredRealizedFan π hfib).ray (chainMem hσ k) =
      ∑ i : Fin n with i ≤ k, eBar π hfib (chainElem hσ i) := fun k ↦ by
    change eBarSet π hfib (chainMem hσ k).1.1 = _
    rw [eBarSet_eq_sum, chainMem_eq_image_chainElem hσ k,
      Finset.sum_image (fun a _ b _ h ↦ chainElem_injective hσ h)]
  dsimp only [n] at hcoef hray
  simp_rw [hcoef, hray, sum_smul_prefix_eq_sum_tail]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_tail_diff_fin d i]

private lemma maxChain_ray_coeff_unique (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    (α : Fin (Fintype.card ι) → ℝ) (β : ↥σ → ℝ)
    (hEq : ∑ k : Fin (Fintype.card ι), α k • (coloredRealizedFan π hfib).ray (chainMem hσ k) =
      ∑ S : ↥σ, β S • (coloredRealizedFan π hfib).ray S.1) :
    ∀ k : Fin (Fintype.card ι), α k = β (chainMemEquiv hσ k) := by
  let eσ := chainMemEquiv hσ
  have hsub : ∑ S : ↥σ, (α (eσ.symm S) - β S) • (coloredRealizedFan π hfib).ray S.1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [← eσ.sum_comp (fun S ↦ α (eσ.symm S) • (coloredRealizedFan π hfib).ray S.1)]
    simp_rw [Equiv.symm_apply_apply]
    change (∑ k, α k • (coloredRealizedFan π hfib).ray (chainMem hσ k)) -
      (∑ S : ↥σ, β S • (coloredRealizedFan π hfib).ray S.1) = 0
    rw [hEq, sub_self]
  have h0 := Fintype.linearIndependent_iff.mp
    ((coloredRealizedFan π hfib).cone_linIndep σ
      ((mem_coloredFan_cones_iff π hfib).mpr (mem_maxChains_iff.mp hσ).1)) _ hsub
  intro k; have := h0 (eσ k); simp only [Equiv.symm_apply_apply, sub_eq_zero] at this; exact this

/-- **Lemma 3.8 (`lem:DMpseudocubical`, pseudo-cubical part)**: a divisor `c` on the `π`-colored
fan `Σ^π` is pseudo-cubical if and only if it satisfies the chain concavity and monotonicity
inequalities `IsChainConcaveMono π c` (`eq:coeff`). -/
theorem isPseudoCubical_coloredRealizedFan_iff (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (c : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).IsPseudoCubical c ↔ IsChainConcaveMono π c := by
  let F := coloredRealizedFan π hfib
  rw [F.isPseudoCubical_iff_facePoint_mem_coneOf]
  let n := Fintype.card ι
  constructor
  · intro hpc σ hσ
    have hσc : σ ∈ F.fan.cones := (mem_coloredFan_cones_iff π hfib).mpr (mem_maxChains_iff.mp hσ).1
    obtain ⟨β, hβnn, hβEq⟩ := hpc σ hσc
    rw [facePoint_maxChain_eq_sum_ray π hfib hσ c] at hβEq
    have hcoef := maxChain_ray_coeff_unique π hfib hσ _ β hβEq
    have hαnn : ∀ k : Fin n,
        0 ≤ (if hk : k.1 + 1 < n then
            2 * cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1) -
              cExt c (chainSet hσ (k.1 + 2))
          else
            cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)) := fun k ↦
      hcoef k ▸ hβnn (chainMemEquiv hσ k)
    have hconc : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n →
        cExt c (chainSet hσ (i - 1)) + cExt c (chainSet hσ (i + 1)) ≤
          2 * cExt c (chainSet hσ i) := fun i hi1 hi2 ↦ by
      have hk := hαnn ⟨i - 1, by omega⟩
      have hlt : (i - 1) + 1 < n := by omega
      simp only [hlt, ↓reduceDIte] at hk
      rw [show (i - 1) + 1 = i by omega, show (i - 1) + 2 = i + 1 by omega] at hk; linarith
    refine ⟨hconc, fun j hj1 hj2 ↦ ?_⟩
    suffices h : ∀ d j, 1 ≤ j → j ≤ n → n - j = d →
        cExt c (chainSet hσ (j - 1)) ≤ cExt c (chainSet hσ j) from h (n - j) j hj1 hj2 rfl
    intro d; induction d with
    | zero =>
      intro j hj1 hj2 hd
      have hk := hαnn ⟨j - 1, by omega⟩
      have hnot : ¬ (j - 1) + 1 < n := by omega
      simp only [hnot, ↓reduceDIte] at hk
      rw [show (j - 1) + 1 = j by omega] at hk; linarith
    | succ d ih =>
      intro j hj1 hj2 hd
      have h1 := hconc j hj1 (by omega)
      have h2 := ih (j + 1) (by omega) (by omega) (by omega)
      rw [show j + 1 - 1 = j by omega] at h2; linarith
  · intro hcm τ hτ
    obtain ⟨σ, hσc, hτσ, hσcard⟩ := F.fan.pure hτ
    have hσ : σ ∈ maxChains π := mem_maxChains_iff.mpr
      ⟨(mem_coloredFan_cones_iff π hfib).mp hσc, hσcard⟩
    have : CompleteSpace (F.coneSpan τ) := FiniteDimensional.completeSpace ℝ _
    have hfp : F.facePoint hτ c = (F.coneSpan τ).starProjection (F.facePoint hσc c) :=
      (starProjection_facePoint_of_subset π hfib hσc hτσ c).symm
    rw [hfp]
    refine starProjection_mem_coneOf_of_subset π hfib hσ hτσ ?_
    let eσ := chainMemEquiv hσ
    let α : Fin n → ℝ := fun k ↦
      if hk : k.1 + 1 < n then
        2 * cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1) -
          cExt c (chainSet hσ (k.1 + 2))
      else
        cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)
    refine ⟨fun S ↦ α (eσ.symm S), fun S ↦ ?_, ?_⟩
    · let k := eσ.symm S; dsimp only [α]; split_ifs with hk
      · have h1 := (hcm σ hσ).1 (k.1 + 1) (Nat.succ_pos _) hk
        rw [Nat.add_sub_cancel] at h1; linarith
      · have h2 := (hcm σ hσ).2 (k.1 + 1) (Nat.succ_pos _) k.2
        rw [Nat.add_sub_cancel] at h2; linarith
    · rw [facePoint_maxChain_eq_sum_ray π hfib hσ c, ← eσ.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = α (eσ.symm (eσ k)) • (coloredRealizedFan π hfib).ray (eσ k).1
      rw [Equiv.symm_apply_apply]
      rfl

/-- **Lemma 3.8 (`lem:DMpseudocubical`, cubical part)**: a divisor `c` on the `π`-colored fan `Σ^π`
is cubical if and only if it satisfies the strict chain concavity and monotonicity inequalities
`IsStrictChainConcaveMono π c` (`eq:coeff`). -/
theorem isCubical_coloredRealizedFan_iff (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (c : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).IsCubical c ↔ IsStrictChainConcaveMono π c := by
  let F := coloredRealizedFan π hfib
  rw [F.isCubical_iff_facePoint_mem_coneInterior]
  let n := Fintype.card ι
  constructor
  · intro hc σ hσ
    have hσc : σ ∈ F.fan.cones := (mem_coloredFan_cones_iff π hfib).mpr (mem_maxChains_iff.mp hσ).1
    obtain ⟨β, hβpos, hβEq⟩ := hc σ hσc
    rw [facePoint_maxChain_eq_sum_ray π hfib hσ c] at hβEq
    have hcoef := maxChain_ray_coeff_unique π hfib hσ _ β hβEq
    have hαpos : ∀ k : Fin n,
        0 < (if hk : k.1 + 1 < n then
            2 * cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1) -
              cExt c (chainSet hσ (k.1 + 2))
          else
            cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)) := fun k ↦
      hcoef k ▸ hβpos (chainMemEquiv hσ k)
    have hconc : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n →
        cExt c (chainSet hσ (i - 1)) + cExt c (chainSet hσ (i + 1)) <
          2 * cExt c (chainSet hσ i) := fun i hi1 hi2 ↦ by
      have hk := hαpos ⟨i - 1, by omega⟩
      have hlt : (i - 1) + 1 < n := by omega
      simp only [hlt, ↓reduceDIte] at hk
      rw [show (i - 1) + 1 = i by omega, show (i - 1) + 2 = i + 1 by omega] at hk; linarith
    refine ⟨hconc, fun j hj1 hj2 ↦ ?_⟩
    suffices h : ∀ d j, 1 ≤ j → j ≤ n → n - j = d →
        cExt c (chainSet hσ (j - 1)) < cExt c (chainSet hσ j) from h (n - j) j hj1 hj2 rfl
    intro d; induction d with
    | zero =>
      intro j hj1 hj2 hd
      have hk := hαpos ⟨j - 1, by omega⟩
      have hnot : ¬ (j - 1) + 1 < n := by omega
      simp only [hnot, ↓reduceDIte] at hk
      rw [show (j - 1) + 1 = j by omega] at hk; linarith
    | succ d ih =>
      intro j hj1 hj2 hd
      have h1 := hconc j hj1 (by omega)
      have h2 := ih (j + 1) (by omega) (by omega) (by omega)
      rw [show j + 1 - 1 = j by omega] at h2; linarith
  · intro hcm τ hτ
    obtain ⟨σ, hσc, hτσ, hσcard⟩ := F.fan.pure hτ
    have hσ : σ ∈ maxChains π := mem_maxChains_iff.mpr
      ⟨(mem_coloredFan_cones_iff π hfib).mp hσc, hσcard⟩
    have : CompleteSpace (F.coneSpan τ) := FiniteDimensional.completeSpace ℝ _
    have hfp : F.facePoint hτ c = (F.coneSpan τ).starProjection (F.facePoint hσc c) :=
      (starProjection_facePoint_of_subset π hfib hσc hτσ c).symm
    rw [hfp]
    refine starProjection_mem_coneInterior_of_subset π hfib hσ hτσ ?_
    let eσ := chainMemEquiv hσ
    let α : Fin n → ℝ := fun k ↦
      if hk : k.1 + 1 < n then
        2 * cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1) -
          cExt c (chainSet hσ (k.1 + 2))
      else
        cExt c (chainSet hσ (k.1 + 1)) - cExt c (chainSet hσ k.1)
    refine ⟨fun S ↦ α (eσ.symm S), fun S ↦ ?_, ?_⟩
    · let k := eσ.symm S; dsimp only [α]; split_ifs with hk
      · have h1 := (hcm σ hσ).1 (k.1 + 1) (Nat.succ_pos _) hk
        rw [Nat.add_sub_cancel] at h1; linarith
      · have h2 := (hcm σ hσ).2 (k.1 + 1) (Nat.succ_pos _) k.2
        rw [Nat.add_sub_cancel] at h2; linarith
    · rw [facePoint_maxChain_eq_sum_ray π hfib hσ c, ← eσ.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = α (eσ.symm (eσ k)) • (coloredRealizedFan π hfib).ray (eσ k).1
      rw [Equiv.symm_apply_apply]
      rfl

end Lemma38

/-! ### 3. Corollary 3.10 (`cor:NR23-application-Sr`) -/

section Corollary310

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Identifying the divisor class of `(hCoordEquiv π).symm a` with `∑ U, a U • hClass U`. -/
theorem divisorClass_hCoordEquiv_symm (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (a : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).divisorClass ((hCoordEquiv π).symm a) =
      ∑ U : NonemptyColored π, a U • hClass π hfib U.1 :=
  (sum_smul_hClass_eq_sum_hCoordEquiv_symm_smul π hfib a).symm

/-- **Corollary 3.10 (`cor:NR23-application-Sr`)**: for any pseudo-cubical divisor `c` on `Σ^π`,
the top-degree Chow intersection number `∫_{Σ^π} D(c)^n` equals `volPi π hfib c`. -/
theorem coloredDeg_divisorClass_pow_eq_volPi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (c : NonemptyColored π → ℝ) (hpc : (coloredRealizedFan π hfib).IsPseudoCubical c) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass c) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece c (Fintype.card ι)⟩ =
      volPi π hfib c := by
  rw [← normalComplexVol_coloredRealizedFan_eq_volPi π hfib c]
  exact (coloredRealizedFan π hfib).nathansonRoss_degree_eq_normalComplexVol
    (isBalanced_coloredFan π hfib) c hpc

/-- **Corollary 3.10 (`cor:NR23-application-Sr`, chain-inequality form)**: for any divisor `c`
satisfying `IsChainConcaveMono π c`, `∫_{Σ^π} D(c)^n = volPi π hfib c`. -/
theorem coloredDeg_divisorClass_pow_eq_volPi_of_isChainConcaveMono (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (c : NonemptyColored π → ℝ)
    (hcm : IsChainConcaveMono π c) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass c) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece c (Fintype.card ι)⟩ =
      volPi π hfib c :=
  coloredDeg_divisorClass_pow_eq_volPi π hfib c
    ((isPseudoCubical_coloredRealizedFan_iff π hfib c).mpr hcm)

end Corollary310

end Papers.arxiv_2311_09314
