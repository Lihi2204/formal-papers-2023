module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.InfiniteLUpperCore
public import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Infinite L-Shaped Young Diagrams: Two-Stage Coloring, Hull Bounds, and Inertness Core

Deterministic core of the two-stage coloring in Section `\label{sec-L-infinite}` for the infinite
L-shaped zero-set `infiniteLZeroSet r s₁ s₂` with minimal counts `(0, r)` and `(s₁, s₂)`:

1. **Box, saturation, and events (E1)–(E2)**: centered box `infLBox A H = [-A, A] × [-H, H]`,
   saturation distance `infLSatDist r ρ = (2 * r + 2) * ρ`, saturated vertical lines
   `IsInfLSaturatedLine`, and deterministic sparsity events `InfLE1` and `InfLE2`.
2. **Disjoint saturating rows**: under `InfLE2`, no two distinct
   nearby saturated vertical lines share a saturating horizontal line, so their saturating black
   witnesses are pairwise disjoint (`infL_lb0_disjoint_saturating_rows`,
   `infL_card_saturatedLines_nearby_lt`).
3. **Two-stage coloring, clusters, and hull bounds**: stage-1 red vertical lines `infLRedSet`,
slow stage-2 `(s₁, s₂)`
   blue dynamics `infLBlueSeq`, cluster hull invariants (`infL_lb1`), and the `2 r ρ` hull-dimension
   bound (`infL_lb2`, `infL_finalBlue_props`).
4. **Inertness witness (`\label{lemma-L-inf-lb3}`, deterministic part)**: under `InfLE1` and
   `InfLE2`, failure of inertness of the colored configuration on `B` yields `s₁ - 1` nearby red
   lines and a nearby `r`-site assisting box with pairwise disjoint black witnesses
   (`infL_lb3_not_inert_implies_disjoint_witness`).

## Main declarations

- `Papers.arxiv_2305_04378.infLBox`, `Papers.arxiv_2305_04378.infLSatDist`,
  `Papers.arxiv_2305_04378.infLNearbyDist`, `Papers.arxiv_2305_04378.infLE2Diam`,
  `Papers.arxiv_2305_04378.infLBlueRad`.
- `Papers.arxiv_2305_04378.IsInfLSatRow`, `Papers.arxiv_2305_04378.IsInfLSaturatedLine`,
  `Papers.arxiv_2305_04378.InfLE1`, `Papers.arxiv_2305_04378.InfLE2`.
- `Papers.arxiv_2305_04378.infL_lb0_disjoint_saturating_rows`,
  `Papers.arxiv_2305_04378.infL_card_saturatedLines_nearby_lt`.
- `Papers.arxiv_2305_04378.infLRedSet`, `Papers.arxiv_2305_04378.infLBlueSeq`,
  `Papers.arxiv_2305_04378.infLFinalBlue`, `Papers.arxiv_2305_04378.infLColoredSet`,
  `Papers.arxiv_2305_04378.IsInfLEnhancedBlack`, `Papers.arxiv_2305_04378.CrossConn`,
  `Papers.arxiv_2305_04378.InClusterHull`, `Papers.arxiv_2305_04378.infL_lb1`,
  `Papers.arxiv_2305_04378.infL_lb2`, `Papers.arxiv_2305_04378.infL_finalBlue_props`.
- `Papers.arxiv_2305_04378.IsInfLInertOnBox`, `Papers.arxiv_2305_04378.infLAssistEvent`,
  `Papers.arxiv_2305_04378.infL_lb3_not_inert_implies_disjoint_witness`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-L-infinite}`, `\label{lemma-L-inf-lb0}`–`\label{lemma-L-inf-lb3}` (lines 3014–3174).

## Formalization Notes

None (the lower-bound lemmas `\label{lemma-L-inf-lb0}`–`\label{lemma-L-inf-lb3}` hold for all
`1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ` without requiring `s₁ ≤ ρ`).
-/

public section

namespace Papers.arxiv_2305_04378

open Set
open scoped Finset

/-! ### 1. Box, distance constants, saturation, and events (E1)–(E2) -/

section SetupAndEvents

/-- Centered rectangular box `[-A, A] × [-H, H]` in `ℤ × ℤ`. -/
def infLBox (A H : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)

theorem infLBox_def (A H : ℕ) :
    infLBox A H = Finset.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ) := by rfl

@[simp, grind =] theorem mem_infLBox {A H : ℕ} {x : ℤ × ℤ} :
    x ∈ infLBox A H ↔ |x.1| ≤ (A : ℤ) ∧ |x.2| ≤ (H : ℤ) := by
  simp only [infLBox, Finset.mem_product, Finset.mem_Icc, abs_le]

@[simp] theorem card_infLBox (A H : ℕ) :
    #(infLBox A H) = (2 * A + 1) * (2 * H + 1) := by
  rw [infLBox_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
  congr 1 <;> omega

/-- Local saturation radius `D₁ = (2 * r + 2) * ρ`. -/
def infLSatDist (r ρ : ℕ) : ℕ := (2 * r + 2) * ρ

theorem infLSatDist_def (r ρ : ℕ) : infLSatDist r ρ = (2 * r + 2) * ρ := by rfl

/-- Nearby vertical-line separation `D₂ = 2 * D₁ = (4 * r + 4) * ρ`. -/
def infLNearbyDist (r ρ : ℕ) : ℕ := 2 * infLSatDist r ρ

theorem infLNearbyDist_def (r ρ : ℕ) : infLNearbyDist r ρ = 2 * infLSatDist r ρ := by rfl

/-- Diameter bound `L₂ = 6 * D₁` for the `(E2)` black-site sparsity event. -/
def infLE2Diam (r ρ : ℕ) : ℕ := 6 * infLSatDist r ρ

theorem infLE2Diam_def (r ρ : ℕ) : infLE2Diam r ρ = 6 * infLSatDist r ρ := by rfl

/-- Hull-dimension and blue-neighborhood radius `R = 2 * r * ρ`. -/
def infLBlueRad (r ρ : ℕ) : ℕ := 2 * r * ρ

theorem infLBlueRad_def (r ρ : ℕ) : infLBlueRad r ρ = 2 * r * ρ := by rfl

/-- A row `y` is saturating for vertical line `x = c` if either `(c, y)` is black in `B` or row
`y` contains two distinct black sites in `B` within horizontal distance `D₁` of `c`. -/
def IsInfLSatRow (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (c y : ℤ) : Prop :=
  (c, y) ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∨
    ∃ x₁ x₂ : ℤ, x₁ ≠ x₂ ∧
      |x₁ - c| ≤ (infLSatDist r ρ : ℤ) ∧ |x₂ - c| ≤ (infLSatDist r ρ : ℤ) ∧
      (x₁, y) ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      (x₂, y) ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))

theorem isInfLSatRow_def (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (c y : ℤ) :
    IsInfLSatRow r ρ A H ξ₀ c y ↔
      (c, y) ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∨
        ∃ x₁ x₂ : ℤ, x₁ ≠ x₂ ∧
          |x₁ - c| ≤ (infLSatDist r ρ : ℤ) ∧ |x₂ - c| ≤ (infLSatDist r ρ : ℤ) ∧
          (x₁, y) ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
          (x₂, y) ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) := by
  exact Iff.rfl

/-- A vertical line `x = c` in `[-A, A]` is saturated if some vertical window `[y₀, y₀ + D₁]` with
`|y₀| ≤ H` contains `r` saturating rows for `c`. -/
def IsInfLSaturatedLine (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (c : ℤ) : Prop :=
  |c| ≤ (A : ℤ) ∧
    ∃ y₀ : ℤ, |y₀| ≤ (H : ℤ) ∧
      ∃ S : Finset ℤ, #S = r ∧
        (∀ y ∈ S, y₀ ≤ y ∧ y ≤ y₀ + (infLSatDist r ρ : ℤ)) ∧
        (∀ y ∈ S, IsInfLSatRow r ρ A H ξ₀ c y)

theorem isInfLSaturatedLine_def (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (c : ℤ) :
    IsInfLSaturatedLine r ρ A H ξ₀ c ↔
      |c| ≤ (A : ℤ) ∧
        ∃ y₀ : ℤ, |y₀| ≤ (H : ℤ) ∧
          ∃ S : Finset ℤ, #S = r ∧
            (∀ y ∈ S, y₀ ≤ y ∧ y ≤ y₀ + (infLSatDist r ρ : ℤ)) ∧
            (∀ y ∈ S, IsInfLSatRow r ρ A H ξ₀ c y) := by
  exact Iff.rfl

theorem isUpperSet_isInfLSaturatedLine (r ρ A H : ℕ) (c : ℤ) :
    IsUpperSet {ξ₀ : Set (ℤ × ℤ) | IsInfLSaturatedLine r ρ A H ξ₀ c} := by
  intro ξ₁ ξ₂ hsub ⟨hc, y₀, hy₀, S, hScard, hSwin, hSsat⟩
  refine ⟨hc, y₀, hy₀, S, hScard, hSwin, fun y hy ↦ ?_⟩
  rcases hSsat y hy with hbl | ⟨x₁, x₂, hne, hd1, hd2, hb1, hb2⟩
  · exact Or.inl ⟨hsub hbl.1, hbl.2⟩
  · exact Or.inr ⟨x₁, x₂, hne, hd1, hd2, ⟨hsub hb1.1, hb1.2⟩, ⟨hsub hb2.1, hb2.2⟩⟩

theorem isInfLSaturatedLine_iff_inter_box (r ρ A H : ℕ) (c : ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    IsInfLSaturatedLine r ρ A H ξ₀ c ↔
      IsInfLSaturatedLine r ρ A H (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) c := by
  simp only [isInfLSaturatedLine_def, isInfLSatRow_def, Set.inter_assoc, Set.inter_self]

/-- Event `(E1)`: no `s₁` distinct vertical lines within horizontal distance `D₂` of a reference
column `c₀ ∈ [-A, A]` are disjointly saturated in `B`. -/
def InfLE1 (r s₁ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∀ c₀ : ℤ, |c₀| ≤ (A : ℤ) →
    ∀ cs : Fin s₁ → ℤ, Function.Injective cs →
      (∀ i, c₀ ≤ cs i ∧ cs i ≤ c₀ + (infLNearbyDist r ρ : ℤ)) →
      ξ₀ ∉ disjointWitnessEvent (infLBox A H) s₁
        (fun i ↦ {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)})

theorem infLE1_def (r s₁ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    InfLE1 r s₁ ρ A H ξ₀ ↔
      ∀ c₀ : ℤ, |c₀| ≤ (A : ℤ) →
        ∀ cs : Fin s₁ → ℤ, Function.Injective cs →
          (∀ i, c₀ ≤ cs i ∧ cs i ≤ c₀ + (infLNearbyDist r ρ : ℤ)) →
          ξ₀ ∉ disjointWitnessEvent (infLBox A H) s₁
            (fun i ↦ {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)}) := by
  exact Iff.rfl

/-- Event `(E2)`: no `2 * r` black sites in `ξ₀ ∩ B` lie within pairwise `ℓ∞`-distance `L₂`. -/
def InfLE2 (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∀ S : Finset (ℤ × ℤ), (S : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) →
    (∀ u ∈ S, ∀ v ∈ S,
      |u.1 - v.1| ≤ (infLE2Diam r ρ : ℤ) ∧ |u.2 - v.2| ≤ (infLE2Diam r ρ : ℤ)) →
    #S < 2 * r

theorem infLE2_def (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    InfLE2 r ρ A H ξ₀ ↔
      ∀ S : Finset (ℤ × ℤ), (S : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) →
        (∀ u ∈ S, ∀ v ∈ S,
          |u.1 - v.1| ≤ (infLE2Diam r ρ : ℤ) ∧ |u.2 - v.2| ≤ (infLE2Diam r ρ : ℤ)) →
        #S < 2 * r := by
  exact Iff.rfl

end SetupAndEvents

/-! ### 2. Shared row-overlap contradiction and `\label{lemma-L-inf-lb0}` -/

section LemmaLB0

/-- Shared row-overlap contradiction for `\label{lemma-L-inf-lb0}` and `\label{lemma-L-inf-lb3}`:
if two `r`-row sets `S₁, S₂` lie within `3 * D₁` horizontally of `c₀` and within `D₁` vertically
of a common row `yStar`, with `≥ 2` black sites on each row of `S₁ ∩ S₂` and `≥ 1` black site on
each remaining row, then `(E2)` is violated. -/
private lemma contradict_infLE2_of_row_overlap {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hE2 : InfLE2 r ρ A H ξ₀) {S₁ S₂ : Finset ℤ} {c₀ yStar : ℤ}
    (hcard₁ : #S₁ = r) (hcard₂ : #S₂ = r)
    (hrow_both : ∀ y ∈ S₁ ∩ S₂, ∃ T : Finset (ℤ × ℤ), #T = 2 ∧
      (T : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      ∀ z ∈ T, z.2 = y ∧ |z.1 - c₀| ≤ (3 * infLSatDist r ρ : ℤ))
    (hrow_one : ∀ y ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂), ∃ T : Finset (ℤ × ℤ), #T = 1 ∧
      (T : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      ∀ z ∈ T, z.2 = y ∧ |z.1 - c₀| ≤ (3 * infLSatDist r ρ : ℤ))
    (hy_bnd : ∀ y ∈ S₁ ∪ S₂, |y - yStar| ≤ (infLSatDist r ρ : ℤ)) :
    False := by
  classical
  let pick : ℤ → Finset (ℤ × ℤ) := fun y ↦
    if h1 : y ∈ S₁ ∩ S₂ then Classical.choose (hrow_both y h1)
    else if h2 : y ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂) then Classical.choose (hrow_one y h2)
    else ∅
  let Bset : Finset (ℤ × ℤ) := (S₁ ∪ S₂).biUnion pick
  have hpick : ∀ y ∈ S₁ ∪ S₂,
      (pick y : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      (∀ z ∈ pick y, z.2 = y ∧ |z.1 - c₀| ≤ (3 * infLSatDist r ρ : ℤ)) ∧
      #(pick y) = if y ∈ S₁ ∩ S₂ then 2 else 1 := by
    intro y hy
    by_cases h1 : y ∈ S₁ ∩ S₂
    · simp only [pick, h1, ↓reduceDIte, ↓reduceIte]
      have hs := Classical.choose_spec (hrow_both y h1); exact ⟨hs.2.1, hs.2.2, hs.1⟩
    · have h2 : y ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂) := Finset.mem_sdiff.mpr ⟨hy, h1⟩
      simp only [pick, h1, h2, ↓reduceDIte, ↓reduceIte]
      have hs := Classical.choose_spec (hrow_one y h2); exact ⟨hs.2.1, hs.2.2, hs.1⟩
  have hdisj : ((S₁ ∪ S₂ : Finset ℤ) : Set ℤ).PairwiseDisjoint pick := by
    intro y ha y' hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z h1 h2
    exact hne (((hpick y ha).2.1 z h1).1.symm.trans ((hpick y' hb).2.1 z h2).1)
  have hcardB : #Bset = 2 * r := by
    dsimp only [Bset]; rw [Finset.card_biUnion hdisj]
    have hsum : ∑ y ∈ S₁ ∪ S₂, #(pick y) =
        ∑ y ∈ S₁ ∪ S₂, (if y ∈ S₁ ∩ S₂ then (2 : ℕ) else 1) :=
      Finset.sum_congr rfl fun y hy ↦ (hpick y hy).2.2
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not (S₁ ∪ S₂) (· ∈ S₁ ∩ S₂)]
    have hf1 : (S₁ ∪ S₂).filter (· ∈ S₁ ∩ S₂) = S₁ ∩ S₂ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]; tauto
    have hf2 : (S₁ ∪ S₂).filter (· ∉ S₁ ∩ S₂) = (S₁ ∪ S₂) \ (S₁ ∩ S₂) := by
      ext y; simp [Finset.mem_sdiff]
    rw [hf1, hf2]
    have h1 : ∑ y ∈ S₁ ∩ S₂, (if y ∈ S₁ ∩ S₂ then (2 : ℕ) else 1) = 2 * #(S₁ ∩ S₂) := by
      calc ∑ y ∈ S₁ ∩ S₂, (if y ∈ S₁ ∩ S₂ then (2 : ℕ) else 1)
          = ∑ _y ∈ S₁ ∩ S₂, 2 := Finset.sum_congr rfl fun y hy ↦ by simp [hy]
        _ = 2 * #(S₁ ∩ S₂) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ y ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂), (if y ∈ S₁ ∩ S₂ then (2 : ℕ) else 1) =
        #((S₁ ∪ S₂) \ (S₁ ∩ S₂)) := by
      calc ∑ y ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂), (if y ∈ S₁ ∩ S₂ then (2 : ℕ) else 1)
          = ∑ _y ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂), 1 :=
            Finset.sum_congr rfl fun y hy ↦ by rw [Finset.mem_sdiff] at hy; simp [hy.2]
        _ = #((S₁ ∪ S₂) \ (S₁ ∩ S₂)) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, h2]
    have hsdiff := Finset.card_sdiff_add_card_eq_card (s := S₁ ∩ S₂) (t := S₁ ∪ S₂)
      Finset.inter_subset_union
    have hunion := Finset.card_union_add_card_inter S₁ S₂
    omega
  have hsubB : (Bset : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) := by
    intro z hz; rw [Finset.mem_coe, Finset.mem_biUnion] at hz
    obtain ⟨y, hy, hzp⟩ := hz; exact (hpick y hy).1 hzp
  have hdiamB : ∀ u ∈ Bset, ∀ v ∈ Bset,
      |u.1 - v.1| ≤ (infLE2Diam r ρ : ℤ) ∧ |u.2 - v.2| ≤ (infLE2Diam r ρ : ℤ) := by
    intro u hu v hv
    rw [Finset.mem_biUnion] at hu hv
    obtain ⟨yu, hyu, hzu⟩ := hu; obtain ⟨yv, hyv, hzv⟩ := hv
    have hu1 := (hpick yu hyu).2.1 u hzu; have hv1 := (hpick yv hyv).2.1 v hzv
    have hy1 := hy_bnd yu hyu; have hy2 := hy_bnd yv hyv
    have hL2 : infLE2Diam r ρ = 6 * infLSatDist r ρ := infLE2Diam_def r ρ
    refine ⟨?_, ?_⟩
    · have a := hu1.2; have b := hv1.2; rw [abs_le] at a b ⊢; omega
    · rw [hu1.1, hv1.1]; rw [abs_le] at hy1 hy2 ⊢; omega
  have hlt := hE2 Bset hsubB hdiamB
  omega

/-- Helper: extract a finite witness of black sites on row `y` for `IsInfLSatRow`. -/
private lemma exists_satRow_witness {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {c y : ℤ}
    (h : IsInfLSatRow r ρ A H ξ₀ c y) :
    ∃ W : Finset (ℤ × ℤ), (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      (∀ z ∈ W, z.2 = y ∧ |z.1 - c| ≤ (infLSatDist r ρ : ℤ)) ∧
      IsInfLSatRow r ρ A H (W : Set (ℤ × ℤ)) c y := by
  rcases h with hbl | ⟨x₁, x₂, hne, hd1, hd2, hb1, hb2⟩
  · refine ⟨{(c, y)}, ?_, ?_, Or.inl ⟨by simp, hbl.2⟩⟩
    · intro z hz; rw [Finset.mem_coe, Finset.mem_singleton] at hz; exact hz ▸ hbl
    · intro z hz; rw [Finset.mem_singleton] at hz; subst hz; simp
  · refine ⟨{(x₁, y), (x₂, y)}, ?_, ?_,
      Or.inr ⟨x₁, x₂, hne, hd1, hd2, ⟨by simp, hb1.2⟩, ⟨by simp, hb2.2⟩⟩⟩
    · intro z hz; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hd1⟩
      · exact ⟨rfl, hd2⟩

/-- Helper: extract a finite black-site witness for `IsInfLSaturatedLine` supported strictly on
the rows in `S`. -/
private lemma exists_satLine_witness {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {c y₀ : ℤ} {S : Finset ℤ}
    (hc : |c| ≤ (A : ℤ)) (hy₀ : |y₀| ≤ (H : ℤ)) (hScard : #S = r)
    (hSwin : ∀ y ∈ S, y₀ ≤ y ∧ y ≤ y₀ + (infLSatDist r ρ : ℤ))
    (hSsat : ∀ y ∈ S, IsInfLSatRow r ρ A H ξ₀ c y) :
    ∃ W : Finset (ℤ × ℤ), (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      (∀ z ∈ W, z.2 ∈ S) ∧ IsInfLSaturatedLine r ρ A H (W : Set (ℤ × ℤ)) c := by
  classical
  let f : ℤ → Finset (ℤ × ℤ) := fun y ↦
    if hy : y ∈ S then Classical.choose (exists_satRow_witness (hSsat y hy)) else ∅
  let W : Finset (ℤ × ℤ) := S.biUnion f
  refine ⟨W, ?_, ?_, hc, y₀, hy₀, S, hScard, hSwin, fun y hy ↦ ?_⟩
  · intro z hz; rw [Finset.mem_coe, Finset.mem_biUnion] at hz
    obtain ⟨y, hy, hzf⟩ := hz; simp only [f, hy, ↓reduceDIte] at hzf
    exact (Classical.choose_spec (exists_satRow_witness (hSsat y hy))).1 hzf
  · intro z hz; rw [Finset.mem_biUnion] at hz
    obtain ⟨y, hy, hzf⟩ := hz; simp only [f, hy, ↓reduceDIte] at hzf
    exact ((Classical.choose_spec (exists_satRow_witness (hSsat y hy))).2.1 z hzf).1.symm ▸ hy
  · have hspec := (Classical.choose_spec (exists_satRow_witness (hSsat y hy))).2.2
    have hsub : (f y : Set (ℤ × ℤ)) ⊆ (W : Set (ℤ × ℤ)) := fun z hz ↦
      Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
    have hfy : f y = Classical.choose (exists_satRow_witness (hSsat y hy)) := by
      simp only [f, hy, ↓reduceDIte]
    rw [← hfy] at hspec
    rcases hspec with hbl | ⟨x₁, x₂, hne, hd1, hd2, hb1, hb2⟩
    · exact Or.inl ⟨hsub hbl.1, hbl.2⟩
    · exact Or.inr ⟨x₁, x₂, hne, hd1, hd2, ⟨hsub hb1.1, hb1.2⟩, ⟨hsub hb2.1, hb2.2⟩⟩

/-- **`\label{lemma-L-inf-lb0}`**: Under `(E2)`, no two distinct saturated vertical lines `c₁ ≠ c₂`
with `|c₁ - c₂| ≤ D₂` can share a saturating horizontal row. -/
theorem infL_lb0_disjoint_saturating_rows {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hE2 : InfLE2 r ρ A H ξ₀) {c₁ c₂ y₁ y₂ : ℤ} {S₁ S₂ : Finset ℤ}
    (hne : c₁ ≠ c₂) (hclose : |c₁ - c₂| ≤ (infLNearbyDist r ρ : ℤ))
    (hcard₁ : #S₁ = r) (hcard₂ : #S₂ = r)
    (hwin₁ : ∀ y ∈ S₁, y₁ ≤ y ∧ y ≤ y₁ + (infLSatDist r ρ : ℤ))
    (hwin₂ : ∀ y ∈ S₂, y₂ ≤ y ∧ y ≤ y₂ + (infLSatDist r ρ : ℤ))
    (hsat₁ : ∀ y ∈ S₁, IsInfLSatRow r ρ A H ξ₀ c₁ y)
    (hsat₂ : ∀ y ∈ S₂, IsInfLSatRow r ρ A H ξ₀ c₂ y) :
    Disjoint S₁ S₂ := by
  classical
  have hD2 : infLNearbyDist r ρ = 2 * infLSatDist r ρ := infLNearbyDist_def r ρ
  rw [Finset.disjoint_left]
  intro yStar hyS1 hyS2
  refine contradict_infLE2_of_row_overlap hE2 hcard₁ hcard₂ (c₀ := c₁) (yStar := yStar) ?_ ?_ ?_
  · intro y hy; rw [Finset.mem_inter] at hy
    rcases hsat₁ y hy.1 with hb1 | ⟨x₁, x₂, hxne, hd1, hd2, hb1, hb2⟩
    · rcases hsat₂ y hy.2 with hb2 | ⟨x₁, x₂, hxne, hd1, hd2, hb1', hb2'⟩
      · refine ⟨{(c₁, y), (c₂, y)}, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1), ?_, ?_⟩
        · intro z hz; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨rfl, by simp⟩
          · exact ⟨rfl, by rw [abs_le] at hclose ⊢; omega⟩
      · refine ⟨{(x₁, y), (x₂, y)}, Finset.card_pair (fun h ↦ hxne (Prod.mk.inj h).1), ?_, ?_⟩
        · intro z hz; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨rfl, by rw [abs_le] at hd1 hclose ⊢; omega⟩
          · exact ⟨rfl, by rw [abs_le] at hd2 hclose ⊢; omega⟩
    · refine ⟨{(x₁, y), (x₂, y)}, Finset.card_pair (fun h ↦ hxne (Prod.mk.inj h).1), ?_, ?_⟩
      · intro z hz; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨rfl, by rw [abs_le] at hd1 ⊢; omega⟩
        · exact ⟨rfl, by rw [abs_le] at hd2 ⊢; omega⟩
  · intro y hy; rw [Finset.mem_sdiff, Finset.mem_union] at hy
    rcases hy.1 with hy1 | hy2
    · rcases hsat₁ y hy1 with hb | ⟨x₁, _, _, hd1, _, hb1, _⟩
      · exact ⟨{(c₁, y)}, Finset.card_singleton _, by simpa using hb, fun z hz ↦ by
          rw [Finset.mem_singleton] at hz; subst hz; exact ⟨rfl, by simp⟩⟩
      · exact ⟨{(x₁, y)}, Finset.card_singleton _, by simpa using hb1, fun z hz ↦ by
          rw [Finset.mem_singleton] at hz; subst hz
          exact ⟨rfl, by rw [abs_le] at hd1 ⊢; omega⟩⟩
    · rcases hsat₂ y hy2 with hb | ⟨x₁, _, _, hd1, _, hb1, _⟩
      · exact ⟨{(c₂, y)}, Finset.card_singleton _, by simpa using hb, fun z hz ↦ by
          rw [Finset.mem_singleton] at hz; subst hz
          exact ⟨rfl, by rw [abs_le] at hclose ⊢; omega⟩⟩
      · exact ⟨{(x₁, y)}, Finset.card_singleton _, by simpa using hb1, fun z hz ↦ by
          rw [Finset.mem_singleton] at hz; subst hz
          exact ⟨rfl, by rw [abs_le] at hd1 hclose ⊢; omega⟩⟩
  · intro y hy; rw [Finset.mem_union] at hy
    rcases hy with h1 | h2
    · have a := hwin₁ y h1; have b := hwin₁ yStar hyS1; rw [abs_le]; omega
    · have a := hwin₂ y h2; have b := hwin₂ yStar hyS2; rw [abs_le]; omega

/-- Corollary of `\label{lemma-L-inf-lb0}` and `(E1)`: under `(E1)` and `(E2)`, any horizontal
window of width `D₂` contains at most `s₁ - 1` saturated vertical lines. -/
theorem infL_card_saturatedLines_nearby_lt {r s₁ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hE1 : InfLE1 r s₁ ρ A H ξ₀) (hE2 : InfLE2 r ρ A H ξ₀) {C : Finset ℤ}
    (hsat : ∀ c ∈ C, IsInfLSaturatedLine r ρ A H ξ₀ c)
    (hclose : ∀ c₁ ∈ C, ∀ c₂ ∈ C, |c₁ - c₂| ≤ (infLNearbyDist r ρ : ℤ)) :
    #C < s₁ := by
  classical
  by_contra hge; push Not at hge
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hge
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁_pos
  · apply hE1 0 (by simp) Fin.elim0 (fun a _ _ ↦ a.elim0) (fun a ↦ a.elim0)
    rw [disjointWitnessEvent_def]
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hC'ne : C'.Nonempty := Finset.card_pos.mp (hC'card ▸ hs₁_pos)
  let c₀ : ℤ := C'.min' hC'ne
  have hc₀_mem : c₀ ∈ C' := Finset.min'_mem C' hC'ne
  have hc₀_bound : |c₀| ≤ (A : ℤ) := (hsat c₀ (hC'sub hc₀_mem)).1
  let e : Fin s₁ ≃ C' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC'card])).symm
  let cs : Fin s₁ → ℤ := fun i ↦ (e i).1
  have hcs_inj : Function.Injective cs := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hcs_win : ∀ i : Fin s₁, c₀ ≤ cs i ∧ cs i ≤ c₀ + (infLNearbyDist r ρ : ℤ) := fun i ↦ by
    have hle : c₀ ≤ cs i := Finset.min'_le C' (cs i) (e i).2
    have hcl := hclose (cs i) (hC'sub (e i).2) c₀ (hC'sub hc₀_mem)
    rw [abs_le] at hcl; exact ⟨hle, by omega⟩
  have hwit : ∀ i : Fin s₁, ∃ W : Finset (ℤ × ℤ), ∃ S : Finset ℤ,
      #S = r ∧ (∃ y₀ : ℤ, ∀ y ∈ S, y₀ ≤ y ∧ y ≤ y₀ + (infLSatDist r ρ : ℤ)) ∧
      (∀ y ∈ S, IsInfLSatRow r ρ A H ξ₀ (cs i) y) ∧
      (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧ (∀ z ∈ W, z.2 ∈ S) ∧
      IsInfLSaturatedLine r ρ A H (W : Set (ℤ × ℤ)) (cs i) := fun i ↦ by
    obtain ⟨hc, y₀, hy₀, S, hSc, hSw, hSs⟩ := hsat (cs i) (hC'sub (e i).2)
    obtain ⟨W, hWsub, hWrows, hWsat⟩ := exists_satLine_witness hc hy₀ hSc hSw hSs
    exact ⟨W, S, hSc, ⟨y₀, hSw⟩, hSs, hWsub, hWrows, hWsat⟩
  let W : Fin s₁ → Finset (ℤ × ℤ) := fun i ↦ Classical.choose (hwit i)
  apply hE1 c₀ hc₀_bound cs hcs_inj hcs_win
  rw [disjointWitnessEvent_def]
  refine ⟨W, fun i z hz ↦ ?_, fun i j hij ↦ ?_, fun i z hz ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨_, _, _, _, hWsub, _, _⟩ := Classical.choose_spec (hwit i); exact (hWsub hz).2
  · rw [Function.onFun, Finset.disjoint_left]
    intro z hzi hzj
    obtain ⟨Si, hSci, ⟨yi, hSwi⟩, hSsi, _, hWri, _⟩ := Classical.choose_spec (hwit i)
    obtain ⟨Sj, hScj, ⟨yj, hSwj⟩, hSsj, _, hWrj, _⟩ := Classical.choose_spec (hwit j)
    have hdisj := infL_lb0_disjoint_saturating_rows hE2 (fun heq ↦ hij (hcs_inj heq))
      (hclose (cs i) (hC'sub (e i).2) (cs j) (hC'sub (e j).2)) hSci hScj hSwi hSwj hSsi hSsj
    exact Finset.disjoint_left.mp hdisj (hWri z hzi) (hWrj z hzj)
  · obtain ⟨_, _, _, _, hWsub, _, _⟩ := Classical.choose_spec (hwit i); exact (hWsub hz).1
  · obtain ⟨_, _, _, _, _, _, hWsat⟩ := Classical.choose_spec (hwit i); exact hWsat

end LemmaLB0

/-! ### 3. Two-stage coloring, clusters, and hulls (`lb1` & `lb2`) -/

section StageTwoAndHulls

/-- Stage-1 red sites: non-black sites in `B` lying on saturated vertical lines. -/
def infLRedSet (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x ∈ (infLBox A H : Set (ℤ × ℤ)) | x ∉ ξ₀ ∧ IsInfLSaturatedLine r ρ A H ξ₀ x.1}

theorem infLRedSet_def (r ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    infLRedSet r ρ A H ξ₀ =
      {x ∈ (infLBox A H : Set (ℤ × ℤ)) | x ∉ ξ₀ ∧ IsInfLSaturatedLine r ρ A H ξ₀ x.1} := by rfl

@[simp, grind =] theorem mem_infLRedSet {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {x : ℤ × ℤ} :
    x ∈ infLRedSet r ρ A H ξ₀ ↔
      x ∈ (infLBox A H : Set (ℤ × ℤ)) ∧ x ∉ ξ₀ ∧ IsInfLSaturatedLine r ρ A H ξ₀ x.1 := by
  exact Iff.rfl

/-- One slow step of stage-2 `(s₁, s₂)` dynamics on `B`: adds one eligible uncolored site in `B`
to `blue` if one exists, otherwise leaves `blue` unchanged. -/
noncomputable def infLBlueStep (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ))
    (blue : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  let occ := (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀ ∪ blue
  by
    classical
    exact if h : ∃ x ∈ (infLBox A H : Set (ℤ × ℤ)), x ∉ occ ∧
        s₁ ≤ crossHorizCount ρ x occ ∧ s₂ ≤ crossVertCount ρ x occ
      then insert (Classical.choose h) blue
      else blue

/-- `infLBlueStep` depends on `ξ₀` only through `ξ₀ ∩ infLBox A H`. -/
theorem infLBlueStep_inter_box (r s₁ s₂ ρ A H : ℕ) (ξ₀ blue : Set (ℤ × ℤ)) :
    infLBlueStep r s₁ s₂ ρ A H (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) blue =
      infLBlueStep r s₁ s₂ ρ A H ξ₀ blue := by
  have hR : infLRedSet r ρ A H (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) = infLRedSet r ρ A H ξ₀ := by
    ext z; simp only [mem_infLRedSet, Set.mem_inter_iff]
    rw [← isInfLSaturatedLine_iff_inter_box]; tauto
  have hocc : (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∩ (infLBox A H : Set (ℤ × ℤ)) ∪
      infLRedSet r ρ A H (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ blue =
      (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀ ∪ blue := by
    rw [Set.inter_assoc, Set.inter_self, hR]
  have hchoose : ∀ (p q : ℤ × ℤ → Prop) (hp : ∃ x, p x) (hq : ∃ x, q x),
      p = q → Classical.choose hp = Classical.choose hq := by
    rintro p _ hp hq rfl; rfl
  dsimp only [infLBlueStep]
  split_ifs with h1 h2 h2
  · exact congrArg (fun x ↦ insert x blue) (hchoose _ _ h1 h2 (by rw [hocc]))
  · exact absurd (by simpa only [hocc] using h1) h2
  · exact absurd (by simpa only [← hocc] using h2) h1
  · rfl

/-- Sequence of blue site sets in the slow stage-2 dynamics on `B`. -/
noncomputable def infLBlueSeq (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ → Set (ℤ × ℤ)
  | 0 => ∅
  | t + 1 => infLBlueStep r s₁ s₂ ρ A H ξ₀ (infLBlueSeq r s₁ s₂ ρ A H ξ₀ t)

@[simp] theorem infLBlueSeq_zero (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    infLBlueSeq r s₁ s₂ ρ A H ξ₀ 0 = ∅ := by rfl

theorem infLBlueSeq_succ (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1) =
      infLBlueStep r s₁ s₂ ρ A H ξ₀ (infLBlueSeq r s₁ s₂ ρ A H ξ₀ t) := by rfl

/-- Final blue set after `#(infLBox A H)` slow steps (guaranteed inert under `(s₁, s₂)` on `B`). -/
noncomputable def infLFinalBlue (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  infLBlueSeq r s₁ s₂ ρ A H ξ₀ #(infLBox A H)

theorem infLFinalBlue_def (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    infLFinalBlue r s₁ s₂ ρ A H ξ₀ = infLBlueSeq r s₁ s₂ ρ A H ξ₀ #(infLBox A H) := by rfl

/-- Full colored set `black ∪ red ∪ blue` on `B` at the end of stage 2. -/
noncomputable def infLColoredSet (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀ ∪ infLFinalBlue r s₁ s₂ ρ A H ξ₀

theorem infLColoredSet_def (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    infLColoredSet r s₁ s₂ ρ A H ξ₀ =
      (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀ ∪
        infLFinalBlue r s₁ s₂ ρ A H ξ₀ := by rfl

theorem infLBlueSeq_subset_box (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    ∀ t, infLBlueSeq r s₁ s₂ ρ A H ξ₀ t ⊆ (infLBox A H : Set (ℤ × ℤ))
  | 0 => Set.empty_subset _
  | t + 1 => by
    rw [infLBlueSeq_succ, infLBlueStep]
    split_ifs with h
    · exact Set.insert_subset (Classical.choose_spec h).1
        (infLBlueSeq_subset_box r s₁ s₂ ρ A H ξ₀ t)
    · exact infLBlueSeq_subset_box r s₁ s₂ ρ A H ξ₀ t

theorem infLBlueSeq_inert_at_card (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    ∀ x ∈ (infLBox A H : Set (ℤ × ℤ)), x ∉ infLColoredSet r s₁ s₂ ρ A H ξ₀ →
      ¬ (s₁ ≤ crossHorizCount ρ x (infLColoredSet r s₁ s₂ ρ A H ξ₀) ∧
        s₂ ≤ crossVertCount ρ x (infLColoredSet r s₁ s₂ ρ A H ξ₀)) := by
  classical
  let B := infLBox A H
  let occ : ℕ → Set (ℤ × ℤ) := fun t ↦
    (ξ₀ ∩ (B : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀ ∪ infLBlueSeq r s₁ s₂ ρ A H ξ₀ t
  have hgrow : ∀ t, (∃ x ∈ (B : Set (ℤ × ℤ)), x ∉ occ t ∧
      s₁ ≤ crossHorizCount ρ x (occ t) ∧ s₂ ≤ crossVertCount ρ x (occ t)) →
      (infLBlueSeq r s₁ s₂ ρ A H ξ₀ t).ncard + 1 =
        (infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1)).ncard := fun t h ↦ by
    dsimp only [occ, B] at h
    rw [infLBlueSeq_succ, infLBlueStep]
    simp only [h, ↓reduceDIte]
    have hnot : Classical.choose h ∉ infLBlueSeq r s₁ s₂ ρ A H ξ₀ t :=
      fun hm ↦ (Classical.choose_spec h).2.1 (Or.inr hm)
    have hfin : (infLBlueSeq r s₁ s₂ ρ A H ξ₀ t).Finite :=
      B.finite_toSet.subset (infLBlueSeq_subset_box r s₁ s₂ ρ A H ξ₀ t)
    rw [Set.ncard_insert_of_notMem hnot hfin]
  have hfixed : ∀ t, infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1) = infLBlueSeq r s₁ s₂ ρ A H ξ₀ t →
      ∀ k ≥ t, infLBlueSeq r s₁ s₂ ρ A H ξ₀ k = infLBlueSeq r s₁ s₂ ρ A H ξ₀ t := by
    intro t ht k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [infLBlueSeq_succ, ih, ← infLBlueSeq_succ, ht]
  have hex_fix : ∃ t ≤ #B,
      infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1) = infLBlueSeq r s₁ s₂ ρ A H ξ₀ t := by
    by_contra hall; push Not at hall
    have hcard_ge : ∀ t ≤ #B + 1, t ≤ (infLBlueSeq r s₁ s₂ ρ A H ξ₀ t).ncard := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hne := hall t (by omega)
        have hstep : ∃ x ∈ (B : Set (ℤ × ℤ)), x ∉ occ t ∧
            s₁ ≤ crossHorizCount ρ x (occ t) ∧ s₂ ≤ crossVertCount ρ x (occ t) := by
          by_contra hno; apply hne
          dsimp only [occ, B] at hno
          rw [infLBlueSeq_succ, infLBlueStep]; simp only [hno, ↓reduceDIte]
        have := hgrow t hstep; have := ih (by omega); omega
    have hle : (infLBlueSeq r s₁ s₂ ρ A H ξ₀ (#B + 1)).ncard ≤ #B := by
      calc (infLBlueSeq r s₁ s₂ ρ A H ξ₀ (#B + 1)).ncard
          ≤ (B : Set (ℤ × ℤ)).ncard :=
            Set.ncard_le_ncard (infLBlueSeq_subset_box r s₁ s₂ ρ A H ξ₀ _) B.finite_toSet
        _ = #B := Set.ncard_coe_finset B
    have := hcard_ge (#B + 1) le_rfl; omega
  obtain ⟨t₀, ht₀, hfix₀⟩ := hex_fix
  have hfinal_fix : infLBlueSeq r s₁ s₂ ρ A H ξ₀ (#B + 1) = infLBlueSeq r s₁ s₂ ρ A H ξ₀ #B := by
    rw [hfixed t₀ hfix₀ (#B + 1) (by omega), hfixed t₀ hfix₀ #B ht₀]
  intro x hxB hxnot hcond
  have hinc := hgrow #B ⟨x, hxB, hxnot, hcond⟩
  rw [hfinal_fix] at hinc; omega

/-- A black site `w` in `B` is enhanced if some horizontal interval of length `2 * ρ + 1`
containing `w` contains at least `s₁` black or red sites. -/
def IsInfLEnhancedBlack (r s₁ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (w : ℤ × ℤ) : Prop :=
  w ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
    ∃ c : ℤ, |w.1 - c| ≤ (ρ : ℤ) ∧
      s₁ ≤ crossHorizCount ρ (c, w.2)
        ((ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀)

theorem isInfLEnhancedBlack_def (r s₁ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (w : ℤ × ℤ) :
    IsInfLEnhancedBlack r s₁ ρ A H ξ₀ w ↔
      w ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
        ∃ c : ℤ, |w.1 - c| ≤ (ρ : ℤ) ∧
          s₁ ≤ crossHorizCount ρ (c, w.2)
            ((ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLRedSet r ρ A H ξ₀) := by
  exact Iff.rfl

/-- Connectivity in the range-`ρ` cross-neighborhood graph induced on a set `S ⊆ ℤ × ℤ`. -/
def CrossConn (ρ : ℕ) (S : Set (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ b ∈ crossNhd ρ a) u v

theorem crossConn_def (ρ : ℕ) (S : Set (ℤ × ℤ)) (u v : ℤ × ℤ) :
    CrossConn ρ S u v ↔
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ b ∈ crossNhd ρ a) u v := by
  exact Iff.rfl

private lemma crossConn_refl (ρ : ℕ) (S : Set (ℤ × ℤ)) (u : ℤ × ℤ) : CrossConn ρ S u u :=
  Relation.ReflTransGen.refl

private lemma crossConn_symm {ρ : ℕ} {S : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
    (h : CrossConn ρ S u v) : CrossConn ρ S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hcb : b ∈ crossNhd ρ c := by
      simp only [mem_crossNhd, abs_sub_comm, eq_comm] at hbc ⊢; exact hbc.2.2
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hcb⟩ ih

private lemma crossConn_trans {ρ : ℕ} {S : Set (ℤ × ℤ)} {u v w : ℤ × ℤ}
    (h1 : CrossConn ρ S u v) (h2 : CrossConn ρ S v w) : CrossConn ρ S u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma crossConn_mono {ρ : ℕ} {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {u v : ℤ × ℤ}
    (h : CrossConn ρ S u v) : CrossConn ρ T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

private lemma crossConn_mem_left {ρ : ℕ} {S : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
    (h : CrossConn ρ S u v) (hne : u ≠ v) : u ∈ S := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep _ => exact hstep.1

/-- Point `z` lies inside the axis-aligned hull of `x`'s cluster in `S`. -/
def InClusterHull (ρ : ℕ) (S : Set (ℤ × ℤ)) (x z : ℤ × ℤ) : Prop :=
  (∃ u ∈ S, CrossConn ρ S x u ∧ u.1 ≤ z.1) ∧
  (∃ v ∈ S, CrossConn ρ S x v ∧ z.1 ≤ v.1) ∧
  (∃ u ∈ S, CrossConn ρ S x u ∧ u.2 ≤ z.2) ∧
  (∃ v ∈ S, CrossConn ρ S x v ∧ z.2 ≤ v.2)

theorem inClusterHull_def (ρ : ℕ) (S : Set (ℤ × ℤ)) (x z : ℤ × ℤ) :
    InClusterHull ρ S x z ↔
      (∃ u ∈ S, CrossConn ρ S x u ∧ u.1 ≤ z.1) ∧
      (∃ v ∈ S, CrossConn ρ S x v ∧ z.1 ≤ v.1) ∧
      (∃ u ∈ S, CrossConn ρ S x u ∧ u.2 ≤ z.2) ∧
      (∃ v ∈ S, CrossConn ρ S x v ∧ z.2 ≤ v.2) := by
  exact Iff.rfl

private lemma inClusterHull_of_conn {ρ : ℕ} {S : Set (ℤ × ℤ)} {x z : ℤ × ℤ}
    (hz : z ∈ S) (hconn : CrossConn ρ S x z) : InClusterHull ρ S x z :=
  ⟨⟨z, hz, hconn, le_rfl⟩, ⟨z, hz, hconn, le_rfl⟩, ⟨z, hz, hconn, le_rfl⟩, ⟨z, hz, hconn, le_rfl⟩⟩

private lemma inClusterHull_mono {ρ : ℕ} {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {x y z : ℤ × ℤ}
    (hxy : CrossConn ρ T x y) (hz : InClusterHull ρ S y z) : InClusterHull ρ T x z := by
  rcases hz with ⟨⟨u1, hu1, hc1, hle1⟩, ⟨v1, hv1, hc2, hle2⟩,
    ⟨u2, hu2, hc3, hle3⟩, ⟨v2, hv2, hc4, hle4⟩⟩
  exact ⟨⟨u1, hST hu1, crossConn_trans hxy (crossConn_mono hST hc1), hle1⟩,
    ⟨v1, hST hv1, crossConn_trans hxy (crossConn_mono hST hc2), hle2⟩,
    ⟨u2, hST hu2, crossConn_trans hxy (crossConn_mono hST hc3), hle3⟩,
    ⟨v2, hST hv2, crossConn_trans hxy (crossConn_mono hST hc4), hle4⟩⟩

/-- **`\label{lemma-L-inf-lb1}`**: Under `(E1)` and `(E2)`, at every step `t` of the slow stage-2
dynamics, every blue site `x` has an enhanced black site in the row of its hull, and `s₂` black
sites within a vertical interval of `2 * ρ + 1` sites in the column of its hull. -/
theorem infL_lb1 {r s₁ s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hE1 : InfLE1 r s₁ ρ A H ξ₀) (hE2 : InfLE2 r ρ A H ξ₀) :
    ∀ t : ℕ, ∀ x ∈ infLBlueSeq r s₁ s₂ ρ A H ξ₀ t,
      let cl := (ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLBlueSeq r s₁ s₂ ρ A H ξ₀ t
      (∃ w : ℤ × ℤ, w.2 = x.2 ∧ InClusterHull ρ cl x w ∧ IsInfLEnhancedBlack r s₁ ρ A H ξ₀ w) ∧
      (∃ y₀ : ℤ, ∃ V : Finset (ℤ × ℤ), #V = s₂ ∧
        (V : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
        ∀ z ∈ V, z.1 = x.1 ∧ |z.2 - y₀| ≤ (ρ : ℤ) ∧ InClusterHull ρ cl x z) := by
  classical
  intro t
  induction t with
  | zero => intro x hx; exact hx.elim
  | succ t ih =>
    intro x hx
    let K := ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))
    let R := infLRedSet r ρ A H ξ₀
    let Bt := infLBlueSeq r s₁ s₂ ρ A H ξ₀ t
    let clt := K ∪ Bt
    let occ := K ∪ R ∪ Bt
    have hstep_eq : infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1) =
        infLBlueStep r s₁ s₂ ρ A H ξ₀ Bt := infLBlueSeq_succ r s₁ s₂ ρ A H ξ₀ t
    change (∃ w, _) ∧ (∃ y₀, _)
    rw [hstep_eq, infLBlueStep] at hx ⊢
    split_ifs at hx ⊢ with hex
    · set xNew := Classical.choose hex
      have hspec := Classical.choose_spec hex
      have hsub_cl : clt ⊆ K ∪ insert xNew Bt := fun z hz ↦
        hz.elim Or.inl (fun hb ↦ Or.inr (Or.inr hb))
      rcases Set.mem_insert_iff.mp hx with rfl | hx_old
      · have hxNew_in : xNew ∈ K ∪ insert xNew Bt := Or.inr (Set.mem_insert _ _)
        refine ⟨?_, ?_⟩
        · have hh_ge : s₁ ≤ ((crossHorizNhd ρ xNew : Set (ℤ × ℤ)) ∩ occ).ncard := by
            rw [← crossHorizCount_def]; exact hspec.2.2.1
          have hex_nonred : ∃ y ∈ (crossHorizNhd ρ xNew : Set (ℤ × ℤ)) ∩ occ, y ∉ R := by
            by_contra hall_red; push Not at hall_red
            let hfin := (crossHorizNhd ρ xNew).finite_toSet.inter_of_left occ
            let C : Finset ℤ := hfin.toFinset.image Prod.fst
            have hCcard : s₁ ≤ #C := by
              have hinj : Set.InjOn Prod.fst (hfin.toFinset : Set (ℤ × ℤ)) := fun a ha b hb hab ↦ by
                simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at ha hb
                exact Prod.ext hab
                  ((mem_crossHorizNhd.mp ha.1).2.trans (mem_crossHorizNhd.mp hb.1).2.symm)
              rw [Finset.card_image_of_injOn hinj, ← Set.ncard_eq_toFinset_card _ hfin]
              exact hh_ge
            have hCsat : ∀ c ∈ C, IsInfLSaturatedLine r ρ A H ξ₀ c := fun c hc ↦ by
              rw [Finset.mem_image] at hc; obtain ⟨z, hz, rfl⟩ := hc
              exact (hall_red z ((Set.Finite.mem_toFinset hfin).mp hz)).2.2
            have hCclose : ∀ c₁ ∈ C, ∀ c₂ ∈ C, |c₁ - c₂| ≤ (infLNearbyDist r ρ : ℤ) := by
              intro c₁ hc₁ c₂ hc₂; rw [Finset.mem_image] at hc₁ hc₂
              obtain ⟨z₁, hz₁, rfl⟩ := hc₁; obtain ⟨z₂, hz₂, rfl⟩ := hc₂
              have h1 := (mem_crossHorizNhd.mp ((Set.Finite.mem_toFinset hfin).mp hz₁).1).1
              have h2 := (mem_crossHorizNhd.mp ((Set.Finite.mem_toFinset hfin).mp hz₂).1).1
              have hD2 : (2 * ρ : ℤ) ≤ (infLNearbyDist r ρ : ℤ) := by
                rw [infLNearbyDist_def, infLSatDist_def]
                exact_mod_cast (by nlinarith : 2 * ρ ≤ 2 * ((2 * r + 2) * ρ))
              rw [abs_le] at h1 h2 ⊢; omega
            have hlt := infL_card_saturatedLines_nearby_lt hE1 hE2 hCsat hCclose
            omega
          by_cases hblue : ∃ y ∈ (crossHorizNhd ρ xNew : Set (ℤ × ℤ)) ∩ Bt, True
          · obtain ⟨y, ⟨hyh, hyB⟩, _⟩ := hblue
            obtain ⟨⟨w, hwy, hwhull, hwenh⟩, _⟩ := ih y hyB
            have hconn : CrossConn ρ (K ∪ insert xNew Bt) xNew y :=
              Relation.ReflTransGen.single ⟨hxNew_in, Or.inr (Or.inr hyB),
                mem_crossNhd_iff_or.mpr (Or.inl hyh)⟩
            exact ⟨w, hwy.trans (mem_crossHorizNhd.mp hyh).2,
              inClusterHull_mono hsub_cl hconn hwhull, hwenh⟩
          · push Not at hblue
            obtain ⟨y, ⟨hyh, hyocc⟩, hynotR⟩ := hex_nonred
            have hyK : y ∈ K := by
              rcases hyocc with (h1 | h2) | h3
              · exact h1
              · exact absurd h2 hynotR
              · exact absurd h3 (fun h ↦ hblue y ⟨hyh, h⟩)
            have hconn : CrossConn ρ (K ∪ insert xNew Bt) xNew y :=
              Relation.ReflTransGen.single ⟨hxNew_in, Or.inl hyK,
                mem_crossNhd_iff_or.mpr (Or.inl hyh)⟩
            have hsub_occ : (crossHorizNhd ρ xNew : Set (ℤ × ℤ)) ∩ occ ⊆
                (crossHorizNhd ρ (xNew.1, y.2) : Set (ℤ × ℤ)) ∩ (K ∪ R) := by
              intro z ⟨hzh, hzocc⟩
              refine ⟨by simpa [(mem_crossHorizNhd.mp hyh).2] using hzh, ?_⟩
              rcases hzocc with hKR | hB
              · exact hKR
              · exact absurd hB (fun h ↦ hblue z ⟨hzh, h⟩)
            have hcnt : s₁ ≤ crossHorizCount ρ (xNew.1, y.2) (K ∪ R) := by
              rw [crossHorizCount_def]
              exact hh_ge.trans (Set.ncard_le_ncard hsub_occ
                ((crossHorizNhd ρ _).finite_toSet.inter_of_left _))
            refine ⟨y, (mem_crossHorizNhd.mp hyh).2, inClusterHull_of_conn (Or.inl hyK) hconn,
              hyK, xNew.1, (mem_crossHorizNhd.mp hyh).1, hcnt⟩
        · have hv_ge : s₂ ≤ ((crossVertNhd ρ xNew : Set (ℤ × ℤ)) ∩ occ).ncard := by
            rw [← crossVertCount_def]; exact hspec.2.2.2
          have hnot_sat : ¬ IsInfLSaturatedLine r ρ A H ξ₀ xNew.1 := by
            intro hsat; apply hspec.2.1
            by_cases hbl : xNew ∈ ξ₀
            · exact Or.inl (Or.inl ⟨hbl, hspec.1⟩)
            · exact Or.inl (Or.inr ⟨hspec.1, hbl, hsat⟩)
          by_cases hblue : ∃ y ∈ (crossVertNhd ρ xNew : Set (ℤ × ℤ)) ∩ Bt, True
          · obtain ⟨y, ⟨hyv, hyB⟩, _⟩ := hblue
            obtain ⟨_, ⟨y₀, V, hVcard, hVsub, hVprop⟩⟩ := ih y hyB
            have hconn : CrossConn ρ (K ∪ insert xNew Bt) xNew y :=
              Relation.ReflTransGen.single ⟨hxNew_in, Or.inr (Or.inr hyB),
                mem_crossNhd_iff_or.mpr (Or.inr hyv)⟩
            refine ⟨y₀, V, hVcard, hVsub, fun z hz ↦ ?_⟩
            have hz' := hVprop z hz
            exact ⟨hz'.1.trans (mem_crossVertNhd.mp hyv).1, hz'.2.1,
              inClusterHull_mono hsub_cl hconn hz'.2.2⟩
          · push Not at hblue
            let hfin := (crossVertNhd ρ xNew).finite_toSet.inter_of_left occ
            have hcard_ge : s₂ ≤ #hfin.toFinset := by
              rwa [Set.ncard_eq_toFinset_card _ hfin] at hv_ge
            obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hcard_ge
            have hV_mem : ∀ z ∈ V, z ∈ crossVertNhd ρ xNew ∧ z ∈ K := fun z hz ↦ by
              have hz' := (Set.Finite.mem_toFinset hfin).mp (hVsub hz)
              refine ⟨hz'.1, ?_⟩
              rcases hz'.2 with (hK | hR) | hB
              · exact hK
              · exact absurd ((mem_crossVertNhd.mp hz'.1).1 ▸ hR.2.2) hnot_sat
              · exact absurd hB (fun h ↦ hblue z ⟨hz'.1, h⟩)
            refine ⟨xNew.2, V, hVcard, fun z hz ↦ (hV_mem z hz).2, fun z hz ↦ ?_⟩
            have hz' := hV_mem z hz
            have hconn : CrossConn ρ (K ∪ insert xNew Bt) xNew z :=
              Relation.ReflTransGen.single ⟨hxNew_in, Or.inl hz'.2,
                mem_crossNhd_iff_or.mpr (Or.inr hz'.1)⟩
            exact ⟨(mem_crossVertNhd.mp hz'.1).1, (mem_crossVertNhd.mp hz'.1).2,
              inClusterHull_of_conn (Or.inl hz'.2) hconn⟩
      · obtain ⟨⟨w, hwx, hwhull, hwenh⟩, ⟨y₀, V, hVcard, hVsub, hVprop⟩⟩ := ih x hx_old
        refine ⟨⟨w, hwx, inClusterHull_mono hsub_cl (crossConn_refl _ _ _) hwhull, hwenh⟩,
          ⟨y₀, V, hVcard, hVsub, fun z hz ↦ ?_⟩⟩
        have hz' := hVprop z hz
        exact ⟨hz'.1, hz'.2.1, inClusterHull_mono hsub_cl (crossConn_refl _ _ _) hz'.2.2⟩
    · exact ih x hx

/-- Slab-crossing lemma along a `CrossConn ρ S` path in coordinate `coord` (`Prod.fst` or
`Prod.snd`). -/
private lemma exists_slab_of_crossConn {ρ : ℕ} (hρ : 1 ≤ ρ) {S : Set (ℤ × ℤ)}
    (coord : ℤ × ℤ → ℤ)
    (hstep_le : ∀ a b, b ∈ crossNhd ρ a → coord b - coord a ≤ (ρ : ℤ))
    {u v : ℤ × ℤ} (huS : u ∈ S) (hconn : CrossConn ρ S u v) {a : ℤ}
    (hu : coord u ≤ a) (hv : a ≤ coord v) :
    ∃ w ∈ S, CrossConn ρ S u w ∧ a ≤ coord w ∧ coord w < a + (ρ : ℤ) := by
  induction hconn with
  | refl => exact ⟨u, huS, crossConn_refl _ _ _, hv, by omega⟩
  | @tail y z hyz hstep ih =>
    by_cases hy : a ≤ coord y
    · exact ih hy
    · push Not at hy
      have hd := hstep_le y z hstep.2.2
      exact ⟨z, hstep.2.1, Relation.ReflTransGen.tail hyz hstep, hv, by omega⟩

/-- Shared pigeonhole lemma: if `2 * r` black sites `f m ∈ K` lie in pairwise disjoint `ρ`-slabs
of a coordinate `coord` and all lie within `ℓ∞`-diameter `L₂`, then `(E2)` is violated. -/
private lemma contradict_infLE2_of_slabs {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hE2 : InfLE2 r ρ A H ξ₀) (coord : ℤ × ℤ → ℤ) (a₀ : ℤ) (f : Fin (2 * r) → ℤ × ℤ)
    (hf_mem : ∀ m, f m ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)))
    (hf_slab : ∀ m, a₀ + ((m.1 * ρ : ℕ) : ℤ) ≤ coord (f m) ∧
      coord (f m) < a₀ + (((m.1 + 1) * ρ : ℕ) : ℤ))
    (hdiam : ∀ m₁ m₂, |((f m₁).1 - (f m₂).1)| ≤ (infLE2Diam r ρ : ℤ) ∧
      |((f m₁).2 - (f m₂).2)| ≤ (infLE2Diam r ρ : ℤ)) :
    False := by
  classical
  have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦ by
    have h1 := hf_slab m₁; have h2 := hf_slab m₂
    have hc : coord (f m₁) = coord (f m₂) := congrArg coord heq
    have hlt1 : m₁.1 * ρ < (m₂.1 + 1) * ρ := by
      exact_mod_cast (by linarith : ((m₁.1 * ρ : ℕ) : ℤ) < (((m₂.1 + 1) * ρ : ℕ) : ℤ))
    have hlt2 : m₂.1 * ρ < (m₁.1 + 1) * ρ := by
      exact_mod_cast (by linarith : ((m₂.1 * ρ : ℕ) : ℤ) < (((m₁.1 + 1) * ρ : ℕ) : ℤ))
    have hm1 := Nat.lt_of_mul_lt_mul_right hlt1
    have hm2 := Nat.lt_of_mul_lt_mul_right hlt2
    exact Fin.ext (by omega)
  let S : Finset (ℤ × ℤ) := Finset.univ.image f
  have hScard : #S = 2 * r := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hSsub : (S : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) := fun z hz ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨m, _, rfl⟩ := hz; exact hf_mem m
  have hSdiam : ∀ p ∈ S, ∀ q ∈ S,
      |p.1 - q.1| ≤ (infLE2Diam r ρ : ℤ) ∧ |p.2 - q.2| ≤ (infLE2Diam r ρ : ℤ) := by
    intro p hp q hq; rw [Finset.mem_image] at hp hq
    obtain ⟨m₁, _, rfl⟩ := hp; obtain ⟨m₂, _, rfl⟩ := hq; exact hdiam m₁ m₂
  have hlt := hE2 S hSsub hSdiam
  omega

/-- Helper: if a `CrossConn ρ (insert x S)` path goes from `x` to `z`, then either `z = x` or
there is `y ∈ S ∩ crossNhd ρ x` with `CrossConn ρ S y z`. -/
private lemma crossConn_insert_decomp {ρ : ℕ} {S : Set (ℤ × ℤ)} {x z : ℤ × ℤ}
    (h : CrossConn ρ (insert x S) x z) :
    z = x ∨ ∃ y ∈ S, y ∈ crossNhd ρ x ∧ CrossConn ρ S y z := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail a b _ hstep ih =>
    rcases eq_or_ne b x with rfl | hbx
    · exact Or.inl rfl
    · have hbS : b ∈ S := (Set.mem_insert_iff.mp hstep.2.1).resolve_left hbx
      rcases eq_or_ne a x with rfl | hax
      · exact Or.inr ⟨b, hbS, hstep.2.2, crossConn_refl _ _ _⟩
      · have haS : a ∈ S := (Set.mem_insert_iff.mp hstep.1).resolve_left hax
        rcases ih with rfl | ⟨y, hyS, hyN, hyConn⟩
        · exact absurd rfl hax
        · exact Or.inr ⟨y, hyS, hyN, Relation.ReflTransGen.tail hyConn ⟨haS, hbS, hstep.2.2⟩⟩

private lemma fst_diff_le_of_mem_crossNhd {ρ : ℕ} {a b : ℤ × ℤ} (h : b ∈ crossNhd ρ a) :
    b.1 - a.1 ≤ (ρ : ℤ) := by
  rcases mem_crossNhd.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [abs_le] at h1; omega
  · omega

private lemma snd_diff_le_of_mem_crossNhd {ρ : ℕ} {a b : ℤ × ℤ} (h : b ∈ crossNhd ρ a) :
    b.2 - a.2 ≤ (ρ : ℤ) := by
  rcases mem_crossNhd.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · omega
  · rw [abs_le] at h2; omega

/-- Unified one-site insertion step for `\label{lemma-L-inf-lb2}` (used for both `t = 0` via
induction on finite subsets of `K` and `t → t + 1` along `infLBlueSeq`). -/
private lemma crossConn_insert_bound_of_proj {r ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hr : 1 ≤ r) (hρ : 1 ≤ ρ) (hE2 : InfLE2 r ρ A H ξ₀)
    {cl0 : Set (ℤ × ℤ)} {xNew : ℤ × ℤ}
    (ih : ∀ u v, CrossConn ρ cl0 u v →
      |u.1 - v.1| < (infLBlueRad r ρ : ℤ) ∧ |u.2 - v.2| < (infLBlueRad r ρ : ℤ))
    (hproj_x : ∀ w ∈ insert xNew cl0, ∃ b ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)),
      b.1 = w.1 ∧ InClusterHull ρ (insert xNew cl0) w b)
    (hproj_y : ∀ w ∈ insert xNew cl0, ∃ b ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)),
      b.2 = w.2 ∧ InClusterHull ρ (insert xNew cl0) w b) :
    ∀ u v, CrossConn ρ (insert xNew cl0) u v →
      |u.1 - v.1| < (infLBlueRad r ρ : ℤ) ∧ |u.2 - v.2| < (infLBlueRad r ρ : ℤ) := by
  classical
  let cl1 := insert xNew cl0
  intro u v hconn
  by_cases hconn_x : CrossConn ρ cl1 xNew u
  · have hdist_x : ∀ p, CrossConn ρ cl1 xNew p →
        |p.1 - xNew.1| ≤ (infLBlueRad r ρ : ℤ) + (ρ : ℤ) ∧
        |p.2 - xNew.2| ≤ (infLBlueRad r ρ : ℤ) + (ρ : ℤ) := by
      intro p hp
      rcases crossConn_insert_decomp hp with rfl | ⟨y, _, hyN, hyp⟩
      · simp only [sub_self, abs_zero]; exact ⟨by positivity, by positivity⟩
      · have hy_p := ih y p hyp
        have hy_x : |y.1 - xNew.1| ≤ (ρ : ℤ) ∧ |y.2 - xNew.2| ≤ (ρ : ℤ) := by
          rcases mem_crossNhd.mp hyN with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by rw [h2, sub_self, abs_zero]; positivity⟩
          · exact ⟨by rw [h1, sub_self, abs_zero]; positivity, h2⟩
        simp only [abs_lt] at hy_p; simp only [abs_le] at hy_x ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hbound_cl : ∀ p q, CrossConn ρ cl1 u p → CrossConn ρ cl1 u q →
        |p.1 - q.1| ≤ (infLE2Diam r ρ : ℤ) ∧ |p.2 - q.2| ≤ (infLE2Diam r ρ : ℤ) := by
      intro p q hp hq
      have hxp := hdist_x p (crossConn_trans hconn_x hp)
      have hxq := hdist_x q (crossConn_trans hconn_x hq)
      have hL2 : 2 * ((infLBlueRad r ρ : ℤ) + (ρ : ℤ)) ≤ (infLE2Diam r ρ : ℤ) := by
        rw [infLBlueRad_def, infLE2Diam_def, infLSatDist_def]; push_cast; nlinarith
      simp only [abs_le] at hxp hxq ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hdiam_hull : ∀ a z₁ z₂, CrossConn ρ cl1 u a →
        InClusterHull ρ cl1 a z₁ → InClusterHull ρ cl1 a z₂ →
        |z₁.1 - z₂.1| ≤ (infLE2Diam r ρ : ℤ) ∧ |z₁.2 - z₂.2| ≤ (infLE2Diam r ρ : ℤ) := by
      intro a z₁ z₂ hua ⟨⟨a1, _, ha1, _⟩, ⟨b1, _, hb1, _⟩, ⟨c1, _, hc1, _⟩, ⟨d1, _, hd1, _⟩⟩
        ⟨⟨a2, _, ha2, _⟩, ⟨b2, _, hb2, _⟩, ⟨c2, _, hc2, _⟩, ⟨d2, _, hd2, _⟩⟩
      have hab1 := (hbound_cl b1 a2 (crossConn_trans hua hb1) (crossConn_trans hua ha2)).1
      have hab2 := (hbound_cl a1 b2 (crossConn_trans hua ha1) (crossConn_trans hua hb2)).1
      have hcd1 := (hbound_cl d1 c2 (crossConn_trans hua hd1) (crossConn_trans hua hc2)).2
      have hcd2 := (hbound_cl c1 d2 (crossConn_trans hua hc1) (crossConn_trans hua hd2)).2
      simp only [abs_le] at hab1 hab2 hcd1 hcd2 ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hcontra_coord : ∀ (coord : ℤ × ℤ → ℤ),
        (∀ a b, b ∈ crossNhd ρ a → coord b - coord a ≤ (ρ : ℤ)) →
        (∀ w ∈ cl1, ∃ b ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)),
          coord b = coord w ∧ InClusterHull ρ cl1 w b) →
        ∀ a b, a ∈ cl1 → CrossConn ρ cl1 u a → CrossConn ρ cl1 a b →
        (infLBlueRad r ρ : ℤ) ≤ coord b - coord a → False := by
      intro coord hstep hproj a b ha hua hab hbig
      have hex_m : ∀ m : Fin (2 * r), ∃ z ∈ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)),
          InClusterHull ρ cl1 a z ∧
          coord a + ((m.1 * ρ : ℕ) : ℤ) ≤ coord z ∧
          coord z < coord a + (((m.1 + 1) * ρ : ℕ) : ℤ) := fun m ↦ by
        rw [infLBlueRad_def] at hbig
        have hm_le : coord a + ((m.1 * ρ : ℕ) : ℤ) ≤ coord b := by
          have := Nat.mul_le_mul_right ρ m.2.le; omega
        obtain ⟨w, hwcl, hwconn, hwlo, hwhi⟩ :=
          exists_slab_of_crossConn hρ coord hstep ha hab (by omega) hm_le
        obtain ⟨z, hzK, hzc, hzhull⟩ := hproj w hwcl
        have hmul : (m.1 + 1) * ρ = m.1 * ρ + ρ := by ring
        exact ⟨z, hzK, inClusterHull_mono Set.Subset.rfl hwconn hzhull,
          hzc.symm ▸ hwlo, by rw [hzc]; omega⟩
      exact contradict_infLE2_of_slabs hE2 coord (coord a) (fun m ↦ Classical.choose (hex_m m))
        (fun m ↦ (Classical.choose_spec (hex_m m)).1)
        (fun m ↦ (Classical.choose_spec (hex_m m)).2.2)
        (fun m₁ m₂ ↦ hdiam_hull a _ _ hua (Classical.choose_spec (hex_m m₁)).2.1
          (Classical.choose_spec (hex_m m₂)).2.1)
    by_contra hbad
    have huv : u ≠ v := by
      rintro rfl; apply hbad
      simp only [sub_self, abs_zero, infLBlueRad_def]
      have : (0 : ℤ) < (2 * r * ρ : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * r * ρ)
      exact ⟨this, this⟩
    have hu_mem : u ∈ cl1 := crossConn_mem_left hconn huv
    have hv_mem : v ∈ cl1 := crossConn_mem_left (crossConn_symm hconn) huv.symm
    have hlarge : (infLBlueRad r ρ : ℤ) ≤ |u.1 - v.1| ∨
        (infLBlueRad r ρ : ℤ) ≤ |u.2 - v.2| := by
      push Not at hbad
      by_cases h1 : |u.1 - v.1| < (infLBlueRad r ρ : ℤ)
      · exact Or.inr (hbad h1)
      · exact Or.inl (le_of_not_gt h1)
    rcases hlarge with hx | hy
    · rcases le_total u.1 v.1 with hle | hle
      · exact hcontra_coord Prod.fst (fun _ _ h ↦ fst_diff_le_of_mem_crossNhd h) hproj_x u v
          hu_mem (crossConn_refl _ _ _) hconn
          (by rw [abs_sub_comm, abs_of_nonneg (by omega)] at hx; exact hx)
      · exact hcontra_coord Prod.fst (fun _ _ h ↦ fst_diff_le_of_mem_crossNhd h) hproj_x v u
          hv_mem hconn (crossConn_symm hconn) (by rw [abs_of_nonneg (by omega)] at hx; exact hx)
    · rcases le_total u.2 v.2 with hle | hle
      · exact hcontra_coord Prod.snd (fun _ _ h ↦ snd_diff_le_of_mem_crossNhd h) hproj_y u v
          hu_mem (crossConn_refl _ _ _) hconn
          (by rw [abs_sub_comm, abs_of_nonneg (by omega)] at hy; exact hy)
      · exact hcontra_coord Prod.snd (fun _ _ h ↦ snd_diff_le_of_mem_crossNhd h) hproj_y v u
          hv_mem hconn (crossConn_symm hconn) (by rw [abs_of_nonneg (by omega)] at hy; exact hy)
  · have hlift : ∀ a b, CrossConn ρ cl1 a b → ¬ CrossConn ρ cl1 xNew a → CrossConn ρ cl0 a b := by
      intro a b hab hna
      induction hab with
      | refl => exact crossConn_refl _ _ _
      | @tail c d hac hcd ihc =>
        have hc_ne : c ≠ xNew := fun h ↦ hna (crossConn_symm (h ▸ hac))
        have hd_ne : d ≠ xNew := fun h ↦
          hna (crossConn_symm (h ▸ Relation.ReflTransGen.tail hac hcd))
        exact Relation.ReflTransGen.tail ihc
          ⟨(Set.mem_insert_iff.mp hcd.1).resolve_left hc_ne,
           (Set.mem_insert_iff.mp hcd.2.1).resolve_left hd_ne, hcd.2.2⟩
    exact ih u v (hlift u v hconn hconn_x)

/-- **`\label{lemma-L-inf-lb2}`**: Under `(E1)` and `(E2)`, at every step `t` of stage 2, every
cluster of `black ∪ blue` has hull width and height at most `b₀ = 2 * r * ρ` (equivalently, every
pair of sites in the same cluster satisfies `|u.1 - v.1| < 2 * r * ρ` and
`|u.2 - v.2| < 2 * r * ρ`). -/
theorem infL_lb2 {r s₁ s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ)
    (hE1 : InfLE1 r s₁ ρ A H ξ₀) (hE2 : InfLE2 r ρ A H ξ₀) :
    ∀ t : ℕ, ∀ u v : ℤ × ℤ,
      CrossConn ρ ((ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪ infLBlueSeq r s₁ s₂ ρ A H ξ₀ t) u v →
      |u.1 - v.1| < (infLBlueRad r ρ : ℤ) ∧ |u.2 - v.2| < (infLBlueRad r ρ : ℤ) := by
  classical
  let K := ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))
  intro t
  induction t with
  | zero =>
    simp only [infLBlueSeq_zero, Set.union_empty]
    have hfinK : K.Finite := (infLBox A H).finite_toSet.subset Set.inter_subset_right
    have hsub_ind : ∀ S : Finset (ℤ × ℤ), (S : Set (ℤ × ℤ)) ⊆ K →
        ∀ u v, CrossConn ρ (S : Set (ℤ × ℤ)) u v →
          |u.1 - v.1| < (infLBlueRad r ρ : ℤ) ∧ |u.2 - v.2| < (infLBlueRad r ρ : ℤ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ u v hconn
        have huv : u = v := by
          cases hconn using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hstep _ => exact absurd hstep.1 (by simp)
        subst huv; simp only [sub_self, abs_zero, infLBlueRad_def]
        have : (0 : ℤ) < (2 * r * ρ : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * r * ρ)
        exact ⟨this, this⟩
      | @insert a s _ ihs =>
        intro hsub
        rw [Finset.coe_insert] at hsub ⊢
        exact crossConn_insert_bound_of_proj hr hρ hE2
          (ihs (fun z hz ↦ hsub (Set.mem_insert_of_mem a hz)))
          (fun w hw ↦ ⟨w, hsub hw, rfl, inClusterHull_of_conn hw (crossConn_refl _ _ _)⟩)
          (fun w hw ↦ ⟨w, hsub hw, rfl, inClusterHull_of_conn hw (crossConn_refl _ _ _)⟩)
    have hEq : (hfinK.toFinset : Set (ℤ × ℤ)) = K := Set.Finite.coe_toFinset hfinK
    intro u v hconn
    exact hsub_ind hfinK.toFinset (by rw [hEq]) u v (by rwa [hEq])
  | succ t ih =>
    let Bt := infLBlueSeq r s₁ s₂ ρ A H ξ₀ t
    let clt := K ∪ Bt
    let cl1 := K ∪ infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1)
    intro u v hconn
    change CrossConn ρ cl1 u v at hconn
    have hstep_if : infLBlueSeq r s₁ s₂ ρ A H ξ₀ (t + 1) =
        infLBlueStep r s₁ s₂ ρ A H ξ₀ Bt := infLBlueSeq_succ r s₁ s₂ ρ A H ξ₀ t
    have hcl1_eq : cl1 = K ∪ infLBlueStep r s₁ s₂ ρ A H ξ₀ Bt := by
      dsimp only [cl1]; rw [hstep_if]
    rw [infLBlueStep] at hcl1_eq
    split_ifs at hcl1_eq with hex
    · set xNew := Classical.choose hex
      have hcl1_ins : cl1 = insert xNew clt := by
        rw [hcl1_eq]; ext z; simp [clt, or_left_comm]
      have hproj_x : ∀ w ∈ insert xNew clt, ∃ b ∈ K, b.1 = w.1 ∧
          InClusterHull ρ (insert xNew clt) w b := fun w hw ↦ by
        rw [← hcl1_ins] at hw ⊢
        rcases hw with hwK | hwB
        · exact ⟨w, hwK, rfl, inClusterHull_of_conn (Or.inl hwK) (crossConn_refl _ _ _)⟩
        · obtain ⟨_, ⟨_, V, hVc, hVsub, hVp⟩⟩ := infL_lb1 hE1 hE2 (t + 1) w hwB
          obtain ⟨b, hbV⟩ := Finset.card_pos.mp (hVc ▸ hs₂)
          exact ⟨b, hVsub hbV, (hVp b hbV).1, (hVp b hbV).2.2⟩
      have hproj_y : ∀ w ∈ insert xNew clt, ∃ b ∈ K, b.2 = w.2 ∧
          InClusterHull ρ (insert xNew clt) w b := fun w hw ↦ by
        rw [← hcl1_ins] at hw ⊢
        rcases hw with hwK | hwB
        · exact ⟨w, hwK, rfl, inClusterHull_of_conn (Or.inl hwK) (crossConn_refl _ _ _)⟩
        · obtain ⟨⟨b, hbw, hbhull, hbenh⟩, _⟩ := infL_lb1 hE1 hE2 (t + 1) w hwB
          exact ⟨b, hbenh.1, hbw, hbhull⟩
      exact crossConn_insert_bound_of_proj hr hρ hE2 ih hproj_x hproj_y u v (hcl1_ins ▸ hconn)
    · rw [hcl1_eq] at hconn
      exact ih u v hconn

/-- Corollary of `\label{lemma-L-inf-lb1}` and `\label{lemma-L-inf-lb2}`: for every final blue
site `x`, there exist `s₂` black sites in column `x.1` within distance `R = 2 * r * ρ` of `x`,
and an enhanced black site in row `x.2` within horizontal distance `2 * r * ρ` of `x`. -/
theorem infL_finalBlue_props {r s₁ s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ)
    (hE1 : InfLE1 r s₁ ρ A H ξ₀) (hE2 : InfLE2 r ρ A H ξ₀)
    {x : ℤ × ℤ} (hx : x ∈ infLFinalBlue r s₁ s₂ ρ A H ξ₀) :
    (∃ w : ℤ × ℤ, w.2 = x.2 ∧ |w.1 - x.1| < (infLBlueRad r ρ : ℤ) ∧
      IsInfLEnhancedBlack r s₁ ρ A H ξ₀ w) ∧
    (∃ V : Finset (ℤ × ℤ), #V = s₂ ∧
      (V : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      ∀ z ∈ V, z.1 = x.1 ∧ |z.2 - x.2| < (infLBlueRad r ρ : ℤ)) := by
  rw [infLFinalBlue_def] at hx
  obtain ⟨⟨w, hwy, hwhull, hwenh⟩, ⟨_, V, hVcard, hVsub, hVprop⟩⟩ :=
    infL_lb1 hE1 hE2 #(infLBox A H) x hx
  have hdiam := infL_lb2 hs₂ hr hρ hE1 hE2 #(infLBox A H)
  have hdist_hull : ∀ z, InClusterHull ρ ((ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))) ∪
      infLBlueSeq r s₁ s₂ ρ A H ξ₀ #(infLBox A H)) x z →
      |z.1 - x.1| < (infLBlueRad r ρ : ℤ) ∧ |z.2 - x.2| < (infLBlueRad r ρ : ℤ) := by
    intro z ⟨⟨u1, _, hu1, _⟩, ⟨v1, _, hv1, _⟩, ⟨u2, _, hu2, _⟩, ⟨v2, _, hv2, _⟩⟩
    have h1 := (hdiam x u1 hu1).1; have h2 := (hdiam x v1 hv1).1
    have h3 := (hdiam x u2 hu2).2; have h4 := (hdiam x v2 hv2).2
    simp only [abs_lt] at h1 h2 h3 h4 ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  refine ⟨⟨w, hwy, (hdist_hull w hwhull).1, hwenh⟩,
    ⟨V, hVcard, hVsub, fun z hz ↦ ⟨(hVprop z hz).1, (hdist_hull z (hVprop z hz).2.2).2⟩⟩⟩

end StageTwoAndHulls

/-! ### 4. Inertness witness (`\label{lemma-L-inf-lb3}`, deterministic part) -/

section LemmaLB3Det

/-- The colored configuration `infLColoredSet` is inert on `B` for `infiniteLZeroSet r s₁ s₂` if
no uncolored site `x ∈ B` can become occupied in one step. -/
def IsInfLInertOnBox (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∀ x ∈ (infLBox A H : Set (ℤ × ℤ)), x ∉ infLColoredSet r s₁ s₂ ρ A H ξ₀ →
    (crossHorizCount ρ x (infLColoredSet r s₁ s₂ ρ A H ξ₀),
      crossVertCount ρ x (infLColoredSet r s₁ s₂ ρ A H ξ₀)) ∈ infiniteLZeroSet r s₁ s₂

theorem isInfLInertOnBox_def (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    IsInfLInertOnBox r s₁ s₂ ρ A H ξ₀ ↔
      ∀ x ∈ (infLBox A H : Set (ℤ × ℤ)), x ∉ infLColoredSet r s₁ s₂ ρ A H ξ₀ →
        (crossHorizCount ρ x (infLColoredSet r s₁ s₂ ρ A H ξ₀),
          crossVertCount ρ x (infLColoredSet r s₁ s₂ ρ A H ξ₀)) ∈ infiniteLZeroSet r s₁ s₂ := by
  exact Iff.rfl

/-- Assisting-box event at column `c`: there exists `y₀ ∈ [-H, H]` such that the box
`[c - D₁, c + D₁] × [y₀ - ρ, y₀ + ρ]` contains at least `r` black sites in `B`. -/
def infLAssistEvent (r ρ A H : ℕ) (c : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | ∃ y₀ : ℤ, |y₀| ≤ (H : ℤ) ∧
    ∃ W : Finset (ℤ × ℤ), #W = r ∧
      (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      ∀ z ∈ W, |z.1 - c| ≤ (infLSatDist r ρ : ℤ) ∧ |z.2 - y₀| ≤ (ρ : ℤ)}

theorem infLAssistEvent_def (r ρ A H : ℕ) (c : ℤ) :
    infLAssistEvent r ρ A H c =
      {ξ₀ | ∃ y₀ : ℤ, |y₀| ≤ (H : ℤ) ∧
        ∃ W : Finset (ℤ × ℤ), #W = r ∧
          (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
          ∀ z ∈ W, |z.1 - c| ≤ (infLSatDist r ρ : ℤ) ∧ |z.2 - y₀| ≤ (ρ : ℤ)} := by rfl

theorem isUpperSet_infLAssistEvent (r ρ A H : ℕ) (c : ℤ) :
    IsUpperSet (infLAssistEvent r ρ A H c) := by
  intro ξ₁ ξ₂ hsub ⟨y₀, hy₀, W, hWc, hWsub, hWbnd⟩
  exact ⟨y₀, hy₀, W, hWc, fun z hz ↦ ⟨hsub (hWsub hz).1, (hWsub hz).2⟩, hWbnd⟩

theorem infLAssistEvent_iff_inter_box (r ρ A H : ℕ) (c : ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    ξ₀ ∈ infLAssistEvent r ρ A H c ↔
      ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∈ infLAssistEvent r ρ A H c := by
  simp only [infLAssistEvent, Set.mem_ofPred_eq, Set.inter_assoc, Set.inter_self]

/-- Deterministic core of **`\label{lemma-L-inf-lb3}`**: under `(E1)` and `(E2)`, if the final
colored configuration is not inert on `B`, then there exist `c ∈ [-A, A]` and `s₁ - 1` distinct
saturated columns `cs : Fin (s₁ - 1) → [c - D₁, c + D₁]` such that `ξ₀` satisfies the `s₁`-fold
disjoint-witness event for the `s₁ - 1` saturation events together with `infLAssistEvent c`. -/
theorem infL_lb3_not_inert_implies_disjoint_witness {r s₁ s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ)
    (hE1 : InfLE1 r s₁ ρ A H ξ₀) (hE2 : InfLE2 r ρ A H ξ₀)
    (hnot : ¬ IsInfLInertOnBox r s₁ s₂ ρ A H ξ₀) :
    ∃ c : ℤ, |c| ≤ (A : ℤ) ∧
      ∃ cs : Fin (s₁ - 1) → ℤ, Function.Injective cs ∧
        (∀ i, |cs i - c| ≤ (infLSatDist r ρ : ℤ)) ∧
        ξ₀ ∈ disjointWitnessEvent (infLBox A H) s₁
          (fun i : Fin s₁ ↦
            if hi : i.1 < s₁ - 1 then
              {ξ | IsInfLSaturatedLine r ρ A H ξ (cs ⟨i.1, hi⟩)}
            else infLAssistEvent r ρ A H c) := by
  classical
  let K := ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))
  let R := infLRedSet r ρ A H ξ₀
  let S := infLColoredSet r s₁ s₂ ρ A H ξ₀
  rw [isInfLInertOnBox_def] at hnot; push Not at hnot
  obtain ⟨x, hxB, hxnotS, hxout⟩ := hnot
  rw [mem_infiniteLZeroSet_not_iff] at hxout
  have hv_ge : r ≤ crossVertCount ρ x S := by
    rcases hxout with h1 | h2
    · exact h1
    · exact absurd h2 (infLBlueSeq_inert_at_card r s₁ s₂ ρ A H ξ₀ x hxB hxnotS)
  have hc_abs : |x.1| ≤ (A : ℤ) := (mem_infLBox.mp hxB).1
  have hy_abs : |x.2| ≤ (H : ℤ) := (mem_infLBox.mp hxB).2
  have hc_not_sat : ¬ IsInfLSaturatedLine r ρ A H ξ₀ x.1 := by
    intro hsat; apply hxnotS
    by_cases hbl : x ∈ ξ₀
    · exact Or.inl (Or.inl ⟨hbl, hxB⟩)
    · exact Or.inl (Or.inr ⟨hxB, hbl, hsat⟩)
  rw [crossVertCount_def] at hv_ge
  let hfinV := (crossVertNhd ρ x).finite_toSet.inter_of_left S
  have hcardV : r ≤ #hfinV.toFinset := by rwa [Set.ncard_eq_toFinset_card _ hfinV] at hv_ge
  obtain ⟨V₀, hV₀sub, hV₀card⟩ := Finset.exists_subset_card_eq hcardV
  have hV₀_mem : ∀ z ∈ V₀, z.1 = x.1 ∧ |z.2 - x.2| ≤ (ρ : ℤ) ∧
      (z ∈ K ∨ z ∈ infLFinalBlue r s₁ s₂ ρ A H ξ₀) := fun z hz ↦ by
    have hz' := (Set.Finite.mem_toFinset hfinV).mp (hV₀sub hz)
    have hzv := mem_crossVertNhd.mp hz'.1
    refine ⟨hzv.1, hzv.2, ?_⟩
    rcases hz'.2 with (hK | hR) | hB
    · exact Or.inl hK
    · exact absurd (hzv.1 ▸ hR.2.2) hc_not_sat
    · exact Or.inr hB
  let Jred : Finset ℤ :=
    (Finset.Icc (x.1 - (infLSatDist r ρ : ℤ)) (x.1 + (infLSatDist r ρ : ℤ))).filter
      (fun c' ↦ IsInfLSaturatedLine r ρ A H ξ₀ c')
  have hJred_lt : #Jred < s₁ := by
    refine infL_card_saturatedLines_nearby_lt hE1 hE2
      (fun c' hc' ↦ (Finset.mem_filter.mp hc').2) (fun c₁ hc₁ c₂ hc₂ ↦ ?_)
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hc₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hc₂).1
    rw [infLNearbyDist_def, abs_le]; omega
  let offRow : ℤ → Set (ℤ × ℤ) := fun y ↦
    (((Finset.Icc (x.1 - (infLSatDist r ρ : ℤ)) (x.1 + (infLSatDist r ρ : ℤ))) \ Jred).image
      (fun c' ↦ (c', y)) : Set (ℤ × ℤ)) ∩ K
  have hblue_off : ∀ z ∈ V₀, z ∈ infLFinalBlue r s₁ s₂ ρ A H ξ₀ →
      s₁ - #Jred ≤ (offRow z.2).ncard := by
    intro z hz hzB
    obtain ⟨⟨w, hwy, hwdist, _, cw, hcw_dist, hcw_cnt⟩, _⟩ :=
      infL_finalBlue_props hs₂ hr hρ hE1 hE2 hzB
    have hz1 : z.1 = x.1 := (hV₀_mem z hz).1
    let hfinH := (crossHorizNhd ρ (cw, w.2)).finite_toSet.inter_of_left (K ∪ R)
    have hcntH : s₁ ≤ #hfinH.toFinset := by
      rw [crossHorizCount_def] at hcw_cnt; rwa [Set.ncard_eq_toFinset_card _ hfinH] at hcw_cnt
    let F_in := hfinH.toFinset.filter (fun u ↦ u.1 ∈ Jred)
    let F_out := hfinH.toFinset.filter (fun u ↦ u.1 ∉ Jred)
    have hFin_le : #F_in ≤ #Jred := by
      have hinj : Set.InjOn Prod.fst (F_in : Set (ℤ × ℤ)) := fun a ha b hb hab ↦ by
        have ha' := (Set.Finite.mem_toFinset hfinH).mp (Finset.mem_filter.mp ha).1
        have hb' := (Set.Finite.mem_toFinset hfinH).mp (Finset.mem_filter.mp hb).1
        exact Prod.ext hab
          ((mem_crossHorizNhd.mp ha'.1).2.trans (mem_crossHorizNhd.mp hb'.1).2.symm)
      calc #F_in = #(F_in.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #Jred := Finset.card_le_card fun c' hc' ↦ by
            rw [Finset.mem_image] at hc'; obtain ⟨u, hu, rfl⟩ := hc'
            exact (Finset.mem_filter.mp hu).2
    have hFout_ge : s₁ - #Jred ≤ #F_out := by
      have hadd := Finset.card_filter_add_card_filter_not (s := hfinH.toFinset)
        (p := fun u : ℤ × ℤ ↦ u.1 ∈ Jred)
      dsimp only [F_in, F_out] at hFin_le ⊢; omega
    have hFout_sub : (F_out : Set (ℤ × ℤ)) ⊆ offRow z.2 := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hum := (Set.Finite.mem_toFinset hfinH).mp hu'.1
      have huh := mem_crossHorizNhd.mp hum.1
      have hu_close : |u.1 - x.1| ≤ (infLSatDist r ρ : ℤ) := by
        have hmul : (infLBlueRad r ρ : ℤ) + 2 * (ρ : ℤ) = (infLSatDist r ρ : ℤ) := by
          rw [infLBlueRad_def, infLSatDist_def]; push_cast; ring
        have h1 := huh.1; rw [abs_le] at h1 hcw_dist ⊢; rw [abs_lt] at hwdist; omega
      have hu_not_sat : ¬ IsInfLSaturatedLine r ρ A H ξ₀ u.1 := fun hsat ↦ hu'.2 <|
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by rw [abs_le] at hu_close; omega), hsat⟩
      have huK : u ∈ K := hum.2.resolve_right (fun hR ↦ hu_not_sat hR.2.2)
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr (by rw [abs_le] at hu_close; omega), hu'.2⟩,
        Prod.ext rfl (huh.2.trans hwy).symm⟩), huK⟩
    calc s₁ - #Jred ≤ #F_out := hFout_ge
      _ = (F_out : Set (ℤ × ℤ)).ncard := (Set.ncard_coe_finset F_out).symm
      _ ≤ (offRow z.2).ncard :=
          Set.ncard_le_ncard hFout_sub ((Finset.finite_toSet _).inter_of_left K)
  have hJred_eq : #Jred = s₁ - 1 := by
    by_contra hne
    have htwo : 2 ≤ s₁ - #Jred := by omega
    let Srows : Finset ℤ := V₀.image Prod.snd
    have hSrows_card : #Srows = r := by
      have hinj : Set.InjOn Prod.snd (V₀ : Set (ℤ × ℤ)) := fun a ha b hb hab ↦
        Prod.ext ((hV₀_mem a ha).1.trans (hV₀_mem b hb).1.symm) hab
      rw [Finset.card_image_of_injOn hinj, hV₀card]
    have hSrows_ne : Srows.Nonempty := Finset.card_pos.mp (hSrows_card ▸ hr)
    let y₀ := Srows.min' hSrows_ne
    have hy₀_mem : y₀ ∈ Srows := Finset.min'_mem Srows hSrows_ne
    have hy₀_abs : |y₀| ≤ (H : ℤ) := by
      rw [Finset.mem_image] at hy₀_mem
      obtain ⟨z, hz, hzy⟩ := hy₀_mem
      rw [← hzy]
      rcases (hV₀_mem z hz).2.2 with hK | hB
      · exact (mem_infLBox.mp hK.2).2
      · exact (mem_infLBox.mp (infLBlueSeq_subset_box r s₁ s₂ ρ A H ξ₀ _ hB)).2
    have hSrows_win : ∀ y ∈ Srows, y₀ ≤ y ∧ y ≤ y₀ + (infLSatDist r ρ : ℤ) := by
      intro y hy; refine ⟨Finset.min'_le Srows y hy, ?_⟩
      rw [Finset.mem_image] at hy hy₀_mem
      obtain ⟨z, hz, rfl⟩ := hy; obtain ⟨z₀, hz₀, hz₀eq⟩ := hy₀_mem
      have h1 := (hV₀_mem z hz).2.1; have h2 := (hV₀_mem z₀ hz₀).2.1
      have hD1 : (2 * ρ : ℤ) ≤ (infLSatDist r ρ : ℤ) := by
        rw [infLSatDist_def]; exact_mod_cast (by nlinarith : 2 * ρ ≤ (2 * r + 2) * ρ)
      rw [abs_le] at h1 h2; omega
    have hSrows_sat : ∀ y ∈ Srows, IsInfLSatRow r ρ A H ξ₀ x.1 y := by
      intro y hy; rw [Finset.mem_image] at hy; obtain ⟨z, hz, rfl⟩ := hy
      rcases (hV₀_mem z hz).2.2 with hK | hB
      · exact Or.inl (by rwa [← (hV₀_mem z hz).1])
      · have hge2 := htwo.trans (hblue_off z hz hB)
        have hfinOff : (offRow z.2).Finite := (Finset.finite_toSet _).inter_of_left K
        have hlt1 : 1 < #hfinOff.toFinset := by
          rw [← Set.ncard_eq_toFinset_card _ hfinOff]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt1
        rw [Set.Finite.mem_toFinset] at hu hv
        obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu.1)
        obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv.1)
        have hc₁I := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc₁).1
        have hc₂I := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc₂).1
        exact Or.inr ⟨c₁, c₂, fun heq ↦ huv (by simp [heq]),
          abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, hu.2, hv.2⟩
    exact hc_not_sat ⟨hc_abs, y₀, hy₀_abs, Srows, hSrows_card, hSrows_win, hSrows_sat⟩
  have hex_assist : ∀ z ∈ V₀, ∃ a : ℤ × ℤ, a ∈ K ∧ a.2 = z.2 ∧
      |a.1 - x.1| ≤ (infLSatDist r ρ : ℤ) ∧ a.1 ∉ Jred := fun z hz ↦ by
    rcases (hV₀_mem z hz).2.2 with hK | hB
    · exact ⟨z, hK, rfl, by rw [(hV₀_mem z hz).1, sub_self, abs_zero]; positivity,
        fun hmem ↦ hc_not_sat ((hV₀_mem z hz).1 ▸ (Finset.mem_filter.mp hmem).2)⟩
    · have hge1 : 1 ≤ (offRow z.2).ncard := (by omega : 1 ≤ s₁ - #Jred).trans (hblue_off z hz hB)
      obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := offRow z.2) (by omega)
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha.1)
      have hc'I := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc').1
      exact ⟨(c', z.2), ha.2, rfl, abs_le.mpr ⟨by omega, by omega⟩, (Finset.mem_sdiff.mp hc').2⟩
  let aSite : ℤ × ℤ → ℤ × ℤ := fun z ↦
    if hz : z ∈ V₀ then Classical.choose (hex_assist z hz) else (0, 0)
  have haSite_spec : ∀ z (hz : z ∈ V₀), aSite z ∈ K ∧ (aSite z).2 = z.2 ∧
      |(aSite z).1 - x.1| ≤ (infLSatDist r ρ : ℤ) ∧ (aSite z).1 ∉ Jred := fun z hz ↦ by
    have heq : aSite z = Classical.choose (hex_assist z hz) := by simp only [aSite, hz, ↓reduceDIte]
    rw [heq]; exact Classical.choose_spec (hex_assist z hz)
  let Wassist : Finset (ℤ × ℤ) := V₀.image aSite
  have hWassist_card : #Wassist = r := by
    have hinj : Set.InjOn aSite (V₀ : Set (ℤ × ℤ)) := fun u hu v hv heq ↦ by
      have hy : u.2 = v.2 :=
        (haSite_spec u hu).2.1.symm.trans ((congrArg Prod.snd heq).trans (haSite_spec v hv).2.1)
      exact Prod.ext ((hV₀_mem u hu).1.trans (hV₀_mem v hv).1.symm) hy
    rw [Finset.card_image_of_injOn hinj, hV₀card]
  have hWassist_prop : ∀ a ∈ Wassist, a ∈ K ∧ |a.1 - x.1| ≤ (infLSatDist r ρ : ℤ) ∧
      |a.2 - x.2| ≤ (ρ : ℤ) ∧ a.1 ∉ Jred := fun a ha ↦ by
    rw [Finset.mem_image] at ha; obtain ⟨z, hz, rfl⟩ := ha
    have hsp := haSite_spec z hz
    exact ⟨hsp.1, hsp.2.2.1, hsp.2.1 ▸ (hV₀_mem z hz).2.1, hsp.2.2.2⟩
  let Sassist : Finset ℤ := Wassist.image Prod.snd
  have hSassist_card : #Sassist = r := by
    have hinj : Set.InjOn Prod.snd (Wassist : Set (ℤ × ℤ)) := fun u hu v hv hab ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨zu, hzu, rfl⟩ := hu; obtain ⟨zv, hzv, rfl⟩ := hv
      have hzeq : zu = zv := Prod.ext ((hV₀_mem zu hzu).1.trans (hV₀_mem zv hzv).1.symm)
        ((haSite_spec zu hzu).2.1.symm.trans (hab.trans (haSite_spec zv hzv).2.1))
      subst hzeq; rfl
    rw [Finset.card_image_of_injOn hinj, hWassist_card]
  have hdisj_assist : ∀ c' ∈ Jred, ∀ y' : ℤ, ∀ S' : Finset ℤ,
      #S' = r → (∀ y ∈ S', y' ≤ y ∧ y ≤ y' + (infLSatDist r ρ : ℤ)) →
      (∀ y ∈ S', IsInfLSatRow r ρ A H ξ₀ c' y) → Disjoint Sassist S' := by
    intro c' hc' y' S' hS'c hS'w hS's
    have hc'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hc').1
    have hc'dist : |c' - x.1| ≤ (infLSatDist r ρ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    rw [Finset.disjoint_left]
    intro yStar hySa hyS'
    refine contradict_infLE2_of_row_overlap hE2 hSassist_card hS'c (c₀ := x.1) (yStar := yStar)
      ?_ ?_ ?_
    · intro y hy; rw [Finset.mem_inter] at hy
      obtain ⟨a, haW, hay⟩ := Finset.mem_image.mp hy.1
      have hap := hWassist_prop a haW
      rcases hS's y hy.2 with hb | ⟨x₁, x₂, hne, hd1, hd2, hb1, hb2⟩
      · refine ⟨{a, (c', y)},
          Finset.card_pair (fun heq ↦ hap.2.2.2 ((congrArg Prod.fst heq) ▸ hc')), ?_, ?_⟩
        · intro u hu; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hap.1
          · exact hb
        · intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact ⟨hay, by have := hap.2.1; rw [abs_le] at this ⊢; omega⟩
          · exact ⟨rfl, by rw [abs_le] at hc'dist ⊢; omega⟩
      · refine ⟨{(x₁, y), (x₂, y)}, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1), ?_, ?_⟩
        · intro u hu; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        · intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact ⟨rfl, by rw [abs_le] at hd1 hc'dist ⊢; omega⟩
          · exact ⟨rfl, by rw [abs_le] at hd2 hc'dist ⊢; omega⟩
    · intro y hy; rw [Finset.mem_sdiff, Finset.mem_union] at hy
      rcases hy.1 with hy1 | hy2
      · obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hy1
        have hap := hWassist_prop a haW
        exact ⟨{a}, Finset.card_singleton _, fun u hu ↦ by
            rw [Finset.mem_coe, Finset.mem_singleton] at hu; exact hu ▸ hap.1, fun u hu ↦ by
          rw [Finset.mem_singleton] at hu; subst hu
          exact ⟨rfl, by have := hap.2.1; rw [abs_le] at this ⊢; omega⟩⟩
      · rcases hS's y hy2 with hb | ⟨x₁, _, _, hd1, _, hb1, _⟩
        · exact ⟨{(c', y)}, Finset.card_singleton _, fun u hu ↦ by
            rw [Finset.mem_coe, Finset.mem_singleton] at hu; exact hu ▸ hb, fun u hu ↦ by
            rw [Finset.mem_singleton] at hu; subst hu
            exact ⟨rfl, by rw [abs_le] at hc'dist ⊢; omega⟩⟩
        · exact ⟨{(x₁, y)}, Finset.card_singleton _, fun u hu ↦ by
            rw [Finset.mem_coe, Finset.mem_singleton] at hu; exact hu ▸ hb1, fun u hu ↦ by
            rw [Finset.mem_singleton] at hu; subst hu
            exact ⟨rfl, by rw [abs_le] at hd1 hc'dist ⊢; omega⟩⟩
    · intro y hy; rw [Finset.mem_union] at hy
      rcases hy with h1 | h2
      · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a2, ha2, ha2y⟩ := Finset.mem_image.mp hySa
        have b1 := (hWassist_prop a1 ha1).2.2.1; have b2 := (hWassist_prop a2 ha2).2.2.1
        have hD1 : (2 * ρ : ℤ) ≤ (infLSatDist r ρ : ℤ) := by
          rw [infLSatDist_def]; exact_mod_cast (by nlinarith : 2 * ρ ≤ (2 * r + 2) * ρ)
        rw [abs_le] at b1 b2 ⊢; omega
      · have a := hS'w y h2; have b := hS'w yStar hyS'; rw [abs_le]; omega
  let e : Fin (s₁ - 1) ≃ Jred :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJred_eq])).symm
  let cs : Fin (s₁ - 1) → ℤ := fun i ↦ (e i).1
  have hcs_inj : Function.Injective cs := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hcs_dist : ∀ i, |cs i - x.1| ≤ (infLSatDist r ρ : ℤ) := fun i ↦ by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp (e i).2).1
    exact abs_le.mpr ⟨by dsimp only [cs]; omega, by dsimp only [cs]; omega⟩
  have hwit : ∀ i : Fin (s₁ - 1), ∃ W : Finset (ℤ × ℤ), ∃ S' : Finset ℤ,
      #S' = r ∧ (∃ y₀ : ℤ, ∀ y ∈ S', y₀ ≤ y ∧ y ≤ y₀ + (infLSatDist r ρ : ℤ)) ∧
      (∀ y ∈ S', IsInfLSatRow r ρ A H ξ₀ (cs i) y) ∧
      (W : Set (ℤ × ℤ)) ⊆ K ∧ (∀ z ∈ W, z.2 ∈ S') ∧
      IsInfLSaturatedLine r ρ A H (W : Set (ℤ × ℤ)) (cs i) := fun i ↦ by
    obtain ⟨hc, y₀, hy₀, S', hSc, hSw, hSs⟩ := (Finset.mem_filter.mp (e i).2).2
    obtain ⟨W, hWsub, hWrows, hWsat⟩ := exists_satLine_witness hc hy₀ hSc hSw hSs
    exact ⟨W, S', hSc, ⟨y₀, hSw⟩, hSs, hWsub, hWrows, hWsat⟩
  let Wf : Fin s₁ → Finset (ℤ × ℤ) := fun i ↦
    if hi : i.1 < s₁ - 1 then Classical.choose (hwit ⟨i.1, hi⟩) else Wassist
  refine ⟨x.1, hc_abs, cs, hcs_inj, hcs_dist, ?_⟩
  rw [disjointWitnessEvent_def]
  refine ⟨Wf, fun i z hz ↦ ?_, fun i j hij ↦ ?_, fun i z hz ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [Wf] at hz; split_ifs at hz with hi
    · obtain ⟨_, _, _, _, hsub, _, _⟩ := Classical.choose_spec (hwit ⟨i.1, hi⟩); exact (hsub hz).2
    · exact (hWassist_prop z hz).1.2
  · rw [Function.onFun, Finset.disjoint_left]; intro z hzi hzj
    dsimp only [Wf] at hzi hzj
    by_cases hi : i.1 < s₁ - 1 <;> by_cases hj : j.1 < s₁ - 1
    · simp only [hi, hj, ↓reduceDIte] at hzi hzj
      obtain ⟨Si, hSci, ⟨yi, hSwi⟩, hSsi, _, hWri, _⟩ := Classical.choose_spec (hwit ⟨i.1, hi⟩)
      obtain ⟨Sj, hScj, ⟨yj, hSwj⟩, hSsj, _, hWrj, _⟩ := Classical.choose_spec (hwit ⟨j.1, hj⟩)
      have hne_c : cs ⟨i.1, hi⟩ ≠ cs ⟨j.1, hj⟩ := fun heq ↦
        hij (Fin.ext (by simpa using congrArg Fin.val (hcs_inj heq)))
      have hclose_c : |cs ⟨i.1, hi⟩ - cs ⟨j.1, hj⟩| ≤ (infLNearbyDist r ρ : ℤ) := by
        have h1 := hcs_dist ⟨i.1, hi⟩; have h2 := hcs_dist ⟨j.1, hj⟩
        rw [infLNearbyDist_def]; rw [abs_le] at h1 h2 ⊢; omega
      have hdisj := infL_lb0_disjoint_saturating_rows hE2 hne_c hclose_c hSci hScj hSwi hSwj
        hSsi hSsj
      exact Finset.disjoint_left.mp hdisj (hWri z hzi) (hWrj z hzj)
    · simp only [hi, hj, ↓reduceDIte] at hzi hzj
      obtain ⟨Si, hSci, ⟨yi, hSwi⟩, hSsi, _, hWri, _⟩ := Classical.choose_spec (hwit ⟨i.1, hi⟩)
      have hdisj := hdisj_assist (cs ⟨i.1, hi⟩) (e ⟨i.1, hi⟩).2 yi Si hSci hSwi hSsi
      exact Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨z, hzj, rfl⟩) (hWri z hzi)
    · simp only [hi, hj, ↓reduceDIte] at hzi hzj
      obtain ⟨Sj, hScj, ⟨yj, hSwj⟩, hSsj, _, hWrj, _⟩ := Classical.choose_spec (hwit ⟨j.1, hj⟩)
      have hdisj := hdisj_assist (cs ⟨j.1, hj⟩) (e ⟨j.1, hj⟩).2 yj Sj hScj hSwj hSsj
      exact Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨z, hzi, rfl⟩) (hWrj z hzj)
    · exact hij (Fin.ext (by omega))
  · dsimp only [Wf] at hz; split_ifs at hz with hi
    · obtain ⟨_, _, _, _, hsub, _, _⟩ := Classical.choose_spec (hwit ⟨i.1, hi⟩); exact (hsub hz).1
    · exact (hWassist_prop z hz).1.1
  · dsimp only [Wf]; split_ifs with hi
    · obtain ⟨_, _, _, _, _, _, hsat⟩ := Classical.choose_spec (hwit ⟨i.1, hi⟩); exact hsat
    · exact ⟨x.2, hy_abs, Wassist, hWassist_card, fun z hz ↦ ⟨hz, (hWassist_prop z hz).1.2⟩,
        fun z hz ↦ ⟨(hWassist_prop z hz).2.1, (hWassist_prop z hz).2.2.1⟩⟩

end LemmaLB3Det

end Papers.arxiv_2305_04378
