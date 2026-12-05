module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Artur Riazanov, Anastasia
   Sofronova, Dmitry Sokolov, "Top-Down Lower Bounds for Depth-Four Circuits", arXiv:2304.02555,
   https://arxiv.org/abs/2304.02555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_02555.Defs
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rao's Spread Lemma (Robust Sunflower Satisfiability)

Proves **Lemma `lem:satisfy`** (`depth-4.tex:271-276`, Rao 2020 Lemma 4) unconditionally under
standard Lean axioms via the Park–Pham fragment injection, an adaptive multi-round halving process,
and `S_n`-symmetry slice coupling.

## Main definitions

* `Papers.arxiv_2304_02555.Covers`: set-family covering relation.
* `Papers.arxiv_2304_02555.coverCost`: `q`-weighted cost `∑ G ∈ 𝒢, q ^ |G|` of a cover.

## Main results

* `Papers.arxiv_2304_02555.rao_spread_lemma_count`: fixed-size slice form of Rao's Spread Lemma.
* `Papers.arxiv_2304_02555.rao_spread_lemma`: Lemma `lem:satisfy` (`depth-4.tex:271-276`) with
  explicit universal constant `C = 6000`.
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib

section CoversAndFragments

variable {n : ℕ}

/-- A set family `𝒢` covers `ℋ` if every `S ∈ ℋ` contains some `G ∈ 𝒢`. -/
def Covers (𝒢 ℋ : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ ℋ, ∃ G ∈ 𝒢, G ⊆ S

/-- The `q`-cost `∑ G ∈ 𝒢, q ^ |G|` of a set family `𝒢`. -/
def coverCost (q : ℝ) (𝒢 : Finset (Finset (Fin n))) : ℝ :=
  ∑ G ∈ 𝒢, q ^ #G

/-- Every cover of a nonempty `κ`-spread family has `κ⁻¹`-cost at least `1`. -/
theorem one_le_coverCost_of_isSpread {𝒜 𝒢 : Finset (Finset (Fin n))} (h𝒜 : 𝒜.Nonempty)
    {κ : ℝ} (hsp : IsSpread κ 𝒜) (hcov : Covers 𝒢 𝒜) :
    1 ≤ coverCost κ⁻¹ 𝒢 := by
  classical
  have h𝒜pos : (0 : ℝ) < (#𝒜 : ℝ) := by exact_mod_cast h𝒜.card_pos
  have hsub : 𝒜 ⊆ 𝒢.biUnion fun G => 𝒜.filter (G ⊆ ·) := by
    intro S hS
    obtain ⟨G, hG, hGS⟩ := hcov S hS
    exact mem_biUnion.mpr ⟨G, hG, mem_filter.mpr ⟨hS, hGS⟩⟩
  have hcard : (#𝒜 : ℝ) ≤ ∑ G ∈ 𝒢, (#(𝒜.filter (G ⊆ ·)) : ℝ) := by
    have hnat : #𝒜 ≤ ∑ G ∈ 𝒢, #(𝒜.filter (G ⊆ ·)) :=
      (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast hnat
  have hterm : ∀ G ∈ 𝒢, (#(𝒜.filter (G ⊆ ·)) : ℝ) ≤ (#𝒜 : ℝ) * (κ⁻¹) ^ #G := by
    intro G _
    have h1 := (div_le_iff₀ h𝒜pos).mp (isSpread_iff.mp hsp G)
    rw [inv_pow]
    linarith
  have hmul : (#𝒜 : ℝ) * 1 ≤ (#𝒜 : ℝ) * coverCost κ⁻¹ 𝒢 := by
    calc (#𝒜 : ℝ) * 1
        = (#𝒜 : ℝ) := mul_one _
      _ ≤ ∑ G ∈ 𝒢, (#(𝒜.filter (G ⊆ ·)) : ℝ) := hcard
      _ ≤ ∑ G ∈ 𝒢, (#𝒜 : ℝ) * (κ⁻¹) ^ #G := Finset.sum_le_sum hterm
      _ = (#𝒜 : ℝ) * coverCost κ⁻¹ 𝒢 := by rw [← Finset.mul_sum, coverCost]
  exact le_of_mul_le_mul_left hmul h𝒜pos

/-- Minimal residual fragment `S* \ Z` minimizing `|S' \ Z|` over `S' ∈ ℋ` with `S' ⊆ Z ∪ S`. -/
private noncomputable def minFrag (ℋ : Finset (Finset (Fin n))) (Z S : Finset (Fin n)) :
    Finset (Fin n) :=
  if hS : S ∈ ℋ then
    let cand := ℋ.filter fun S' => S' ⊆ Z ∪ S
    have hne : cand.Nonempty := ⟨S, mem_filter.mpr ⟨hS, subset_union_right⟩⟩
    (Finset.exists_min_image cand (fun S' => #(S' \ Z)) hne).choose \ Z
  else ∅

/-- Family of minimal residual fragments `{minFrag ℋ Z S : S ∈ ℋ}`. -/
private noncomputable def fragFamily (ℋ : Finset (Finset (Fin n))) (Z : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  ℋ.image (minFrag ℋ Z)

private theorem minFrag_spec {ℋ : Finset (Finset (Fin n))} {Z S : Finset (Fin n)} (hS : S ∈ ℋ) :
    ∃ S' ∈ ℋ, S' ⊆ Z ∪ S ∧ minFrag ℋ Z S = S' \ Z ∧
      ∀ T' ∈ ℋ, T' ⊆ Z ∪ S → #(minFrag ℋ Z S) ≤ #(T' \ Z) := by
  classical
  simp only [minFrag, hS, ↓reduceDIte]
  set cand := ℋ.filter fun S' => S' ⊆ Z ∪ S
  have hne : cand.Nonempty := ⟨S, mem_filter.mpr ⟨hS, subset_union_right⟩⟩
  have hspec := (Finset.exists_min_image cand (fun S' => #(S' \ Z)) hne).choose_spec
  set S' := (Finset.exists_min_image cand (fun S' => #(S' \ Z)) hne).choose
  have hS'mem := mem_filter.mp hspec.1
  refine ⟨S', hS'mem.1, hS'mem.2, rfl, fun T' hT' hT'sub => ?_⟩
  exact hspec.2 T' (mem_filter.mpr ⟨hT', hT'sub⟩)

private theorem minFrag_subset_self {ℋ : Finset (Finset (Fin n))} {Z S : Finset (Fin n)}
    (hS : S ∈ ℋ) : minFrag ℋ Z S ⊆ S := by
  obtain ⟨S', _, hS'sub, heq, _⟩ := minFrag_spec hS
  rw [heq]
  intro x hx
  have hx1 := mem_sdiff.mp hx
  rcases mem_union.mp (hS'sub hx1.1) with hxZ | hxS
  · exact (hx1.2 hxZ).elim
  · exact hxS

private theorem minFrag_disjoint {ℋ : Finset (Finset (Fin n))} {Z S : Finset (Fin n)}
    (hS : S ∈ ℋ) : Disjoint (minFrag ℋ Z S) Z := by
  obtain ⟨S', _, _, heq, _⟩ := minFrag_spec hS
  rw [heq]
  exact disjoint_sdiff_self_left

private theorem minFrag_exists_mem {ℋ : Finset (Finset (Fin n))} {Z S : Finset (Fin n)}
    (hS : S ∈ ℋ) : ∃ S' ∈ ℋ, S' ⊆ Z ∪ minFrag ℋ Z S := by
  obtain ⟨S', hS', _, heq, _⟩ := minFrag_spec hS
  refine ⟨S', hS', ?_⟩
  rw [heq]
  intro x hx
  by_cases hxZ : x ∈ Z
  · exact mem_union_left _ hxZ
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxZ⟩)

private theorem covers_fragFamily (ℋ : Finset (Finset (Fin n))) (Z : Finset (Fin n)) :
    Covers (fragFamily ℋ Z) ℋ := by
  classical
  intro S hS
  exact ⟨minFrag ℋ Z S, mem_image_of_mem _ hS, minFrag_subset_self hS⟩

/-- **Park–Pham fragment counting lemma**: summing over all `Z ∈ ([n] choose w)`, the total
number of size-`t` minimal fragments in `fragFamily ℋ Z` is at most
`(n choose (w + t)) * (ℓ choose t)` whenever every set in `ℋ` has size `≤ ℓ`. -/
private theorem sum_card_fragFamily_slice_le {ℋ : Finset (Finset (Fin n))} {ℓ : ℕ}
    (hℓ : ∀ S ∈ ℋ, #S ≤ ℓ) (w t : ℕ) :
    (∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
      #((fragFamily ℋ Z).filter fun T => #T = t)) ≤
      n.choose (w + t) * ℓ.choose t := by
  classical
  let canon (U : Finset (Fin n)) : Finset (Fin n) :=
    if h : ∃ S ∈ ℋ, S ⊆ U then h.choose else ∅
  have hcanon_mem : ∀ U, (∃ S ∈ ℋ, S ⊆ U) → canon U ∈ ℋ ∧ canon U ⊆ U := fun U h => by
    simp only [canon, h, ↓reduceDIte]
    exact h.choose_spec
  have hcanon_card : ∀ U, #(canon U) ≤ ℓ := fun U => by
    by_cases h : ∃ S ∈ ℋ, S ⊆ U
    · exact hℓ _ (hcanon_mem U h).1
    · simp [canon, h]
  let LHS : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard w).biUnion fun Z =>
      ((fragFamily ℋ Z).filter fun T => #T = t).image (Z, ·)
  let RHS : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard (w + t)).biUnion fun U =>
      ((canon U).powersetCard t).image (U, ·)
  have hLHS_card : #LHS = ∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
      #((fragFamily ℋ Z).filter fun T => #T = t) := by
    rw [card_biUnion]
    · refine Finset.sum_congr rfl fun Z _ => ?_
      exact card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro Z₁ _ Z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨_, _, h2⟩ := mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  have hRHS_card : #RHS ≤ n.choose (w + t) * ℓ.choose t := by
    calc #RHS
        ≤ ∑ U ∈ (univ : Finset (Fin n)).powersetCard (w + t),
            #(((canon U).powersetCard t).image (U, ·)) := card_biUnion_le
      _ = ∑ U ∈ (univ : Finset (Fin n)).powersetCard (w + t), (#(canon U)).choose t := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_powersetCard]
      _ ≤ ∑ _U ∈ (univ : Finset (Fin n)).powersetCard (w + t), ℓ.choose t :=
            Finset.sum_le_sum fun U _ => Nat.choose_le_choose t (hcanon_card U)
      _ = n.choose (w + t) * ℓ.choose t := by
            rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have hinj : #LHS ≤ #RHS := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 ∪ p.2, p.2)) ?_ ?_
    · intro ⟨Z, T⟩ hp
      simp only [mem_coe, LHS, mem_biUnion, mem_image, mem_filter] at hp
      obtain ⟨Z', hZ'w, T', ⟨hT'frag, hT'card⟩, hp_eq⟩ := hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq.symm
      obtain ⟨S, hS, hTeq⟩ := mem_image.mp hT'frag
      have hdisj : Disjoint T Z := hTeq ▸ minFrag_disjoint hS
      have hTsubS : T ⊆ S := hTeq ▸ minFrag_subset_self hS
      have hZw : #Z = w := (mem_powersetCard.mp hZ'w).2
      have hZUcard : #(Z ∪ T) = w + t := by
        rw [card_union_of_disjoint hdisj.symm, hZw, hT'card]
      have hex : ∃ S' ∈ ℋ, S' ⊆ Z ∪ T := by
        simpa only [← hTeq] using minFrag_exists_mem (Z := Z) hS
      obtain ⟨hc_mem, hc_sub⟩ := hcanon_mem (Z ∪ T) hex
      have hc_sub_ZS : canon (Z ∪ T) ⊆ Z ∪ S := hc_sub.trans (union_subset_union_right hTsubS)
      obtain ⟨_, _, _, _, hmin⟩ := minFrag_spec (Z := Z) hS
      have hcard_ge : #T ≤ #(canon (Z ∪ T) \ Z) := by
        conv_lhs => rw [← hTeq]
        exact hmin (canon (Z ∪ T)) hc_mem hc_sub_ZS
      have hsdiff_sub : canon (Z ∪ T) \ Z ⊆ T := by
        intro x hx
        have hx1 := mem_sdiff.mp hx
        rcases mem_union.mp (hc_sub hx1.1) with hxZ | hxT
        · exact (hx1.2 hxZ).elim
        · exact hxT
      have hsdiff_eq : canon (Z ∪ T) \ Z = T :=
        Finset.eq_of_subset_of_card_le hsdiff_sub hcard_ge
      have hT_sub_c : T ⊆ canon (Z ∪ T) := hsdiff_eq.symm.subset.trans sdiff_subset
      simp only [mem_coe, RHS, mem_biUnion, mem_image, mem_powersetCard]
      exact ⟨Z ∪ T, ⟨subset_univ _, hZUcard⟩, T, ⟨hT_sub_c, hT'card⟩, rfl⟩
    · intro ⟨Z₁, T₁⟩ hp₁ ⟨Z₂, T₂⟩ hp₂ heq
      have hT_eq : T₁ = T₂ := (Prod.mk.inj heq).2
      have hU_eq : Z₁ ∪ T₁ = Z₂ ∪ T₂ := (Prod.mk.inj heq).1
      subst hT_eq
      simp only [mem_coe, LHS, mem_biUnion, mem_image, mem_filter] at hp₁ hp₂
      obtain ⟨Z₁', _, T₁', ⟨hT₁, _⟩, hp₁_eq⟩ := hp₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁_eq.symm
      obtain ⟨S₁, hS₁, hTeq₁⟩ := mem_image.mp hT₁
      obtain ⟨Z₂', _, T₂', ⟨hT₂, _⟩, hp₂_eq⟩ := hp₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂_eq.symm
      obtain ⟨S₂, hS₂, hTeq₂⟩ := mem_image.mp hT₂
      have hdisj₁ : Disjoint Z₁ T₁ := (hTeq₁ ▸ minFrag_disjoint hS₁).symm
      have hdisj₂ : Disjoint Z₂ T₁ := (hTeq₂ ▸ minFrag_disjoint hS₂).symm
      have hZ_eq : Z₁ = Z₂ := by
        rw [← union_sdiff_cancel_right hdisj₁, ← union_sdiff_cancel_right hdisj₂, hU_eq]
      exact Prod.ext hZ_eq rfl
  omega

private theorem choose_add_le_choose_mul_pow {n w : ℕ} (hw : 1 ≤ w) (t : ℕ) :
    (n.choose (w + t) : ℝ) ≤ (n.choose w : ℝ) * ((n : ℝ) / (w : ℝ)) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hle : w + (t + 1) ≤ n
    · have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
      have hstep_nat : n.choose (w + t + 1) * (w + t + 1) = (n - (w + t)) * n.choose (w + t) := by
        have h1 := Nat.choose_succ_right_eq n (w + t)
        linarith
      have hstep_r : (n.choose (w + t + 1) : ℝ) * ((w + t + 1 : ℕ) : ℝ) =
          ((n - (w + t) : ℕ) : ℝ) * (n.choose (w + t) : ℝ) := by exact_mod_cast hstep_nat
      have hwt1_pos : (0 : ℝ) < ((w + t + 1 : ℕ) : ℝ) := by positivity
      have hratio : ((n - (w + t) : ℕ) : ℝ) / ((w + t + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (w : ℝ) := by
        rw [div_le_div_iff₀ hwt1_pos hw_pos]
        have h1 : (n - (w + t)) * w ≤ n * (w + t + 1) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
        exact_mod_cast h1
      have hstep : (n.choose (w + (t + 1)) : ℝ) ≤
          (n.choose (w + t) : ℝ) * ((n : ℝ) / (w : ℝ)) := by
        rw [show w + (t + 1) = w + t + 1 by omega]
        calc (n.choose (w + t + 1) : ℝ)
            = ((n - (w + t) : ℕ) : ℝ) / ((w + t + 1 : ℕ) : ℝ) * (n.choose (w + t) : ℝ) := by
              field_simp [hwt1_pos.ne']; linarith
          _ ≤ ((n : ℝ) / (w : ℝ)) * (n.choose (w + t) : ℝ) :=
              mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
          _ = (n.choose (w + t) : ℝ) * ((n : ℝ) / (w : ℝ)) := mul_comm _ _
      calc (n.choose (w + (t + 1)) : ℝ)
          ≤ (n.choose (w + t) : ℝ) * ((n : ℝ) / (w : ℝ)) := hstep
        _ ≤ ((n.choose w : ℝ) * ((n : ℝ) / (w : ℝ)) ^ t) * ((n : ℝ) / (w : ℝ)) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (n.choose w : ℝ) * ((n : ℝ) / (w : ℝ)) ^ (t + 1) := by rw [pow_succ]; ring
    · have h0 : n.choose (w + (t + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero]
      positivity

private theorem eight_mul_le_eight_pow (d : ℕ) (hd : 1 ≤ d) :
    8 * d ≤ 8 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 8 * (k + 1) = 8 * k + 8 := by ring
      _ ≤ 8 ^ k + 8 ^ k := by
          have : 8 ≤ 8 ^ k := by
            calc 8 = 8 ^ 1 := (pow_one 8).symm
              _ ≤ 8 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          omega
      _ ≤ 8 ^ k * 8 := by omega
      _ = 8 ^ (k + 1) := (pow_succ 8 k).symm

/-- One-round Markov bound: for a family `ℋ` of sets of size `≤ ℓ` (`1 ≤ d ≤ ℓ`), at most a `1/4`
fraction of `Z ∈ ([n] choose w)` (with `w ≥ 256 n / κ`) produce discarded fragments of size
`> ℓ / 2` with `κ⁻¹`-cost exceeding `1 / (2 d)`. -/
private theorem card_bad_round_le {ℋ : Finset (Finset (Fin n))} {ℓ d w : ℕ}
    (hℓ : ∀ S ∈ ℋ, #S ≤ ℓ) (hd1 : 1 ≤ d) (hdℓ : d ≤ ℓ) (hw1 : 1 ≤ w)
    {κ : ℝ} (hκ : 0 < κ) (hwκ : 256 * (n : ℝ) / κ ≤ (w : ℝ)) :
    (#((univ.powersetCard w).filter fun Z =>
      (1 : ℝ) / (2 * (d : ℝ)) <
        coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T)) : ℝ) ≤
      (1 : ℝ) / 4 * (n.choose w : ℝ) := by
  classical
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hratio : κ⁻¹ * ((n : ℝ) / (w : ℝ)) ≤ (1 : ℝ) / 256 := by
    have h1 : 256 * (n : ℝ) ≤ κ * (w : ℝ) := by
      have := (div_le_iff₀ hκ).mp hwκ
      linarith
    rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Sum the discarded coverCost over all Z ∈ powersetCard w.
  have hsum_cost :
      (∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
        coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T)) ≤
      (n.choose w : ℝ) * ((1 : ℝ) / 8) ^ ℓ := by
    have hperZ : ∀ Z ∈ (univ : Finset (Fin n)).powersetCard w,
        coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T) =
        ∑ t ∈ Icc (ℓ / 2 + 1) ℓ,
          (#((fragFamily ℋ Z).filter fun T => #T = t) : ℝ) * (κ⁻¹) ^ t := by
      intro Z _
      simp only [coverCost]
      have hdisj : (Icc (ℓ / 2 + 1) ℓ : Set ℕ).PairwiseDisjoint
          (fun t => (fragFamily ℋ Z).filter fun T => #T = t) := by
        intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hunion : ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T) =
          (Icc (ℓ / 2 + 1) ℓ).biUnion fun t => (fragFamily ℋ Z).filter fun T => #T = t := by
        ext T
        simp only [mem_filter, mem_biUnion, mem_Icc]
        constructor
        · rintro ⟨hT, hgt⟩
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          have hTle : #(minFrag ℋ Z S) ≤ ℓ :=
            (card_le_card (minFrag_subset_self hS)).trans (hℓ S hS)
          exact ⟨#(minFrag ℋ Z S), ⟨by omega, hTle⟩, hT, rfl⟩
        · rintro ⟨t, ⟨ht1, _⟩, hT, hcard⟩
          exact ⟨hT, by omega⟩
      rw [hunion, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hcongr : ∑ T ∈ (fragFamily ℋ Z).filter (fun T => #T = t), (κ⁻¹) ^ #T =
          ∑ _T ∈ (fragFamily ℋ Z).filter (fun T => #T = t), (κ⁻¹) ^ t :=
        Finset.sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hperZ, Finset.sum_comm]
    have hterm : ∀ t ∈ Icc (ℓ / 2 + 1) ℓ,
        (∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
          (#((fragFamily ℋ Z).filter fun T => #T = t) : ℝ) * (κ⁻¹) ^ t) ≤
        (n.choose w : ℝ) * (ℓ.choose t : ℝ) * ((1 : ℝ) / 16) ^ ℓ := by
      intro t ht
      rw [← Finset.sum_mul]
      have hpp : (∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
          (#((fragFamily ℋ Z).filter fun T => #T = t) : ℝ)) ≤
          (n.choose (w + t) : ℝ) * (ℓ.choose t : ℝ) := by
        exact_mod_cast sum_card_fragFamily_slice_le hℓ w t
      have hch := choose_add_le_choose_mul_pow (n := n) hw1 t
      have h2t : ℓ ≤ 2 * t := by
        have := (mem_Icc.mp ht).1
        omega
      have hpow : (κ⁻¹ * ((n : ℝ) / (w : ℝ))) ^ t ≤ ((1 : ℝ) / 16) ^ ℓ := by
        calc (κ⁻¹ * ((n : ℝ) / (w : ℝ))) ^ t
            ≤ ((1 : ℝ) / 256) ^ t := pow_le_pow_left₀ (by positivity) hratio t
          _ = (((1 : ℝ) / 16) ^ 2) ^ t := by norm_num
          _ = ((1 : ℝ) / 16) ^ (2 * t) := (pow_mul _ 2 t).symm
          _ ≤ ((1 : ℝ) / 16) ^ ℓ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h2t
      calc (∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
            (#((fragFamily ℋ Z).filter fun T => #T = t) : ℝ)) * (κ⁻¹) ^ t
          ≤ ((n.choose (w + t) : ℝ) * (ℓ.choose t : ℝ)) * (κ⁻¹) ^ t :=
            mul_le_mul_of_nonneg_right hpp (by positivity)
        _ ≤ (((n.choose w : ℝ) * ((n : ℝ) / (w : ℝ)) ^ t) * (ℓ.choose t : ℝ)) * (κ⁻¹) ^ t := by
            gcongr
        _ = (n.choose w : ℝ) * (ℓ.choose t : ℝ) * (κ⁻¹ * ((n : ℝ) / (w : ℝ))) ^ t := by
            rw [mul_pow]; ring
        _ ≤ (n.choose w : ℝ) * (ℓ.choose t : ℝ) * ((1 : ℝ) / 16) ^ ℓ := by
            gcongr
    calc ∑ t ∈ Icc (ℓ / 2 + 1) ℓ, ∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
          (#((fragFamily ℋ Z).filter fun T => #T = t) : ℝ) * (κ⁻¹) ^ t
        ≤ ∑ t ∈ Icc (ℓ / 2 + 1) ℓ, (n.choose w : ℝ) * (ℓ.choose t : ℝ) * ((1 : ℝ) / 16) ^ ℓ :=
          Finset.sum_le_sum hterm
      _ = (n.choose w : ℝ) * ((1 : ℝ) / 16) ^ ℓ *
            ∑ t ∈ Icc (ℓ / 2 + 1) ℓ, (ℓ.choose t : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ (n.choose w : ℝ) * ((1 : ℝ) / 16) ^ ℓ * ∑ t ∈ range (ℓ + 1), (ℓ.choose t : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro t ht
          exact mem_range.mpr (by have := (mem_Icc.mp ht).2; omega)
      _ = (n.choose w : ℝ) * ((1 : ℝ) / 16) ^ ℓ * (2 : ℝ) ^ ℓ := by
          congr 1; exact_mod_cast Nat.sum_range_choose ℓ
      _ = (n.choose w : ℝ) * ((1 : ℝ) / 8) ^ ℓ := by
          rw [mul_assoc, ← mul_pow]
          norm_num
  -- Apply Markov's inequality with threshold 1 / (2 d).
  set τ : ℝ := (1 : ℝ) / (2 * (d : ℝ))
  have hτ_pos : 0 < τ := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    positivity
  have h8bound : ((1 : ℝ) / 8) ^ ℓ ≤ (1 : ℝ) / 4 * τ := by
    have h1 : (8 * d : ℕ) ≤ 8 ^ ℓ :=
      (eight_mul_le_eight_pow d hd1).trans (Nat.pow_le_pow_right (by norm_num) hdℓ)
    have h1_r : (8 : ℝ) * (d : ℝ) ≤ (8 : ℝ) ^ ℓ := by exact_mod_cast h1
    simp only [τ, one_div, inv_pow]
    rw [show (4 : ℝ)⁻¹ * (2 * (d : ℝ))⁻¹ = (8 * (d : ℝ))⁻¹ by ring]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h1_r
  have hmarkov :
      (#((univ.powersetCard w).filter fun Z =>
        τ < coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T)) : ℝ) * τ ≤
      ∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
        coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T) := by
    calc (#((univ.powersetCard w).filter fun Z =>
          τ < coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T)) : ℝ) * τ
        = ∑ _Z ∈ (univ.powersetCard w).filter fun Z =>
            τ < coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T), τ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Z ∈ (univ.powersetCard w).filter fun Z =>
            τ < coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T),
            coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T) :=
          Finset.sum_le_sum fun Z hZ => (mem_filter.mp hZ).2.le
      _ ≤ ∑ Z ∈ (univ : Finset (Fin n)).powersetCard w,
            coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hmul :
      (#((univ.powersetCard w).filter fun Z =>
        τ < coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T)) : ℝ) * τ ≤
      ((1 : ℝ) / 4 * (n.choose w : ℝ)) * τ := by
    calc (#((univ.powersetCard w).filter fun Z =>
          τ < coverCost κ⁻¹ ((fragFamily ℋ Z).filter fun T => ℓ / 2 < #T)) : ℝ) * τ
        ≤ (n.choose w : ℝ) * ((1 : ℝ) / 8) ^ ℓ := hmarkov.trans hsum_cost
      _ ≤ (n.choose w : ℝ) * ((1 : ℝ) / 4 * τ) :=
          mul_le_mul_of_nonneg_left h8bound (Nat.cast_nonneg _)
      _ = ((1 : ℝ) / 4 * (n.choose w : ℝ)) * τ := by ring
  exact le_of_mul_le_mul_right hmul hτ_pos

end CoversAndFragments

section AdaptiveRounds

variable {n : ℕ}

/-- Iterated integer halving `r ↦ ⌊r / 2⌋`. -/
private def halveIter (r : ℕ) : ℕ → ℕ
  | 0 => r
  | j + 1 => halveIter r j / 2

private theorem halveIter_eq_div_two_pow (r j : ℕ) : halveIter r j = r / 2 ^ j := by
  induction j with
  | zero => simp [halveIter]
  | succ j ih =>
    rw [halveIter, ih, Nat.div_div_eq_div_mul, pow_succ]

private theorem halveIter_log_add_one (r : ℕ) :
    halveIter r (Nat.log 2 r + 1) = 0 := by
  rw [halveIter_eq_div_two_pow]
  exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) r)

private theorem two_pow_le_halveIter (r : ℕ) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < Nat.log 2 r + 1) :
    2 ^ (Nat.log 2 r - j) ≤ halveIter r j := by
  rw [halveIter_eq_div_two_pow]
  have h1 : 2 ^ (Nat.log 2 r) ≤ r := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (Nat.log 2 r - j) * 2 ^ j = 2 ^ (Nat.log 2 r) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (h2.symm ▸ h1)

/-- One adaptive halving step on state `(j, ℋ, 𝒟)`. -/
private noncomputable def stepState (κ : ℝ) (L r : ℕ)
    (st : ℕ × Finset (Finset (Fin n)) × Finset (Finset (Fin n))) (Z : Finset (Fin n)) :
    ℕ × Finset (Finset (Fin n)) × Finset (Finset (Fin n)) :=
  let j := st.1
  let ℋ := st.2.1
  let 𝒟 := st.2.2
  if j < L then
    let disc := (fragFamily ℋ Z).filter fun T => halveIter r (j + 1) < #T
    let kept := (fragFamily ℋ Z).filter fun T => #T ≤ halveIter r (j + 1)
    if coverCost κ⁻¹ disc ≤ (1 : ℝ) / (2 * ((2 ^ (L - 1 - j) : ℕ) : ℝ)) then
      (j + 1, kept, 𝒟 ∪ disc)
    else
      st
  else
    st

/-- Run `k` adaptive steps on a sequence `zs : Fin k → {Z : Finset (Fin n) // #Z = w}`. -/
private noncomputable def runState (κ : ℝ) (L r : ℕ) (𝒜 : Finset (Finset (Fin n)))
    {w : ℕ} : (k : ℕ) → (Fin k → {Z : Finset (Fin n) // #Z = w}) →
      ℕ × Finset (Finset (Fin n)) × Finset (Finset (Fin n))
  | 0, _ => (0, 𝒜, ∅)
  | k + 1, zs => stepState κ L r (runState κ L r 𝒜 k (Fin.init zs)) (zs (Fin.last k)).1

/-- Predicate that step `k` fails to advance (when `j < L`). -/
private def stepFailed (κ : ℝ) (L r : ℕ) (𝒜 : Finset (Finset (Fin n))) {w : ℕ}
    (k : ℕ) (zs : Fin (k + 1) → {Z : Finset (Fin n) // #Z = w}) : Prop :=
  let st := runState κ L r 𝒜 k (Fin.init zs)
  st.1 < L ∧
    (1 : ℝ) / (2 * ((2 ^ (L - 1 - st.1) : ℕ) : ℝ)) <
      coverCost κ⁻¹ ((fragFamily st.2.1 (zs (Fin.last k)).1).filter fun T =>
        halveIter r (st.1 + 1) < #T)

private noncomputable local instance instDecidableStepFailed (κ : ℝ) (L r : ℕ)
    (𝒜 : Finset (Finset (Fin n))) {w k : ℕ}
    (zs : Fin (k + 1) → {Z : Finset (Fin n) // #Z = w}) :
    Decidable (stepFailed κ L r 𝒜 k zs) :=
  Classical.propDecidable _

private theorem sum_inv_two_pow_lt_one (L j : ℕ) (hj : j ≤ L) :
    (∑ i ∈ range j, (1 : ℝ) / (2 * ((2 ^ (L - 1 - i) : ℕ) : ℝ))) < 1 := by
  have hle : (∑ i ∈ range j, (1 : ℝ) / (2 * ((2 ^ (L - 1 - i) : ℕ) : ℝ))) ≤
      ∑ i ∈ range L, (1 : ℝ) / (2 * ((2 ^ (L - 1 - i) : ℕ) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => by positivity)
  have hrev : ∑ i ∈ range L, (1 : ℝ) / (2 * ((2 ^ (L - 1 - i) : ℕ) : ℝ)) =
      (1 : ℝ) / 2 * ∑ m ∈ range L, ((1 : ℝ) / 2) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun i => L - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; exact mem_range.mpr (by have := mem_range.mp hi; omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := mem_range.mp hi₁
      have h2 := mem_range.mp hi₂
      dsimp only at heq
      omega
    · intro m hm
      have hm' := mem_range.mp hm
      exact ⟨L - 1 - m, mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro i _
      simp [one_div, inv_pow, Nat.cast_pow]
      ring
  have hgeom : ∀ M : ℕ, ∑ m ∈ range M, ((1 : ℝ) / 2) ^ m = 2 - 2 * ((1 : ℝ) / 2) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hgeomL := hgeom L
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ L := by positivity
  linarith

private theorem runState_invariants {κ : ℝ} (hκ : 0 < κ) {r w : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : ∀ A ∈ 𝒜, #A ≤ r) (k : ℕ)
    (zs : Fin k → {Z : Finset (Fin n) // #Z = w}) :
    let L := Nat.log 2 r + 1
    let st := runState κ L r 𝒜 k zs
    st.1 ≤ L ∧
    (∀ T ∈ st.2.1, #T ≤ halveIter r st.1) ∧
    (∀ T ∈ st.2.1, ∃ A ∈ 𝒜, A ⊆ (univ.biUnion fun i => (zs i).1) ∪ T) ∧
    Covers (st.2.1 ∪ st.2.2) 𝒜 ∧
    coverCost κ⁻¹ st.2.2 ≤ ∑ i ∈ range st.1, (1 : ℝ) / (2 * ((2 ^ (L - 1 - i) : ℕ) : ℝ)) := by
  classical
  set L := Nat.log 2 r + 1
  induction k with
  | zero =>
    refine ⟨Nat.zero_le L, ?_, ?_, ?_, ?_⟩
    · intro T hT; exact h𝒜 T hT
    · intro T hT; exact ⟨T, hT, subset_union_right⟩
    · intro A hA; exact ⟨A, mem_union_left _ hA, subset_rfl⟩
    · simp [runState, coverCost]
  | succ k ih =>
    obtain ⟨hj_le, hcard_ih, hsub_ih, hcov_ih, hcost_ih⟩ := ih (Fin.init zs)
    set st := runState κ L r 𝒜 k (Fin.init zs)
    set Z := (zs (Fin.last k)).1
    have hunion_sub : (univ.biUnion fun i : Fin k => (Fin.init zs i).1) ⊆
        (univ.biUnion fun i : Fin (k + 1) => (zs i).1) := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i.castSucc, mem_univ _, hxi⟩
    have hZ_sub : Z ⊆ (univ.biUnion fun i : Fin (k + 1) => (zs i).1) := fun x hx =>
      mem_biUnion.mpr ⟨Fin.last k, mem_univ _, hx⟩
    dsimp only
    have hstep : runState κ L r 𝒜 (k + 1) zs = stepState κ L r st Z := rfl
    rw [hstep]
    dsimp only [stepState]
    by_cases hj : st.1 < L
    · simp only [hj, ↓reduceIte]
      set disc := (fragFamily st.2.1 Z).filter fun T => halveIter r (st.1 + 1) < #T
      set kept := (fragFamily st.2.1 Z).filter fun T => #T ≤ halveIter r (st.1 + 1)
      by_cases hgood : coverCost κ⁻¹ disc ≤ (1 : ℝ) / (2 * ((2 ^ (L - 1 - st.1) : ℕ) : ℝ))
      · simp only [hgood, ↓reduceIte]
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · intro T hT; exact (mem_filter.mp hT).2
        · intro T hT
          have hTfrag : T ∈ fragFamily st.2.1 Z := (mem_filter.mp hT).1
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hTfrag
          obtain ⟨S', hS', hS'sub⟩ := minFrag_exists_mem (Z := Z) hS
          obtain ⟨A, hA, hAsub⟩ := hsub_ih S' hS'
          refine ⟨A, hA, hAsub.trans ?_⟩
          refine union_subset (hunion_sub.trans subset_union_left) ?_
          exact hS'sub.trans (union_subset (hZ_sub.trans subset_union_left) subset_union_right)
        · intro A hA
          obtain ⟨G, hG, hGA⟩ := hcov_ih A hA
          rcases mem_union.mp hG with hG1 | hG2
          · obtain ⟨T, hT, hTG⟩ := covers_fragFamily st.2.1 Z G hG1
            by_cases hTle : #T ≤ halveIter r (st.1 + 1)
            · exact ⟨T, mem_union_left _ (mem_filter.mpr ⟨hT, hTle⟩), hTG.trans hGA⟩
            · exact ⟨T, mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hT, by omega⟩)),
                hTG.trans hGA⟩
          · exact ⟨G, mem_union_right _ (mem_union_left _ hG2), hGA⟩
        · rw [Finset.sum_range_succ]
          have hunion_cost : coverCost κ⁻¹ (st.2.2 ∪ disc) ≤
              coverCost κ⁻¹ st.2.2 + coverCost κ⁻¹ disc := by
            simp only [coverCost]
            have h1 := Finset.sum_union_inter (s₁ := st.2.2) (s₂ := disc) (f := fun G => (κ⁻¹) ^ #G)
            have h2 : 0 ≤ ∑ G ∈ st.2.2 ∩ disc, (κ⁻¹) ^ #G :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
          linarith
      · simp only [hgood, ↓reduceIte]
        refine ⟨hj_le, hcard_ih, ?_, hcov_ih, hcost_ih⟩
        intro T hT
        obtain ⟨A, hA, hAsub⟩ := hsub_ih T hT
        exact ⟨A, hA, hAsub.trans (union_subset_union_left hunion_sub)⟩
    · simp only [hj, ↓reduceIte]
      refine ⟨hj_le, hcard_ih, ?_, hcov_ih, hcost_ih⟩
      intro T hT
      obtain ⟨A, hA, hAsub⟩ := hsub_ih T hT
      exact ⟨A, hA, hAsub.trans (union_subset_union_left hunion_sub)⟩

/-- If `runState` reaches stage `L`, the union of the `K` sampled sets contains some `A ∈ 𝒜`. -/
private theorem exists_mem_subset_union_of_stage_eq {κ : ℝ} (hκ : 0 < κ) {r w K : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜ne : 𝒜.Nonempty)
    (h𝒜card : ∀ A ∈ 𝒜, #A ≤ r) (hsp : IsSpread κ 𝒜)
    (zs : Fin K → {Z : Finset (Fin n) // #Z = w})
    (hdone : (runState κ (Nat.log 2 r + 1) r 𝒜 K zs).1 = Nat.log 2 r + 1) :
    ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1 := by
  set L := Nat.log 2 r + 1
  obtain ⟨_, hcard, hsub, hcov, hcost⟩ := runState_invariants hκ h𝒜card K zs
  set st := runState κ L r 𝒜 K zs
  have hcost_lt : coverCost κ⁻¹ st.2.2 < 1 :=
    hcost.trans_lt (sum_inv_two_pow_lt_one L st.1 (hdone ▸ le_rfl))
  have hHne : st.2.1.Nonempty := by
    by_contra hemp
    have h0 : st.2.1 = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hcovD : Covers st.2.2 𝒜 := by
      simpa [h0] using hcov
    have hge := one_le_coverCost_of_isSpread h𝒜ne hsp hcovD
    linarith
  obtain ⟨T, hT⟩ := hHne
  have hTcard : #T ≤ 0 := by
    have h1 := hcard T hT
    rw [hdone, halveIter_log_add_one r] at h1
    exact h1
  have hTempty : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hTcard)
  obtain ⟨A, hA, hAsub⟩ := hsub T hT
  rw [hTempty, union_empty] at hAsub
  exact ⟨A, hA, hAsub⟩

/-- Counting failed steps: at each step `k`, either `st.1` increases by `1`, or `st.1 = L`, or
`stepFailed` holds. -/
private theorem card_failed_steps_ge {κ : ℝ} {r w K : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (zs : Fin K → {Z : Finset (Fin n) // #Z = w})
    (hnot : (runState κ (Nat.log 2 r + 1) r 𝒜 K zs).1 < Nat.log 2 r + 1) :
    let L := Nat.log 2 r + 1
    K - (L - 1) ≤ #{idx : Fin K | stepFailed κ L r 𝒜 idx.1
      (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} := by
  set L := Nat.log 2 r + 1
  -- Stronger invariant: `st.1 + #{failed steps} ≥ k` whenever `st.1 < L`.
  suffices hinv : ∀ (k : ℕ) (zs' : Fin k → {Z : Finset (Fin n) // #Z = w}),
      (runState κ L r 𝒜 k zs').1 < L →
      k ≤ (runState κ L r 𝒜 k zs').1 +
        #{idx : Fin k | stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => zs' ⟨i.1, by omega⟩)} by
    have := hinv K zs hnot
    omega
  intro k zs' hklt
  induction k with
  | zero => simp
  | succ k ih =>
    set st := runState κ L r 𝒜 k (Fin.init zs') with hst_def
    have hstep_eq : runState κ L r 𝒜 (k + 1) zs' = stepState κ L r st (zs' (Fin.last k)).1 := rfl
    have hst_le : st.1 ≤ (runState κ L r 𝒜 (k + 1) zs').1 := by
      rw [hstep_eq]
      dsimp only [stepState]
      split_ifs <;> omega
    have hst_lt : st.1 < L := lt_of_le_of_lt hst_le hklt
    have hih := ih (Fin.init zs') hst_lt
    -- Split the filter on Fin (k + 1) into castSucc and last.
    have hsplit : #{idx : Fin (k + 1) | stepFailed κ L r 𝒜 idx.1
        (fun i : Fin (idx.1 + 1) => zs' ⟨i.1, by omega⟩)} =
        #{idx : Fin k | stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => Fin.init zs' ⟨i.1, by omega⟩)} +
        if stepFailed κ L r 𝒜 k zs' then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    by_cases hfail : stepFailed κ L r 𝒜 k zs'
    · simp only [hfail, ↓reduceIte]
      rw [← hst_def] at hih
      omega
    · simp only [hfail, ↓reduceIte, add_zero]
      have hgood : coverCost κ⁻¹ ((fragFamily st.2.1 (zs' (Fin.last k)).1).filter fun T =>
          halveIter r (st.1 + 1) < #T) ≤ (1 : ℝ) / (2 * ((2 ^ (L - 1 - st.1) : ℕ) : ℝ)) := by
        simp only [stepFailed, not_and, not_lt] at hfail
        exact hfail hst_lt
      have hinc : (runState κ L r 𝒜 (k + 1) zs').1 = st.1 + 1 := by
        rw [hstep_eq]
        dsimp only [stepState]
        simp only [hst_lt, hgood, ↓reduceIte]
      rw [hinc]
      rw [← hst_def] at hih
      omega

private theorem card_subtype_card_eq (w : ℕ) :
    Fintype.card {Z : Finset (Fin n) // #Z = w} = n.choose w := by
  have hbij : Fintype.card {Z : Finset (Fin n) // #Z = w} =
      #((univ : Finset (Fin n)).powersetCard w) := by
    rw [← card_univ]
    refine Finset.card_bij (fun Z _ => Z.1) ?_ ?_ ?_
    · intro Z _; exact mem_powersetCard.mpr ⟨subset_univ _, Z.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro Z hZ; exact ⟨⟨Z, (mem_powersetCard.mp hZ).2⟩, mem_univ _, rfl⟩
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

/-- For any fixed subset `B ⊆ Fin K`, the fraction of `K`-tuples failing on every step in `B` is
at most `(1/4)^|B|`. -/
private theorem card_tuples_failing_on_subset_le {κ : ℝ} (hκ : 0 < κ) {r w : ℕ}
    (hr : 1 ≤ r) (hw1 : 1 ≤ w) (hwκ : 256 * (n : ℝ) / κ ≤ (w : ℝ))
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : ∀ A ∈ 𝒜, #A ≤ r) (K : ℕ) (B : Finset (Fin K)) :
    let Ω₁ := {Z : Finset (Fin n) // #Z = w}
    (#{zs : Fin K → Ω₁ | ∀ idx ∈ B, stepFailed κ (Nat.log 2 r + 1) r 𝒜 idx.1
      (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} : ℝ) ≤
      ((1 : ℝ) / 4) ^ #B * (n.choose w : ℝ) ^ K := by
  set L := Nat.log 2 r + 1
  set Ω₁ := {Z : Finset (Fin n) // #Z = w}
  have hcardΩ : Fintype.card Ω₁ = n.choose w := card_subtype_card_eq w
  induction K with
  | zero =>
    have hB : B = ∅ := Finset.eq_empty_of_isEmpty B
    subst hB
    simp only [card_empty, pow_zero, mul_one]
    have hle : #{zs : Fin 0 → Ω₁ | ∀ idx ∈ (∅ : Finset (Fin 0)), stepFailed κ L r 𝒜 idx.1
        (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} ≤ 1 := by
      have h1 := card_le_univ (univ.filter fun zs : Fin 0 → Ω₁ =>
        ∀ idx ∈ (∅ : Finset (Fin 0)), stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩))
      have h2 : Fintype.card (Fin 0 → Ω₁) = 1 := by simp
      omega
    exact_mod_cast hle
  | succ K ih =>
    let B' : Finset (Fin K) := univ.filter fun i : Fin K => i.castSucc ∈ B
    -- Re-express count over (Fin K → Ω₁) × Ω₁.
    let e : (Fin (K + 1) → Ω₁) ≃ (Fin K → Ω₁) × Ω₁ :=
      { toFun := fun zs => (Fin.init zs, zs (Fin.last K))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun zs => Fin.snoc_init_self zs
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
    have hcard_eq :
        #{zs : Fin (K + 1) → Ω₁ | ∀ idx ∈ B, stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} =
        ∑ init ∈ (univ.filter fun a : Fin K → Ω₁ => ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => a ⟨i.1, by omega⟩)),
          #{z : Ω₁ | Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc init z)} := by
      have h1 : #{zs : Fin (K + 1) → Ω₁ | ∀ idx ∈ B, stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} =
          #{p : (Fin K → Ω₁) × Ω₁ |
            (∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
              (fun i : Fin (idx.1 + 1) => p.1 ⟨i.1, by omega⟩)) ∧
            (Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc p.1 p.2))} := by
        refine Finset.card_bij (fun zs _ => e zs) ?_ ?_ ?_
        · intro zs hzs
          simp only [mem_filter, mem_univ, true_and] at hzs ⊢
          refine ⟨fun idx hidx => ?_, fun hlast => ?_⟩
          · have hidxB : idx.castSucc ∈ B := (mem_filter.mp hidx).2
            simpa [e, Fin.init] using hzs idx.castSucc hidxB
          · have hsnoc : Fin.snoc (Fin.init zs) (zs (Fin.last K)) = zs := Fin.snoc_init_self zs
            simpa [e, hsnoc] using hzs (Fin.last K) hlast
        · intro _ _ _ _ h; exact e.injective h
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [mem_filter, mem_univ, true_and]
          intro idx hidx
          refine Fin.lastCases ?_ ?_ idx hidx
          · intro hlast
            simpa [e] using hp.2 hlast
          · intro j hj
            have hjB' : j ∈ B' := mem_filter.mpr ⟨mem_univ _, hj⟩
            have hstep := hp.1 j hjB'
            have hfun : (fun i : Fin (j.1 + 1) => e.symm p ⟨i.1, by omega⟩) =
                (fun i : Fin (j.1 + 1) => p.1 ⟨i.1, by omega⟩) := by
              funext i
              have hiK : i.1 < K := by have := i.2; have := j.2; omega
              change Fin.snoc (α := fun _ => Ω₁) p.1 p.2 (Fin.castSucc ⟨i.1, hiK⟩) = p.1 ⟨i.1, hiK⟩
              simp only [Fin.snoc_castSucc]
            simpa [hfun] using hstep
      rw [h1]
      simp only [Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun init _ => ?_
      by_cases hinit : ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => init ⟨i.1, by omega⟩)
      · rw [ite_eq_left hinit]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hlast : Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc init z)
        · rw [ite_eq_left ⟨hinit, hlast⟩, ite_eq_left hlast]
        · rw [ite_eq_right (fun h => hlast h.2), ite_eq_right hlast]
      · rw [ite_eq_right hinit]
        exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hinit h.1
    have hcard_r : (#{zs : Fin (K + 1) → Ω₁ | ∀ idx ∈ B, stepFailed κ L r 𝒜 idx.1
        (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} : ℝ) =
        ∑ init ∈ (univ.filter fun a : Fin K → Ω₁ => ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => a ⟨i.1, by omega⟩)),
          (#{z : Ω₁ | Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc init z)} : ℝ) := by
      exact_mod_cast hcard_eq
    dsimp only
    rw [hcard_r]
    by_cases hlast : Fin.last K ∈ B
    · have hBcard : #B = #B' + 1 := by
        have hbij : #(B.erase (Fin.last K)) = #B' := by
          refine Finset.card_bij (fun idx hidx => ⟨idx.1, ?_⟩) ?_ ?_ ?_
          · have hne : idx ≠ Fin.last K := (mem_erase.mp hidx).1
            have := idx.2
            have : idx.1 ≠ K := fun h => hne (Fin.ext h)
            omega
          · intro idx hidx
            simp only [B', mem_filter, mem_univ, true_and]
            exact (mem_erase.mp hidx).2
          · intro idx₁ _ idx₂ _ h
            exact Fin.ext (congrArg (Fin.val (n := K)) h)
          · intro j hj
            refine ⟨j.castSucc, mem_erase.mpr ⟨Fin.castSucc_ne_last j, (mem_filter.mp hj).2⟩, rfl⟩
        rw [← hbij, card_erase_add_one hlast]
      -- For each fixed init, at most (1/4) * n.choose w choices of z fail.
      have hper_init : ∀ init : Fin K → Ω₁,
          (#{z : Ω₁ | Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc init z)} : ℝ) ≤
            (1 : ℝ) / 4 * (n.choose w : ℝ) := by
        intro init
        simp only [hlast, true_implies]
        obtain ⟨_, hcard_init, _, _, _⟩ := runState_invariants hκ h𝒜 K init
        set st := runState κ L r 𝒜 K init with hst_def
        by_cases hj : st.1 < L
        · have hd1 : 1 ≤ 2 ^ (L - 1 - st.1) := Nat.one_le_pow _ 2 (by norm_num)
          have hdℓ : 2 ^ (L - 1 - st.1) ≤ halveIter r st.1 := by
            have hsub : L - 1 - st.1 = Nat.log 2 r - st.1 := by omega
            rw [hsub]
            exact two_pow_le_halveIter r hr hj
          have hbad := card_bad_round_le hcard_init hd1 hdℓ hw1 hκ hwκ
          have hbij : #{z : Ω₁ | stepFailed κ L r 𝒜 K (Fin.snoc init z)} =
              #((univ.powersetCard w).filter fun Z =>
                (1 : ℝ) / (2 * ((2 ^ (L - 1 - st.1) : ℕ) : ℝ)) <
                  coverCost κ⁻¹ ((fragFamily st.2.1 Z).filter fun T =>
                    halveIter r (st.1 + 1) < #T)) := by
            refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
            · intro z hz
              simp only [mem_filter, mem_univ, true_and, stepFailed, Fin.init_snoc,
                Fin.snoc_last] at hz
              exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, z.2⟩, hz.2⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro Z hZ
              simp only [mem_filter, mem_powersetCard] at hZ
              refine ⟨⟨Z, hZ.1.2⟩, ?_, rfl⟩
              simp only [mem_filter, mem_univ, true_and, stepFailed, Fin.init_snoc, Fin.snoc_last]
              exact ⟨hj, hZ.2⟩
          rw [hbij]
          have hfeq : ((univ : Finset (Fin n)).powersetCard w).filter (fun Z =>
              (1 : ℝ) / (2 * ((2 ^ (L - 1 - st.1) : ℕ) : ℝ)) <
                coverCost κ⁻¹ ((fragFamily st.2.1 Z).filter fun T =>
                  halveIter r (st.1 + 1) < #T)) =
              ((univ : Finset (Fin n)).powersetCard w).filter (fun Z =>
                (1 : ℝ) / (2 * ((2 ^ (L - 1 - st.1) : ℕ) : ℝ)) <
                  coverCost κ⁻¹ ((fragFamily st.2.1 Z).filter fun T =>
                    halveIter r st.1 / 2 < #T)) := rfl
          rw [hfeq]
          exact hbad
        · have hemp : (univ.filter fun z : Ω₁ => stepFailed κ L r 𝒜 K (Fin.snoc init z)) = ∅ := by
            refine filter_eq_empty_iff.mpr fun z _ => ?_
            rw [hst_def] at hj
            simp [stepFailed, Fin.init_snoc, hj]
          rw [hemp, card_empty, Nat.cast_zero]
          positivity
      calc ∑ init ∈ (univ.filter fun a : Fin K → Ω₁ => ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
              (fun i : Fin (idx.1 + 1) => a ⟨i.1, by omega⟩)),
            (#{z : Ω₁ | Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc init z)} : ℝ)
          ≤ ∑ _init ∈ (univ.filter fun a : Fin K → Ω₁ => ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
              (fun i : Fin (idx.1 + 1) => a ⟨i.1, by omega⟩)),
              ((1 : ℝ) / 4 * (n.choose w : ℝ)) :=
            Finset.sum_le_sum fun init _ => hper_init init
        _ = (#{a : Fin K → Ω₁ | ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
              (fun i : Fin (idx.1 + 1) => a ⟨i.1, by omega⟩)} : ℝ) *
              ((1 : ℝ) / 4 * (n.choose w : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((1 : ℝ) / 4) ^ #B' * (n.choose w : ℝ) ^ K) * ((1 : ℝ) / 4 * (n.choose w : ℝ)) :=
            mul_le_mul_of_nonneg_right (ih B') (by positivity)
        _ = ((1 : ℝ) / 4) ^ #B * (n.choose w : ℝ) ^ (K + 1) := by
            rw [hBcard, pow_succ, pow_succ]; ring
    · have hBcard : #B = #B' := by
        refine Finset.card_bij (fun idx hidx => ⟨idx.1, ?_⟩) ?_ ?_ ?_
        · have hne : idx ≠ Fin.last K := fun h => hlast (h ▸ hidx)
          have := idx.2
          have : idx.1 ≠ K := fun h => hne (Fin.ext h)
          omega
        · intro idx hidx
          exact mem_filter.mpr ⟨mem_univ _, hidx⟩
        · intro idx₁ _ idx₂ _ h; exact Fin.ext (congrArg (Fin.val (n := K)) h)
        · intro j hj; exact ⟨j.castSucc, (mem_filter.mp hj).2, rfl⟩
      have hconst : ∀ init : Fin K → Ω₁,
          (#{z : Ω₁ | Fin.last K ∈ B → stepFailed κ L r 𝒜 K (Fin.snoc init z)} : ℝ) =
            (n.choose w : ℝ) := fun init => by
        simp [hlast, hcardΩ]
      rw [Finset.sum_congr rfl (fun init _ => hconst init), Finset.sum_const, nsmul_eq_mul, hBcard]
      calc (#{a : Fin K → Ω₁ | ∀ idx ∈ B', stepFailed κ L r 𝒜 idx.1
              (fun i : Fin (idx.1 + 1) => a ⟨i.1, by omega⟩)} : ℝ) * (n.choose w : ℝ)
          ≤ (((1 : ℝ) / 4) ^ #B' * (n.choose w : ℝ) ^ K) * (n.choose w : ℝ) :=
            mul_le_mul_of_nonneg_right (ih B') (Nat.cast_nonneg _)
        _ = ((1 : ℝ) / 4) ^ #B' * (n.choose w : ℝ) ^ (K + 1) := by rw [pow_succ]; ring

/-- Union bound over all `B ∈ ([K] choose (K - L + 1))`: the fraction of `K`-tuples that fail to
capture a set of `𝒜` in their union is at most `2 ^ (2 * L - 2 - K)`. -/
private theorem union_miss_prob_le {κ : ℝ} (hκ : 0 < κ) {r w K : ℕ}
    (hr : 1 ≤ r) (hw1 : 1 ≤ w) (hwκ : 256 * (n : ℝ) / κ ≤ (w : ℝ))
    (hKL : Nat.log 2 r + 1 ≤ K)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜ne : 𝒜.Nonempty)
    (h𝒜card : ∀ A ∈ 𝒜, #A ≤ r) (hsp : IsSpread κ 𝒜) :
    let Ω₁ := {Z : Finset (Fin n) // #Z = w}
    (#{zs : Fin K → Ω₁ | ¬∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ) ≤
      ((2 : ℝ) ^ K * ((1 : ℝ) / 4) ^ (K - Nat.log 2 r)) * (n.choose w : ℝ) ^ K := by
  set L := Nat.log 2 r + 1
  set Ω₁ := {Z : Finset (Fin n) // #Z = w}
  set m := K - (L - 1)
  have hm_eq : m = K - Nat.log 2 r := by omega
  have hsub : (univ.filter fun zs : Fin K → Ω₁ =>
      ¬∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1) ⊆
      ((univ : Finset (Fin K)).powersetCard m).biUnion fun B =>
        univ.filter fun zs : Fin K → Ω₁ =>
          ∀ idx ∈ B, stepFailed κ L r 𝒜 idx.1
            (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩) := by
    intro zs hzs
    simp only [mem_filter, mem_univ, true_and] at hzs
    have hnot : (runState κ L r 𝒜 K zs).1 < L := by
      have hle : (runState κ L r 𝒜 K zs).1 ≤ L := (runState_invariants hκ h𝒜card K zs).1
      by_contra hge
      have heq : (runState κ L r 𝒜 K zs).1 = L := by omega
      exact hzs (exists_mem_subset_union_of_stage_eq hκ h𝒜ne h𝒜card hsp zs heq)
    have hcnt := card_failed_steps_ge 𝒜 zs hnot
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcnt
    refine mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨subset_univ _, hBcard⟩, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    intro idx hidx
    exact (mem_filter.mp (hBsub hidx)).2
  have hcard_le : (#{zs : Fin K → Ω₁ | ¬∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ) ≤
      ∑ B ∈ (univ : Finset (Fin K)).powersetCard m,
        (#{zs : Fin K → Ω₁ | ∀ idx ∈ B, stepFailed κ L r 𝒜 idx.1
          (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hterm : ∀ B ∈ (univ : Finset (Fin K)).powersetCard m,
      (#{zs : Fin K → Ω₁ | ∀ idx ∈ B, stepFailed κ L r 𝒜 idx.1
        (fun i : Fin (idx.1 + 1) => zs ⟨i.1, by omega⟩)} : ℝ) ≤
      ((1 : ℝ) / 4) ^ m * (n.choose w : ℝ) ^ K := by
    intro B hB
    have hBc : #B = m := (mem_powersetCard.mp hB).2
    simpa only [hBc] using card_tuples_failing_on_subset_le hκ hr hw1 hwκ h𝒜card K B
  have hpow_le : (K.choose m : ℝ) ≤ (2 : ℝ) ^ K := by
    have h1 : K.choose m ≤ ∑ i ∈ range (K + 1), K.choose i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at h1
    exact_mod_cast h1
  calc (#{zs : Fin K → Ω₁ | ¬∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ)
      ≤ ∑ _B ∈ (univ : Finset (Fin K)).powersetCard m,
          ((1 : ℝ) / 4) ^ m * (n.choose w : ℝ) ^ K := hcard_le.trans (Finset.sum_le_sum hterm)
    _ = (K.choose m : ℝ) * (((1 : ℝ) / 4) ^ m * (n.choose w : ℝ) ^ K) := by
        rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ K * (((1 : ℝ) / 4) ^ m * (n.choose w : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = ((2 : ℝ) ^ K * ((1 : ℝ) / 4) ^ (K - Nat.log 2 r)) * (n.choose w : ℝ) ^ K := by
        rw [hm_eq]; ring

end AdaptiveRounds

section SymmetryCoupling

variable {n : ℕ}

private theorem card_powersetCard_filter_subset {s : ℕ} (U : Finset (Fin n)) (hUs : #U ≤ s) :
    #(((univ : Finset (Fin n)).powersetCard s).filter (U ⊆ ·)) = (n - #U).choose (s - #U) := by
  have hbij : #(((univ : Finset (Fin n)).powersetCard s).filter (U ⊆ ·)) =
      #(Uᶜ.powersetCard (s - #U)) := by
    refine Finset.card_bij (fun R _ => R \ U) ?_ ?_ ?_
    · intro R hR
      simp only [mem_filter, mem_powersetCard] at hR ⊢
      refine ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
      rw [card_sdiff_of_subset hR.2, hR.1.2]
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [← sdiff_union_of_subset (mem_filter.mp hR₁).2,
        ← sdiff_union_of_subset (mem_filter.mp hR₂).2, heq]
    · intro V hV
      rw [mem_powersetCard] at hV
      have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (mem_compl.mp (hV.1 hx2)) hx1
      refine ⟨U ∪ V, ?_, union_sdiff_cancel_left hdisj⟩
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hdisj, hV.2]; omega
  rw [hbij, card_powersetCard, card_compl, Fintype.card_fin]

/-- `S_n`-symmetry coupling: if `K * w ≤ s ≤ n`, then the probability that a uniform `s`-subset
`R ∈ ([n] choose s)` contains some `A ∈ 𝒜` is at least the probability that the union of `K`
independent uniform `w`-subsets contains some `A ∈ 𝒜`. -/
private theorem satisfyingCount_ge_union_prob {w K s : ℕ} (hKw : K * w ≤ s) (hsn : s ≤ n)
    (𝒜 : Finset (Finset (Fin n))) :
    let Ω₁ := {Z : Finset (Fin n) // #Z = w}
    (#{zs : Fin K → Ω₁ | ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ) /
      ((n.choose w : ℝ) ^ K) ≤
      (#{R ∈ (univ : Finset (Fin n)).powersetCard s | ∃ A ∈ 𝒜, A ⊆ R} : ℝ) / (n.choose s : ℝ) := by
  classical
  set Ω₁ := {Z : Finset (Fin n) // #Z = w}
  have hcardΩ : Fintype.card Ω₁ = n.choose w := card_subtype_card_eq w
  have hcardK : Fintype.card (Fin K → Ω₁) = (n.choose w) ^ K := by
    simp [hcardΩ]
  -- If w > n and K ≥ 1, LHS = 0 / 0 = 0 ≤ RHS; if K = 0, s ≥ 0, handle cleanly.
  by_cases hw_le : w ≤ n
  · have hnw_pos : (0 : ℝ) < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hw_le
    have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
    let U (zs : Fin K → Ω₁) : Finset (Fin n) := univ.biUnion fun i => (zs i).1
    have hU_card : ∀ zs : Fin K → Ω₁, #(U zs) ≤ s := fun zs => by
      calc #(U zs)
          ≤ ∑ i : Fin K, #(zs i).1 := card_biUnion_le
        _ = ∑ _i : Fin K, w := Finset.sum_congr rfl fun i _ => (zs i).2
        _ = K * w := by simp
        _ ≤ s := hKw
    -- Weight W(R) = ∑_{zs : U(zs) ⊆ R} 1 / choose(n - |U(zs)|, s - |U(zs)|).
    let W (R : Finset (Fin n)) : ℝ :=
      ∑ zs : Fin K → Ω₁, if U zs ⊆ R then ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹ else 0
    -- Key symmetry: W(R) is invariant under S_n, hence constant on powersetCard s.
    have hW_perm : ∀ (π : Equiv.Perm (Fin n)) (R : Finset (Fin n)),
        W (R.map π.toEmbedding) = W R := by
      intro π R
      let act : (Fin K → Ω₁) ≃ (Fin K → Ω₁) :=
        { toFun := fun zs i => ⟨(zs i).1.map π.toEmbedding, by rw [card_map, (zs i).2]⟩
          invFun := fun zs i => ⟨(zs i).1.map π.symm.toEmbedding, by rw [card_map, (zs i).2]⟩
          left_inv := fun zs => funext fun i => Subtype.ext (by ext x; simp)
          right_inv := fun zs => funext fun i => Subtype.ext (by ext x; simp) }
      simp only [W]
      refine Fintype.sum_equiv act.symm _ _ fun zs => ?_
      have hact_symm : ∀ (zs : Fin K → Ω₁) (i : Fin K),
          (act.symm zs i).1 = (zs i).1.map π.symm.toEmbedding := fun _ _ => rfl
      have hU_map : U zs = (U (act.symm zs)).map π.toEmbedding := by
        ext x
        simp only [U, mem_biUnion, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, hact_symm]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨π.symm x, ⟨i, x, hi, rfl⟩, by simp⟩
        · rintro ⟨y, ⟨i, z, hz, hy⟩, rfl⟩
          have : π y = z := by rw [← hy]; simp
          exact ⟨i, this ▸ hz⟩
      have hsub_iff : U zs ⊆ R.map π.toEmbedding ↔ U (act.symm zs) ⊆ R := by
        rw [hU_map]
        constructor
        · intro h x hx
          have := h (mem_map.mpr ⟨x, hx, rfl⟩)
          obtain ⟨y, hy, hyx⟩ := mem_map.mp this
          exact (π.injective hyx) ▸ hy
        · intro h x hx
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
          exact mem_map.mpr ⟨y, h hy, rfl⟩
      have hcard_eq : #(U zs) = #(U (act.symm zs)) := by rw [hU_map, card_map]
      simp only [hsub_iff, hcard_eq]
    -- Any two R₁, R₂ ∈ powersetCard s are related by a permutation π ∈ S_n.
    have hW_const : ∀ R₁ ∈ (univ : Finset (Fin n)).powersetCard s,
        ∀ R₂ ∈ (univ : Finset (Fin n)).powersetCard s, W R₁ = W R₂ := by
      intro R₁ hR₁ R₂ hR₂
      have hc1 : #R₁ = s := (mem_powersetCard.mp hR₁).2
      have hc2 : #R₂ = s := (mem_powersetCard.mp hR₂).2
      have hc1' : #R₁ᶜ = #R₂ᶜ := by rw [card_compl, card_compl, hc1, hc2]
      have eIn : ↥R₁ ≃ ↥R₂ := Fintype.equivOfCardEq (by simp [hc1, hc2])
      have eOut : ↥R₁ᶜ ≃ ↥R₂ᶜ := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, hc1'])
      let π : Equiv.Perm (Fin n) :=
        { toFun := fun x =>
            if hx : x ∈ R₁ then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, mem_compl.mpr hx⟩).1
          invFun := fun y =>
            if hy : y ∈ R₂ then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, mem_compl.mpr hy⟩).1
          left_inv := fun x => by
            by_cases hx : x ∈ R₁
            · have hmem : (eIn ⟨x, hx⟩).1 ∈ R₂ := (eIn ⟨x, hx⟩).2
              simp [hx, hmem]
            · have hmem : (eOut ⟨x, mem_compl.mpr hx⟩).1 ∉ R₂ :=
                mem_compl.mp (eOut ⟨x, mem_compl.mpr hx⟩).2
              simp [hx, hmem]
          right_inv := fun y => by
            by_cases hy : y ∈ R₂
            · have hmem : (eIn.symm ⟨y, hy⟩).1 ∈ R₁ := (eIn.symm ⟨y, hy⟩).2
              simp [hy, hmem]
            · have hmem : (eOut.symm ⟨y, mem_compl.mpr hy⟩).1 ∉ R₁ :=
                mem_compl.mp (eOut.symm ⟨y, mem_compl.mpr hy⟩).2
              simp [hy, hmem] }
      have hmap : R₁.map π.toEmbedding = R₂ := by
        ext y
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [π, Equiv.coe_fn_mk, hx, ↓reduceDIte]
          exact (eIn ⟨x, hx⟩).2
        · intro hy
          refine ⟨(eIn.symm ⟨y, hy⟩).1, (eIn.symm ⟨y, hy⟩).2, ?_⟩
          simp [π, (eIn.symm ⟨y, hy⟩).2]
      rw [← hmap, hW_perm]
    -- Total sum of W(R) over R ∈ powersetCard s equals |Fin K → Ω₁| = (n.choose w)^K.
    have hW_sum : ∑ R ∈ (univ : Finset (Fin n)).powersetCard s, W R = (n.choose w : ℝ) ^ K := by
      simp only [W]
      rw [Finset.sum_comm]
      have hper_zs : ∀ zs : Fin K → Ω₁,
          (∑ R ∈ (univ : Finset (Fin n)).powersetCard s,
            if U zs ⊆ R then ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹ else 0) = 1 := by
        intro zs
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_powersetCard_filter_subset (U zs) (hU_card zs)]
        have hpos : (0 : ℝ) < ((n - #(U zs)).choose (s - #(U zs)) : ℝ) := by
          have := hU_card zs
          exact_mod_cast Nat.choose_pos (by omega : s - #(U zs) ≤ n - #(U zs))
        exact mul_inv_cancel₀ hpos.ne'
      rw [Finset.sum_congr rfl (fun zs _ => hper_zs zs), Finset.sum_const, card_univ,
        hcardK, nsmul_eq_mul, mul_one, Nat.cast_pow]
    -- Hence W(R) = (n.choose w)^K / (n.choose s) for every R ∈ powersetCard s.
    have hW_val : ∀ R ∈ (univ : Finset (Fin n)).powersetCard s,
        W R = (n.choose w : ℝ) ^ K / (n.choose s : ℝ) := by
      intro R hR
      have h1 : ∑ R' ∈ (univ : Finset (Fin n)).powersetCard s, W R' =
          (n.choose s : ℝ) * W R := by
        rw [Finset.sum_congr rfl (fun R' hR' => hW_const R' hR' R hR),
          Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hW_sum] at h1
      field_simp [hns_pos.ne']
      linarith
    -- Now sum W(R) over good R ∈ G := {R ∈ powersetCard s | ∃ A ∈ 𝒜, A ⊆ R}.
    set G := ((univ : Finset (Fin n)).powersetCard s).filter fun R => ∃ A ∈ 𝒜, A ⊆ R
    have hG_sum : ∑ R ∈ G, W R = (#G : ℝ) * ((n.choose w : ℝ) ^ K / (n.choose s : ℝ)) := by
      rw [Finset.sum_congr rfl (fun R hR => hW_val R (mem_filter.mp hR).1),
        Finset.sum_const, nsmul_eq_mul]
    have hG_ge : (#{zs : Fin K → Ω₁ | ∃ A ∈ 𝒜, A ⊆ U zs} : ℝ) ≤ ∑ R ∈ G, W R := by
      simp only [W]
      rw [Finset.sum_comm]
      have hpt : ∀ zs : Fin K → Ω₁,
          (if ∃ A ∈ 𝒜, A ⊆ U zs then (1 : ℝ) else 0) ≤
          ∑ R ∈ G, if U zs ⊆ R then ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹ else 0 := by
        intro zs
        split_ifs with hgood
        · obtain ⟨A, hA, hAU⟩ := hgood
          have hsub : ((univ.powersetCard s).filter (U zs ⊆ ·)) ⊆ G := by
            intro R hR
            exact mem_filter.mpr ⟨(mem_filter.mp hR).1, A, hA, hAU.trans (mem_filter.mp hR).2⟩
          have h1 : (∑ R ∈ (univ.powersetCard s).filter (U zs ⊆ ·),
              ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹) ≤
              ∑ R ∈ G, if U zs ⊆ R then ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹ else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro R hR
            exact mem_filter.mpr ⟨hsub hR, (mem_filter.mp hR).2⟩
          have hcnt := card_powersetCard_filter_subset (U zs) (hU_card zs)
          have hpos : (0 : ℝ) < ((n - #(U zs)).choose (s - #(U zs)) : ℝ) := by
            have := hU_card zs
            exact_mod_cast Nat.choose_pos (by omega : s - #(U zs) ≤ n - #(U zs))
          have heq1 : (∑ _R ∈ (univ.powersetCard s).filter (U zs ⊆ ·),
              ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹) = 1 := by
            rw [Finset.sum_const, hcnt, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
          linarith
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      calc (#{zs : Fin K → Ω₁ | ∃ A ∈ 𝒜, A ⊆ U zs} : ℝ)
          = ∑ zs : Fin K → Ω₁, if ∃ A ∈ 𝒜, A ⊆ U zs then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]
        _ ≤ ∑ zs : Fin K → Ω₁, ∑ R ∈ G,
              if U zs ⊆ R then ((n - #(U zs)).choose (s - #(U zs)) : ℝ)⁻¹ else 0 :=
            Finset.sum_le_sum fun zs _ => hpt zs
    rw [hG_sum] at hG_ge
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n.choose w : ℝ) ^ K)]
    have heq : (#G : ℝ) / (n.choose s : ℝ) * (n.choose w : ℝ) ^ K =
        (#G : ℝ) * ((n.choose w : ℝ) ^ K / (n.choose s : ℝ)) := by ring
    linarith
  · -- w > n: since K * w ≤ s ≤ n, we must have K = 0.
    have hK0 : K = 0 := by
      by_contra hK
      have : 1 ≤ K := Nat.pos_of_ne_zero hK
      have : w ≤ K * w := Nat.le_mul_of_pos_left w this
      omega
    subst hK0
    simp only [pow_zero, div_one]
    have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
    by_cases hemp : ∅ ∈ 𝒜
    · have hG : ((univ : Finset (Fin n)).powersetCard s).filter (fun R => ∃ A ∈ 𝒜, A ⊆ R) =
          (univ : Finset (Fin n)).powersetCard s :=
        filter_true_of_mem fun R _ => ⟨∅, hemp, empty_subset R⟩
      rw [hG, card_powersetCard, card_univ, Fintype.card_fin, div_self hns_pos.ne']
      have hcard1 : #{zs : Fin 0 → Ω₁ | ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} ≤ 1 := by
        calc #{zs : Fin 0 → Ω₁ | ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1}
            ≤ Fintype.card (Fin 0 → Ω₁) := card_le_univ _
          _ = 1 := by simp
      exact_mod_cast hcard1
    · have h0 : (univ.filter fun zs : Fin 0 → Ω₁ =>
          ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1) = ∅ := by
        refine filter_eq_empty_iff.mpr fun zs _ => ?_
        rintro ⟨A, hA, hAsub⟩
        have hU0 : (univ.biUnion fun i : Fin 0 => (zs i).1) = ∅ := by simp
        rw [hU0, subset_empty] at hAsub
        exact hemp (hAsub ▸ hA)
      rw [h0, card_empty, Nat.cast_zero]
      positivity

end SymmetryCoupling

section RaoSpreadLemma

variable {n : ℕ}

/-- Fixed-size slice form of **Lemma (`lem:satisfy`, `depth-4.tex:271-276`, Rao 2020 Lemma 4)**:
if `∅ ≠ 𝒜 ⊆ ([n] choose r)` is `κ`-spread with `κ ≥ (3000 / (s / n)) * log(r / ε)`,
`1 ≤ s ≤ n`, and `0 < ε < 1`, then `𝒜` is `(s, ε)`-satisfying. -/
theorem rao_spread_lemma_count {r s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜ne : 𝒜.Nonempty) (h𝒜r : ∀ A ∈ 𝒜, #A = r)
    {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ_ge : (3000 / ((s : ℝ) / (n : ℝ))) * Real.log ((r : ℝ) / ε) ≤ κ)
    (hsp : IsSpread κ 𝒜) :
    IsSatisfyingCount s ε 𝒜 := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le hs1 hsn
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  -- Case r = 0: ∅ ∈ 𝒜, so every s-subset contains ∅.
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · obtain ⟨A₀, hA₀⟩ := h𝒜ne
    have hA₀e : A₀ = ∅ := card_eq_zero.mp (h𝒜r A₀ hA₀)
    have hfilt : ((univ : Finset (Fin n)).powersetCard s).filter (fun R => ∃ A ∈ 𝒜, A ⊆ R) =
        (univ : Finset (Fin n)).powersetCard s :=
      filter_true_of_mem fun R _ => ⟨∅, hA₀e ▸ hA₀, empty_subset R⟩
    rw [isSatisfyingCount_iff, hfilt, card_powersetCard, card_univ, Fintype.card_fin,
      div_self hns_pos.ne']
    linarith
  -- Now r ≥ 1, so r / ε > 1 and log(r / ε) > 0, hence κ > 0.
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrε_gt1 : 1 < (r : ℝ) / ε := (one_lt_div hε0).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((r : ℝ) / ε) := Real.log_pos hrε_gt1
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ_ge
  -- Case r = 1: direct 1-line bound via `Cslib.card_filter_disjoint_powersetCard_le`.
  rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
  · let U : Finset (Fin n) := 𝒜.biUnion id
    have hUcard : #U = #𝒜 := by
      have hdisj : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id := by
        intro A hA B hB hne
        change Disjoint A B
        obtain ⟨a, rfl⟩ := card_eq_one.mp (h𝒜r A hA)
        obtain ⟨b, rfl⟩ := card_eq_one.mp (h𝒜r B hB)
        exact disjoint_singleton.mpr fun hab => hne (congrArg singleton hab)
      rw [card_biUnion hdisj]
      simpa using Finset.sum_congr rfl fun A hA => h𝒜r A hA
    -- From κ-spreadness on any singleton A ∈ 𝒜, κ ≤ |𝒜| = |U|.
    have hκ_le_U : κ ≤ (#U : ℝ) := by
      obtain ⟨A₀, hA₀⟩ := h𝒜ne
      have h1 := isSpread_iff.mp hsp A₀
      have hfilt : 𝒜.filter (A₀ ⊆ ·) = {A₀} := by
        ext A
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hA, hsub⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [h𝒜r A hA, h𝒜r A₀ hA₀])).symm
        · rintro rfl; exact ⟨hA₀, subset_rfl⟩
      rw [hfilt, card_singleton, h𝒜r A₀ hA₀, pow_one, Nat.cast_one] at h1
      have hApos : (0 : ℝ) < (#𝒜 : ℝ) := by exact_mod_cast card_pos.mpr ⟨A₀, hA₀⟩
      have h2 : κ ≤ (#𝒜 : ℝ) := (inv_le_inv₀ hApos hκ_pos).mp (by simpa [one_div] using h1)
      rwa [hUcard]
    have hmiss := Cslib.card_filter_disjoint_powersetCard_le (s := (univ : Finset (Fin n)))
      (U := U) (subset_univ U) s
    simp only [card_powersetCard, card_univ, Fintype.card_fin] at hmiss
    have hcompl :
        ((univ : Finset (Fin n)).powersetCard s).filter (fun R => ¬∃ A ∈ 𝒜, A ⊆ R) =
        ((univ : Finset (Fin n)).powersetCard s).filter (Disjoint U) := by
      ext R
      simp only [mem_filter, Finset.disjoint_left, U, mem_biUnion, id_eq]
      constructor
      · rintro ⟨hR, hno⟩
        refine ⟨hR, fun x hx hxR => ?_⟩
        rcases hx with ⟨A, hA, hxA⟩
        obtain ⟨a, rfl⟩ := card_eq_one.mp (h𝒜r A hA)
        obtain rfl := mem_singleton.mp hxA
        exact hno ⟨{x}, hA, singleton_subset_iff.mpr hxR⟩
      · rintro ⟨hR, hdisj⟩
        refine ⟨hR, ?_⟩
        rintro ⟨A, hA, hAR⟩
        obtain ⟨a, rfl⟩ := card_eq_one.mp (h𝒜r A hA)
        exact hdisj ⟨{a}, hA, mem_singleton_self a⟩ (hAR (mem_singleton_self a))
    have hadd : (#{R ∈ (univ : Finset (Fin n)).powersetCard s | ∃ A ∈ 𝒜, A ⊆ R} : ℝ) +
        (#{R ∈ (univ : Finset (Fin n)).powersetCard s | ¬∃ A ∈ 𝒜, A ⊆ R} : ℝ) =
        (n.choose s : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n)).powersetCard s) (p := fun R => ∃ A ∈ 𝒜, A ⊆ R)
      rw [card_powersetCard, card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hexp_le : Real.exp (-((#U : ℝ) * (s : ℝ) / (n : ℝ))) ≤ ε := by
      have h1 : Real.log (1 / ε) ≤ (#U : ℝ) * (s : ℝ) / (n : ℝ) := by
        have h2 : (3000 : ℝ) * Real.log (1 / ε) ≤ κ * ((s : ℝ) / (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hκ_ge (by positivity : 0 ≤ (s : ℝ) / (n : ℝ))
          have hr1' : ((1 : ℕ) : ℝ) / ε = 1 / ε := by simp
          rw [hr1'] at this
          have hcancel : 3000 / ((s : ℝ) / (n : ℝ)) * Real.log (1 / ε) * ((s : ℝ) / (n : ℝ)) =
              3000 * Real.log (1 / ε) := by
            field_simp [hs_real.ne', hn_real.ne']
          linarith
        have h3 : κ * ((s : ℝ) / (n : ℝ)) ≤ (#U : ℝ) * (s : ℝ) / (n : ℝ) := by
          calc κ * ((s : ℝ) / (n : ℝ))
              ≤ (#U : ℝ) * ((s : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hκ_le_U (by positivity)
            _ = (#U : ℝ) * (s : ℝ) / (n : ℝ) := (mul_div_assoc _ _ _).symm
        have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
        linarith
      calc Real.exp (-((#U : ℝ) * (s : ℝ) / (n : ℝ)))
          ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (1 / ε)))⁻¹ := Real.exp_neg _
        _ = (1 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε := by field_simp [hε0.ne']
    rw [isSatisfyingCount_iff, le_div_iff₀ hns_pos]
    rw [← hcompl] at hmiss
    have hmiss2 : (#{R ∈ (univ : Finset (Fin n)).powersetCard s | ¬∃ A ∈ 𝒜, A ⊆ R} : ℝ) ≤
        (n.choose s : ℝ) * ε :=
      hmiss.trans (mul_le_mul_of_nonneg_left hexp_le hns_pos.le)
    linarith
  -- Case r ≥ 2: run adaptive K-round halving process!
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hrε_ge2 : (2 : ℝ) ≤ (r : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hlog2_ge1 : 1 ≤ Real.logb 2 ((r : ℝ) / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact hrε_ge2
  -- Spreadness forces κ ≤ n (since κ^r ≤ |𝒜| ≤ n.choose r ≤ n^r).
  have hκ_le_n : κ ≤ (n : ℝ) := by
    obtain ⟨A₀, hA₀⟩ := h𝒜ne
    have h1 := isSpread_iff.mp hsp A₀
    have hfilt : 𝒜.filter (A₀ ⊆ ·) = {A₀} := by
      ext A
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hA, hsub⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [h𝒜r A hA, h𝒜r A₀ hA₀])).symm
      · rintro rfl; exact ⟨hA₀, subset_rfl⟩
    rw [hfilt, card_singleton, h𝒜r A₀ hA₀, Nat.cast_one] at h1
    have hApos : (0 : ℝ) < (#𝒜 : ℝ) := by exact_mod_cast card_pos.mpr ⟨A₀, hA₀⟩
    have hκr_le : κ ^ r ≤ (#𝒜 : ℝ) :=
      (inv_le_inv₀ hApos (by positivity : (0 : ℝ) < κ ^ r)).mp (by simpa [one_div] using h1)
    have hA_le_nr : (#𝒜 : ℝ) ≤ (n : ℝ) ^ r := by
      have h2 : #𝒜 ≤ n.choose r := by
        simpa using card_le_card fun A hA => mem_powersetCard.mpr ⟨subset_univ _, h𝒜r A hA⟩
      have h3 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r :=
        (Nat.choose_le_pow_div r n).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
      exact (by exact_mod_cast h2 : (#𝒜 : ℝ) ≤ (n.choose r : ℝ)).trans h3
    exact le_of_pow_le_pow_left₀ (by omega) hn_real.le (hκr_le.trans hA_le_nr)
  set L : ℕ := Nat.log 2 r + 1
  set K : ℕ := 2 * L + ⌈Real.logb 2 (1 / ε)⌉₊
  set w : ℕ := ⌈256 * (n : ℝ) / κ⌉₊
  have hw_ge_256 : 256 ≤ w := by
    have h1 : (256 : ℝ) ≤ (w : ℝ) :=
      ((le_div_iff₀ hκ_pos).mpr (by nlinarith) : (256 : ℝ) ≤
        256 * (n : ℝ) / κ).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hw1 : 1 ≤ w := by omega
  have hwκ : 256 * (n : ℝ) / κ ≤ (w : ℝ) := Nat.le_ceil _
  have hw_le : (w : ℝ) ≤ 257 * (n : ℝ) / κ := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 256 * (n : ℝ) / κ by positivity)
    have hge1 : 1 ≤ (n : ℝ) / κ := (one_le_div hκ_pos).mpr hκ_le_n
    have heq : 256 * (n : ℝ) / κ + (n : ℝ) / κ = 257 * (n : ℝ) / κ := by ring
    linarith
  have hK_le : (K : ℝ) ≤ 5 * Real.logb 2 ((r : ℝ) / ε) := by
    have hL_le : (Nat.log 2 r : ℝ) ≤ Real.logb 2 (r : ℝ) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 r) ≤ (r : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have hlogε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr hε1.le)
    have hceil_le : (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) ≤ Real.logb 2 (1 / ε) + 1 :=
      (Nat.ceil_lt_add_one hlogε_nn).le
    have hlog_split : Real.logb 2 ((r : ℝ) / ε) = Real.logb 2 (r : ℝ) + Real.logb 2 (1 / ε) := by
      rw [show (r : ℝ) / ε = (r : ℝ) * (1 / ε) by ring,
        Real.logb_mul (by positivity) (by positivity)]
    have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) hr_real
    simp only [K, L]; push_cast; linarith
  have hlogb_le_2log : Real.logb 2 ((r : ℝ) / ε) ≤ 2 * Real.log ((r : ℝ) / ε) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h1
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
  have hKw : K * w ≤ s := by
    have hKw_r : (K : ℝ) * (w : ℝ) ≤ (s : ℝ) :=
      calc (K : ℝ) * (w : ℝ)
          ≤ (5 * Real.logb 2 ((r : ℝ) / ε)) * (257 * (n : ℝ) / κ) :=
            mul_le_mul hK_le hw_le (by positivity) (by positivity)
        _ ≤ (5 * (2 * Real.log ((r : ℝ) / ε))) * (257 * (n : ℝ) / κ) := by gcongr
        _ ≤ 3000 * Real.log ((r : ℝ) / ε) * (n : ℝ) / κ := by
            have : (5 * (2 * Real.log ((r : ℝ) / ε))) * (257 * (n : ℝ) / κ) =
                2570 * Real.log ((r : ℝ) / ε) * (n : ℝ) / κ := by ring
            rw [this]; gcongr; norm_num
        _ ≤ (s : ℝ) := by
            rw [div_le_iff₀ hκ_pos]
            have h1 := mul_le_mul_of_nonneg_right hκ_ge hs_real.le
            have h2 : 3000 / ((s : ℝ) / (n : ℝ)) * Real.log ((r : ℝ) / ε) * (s : ℝ) =
                3000 * Real.log ((r : ℝ) / ε) * (n : ℝ) := by
              field_simp [hs_real.ne', hn_real.ne']
            linarith
    exact_mod_cast hKw_r
  have hKL : L ≤ K := by omega
  have hmiss := union_miss_prob_le hκ_pos hr1 hw1 hwκ hKL h𝒜ne
    (fun A hA => (h𝒜r A hA).le) hsp
  have hcouple := satisfyingCount_ge_union_prob (𝒜 := 𝒜) hKw hsn
  have hprob_eps : (2 : ℝ) ^ K * ((1 : ℝ) / 4) ^ (K - Nat.log 2 r) ≤ ε := by
    have hpow_eq : (2 : ℝ) ^ K * ((1 : ℝ) / 4) ^ (K - Nat.log 2 r) =
        ((1 : ℝ) / 2) ^ (K - 2 * Nat.log 2 r) := by
      have hsub : 2 * (K - Nat.log 2 r) = K + (K - 2 * Nat.log 2 r) := by omega
      have h1 : ((1 : ℝ) / 4) ^ (K - Nat.log 2 r) =
          ((1 : ℝ) / 2) ^ K * ((1 : ℝ) / 2) ^ (K - 2 * Nat.log 2 r) := by
        rw [show ((1 : ℝ) / 4) = ((1 : ℝ) / 2) ^ 2 by norm_num, ← pow_mul, hsub, pow_add]
      rw [h1, ← mul_assoc, ← mul_pow]; norm_num
    rw [hpow_eq, one_div, inv_pow]
    have hexp_ge : Real.logb 2 (1 / ε) ≤ ((K - 2 * Nat.log 2 r : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.logb 2 (1 / ε)⌉₊ ≤
        K - 2 * Nat.log 2 r))
    have h2pow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2pow
    exact (inv_le_comm₀ (by positivity) hε0).mpr (by simpa [one_div] using h2pow)
  set Ω₁ := {Z : Finset (Fin n) // #Z = w}
  have hw_le_n : w ≤ n := by
    have : w ≤ K * w := Nat.le_mul_of_pos_left w (by omega)
    omega
  have hnw_pos : (0 : ℝ) < (n.choose w : ℝ) ^ K := by
    have : (0 : ℝ) < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hw_le_n
    positivity
  have hhit_add_miss :
      (#{zs : Fin K → Ω₁ | ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ) +
      (#{zs : Fin K → Ω₁ | ¬∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ) =
      (n.choose w : ℝ) ^ K := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin K → Ω₁)))
      (p := fun zs => ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1)
    rw [card_univ, Fintype.card_pi_const, card_subtype_card_eq w] at h1
    exact_mod_cast h1
  have hhit_ge : 1 - ε ≤
      (#{zs : Fin K → Ω₁ | ∃ A ∈ 𝒜, A ⊆ univ.biUnion fun i => (zs i).1} : ℝ) /
        ((n.choose w : ℝ) ^ K) := by
    rw [le_div_iff₀ hnw_pos]
    have hmiss2 := hmiss.trans (mul_le_mul_of_nonneg_right hprob_eps hnw_pos.le)
    linarith
  exact isSatisfyingCount_iff.mpr (hhit_ge.trans hcouple)

/-- **Lemma (`lem:satisfy`, `depth-4.tex:271-276`, Rao 2020 Lemma 4)**:
there exists a universal constant `C > 0` (namely `C = 6000`) such that every nonempty
`κ`-spread family `𝒜 ⊆ ([n] choose r)` with `κ ≥ (C / p) * log(r / ε)` (`0 < p ≤ 1`,
`0 < ε < 1`, and `1 ≤ ⌊p n⌋₊`) is `(p, ε)`-satisfying. -/
theorem rao_spread_lemma {r : ℕ} {p ε κ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hpn : 1 ≤ ⌊p * (n : ℝ)⌋₊)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜ne : 𝒜.Nonempty) (h𝒜r : ∀ A ∈ 𝒜, #A = r)
    (hκ_ge : (6000 / p) * Real.log ((r : ℝ) / ε) ≤ κ) (hsp : IsSpread κ 𝒜) :
    IsSatisfying p ε 𝒜 := by
  rw [isSatisfying_iff]
  set s : ℕ := ⌊p * (n : ℝ)⌋₊
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [s] at hpn
    · exact h
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsn : s ≤ n := by
    have h1 : (s : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans (by nlinarith)
    exact_mod_cast h1
  have hs_ge_half : p * (n : ℝ) / 2 ≤ (s : ℝ) := by
    have h1 : p * (n : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hpn
    linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · exact rao_spread_lemma_count hpn hsn h𝒜ne h𝒜r hε0 hε1 (by simpa using hκ_ge) hsp
  have hlog_nn : 0 ≤ Real.log ((r : ℝ) / ε) := by
    have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    exact Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
  have hκ_s : (3000 / ((s : ℝ) / (n : ℝ))) * Real.log ((r : ℝ) / ε) ≤ κ := by
    have hdiv : 3000 / ((s : ℝ) / (n : ℝ)) ≤ 6000 / p := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hpn
      rw [div_div_eq_mul_div, div_le_div_iff₀ hs_pos hp0]; linarith
    exact (mul_le_mul_of_nonneg_right hdiv hlog_nn).trans hκ_ge
  exact rao_spread_lemma_count hpn hsn h𝒜ne h𝒜r hε0 hε1 hκ_s hsp

end RaoSpreadLemma

end Papers.arxiv_2304_02555
