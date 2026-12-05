module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.Defs

/-!
# Path-Law Factorization, Symmetries, Measurability, and Law Transfer

This module provides prefix congruence, `coordWalk` factorization, sign-reflection and translation
invariances, measurability and integrability of finite-horizon local-time observables and events,
and pushforward/expectation law transfer across realizations of `IsSimpleSymmRandomWalkAt` for
Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited edges
of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- **Prefix congruence and `coordWalk` factorization**:
  `Papers.arxiv_2310_16657.siteLocalTime_congr`,
  `Papers.arxiv_2310_16657.rarelyVisitedSiteCount_congr`,
  `Papers.arxiv_2310_16657.upcrossingCount_congr`,
  `Papers.arxiv_2310_16657.downcrossingCount_congr`,
  `Papers.arxiv_2310_16657.edgeLocalTime_congr`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeCount_congr`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdgeCount_congr`,
  `Papers.arxiv_2310_16657.negRarelyVisitedEdgeCount_congr`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeSubsets_congr`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdgeSubsets_congr`,
  `Papers.arxiv_2310_16657.negRarelyVisitedEdgeSubsets_congr`, and `*_eq_coordWalk` /
  `*_eq_preimage_coordWalk` identities.
- **Symmetry and translation invariances**:
  `Papers.arxiv_2310_16657.edgeLocalTime_neg`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeCount_neg`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdgeCount_neg`,
  `Papers.arxiv_2310_16657.negRarelyVisitedEdgeCount_neg`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdgeSubsets_neg`,
  `Papers.arxiv_2310_16657.edgeLocalTime_add_const`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeCount_add_const`.
- **Measurability, integrability, and law transfer**:
  `Papers.arxiv_2310_16657.measurable_rarelyVisitedEdgeCount`,
  `Papers.arxiv_2310_16657.measurable_posRarelyVisitedEdgeCount`,
  `Papers.arxiv_2310_16657.measurable_rarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.measurable_posRarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.measurableSet_eventC1`,
  `Papers.arxiv_2310_16657.measurableSet_eventC2Between`,
  `Papers.arxiv_2310_16657.measurableSet_eventC2`,
  `Papers.arxiv_2310_16657.measurableSet_eventD1`,
  `Papers.arxiv_2310_16657.measurableSet_eventD2`,
  `Papers.arxiv_2310_16657.integrable_rarelyVisitedEdgeCount`,
  `Papers.arxiv_2310_16657.integrable_rarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.integrable_posRarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.map_path_eq_markovChainLaw`,
  `Papers.arxiv_2310_16657.measure_preimage_path_eq`,
  `Papers.arxiv_2310_16657.measureReal_preimage_path_eq`,
  `Papers.arxiv_2310_16657.integral_path_eq`,
  `Papers.arxiv_2310_16657.integral_rarelyVisitedEdgeCount_eq`,
  `Papers.arxiv_2310_16657.integral_rarelyVisitedEdgeSubsets_eq`,
  `Papers.arxiv_2310_16657.integral_negRarelyVisitedEdgeSubsets_eq_pos`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 2 (lines 193–215): law-transfer lemmas connecting arbitrary realizations of
  `IsSimpleSymmRandomWalkAt` to the canonical coordinate process on path space.
- Section 3.1 (lines 632–635): sign-reflection
  symmetry `integral_negRarelyVisitedEdgeSubsets_eq_pos`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2310_16657

/-! ### Prefix congruence and factorization through `coordWalk` -/

section CongruenceAndFactorization

section Congr

variable {Ω₁ Ω₂ : Type*} {S₁ : ℕ → Ω₁ → ℤ} {S₂ : ℕ → Ω₂ → ℤ} {n : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}

/-- Prefix congruence for `siteLocalTime` up to time `n`. -/
theorem siteLocalTime_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (y : ℤ) :
    siteLocalTime S₁ y n ω₁ = siteLocalTime S₂ y n ω₂ :=
  congrArg card (filter_congr fun k hk ↦ by rw [h k (mem_Iic.mp hk)])

/-- Prefix congruence for `rarelyVisitedSiteCount` up to time `n`. -/
theorem rarelyVisitedSiteCount_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) :
    rarelyVisitedSiteCount S₁ n ω₁ = rarelyVisitedSiteCount S₂ n ω₂ := by
  rw [rarelyVisitedSiteCount_def, rarelyVisitedSiteCount_def]; congr 1
  ext x; simp only [mem_rarelyVisitedSites, siteLocalTime_congr h x]

/-- Prefix congruence for `upcrossingCount` up to time `n`. -/
theorem upcrossingCount_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (y : ℤ) :
    upcrossingCount S₁ y n ω₁ = upcrossingCount S₂ y n ω₂ := by
  rw [upcrossingCount_eq_card_range, upcrossingCount_eq_card_range]
  exact congrArg card (filter_congr fun j hj ↦ by
    have hjn := mem_range.mp hj; rw [h (j + 1) hjn, h j (Nat.le_of_lt hjn)])

/-- Prefix congruence for `downcrossingCount` up to time `n`. -/
theorem downcrossingCount_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (y : ℤ) :
    downcrossingCount S₁ y n ω₁ = downcrossingCount S₂ y n ω₂ := by
  rw [downcrossingCount_eq_card_range, downcrossingCount_eq_card_range]
  exact congrArg card (filter_congr fun j hj ↦ by
    have hjn := mem_range.mp hj; rw [h (j + 1) hjn, h j (Nat.le_of_lt hjn)])

/-- Prefix congruence for `edgeLocalTime` up to time `n`. -/
theorem edgeLocalTime_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (y : ℤ) :
    edgeLocalTime S₁ y n ω₁ = edgeLocalTime S₂ y n ω₂ := by
  rw [edgeLocalTime_def, edgeLocalTime_def, upcrossingCount_congr h (y + 1),
    downcrossingCount_congr h y]

private lemma rarelyVisitedEdgeSites_congr_aux (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) :
    rarelyVisitedEdgeSites S₁ n ω₁ = rarelyVisitedEdgeSites S₂ n ω₂ := by
  ext x; simp only [mem_rarelyVisitedEdgeSites, edgeLocalTime_congr h x]

/-- Prefix congruence for `rarelyVisitedEdgeCount` up to time `n`. -/
theorem rarelyVisitedEdgeCount_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) :
    rarelyVisitedEdgeCount S₁ n ω₁ = rarelyVisitedEdgeCount S₂ n ω₂ := by
  rw [rarelyVisitedEdgeCount_eq_card_sites, rarelyVisitedEdgeCount_eq_card_sites,
    rarelyVisitedEdgeSites_congr_aux h]

/-- Prefix congruence for `posRarelyVisitedEdgeCount` up to time `n`. -/
theorem posRarelyVisitedEdgeCount_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) :
    posRarelyVisitedEdgeCount S₁ n ω₁ = posRarelyVisitedEdgeCount S₂ n ω₂ := by
  rw [posRarelyVisitedEdgeCount_def, posRarelyVisitedEdgeCount_def, posRarelyVisitedEdges_def,
    posRarelyVisitedEdges_def, rarelyVisitedEdgeSites_congr_aux h]

/-- Prefix congruence for `negRarelyVisitedEdgeCount` up to time `n`. -/
theorem negRarelyVisitedEdgeCount_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) :
    negRarelyVisitedEdgeCount S₁ n ω₁ = negRarelyVisitedEdgeCount S₂ n ω₂ := by
  rw [negRarelyVisitedEdgeCount_def, negRarelyVisitedEdgeCount_def, negRarelyVisitedEdges_def,
    negRarelyVisitedEdges_def, rarelyVisitedEdgeSites_congr_aux h]

/-- Prefix congruence for `rarelyVisitedEdgeSubsets` up to time `n`. -/
theorem rarelyVisitedEdgeSubsets_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (m : ℕ) :
    rarelyVisitedEdgeSubsets S₁ m n ω₁ = rarelyVisitedEdgeSubsets S₂ m n ω₂ := by
  rw [rarelyVisitedEdgeSubsets_eq_choose, rarelyVisitedEdgeSubsets_eq_choose,
    rarelyVisitedEdgeCount_congr h]

/-- Prefix congruence for `posRarelyVisitedEdgeSubsets` up to time `n`. -/
theorem posRarelyVisitedEdgeSubsets_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (m : ℕ) :
    posRarelyVisitedEdgeSubsets S₁ m n ω₁ = posRarelyVisitedEdgeSubsets S₂ m n ω₂ := by
  rw [posRarelyVisitedEdgeSubsets_eq_choose, posRarelyVisitedEdgeSubsets_eq_choose,
    posRarelyVisitedEdgeCount_congr h]

/-- Prefix congruence for `negRarelyVisitedEdgeSubsets` up to time `n`. -/
theorem negRarelyVisitedEdgeSubsets_congr (h : ∀ k ≤ n, S₁ k ω₁ = S₂ k ω₂) (m : ℕ) :
    negRarelyVisitedEdgeSubsets S₁ m n ω₁ = negRarelyVisitedEdgeSubsets S₂ m n ω₂ := by
  rw [negRarelyVisitedEdgeSubsets_eq_choose, negRarelyVisitedEdgeSubsets_eq_choose,
    negRarelyVisitedEdgeCount_congr h]

end Congr

section Factorization

variable {Ω : Type*} (S : ℕ → Ω → ℤ)

/-- `siteLocalTime` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem siteLocalTime_eq_coordWalk (y : ℤ) (n : ℕ) (ω : Ω) :
    siteLocalTime S y n ω = siteLocalTime coordWalk y n (fun k ↦ S k ω) :=
  siteLocalTime_congr (fun _ _ ↦ rfl) y

/-- `rarelyVisitedSiteCount` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem rarelyVisitedSiteCount_eq_coordWalk (n : ℕ) (ω : Ω) :
    rarelyVisitedSiteCount S n ω = rarelyVisitedSiteCount coordWalk n (fun k ↦ S k ω) :=
  rarelyVisitedSiteCount_congr fun _ _ ↦ rfl

/-- `upcrossingCount` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem upcrossingCount_eq_coordWalk (y : ℤ) (n : ℕ) (ω : Ω) :
    upcrossingCount S y n ω = upcrossingCount coordWalk y n (fun k ↦ S k ω) :=
  upcrossingCount_congr (fun _ _ ↦ rfl) y

/-- `downcrossingCount` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem downcrossingCount_eq_coordWalk (y : ℤ) (n : ℕ) (ω : Ω) :
    downcrossingCount S y n ω = downcrossingCount coordWalk y n (fun k ↦ S k ω) :=
  downcrossingCount_congr (fun _ _ ↦ rfl) y

/-- `edgeLocalTime` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem edgeLocalTime_eq_coordWalk (y : ℤ) (n : ℕ) (ω : Ω) :
    edgeLocalTime S y n ω = edgeLocalTime coordWalk y n (fun k ↦ S k ω) :=
  edgeLocalTime_congr (fun _ _ ↦ rfl) y

/-- `rarelyVisitedEdgeCount` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem rarelyVisitedEdgeCount_eq_coordWalk (n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount S n ω = rarelyVisitedEdgeCount coordWalk n (fun k ↦ S k ω) :=
  rarelyVisitedEdgeCount_congr fun _ _ ↦ rfl

/-- `posRarelyVisitedEdgeCount` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem posRarelyVisitedEdgeCount_eq_coordWalk (n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeCount S n ω = posRarelyVisitedEdgeCount coordWalk n (fun k ↦ S k ω) :=
  posRarelyVisitedEdgeCount_congr fun _ _ ↦ rfl

/-- `negRarelyVisitedEdgeCount` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem negRarelyVisitedEdgeCount_eq_coordWalk (n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeCount S n ω = negRarelyVisitedEdgeCount coordWalk n (fun k ↦ S k ω) :=
  negRarelyVisitedEdgeCount_congr fun _ _ ↦ rfl

/-- `rarelyVisitedEdgeSubsets` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem rarelyVisitedEdgeSubsets_eq_coordWalk (k n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeSubsets S k n ω = rarelyVisitedEdgeSubsets coordWalk k n (fun m ↦ S m ω) :=
  rarelyVisitedEdgeSubsets_congr (fun _ _ ↦ rfl) k

/-- `posRarelyVisitedEdgeSubsets` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem posRarelyVisitedEdgeSubsets_eq_coordWalk (k n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeSubsets S k n ω =
      posRarelyVisitedEdgeSubsets coordWalk k n (fun m ↦ S m ω) :=
  posRarelyVisitedEdgeSubsets_congr (fun _ _ ↦ rfl) k

/-- `negRarelyVisitedEdgeSubsets` factors through `coordWalk` along `fun k ↦ S k ω`. -/
theorem negRarelyVisitedEdgeSubsets_eq_coordWalk (k n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeSubsets S k n ω =
      negRarelyVisitedEdgeSubsets coordWalk k n (fun m ↦ S m ω) :=
  negRarelyVisitedEdgeSubsets_congr (fun _ _ ↦ rfl) k

/-- `eventC1 S t` is the preimage of `eventC1 coordWalk t` under `fun ω k ↦ S k ω`. -/
theorem eventC1_eq_preimage_coordWalk (t : ℕ) :
    eventC1 S t = (fun ω k ↦ S k ω) ⁻¹' eventC1 coordWalk t := by rfl

/-- `eventC2Between S r t` is the preimage of `eventC2Between coordWalk r t` under
`fun ω k ↦ S k ω`. -/
theorem eventC2Between_eq_preimage_coordWalk (r t : ℕ) :
    eventC2Between S r t = (fun ω k ↦ S k ω) ⁻¹' eventC2Between coordWalk r t := by rfl

/-- `eventC2 S t` is the preimage of `eventC2 coordWalk t` under `fun ω k ↦ S k ω`. -/
theorem eventC2_eq_preimage_coordWalk (t : ℕ) :
    eventC2 S t = (fun ω k ↦ S k ω) ⁻¹' eventC2 coordWalk t := by rfl

/-- `eventD1 S t` is the preimage of `eventD1 coordWalk t` under `fun ω k ↦ S k ω`. -/
theorem eventD1_eq_preimage_coordWalk (t : ℕ) :
    eventD1 S t = (fun ω k ↦ S k ω) ⁻¹' eventD1 coordWalk t := by rfl

/-- `eventD2 S r t` is the preimage of `eventD2 coordWalk r t` under `fun ω k ↦ S k ω`. -/
theorem eventD2_eq_preimage_coordWalk (r t : ℕ) :
    eventD2 S r t = (fun ω k ↦ S k ω) ⁻¹' eventD2 coordWalk r t := by rfl

end Factorization

end CongruenceAndFactorization

/-! ### Symmetry and translation invariances -/

section SymmetryAndTranslation

variable {Ω : Type*} (S : ℕ → Ω → ℤ)

/-- Negating the walk reflects edge local times via `L(-S)(y, n) = L(S)(-y - 1, n)`. -/
theorem edgeLocalTime_neg (y : ℤ) (n : ℕ) (ω : Ω) :
    edgeLocalTime (fun k ω ↦ -S k ω) y n ω = edgeLocalTime S (-y - 1) n ω := by
  rw [edgeLocalTime_eq_card_range, edgeLocalTime_eq_card_range]
  exact congrArg card (filter_congr fun _ _ ↦ by omega)

/-- Negating the walk preserves the total number of rarely visited edges `α(n)`. -/
theorem rarelyVisitedEdgeCount_neg (n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount (fun k ω ↦ -S k ω) n ω = rarelyVisitedEdgeCount S n ω := by
  rw [rarelyVisitedEdgeCount_eq_card_sites, rarelyVisitedEdgeCount_eq_card_sites]
  refine card_bij (fun x _ ↦ -x - 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro x hx; rw [mem_rarelyVisitedEdgeSites, edgeLocalTime_neg] at hx
    exact (mem_rarelyVisitedEdgeSites S (-x - 1) n ω).mpr hx
  · intro y hy; rw [mem_rarelyVisitedEdgeSites] at hy
    refine ⟨-y - 1, (mem_rarelyVisitedEdgeSites _ _ n ω).mpr ?_, by ring⟩
    rw [edgeLocalTime_neg, show -(-y - 1) - 1 = y by ring]; exact hy

/-- Negating the walk swaps positive into negative rarely visited edge counts. -/
theorem posRarelyVisitedEdgeCount_neg (n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeCount (fun k ω ↦ -S k ω) n ω = negRarelyVisitedEdgeCount S n ω := by
  rw [posRarelyVisitedEdgeCount_def, negRarelyVisitedEdgeCount_def]
  refine card_bij (fun z _ ↦ -z) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
  · intro z hz; rcases (mem_posRarelyVisitedEdges _ z n ω).mp hz with ⟨hz0, hx⟩
    rw [edgeLocalTime_neg] at hx; exact (mem_negRarelyVisitedEdges S (-z) n ω).mpr ⟨by omega, hx⟩
  · intro w hw; rcases (mem_negRarelyVisitedEdges S w n ω).mp hw with ⟨hw0, hx⟩
    refine ⟨-w, (mem_posRarelyVisitedEdges _ (-w) n ω).mpr ⟨by omega, ?_⟩, neg_neg w⟩
    rwa [edgeLocalTime_neg, neg_neg]

/-- Negating the walk swaps negative into positive rarely visited edge counts. -/
theorem negRarelyVisitedEdgeCount_neg (n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeCount (fun k ω ↦ -S k ω) n ω = posRarelyVisitedEdgeCount S n ω := by
  have h := posRarelyVisitedEdgeCount_neg (fun k ω ↦ -S k ω) n ω
  rw [show (fun k ω ↦ - -S k ω) = S by ext k ω; simp] at h; exact h.symm

/-- Negating the walk swaps `posRarelyVisitedEdgeSubsets` into `negRarelyVisitedEdgeSubsets`. -/
theorem posRarelyVisitedEdgeSubsets_neg (k n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeSubsets (fun m ω ↦ -S m ω) k n ω =
      negRarelyVisitedEdgeSubsets S k n ω := by
  rw [posRarelyVisitedEdgeSubsets_eq_choose, negRarelyVisitedEdgeSubsets_eq_choose,
    posRarelyVisitedEdgeCount_neg]

/-- Translating the walk by `c : ℤ` shifts edge local times: `L(S + c)(y, n) = L(S)(y - c, n)`. -/
theorem edgeLocalTime_add_const (c y : ℤ) (n : ℕ) (ω : Ω) :
    edgeLocalTime (fun k ω ↦ S k ω + c) y n ω = edgeLocalTime S (y - c) n ω := by
  rw [edgeLocalTime_eq_card_range, edgeLocalTime_eq_card_range]
  exact congrArg card (filter_congr fun _ _ ↦ by omega)

/-- Translating the walk by `c : ℤ` preserves `rarelyVisitedEdgeCount`. -/
theorem rarelyVisitedEdgeCount_add_const (c : ℤ) (n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount (fun k ω ↦ S k ω + c) n ω = rarelyVisitedEdgeCount S n ω := by
  rw [rarelyVisitedEdgeCount_eq_card_sites, rarelyVisitedEdgeCount_eq_card_sites]
  refine card_bij (fun x _ ↦ x - c) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
  · intro x hx; rw [mem_rarelyVisitedEdgeSites, edgeLocalTime_add_const] at hx
    exact (mem_rarelyVisitedEdgeSites S (x - c) n ω).mpr hx
  · intro y hy; rw [mem_rarelyVisitedEdgeSites] at hy
    refine ⟨y + c, (mem_rarelyVisitedEdgeSites _ (y + c) n ω).mpr ?_, add_sub_cancel_right y c⟩
    rwa [edgeLocalTime_add_const, add_sub_cancel_right]

end SymmetryAndTranslation

/-! ### Measurability and integrability of finite-horizon observables and events -/

section MeasurabilityAndIntegrability

private def extendPrefix {n : ℕ} (w : Fin (n + 1) → ℤ) : ℕ → ℤ :=
  fun k ↦ if hk : k ≤ n then w ⟨k, Nat.lt_succ_of_le hk⟩ else 0

private lemma extendPrefix_apply_of_le {n k : ℕ} (hk : k ≤ n) (w : Fin (n + 1) → ℤ) :
    coordWalk k (extendPrefix w) = w ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [coordWalk_def, extendPrefix, hk]

private lemma prefix_congr_hyp {Ω : Type*} (S : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    ∀ k ≤ n, S k ω = coordWalk k (extendPrefix (fun i : Fin (n + 1) ↦ S (Fin.val i) ω)) :=
  fun _ hk ↦ (extendPrefix_apply_of_le hk (fun i : Fin (n + 1) ↦ S (Fin.val i) ω)).symm

private lemma measurable_of_prefix_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {S : ℕ → Ω → ℤ} (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ)
    {f : Ω → β} (g : (ℕ → ℤ) → β)
    (hfg : ∀ ω : Ω, f ω = g (extendPrefix (fun i : Fin (n + 1) ↦ S (Fin.val i) ω))) :
    Measurable f := by
  rw [show f = (fun w : Fin (n + 1) → ℤ ↦ g (extendPrefix w)) ∘
      fun ω (i : Fin (n + 1)) ↦ S (Fin.val i) ω from funext hfg]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ hS (Fin.val i))

private lemma measurableSet_of_prefix_iff {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ → Ω → ℤ} (hS : ∀ k : ℕ, Measurable (S k)) (t : ℕ)
    {E : Set Ω} (E₀ : Set (ℕ → ℤ))
    (hE : ∀ ω : Ω, ω ∈ E ↔ extendPrefix (fun i : Fin (t + 1) ↦ S (Fin.val i) ω) ∈ E₀) :
    MeasurableSet E := by
  rw [show E = (fun ω (i : Fin (t + 1)) ↦ S (Fin.val i) ω) ⁻¹' (extendPrefix ⁻¹' E₀)
      from Set.ext hE]
  exact (measurable_pi_iff.mpr fun i ↦ hS (Fin.val i)) MeasurableSet.of_discrete

private lemma integrable_natCast_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℕ} (hf : Measurable f) {B : ℕ} (hB : ∀ ω, f ω ≤ B) :
    Integrable (fun ω ↦ (f ω : ℝ)) P := by
  have hf' : Measurable (fun ω ↦ (f ω : ℝ)) :=
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp hf
  refine Integrable.of_bound hf'.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hB ω

section MeasurableObservables

variable {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}

/-- `walkIncrement S n` is measurable when all steps of `S` are measurable. -/
theorem measurable_walkIncrement (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Measurable (walkIncrement S n) := by
  cases n with | zero => exact hS 0 | succ n => exact (hS (n + 1)).sub (hS n)

/-- `siteLocalTime S y n` is measurable when all steps of `S` are measurable. -/
theorem measurable_siteLocalTime (hS : ∀ k : ℕ, Measurable (S k)) (y : ℤ) (n : ℕ) :
    Measurable (siteLocalTime S y n) :=
  measurable_of_prefix_eq hS n (siteLocalTime coordWalk y n) fun ω ↦
    siteLocalTime_congr (prefix_congr_hyp S n ω) y

/-- `rarelyVisitedSiteCount S n` is measurable when all steps of `S` are measurable. -/
theorem measurable_rarelyVisitedSiteCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Measurable (rarelyVisitedSiteCount S n) :=
  measurable_of_prefix_eq hS n (rarelyVisitedSiteCount coordWalk n) fun ω ↦
    rarelyVisitedSiteCount_congr (prefix_congr_hyp S n ω)

/-- `upcrossingCount S y n` is measurable when all steps of `S` are measurable. -/
theorem measurable_upcrossingCount (hS : ∀ k : ℕ, Measurable (S k)) (y : ℤ) (n : ℕ) :
    Measurable (upcrossingCount S y n) :=
  measurable_of_prefix_eq hS n (upcrossingCount coordWalk y n) fun ω ↦
    upcrossingCount_congr (prefix_congr_hyp S n ω) y

/-- `downcrossingCount S y n` is measurable when all steps of `S` are measurable. -/
theorem measurable_downcrossingCount (hS : ∀ k : ℕ, Measurable (S k)) (y : ℤ) (n : ℕ) :
    Measurable (downcrossingCount S y n) :=
  measurable_of_prefix_eq hS n (downcrossingCount coordWalk y n) fun ω ↦
    downcrossingCount_congr (prefix_congr_hyp S n ω) y

/-- `edgeLocalTime S y n` is measurable when all steps of `S` are measurable. -/
theorem measurable_edgeLocalTime (hS : ∀ k : ℕ, Measurable (S k)) (y : ℤ) (n : ℕ) :
    Measurable (edgeLocalTime S y n) :=
  measurable_of_prefix_eq hS n (edgeLocalTime coordWalk y n) fun ω ↦
    edgeLocalTime_congr (prefix_congr_hyp S n ω) y

/-- `rarelyVisitedEdgeCount S n` is measurable when all steps of `S` are measurable. -/
theorem measurable_rarelyVisitedEdgeCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Measurable (rarelyVisitedEdgeCount S n) :=
  measurable_of_prefix_eq hS n (rarelyVisitedEdgeCount coordWalk n) fun ω ↦
    rarelyVisitedEdgeCount_congr (prefix_congr_hyp S n ω)

/-- `posRarelyVisitedEdgeCount S n` is measurable when all steps of `S` are measurable. -/
theorem measurable_posRarelyVisitedEdgeCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Measurable (posRarelyVisitedEdgeCount S n) :=
  measurable_of_prefix_eq hS n (posRarelyVisitedEdgeCount coordWalk n) fun ω ↦
    posRarelyVisitedEdgeCount_congr (prefix_congr_hyp S n ω)

/-- `negRarelyVisitedEdgeCount S n` is measurable when all steps of `S` are measurable. -/
theorem measurable_negRarelyVisitedEdgeCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Measurable (negRarelyVisitedEdgeCount S n) :=
  measurable_of_prefix_eq hS n (negRarelyVisitedEdgeCount coordWalk n) fun ω ↦
    negRarelyVisitedEdgeCount_congr (prefix_congr_hyp S n ω)

/-- `rarelyVisitedEdgeSubsets S k n` is measurable when all steps of `S` are measurable. -/
theorem measurable_rarelyVisitedEdgeSubsets (hS : ∀ m : ℕ, Measurable (S m)) (k n : ℕ) :
    Measurable (rarelyVisitedEdgeSubsets S k n) :=
  measurable_of_prefix_eq hS n (rarelyVisitedEdgeSubsets coordWalk k n) fun ω ↦
    rarelyVisitedEdgeSubsets_congr (prefix_congr_hyp S n ω) k

/-- `posRarelyVisitedEdgeSubsets S k n` is measurable when all steps of `S` are measurable. -/
theorem measurable_posRarelyVisitedEdgeSubsets (hS : ∀ m : ℕ, Measurable (S m)) (k n : ℕ) :
    Measurable (posRarelyVisitedEdgeSubsets S k n) :=
  measurable_of_prefix_eq hS n (posRarelyVisitedEdgeSubsets coordWalk k n) fun ω ↦
    posRarelyVisitedEdgeSubsets_congr (prefix_congr_hyp S n ω) k

/-- `negRarelyVisitedEdgeSubsets S k n` is measurable when all steps of `S` are measurable. -/
theorem measurable_negRarelyVisitedEdgeSubsets (hS : ∀ m : ℕ, Measurable (S m)) (k n : ℕ) :
    Measurable (negRarelyVisitedEdgeSubsets S k n) :=
  measurable_of_prefix_eq hS n (negRarelyVisitedEdgeSubsets coordWalk k n) fun ω ↦
    negRarelyVisitedEdgeSubsets_congr (prefix_congr_hyp S n ω) k

/-- `eventC1 S t` is a measurable event when all steps of `S` are measurable. -/
theorem measurableSet_eventC1 (hS : ∀ k : ℕ, Measurable (S k)) (t : ℕ) :
    MeasurableSet (eventC1 S t) :=
  measurableSet_of_prefix_iff hS t (eventC1 coordWalk t) fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ by
      rw [extendPrefix_apply_of_le (Nat.le_of_lt hlt), extendPrefix_apply_of_le le_rfl]

/-- `eventC2Between S r t` is a measurable event when all steps of `S` are measurable. -/
theorem measurableSet_eventC2Between (hS : ∀ k : ℕ, Measurable (S k)) (r t : ℕ) :
    MeasurableSet (eventC2Between S r t) :=
  measurableSet_of_prefix_iff hS t (eventC2Between coordWalk r t) fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun hrl ↦ imp_congr_right fun hlt ↦ by
      rw [extendPrefix_apply_of_le ((Nat.le_of_lt hrl).trans hlt),
        extendPrefix_apply_of_le hlt, extendPrefix_apply_of_le le_rfl]

/-- `eventC2 S t` is a measurable event when all steps of `S` are measurable. -/
theorem measurableSet_eventC2 (hS : ∀ k : ℕ, Measurable (S k)) (t : ℕ) :
    MeasurableSet (eventC2 S t) :=
  measurableSet_of_prefix_iff hS t (eventC2 coordWalk t) fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ by
      rw [extendPrefix_apply_of_le hlt, extendPrefix_apply_of_le le_rfl]

/-- `eventD1 S t` is a measurable event when all steps of `S` are measurable. -/
theorem measurableSet_eventD1 (hS : ∀ k : ℕ, Measurable (S k)) (t : ℕ) :
    MeasurableSet (eventD1 S t) :=
  measurableSet_of_prefix_iff hS t (eventD1 coordWalk t) fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun hlt ↦ by
      rw [extendPrefix_apply_of_le hlt, extendPrefix_apply_of_le le_rfl]

/-- `eventD2 S r t` is a measurable event when all steps of `S` are measurable. -/
theorem measurableSet_eventD2 (hS : ∀ k : ℕ, Measurable (S k)) (r t : ℕ) :
    MeasurableSet (eventD2 S r t) :=
  measurableSet_of_prefix_iff hS t (eventD2 coordWalk r t) fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun hrl ↦ imp_congr_right fun hlt ↦ by
      rw [extendPrefix_apply_of_le ((Nat.le_of_lt hrl).trans hlt), extendPrefix_apply_of_le hlt]

end MeasurableObservables

section IntegrableObservables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Ω → ℤ}

/-- `(siteLocalTime S y n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_siteLocalTime (hS : ∀ k : ℕ, Measurable (S k)) (y : ℤ) (n : ℕ) :
    Integrable (fun ω ↦ (siteLocalTime S y n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_siteLocalTime hS y n) (siteLocalTime_le_succ S y n)

/-- `(rarelyVisitedSiteCount S n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_rarelyVisitedSiteCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Integrable (fun ω ↦ (rarelyVisitedSiteCount S n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_rarelyVisitedSiteCount hS n)
    (rarelyVisitedSiteCount_le_succ S n)

/-- `(edgeLocalTime S y n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_edgeLocalTime (hS : ∀ k : ℕ, Measurable (S k)) (y : ℤ) (n : ℕ) :
    Integrable (fun ω ↦ (edgeLocalTime S y n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_edgeLocalTime hS y n) (edgeLocalTime_le S y n)

/-- `(rarelyVisitedEdgeCount S n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_rarelyVisitedEdgeCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Integrable (fun ω ↦ (rarelyVisitedEdgeCount S n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_rarelyVisitedEdgeCount hS n) (rarelyVisitedEdgeCount_le S n)

/-- `(posRarelyVisitedEdgeCount S n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_posRarelyVisitedEdgeCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Integrable (fun ω ↦ (posRarelyVisitedEdgeCount S n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_posRarelyVisitedEdgeCount hS n)
    (posRarelyVisitedEdgeCount_le S n)

/-- `(negRarelyVisitedEdgeCount S n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_negRarelyVisitedEdgeCount (hS : ∀ k : ℕ, Measurable (S k)) (n : ℕ) :
    Integrable (fun ω ↦ (negRarelyVisitedEdgeCount S n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_negRarelyVisitedEdgeCount hS n)
    (negRarelyVisitedEdgeCount_le S n)

/-- `(rarelyVisitedEdgeSubsets S k n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_rarelyVisitedEdgeSubsets (hS : ∀ m : ℕ, Measurable (S m)) (k n : ℕ) :
    Integrable (fun ω ↦ (rarelyVisitedEdgeSubsets S k n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_rarelyVisitedEdgeSubsets hS k n) fun ω ↦ by
    rw [rarelyVisitedEdgeSubsets_eq_choose]
    exact Nat.choose_le_choose k (rarelyVisitedEdgeCount_le S n ω)

/-- `(posRarelyVisitedEdgeSubsets S k n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_posRarelyVisitedEdgeSubsets (hS : ∀ m : ℕ, Measurable (S m)) (k n : ℕ) :
    Integrable (fun ω ↦ (posRarelyVisitedEdgeSubsets S k n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_posRarelyVisitedEdgeSubsets hS k n) fun ω ↦ by
    rw [posRarelyVisitedEdgeSubsets_eq_choose]
    exact Nat.choose_le_choose k (posRarelyVisitedEdgeCount_le S n ω)

/-- `(negRarelyVisitedEdgeSubsets S k n · : ℝ)` is integrable on any finite measure space. -/
theorem integrable_negRarelyVisitedEdgeSubsets (hS : ∀ m : ℕ, Measurable (S m)) (k n : ℕ) :
    Integrable (fun ω ↦ (negRarelyVisitedEdgeSubsets S k n ω : ℝ)) P :=
  integrable_natCast_of_le (measurable_negRarelyVisitedEdgeSubsets hS k n) fun ω ↦ by
    rw [negRarelyVisitedEdgeSubsets_eq_choose]
    exact Nat.choose_le_choose k (negRarelyVisitedEdgeCount_le S n ω)

end IntegrableObservables

end MeasurabilityAndIntegrability

/-! ### Path-law equality and pushforward transfer across random walk realizations -/

section LawTransfer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {S : ℕ → Ω → ℤ} {S' : ℕ → Ω' → ℤ}

/-- The pushforward law of `ω ↦ (fun n ↦ S n ω)` under `P` equals
`markovChainLaw (Measure.dirac x) (integerWalk fairProb)`. -/
theorem map_path_eq_markovChainLaw {x : ℤ} [IsSimpleSymmRandomWalkAt P S x] :
    P.map (fun ω n ↦ S n ω) = markovChainLaw (Measure.dirac x) (integerWalk fairProb) :=
  (hasLaw_markovChainLaw (P := P) (S := S) (x := x)).map_eq

/-- Any two simple symmetric random walks started at `x` induce identical path laws on `ℕ → ℤ`. -/
theorem map_path_eq_of_isSimpleSymmRandomWalkAt {x : ℤ}
    [IsSimpleSymmRandomWalkAt P S x] [IsSimpleSymmRandomWalkAt P' S' x] :
    P.map (fun ω n ↦ S n ω) = P'.map (fun ω' n ↦ S' n ω') :=
  (map_path_eq_markovChainLaw (P := P) (S := S) (x := x)).trans
    (map_path_eq_markovChainLaw (P := P') (S := S') (x := x)).symm

/-- Pushforward `ℝ≥0∞`-measure identity against `markovChainLaw` for measurable `A : Set (ℕ → ℤ)`.
-/
theorem measure_preimage_path_eq_markovChainLaw {x : ℤ} [IsSimpleSymmRandomWalkAt P S x]
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
    P ((fun ω n ↦ S n ω) ⁻¹' A) = markovChainLaw (Measure.dirac x) (integerWalk fairProb) A := by
  have hΦ : Measurable (fun ω n ↦ S n ω) :=
    measurable_pi_iff.mpr (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := x))
  rw [← Measure.map_apply hΦ hA, map_path_eq_markovChainLaw (P := P) (S := S) (x := x)]

/-- Any two realizations of `IsSimpleSymmRandomWalkAt · · x` assign identical `ℝ≥0∞`-measure to the
preimage of any measurable path event `A : Set (ℕ → ℤ)`. -/
theorem measure_preimage_path_eq {x : ℤ}
    [IsSimpleSymmRandomWalkAt P S x] [IsSimpleSymmRandomWalkAt P' S' x]
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
    P ((fun ω n ↦ S n ω) ⁻¹' A) = P' ((fun ω' n ↦ S' n ω') ⁻¹' A) :=
  (measure_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := x) hA).trans
    (measure_preimage_path_eq_markovChainLaw (P := P') (S := S') (x := x) hA).symm

/-- Real-valued probability identity against `markovChainLaw` for measurable `A : Set (ℕ → ℤ)`. -/
theorem measureReal_preimage_path_eq_markovChainLaw {x : ℤ} [IsSimpleSymmRandomWalkAt P S x]
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
    P.real ((fun ω n ↦ S n ω) ⁻¹' A) =
      (markovChainLaw (Measure.dirac x) (integerWalk fairProb)).real A := by
  simp only [measureReal_def, measure_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := x) hA]

/-- Any two realizations of `IsSimpleSymmRandomWalkAt · · x` assign identical real probability to
the preimage of any measurable path event `A : Set (ℕ → ℤ)`. -/
theorem measureReal_preimage_path_eq {x : ℤ}
    [IsSimpleSymmRandomWalkAt P S x] [IsSimpleSymmRandomWalkAt P' S' x]
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
    P.real ((fun ω n ↦ S n ω) ⁻¹' A) = P'.real ((fun ω' n ↦ S' n ω') ⁻¹' A) :=
  (measureReal_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := x) hA).trans
    (measureReal_preimage_path_eq_markovChainLaw (P := P') (S := S') (x := x) hA).symm

/-- Expectation transfer against `markovChainLaw` for any path functional `g : (ℕ → ℤ) → ℝ`
integrable under `markovChainLaw (Measure.dirac x) (integerWalk fairProb)`. -/
theorem integral_path_eq_markovChainLaw {x : ℤ} [IsSimpleSymmRandomWalkAt P S x]
    {g : (ℕ → ℤ) → ℝ}
    (hg : Integrable g (markovChainLaw (Measure.dirac x) (integerWalk fairProb))) :
    ∫ ω, g (fun n ↦ S n ω) ∂P =
      ∫ w, g w ∂markovChainLaw (Measure.dirac x) (integerWalk fairProb) :=
  (hasLaw_markovChainLaw (P := P) (S := S) (x := x)).integral_comp hg.aestronglyMeasurable

/-- Any two realizations of `IsSimpleSymmRandomWalkAt · · x` have identical expectation on any path
functional `g : (ℕ → ℤ) → ℝ` integrable under `markovChainLaw`. -/
theorem integral_path_eq {x : ℤ}
    [IsSimpleSymmRandomWalkAt P S x] [IsSimpleSymmRandomWalkAt P' S' x]
    {g : (ℕ → ℤ) → ℝ}
    (hg : Integrable g (markovChainLaw (Measure.dirac x) (integerWalk fairProb))) :
    ∫ ω, g (fun n ↦ S n ω) ∂P = ∫ ω', g (fun n ↦ S' n ω') ∂P' :=
  (integral_path_eq_markovChainLaw (P := P) (S := S) (x := x) hg).trans
    (integral_path_eq_markovChainLaw (P := P') (S := S') (x := x) hg).symm

/-- Any two simple symmetric random walks started at `x` have the same expected `α(n)`. -/
theorem integral_rarelyVisitedEdgeCount_eq {x : ℤ}
    [IsSimpleSymmRandomWalkAt P S x] [IsSimpleSymmRandomWalkAt P' S' x] (n : ℕ) :
    ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P =
      ∫ ω', (rarelyVisitedEdgeCount S' n ω' : ℝ) ∂P' := by
  have heq := integral_path_eq (P := P) (P' := P') (S := S) (S' := S') (x := x)
    (integrable_rarelyVisitedEdgeCount measurable_coordWalk n)
  simp_rw [← rarelyVisitedEdgeCount_eq_coordWalk] at heq; exact heq

/-- Any two simple symmetric random walks started at `x` have the same expected `α_k(n)`. -/
theorem integral_rarelyVisitedEdgeSubsets_eq {x : ℤ}
    [IsSimpleSymmRandomWalkAt P S x] [IsSimpleSymmRandomWalkAt P' S' x] (k n : ℕ) :
    ∫ ω, (rarelyVisitedEdgeSubsets S k n ω : ℝ) ∂P =
      ∫ ω', (rarelyVisitedEdgeSubsets S' k n ω' : ℝ) ∂P' := by
  have heq := integral_path_eq (P := P) (P' := P') (S := S) (S' := S') (x := x)
    (integrable_rarelyVisitedEdgeSubsets measurable_coordWalk k n)
  simp_rw [← rarelyVisitedEdgeSubsets_eq_coordWalk] at heq; exact heq

/-- By sign symmetry of a simple symmetric random walk started at `0`, `𝔼[α⁻_k(n)] = 𝔼[α⁺_k(n)]`. -/
theorem integral_negRarelyVisitedEdgeSubsets_eq_pos [IsSimpleSymmRandomWalk P S] (k n : ℕ) :
    ∫ ω, (negRarelyVisitedEdgeSubsets S k n ω : ℝ) ∂P =
      ∫ ω, (posRarelyVisitedEdgeSubsets S k n ω : ℝ) ∂P := by
  let _ : IsSimpleSymmRandomWalk P (fun m ω ↦ -S m ω) := IsSimpleSymmRandomWalk.neg
  have heq := integral_path_eq (P := P) (P' := P) (S := fun m ω ↦ -S m ω) (S' := S) (x := 0)
    (integrable_posRarelyVisitedEdgeSubsets measurable_coordWalk k n)
  have hL : (fun ω ↦ (negRarelyVisitedEdgeSubsets S k n ω : ℝ)) =
      fun ω ↦ (posRarelyVisitedEdgeSubsets coordWalk k n (fun m ↦ -S m ω) : ℝ) :=
    funext fun ω ↦ by
      rw [← posRarelyVisitedEdgeSubsets_neg,
        posRarelyVisitedEdgeSubsets_eq_coordWalk (fun m ω ↦ -S m ω)]
  have hR : (fun ω ↦ (posRarelyVisitedEdgeSubsets S k n ω : ℝ)) =
      fun ω ↦ (posRarelyVisitedEdgeSubsets coordWalk k n (fun m ↦ S m ω) : ℝ) :=
    funext fun ω ↦ by rw [posRarelyVisitedEdgeSubsets_eq_coordWalk]
  rw [hL, hR]; exact heq

end LawTransfer

end Papers.arxiv_2310_16657
