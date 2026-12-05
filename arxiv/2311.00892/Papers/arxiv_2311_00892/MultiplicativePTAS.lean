module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.AdditivePTAS
public import Papers.arxiv_2311_00892.LayersAndBlocks
public import Papers.arxiv_2311_00892.VotingCore
public import Papers.arxiv_2311_00892.VotingLemma
public import Papers.arxiv_2311_00892.PTASParams
public import Papers.arxiv_2311_00892.PTASPhase2
public import Papers.arxiv_2311_00892.Hyperblocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative PTAS for $\ell_0$-Low Rank Approximation (`main.tex` §4.3–4.4, Theorem `thm:main`)

Completes Phases 3 and 4 of the multiplicative PTAS (`main.tex:1126–1282`) and proves Theorem
`thm:main` (`main.tex:209–214`):

1. **Phase 3 (`exists_phase3_alphabet_solution`)**: solves each pairwise-disjoint half-clean
   hyperblock via Proposition `prop:maxptas-blackbox` (`exists_restricted_alphabet_family`) under
   the Phase-2 linear projection constraints, preserving inner products exactly on clean hyperblocks
   and bounding dirty blocks and half-clean additive slack by `(1 + ε₀) * OPT`.
2. **Phase 4 (`exists_phase4_voted_solution`)**: constructs a fresh `LayerDecomposition` on the
   bounded-alphabet Phase-3 column vectors and runs Lemma `lem:min` globally to produce row-wise
   voting minimizers achieving `(1 + ε₀)^2 * OPT ≤ (1 + ε) * OPT`.
3. **Theorem `thm:main`**: packages the full 4-phase pipeline for arbitrary matrices, ranks, and
   `ε > 0` (`exists_multiplicative_l0_approx_voting` and `exists_multiplicative_l0_approx`).

## Main definitions

* `ptasAlphabetBound`, `ptasSampleBound`: `(k, ε)`-only bounds on Phase-3 alphabet sizes and
  Phase-4 per-layer voting sample counts.

## Main results

* `exists_phase3_alphabet_solution`: Phase 3 bounded-alphabet reduction (`main.tex:1126–1226`).
* `exists_phase4_voted_solution`: Phase 4 global voting (`main.tex:1255–1282`).
* `exists_multiplicative_l0_approx_voting`: full structural Theorem `thm:main` (`main.tex:209–214`).
* `exists_multiplicative_l0_approx`: headline `(1 + ε)`-approximation statement for all `nR, nC, k`.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

private theorem dotProduct_ofLp_eq_inner {k : ℕ}
    (u w : EuclideanSpace ℝ (Fin k)) :
    dotProduct u.ofLp w.ofLp = ⟪u, w⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]

/-! ### Phase 3: Alphabet reduction on half-clean hyperblocks (`main.tex:1126–1226`) -/

/-- **Phase 3 (`main.tex:1126–1226`)**: given a positive-cost optimal pair `(uStar, wStar)` with
layer decompositions `L_R, L_C`, combining Phase 2 voting with Proposition `prop:maxptas-blackbox`
(`exists_restricted_alphabet_family`) on each disjoint half-clean hyperblock yields vectors
`(u₃, w₃)` drawn from `(k, ε)`-bounded alphabets `(alphR, alphC)` of size at most
`alphabetSizeBound P.ε₂ k` achieving `l0Error A u₃ w₃ ≤ (1 + P.ε₀) * OPT`. -/
theorem exists_phase3_alphabet_solution {nR nC k ℓR ℓC : ℕ} {ε : ℝ}
    {P : PTASParams} (hP : P.Valid k ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    (uStar : Fin nR → EuclideanSpace ℝ (Fin k)) (wStar : Fin nC → EuclideanSpace ℝ (Fin k))
    (L_R : LayerDecomposition uStar P.δ₀ ℓR) (L_C : LayerDecomposition wStar P.δ₀ ℓC)
    (hℓR : ℓR ≤ k + 1) (hℓC : ℓC ≤ k + 1)
    (hoptPos : 0 < l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp)) :
    ∃ (alphR : Fin nR → Finset (Fin k → ℝ)) (alphC : Fin nC → Finset (Fin k → ℝ))
      (u₃ : Fin nR → EuclideanSpace ℝ (Fin k)) (w₃ : Fin nC → EuclideanSpace ℝ (Fin k)),
      (∀ p, (alphR p).card ≤ alphabetSizeBound P.ε₂ k) ∧
      (∀ q, (alphC q).card ≤ alphabetSizeBound P.ε₂ k) ∧
      (∀ p, (u₃ p).ofLp ∈ alphR p) ∧
      (∀ q, (w₃ q).ofLp ∈ alphC q) ∧
      (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
        (1 + P.ε₀) * (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) : ℝ) := by
  classical
  let opt : ℝ := (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) : ℝ)
  have hoptR : 0 < opt := Nat.cast_pos.2 hoptPos
  let szR : Fin ℓR → ℕ := fun i => (L_R.layer i).card
  let szC : Fin ℓC → ℕ := fun j => (L_C.layer j).card
  let mR : Fin ℓR → ℕ := mRow szR szC opt P.ε₁ P.δ₂
  let mC : Fin ℓC → ℕ := mCol szR szC opt P.ε₁ P.δ₂
  have hantiR : Antitone szR := (L_R.toLayerSystem hP.decay).antitone_card
  have hantiC : Antitone szC := (L_C.toLayerSystem hP.decay).antitone_card
  have hposR : ∀ i, 0 < szR i := fun i => Finset.card_pos.2 (L_R.nonempty i)
  have hposC : ∀ j, 0 < szC j := fun j => Finset.card_pos.2 (L_C.nonempty j)
  -- Phase 2 gives `(u₁, w₂)` with error `≤ (1 + ε₀ / 3) * opt`.
  obtain ⟨u₁, w₂, _uVote, _wVote, hu₁Mem, hw₂Mem, _hu₁Proj, _hw₂Proj, hP2Err, _, _⟩ :=
    exists_phase2_voted_solution hP A uStar wStar L_R L_C hℓR hℓC
  -- Unique layer lookup for rows and columns.
  have hRowMem : ∀ p : Fin nR, ∃ i : Fin ℓR, p ∈ L_R.layer i := fun p => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (L_R.cover.symm ▸ Finset.mem_univ p)
    exact ⟨i, hi⟩
  have hColMem : ∀ q : Fin nC, ∃ j : Fin ℓC, q ∈ L_C.layer j := fun q => by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (L_C.cover.symm ▸ Finset.mem_univ q)
    exact ⟨j, hj⟩
  let rowLayer (p : Fin nR) : Fin ℓR := Classical.choose (hRowMem p)
  let colLayer (q : Fin nC) : Fin ℓC := Classical.choose (hColMem q)
  have hRowLayer_mem : ∀ p, p ∈ L_R.layer (rowLayer p) := fun p => Classical.choose_spec (hRowMem p)
  have hColLayer_mem : ∀ q, q ∈ L_C.layer (colLayer q) := fun q => Classical.choose_spec (hColMem q)
  have hRowLayer_eq : ∀ {i p}, p ∈ L_R.layer i → rowLayer p = i := fun {i p} hp => by
    by_contra hne; exact Finset.disjoint_left.1 (L_R.disjoint hne) (hRowLayer_mem p) hp
  have hColLayer_eq : ∀ {j q}, q ∈ L_C.layer j → colLayer q = j := fun {j q} hq => by
    by_contra hne; exact Finset.disjoint_left.1 (L_C.disjoint hne) (hColLayer_mem q) hq
  -- Half-clean hyperblock components, indexed by row hyperblock representatives `r : Fin ℓR`
  -- that contain at least one half-clean superblock.
  let IsHCComp (r : Fin ℓR) : Prop :=
    hyperRepRow szR szC opt P.ε₁ P.δ₂ r = r ∧
    ∃ i' j', SameRowHyper szR szC opt P.ε₁ P.δ₂ r i' ∧
      classifySuperblock szR szC opt P.ε₁ P.δ₂ i' j' = .halfClean
  let HCComps : Finset (Fin ℓR) := Finset.univ.filter IsHCComp
  let HRof (r : Fin ℓR) : Finset (Fin ℓR) :=
    Finset.univ.filter fun i => SameRowHyper szR szC opt P.ε₁ P.δ₂ r i
  let HCof (r : Fin ℓR) : Finset (Fin ℓC) :=
    Finset.univ.filter fun j => ∃ i' j', SameRowHyper szR szC opt P.ε₁ P.δ₂ r i' ∧
      SameColHyper szR szC opt P.ε₁ P.δ₂ j j' ∧
      classifySuperblock szR szC opt P.ε₁ P.δ₂ i' j' = .halfClean
  -- Key component properties: `HRof r` and `HCof r` are pairwise disjoint across distinct `r`,
  -- and any half-clean block `(i, j)` lies in `(HRof r) × (HCof r)` for `r = hyperRepRow i`.
  have hHRDisj : ∀ r₁ ∈ HCComps, ∀ r₂ ∈ HCComps, r₁ ≠ r₂ → Disjoint (HRof r₁) (HRof r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.1 hi1).2
    have h2 := (Finset.mem_filter.1 hi2).2
    have hsame := sameRowHyper_trans h1 (sameRowHyper_symm h2)
    have hrepEq := hyperRepRow_eq_iff.2 hsame
    rw [(Finset.mem_filter.1 hr₁).2.1, (Finset.mem_filter.1 hr₂).2.1] at hrepEq
    exact hne hrepEq
  have hHCCompReach : ∀ {r i₁ j₁ i₂ j₂},
      SameRowHyper szR szC opt P.ε₁ P.δ₂ r i₁ →
      classifySuperblock szR szC opt P.ε₁ P.δ₂ i₁ j₁ = .halfClean →
      SameRowHyper szR szC opt P.ε₁ P.δ₂ r i₂ →
      classifySuperblock szR szC opt P.ε₁ P.δ₂ i₂ j₂ = .halfClean →
      HalfCleanReach szR szC opt P.ε₁ P.δ₂ (i₁, j₁) (i₂, j₂) := by
    intro r i₁ j₁ i₂ j₂ h1 hc1 h2 hc2
    have hsame := sameRowHyper_trans (sameRowHyper_symm h1) h2
    rcases sameRowHyper_iff.1 hsame with hs | ⟨a, b, hr⟩
    · exact halfCleanReach_iff.2 (Relation.ReflTransGen.single
        (halfCleanAdj_iff.2 ⟨hc1, hc2, Or.inl hs⟩))
    · by_cases heq : (i₁, a) = (i₂, b)
      · have hi : i₁ = i₂ := (Prod.mk.inj heq).1
        exact halfCleanReach_iff.2 (Relation.ReflTransGen.single
          (halfCleanAdj_iff.2 ⟨hc1, hc2, Or.inl (hi ▸ SameSuperlayer.refl i₁)⟩))
      · obtain ⟨haHC, hbHC⟩ := halfCleanReach_endpoints hr heq
        have hstep1 : HalfCleanAdj szR szC opt P.ε₁ P.δ₂ (i₁, j₁) (i₁, a) :=
          halfCleanAdj_iff.2 ⟨hc1, haHC, Or.inl (SameSuperlayer.refl i₁)⟩
        have hstep2 : HalfCleanAdj szR szC opt P.ε₁ P.δ₂ (i₂, b) (i₂, j₂) :=
          halfCleanAdj_iff.2 ⟨hbHC, hc2, Or.inl (SameSuperlayer.refl i₂)⟩
        exact halfCleanReach_iff.2 (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.head hstep1 (halfCleanReach_iff.1 hr)) hstep2)
  have hHCDisj : ∀ r₁ ∈ HCComps, ∀ r₂ ∈ HCComps, r₁ ≠ r₂ → Disjoint (HCof r₁) (HCof r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨i₁, j₁, hr1i, hj1c, hhc1⟩ := (Finset.mem_filter.1 hj1).2
    obtain ⟨i₂, j₂, hr2i, hj2c, hhc2⟩ := (Finset.mem_filter.1 hj2).2
    have hColEq : SameColHyper szR szC opt P.ε₁ P.δ₂ j₁ j₂ :=
      sameColHyper_trans (sameColHyper_symm hj1c) hj2c
    have hReach12 : HalfCleanReach szR szC opt P.ε₁ P.δ₂ (i₁, j₁) (i₂, j₂) := by
      rcases sameColHyper_iff.1 hColEq with hs | ⟨a, b, hr⟩
      · exact halfCleanReach_iff.2 (Relation.ReflTransGen.single
          (halfCleanAdj_iff.2 ⟨hhc1, hhc2, Or.inr hs⟩))
      · by_cases heq : (a, j₁) = (b, j₂)
        · have hjEq : j₁ = j₂ := (Prod.mk.inj heq).2
          exact halfCleanReach_iff.2 (Relation.ReflTransGen.single
            (halfCleanAdj_iff.2 ⟨hhc1, hhc2, Or.inr (hjEq ▸ SameSuperlayer.refl j₁)⟩))
        · obtain ⟨haHC, hbHC⟩ := halfCleanReach_endpoints hr heq
          have hstep1 : HalfCleanAdj szR szC opt P.ε₁ P.δ₂ (i₁, j₁) (a, j₁) :=
            halfCleanAdj_iff.2 ⟨hhc1, haHC, Or.inr (SameSuperlayer.refl j₁)⟩
          have hstep2 : HalfCleanAdj szR szC opt P.ε₁ P.δ₂ (b, j₂) (i₂, j₂) :=
            halfCleanAdj_iff.2 ⟨hbHC, hhc2, Or.inr (SameSuperlayer.refl j₂)⟩
          exact halfCleanReach_iff.2 (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.head hstep1 (halfCleanReach_iff.1 hr)) hstep2)
    have hRowEq : SameRowHyper szR szC opt P.ε₁ P.δ₂ r₁ r₂ :=
      sameRowHyper_trans hr1i (sameRowHyper_trans
        (sameRowHyper_iff.2 (Or.inr ⟨j₁, j₂, hReach12⟩)) (sameRowHyper_symm hr2i))
    have hrepEq := hyperRepRow_eq_iff.2 hRowEq
    rw [(Finset.mem_filter.1 hr₁).2.1, (Finset.mem_filter.1 hr₂).2.1] at hrepEq
    exact hne hrepEq
  have hHCofSameCol : ∀ r ∈ HCComps, ∀ j₁ ∈ HCof r, ∀ j₂ ∈ HCof r,
      SameColHyper szR szC opt P.ε₁ P.δ₂ j₁ j₂ := by
    intro r _ j₁ hj₁ j₂ hj₂
    obtain ⟨i₁, c₁, hr1, hc1, hhc1⟩ := (Finset.mem_filter.1 hj₁).2
    obtain ⟨i₂, c₂, hr2, hc2, hhc2⟩ := (Finset.mem_filter.1 hj₂).2
    have hreach := hHCCompReach hr1 hhc1 hr2 hhc2
    exact sameColHyper_trans hc1 (sameColHyper_trans
      (sameColHyper_iff.2 (Or.inr ⟨i₁, i₂, hreach⟩)) (sameColHyper_symm hc2))
  -- Size bound `|SRof r| * |SCof r| ≤ (k+1)^2 * opt / halfCleanSizeFactor (k+1) (k+1) ε₁ δ₂`.
  let SRof (r : Fin ℓR) : Finset (Fin nR) := (HRof r).biUnion L_R.layer
  let SCof (r : Fin ℓC → Finset (Fin nC)) (HC : Finset (Fin ℓC)) : Finset (Fin nC) := HC.biUnion r
  have hCompArea : ∀ r ∈ HCComps,
      ((SRof r).card : ℝ) * (((HCof r).biUnion L_C.layer).card : ℝ) ≤
        ((k : ℝ) + 1) ^ 2 * opt / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ := by
    intro r hr
    obtain ⟨_, i₀, j₀, hri₀, hhc₀⟩ := (Finset.mem_filter.1 hr).2
    have hHR : ∀ i ∈ HRof r, ∃ j, HalfCleanReach szR szC opt P.ε₁ P.δ₂ (i₀, j₀) (i, j) := by
      intro i hi
      have hsame := sameRowHyper_trans (sameRowHyper_symm hri₀) (Finset.mem_filter.1 hi).2
      rcases sameRowHyper_iff.1 hsame with hs | ⟨a, b, hreach⟩
      · have hhcI : classifySuperblock szR szC opt P.ε₁ P.δ₂ i j₀ = .halfClean := by
          rw [classifySuperblock_congr hs.symm (SameSuperlayer.refl j₀)]; exact hhc₀
        exact ⟨j₀, halfCleanReach_iff.2 (Relation.ReflTransGen.single
          (halfCleanAdj_iff.2 ⟨hhc₀, hhcI, Or.inl hs⟩))⟩
      · by_cases heq : (i₀, a) = (i, b)
        · have hiEq : i₀ = i := (Prod.mk.inj heq).1
          exact ⟨j₀, hiEq ▸ halfCleanReach_iff.2 Relation.ReflTransGen.refl⟩
        · obtain ⟨haHC, _⟩ := halfCleanReach_endpoints hreach heq
          have hstep : HalfCleanAdj szR szC opt P.ε₁ P.δ₂ (i₀, j₀) (i₀, a) :=
            halfCleanAdj_iff.2 ⟨hhc₀, haHC, Or.inl (SameSuperlayer.refl i₀)⟩
          exact ⟨b, halfCleanReach_iff.2 (Relation.ReflTransGen.head hstep
            (halfCleanReach_iff.1 hreach))⟩
    have hHC : ∀ j ∈ HCof r, ∃ i, HalfCleanReach szR szC opt P.ε₁ P.δ₂ (i₀, j₀) (i, j) := by
      intro j hj
      obtain ⟨i₁, j₁, hri₁, hjc, hhc₁⟩ := (Finset.mem_filter.1 hj).2
      have hreach01 := hHCCompReach hri₀ hhc₀ hri₁ hhc₁
      rcases sameColHyper_iff.1 (sameColHyper_symm hjc) with hs | ⟨a, b, hreach⟩
      · have hhcJ : classifySuperblock szR szC opt P.ε₁ P.δ₂ i₁ j = .halfClean := by
          rw [classifySuperblock_congr (SameSuperlayer.refl i₁) hs.symm]; exact hhc₁
        exact ⟨i₁, halfCleanReach_trans hreach01 (halfCleanReach_iff.2
          (Relation.ReflTransGen.single (halfCleanAdj_iff.2 ⟨hhc₁, hhcJ, Or.inr hs⟩)))⟩
      · by_cases heq : (a, j₁) = (b, j)
        · have hjEq : j₁ = j := (Prod.mk.inj heq).2
          exact ⟨i₁, hjEq ▸ hreach01⟩
        · obtain ⟨haHC, _⟩ := halfCleanReach_endpoints hreach heq
          have hstep : HalfCleanAdj szR szC opt P.ε₁ P.δ₂ (i₁, j₁) (a, j₁) :=
            halfCleanAdj_iff.2 ⟨hhc₁, haHC, Or.inr (SameSuperlayer.refl j₁)⟩
          exact ⟨b, halfCleanReach_trans hreach01 (halfCleanReach_iff.2
            (Relation.ReflTransGen.head hstep (halfCleanReach_iff.1 hreach)))⟩
    have hArea := halfCleanHyperblock_card_le hP.ε₁_pos hP.ε₁_le hP.δ₂_pos hP.δ₂_le hoptR
      hposR hposC hantiR hantiC hhc₀ (HRof r) (HCof r) hHR hHC
    have hSRcard : ((SRof r).card : ℝ) = ∑ i ∈ HRof r, (szR i : ℝ) := by
      have hnat : (SRof r).card = ∑ i ∈ HRof r, szR i :=
        Finset.card_biUnion fun i₁ _ i₂ _ hne => L_R.disjoint hne
      rw [hnat, Nat.cast_sum]
    have hSCcard : (((HCof r).biUnion L_C.layer).card : ℝ) = ∑ j ∈ HCof r, (szC j : ℝ) := by
      have hnat : ((HCof r).biUnion L_C.layer).card = ∑ j ∈ HCof r, szC j :=
        Finset.card_biUnion fun j₁ _ j₂ _ hne => L_C.disjoint hne
      rw [hnat, Nat.cast_sum]
    rw [hSRcard, hSCcard]
    refine hArea.trans ?_
    have hℓRC : (ℓR : ℝ) * (ℓC : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have h1 : (ℓR : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓR
      have h2 : (ℓC : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓC
      nlinarith [Nat.cast_nonneg (α := ℝ) ℓR, Nat.cast_nonneg (α := ℝ) ℓC]
    have hfac := halfCleanSizeFactor_ge_of_le hP.ε₁_pos hP.ε₁_le hP.δ₂_pos hP.δ₂_le hℓR hℓC
    have hfacPos := halfCleanSizeFactor_pos (k + 1) (k + 1) hP.ε₁_pos hP.δ₂_pos
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hℓRC hoptR.le) hfacPos hfac
  -- For each half-clean component `r ∈ HCComps`, run Proposition `prop:maxptas-blackbox`
  -- (`exists_restricted_alphabet_family`) under the shared hyperblock linear constraints!
  have hCompSolve : ∀ r : Fin ℓR, r ∈ HCComps →
      ∃ (jRep : Fin ℓC) (αR : Fin nR → Finset (Fin k → ℝ)) (αC : Fin nC → Finset (Fin k → ℝ))
        (uH : Fin nR → EuclideanSpace ℝ (Fin k)) (wH : Fin nC → EuclideanSpace ℝ (Fin k)),
        (∀ j ∈ HCof r, hyperRepCol szR szC opt P.ε₁ P.δ₂ j = jRep) ∧
        (∀ p, (αR p).card ≤ alphabetSizeBound P.ε₂ k) ∧
        (∀ q, (αC q).card ≤ alphabetSizeBound P.ε₂ k) ∧
        (∀ p ∈ SRof r, (uH p).ofLp ∈ αR p ∧ uH p ∈ L_R.subspace r ∧
          (∀ hm : 0 < mR r,
            (projectedSubspace (L_R.subspace r) (L_C.subspace ⟨mR r - 1, by
              have : mR r ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ r; omega⟩)).starProjection (uH p) =
            (projectedSubspace (L_R.subspace r) (L_C.subspace ⟨mR r - 1, by
              have : mR r ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ r; omega⟩)).starProjection
              (u₁ p))) ∧
        (∀ q ∈ (HCof r).biUnion L_C.layer, (wH q).ofLp ∈ αC q ∧ wH q ∈ L_C.subspace jRep ∧
          (∀ hm : 0 < mC jRep,
            (projectedSubspace (L_C.subspace jRep) (L_R.subspace ⟨mC jRep - 1, by
              have : mC jRep ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ jRep; omega⟩)).starProjection
              (wH q) =
            (projectedSubspace (L_C.subspace jRep) (L_R.subspace ⟨mC jRep - 1, by
              have : mC jRep ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ jRep; omega⟩)).starProjection
              (w₂ q))) ∧
        (submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
            (fun p => (uH p).ofLp) (fun q => (wH q).ofLp) : ℝ) ≤
          (submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
            (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) +
          P.ε₂ * ((SRof r).card : ℝ) * (((HCof r).biUnion L_C.layer).card : ℝ) := by
    intro r hr
    obtain ⟨hRepR, i₀, j₀, hri₀, hhc₀⟩ := (Finset.mem_filter.1 hr).2
    have hj₀Mem : j₀ ∈ HCof r := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨i₀, j₀, hri₀, sameColHyper_refl _ _ _ _ _ j₀, hhc₀⟩⟩
    let jRep : Fin ℓC := hyperRepCol szR szC opt P.ε₁ P.δ₂ j₀
    have hjRepEq : ∀ j ∈ HCof r, hyperRepCol szR szC opt P.ε₁ P.δ₂ j = jRep := fun j hj =>
      hyperRepCol_eq_iff.2 (hHCofSameCol r hr j hj j₀ hj₀Mem)
    let TI := L_R.subspace r
    let TJ := L_C.subspace jRep
    let Tu := if hm : 0 < mR r then
      projectedSubspace TI (L_C.subspace ⟨mR r - 1, by
        have : mR r ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ r; omega⟩) else ⊥
    let Tw := if hm : 0 < mC jRep then
      projectedSubspace TJ (L_R.subspace ⟨mC jRep - 1, by
        have : mC jRep ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ jRep; omega⟩) else ⊥
    let pc := buildHyperblockConstraints TI TJ Tu Tw
      (decide (0 < mR r)) (decide (0 < mC jRep)) u₁ w₂
    have hFeas : pc.FeasibleOn (SRof r) ((HCof r).biUnion L_C.layer) := by
      rw [ProjectionConstraints.feasibleOn_iff]
      refine ⟨fun p hp => ⟨(u₁ p).ofLp, ?_⟩, fun q hq => ⟨(w₂ q).ofLp, ?_⟩⟩
      · obtain ⟨i, hiHR, hpI⟩ := Finset.mem_biUnion.1 hp
        rw [satisfiesRow_buildHyperblockConstraints_iff]
        have hiLe : i ≤ r := by
          have hrep : hyperRepRow szR szC opt P.ε₁ P.δ₂ i = r := by
            rw [← hRepR]
            exact hyperRepRow_eq_iff.2 (sameRowHyper_symm (Finset.mem_filter.1 hiHR).2)
          exact hrep ▸ le_hyperRepRow _ _ _ _ _ i
        exact ⟨L_R.subspace_mono hiLe (hu₁Mem i p hpI), fun _ => rfl⟩
      · obtain ⟨j, hjHC, hqJ⟩ := Finset.mem_biUnion.1 hq
        rw [satisfiesCol_buildHyperblockConstraints_iff]
        have hjLe : j ≤ jRep := (hjRepEq j hjHC) ▸ le_hyperRepCol _ _ _ _ _ j
        exact ⟨L_C.subspace_mono hjLe (hw₂Mem j q hqJ), fun _ => rfl⟩
    obtain ⟨X, alphRFam, alphCFam, _, hSatR, hSatC, hCardR, hCardC, hApprox⟩ :=
      exists_restricted_alphabet_family hP.ε₂_pos A pc
    obtain ⟨x, uF, wF, huMemF, hwMemF, hErrF⟩ := hApprox (SRof r) ((HCof r).biUnion L_C.layer) hFeas
    have hOptLe : restrictedL0Opt A pc (SRof r) ((HCof r).biUnion L_C.layer) ≤
        submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
          (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) :=
      restrictedL0Opt_le A pc (SRof r) ((HCof r).biUnion L_C.layer)
        (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp)
        (fun p hp => by
          obtain ⟨i, hiHR, hpI⟩ := Finset.mem_biUnion.1 hp
          rw [satisfiesRow_buildHyperblockConstraints_iff]
          have hiLe : i ≤ r := by
            have hrep : hyperRepRow szR szC opt P.ε₁ P.δ₂ i = r := by
              rw [← hRepR]
              exact hyperRepRow_eq_iff.2 (sameRowHyper_symm (Finset.mem_filter.1 hiHR).2)
            exact hrep ▸ le_hyperRepRow _ _ _ _ _ i
          exact ⟨L_R.subspace_mono hiLe (hu₁Mem i p hpI), fun _ => rfl⟩)
        (fun q hq => by
          obtain ⟨j, hjHC, hqJ⟩ := Finset.mem_biUnion.1 hq
          rw [satisfiesCol_buildHyperblockConstraints_iff]
          have hjLe : j ≤ jRep := (hjRepEq j hjHC) ▸ le_hyperRepCol _ _ _ _ _ j
          exact ⟨L_C.subspace_mono hjLe (hw₂Mem j q hqJ), fun _ => rfl⟩)
    refine ⟨jRep, alphRFam x, alphCFam x, fun p => WithLp.toLp 2 (uF p),
      fun q => WithLp.toLp 2 (wF q), hjRepEq, hCardR x, hCardC x, ?_, ?_, ?_⟩
    · intro p hp
      have hsat := (satisfiesRow_buildHyperblockConstraints_iff TI TJ Tu Tw
        (decide (0 < mR r)) (decide (0 < mC jRep)) u₁ w₂ p (uF p)).1
        (hSatR x p (uF p) (huMemF p hp))
      refine ⟨huMemF p hp, hsat.1, fun hm => ?_⟩
      have h2 := hsat.2 (decide_eq_true hm)
      simpa only [Tu, hm, ↓reduceDIte] using h2
    · intro q hq
      have hsat := (satisfiesCol_buildHyperblockConstraints_iff TI TJ Tu Tw
        (decide (0 < mR r)) (decide (0 < mC jRep)) u₁ w₂ q (wF q)).1
        (hSatC x q (wF q) (hwMemF q hq))
      refine ⟨hwMemF q hq, hsat.1, fun hm => ?_⟩
      have h2 := hsat.2 (decide_eq_true hm)
      simpa only [Tw, hm, ↓reduceDIte] using h2
    · have hOptLeR : (restrictedL0Opt A pc (SRof r) ((HCof r).biUnion L_C.layer) : ℝ) ≤
          (submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
            (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) := Nat.cast_le.2 hOptLe
      linarith
  -- Choose solutions for every half-clean component `r ∈ HCComps`.
  let compData (r : Fin ℓR) (hr : r ∈ HCComps) := Classical.choose (hCompSolve r hr)
  -- Helper: extract chosen `(αR, αC, uH, wH)` per component `r ∈ HCComps`.
  let cAlphR (r : Fin ℓR) (hr : r ∈ HCComps) : Fin nR → Finset (Fin k → ℝ) :=
    Classical.choose (Classical.choose_spec (hCompSolve r hr))
  let cAlphC (r : Fin ℓR) (hr : r ∈ HCComps) : Fin nC → Finset (Fin k → ℝ) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hCompSolve r hr)))
  let cU (r : Fin ℓR) (hr : r ∈ HCComps) : Fin nR → EuclideanSpace ℝ (Fin k) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hCompSolve r hr))))
  let cW (r : Fin ℓR) (hr : r ∈ HCComps) : Fin nC → EuclideanSpace ℝ (Fin k) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hCompSolve r hr)))))
  have hCSpec (r : Fin ℓR) (hr : r ∈ HCComps) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hCompSolve r hr)))))
  -- Map each row `p` (via `hyperRepRow (rowLayer p)`) and each column `q` (via its unique
  -- half-clean component `r ∈ HCComps` with `colLayer q ∈ HCof r`) to global outputs.
  let rowComp (p : Fin nR) : Fin ℓR := hyperRepRow szR szC opt P.ε₁ P.δ₂ (rowLayer p)
  have hRowCompMem : ∀ p (hr : rowComp p ∈ HCComps), p ∈ SRof (rowComp p) := fun p _ =>
    Finset.mem_biUnion.2 ⟨rowLayer p,
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        sameRowHyper_symm (sameRowHyper_hyperRepRow _ _ _ _ _ (rowLayer p))⟩,
      hRowLayer_mem p⟩
  let u₃ (p : Fin nR) : EuclideanSpace ℝ (Fin k) :=
    if hr : rowComp p ∈ HCComps then cU (rowComp p) hr p else u₁ p
  let alphR (p : Fin nR) : Finset (Fin k → ℝ) :=
    if hr : rowComp p ∈ HCComps then cAlphR (rowComp p) hr p else {(u₁ p).ofLp}
  let colHasComp (q : Fin nC) : Prop := ∃ r ∈ HCComps, colLayer q ∈ HCof r
  let w₃ (q : Fin nC) : EuclideanSpace ℝ (Fin k) :=
    if hq : colHasComp q then
      let r := Classical.choose hq
      cW r (Classical.choose_spec hq).1 q
    else w₂ q
  let alphC (q : Fin nC) : Finset (Fin k → ℝ) :=
    if hq : colHasComp q then
      let r := Classical.choose hq
      cAlphC r (Classical.choose_spec hq).1 q
    else {(w₂ q).ofLp}
  -- Check `u₃`, `w₃` coincide with `cU r`, `cW r` on `(SRof r, SCof r)` for every `r ∈ HCComps`.
  have hu₃EqComp : ∀ r (hr : r ∈ HCComps), ∀ p ∈ SRof r, u₃ p = cU r hr p := by
    intro r hr p hp
    obtain ⟨i, hiHR, hpI⟩ := Finset.mem_biUnion.1 hp
    have hrc : rowComp p = r := by
      dsimp only [rowComp]
      rw [hRowLayer_eq hpI, ← (Finset.mem_filter.1 hr).2.1]
      exact hyperRepRow_eq_iff.2 (sameRowHyper_symm (Finset.mem_filter.1 hiHR).2)
    dsimp only [u₃]
    have hEq : (if hr' : rowComp p ∈ HCComps then cU (rowComp p) hr' p else u₁ p) = cU r hr p := by
      subst hrc; simp only [hr, ↓reduceDIte]
    exact hEq
  have hw₃EqComp : ∀ r (hr : r ∈ HCComps), ∀ q ∈ (HCof r).biUnion L_C.layer, w₃ q = cW r hr q := by
    intro r hr q hq
    obtain ⟨j, hjHC, hqJ⟩ := Finset.mem_biUnion.1 hq
    have hhas : colHasComp q := ⟨r, hr, hColLayer_eq hqJ ▸ hjHC⟩
    dsimp only [w₃]
    simp only [hhas, ↓reduceDIte]
    have hr' : Classical.choose hhas = r := by
      by_contra hne
      have hspec := Classical.choose_spec hhas
      exact Finset.disjoint_left.1 (hHCDisj _ hspec.1 r hr hne) hspec.2 (hColLayer_eq hqJ ▸ hjHC)
    cases hr'; rfl
  -- Check subspace + projection invariants for EVERY row `p` and column `q`!
  have hu₃Inv : ∀ (i : Fin ℓR) (p : Fin nR), p ∈ L_R.layer i →
      let r := hyperRepRow szR szC opt P.ε₁ P.δ₂ i
      u₃ p ∈ L_R.subspace r ∧
      ∀ hm : 0 < mR r,
        (projectedSubspace (L_R.subspace r) (L_C.subspace ⟨mR r - 1, by
          have : mR r ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ r; omega⟩)).starProjection (u₃ p) =
        (projectedSubspace (L_R.subspace r) (L_C.subspace ⟨mR r - 1, by
          have : mR r ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ r; omega⟩)).starProjection (u₁ p) := by
    intro i p hp r
    have hrc : rowComp p = r := by dsimp only [rowComp, r]; rw [hRowLayer_eq hp]
    by_cases hr : r ∈ HCComps
    · have hpSR : p ∈ SRof r := hrc ▸ hRowCompMem p (hrc.symm ▸ hr)
      rw [hu₃EqComp r hr p hpSR]
      have hsp := (hCSpec r hr).2.2.2.1 p hpSR
      exact ⟨hsp.2.1, hsp.2.2⟩
    · have hnot : rowComp p ∉ HCComps := hrc.symm ▸ hr
      have huEq : u₃ p = u₁ p := by
        change (if hr' : rowComp p ∈ HCComps then _ else u₁ p) = u₁ p
        rw [dite_eq_right_iff]
        intro h; exact absurd h hnot
      rw [huEq]
      exact ⟨L_R.subspace_mono (le_hyperRepRow _ _ _ _ _ i) (hu₁Mem i p hp), fun _ => rfl⟩
  have hw₃Inv : ∀ (j : Fin ℓC) (q : Fin nC), q ∈ L_C.layer j →
      let c := hyperRepCol szR szC opt P.ε₁ P.δ₂ j
      w₃ q ∈ L_C.subspace c ∧
      ∀ hm : 0 < mC c,
        (projectedSubspace (L_C.subspace c) (L_R.subspace ⟨mC c - 1, by
          have : mC c ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c; omega⟩)).starProjection (w₃ q) =
        (projectedSubspace (L_C.subspace c) (L_R.subspace ⟨mC c - 1, by
          have : mC c ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c; omega⟩)).starProjection (w₂ q) := by
    intro j q hq c
    by_cases hhas : colHasComp q
    · let r := Classical.choose hhas
      have hrSpec := Classical.choose_spec hhas
      have hjHC : j ∈ HCof r := hColLayer_eq hq ▸ hrSpec.2
      have hqSC : q ∈ (HCof r).biUnion L_C.layer := Finset.mem_biUnion.2 ⟨j, hjHC, hq⟩
      rw [hw₃EqComp r hrSpec.1 q hqSC]
      have hsp := hCSpec r hrSpec.1
      have hcEq : compData r hrSpec.1 = c := (hsp.1 j hjHC).symm
      have hqInv := hsp.2.2.2.2.1 q hqSC
      have hqMem : cW r hrSpec.1 q ∈ L_C.subspace (compData r hrSpec.1) := hqInv.2.1
      rw [hcEq] at hqMem
      have hqProj : ∀ hm : 0 < mC c,
          (projectedSubspace (L_C.subspace c) (L_R.subspace ⟨mC c - 1, by
            have : mC c ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c; omega⟩)).starProjection
              (cW r hrSpec.1 q) =
          (projectedSubspace (L_C.subspace c) (L_R.subspace ⟨mC c - 1, by
            have : mC c ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c; omega⟩)).starProjection
              (w₂ q) := by
        intro hm
        have h' : ∀ (c' : Fin ℓC), c' = compData r hrSpec.1 →
            ∀ (hm' : 0 < mC c'),
              (projectedSubspace (L_C.subspace c') (L_R.subspace ⟨mC c' - 1, by
                have : mC c' ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c'; omega⟩)).starProjection
                  (cW r hrSpec.1 q) =
              (projectedSubspace (L_C.subspace c') (L_R.subspace ⟨mC c' - 1, by
                have : mC c' ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c'; omega⟩)).starProjection
                  (w₂ q) := by
          rintro c' rfl hm'
          exact hqInv.2.2 hm'
        exact h' c hcEq.symm hm
      exact ⟨hqMem, hqProj⟩
    · have hwEq : w₃ q = w₂ q := by
        change (if hq' : colHasComp q then _ else w₂ q) = w₂ q
        rw [dite_eq_right_iff]
        intro h; exact absurd h hhas
      rw [hwEq]
      exact ⟨L_C.subspace_mono (le_hyperRepCol _ _ _ _ _ j) (hw₂Mem j q hq), fun _ => rfl⟩
  -- Clean blocks have identical `submatrixL0Error` under `(u₃, w₃)` and `(u₁, w₂)`.
  have hCleanEq : ∀ (i : Fin ℓR) (j : Fin ℓC),
      IsCleanHyperblockCell szR szC opt P.ε₁ P.δ₂ i j →
      submatrixL0Error A (L_R.layer i) (L_C.layer j)
          (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) =
        submatrixL0Error A (L_R.layer i) (L_C.layer j)
          (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) := by
    intro i j hcl
    rw [submatrixL0Error_eq_card_filter, submatrixL0Error_eq_card_filter]
    congr 1; ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine and_congr_right fun ⟨hp, hq⟩ => ?_
    let r := hyperRepRow szR szC opt P.ε₁ P.δ₂ i
    let c := hyperRepCol szR szC opt P.ε₁ P.δ₂ j
    have hclRC : IsCleanHyperblockCell szR szC opt P.ε₁ P.δ₂ r c :=
      (isCleanHyperblockCell_congr (sameRowHyper_hyperRepRow _ _ _ _ _ i)
        (sameColHyper_hyperRepCol _ _ _ _ _ j)).1 hcl
    have hcltR : c.val < mR r := lt_mRow_of_isCleanHyperblockCell hclRC
    have hcltC : r.val < mC c := lt_mCol_of_isCleanHyperblockCell hclRC
    have hmRpos : 0 < mR r := by omega
    have hmCpos : 0 < mC c := by omega
    have hTIle : L_R.subspace r ≤ L_R.subspace ⟨mC c - 1, by
        have : mC c ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ c; omega⟩ :=
      L_R.subspace_mono (show r ≤ ⟨mC c - 1, _⟩ by change r.val ≤ mC c - 1; omega)
    have hTJle : L_C.subspace c ≤ L_C.subspace ⟨mR r - 1, by
        have : mR r ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ r; omega⟩ :=
      L_C.subspace_mono (show c ≤ ⟨mR r - 1, _⟩ by change c.val ≤ mR r - 1; omega)
    have hinner := inner_eq_of_clean_proj_eq hTIle hTJle
      (L_R.subspace_mono (le_hyperRepRow _ _ _ _ _ i) (hu₁Mem i p hp))
      (hu₃Inv i p hp).1
      (L_C.subspace_mono (le_hyperRepCol _ _ _ _ _ j) (hw₂Mem j q hq))
      (hw₃Inv j q hq).1
      ((hu₃Inv i p hp).2 hmRpos)
      ((hw₃Inv j q hq).2 hmCpos)
    rw [dotProduct_ofLp_eq_inner (u₃ p) (w₃ q), dotProduct_ofLp_eq_inner (u₁ p) (w₂ q), hinner]
  -- Partition `Fin ℓR × Fin ℓC` into `CleanCells`, `HCCells`, and `DirtyCells`.
  let CleanCells : Finset (Fin ℓR × Fin ℓC) :=
    Finset.univ.filter fun ij => IsCleanHyperblockCell szR szC opt P.ε₁ P.δ₂ ij.1 ij.2
  let HCCells : Finset (Fin ℓR × Fin ℓC) :=
    HCComps.biUnion fun r => HRof r ×ˢ HCof r
  let DirtyCells : Finset (Fin ℓR × Fin ℓC) :=
    Finset.univ.filter fun ij => ij ∉ CleanCells ∧ ij ∉ HCCells
  have hDisjCH : Disjoint CleanCells HCCells := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hcl hhc
    obtain ⟨r, _, hij⟩ := Finset.mem_biUnion.1 hhc
    obtain ⟨hiHR, hjHC⟩ := Finset.mem_product.1 hij
    obtain ⟨i', j', hri', hjj', hst⟩ := (Finset.mem_filter.1 hjHC).2
    have hcl' := (isCleanHyperblockCell_iff.1 (Finset.mem_filter.1 hcl).2) i' j'
      (sameRowHyper_trans (sameRowHyper_symm (Finset.mem_filter.1 hiHR).2) hri') hjj'
    have hnotHC : classifySuperblock szR szC opt P.ε₁ P.δ₂ i' j' = .clean := by
      rw [classifySuperblock_eq_clean_iff]
      intro i'' hi'' j'' hj''
      exact (isCleanHyperblockCell_iff.1 (Finset.mem_filter.1 hcl).2) i'' j''
        (sameRowHyper_trans (sameRowHyper_symm (Finset.mem_filter.1 hiHR).2)
          (sameRowHyper_trans hri' (sameRowHyper_iff.2 (Or.inl (mem_superlayerOf.1 hi'')))))
        (sameColHyper_trans hjj' (sameColHyper_iff.2 (Or.inl (mem_superlayerOf.1 hj''))))
    rw [hnotHC] at hst; cases hst
  have hDirtyAll : ∀ ij ∈ DirtyCells, classifyBlock opt P.ε₁ (szR ij.1 * szC ij.2) = .dirty := by
    intro ⟨i, j⟩ hdir
    obtain ⟨hnotCl, hnotHC⟩ := (Finset.mem_filter.1 hdir).2
    refine hyperblock_trichotomy hP.ε₁_pos hP.ε₁_le hP.δ₂_pos hP.delta_s_1 hoptR hantiR hantiC
      i j (fun hcl => hnotCl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcl⟩)) ?_
    rintro ⟨i', j', hi', hj', hhc⟩
    apply hnotHC
    let r := hyperRepRow szR szC opt P.ε₁ P.δ₂ i
    have hrSelf : hyperRepRow szR szC opt P.ε₁ P.δ₂ r = r :=
      hyperRepRow_eq_iff.2 (sameRowHyper_symm (sameRowHyper_hyperRepRow _ _ _ _ _ i))
    have hri' : SameRowHyper szR szC opt P.ε₁ P.δ₂ r i' :=
      sameRowHyper_trans (sameRowHyper_symm (sameRowHyper_hyperRepRow _ _ _ _ _ i)) hi'
    have hrComp : r ∈ HCComps :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hrSelf, i', j', hri', hhc⟩⟩
    exact Finset.mem_biUnion.2 ⟨r, hrComp, Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        sameRowHyper_symm (sameRowHyper_hyperRepRow _ _ _ _ _ i)⟩,
       Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i', j', hri', hj', hhc⟩⟩⟩⟩
  have hPartUniv : CleanCells ∪ (HCCells ∪ DirtyCells) = Finset.univ := by
    ext ij
    simp only [Finset.mem_union, DirtyCells, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : ij ∈ CleanCells
    · exact Or.inl h1
    · by_cases h2 : ij ∈ HCCells
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  -- Sum error over the three disjoint regions.
  let err3 (ij : Fin ℓR × Fin ℓC) : ℝ :=
    (submatrixL0Error A (L_R.layer ij.1) (L_C.layer ij.2)
      (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ)
  let err12 (ij : Fin ℓR × Fin ℓC) : ℝ :=
    (submatrixL0Error A (L_R.layer ij.1) (L_C.layer ij.2)
      (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ)
  have hTot3 : (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) =
      (∑ ij ∈ CleanCells, err3 ij) + (∑ ij ∈ HCCells, err3 ij) + (∑ ij ∈ DirtyCells, err3 ij) := by
    have h1 := l0Error_eq_sum_blocks A L_R.layer L_C.layer L_R.disjoint L_C.disjoint
      L_R.cover L_C.cover (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp)
    have h1R : (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) =
        ∑ ij : Fin ℓR × Fin ℓC, err3 ij := by rw [h1, Nat.cast_sum]
    have hDisjHD : Disjoint HCCells DirtyCells := by
      rw [Finset.disjoint_left]; intro ij h1 h2; exact (Finset.mem_filter.1 h2).2.2 h1
    have hDisjCHD : Disjoint CleanCells (HCCells ∪ DirtyCells) := by
      rw [Finset.disjoint_union_right]
      exact ⟨hDisjCH, by
        rw [Finset.disjoint_left]; intro ij h1 h2; exact (Finset.mem_filter.1 h2).2.1 h1⟩
    rw [h1R, ← hPartUniv, Finset.sum_union hDisjCHD, Finset.sum_union hDisjHD, add_assoc]
  have hCleanSum : ∑ ij ∈ CleanCells, err3 ij = ∑ ij ∈ CleanCells, err12 ij :=
    Finset.sum_congr rfl fun ij hij => by
      dsimp only [err3, err12]; exact_mod_cast hCleanEq ij.1 ij.2 (Finset.mem_filter.1 hij).2
  have hHCSum : ∑ ij ∈ HCCells, err3 ij ≤
      (∑ ij ∈ HCCells, err12 ij) + (P.ε₀ / 100) * opt := by
    have hBiDisj : Set.PairwiseDisjoint (HCComps : Set (Fin ℓR)) fun r => HRof r ×ˢ HCof r := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ij h1 h2
      exact Finset.disjoint_left.1 (hHRDisj r₁ hr₁ r₂ hr₂ hne)
        (Finset.mem_product.1 h1).1 (Finset.mem_product.1 h2).1
    rw [Finset.sum_biUnion hBiDisj, Finset.sum_biUnion hBiDisj]
    have hEach : ∀ r ∈ HCComps,
        ∑ ij ∈ HRof r ×ˢ HCof r, err3 ij ≤
          (∑ ij ∈ HRof r ×ˢ HCof r, err12 ij) +
          P.ε₂ * ((k : ℝ) + 1) ^ 2 * opt / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ := by
      intro r hr
      have hEq3 : ∑ ij ∈ HRof r ×ˢ HCof r, err3 ij =
          (submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
            (fun p => (cU r hr p).ofLp) (fun q => (cW r hr q).ofLp) : ℝ) := by
        have hnat := submatrixL0Error_biUnion A L_R.layer L_C.layer L_R.disjoint L_C.disjoint
          (HRof r) (HCof r) (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp)
        have hsubEq : submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
            (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) =
            submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
              (fun p => (cU r hr p).ofLp) (fun q => (cW r hr q).ofLp) := by
          rw [submatrixL0Error_eq_card_filter, submatrixL0Error_eq_card_filter]
          congr 1; ext ⟨p, q⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          refine and_congr_right fun ⟨hp, hq⟩ => ?_
          rw [hu₃EqComp r hr p hp, hw₃EqComp r hr q hq]
        rw [← hsubEq, hnat, Nat.cast_sum]
      have hEq12 : ∑ ij ∈ HRof r ×ˢ HCof r, err12 ij =
          (submatrixL0Error A (SRof r) ((HCof r).biUnion L_C.layer)
            (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) := by
        have hnat := submatrixL0Error_biUnion A L_R.layer L_C.layer L_R.disjoint L_C.disjoint
          (HRof r) (HCof r) (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp)
        rw [hnat, Nat.cast_sum]
      rw [hEq3, hEq12]
      have hErr := (hCSpec r hr).2.2.2.2.2
      have hArea := hCompArea r hr
      have hmul : P.ε₂ * ((SRof r).card : ℝ) * (((HCof r).biUnion L_C.layer).card : ℝ) ≤
          P.ε₂ * ((k : ℝ) + 1) ^ 2 * opt / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ := by
        have h1 := mul_le_mul_of_nonneg_left hArea hP.ε₂_pos.le
        have hl : P.ε₂ * (((SRof r).card : ℝ) * (((HCof r).biUnion L_C.layer).card : ℝ)) =
            P.ε₂ * ((SRof r).card : ℝ) * (((HCof r).biUnion L_C.layer).card : ℝ) := by ring
        have hrhs : P.ε₂ * (((k : ℝ) + 1) ^ 2 * opt /
            halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂) =
            P.ε₂ * ((k : ℝ) + 1) ^ 2 * opt /
              halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ := by ring
        linarith
      linarith
    have hsum := Finset.sum_le_sum hEach
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hCardHC : (HCComps.card : ℝ) ≤ (k : ℝ) + 1 := by
      have h1 : HCComps.card ≤ ℓR :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      exact_mod_cast h1.trans hℓR
    have hSlack : (HCComps.card : ℝ) *
        (P.ε₂ * ((k : ℝ) + 1) ^ 2 * opt / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂) ≤
        (P.ε₀ / 100) * opt := by
      have hfacPos := halfCleanSizeFactor_pos (k + 1) (k + 1) hP.ε₁_pos hP.δ₂_pos
      have hnn : 0 ≤ P.ε₂ * ((k : ℝ) + 1) ^ 2 * opt /
          halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ := by
        have := hP.ε₂_pos; positivity
      calc _ ≤ ((k : ℝ) + 1) * (P.ε₂ * ((k : ℝ) + 1) ^ 2 * opt /
              halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂) :=
            mul_le_mul_of_nonneg_right hCardHC hnn
        _ = (P.ε₂ * ((k : ℝ) + 1) ^ 3 /
              halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂) * opt := by ring
        _ ≤ (P.ε₀ / 100) * opt := mul_le_mul_of_nonneg_right hP.halfClean_budget hoptR.le
    linarith
  have hDirtySum : ∑ ij ∈ DirtyCells, err3 ij ≤ (P.ε₀ / 100) * opt := by
    have hEach : ∀ ij ∈ DirtyCells, err3 ij ≤ P.ε₁ * opt := by
      intro ij hij
      have hdir := (classifyBlock_eq_dirty_iff.1 (hDirtyAll ij hij)).2
      have hcard : submatrixL0Error A (L_R.layer ij.1) (L_C.layer ij.2)
          (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) ≤ szR ij.1 * szC ij.2 := by
        rw [submatrixL0Error_eq_card_filter]
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)
      have hcardR : err3 ij ≤ ((szR ij.1 * szC ij.2 : ℕ) : ℝ) := Nat.cast_le.2 hcard
      linarith
    calc ∑ ij ∈ DirtyCells, err3 ij
        ≤ ∑ _ij ∈ DirtyCells, (P.ε₁ * opt) := Finset.sum_le_sum hEach
      _ = (DirtyCells.card : ℝ) * (P.ε₁ * opt) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ 2 * (P.ε₁ * opt) := by
          have hcard : (DirtyCells.card : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
            have h1 : DirtyCells.card ≤ ℓR * ℓC := by
              simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
                Finset.card_filter_le (Finset.univ : Finset (Fin ℓR × Fin ℓC)) _
            have h2 : ℓR * ℓC ≤ (k + 1) ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul hℓR hℓC
            exact_mod_cast h1.trans h2
          exact mul_le_mul_of_nonneg_right hcard (mul_pos hP.ε₁_pos hoptR).le
      _ = (((k : ℝ) + 1) ^ 2 * P.ε₁) * opt := by ring
      _ ≤ (P.ε₀ / 100) * opt := mul_le_mul_of_nonneg_right hP.dirty_budget hoptR.le
  have hBase12 : (∑ ij ∈ CleanCells, err12 ij) + (∑ ij ∈ HCCells, err12 ij) ≤
      (l0Error A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) := by
    have h1 := l0Error_eq_sum_blocks A L_R.layer L_C.layer L_R.disjoint L_C.disjoint
      L_R.cover L_C.cover (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp)
    have h1R : (l0Error A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) =
        ∑ ij : Fin ℓR × Fin ℓC, err12 ij := by rw [h1, Nat.cast_sum]
    rw [h1R, ← Finset.sum_union hDisjCH]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hAlphBoundGe1 : 1 ≤ alphabetSizeBound P.ε₂ k := one_le_alphabetSizeBound P.ε₂ k
  refine ⟨alphR, alphC, u₃, w₃, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; dsimp only [alphR]; split_ifs with hr
    · exact (hCSpec _ hr).2.1 p
    · simpa using hAlphBoundGe1
  · intro q; dsimp only [alphC]; split_ifs with hq
    · exact (hCSpec _ (Classical.choose_spec hq).1).2.2.1 q
    · simpa using hAlphBoundGe1
  · intro p; dsimp only [alphR, u₃]; split_ifs with hr
    · exact ((hCSpec _ hr).2.2.2.1 p (hRowCompMem p hr)).1
    · exact Finset.mem_singleton_self _
  · intro q; dsimp only [alphC, w₃]; split_ifs with hq
    · have hspec := Classical.choose_spec hq
      have hqSC : q ∈ (HCof (Classical.choose hq)).biUnion L_C.layer :=
        Finset.mem_biUnion.2 ⟨colLayer q, hspec.2, hColLayer_mem q⟩
      exact ((hCSpec _ hspec.1).2.2.2.2.1 q hqSC).1
    · exact Finset.mem_singleton_self _
  · have hεopt : 0 < P.ε₀ * opt := mul_pos hP.ε₀_pos hoptR
    have hP2Err' : (l0Error A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) ≤
        (1 + P.ε₀ / 3) * opt := hP2Err
    change (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤ (1 + P.ε₀) * opt
    linarith [hTot3, hCleanSum, hHCSum, hDirtySum, hBase12, hP2Err', hεopt]

/-! ### Phase 4: Global voting and Theorem `thm:main` (`main.tex:209–214, 1255–1282`) -/

/-- **Phase 4 (`main.tex:1255–1282`)**: given any `(u₃, w₃)` with `nC ≥ 1`, `k ≥ 1`, constructing a
fresh `LayerDecomposition` `L_C3` on `w₃` (`0 < ℓ₃ ≤ k + 1`) and running Lemma `lem:min` globally
produces a `τ`-good sample `sC` of size `P.t₀` per layer and row-wise voting minimizers `u₄`
satisfying `l0Error A u₄ w₃ ≤ (1 + P.ε₀) * l0Error A u₃ w₃`. -/
theorem exists_phase4_voted_solution {nR nC k : ℕ} (hnC : 1 ≤ nC) (hk : 1 ≤ k)
    {ε : ℝ} {P : PTASParams} (hP : P.Valid k ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    (u₃ : Fin nR → EuclideanSpace ℝ (Fin k)) (w₃ : Fin nC → EuclideanSpace ℝ (Fin k)) :
    ∃ (ℓ : ℕ) (hℓpos : 0 < ℓ) (_hℓle : ℓ ≤ k + 1)
      (L_C : LayerDecomposition w₃ P.δ₀ ℓ)
      (sC : VotingSample (L_C.toLayerSystem hP.decay) P.t₀)
      (u₄ : Fin nR → EuclideanSpace ℝ (Fin k)),
      AllTauGood (L_C.toLayerSystem hP.decay) P.τ P.t₀ sC ∧
      (∀ p, IsVotingMinimizer (L_C.toLayerSystem hP.decay) hℓpos (fun q => A p q) P.t₀ sC (u₄ p)) ∧
      (l0Error A (fun p => (u₄ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
        (1 + P.ε₀) * (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) := by
  classical
  obtain ⟨ℓ, hℓpos, hℓle, ⟨L_C⟩⟩ :=
    exists_layer_decomposition hnC hk w₃ hP.δ₀_pos.le (by linarith [hP.decay])
  let L_Cs : LayerSystem w₃ P.δ₀ ℓ := L_C.toLayerSystem hP.decay
  have : Nonempty (VotingSample L_Cs P.t₀) :=
    ⟨fun j _ => ⟨(L_Cs.nonempty j).choose, (L_Cs.nonempty j).choose_spec⟩⟩
  have hδTauPos : 0 < P.δ₁ / (8 * ((k : ℝ) + 1)) := by
    have := hP.δ₁_pos; positivity
  let Good := Finset.univ.filter (AllTauGood L_Cs P.τ P.t₀)
  have hGoodProb : (Fintype.card (VotingSample L_Cs P.t₀) : ℝ) / 2 ≤ (Good.card : ℝ) := by
    have h1 := prob_allTauGood_ge L_Cs hP.τ_pos hP.τ_le10 hδTauPos hP.t₀_tau
    have hℓR : (ℓ : ℝ) * (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤ P.δ₁ := by
      have hle : (ℓ : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓle
      have hmul := mul_le_mul_of_nonneg_right hle hδTauPos.le
      have hsimp : ((k : ℝ) + 1) * (P.δ₁ / (8 * ((k : ℝ) + 1))) = P.δ₁ / 8 := by field_simp
      linarith [hP.δ₁_pos]
    have hδ1lt : P.δ₁ ≤ 1 / 4 := hP.δ₁_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (VotingSample L_Cs P.t₀))]
  have hGoodPos : (0 : ℝ) < (Good.card : ℝ) := by
    have hcardPos : (0 : ℝ) < (Fintype.card (VotingSample L_Cs P.t₀) : ℝ) :=
      Nat.cast_pos.2 Fintype.card_pos
    linarith
  have hGoodNe : Good.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 hGoodPos)
  -- For every row `p`, pick an arbitrary empirical voting minimizer `choose p ω`.
  let choose (p : Fin nR) (ω : VotingSample L_Cs P.t₀) : EuclideanSpace ℝ (Fin k) :=
    Classical.choose (exists_voting_minimizer L_Cs hℓpos (fun q => A p q) P.t₀ ω)
  have hChoose : ∀ p ω, IsVotingMinimizer L_Cs hℓpos (fun q => A p q) P.t₀ ω (choose p ω) :=
    fun p ω => Classical.choose_spec (exists_voting_minimizer L_Cs hℓpos (fun q => A p q) P.t₀ ω)
  -- Project `u₃ p` onto `L_Cs.subspace (ℓ - 1)`: inner products with all `w₃ q` are preserved.
  let Ttop := L_Cs.subspace ⟨ℓ - 1, by omega⟩
  have hwMemTop : ∀ q : Fin nC, w₃ q ∈ Ttop := fun q => by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (L_C.cover.symm ▸ Finset.mem_univ q)
    exact L_Cs.subspace_mono (show j ≤ ⟨ℓ - 1, by omega⟩ by change j.val ≤ ℓ - 1; omega)
      (L_Cs.mem_subspace j q hj)
  have hBetaEqRow : ∀ (p : Fin nR) (y : EuclideanSpace ℝ (Fin k)),
      betaTotal L_Cs (fun q => A p q) y =
        (Finset.univ.filter fun q : Fin nC => ⟪y, w₃ q⟫_ℝ ≠ A p q).card := by
    intro p y
    rw [betaTotal_eq_sum]
    have hrew : (Finset.univ.filter fun q : Fin nC => ⟪y, w₃ q⟫_ℝ ≠ A p q).card =
        ∑ j : Fin ℓ, ((L_Cs.layer j).filter fun q => ⟪y, w₃ q⟫_ℝ ≠ A p q).card := by
      have hcov : Finset.univ.biUnion L_Cs.layer = (Finset.univ : Finset (Fin nC)) := L_C.cover
      rw [← hcov, Finset.filter_biUnion, Finset.card_biUnion]
      intro j₁ _ j₂ _ hne
      exact (L_Cs.disjoint hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hrew]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [betaLayer_eq_card_filter]
  have hProjBeta : ∀ p : Fin nR,
      betaTotal L_Cs (fun q => A p q) (Ttop.starProjection (u₃ p)) =
        (Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card := by
    intro p
    rw [hBetaEqRow]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hEq : ⟪Ttop.starProjection (u₃ p), w₃ q⟫_ℝ = ⟪u₃ p, w₃ q⟫_ℝ := by
      have horth : ⟪u₃ p - Ttop.starProjection (u₃ p), w₃ q⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).1
          (Submodule.sub_starProjection_mem_orthogonal (u₃ p)) _ (hwMemTop q)
      have hsp : u₃ p = Ttop.starProjection (u₃ p) + (u₃ p - Ttop.starProjection (u₃ p)) := by abel
      conv_rhs => rw [hsp]
      rw [inner_add_left, horth, add_zero]
    rw [hEq]
  -- Apply `voting_expected_error_le` to every row `p` and sum over `p : Fin nR`.
  have hRowExp : ∀ p : Fin nR,
      ∑ ω ∈ Good, (betaTotal L_Cs (fun q => A p q) (choose p ω) : ℝ) ≤
        (1 + P.ε₀) *
          ((Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card : ℝ) *
          (Good.card : ℝ) := by
    intro p
    have hV := voting_expected_error_le L_Cs hℓpos (fun q => A p q) (Ttop.starProjection (u₃ p))
      hP.δ₀_pos hP.δ₀_le hP.τ_pos.le (by linarith [hP.τ_lt_half, hP.δ₀_pos])
      (by linarith [hP.ε₀_pos] : 0 < P.ε₀ / 2)
      (Submodule.starProjection_apply_mem Ttop (u₃ p))
      (choose p) (hChoose p) hGoodProb (hP.t₀_vote4 ℓ hℓpos hℓle)
    rw [hProjBeta p] at hV
    have hτle : 1000 * P.τ / P.δ₀ ≤ P.ε₀ / 100 :=
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hP.τ_pos.le)
        (by linarith [hP.δ₀_pos]) (by linarith [hP.δ₀_pos])).trans hP.τ_budget
    have hcoeff : 1 + P.ε₀ / 2 + 1000 * P.τ / P.δ₀ ≤ 1 + P.ε₀ := by
      linarith [hP.ε₀_pos]
    have hnn : 0 ≤ ((Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card : ℝ) *
        (Good.card : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc ∑ ω ∈ Good, (betaTotal L_Cs (fun q => A p q) (choose p ω) : ℝ)
        ≤ (1 + P.ε₀ / 2 + 1000 * P.τ / P.δ₀) *
            (((Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card : ℝ) *
              (Good.card : ℝ)) := by linarith [hV]
      _ ≤ (1 + P.ε₀) *
            (((Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card : ℝ) *
              (Good.card : ℝ)) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = _ := by ring
  have hTotExp : ∑ ω ∈ Good,
      (l0Error A (fun p => (choose p ω).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
      (1 + P.ε₀) * (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) *
        (Good.card : ℝ) := by
    have hL : ∀ ω, (l0Error A (fun p => (choose p ω).ofLp) (fun q => (w₃ q).ofLp) : ℝ) =
        ∑ p : Fin nR, (betaTotal L_Cs (fun q => A p q) (choose p ω) : ℝ) := by
      intro ω
      have h1 := l0Error_eq_sum_rows A (fun p => choose p ω) w₃
      rw [h1, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [hBetaEqRow]
    simp_rw [hL]
    rw [Finset.sum_comm]
    calc ∑ p : Fin nR, ∑ ω ∈ Good, (betaTotal L_Cs (fun q => A p q) (choose p ω) : ℝ)
        ≤ ∑ p : Fin nR, ((1 + P.ε₀) *
            ((Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card : ℝ) *
            (Good.card : ℝ)) := Finset.sum_le_sum fun p _ => hRowExp p
      _ = (1 + P.ε₀) * (∑ p : Fin nR,
            ((Finset.univ.filter fun q : Fin nC => ⟪u₃ p, w₃ q⟫_ℝ ≠ A p q).card : ℝ)) *
            (Good.card : ℝ) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by rw [← Nat.cast_sum, ← l0Error_eq_sum_rows A u₃ w₃]
  obtain ⟨sCStar, hsCStarMem, hsCStarMin⟩ :=
    Finset.exists_min_image Good
      (fun ω => (l0Error A (fun p => (choose p ω).ofLp) (fun q => (w₃ q).ofLp) : ℝ)) hGoodNe
  have hMinErr : (l0Error A (fun p => (choose p sCStar).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
      (1 + P.ε₀) * (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) := by
    have h1 : (Good.card : ℝ) *
        (l0Error A (fun p => (choose p sCStar).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
        ((1 + P.ε₀) * (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ)) *
          (Good.card : ℝ) := by
      calc (Good.card : ℝ) *
            (l0Error A (fun p => (choose p sCStar).ofLp) (fun q => (w₃ q).ofLp) : ℝ)
          = ∑ _ω ∈ Good,
              (l0Error A (fun p => (choose p sCStar).ofLp) (fun q => (w₃ q).ofLp) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ Good,
              (l0Error A (fun p => (choose p ω).ofLp) (fun q => (w₃ q).ofLp) : ℝ) :=
            Finset.sum_le_sum fun ω hω => hsCStarMin ω hω
        _ ≤ _ := hTotExp
    exact le_of_mul_le_mul_right (by linarith) hGoodPos
  exact ⟨ℓ, hℓpos, hℓle, L_C, sCStar, fun p => choose p sCStar,
    (Finset.mem_filter.1 hsCStarMem).2, fun p => hChoose p sCStar, hMinErr⟩

/-- `(k, ε)`-only upper bound on the column alphabet sizes produced by the 4-phase PTAS
(independent of `nR` and `nC`). -/
noncomputable def ptasAlphabetBound (k : ℕ) (ε : ℝ) : ℕ :=
  alphabetSizeBound (mkPTASParams (max k 1) ε).ε₂ (max k 1)

/-- `(k, ε)`-only per-layer voting sample count for the 4-phase PTAS
(independent of `nR` and `nC`). -/
noncomputable def ptasSampleBound (k : ℕ) (ε : ℝ) : ℕ :=
  (mkPTASParams (max k 1) ε).t₀

/-- **Theorem `thm:main` (`main.tex:209–214`, full structural voting form)**: for `nR, nC, k ≥ 1`,
`ε > 0`, and matrix `A ∈ ℝ^{nR × nC}`, there exist:
- `(k, ε)`-bounded column alphabets `alphC q` of size at most `ptasAlphabetBound k ε` (independent
  of `nR, nC`),
- column vectors `w q` drawn from `alphC q` with a `LayerDecomposition` `L_C` into `0 < ℓ ≤ k + 1`
  layers,
- a `τ`-good sample `sC : VotingSample (L_C.toLayerSystem _) (ptasSampleBound k ε)`, and
- row vectors `u p` computed strictly as empirical voting minimizers against `sC`,
such that `(l0Error A u w : ℝ) ≤ (1 + ε) * (l0Opt A k : ℝ)`. -/
theorem exists_multiplicative_l0_approx_voting {nR nC k : ℕ} (hnR : 1 ≤ nR) (hnC : 1 ≤ nC)
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin nR) (Fin nC) ℝ) :
    let P := mkPTASParams k ε
    have hP : P.Valid k ε := mkPTASParams_valid hk hε
    ∃ (alphC : Fin nC → Finset (Fin k → ℝ))
      (w : Fin nC → EuclideanSpace ℝ (Fin k))
      (ℓ : ℕ) (hℓpos : 0 < ℓ) (_hℓle : ℓ ≤ k + 1)
      (L_C : LayerDecomposition w P.δ₀ ℓ)
      (sC : VotingSample (L_C.toLayerSystem hP.decay) (ptasSampleBound k ε))
      (u : Fin nR → EuclideanSpace ℝ (Fin k)),
      (∀ q, (alphC q).card ≤ ptasAlphabetBound k ε) ∧
      (∀ q, (w q).ofLp ∈ alphC q) ∧
      AllTauGood (L_C.toLayerSystem hP.decay) P.τ (ptasSampleBound k ε) sC ∧
      (∀ p, IsVotingMinimizer (L_C.toLayerSystem hP.decay) hℓpos (fun q => A p q)
        (ptasSampleBound k ε) sC (u p)) ∧
      (l0Error A (fun p => (u p).ofLp) (fun q => (w q).ofLp) : ℝ) ≤
        (1 + ε) * (l0Opt A k : ℝ) := by
  classical
  intro P hP
  have hmax : max k 1 = k := max_eq_left hk
  have hSampEq : ptasSampleBound k ε = P.t₀ := by simp [ptasSampleBound, P, hmax]
  have hAlphEq : ptasAlphabetBound k ε = alphabetSizeBound P.ε₂ k := by
    simp [ptasAlphabetBound, P, hmax]
  obtain ⟨Uopt, Wopt, hOptEq⟩ := exists_l0Error_eq_l0Opt A k
  let uStar : Fin nR → EuclideanSpace ℝ (Fin k) := fun p => WithLp.toLp 2 (Uopt p)
  let wStar : Fin nC → EuclideanSpace ℝ (Fin k) := fun q => WithLp.toLp 2 (Wopt q)
  have hErrOpt : l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) = l0Opt A k := hOptEq
  -- Obtain `(alphC, u₃, w₃)` with `l0Error A u₃ w₃ ≤ (1 + P.ε₀) * l0Opt A k`.
  have hPhase3 : ∃ (alphC : Fin nC → Finset (Fin k → ℝ))
      (u₃ : Fin nR → EuclideanSpace ℝ (Fin k)) (w₃ : Fin nC → EuclideanSpace ℝ (Fin k)),
      (∀ q, (alphC q).card ≤ alphabetSizeBound P.ε₂ k) ∧
      (∀ q, (w₃ q).ofLp ∈ alphC q) ∧
      (l0Error A (fun p => (u₃ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
        (1 + P.ε₀) * (l0Opt A k : ℝ) := by
    by_cases hzero : l0Opt A k = 0
    · refine ⟨fun q => {(wStar q).ofLp}, uStar, wStar, fun _ => by
          simpa using one_le_alphabetSizeBound P.ε₂ k,
        fun _ => Finset.mem_singleton_self _, ?_⟩
      rw [hErrOpt, hzero, Nat.cast_zero, mul_zero]
    · have hoptPos : 0 < l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) := by
        rw [hErrOpt]; exact Nat.pos_of_ne_zero hzero
      obtain ⟨ℓR, _hℓRpos, hℓRle, ⟨L_R⟩⟩ :=
        exists_layer_decomposition hnR hk uStar hP.δ₀_pos.le (by linarith [hP.decay])
      obtain ⟨ℓC, _hℓCpos, hℓCle, ⟨L_C⟩⟩ :=
        exists_layer_decomposition hnC hk wStar hP.δ₀_pos.le (by linarith [hP.decay])
      obtain ⟨_alphR, alphC, u₃, w₃, _, hCardC, _, hMemC, hErr3⟩ :=
        exists_phase3_alphabet_solution hP A uStar wStar L_R L_C hℓRle hℓCle hoptPos
      rw [hErrOpt] at hErr3
      exact ⟨alphC, u₃, w₃, hCardC, hMemC, hErr3⟩
  obtain ⟨alphC, u₃, w₃, hCardC, hMemC, hErr3⟩ := hPhase3
  obtain ⟨ℓ, hℓpos, hℓle, L_C, sC, u₄, hsCG, hu₄Min, hErr4⟩ :=
    exists_phase4_voted_solution hnC hk hP A u₃ w₃
  have hFinal : (l0Error A (fun p => (u₄ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
      (1 + ε) * (l0Opt A k : ℝ) := by
    have h1 : (l0Error A (fun p => (u₄ p).ofLp) (fun q => (w₃ q).ofLp) : ℝ) ≤
        (1 + P.ε₀) ^ 2 * (l0Opt A k : ℝ) := by
      calc _ ≤ (1 + P.ε₀) * ((1 + P.ε₀) * (l0Opt A k : ℝ)) :=
            hErr4.trans (mul_le_mul_of_nonneg_left hErr3 (by linarith [hP.ε₀_pos]))
        _ = (1 + P.ε₀) ^ 2 * (l0Opt A k : ℝ) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hP.sq_le (Nat.cast_nonneg _))
  rw [hSampEq, hAlphEq]
  exact ⟨alphC, w₃, ℓ, hℓpos, hℓle, L_C, sC, u₄, hCardC, hMemC, hsCG, hu₄Min, hFinal⟩

/-- **Theorem `thm:main` (`main.tex:209–214`)**: for every `nR, nC, k : ℕ`, `ε > 0`, and matrix
`A ∈ ℝ^{nR × nC}`, there exist rank-`k` factors `U, W` achieving a `(1 + ε)`-multiplicative
approximation to `l0Opt A k` (computed by the 4-phase voting PTAS whenever `nR, nC, k ≥ 1`). -/
theorem exists_multiplicative_l0_approx {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ) :
    ∃ (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ),
      (l0Error A U W : ℝ) ≤ (1 + ε) * (l0Opt A k : ℝ) := by
  by_cases hpos : 1 ≤ nR ∧ 1 ≤ nC ∧ 1 ≤ k
  · obtain ⟨_, w, _, _, _, _, _, u, _, _, _, _, hErr⟩ :=
      exists_multiplicative_l0_approx_voting hpos.1 hpos.2.1 hpos.2.2 hε A
    exact ⟨fun p => (u p).ofLp, fun q => (w q).ofLp, hErr⟩
  · obtain ⟨U, W, hOpt⟩ := exists_l0Error_eq_l0Opt A k
    refine ⟨U, W, ?_⟩
    rw [hOpt]
    have hnn : (0 : ℝ) ≤ (l0Opt A k : ℝ) := Nat.cast_nonneg _
    nlinarith

end Papers.arxiv_2311_00892
