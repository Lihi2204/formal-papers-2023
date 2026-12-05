module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Sign.Basic
public import Papers.arxiv_2304_09978.BetterResponse
public import Papers.arxiv_2304_09978.TwoByTwoEmbedding

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# The 2x2 Best-Response-Invariant Fundamental Set, Digraphs, Measures, and Distances

Formalizes Section 6, Tables 3–4, and Figure 4 of `arXiv:2304.09978v1` (lines 962–1378):
81 ternary games (`Ternary2x2`), 15 $D_4$ classes (`FundamentalClass`), best-response digraphs,
Table 3 & Figure 4 errata, Lebesgue basin areas, and Table 4 $L_1$ distances.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

open Convexity GameTheory MeasureTheory
open Real (pi sin cos sqrt arctan2 sin_pi_div_four cos_pi_div_four sin_pi_div_two cos_pi_div_two
  sin_pi_sub cos_pi_sub sin_neg cos_neg sin_sub_pi)
open Set (Icc Ioo univ mem_Icc mem_insert_iff mem_singleton_iff)

private theorem fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-! ### 1. 81 Ternary Games and Per-Strategy-Scale Reduction -/

/-- Canonical 4-tuple of best-response preference signs `(s1A, s1B, s2A, s2B)`. -/
abbrev Ternary2x2 : Type := SignType × SignType × SignType × SignType
/-- Canonical $2\times 2$ game with entries in `{-1, 0, 1}` representing `t : Ternary2x2`. -/
def ternaryPayoff (t : Ternary2x2) : Game2x2 :=
  ofMatrices2x2 (Matrix.of ![![(t.1 : ℝ), (t.2.1 : ℝ)], ![-(t.1 : ℝ), -(t.2.1 : ℝ)]])
    (Matrix.of ![![(t.2.2.1 : ℝ), -(t.2.2.1 : ℝ)], ![(t.2.2.2 : ℝ), -(t.2.2.2 : ℝ)]])
private theorem ternaryPayoff_val (t : Ternary2x2) (a : Fin 2 → Fin 2) :
    ternaryPayoff t 0 a = (if a 0 = 0 then 1 else -1) * (if a 1 = 0 then t.1 else t.2.1) ∧
    ternaryPayoff t 1 a = (if a 1 = 0 then 1 else -1) * (if a 0 = 0 then t.2.2.1 else t.2.2.2) := by
  rcases fin2_eq (a 0) with h0 | h0 <;> rcases fin2_eq (a 1) with h1 | h1 <;>
    simp [ternaryPayoff, h0, h1]
/-- Extract the ternary preference sign 4-tuple of any $2\times 2$ game. -/
noncomputable def ternaryOfGame (G : Game2x2) : Ternary2x2 :=
  (SignType.sign (diff1A G), SignType.sign (diff1B G),
   SignType.sign (diff2A G), SignType.sign (diff2B G))
private theorem diff_vals (G : Game2x2) : diff1A G = G 0 (mkProfile2x2 0 0) -
    G 0 (mkProfile2x2 1 0) ∧ diff1B G = G 0 (mkProfile2x2 0 1) - G 0 (mkProfile2x2 1 1) ∧
    diff2A G = G 1 (mkProfile2x2 0 0) - G 1 (mkProfile2x2 0 1) ∧
    diff2B G = G 1 (mkProfile2x2 1 0) - G 1 (mkProfile2x2 1 1) := ⟨rfl, rfl, rfl, rfl⟩
/-- There are `81` ternary $2\times 2$ preference profiles. -/
theorem card_ternary2x2 : Fintype.card Ternary2x2 = 81 := by decide
/-- Exactly `64` of the `81` ternary games are nontrivial for both players. -/
theorem card_ternary2x2_nontrivial : (Finset.univ.filter fun t : Ternary2x2 ↦
    (t.1 ≠ 0 ∨ t.2.1 ≠ 0) ∧ (t.2.2.1 ≠ 0 ∨ t.2.2.2 ≠ 0)).card = 64 := by decide
/-- Exactly `16` of the `81` ternary games are partially trivial. -/
theorem card_ternary2x2_partiallyTrivial : (Finset.univ.filter fun t : Ternary2x2 ↦
    xor (t.1 = 0 ∧ t.2.1 = 0) (t.2.2.1 = 0 ∧ t.2.2.2 = 0)).card = 16 := by decide
/-- Exactly `1` of the `81` ternary games is completely trivial. -/
theorem card_ternary2x2_trivial : (Finset.univ.filter fun t : Ternary2x2 ↦
    t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0).card = 1 := by decide
/-- Opponent per-strategy positive scale factors normalizing `centerPayoff G` to `ternaryPayoff`. -/
noncomputable def ternaryScale (G : Game2x2) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => if diff2A G = 0 then 1 else 2 / |diff2A G|
  | 0, 1 => if diff2B G = 0 then 1 else 2 / |diff2B G|
  | 1, 0 => if diff1A G = 0 then 1 else 2 / |diff1A G|
  | 1, 1 => if diff1B G = 0 then 1 else 2 / |diff1B G|
/-- Every entry of `ternaryScale G` is strictly positive. -/
theorem ternaryScale_pos (G : Game2x2) (p x : Fin 2) : 0 < ternaryScale G p x := by
  fin_cases p <;> fin_cases x <;> dsimp only [ternaryScale] <;> split_ifs <;> positivity
private theorem upd_profile (p : Fin 2) (a : Fin 2 → Fin 2) (x : Fin 2) : Function.update a p x =
    if p = 0 then mkProfile2x2 x (a 1) else mkProfile2x2 (a 0) x := by
  ext k; fin_cases p <;> fin_cases k <;> rfl
/-- Centering `G` and scaling by `ternaryScale G` produces `ternaryPayoff (ternaryOfGame G)`. -/
theorem perStrategyScalePayoff_center_eq_ternaryPayoff (G : Game2x2) :
    perStrategyScalePayoff (fun p a ↦ centerPayoff G p a) (ternaryScale G) =
      ternaryPayoff (ternaryOfGame G) := by
  have hs (r : ℝ) : (if r = 0 then 1 else 2 / |r|) * (r / 2) = (SignType.sign r : ℝ) := by
    by_cases hr : r = 0; · simp [hr]
    rcases lt_or_gt_of_ne hr with h | h <;> [rw [sign_neg h, SignType.coe_neg_one, abs_of_neg h];
      rw [sign_pos h, SignType.coe_one, abs_of_pos h]] <;> (rw [ite_eq_right hr]; field_simp [hr])
  have hc (p : Fin 2) (a : Fin 2 → Fin 2) : centerPayoff G p a = if p = 0 then
      (if a 0 = 0 then 1 else -1) * ((if a 1 = 0 then diff1A G else diff1B G) / 2)
    else (if a 1 = 0 then 1 else -1) * ((if a 0 = 0 then diff2A G else diff2B G) / 2) := by
    have heta : mkProfile2x2 (a 0) (a 1) = a := by ext k; fin_cases k <;> rfl
    rcases fin2_eq p with rfl | rfl <;> rcases fin2_eq (a 0) with h0 | h0 <;> rcases fin2_eq (a 1)
      with h1 | h1 <;> simp only [centerPayoff_apply, playerMean_apply, Fintype.card_fin,
        Nat.cast_ofNat, Fin.sum_univ_two, upd_profile, diff_vals, h0, h1, ↓reduceIte,
        one_ne_zero] <;> (nth_rw 1 [← heta]; rw [h0, h1]; ring)
  ext p a; rw [perStrategyScalePayoff_apply, oppScaleProd_apply]; rcases fin2_eq p with rfl | rfl
  · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide, Finset.prod_singleton, hc]
    rcases fin2_eq (a 1) with h1 | h1 <;> simp only [(ternaryPayoff_val _ a).1, h1, ↓reduceIte,
      one_ne_zero, ternaryScale, ternaryOfGame] <;> rw [mul_left_comm, hs]
  · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} from by decide, Finset.prod_singleton, hc]
    rcases fin2_eq (a 0) with h0 | h0 <;> simp only [(ternaryPayoff_val _ a).2, h0, ↓reduceIte,
      one_ne_zero, ternaryScale, ternaryOfGame] <;> rw [mul_left_comm, hs]
/-- Every $2\times 2$ game `G` is better-response invariant to `ternaryPayoff (ternaryOfGame G)`. -/
theorem isBetterResponseInvariant_ternaryOfGame (G : Game2x2) :
    IsBetterResponseInvariant G (ternaryPayoff (ternaryOfGame G)) :=
  IsBetterResponseInvariant.trans (fun _ _ _ _ ↦ by simp [centerPayoff_apply])
    (perStrategyScalePayoff_center_eq_ternaryPayoff G ▸
      isBetterResponseInvariant_perStrategyScalePayoff _ (ternaryScale_pos G))
private theorem center_scale_eq (G : Game2x2) : ∃ b, perStrategyScalePayoff
    (fun p a ↦ affineTransform G (fun _ ↦ 1) b p a) (ternaryScale G) =
      ternaryPayoff (ternaryOfGame G) :=
  let b : (p : Fin 2) → ({j // j ≠ p} → Fin 2) → ℝ :=
    fun p r ↦ -playerMean G p fun k ↦ if h : k = p then 0 else r ⟨k, h⟩
  ⟨b, (show affineTransform G (fun _ ↦ 1) b = centerPayoff G by
    ext p a; simp only [affineTransform_apply, one_mul, centerPayoff_apply, b, sub_eq_add_neg]
    congr 2; rw [← playerMean_update_self G p a 0]; congr 1; ext k; by_cases h : k = p <;> simp [h])
    ▸ perStrategyScalePayoff_center_eq_ternaryPayoff G⟩
/-- Exact correlated equilibria are preserved under `ternaryOfGame`. -/
theorem isCorrelatedEquilibrium_ternaryOfGame_iff (G : Game2x2)
    (σ : StdSimplex ℝ (Fin 2 → Fin 2)) : IsCorrelatedEquilibrium (ternaryPayoff (ternaryOfGame G))
      (perStrategyScaleDist σ (ternaryScale G) (ternaryScale_pos G)) ↔
      IsCorrelatedEquilibrium G σ :=
  ((center_scale_eq G).choose_spec ▸ isCorrelatedEquilibrium_perStrategyScale_iff _ σ
      (ternaryScale_pos G)).trans (isCorrelatedEquilibrium_affineTransform_iff fun _ ↦ zero_lt_one)
/-- Exact mixed Nash equilibria are preserved under `ternaryOfGame`. -/
theorem isMixedNashEquilibrium_ternaryOfGame_iff (G : Game2x2)
    (μ : Fin 2 → StdSimplex ℝ (Fin 2)) : IsMixedNashEquilibrium (ternaryPayoff (ternaryOfGame G))
      (perStrategyScaleMarginals μ (ternaryScale G) (ternaryScale_pos G)) ↔
      IsMixedNashEquilibrium G μ :=
  ((center_scale_eq G).choose_spec ▸ isMixedNashEquilibrium_perStrategyScale_iff _ μ
      (ternaryScale_pos G)).trans (isMixedNashEquilibrium_affineTransform_iff fun _ ↦ zero_lt_one)
/-- Approximate correlated equilibria are preserved with scaled tolerances via `ternaryOfGame`. -/
theorem isEpsCE_ternaryOfGame_iff (G : Game2x2) (σ : StdSimplex ℝ (Fin 2 → Fin 2))
    (ε : Fin 2 → Fin 2 → ℝ) : IsEpsCE (ternaryPayoff (ternaryOfGame G))
      (perStrategyScaleDist σ (ternaryScale G) (ternaryScale_pos G))
      (fun p a'' ↦ ε p a'' / (perStrategyScaleZ σ (ternaryScale G) * ternaryScale G p a'')) ↔
      IsEpsCE G σ ε :=
  ((center_scale_eq G).choose_spec ▸ isEpsCE_perStrategyScale_iff _ σ
    (ternaryScale_pos G) ε).trans <| by
    simpa only [one_mul] using isEpsCE_affineTransform_iff (G := G) (s := fun _ ↦ 1)
      (b := (center_scale_eq G).choose) (σ := σ) (ε := ε) (fun _ ↦ zero_lt_one)
/-- Approximate mixed Nash equilibria are preserved with scaled tolerances via `ternaryOfGame`. -/
theorem isEpsNE_ternaryOfGame_iff (G : Game2x2) (μ : Fin 2 → StdSimplex ℝ (Fin 2))
    (ε : Fin 2 → Fin 2 → ℝ) : IsEpsNE (ternaryPayoff (ternaryOfGame G))
      (perStrategyScaleMarginals μ (ternaryScale G) (ternaryScale_pos G)) (fun p a'' ↦ ε p a'' /
        (perStrategyScaleZ (productStdSimplex μ) (ternaryScale G) * ternaryScale G p a'')) ↔
      IsEpsNE G μ ε :=
  ((center_scale_eq G).choose_spec ▸ isEpsNE_perStrategyScale_iff _ μ
    (ternaryScale_pos G) ε).trans <| by
    simpa only [one_mul] using isEpsNE_affineTransform_iff (G := G) (s := fun _ ↦ 1)
      (b := (center_scale_eq G).choose) (μ := μ) (ε := ε) (fun _ ↦ zero_lt_one)

/-! ### 2. The 15 Fundamental Classes and Exact D_4 Orbit Partition -/

/-- The 15 best-response-invariant fundamental $2\times 2$ game classes (Table 3). -/
inductive FundamentalClass : Type
  | dominant | coordination | cycle | samaritan | hazard | safety | aidos | picnic
  | daredevil | fossick | heist | ignorance | horseplay | dress | null
  deriving DecidableEq, Repr
instance : Fintype FundamentalClass := ⟨⟨{.dominant, .coordination, .cycle, .samaritan, .hazard,
  .safety, .aidos, .picnic, .daredevil, .fossick, .heist, .ignorance, .horseplay, .dress, .null},
  by decide⟩, fun c ↦ by cases c <;> simp⟩
/-- Whether `c` belongs to the 11 nontrivial fundamental classes. -/
def FundamentalClass.isNontrivial : FundamentalClass → Bool
  | .ignorance | .horseplay | .dress | .null => false | _ => true
/-- Whether `c` belongs to the 3 partially trivial fundamental classes. -/
def FundamentalClass.isPartiallyTrivial : FundamentalClass → Bool
  | .ignorance | .horseplay | .dress => true | _ => false
/-- Whether `c` is the completely trivial `null` class. -/
def FundamentalClass.isTrivial : FundamentalClass → Bool | .null => true | _ => false
/-- Whether the canonical game of `c` is symmetric under player permutation (Table 3 col `S`). -/
def FundamentalClass.isSymmetric : FundamentalClass → Bool
  | .dominant | .coordination | .daredevil | .fossick | .null => true | _ => false
/-- Borm's (1987) numerical class index `1..15` (Table 3 col `B`). -/
def FundamentalClass.bormNumber : FundamentalClass → Fin 16
  | .dominant => 5 | .coordination => 14 | .cycle => 15 | .samaritan => 8 | .hazard => 13
  | .safety => 12 | .aidos => 7 | .picnic => 6 | .daredevil => 11 | .fossick => 9 | .heist => 10
  | .ignorance => 2 | .horseplay => 4 | .dress => 3 | .null => 1
/-- Number of best-response indifferences in `c` (Table 3 col `I`). -/
def FundamentalClass.indifferenceCount : FundamentalClass → Fin 5
  | .dominant | .coordination | .cycle | .samaritan => 0
  | .hazard | .safety | .aidos | .picnic => 1 | .dress => 3 | .null => 4 | _ => 2
/-- Canonical ternary representative of each fundamental class (Table 3 col `G`). -/
def canonicalTernary : FundamentalClass → Ternary2x2
  | .dominant => (1, 1, 1, 1) | .coordination => (1, -1, 1, -1) | .cycle => (1, -1, -1, 1)
  | .samaritan => (1, -1, 1, 1) | .hazard => (1, -1, 0, 1) | .safety => (1, -1, 1, 0)
  | .aidos => (1, 1, 0, 1) | .picnic => (1, 0, 1, 1) | .daredevil => (0, 1, 0, 1)
  | .fossick => (1, 0, 1, 0) | .heist => (1, 0, 0, 1) | .ignorance => (1, 1, 0, 0)
  | .horseplay => (1, -1, 0, 0) | .dress => (1, 0, 0, 0) | .null => (0, 0, 0, 0)
/-- Canonical $2\times 2$ game representative of fundamental class `c`. -/
def fundamentalGame (c : FundamentalClass) : Game2x2 := ternaryPayoff (canonicalTernary c)
/-- Eight-element $D_4$ symmetry group action on `Ternary2x2` (strategy and player swaps). -/
def permTernary (k : Fin 8) (t : Ternary2x2) : Ternary2x2 :=
  let t' : Ternary2x2 := match k.val % 4 with
    | 0 => t | 1 => (-t.1, -t.2.1, t.2.2.2, t.2.2.1)
    | 2 => (t.2.1, t.1, -t.2.2.1, -t.2.2.2) | _ => (-t.2.1, -t.1, -t.2.2.2, -t.2.2.1)
  if k.val < 4 then t' else (t'.2.2.1, t'.2.2.2, t'.1, t'.2.1)
/-- Vertex permutation on `Fin 2 × Fin 2` induced by $D_4$ element `k : Fin 8`. -/
def permTernaryVertexEquiv (k : Fin 8) : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
  let s := Equiv.swap (0 : Fin 2) 1
  let f : Fin 8 → Fin 2 × Fin 2 → Fin 2 × Fin 2
    | 0, (i, j) => (i, j) | 1, (i, j) => (s i, j) | 2, (i, j) => (i, s j) | 3, (i, j) => (s i, s j)
    | 4, (i, j) => (j, i) | 5, (i, j) => (j, s i) | 6, (i, j) => (s j, i) | _, (i, j) => (s j, s i)
  ⟨f k, f (![0, 1, 2, 3, 4, 6, 5, 7] k), fun ⟨i, j⟩ ↦ by revert k i j; decide,
    fun ⟨i, j⟩ ↦ by revert k i j; decide⟩
/-- Applying `permTernary k` corresponds to permuting players and strategies in `ternaryPayoff`. -/
theorem ternaryPayoff_permTernary_eq (k : Fin 8) (t : Ternary2x2) (p : Fin 2) (a : Fin 2 → Fin 2) :
    ternaryPayoff (permTernary k t) p a = ternaryPayoff t (if k.val < 4 then p else
      Equiv.swap 0 1 p) (mkProfile2x2 ((permTernaryVertexEquiv k).symm (a 0, a 1)).1
        ((permTernaryVertexEquiv k).symm (a 0, a 1)).2) := by
  rcases fin2_eq (a 0) with h0 | h0 <;> rcases fin2_eq (a 1) with h1 | h1 <;> fin_cases k <;>
    fin_cases p <;> simp [permTernary, permTernaryVertexEquiv, ternaryPayoff, h0, h1]
/-- Player-symmetry flag `FundamentalClass.isSymmetric` matches `IsPermInvariant`. -/
theorem fundamentalGame_isSymmetric_iff (c : FundamentalClass) :
    IsPermInvariant (fundamentalGame c) ↔ c.isSymmetric = true := by
  have hc : c.isSymmetric = true ↔ (canonicalTernary c).1 = (canonicalTernary c).2.2.1 ∧
      (canonicalTernary c).2.1 = (canonicalTernary c).2.2.2 := by revert c; decide
  have hinj {s₁ s₂ : SignType} (e : (s₁ : ℝ) = (s₂ : ℝ)) : s₁ = s₂ := by
    cases s₁ <;> cases s₂ <;> first | rfl | norm_num at e
  rw [isPermInvariant_iff, hc]; refine ⟨fun h ↦ ⟨hinj ?_, hinj ?_⟩, fun ⟨e1, e2⟩ σ i x ↦ ?_⟩
  · simpa [fundamentalGame, ternaryPayoff, permuteProfile_apply] using
      h (Equiv.swap 0 1) 0 (mkProfile2x2 0 0)
  · simpa [fundamentalGame, ternaryPayoff, permuteProfile_apply] using
      h (Equiv.swap 0 1) 0 (mkProfile2x2 1 0)
  · rcases (by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) σ with rfl | rfl <;>
      [simp; (rcases fin2_eq (x 0) with x0 | x0 <;> rcases fin2_eq (x 1) with x1 | x1 <;>
        rcases fin2_eq i with rfl | rfl <;>
        simp [fundamentalGame, ternaryPayoff, permuteProfile_apply, x0, x1, e1, e2])]
private theorem permTernary_trans_exists (t : Ternary2x2) (a b : Fin 8) :
    ∃ m : Fin 8, permTernary m (permTernary a t) = permTernary b t := by revert t a b; decide
/-- Every ternary game lies in the $D_4$ orbit of at least one canonical class. -/
theorem exists_permTernary_canonical (t : Ternary2x2) :
    ∃ c : FundamentalClass, ∃ k : Fin 8, permTernary k t = canonicalTernary c := by revert t; decide
/-- The 15 canonical ternary classes have pairwise disjoint $D_4$ orbits. -/
theorem canonicalTernary_orbit_unique (c₁ c₂ : FundamentalClass)
    (h : ∃ k : Fin 8, permTernary k (canonicalTernary c₁) = canonicalTernary c₂) : c₁ = c₂ := by
  revert c₁ c₂ h; decide
/-- Every $2\times 2$ game belongs to a unique fundamental class modulo $D_4$. -/
theorem existsUnique_fundamentalClass_of_game (G : Game2x2) :
    ∃! c : FundamentalClass, ∃ k : Fin 8, permTernary k (ternaryOfGame G) = canonicalTernary c :=
  let ⟨c, k, hc⟩ := exists_permTernary_canonical (ternaryOfGame G)
  ⟨c, ⟨k, hc⟩, fun _ ⟨k', hc'⟩ ↦ let ⟨m, hm⟩ := permTernary_trans_exists (ternaryOfGame G) k k'
    (canonicalTernary_orbit_unique c _ ⟨m, by rw [← hc, hm, hc']⟩).symm⟩

/-! ### 3. Best-Response Directed Graph and Isomorphism Classification -/

/-- Best-response directed graph on strategy profiles `Fin 2 × Fin 2` of `G : Game2x2`. -/
def bestResponseDigraph (G : Game2x2) : Digraph (Fin 2 × Fin 2) where
  Adj u v := (u.2 = v.2 ∧ u.1 ≠ v.1 ∧ G 0 (mkProfile2x2 u.1 u.2) < G 0 (mkProfile2x2 v.1 v.2))
    ∨ (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ G 1 (mkProfile2x2 u.1 u.2) < G 1 (mkProfile2x2 v.1 v.2))
private def ternaryDigraph (t : Ternary2x2) : Digraph (Fin 2 × Fin 2) where
  Adj u v := (u.2 = v.2 ∧ u.1 ≠ v.1 ∧ (if u.1 = 0 then (if u.2 = 0 then t.1 else t.2.1) = -1
    else (if u.2 = 0 then t.1 else t.2.1) = 1)) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ (if u.2 = 0 then
      (if u.1 = 0 then t.2.2.1 else t.2.2.2) = -1 else (if u.1 = 0 then t.2.2.1 else t.2.2.2) = 1))
private instance instDecidableTernaryDigraph (t : Ternary2x2) :
    DecidableRel (ternaryDigraph t).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable ((_ = _ ∧ _ ≠ _ ∧ _) ∨ (_ = _ ∧ _ ≠ _ ∧ _))
private theorem bestResponseDigraph_ternaryPayoff_eq (t : Ternary2x2) :
    bestResponseDigraph (ternaryPayoff t) = ternaryDigraph t := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  have sn {s : SignType} : (s : ℝ) < -(s : ℝ) ↔ s = -1 := by cases s <;> norm_num
  have sp {s : SignType} : -(s : ℝ) < (s : ℝ) ↔ s = 1 := by cases s <;> norm_num
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp [bestResponseDigraph,
    ternaryDigraph, (ternaryPayoff_val _ _).1, (ternaryPayoff_val _ _).2, sn, sp]
/-- `G` and its ternary reduction `ternaryPayoff (ternaryOfGame G)` induce identical digraphs. -/
theorem bestResponseDigraph_eq_bestResponseDigraph_ternaryOfGame (G : Game2x2) :
    bestResponseDigraph G = bestResponseDigraph (ternaryPayoff (ternaryOfGame G)) := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩; rw [bestResponseDigraph_ternaryPayoff_eq]
  have h1 (x y : ℝ) : x < y ↔ SignType.sign (y - x) = 1 := by rw [sign_eq_one_iff, sub_pos]
  have h2 (x y : ℝ) : x < y ↔ SignType.sign (x - y) = -1 := by rw [sign_eq_neg_one_iff, sub_lt_zero]
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp only
    [bestResponseDigraph, ternaryDigraph, ternaryOfGame, diff_vals, Fin.isValue, Fin.zero_eta,
     Fin.mk_one, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_self, one_ne_zero,
     zero_ne_one, not_false_eq_true, true_and, false_or, or_false] <;>
    first | exact h1 _ _ | exact h2 _ _
/-- $D_4$ symmetry `permTernary k` induces an isomorphism of best-response digraphs. -/
theorem bestResponseDigraph_permTernary_iso (k : Fin 8) (t : Ternary2x2) :
    Nonempty ((bestResponseDigraph (ternaryPayoff t)).Iso
      (bestResponseDigraph (ternaryPayoff (permTernary k t)))) := by
  rw [bestResponseDigraph_ternaryPayoff_eq, bestResponseDigraph_ternaryPayoff_eq]
  exact ⟨⟨permTernaryVertexEquiv k, (by decide : ∀ (k : Fin 8) (t : Ternary2x2) u v,
    (ternaryDigraph (permTernary k t)).Adj (permTernaryVertexEquiv k u)
      (permTernaryVertexEquiv k v) ↔ (ternaryDigraph t).Adj u v) k t _ _⟩⟩
private def digraphSig (D : Digraph (Fin 2 × Fin 2)) [DecidableRel D.Adj] :
    ℕ × Bool × Bool × Bool :=
  ((Finset.univ.filter fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ D.Adj p.1 p.2).card,
   decide (∃ v, (Finset.univ.filter fun w ↦ D.Adj v w).card = 2),
   decide (∃ a b c, D.Adj a b ∧ D.Adj b c),
   decide (∃ a b c d, D.Adj a b ∧ D.Adj b c ∧ D.Adj c d))
private theorem digraphSig_eq_of_iso {D₁ D₂ : Digraph (Fin 2 × Fin 2)} [DecidableRel D₁.Adj]
    [DecidableRel D₂.Adj] (e : D₁.Iso D₂) : digraphSig D₁ = digraphSig D₂ := by
  have fc {α : Type} [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
      (f : α ≃ α) (h : ∀ x, p x ↔ q (f x)) : (Finset.univ.filter p).card =
      (Finset.univ.filter q).card := by
    simp_rw [← Fintype.card_subtype]; exact Fintype.card_congr (.subtypeEquiv f h)
  have he {a b} : D₁.Adj a b ↔ D₂.Adj (e.toEquiv a) (e.toEquiv b) := e.map_rel_iff.symm
  have ex {p q} [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q (e.toEquiv x)) :
      decide (∃ x, p x) = decide (∃ x, q x) := decide_eq_decide.mpr (e.toEquiv.exists_congr h)
  dsimp only [digraphSig]; simp only [Prod.mk.injEq]
  exact ⟨fc (.prodCongr e.toEquiv e.toEquiv) fun _ ↦ he,
    ex fun _ ↦ by rw [fc e.toEquiv (q := D₂.Adj _) fun _ ↦ he],
    ex fun _ ↦ e.toEquiv.exists_congr fun _ ↦ e.toEquiv.exists_congr fun _ ↦ and_congr he he,
    ex fun _ ↦ e.toEquiv.exists_congr fun _ ↦ e.toEquiv.exists_congr fun _ ↦
      e.toEquiv.exists_congr fun _ ↦ and_congr he (and_congr he he)⟩
/-- All 11 nontrivial fundamental classes have pairwise non-isomorphic best-response digraphs. -/
theorem fundamentalGame_nontrivial_digraphIso_iff {c₁ c₂ : FundamentalClass}
    (h₁ : c₁.isNontrivial = true) (h₂ : c₂.isNontrivial = true) :
    Nonempty ((bestResponseDigraph (fundamentalGame c₁)).Iso
      (bestResponseDigraph (fundamentalGame c₂))) ↔ c₁ = c₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨RelIso.refl _⟩⟩
  simp_rw [fundamentalGame, bestResponseDigraph_ternaryPayoff_eq] at e
  exact (by decide : ∀ x y : FundamentalClass, x.isNontrivial = true → y.isNontrivial = true →
    digraphSig (ternaryDigraph (canonicalTernary x)) =
      digraphSig (ternaryDigraph (canonicalTernary y)) → x = y) c₁ c₂ h₁ h₂ (digraphSig_eq_of_iso e)
/-- As unlabeled digraphs on `Fin 2 × Fin 2`, `ignorance` and `horseplay` are isomorphic. -/
theorem ignorance_digraphIso_horseplay :
    Nonempty ((bestResponseDigraph (fundamentalGame .ignorance)).Iso
      (bestResponseDigraph (fundamentalGame .horseplay))) := by
  simp_rw [fundamentalGame, bestResponseDigraph_ternaryPayoff_eq]
  let f : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun (i, j) ↦ if j = 0 then (i, 0) else (1 - i, 1)
  exact ⟨⟨⟨f, f, by decide, by decide⟩, by decide⟩⟩
/-- Grid-square Hamming-1 adjacency on the $2\times 2$ strategy grid `Fin 2 × Fin 2`. -/
def gridSquareAdj (u v : Fin 2 × Fin 2) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ u.1 ≠ v.1)
private instance instDecidableGridSquareAdj : DecidableRel gridSquareAdj :=
  fun _ _ ↦ inferInstanceAs <| Decidable ((_ = _ ∧ _ ≠ _) ∨ (_ = _ ∧ _ ≠ _))
/-- Grid-preserving isomorphism of best-response digraphs on `Fin 2 × Fin 2`. -/
structure GridDigraphIso (D₁ D₂ : Digraph (Fin 2 × Fin 2)) extends D₁.Iso D₂ where
  /-- Preserves and reflects Hamming-1 grid adjacency on `Fin 2 × Fin 2`. -/
  map_grid' : ∀ u v, gridSquareAdj (toEquiv u) (toEquiv v) ↔ gridSquareAdj u v
/-- All 15 fundamental classes are pairwise non-isomorphic under `GridDigraphIso`. -/
theorem fundamentalGame_gridDigraphIso_iff (c₁ c₂ : FundamentalClass) :
    Nonempty (GridDigraphIso (bestResponseDigraph (fundamentalGame c₁))
      (bestResponseDigraph (fundamentalGame c₂))) ↔ c₁ = c₂ := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨RelIso.refl _, fun _ _ ↦ Iff.rfl⟩⟩⟩
  have ⟨k, hk⟩ := (by decide : ∀ f : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2), (∀ u v, gridSquareAdj (f u)
    (f v) ↔ gridSquareAdj u v) → ∃ k : Fin 8, ∀ u, f u = permTernaryVertexEquiv k u) _ φ.map_grid'
  exact (by decide : ∀ (x y : FundamentalClass) (k : Fin 8), (∀ u v, (ternaryDigraph
    (canonicalTernary x)).Adj u v ↔ (ternaryDigraph (canonicalTernary y)).Adj
      (permTernaryVertexEquiv k u) (permTernaryVertexEquiv k v)) → x = y) c₁ c₂ k fun u v ↦ by
    dsimp only [fundamentalGame] at φ; rw [← hk u, ← hk v, ← bestResponseDigraph_ternaryPayoff_eq,
      ← bestResponseDigraph_ternaryPayoff_eq]; exact φ.map_rel_iff.symm

/-! ### 4. Table 3 Coordinates, Source Discrepancies, and Lebesgue Basin Measures -/

/-- Table 3 angle coordinates $(\theta_1, \theta_2)$ for the 11 nontrivial classes. -/
noncomputable def tableTheta : FundamentalClass → Option (ℝ × ℝ)
  | .dominant => some (0, 0) | .coordination => some (pi / 2, pi / 2)
  | .cycle => some (pi / 2, -(pi / 2)) | .samaritan => some (pi / 2, 0)
  | .hazard => some (pi / 2, -(pi / 4)) | .safety => some (pi / 2, pi / 4)
  | .aidos => some (0, -(pi / 4)) | .picnic => some (pi / 4, 0) | .heist => some (pi / 4, -(pi / 4))
  | .daredevil => some (-(pi / 4), -(pi / 4)) | .fossick => some (pi / 4, pi / 4) | _ => none
/-- Table 3 player-agnostic coordinates $(\phi_{\mathrm{coord}}, \phi_{\mathrm{cycle}})$. -/
noncomputable def tablePhi : FundamentalClass → Option (ℝ × ℝ)
  | .dominant => some (0, 0) | .coordination => some (1, 0) | .cycle => some (0, 1)
  | .samaritan => some (1 / 2, 1 / 2) | .hazard => some (1 / 4, 3 / 4)
  | .safety => some (3 / 4, 1 / 4) | .aidos => some (-(1 / 4), 1 / 4)
  | .picnic => some (1 / 4, 1 / 4) | .daredevil => some (-(1 / 2), 0)
  | .fossick => some (1 / 2, 0) | .heist => some (0, 1 / 2) | _ => none
private def signPairOfTag : Fin 5 → SignType × SignType
  | 0 => (1, 1) | 1 => (1, -1) | 2 => (-1, 1) | 3 => (1, 0) | 4 => (0, 1)
private noncomputable def angleOfTag : Fin 5 → ℝ
  | 0 => 0 | 1 => pi / 2 | 2 => -(pi / 2) | 3 => pi / 4 | 4 => -(pi / 4)
private def tagOfClass : FundamentalClass → Fin 5 × Fin 5
  | .dominant => (0, 0) | .coordination => (1, 1) | .cycle => (1, 2) | .samaritan => (1, 0)
  | .hazard => (1, 4) | .safety => (1, 3) | .aidos => (0, 4) | .picnic => (3, 0)
  | .daredevil => (4, 4) | .fossick => (3, 3) | .heist => (3, 4) | _ => (0, 0)
private theorem arctan2_signPair (k : Fin 5) :
    arctan2 (((signPairOfTag k).1 : ℝ) + (signPairOfTag k).1)
      (((signPairOfTag k).2 : ℝ) + (signPairOfTag k).2) - pi / 4 = angleOfTag k := by
  have hpi := Real.pi_pos; have hsq : 0 < 2 * sqrt 2 := by positivity
  have heq2 : 2 * sqrt 2 * (sqrt 2 / 2) = 2 := by nlinarith [Real.mul_self_sqrt zero_le_two]
  have aux {r θ a b d : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-pi) pi) (ha : r * sin θ = a)
      (hb : r * cos θ = b) (hd : θ - pi / 4 = d) : arctan2 a b - pi / 4 = d := by
    rw [← ha, ← hb, Real.arctan2_mul_sin_cos hr hθ]; exact hd
  fin_cases k <;> simp only [signPairOfTag, angleOfTag, SignType.coe_one, SignType.coe_neg_one,
    SignType.coe_zero, one_add_one_eq_two, add_zero, (by ring : (-1 : ℝ) + -1 = -2)]
  · exact aux hsq (θ := pi / 4) ⟨by linarith, by linarith⟩
      (by rw [sin_pi_div_four, heq2]) (by rw [cos_pi_div_four, heq2]) (by ring)
  · have h34 : 3 * pi / 4 = pi - pi / 4 := by ring
    exact aux hsq (θ := 3 * pi / 4) ⟨by linarith, by linarith⟩ (by rw [h34, sin_pi_sub,
      sin_pi_div_four, heq2]) (by rw [h34, cos_pi_sub, cos_pi_div_four, mul_neg, heq2]) (by ring)
  · exact aux hsq (θ := -(pi / 4)) ⟨by linarith, by linarith⟩ (by rw [sin_neg, sin_pi_div_four,
      mul_neg, heq2]) (by rw [cos_neg, cos_pi_div_four, heq2]) (by ring)
  · exact aux (two_pos : (0 : ℝ) < 2) (θ := pi / 2) ⟨by linarith, by linarith⟩
      (by rw [sin_pi_div_two, mul_one]) (by rw [cos_pi_div_two, mul_zero]) (by ring)
  · exact aux (two_pos : (0 : ℝ) < 2) (θ := 0) ⟨by linarith, by linarith⟩
      (by rw [Real.sin_zero, mul_zero]) (by rw [Real.cos_zero, mul_one]) (by ring)
/-- Table 3 angle and $\Phi$ coordinates match `equilEmbed (fundamentalGame c)`. -/
theorem equilEmbed_fundamentalGame_eq_tableTheta {c : FundamentalClass}
    (hc : c.isNontrivial = true) :
    ∃ Θ : ℝ × ℝ, tableTheta c = some Θ ∧ equilEmbed (fundamentalGame c) = equil2x2 Θ.1 Θ.2 ∧
      tablePhi c = some (thetaToPhi Θ) := by
  have hcan : ∀ x : FundamentalClass, x.isNontrivial = true → canonicalTernary x =
      ((signPairOfTag (tagOfClass x).1).1, (signPairOfTag (tagOfClass x).1).2,
       (signPairOfTag (tagOfClass x).2).1, (signPairOfTag (tagOfClass x).2).2) := by decide
  have hd (t : Ternary2x2) : diff1A (ternaryPayoff t) = (t.1 : ℝ) + t.1 ∧
      diff1B (ternaryPayoff t) = (t.2.1 : ℝ) + t.2.1 ∧ diff2A (ternaryPayoff t) =
      (t.2.2.1 : ℝ) + t.2.2.1 ∧ diff2B (ternaryPayoff t) = (t.2.2.2 : ℝ) + t.2.2.2 := by
    change _ - _ = _ ∧ _ - _ = _ ∧ _ - _ = _ ∧ _ - _ = _; simp [ternaryPayoff, sub_neg_eq_add]
  have h01 : ∀ k : Fin 5, (signPairOfTag k).1 ≠ 0 ∨ (signPairOfTag k).2 ≠ 0 := by decide
  have hn : IsNontrivialPayoff (fundamentalGame c) 0 ∧
      IsNontrivialPayoff (fundamentalGame c) 1 := by
    dsimp only [fundamentalGame]; rw [isNontrivialPayoff_zero_iff, isNontrivialPayoff_one_iff,
      hcan c hc, (hd _).1, (hd _).2.1, (hd _).2.2.1, (hd _).2.2.2]
    simpa [show ∀ s : SignType, (s : ℝ) = 0 ↔ s = 0 by intro s; cases s <;> norm_num, two_ne_zero]
      using ⟨h01 (tagOfClass c).1, h01 (tagOfClass c).2⟩
  refine ⟨(angleOfTag (tagOfClass c).1, angleOfTag (tagOfClass c).2),
    by cases c <;> first | contradiction | simp only [tableTheta, tagOfClass, angleOfTag], ?_,
    by change tablePhi c = some ((_ + _) / pi, (_ - _) / pi); cases c <;>
      simp only [FundamentalClass.isNontrivial, tablePhi, tagOfClass, angleOfTag,
        Option.some.injEq, Prod.mk.injEq] at hc ⊢ <;> first | contradiction |
        exact ⟨by field_simp [Real.pi_ne_zero]; ring, by field_simp [Real.pi_ne_zero]; ring⟩⟩
  rw [equilEmbed_eq_equil2x2 hn.1 hn.2]; dsimp only [fundamentalGame]
  change equil2x2 (arctan2 _ _ - pi / 4) (arctan2 _ _ - pi / 4) = _
  rw [hcan c hc, (hd _).1, (hd _).2.1, (hd _).2.2.1, (hd _).2.2.2,
    arctan2_signPair, arctan2_signPair]
/-- Table 3 Aidos erratum: `thetaToPhi (0, -(π / 4)) ≠ (-(1 / 4), -(1 / 4))`. -/
theorem not_aidos_phi_literal : thetaToPhi (0, -(pi / 4)) ≠ (-(1 / 4 : ℝ), -(1 / 4 : ℝ)) := by
  intro h; have h2 := congr_arg Prod.snd h; change (0 - -(pi / 4)) / pi = -(1 / 4 : ℝ) at h2
  linarith [show (0 - -(pi / 4)) / pi = 1 / 4 by field_simp [Real.pi_ne_zero]; ring]
/-- Table 3 Picnic erratum: `equilEmbed (fundamentalGame .picnic) ≠ equil2x2 (π / 2) 0`. -/
theorem not_picnic_theta_literal : equilEmbed (fundamentalGame .picnic) ≠ equil2x2 (pi / 2) 0 := by
  intro h; obtain ⟨_, hΘ, heq, _⟩ := equilEmbed_fundamentalGame_eq_tableTheta (c := .picnic) rfl
  rw [tableTheta] at hΘ; cases hΘ; have h01 := congr_fun (congr_fun (heq ▸ h) 0) (mkProfile2x2 0 1)
  change cos (pi / 4 + pi / 4) / sqrt 2 = cos (pi / 2 + pi / 4) / sqrt 2 at h01
  rw [show pi / 4 + pi / 4 = pi / 2 by ring, cos_pi_div_two, zero_div,
    show pi / 2 + pi / 4 = pi - pi / 4 by ring, cos_pi_sub, cos_pi_div_four] at h01
  have : 0 < sqrt 2 / 2 / sqrt 2 := by positivity
  linarith [show -(sqrt 2 / 2) / sqrt 2 = -(sqrt 2 / 2 / sqrt 2) by ring]
/-- Literal Figure 4 Fossick payoff matrix (`main.tex` lines 1230–1237). -/
def figFossickLiteral : Game2x2 :=
  ofMatrices2x2 (Matrix.of ![![1, 1], ![-1, -1]]) (Matrix.of ![![0, 0], ![1, -1]])
/-- Literal Figure 4 Horseplay payoff matrix (`main.tex` lines 1263–1270). -/
def figHorseplayLiteral : Game2x2 := figFossickLiteral
private theorem fig_not_orbit {c : FundamentalClass} (hc : .aidos ≠ c) :
    ternaryOfGame figFossickLiteral = canonicalTernary .aidos ∧ ¬ ∃ k : Fin 8,
      permTernary k (ternaryOfGame figFossickLiteral) = canonicalTernary c :=
  have ha : ternaryOfGame figFossickLiteral = canonicalTernary .aidos := by
    simp only [ternaryOfGame, diff_vals, figFossickLiteral, canonicalTernary, ofMatrices2x2_zero,
      ofMatrices2x2_one, mkProfile2x2_zero, mkProfile2x2_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num [sign_pos, sign_neg]
  ⟨ha, fun ⟨k, hk⟩ ↦ hc (canonicalTernary_orbit_unique .aidos c ⟨k, ha ▸ hk⟩)⟩
/-- Figure 4 Fossick literally encodes Aidos rather than an orbit of Fossick. -/
theorem figFossickLiteral_eq_aidos :
    ternaryOfGame figFossickLiteral = canonicalTernary .aidos ∧ ¬ ∃ k : Fin 8,
      permTernary k (ternaryOfGame figFossickLiteral) = canonicalTernary .fossick :=
  fig_not_orbit (by decide)
/-- Figure 4 Horseplay literally encodes Aidos rather than an orbit of Horseplay. -/
theorem figHorseplayLiteral_eq_aidos :
    ternaryOfGame figHorseplayLiteral = canonicalTernary .aidos ∧ ¬ ∃ k : Fin 8,
      permTernary k (ternaryOfGame figHorseplayLiteral) = canonicalTernary .horseplay :=
  fig_not_orbit (by decide)
/-- Ternary preference profile realized at equilibrium-invariant angles `(θ₁, θ₂)`. -/
noncomputable def ternaryOfAngles (θ₁ θ₂ : ℝ) : Ternary2x2 := ternaryOfGame (equil2x2 θ₁ θ₂)
/-- Basin of attraction in `fullSquare2x2 = [-π, π]²` mapping to fundamental class `c`. -/
noncomputable def basinSet (c : FundamentalClass) : Set (ℝ × ℝ) :=
  {Θ ∈ fullSquare2x2 | ∃ k : Fin 8, permTernary k (ternaryOfAngles Θ.1 Θ.2) = canonicalTernary c}
private noncomputable def nullAngles : Set ℝ :=
  {-pi, -(3 * pi / 4), -(pi / 4), pi / 4, 3 * pi / 4, pi}
private noncomputable def IooL : Set ℝ := Ioo (-pi) (-(3 * pi / 4))
private noncomputable def IooML : Set ℝ := Ioo (-(3 * pi / 4)) (-(pi / 4))
private noncomputable def IooM : Set ℝ := Ioo (-(pi / 4)) (pi / 4)
private noncomputable def IooMR : Set ℝ := Ioo (pi / 4) (3 * pi / 4)
private noncomputable def IooR : Set ℝ := Ioo (3 * pi / 4) pi
private noncomputable def intSame : Set ℝ := IooL ∪ IooM ∪ IooR
private noncomputable def intOpp : Set ℝ := IooML ∪ IooMR
private noncomputable def coreSet : FundamentalClass → Set (ℝ × ℝ)
  | .dominant => intSame ×ˢ intSame | .samaritan => (intSame ×ˢ intOpp) ∪ (intOpp ×ˢ intSame)
  | .coordination => (IooML ×ˢ IooML) ∪ (IooMR ×ˢ IooMR)
  | .cycle => (IooML ×ˢ IooMR) ∪ (IooMR ×ˢ IooML) | _ => ∅
private noncomputable def partialCoreSet : FundamentalClass → Set ℝ
  | .ignorance => intSame | .horseplay => intOpp | _ => ∅
private noncomputable def angleSigns (t : ℝ) : SignType × SignType :=
  (SignType.sign (sin (t + pi / 4)), SignType.sign (cos (t + pi / 4)))
private theorem ternaryOfAngles_eq (θ₁ θ₂ : ℝ) : ternaryOfAngles θ₁ θ₂ =
    ((angleSigns θ₁).1, (angleSigns θ₁).2, (angleSigns θ₂).1, (angleSigns θ₂).2) := by
  have hs (x : ℝ) : SignType.sign (x / sqrt 2 - -x / sqrt 2) = SignType.sign x := by
    rw [show x / sqrt 2 - -x / sqrt 2 = (2 / sqrt 2) * x by ring, sign_mul,
      sign_pos (by positivity), one_mul]
  change (SignType.sign (sin (θ₁ + pi / 4) / sqrt 2 - -sin (θ₁ + pi / 4) / sqrt 2),
    SignType.sign (cos (θ₁ + pi / 4) / sqrt 2 - -cos (θ₁ + pi / 4) / sqrt 2),
    SignType.sign (sin (θ₂ + pi / 4) / sqrt 2 - -sin (θ₂ + pi / 4) / sqrt 2),
    SignType.sign (cos (θ₂ + pi / 4) / sqrt 2 - -cos (θ₂ + pi / 4) / sqrt 2)) = _
  rw [hs, hs, hs, hs]; rfl
private theorem signPair_on_intervals {t : ℝ} : (t ∈ IooL → angleSigns t = (-1, -1)) ∧
    (t ∈ IooML → angleSigns t = (-1, 1)) ∧ (t ∈ IooM → angleSigns t = (1, 1)) ∧
    (t ∈ IooMR → angleSigns t = (1, -1)) ∧ (t ∈ IooR → angleSigns t = (-1, -1)) := by
  have hpi := Real.pi_pos
  have sn (h₁ : -pi < t) (h₂ : t < -(pi / 4)) : SignType.sign (sin (t + pi / 4)) = -1 :=
    sign_neg (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h₂]) (by linarith [h₁]))
  have sp (h₁ : -(pi / 4) < t) (h₂ : t < 3 * pi / 4) : SignType.sign (sin (t + pi / 4)) = 1 :=
    sign_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [h₁]) (by linarith [h₂]))
  have cp (h₁ : -(3 * pi / 4) < t) (h₂ : t < pi / 4) : SignType.sign (cos (t + pi / 4)) = 1 :=
    sign_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [h₁], by linarith [h₂]⟩)
  have cn (h₁ : pi / 4 < t) (h₂ : t < pi) : SignType.sign (cos (t + pi / 4)) = -1 :=
    sign_neg (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h₁]) (by linarith [h₂]))
  refine ⟨fun h ↦ Prod.ext (sn h.1 (by linarith [h.2])) ?_,
    fun h ↦ Prod.ext (sn (by linarith [h.1]) h.2) (cp h.1 (by linarith [h.2])),
    fun h ↦ Prod.ext (sp h.1 (by linarith [h.2])) (cp (by linarith [h.1]) h.2),
    fun h ↦ Prod.ext (sp (by linarith [h.1]) h.2) (cn h.1 (by linarith [h.2])),
    fun h ↦ Prod.ext ?_ (cn (by linarith [h.1]) h.2)⟩
  · rcases h with ⟨h1, h2⟩; dsimp only [angleSigns]; rw [← neg_neg (cos _), ← Real.cos_add_pi]
    exact sign_neg (neg_lt_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
  · rcases h with ⟨h1, h2⟩; dsimp only [angleSigns]; rw [← neg_neg (sin _), ← sin_sub_pi]
    exact sign_neg (neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
private theorem int_props {t : ℝ} : (t ∈ intSame ∪ intOpp → t ∈ Icc (-pi) pi) ∧
    (t ∈ Icc (-pi) pi → t ∉ nullAngles → t ∈ intSame ∨ t ∈ intOpp) ∧
    (t ∈ intSame → angleSigns t = (-1, -1) ∨ angleSigns t = (1, 1)) ∧
    (t ∈ intOpp → angleSigns t = (-1, 1) ∨ angleSigns t = (1, -1)) := by
  have hpi := Real.pi_pos; have sp := @signPair_on_intervals
  refine ⟨fun ht ↦ ?_, fun ht hn ↦ ?_, fun ht ↦ ht.elim (·.elim (.inl ∘ sp.1) (.inr ∘ sp.2.2.1))
    (.inl ∘ sp.2.2.2.2), fun ht ↦ ht.elim (.inl ∘ sp.2.1) (.inr ∘ sp.2.2.2.1)⟩
  · rcases ht with ((h | h) | h) | (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · simp only [nullAngles, mem_insert_iff, mem_singleton_iff, not_or] at hn
    rcases hn with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases lt_or_gt_of_ne h2 with a | a; · exact .inl (.inl (.inl ⟨ht.1.lt_of_ne' h1, a⟩))
    rcases lt_or_gt_of_ne h3 with b | b; · exact .inr (.inl ⟨a, b⟩)
    rcases lt_or_gt_of_ne h4 with c | c; · exact .inl (.inl (.inr ⟨b, c⟩))
    rcases lt_or_gt_of_ne h5 with d | d; · exact .inr (.inr ⟨c, d⟩)
    exact .inl (.inr ⟨d, ht.2.lt_of_ne h6⟩)
private theorem volume_nullAngles : volume nullAngles = 0 := by
  exact (by simp [nullAngles] : Set.Finite nullAngles).measure_zero _
private theorem volume_basinSet_eq_coreSet (c : FundamentalClass) :
    volume (basinSet c) = volume (coreSet c) := by
  have mk {x y : ℝ} {a b d e : SignType} {cl : FundamentalClass} (hx : x ∈ Icc (-pi) pi)
      (hy : y ∈ Icc (-pi) pi) (h1 : angleSigns x = (a, b)) (h2 : angleSigns y = (d, e))
      (hk : ∃ k, permTernary k (a, b, d, e) = canonicalTernary cl) : (x, y) ∈ basinSet cl :=
    ⟨⟨hx, hy⟩, by rw [ternaryOfAngles_eq, h1, h2]; exact hk⟩
  have opp {u} (hu : u ∈ IooML ∨ u ∈ IooMR) := int_props.1 (.inr hu)
  have sp := @signPair_on_intervals; have ip := @int_props
  have hcore : ∀ c', coreSet c' ⊆ basinSet c' := fun c' ⟨x, y⟩ hxy ↦ by
    cases c' <;> simp only [coreSet, Set.mem_empty_iff_false] at hxy
    · rcases ip.2.2.1 hxy.1 with hx | hx <;> rcases ip.2.2.1 hxy.2 with hy | hy <;>
        exact mk (ip.1 (.inl hxy.1)) (ip.1 (.inl hxy.2)) hx hy (by decide)
    · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact mk (opp (.inl hx)) (opp (.inl hy)) (sp.2.1 hx) (sp.2.1 hy) (by decide)
      · exact mk (opp (.inr hx)) (opp (.inr hy)) (sp.2.2.2.1 hx) (sp.2.2.2.1 hy) (by decide)
    · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact mk (opp (.inl hx)) (opp (.inr hy)) (sp.2.1 hx) (sp.2.2.2.1 hy) (by decide)
      · exact mk (opp (.inr hx)) (opp (.inl hy)) (sp.2.2.2.1 hx) (sp.2.1 hy) (by decide)
    · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rcases ip.2.2.1 hx with h1 | h1 <;> rcases ip.2.2.2 hy with h2 | h2 <;>
          exact mk (ip.1 (.inl hx)) (ip.1 (.inr hy)) h1 h2 (by decide)
      · rcases ip.2.2.2 hx with h1 | h1 <;> rcases ip.2.2.1 hy with h2 | h2 <;>
          exact mk (ip.1 (.inr hx)) (ip.1 (.inl hy)) h1 h2 (by decide)
  have hsup : basinSet c ⊆ coreSet c ∪ ((nullAngles ×ˢ univ) ∪ (univ ×ˢ nullAngles)) := by
    intro ⟨x, y⟩ ⟨hfs, k, hk⟩
    by_cases hn : (x, y) ∈ (nullAngles ×ˢ (univ : Set ℝ)) ∪ (univ ×ˢ nullAngles); · exact .inr hn
    left; change x ∈ Icc (-pi) pi ∧ y ∈ Icc (-pi) pi at hfs
    have ⟨c', hc'⟩ : ∃ c', (x, y) ∈ coreSet c' := by
      rcases ip.2.1 hfs.1 (fun h ↦ hn (.inl ⟨h, trivial⟩)) with hx | hx <;>
        rcases ip.2.1 hfs.2 (fun h ↦ hn (.inr ⟨trivial, h⟩)) with hy | hy <;>
        [exact ⟨.dominant, hx, hy⟩; exact ⟨.samaritan, .inl ⟨hx, hy⟩⟩;
         exact ⟨.samaritan, .inr ⟨hx, hy⟩⟩; (rcases hx with hx | hx <;> rcases hy with hy | hy <;>
           [exact ⟨.coordination, .inl ⟨hx, hy⟩⟩; exact ⟨.cycle, .inl ⟨hx, hy⟩⟩;
            exact ⟨.cycle, .inr ⟨hx, hy⟩⟩; exact ⟨.coordination, .inr ⟨hx, hy⟩⟩])]
    have ⟨_, k', hk'⟩ := hcore c' hc'
    have ⟨m, hm⟩ := permTernary_trans_exists (ternaryOfAngles x y) k' k
    cases canonicalTernary_orbit_unique c' c ⟨m, by rw [← hk', hm, hk]⟩; exact hc'
  have hng : volume ((nullAngles ×ˢ (univ : Set ℝ)) ∪ (univ ×ˢ nullAngles)) = 0 := by
    refine measure_union_null ?_ ?_ <;> change (volume.prod volume) _ = 0 <;>
      rw [Measure.prod_prod, volume_nullAngles] <;> first | rw [zero_mul] | rw [mul_zero]
  exact le_antisymm ((measure_mono hsup).trans ((measure_union_le _ _).trans
    (by rw [hng, add_zero]))) (measure_mono (hcore c))
private theorem volume_intSame_opp :
    volume intSame = ENNReal.ofReal pi ∧ volume intOpp = ENNReal.ofReal pi := by
  have hpi := Real.pi_pos
  have dj {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  refine ⟨?_, ?_⟩
  · rw [intSame, IooL, IooM, IooR, measure_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦
        by rcases h1 with h1 | h1 <;> linarith [h1.2, h2.1]) measurableSet_Ioo,
      measure_union (dj (by linarith)) measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  · rw [intOpp, IooML, IooMR, measure_union (dj (by linarith)) measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
private theorem mul_ofReal_fullSquare (r : ℝ) {c : ENNReal} {x : ℝ} (hc : c = ENNReal.ofReal r)
    (hr : 0 ≤ r) (h : r * x = 4 * pi ^ 2) : c * ENNReal.ofReal x = volume fullSquare2x2 := by
  rw [hc, ← ENNReal.ofReal_mul hr, h, volume_fullSquare2x2]
/-- Dominant basin occupies area `1 / 4` of `fullSquare2x2`. -/
theorem volume_basinSet_dominant : 4 * volume (basinSet .dominant) = volume fullSquare2x2 := by
  rw [volume_basinSet_eq_coreSet, coreSet]; change 4 * (volume.prod volume) _ = _
  rw [Measure.prod_prod, volume_intSame_opp.1, ← ENNReal.ofReal_mul Real.pi_pos.le]
  exact mul_ofReal_fullSquare 4 (by norm_num) (by positivity) (by ring)
private theorem volume_eight_two_squares {c : FundamentalClass}
    (hc : c = .coordination ∨ c = .cycle) : 8 * volume (basinSet c) = volume fullSquare2x2 := by
  have hpi := Real.pi_pos
  have vM : volume IooML = ENNReal.ofReal (pi / 2) ∧ volume IooMR = ENNReal.ofReal (pi / 2) :=
    ⟨by rw [IooML, Real.volume_Ioo]; congr 1; ring, by rw [IooMR, Real.volume_Ioo]; congr 1; ring⟩
  have dj : Disjoint IooML IooMR := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  have mr : MeasurableSet IooMR := measurableSet_Ioo
  have ml : MeasurableSet IooML := measurableSet_Ioo
  have hd {A B : Set ℝ} : Disjoint (IooML ×ˢ A) (IooMR ×ˢ B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ dj.notMem_of_mem_left h1.1 h2.1
  rcases hc with rfl | rfl <;>
    [rw [volume_basinSet_eq_coreSet, coreSet, measure_union hd (mr.prod mr)];
     rw [volume_basinSet_eq_coreSet, coreSet, measure_union hd (mr.prod ml)]] <;>
    (change 8 * ((volume.prod volume) _ + (volume.prod volume) _) = _
     rw [Measure.prod_prod, Measure.prod_prod, vM.1, vM.2, ← ENNReal.ofReal_mul (by positivity),
       ← ENNReal.ofReal_add (by positivity) (by positivity)]
     exact mul_ofReal_fullSquare 8 (by norm_num) (by positivity) (by ring))
/-- Coordination basin occupies area `1 / 8` of `fullSquare2x2`. -/
theorem volume_basinSet_coordination : 8 * volume (basinSet .coordination) = volume fullSquare2x2 :=
  volume_eight_two_squares (.inl rfl)
/-- Cycle basin occupies area `1 / 8` of `fullSquare2x2`. -/
theorem volume_basinSet_cycle :
    8 * volume (basinSet .cycle) = volume fullSquare2x2 := volume_eight_two_squares (.inr rfl)
/-- Samaritan basin occupies area `1 / 2` of `fullSquare2x2`. -/
theorem volume_basinSet_samaritan : 2 * volume (basinSet .samaritan) = volume fullSquare2x2 := by
  have dj : Disjoint intSame intOpp := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hd : Disjoint (intSame ×ˢ intOpp) (intOpp ×ˢ intSame) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ dj.notMem_of_mem_left h1.1 h2.1
  have m : MeasurableSet (intOpp ×ˢ intSame) := (measurableSet_Ioo.union measurableSet_Ioo).prod
    ((measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo)
  rw [volume_basinSet_eq_coreSet, coreSet, measure_union hd m]
  change 2 * ((volume.prod volume) _ + (volume.prod volume) _) = _
  rw [Measure.prod_prod, Measure.prod_prod, volume_intSame_opp.1, volume_intSame_opp.2,
    ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_ofReal_fullSquare 2 (by norm_num) (by positivity) (by ring)
/-- All 7 boundary and point nontrivial classes have planar Lebesgue measure `0`. -/
theorem volume_basinSet_eq_zero {c : FundamentalClass} (hc : c.isNontrivial = true)
    (hi : 0 < (c.indifferenceCount : ℕ)) : volume (basinSet c) = 0 := by
  rw [volume_basinSet_eq_coreSet]; cases c <;>
    simp_all [FundamentalClass.isNontrivial, FundamentalClass.indifferenceCount, coreSet]
/-- 1D basin in `[-π, π]` for partially trivial classes with player 1 trivial. -/
noncomputable def partialBasinSet (c : FundamentalClass) : Set ℝ :=
  {θ ∈ Icc (-pi) pi | ∃ k : Fin 8,
    permTernary k ((ternaryOfAngles θ 0).1, (ternaryOfAngles θ 0).2.1, 0, 0) = canonicalTernary c}
private theorem volume_partialBasinSet_eq (c : FundamentalClass) :
    volume (partialBasinSet c) = volume (partialCoreSet c) := by
  have mkp {t : ℝ} {a b : SignType} {cl : FundamentalClass} (ht : angleSigns t = (a, b))
      (hk : ∃ k : Fin 8, permTernary k (a, b, 0, 0) = canonicalTernary cl) : ∃ k : Fin 8,
      permTernary k ((ternaryOfAngles t 0).1, (ternaryOfAngles t 0).2.1, 0, 0) =
        canonicalTernary cl := by rw [ternaryOfAngles_eq, ht]; exact hk
  have hcore : ∀ c', partialCoreSet c' ⊆ partialBasinSet c' := fun c' t ht ↦ by
    cases c' <;> simp only [partialCoreSet, Set.mem_empty_iff_false] at ht
    · exact ⟨int_props.1 (.inl ht), (int_props.2.2.1 ht).elim (mkp · ⟨1, rfl⟩) (mkp · ⟨0, rfl⟩)⟩
    · exact ⟨int_props.1 (.inr ht), (int_props.2.2.2 ht).elim (mkp · ⟨1, rfl⟩) (mkp · ⟨0, rfl⟩)⟩
  have hsup : partialBasinSet c ⊆ partialCoreSet c ∪ nullAngles := fun t ⟨ht, k, hk⟩ ↦ by
    by_cases hn : t ∈ nullAngles; · exact .inr hn
    left; obtain ⟨c', hc'⟩ : ∃ c', t ∈ partialCoreSet c' :=
      (int_props.2.1 ht hn).elim (⟨.ignorance, ·⟩) (⟨.horseplay, ·⟩)
    have ⟨_, k', hk'⟩ := hcore c' hc'
    have ⟨m, hm⟩ := permTernary_trans_exists
      ((ternaryOfAngles t 0).1, (ternaryOfAngles t 0).2.1, 0, 0) k' k
    cases canonicalTernary_orbit_unique c' c ⟨m, by rw [← hk', hm, hk]⟩; exact hc'
  exact le_antisymm ((measure_mono hsup).trans ((measure_union_le _ _).trans
    (by rw [volume_nullAngles, add_zero]))) (measure_mono (hcore c))
private theorem volume_partialBasinSet_half {c : FundamentalClass}
    (hv : volume (partialCoreSet c) = ENNReal.ofReal pi) :
    2 * volume (partialBasinSet c) = volume (Icc (-pi) pi) := by
  rw [volume_partialBasinSet_eq, hv, Real.volume_Icc, show pi - -pi = 2 * pi by ring,
    show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
/-- Ignorance covers half of the partially trivial circle `[-π, π]`. -/
theorem volume_partialBasinSet_ignorance :
    2 * volume (partialBasinSet .ignorance) = volume (Icc (-pi) pi) :=
  volume_partialBasinSet_half volume_intSame_opp.1
/-- Horseplay covers half of the partially trivial circle `[-π, π]`. -/
theorem volume_partialBasinSet_horseplay :
    2 * volume (partialBasinSet .horseplay) = volume (Icc (-pi) pi) :=
  volume_partialBasinSet_half volume_intSame_opp.2
/-- Dress is a boundary class of measure `0` on the partially trivial circle `[-π, π]`. -/
theorem volume_partialBasinSet_dress : volume (partialBasinSet .dress) = 0 := by
  simp [volume_partialBasinSet_eq, partialCoreSet]

/-! ### 5. Table 4 Symmetric L1 Distances and Isolation Theorems -/

/-- Table 4 $L_1$ distances in multiples of `π / 4` (within triviality strata). -/
def tableL1Dist (c₁ c₂ : FundamentalClass) : Option ℕ :=
  let core : FundamentalClass → FundamentalClass → Option ℕ
    | .dominant, .aidos | .dominant, .picnic | .cycle, .hazard | .hazard, .heist | .aidos, .heist
    | .coordination, .safety | .samaritan, .hazard | .samaritan, .safety | .samaritan, .aidos
    | .samaritan, .picnic | .safety, .daredevil | .safety, .fossick | .aidos, .daredevil
    | .picnic, .fossick | .picnic, .heist | .ignorance, .dress | .horseplay, .dress => some 1
    | .dominant, .samaritan | .dominant, .daredevil | .dominant, .fossick | .dominant, .heist
    | .coordination, .samaritan | .coordination, .daredevil | .coordination, .fossick
    | .cycle, .samaritan | .cycle, .heist | .samaritan, .daredevil | .samaritan, .fossick
    | .samaritan, .heist | .hazard, .safety | .hazard, .aidos | .hazard, .picnic | .safety, .aidos
    | .safety, .picnic | .aidos, .picnic | .daredevil, .fossick | .daredevil, .heist
    | .fossick, .heist | .ignorance, .horseplay => some 2
    | .dominant, .hazard | .dominant, .safety | .coordination, .hazard | .coordination, .aidos
    | .coordination, .picnic | .cycle, .safety | .cycle, .aidos | .cycle, .picnic | .safety, .heist
    | .hazard, .daredevil | .hazard, .fossick | .aidos, .fossick | .picnic, .daredevil => some 3
    | .dominant, .coordination | .dominant, .cycle | .coordination, .cycle | .coordination, .heist
    | .cycle, .daredevil | .cycle, .fossick => some 4
    | _, _ => none
  if c₁ == c₂ then some 0 else core c₁ c₂ <|> core c₂ c₁
private def tableQuarterTheta : FundamentalClass → ℤ × ℤ
  | .dominant => (0, 0) | .coordination => (2, 2) | .cycle => (2, -2) | .samaritan => (2, 0)
  | .hazard => (2, -1) | .safety => (2, 1) | .aidos => (0, -1) | .picnic => (1, 0)
  | .daredevil => (-1, -1) | .fossick => (1, 1) | .heist => (1, -1) | _ => (0, 0)
private def wrapInt8 (m : ℤ) : ℤ := (m + 3) % 8 - 3
private def symRawInt8 : Fin 8 → ℤ × ℤ → ℤ × ℤ
  | 0, (a, b) => (a, b) | 1, (a, b) => (a + 4, -b) | 2, (a, b) => (-a, b + 4)
  | 3, (a, b) => (-a + 4, -b + 4) | 4, (a, b) => (b, a) | 5, (a, b) => (-b, a + 4)
  | 6, (a, b) => (b + 4, -a) | 7, (a, b) => (-b + 4, -a + 4)
private def symGroupInt8 (k : Fin 8) (p : ℤ × ℤ) : ℤ × ℤ :=
  let r := symRawInt8 k p; (wrapInt8 r.1, wrapInt8 r.2)
private def circleInt8 (x y : ℤ) : ℕ := min (x - y).natAbs (8 - (x - y).natAbs)
private def intSymL1Dist (a b : ℤ × ℤ) : ℕ := Finset.univ.inf' Finset.univ_nonempty
  fun k : Fin 8 ↦ circleInt8 (symGroupInt8 k a).1 b.1 + circleInt8 (symGroupInt8 k a).2 b.2
private theorem wrapIocPi_quarter_pi (m : ℤ) :
    wrapIocPi ((m : ℝ) * (pi / 4)) = (wrapInt8 m : ℝ) * (pi / 4) := by
  have hw : (-3 : ℝ) ≤ (wrapInt8 m : ℝ) ∧ (wrapInt8 m : ℝ) ≤ 4 := by
    exact_mod_cast (by simp [wrapInt8]; omega : -3 ≤ wrapInt8 m ∧ wrapInt8 m ≤ 4)
  have hm : (wrapInt8 m : ℝ) * (pi / 4) - (m : ℝ) * (pi / 4) =
      (-((m + 3) / 8) : ℤ) * (2 * pi) := by
    rw [← sub_mul, ← Int.cast_sub, show wrapInt8 m - m = -(8 * ((m + 3) / 8)) by
      simp [wrapInt8]; omega]; push_cast; ring
  change toIocMod Real.two_pi_pos (-pi) _ = _
  rw [(toIocMod_eq_toIocMod Real.two_pi_pos).mpr ⟨-((m + 3) / 8), by rw [zsmul_eq_mul, ← hm]⟩,
    (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by nlinarith [Real.pi_pos, hw.1], by nlinarith [Real.pi_pos, hw.2]⟩]
private theorem symGroup2x2_quarter_pi (k : Fin 8) (a : ℤ × ℤ) :
    symGroup2x2 k ((a.1 : ℝ) * (pi / 4), (a.2 : ℝ) * (pi / 4)) =
      (((symGroupInt8 k a).1 : ℝ) * (pi / 4), ((symGroupInt8 k a).2 : ℝ) * (pi / 4)) := by
  let x : ℝ := (a.1 : ℝ) * (pi / 4); let y : ℝ := (a.2 : ℝ) * (pi / 4)
  have hr : symRaw2x2 k (x, y) =
      (((symRawInt8 k a).1 : ℝ) * (pi / 4), ((symRawInt8 k a).2 : ℝ) * (pi / 4)) := by
    have hx : symRaw2x2 0 (x, y) = (x, y) ∧ symRaw2x2 1 (x, y) = (x + pi, -y) ∧
        symRaw2x2 2 (x, y) = (-x, y + pi) ∧ symRaw2x2 3 (x, y) = (-x + pi, -y + pi) ∧
        symRaw2x2 4 (x, y) = (y, x) ∧ symRaw2x2 5 (x, y) = (-y, x + pi) ∧
        symRaw2x2 6 (x, y) = (y + pi, -x) ∧ symRaw2x2 7 (x, y) = (-y + pi, -x + pi) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases (by decide : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [hx, symRawInt8]; ext <;> dsimp only [x, y] <;> push_cast <;> ring)
  change (wrapIocPi (symRaw2x2 k (x, y)).1, wrapIocPi (symRaw2x2 k (x, y)).2) = _
  rw [hr, wrapIocPi_quarter_pi, wrapIocPi_quarter_pi]; rfl
private theorem circleDist_quarter_pi {x y : ℤ} (hx : x ∈ Icc (-4) 4) (hy : y ∈ Icc (-4) 4) :
    circleDist ((x : ℝ) * (pi / 4)) ((y : ℝ) * (pi / 4)) = (circleInt8 x y : ℝ) * (pi / 4) := by
  rw [mem_Icc] at hx hy; have hle : (x - y).natAbs ≤ 8 := by omega
  have habs : |(x : ℝ) * (pi / 4) - (y : ℝ) * (pi / 4)| = ((x - y).natAbs : ℝ) * (pi / 4) := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < pi / 4), ← Int.cast_sub,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  change min _ (2 * pi - _) = (circleInt8 x y : ℝ) * (pi / 4)
  rw [habs, show 2 * pi - ((x - y).natAbs : ℝ) * (pi / 4) = ((8 - (x - y).natAbs : ℕ) : ℝ) *
    (pi / 4) by rw [Nat.cast_sub hle]; push_cast; ring]
  simp only [circleInt8]; rcases le_total (x - y).natAbs (8 - (x - y).natAbs) with h | h <;>
    [rw [Nat.min_eq_left h, min_eq_left]; rw [Nat.min_eq_right h, min_eq_right]] <;>
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
private theorem symDist2x2_quarter_pi {a b : ℤ × ℤ} (hb : b.1 ∈ Icc (-4) 4 ∧ b.2 ∈ Icc (-4) 4) :
    symDist2x2 1 ((a.1 : ℝ) * (pi / 4), (a.2 : ℝ) * (pi / 4))
      ((b.1 : ℝ) * (pi / 4), (b.2 : ℝ) * (pi / 4)) = (intSymL1Dist a b : ℝ) * (pi / 4) := by
  have hk (k : Fin 8) : dist2x2 1 (symGroup2x2 k ((a.1 : ℝ) * (pi / 4), (a.2 : ℝ) * (pi / 4)))
        ((b.1 : ℝ) * (pi / 4), (b.2 : ℝ) * (pi / 4)) = ((circleInt8 (symGroupInt8 k a).1 b.1 +
        circleInt8 (symGroupInt8 k a).2 b.2 : ℕ) : ℝ) * (pi / 4) := by
    have hw : (symGroupInt8 k a).1 ∈ Icc (-4) 4 ∧ (symGroupInt8 k a).2 ∈ Icc (-4) 4 := by
      simp [symGroupInt8, wrapInt8]; omega
    rw [symGroup2x2_quarter_pi k a]
    change ((circleDist _ _ ^ (1 : ℝ) + circleDist _ _ ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = _
    rw [circleDist_quarter_pi hw.1 hb.1, circleDist_quarter_pi hw.2 hb.2, div_one, Real.rpow_one,
      Real.rpow_one, Real.rpow_one, ← add_mul, Nat.cast_add]
  change Finset.univ.inf' Finset.univ_nonempty _ = _; simp_rw [hk]; simp only [intSymL1Dist]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k hk' ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.inf'_le _ hk')) (by positivity))
  have ⟨k₀, hk₀, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k : Fin 8 ↦
    circleInt8 (symGroupInt8 k a).1 b.1 + circleInt8 (symGroupInt8 k a).2 b.2
  exact heq ▸ Finset.inf'_le _ hk₀
/-- Every nontrivial pair in Table 4 matches `symDist2x2 1` evaluated at `tableTheta`. -/
theorem symDist2x2_fundamental_eq_tableL1Dist {c₁ c₂ : FundamentalClass}
    (h₁ : c₁.isNontrivial = true) (h₂ : c₂.isNontrivial = true) :
    ∃ Θ₁ Θ₂ : ℝ × ℝ, ∃ n : ℕ, tableTheta c₁ = some Θ₁ ∧ tableTheta c₂ = some Θ₂ ∧
      tableL1Dist c₁ c₂ = some n ∧ symDist2x2 1 Θ₁ Θ₂ = (n : ℝ) * (pi / 4) := by
  have htheta (c : FundamentalClass) (hc : c.isNontrivial = true) : tableTheta c = some
      (((tableQuarterTheta c).1 : ℝ) * (pi / 4), ((tableQuarterTheta c).2 : ℝ) * (pi / 4)) := by
    cases c <;> simp only [FundamentalClass.isNontrivial, tableQuarterTheta, tableTheta,
      Option.some.injEq, Prod.mk.injEq] at hc ⊢ <;>
      first | contradiction | exact ⟨by push_cast; ring, by push_cast; ring⟩
  exact ⟨_, _, intSymL1Dist (tableQuarterTheta c₁) (tableQuarterTheta c₂), htheta c₁ h₁,
    htheta c₂ h₂, (by revert c₁ c₂ h₁ h₂; decide),
    symDist2x2_quarter_pi (b := tableQuarterTheta c₂) (by revert c₂; decide)⟩
/-- Every nontrivial fundamental class has Table 4 $L_1$ distance at most `2` from `samaritan`. -/
theorem forall_nontrivial_dist_samaritan_le_two (c : FundamentalClass)
    (hc : c.isNontrivial = true) : ∃ n : ℕ, tableL1Dist .samaritan c = some n ∧ n ≤ 2 :=
  let ⟨n, hn⟩ := (by decide : ∀ x : FundamentalClass, x.isNontrivial = true → ∃ n : Fin 3,
    tableL1Dist .samaritan x = some n.1) c hc; ⟨n.1, hn, Nat.le_of_lt_succ n.2⟩
/-- Sum of Table 4 distances from `cycle` to all 11 nontrivial classes is `30` (strictly max). -/
theorem sum_tableL1Dist_cycle : (∑ c : FundamentalClass, (tableL1Dist .cycle c).getD 0) = 30 ∧
    ∀ c : FundamentalClass, c.isNontrivial = true → c ≠ .cycle →
      (∑ c' : FundamentalClass, (tableL1Dist c c').getD 0) < 30 := by decide
/-- Table 4 distance sum from `samaritan` to all 11 nontrivial classes is `16` (strictly min). -/
theorem sum_tableL1Dist_samaritan : (∑ c, (tableL1Dist .samaritan c).getD 0) = 16 ∧
    ∀ c : FundamentalClass, c.isNontrivial = true → c ≠ .samaritan →
      16 < (∑ c' : FundamentalClass, (tableL1Dist c c').getD 0) := by decide

end Papers.arxiv_2304_09978

end
