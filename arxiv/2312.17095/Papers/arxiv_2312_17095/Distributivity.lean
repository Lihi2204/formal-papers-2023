module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v2),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.ComplementedSubset

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bishop Distributivity and `(D_ℕ) → LPO`

Formalization of Bishop's distributivity and Proposition `\label{prp: first2}` (Section 4 of Iosif
Petrakis, "Topologies of open complemented subsets", `arXiv:2312.17095v2`, lines 2557–2590),
including `bishop_distrib_iUnion`, `interColl`, `bishop_distrib_sUnion`, `IsTotal.inter_iUnion`,
`IsTotal.inter_sUnion`, `HasIneqDistributivity`, `LPO`, `hasIneqDistributivity_real_nat`, the
apartness structure on rational Cauchy sequences (`RatCauchySeq.instIneq`,
`RatCauchySeq.instIsApartness`), and `hasIneqDistributivity_ratCauchySeq_nat`.

## Main declarations

* `Papers.«arxiv-2312.17095».CompSubset.bishop_distrib_iUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.interColl`,
  `Papers.«arxiv-2312.17095».CompSubset.bishop_distrib_sUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.IsTotal.inter_iUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.IsTotal.inter_sUnion`.
* `Papers.«arxiv-2312.17095».HasIneqDistributivity`, `Papers.«arxiv-2312.17095».LPO`,
  `Papers.«arxiv-2312.17095».hasIneqDistributivity_real_nat`,
  `Papers.«arxiv-2312.17095».RatCauchySeq.ofRat`, `Papers.«arxiv-2312.17095».RatCauchySeq.lt`,
  `Papers.«arxiv-2312.17095».RatCauchySeq.instIneq`,
  `Papers.«arxiv-2312.17095».RatCauchySeq.instIsExtIneq`,
  `Papers.«arxiv-2312.17095».RatCauchySeq.instIsApartness`,
  `Papers.«arxiv-2312.17095».hasIneqDistributivity_ratCauchySeq_nat`.

## Source correspondence

* `main.tex`, Section 4 (`\label{sec: csub}`, lines 2557–2590):
  Bishop's distributivity and Proposition `\label{prp: first2}` on `ℝ` and Bishop's Cauchy reals.
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v

namespace CompSubset

section Distributivity

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- Bishop's distributivity identity for indexed unions:
`0_A ∪ (A ∩ ⋃ i, F i) = 0_A ∪ ⋃ i, (A ∩ F i)`. -/
theorem bishop_distrib_iUnion {I : Sort v} (A : CompSubset X) (F : I → CompSubset X) :
    A.zeroOf.union (A.inter (iUnion F)) = A.zeroOf.union (iUnion fun i ↦ A.inter (F i)) := by
  ext x
  · simp only [pos_union, pos_zeroOf, pos_inter, pos_iUnion, ExtSubset.mem_union_iff,
      ExtSubset.notMem_extEmpty, false_or, ExtSubset.mem_inter_iff, ExtSubset.mem_iUnion_iff]
    exact ⟨fun ⟨hxA, i, hi⟩ ↦ ⟨i, hxA, hi⟩, fun ⟨i, hxA, hi⟩ ↦ ⟨hxA, i, hi⟩⟩
  · simp only [neg_union, neg_zeroOf, mem_dom_iff, neg_inter, neg_iUnion,
      ExtSubset.mem_inter_iff, ExtSubset.mem_union_iff, ExtSubset.mem_iInter_iff]
    refine ⟨fun ⟨hdom, h⟩ ↦ ⟨hdom, fun i ↦ h.elim Or.inl fun hF ↦ Or.inr (hF i)⟩,
      fun ⟨hdom, h⟩ ↦ ⟨hdom, ?_⟩⟩
    rcases hdom with hA1 | hA0
    · exact Or.inr fun i ↦ (h i).resolve_left fun hA0 ↦ Ineq.irrefl x (A.disj x hA1 x hA0)
    · exact Or.inl hA0

/-- The collection `A ∩ ℱ := {B ∈ E^\Disj(X) | ∃ F ∈ ℱ, B ≈ A ∩ F}`. -/
def interColl (A : CompSubset X) (ℱ : ExtSubset (CompSubset X)) : ExtSubset (CompSubset X) :=
  ExtSubset.image ⟨fun F ↦ A.inter F, fun {F G} hFG ↦
    (equiv_iff_eq _ _).mpr <| congrArg A.inter ((equiv_iff_eq F G).mp hFG)⟩ ℱ

omit [IsExtIneq X] in @[simp, grind =]
theorem mem_interColl_iff {A B : CompSubset X} {ℱ : ExtSubset (CompSubset X)} :
    B ∈ interColl A ℱ ↔ ∃ F ∈ ℱ, B = A.inter F := by
  simp only [interColl, ExtSubset.mem_image_iff, equiv_iff_eq]
  exact ⟨fun ⟨F, hF, heq⟩ ↦ ⟨F, hF, heq.symm⟩, fun ⟨F, hF, heq⟩ ↦ ⟨F, hF, heq.symm⟩⟩

/-- Bishop's distributivity identity for collections:
`0_A ∪ (A ∩ ⋃ ℱ) = 0_A ∪ ⋃ (A ∩ ℱ)`. -/
theorem bishop_distrib_sUnion (A : CompSubset X) (ℱ : ExtSubset (CompSubset X)) :
    A.zeroOf.union (A.inter (sUnion ℱ)) = A.zeroOf.union (sUnion (interColl A ℱ)) := by
  ext x
  · simp only [pos_union, pos_zeroOf, pos_inter, ExtSubset.mem_union_iff,
      ExtSubset.notMem_extEmpty, false_or, ExtSubset.mem_inter_iff, mem_pos_sUnion,
      mem_interColl_iff]
    exact ⟨fun ⟨hxA, F, hF, hxF⟩ ↦ ⟨A.inter F, ⟨F, hF, rfl⟩, hxA, hxF⟩,
     fun ⟨B, ⟨F, hF, heq⟩, hxB⟩ ↦ let h := heq ▸ hxB; ⟨h.1, F, hF, h.2⟩⟩
  · simp only [neg_union, neg_zeroOf, mem_dom_iff, neg_inter, ExtSubset.mem_inter_iff,
      ExtSubset.mem_union_iff, mem_neg_sUnion, mem_interColl_iff]
    refine ⟨fun ⟨hdom, h⟩ ↦ ⟨hdom, fun B ⟨F, hF, heq⟩ ↦ heq ▸
        h.elim Or.inl fun hF0 ↦ Or.inr (hF0 F hF)⟩, fun ⟨hdom, h⟩ ↦ ⟨hdom, ?_⟩⟩
    rcases hdom with hA1 | hA0
    · exact Or.inr fun F hF ↦
        (h (A.inter F) ⟨F, hF, rfl⟩).resolve_left fun hA0 ↦ Ineq.irrefl x (A.disj x hA1 x hA0)
    · exact Or.inl hA0

/-- `prp: first2`(ii): full distributivity `A ∩ ⋃ i, F i = ⋃ i, (A ∩ F i)` when `A` is total. -/
theorem IsTotal.inter_iUnion {I : Sort v} {A : CompSubset X} (hA : A.IsTotal)
    (F : I → CompSubset X) : A.inter (iUnion F) = iUnion fun i ↦ A.inter (F i) := by
  have hz : A.zeroOf = botSubset X := CompSubset.ext rfl hA
  have hdist := bishop_distrib_iUnion A F; rwa [hz, botSubset_union, botSubset_union] at hdist

/-- `prp: first2`(ii): full distributivity `A ∩ ⋃ ℱ = ⋃ (A ∩ ℱ)` when `A` is total. -/
theorem IsTotal.inter_sUnion {A : CompSubset X} (hA : A.IsTotal)
    (ℱ : ExtSubset (CompSubset X)) : A.inter (sUnion ℱ) = sUnion (interColl A ℱ) := by
  have hz : A.zeroOf = botSubset X := CompSubset.ext rfl hA
  have hdist := bishop_distrib_sUnion A ℱ; rwa [hz, botSubset_union, botSubset_union] at hdist

end Distributivity

end CompSubset

/-- Classical distributivity property `(D_I)`: `A ∩ ⋃_{i ∈ I} F i = ⋃_{i ∈ I} (A ∩ F i)`. -/
def HasIneqDistributivity (X : Type u) [Ineq X] (I : Type v) : Prop :=
  ∀ (A : CompSubset X) (F : I → CompSubset X),
    A.inter (CompSubset.iUnion F) = CompSubset.iUnion fun i ↦ A.inter (F i)

theorem hasIneqDistributivity_def (X : Type u) [Ineq X] (I : Type v) :
    HasIneqDistributivity X I ↔
      ∀ (A : CompSubset X) (F : I → CompSubset X),
        A.inter (CompSubset.iUnion F) = CompSubset.iUnion fun i ↦ A.inter (F i) := Iff.rfl

/-- Limited Principle of Omniscience (`LPO`): every binary sequence `ℕ → Bool` either hits `true`
or is identically `false`. -/
def LPO : Prop := ∀ α : ℕ → Bool, (∃ n : ℕ, α n = true) ∨ (∀ n : ℕ, α n = false)

theorem lpo_def : LPO ↔ ∀ α : ℕ → Bool, (∃ n : ℕ, α n = true) ∨ (∀ n : ℕ, α n = false) :=
  Iff.rfl

private lemma prefix_decide_bool (α : ℕ → Bool) :
    ∀ n : ℕ, (∃ k ≤ n, α k = true) ∨ (∀ k ≤ n, α k = false)
  | 0 => by
    cases h0 : α 0
    · exact Or.inr fun k hk ↦ (Nat.le_zero.mp hk) ▸ h0
    · exact Or.inl ⟨0, le_rfl, h0⟩
  | n + 1 => by
    rcases prefix_decide_bool α n with ⟨k, hk, hα⟩ | hfalse
    · exact Or.inl ⟨k, Nat.le_succ_of_le hk, hα⟩
    · cases hn : α (n + 1)
      · exact Or.inr fun k hk ↦ (Nat.eq_or_lt_of_le hk).elim (· ▸ hn)
          fun hlt ↦ hfalse k (Nat.lt_succ_iff.mp hlt)
      · exact Or.inl ⟨n + 1, le_rfl, hn⟩

private lemma real_term_summable (α : ℕ → Bool) :
    Summable fun k : ℕ ↦ if α k then (1 / 2 : ℝ) ^ (k + 2) else 0 := by
  have hdom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) := by
    have h2 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 :=
      summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 2)
    simpa only [← pow_add] using h2
  exact Summable.of_nonneg_of_le (fun k ↦ by cases α k <;> positivity)
    (fun k ↦ by cases α k <;> simp) hdom

private lemma real_series_le_of_prefix_false (α : ℕ → Bool) (n : ℕ)
    (hfalse : ∀ k ≤ n, α k = false) :
    (∑' k : ℕ, if α k then (1 / 2 : ℝ) ^ (k + 2) else 0) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
  have hdom : Summable fun k : ℕ ↦ if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ (k + 2) else 0 := by
    have h2 : Summable fun k : ℕ ↦ if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ k else 0 := by
      convert summable_geometric_two.indicator {k | n + 1 ≤ k} using 1
      ext k; by_cases hk : n + 1 ≤ k <;> simp [Set.indicator, hk, one_div]; all_goals omega
    convert h2.mul_right ((2 : ℝ)⁻¹ ^ 2) using 1
    ext k; by_cases hk : n + 1 ≤ k <;> simp [hk, pow_add]
  have hle : (∑' k : ℕ, if α k then (1 / 2 : ℝ) ^ (k + 2) else 0) ≤
      ∑' k : ℕ, if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ (k + 2) else 0 :=
    (real_term_summable α).tsum_le_tsum (fun k ↦ by
      by_cases hk : n + 1 ≤ k
      · cases α k <;> simp [hk]
      · simp [hk, hfalse k (by omega)]) hdom
  have heq : (∑' k : ℕ, if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ (k + 2) else 0) = (1 / 2 : ℝ) ^ (n + 2) := by
    have hs : (fun k : ℕ ↦ if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ (k + 2) else 0) =
        fun k : ℕ ↦ (if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ k else 0) * (2 : ℝ)⁻¹ ^ 2 := by
      ext k; by_cases hk : n + 1 ≤ k <;> simp [hk, pow_add]
    rw [hs, tsum_mul_right, tsum_geometric_inv_two_ge (n + 1), one_div, pow_add]; ring
  exact hle.trans heq.le

/-- `prp: first2`(i) on `ℝ`: distributivity `(D_ℕ)` for `ℝ` implies `LPO`. -/
theorem hasIneqDistributivity_real_nat : HasIneqDistributivity ℝ ℕ → LPO := by
  intro hdist α
  let A : CompSubset ℝ := (ExtSubset.singleton (0 : ℝ)).toCompSubset
  let F : ℕ → CompSubset ℝ := fun n ↦
    ⟨⟨{x : ℝ | (1 / 2 : ℝ) ^ (n + 2) < x}, fun hxy hx ↦ hxy ▸ hx⟩,
     ⟨{x : ℝ | x ≤ (1 / 2 : ℝ) ^ (n + 2)}, fun hxy hx ↦ hxy ▸ hx⟩,
     fun x hx y hy ↦ (Real.ineq_iff_gt_or_lt x y).mpr (Or.inl (lt_of_le_of_lt hy hx))⟩
  let term : ℕ → ℝ := fun k ↦ if α k then (1 / 2 : ℝ) ^ (k + 2) else 0
  let xα : ℝ := ∑' k : ℕ, term k
  have hs := real_term_summable α
  have hge : ∀ k : ℕ, α k = true → (1 / 2 : ℝ) ^ (k + 2) ≤ xα := fun k hk ↦ by
    have ht : (1 / 2 : ℝ) ^ (k + 2) = term k := by simp [term, hk]
    exact ht ▸ hs.le_tsum k fun j _ ↦ by cases α j <;> positivity
  have hxα_nonneg : 0 ≤ xα := tsum_nonneg fun k ↦ by cases α k <;> positivity
  have hneg_lhs : xα ∈ (A.inter (CompSubset.iUnion F)).neg := by
    rw [hdist A F]; simp only [CompSubset.neg_iUnion, CompSubset.neg_inter,
      ExtSubset.mem_iInter_iff, ExtSubset.mem_union_iff, A, ExtSubset.toCompSubset_neg]
    intro n
    rcases prefix_decide_bool α n with ⟨k, _, hα⟩ | hfalse
    · exact Or.inl <| ExtSubset.mem_singleton_ineqCompl_iff.mpr <|
        (Real.ineq_iff_gt_or_lt xα 0).mpr (Or.inl (lt_of_lt_of_le (by positivity) (hge k hα)))
    · exact Or.inr (real_series_le_of_prefix_false α n hfalse)
  simp only [CompSubset.neg_inter, CompSubset.neg_iUnion, ExtSubset.mem_union_iff,
    ExtSubset.mem_iInter_iff, A, ExtSubset.toCompSubset_neg] at hneg_lhs
  rcases hneg_lhs with hA0 | hF0
  · have hpos : 0 < xα :=
      ((Real.ineq_iff_gt_or_lt xα 0).mp (ExtSubset.mem_singleton_ineqCompl_iff.mp hA0)).elim id
        fun h ↦ by linarith
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    rcases prefix_decide_bool α M with ⟨k, _, hα⟩ | hfalse
    · exact Or.inl ⟨k, hα⟩
    · have hpow : (1 / 2 : ℝ) ^ (M + 2) ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      exact False.elim (lt_irrefl xα (lt_of_le_of_lt
        ((real_series_le_of_prefix_false α M hfalse).trans hpow) hM))
  · refine Or.inr fun n ↦ ?_; cases hn : α n
    · rfl
    · have h1 := hge n hn; have h2 : xα ≤ (1 / 2 : ℝ) ^ (n + 3) := hF0 (n + 1)
      have h3 : (1 / 2 : ℝ) ^ (n + 3) < (1 / 2 : ℝ) ^ (n + 2) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
      linarith

section RatCauchySeqIneq

/-- Constant rational Cauchy sequence at `q : ℚ`. -/
def RatCauchySeq.ofRat (q : ℚ) : RatCauchySeq :=
  ⟨fun _ ↦ q, fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩⟩

/-- Strict order `x < y` on rational Cauchy sequences:
`∃ ε > 0, ∃ N, ∀ m ≥ N, ε ≤ y.seq m - x.seq m`. -/
def RatCauchySeq.lt (x y : RatCauchySeq) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ m ≥ N, ε ≤ y.seq m - x.seq m

theorem RatCauchySeq.lt_def (x y : RatCauchySeq) :
    x.lt y ↔ ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ m ≥ N, ε ≤ y.seq m - x.seq m := Iff.rfl

/-- Extensionality of `RatCauchySeq.lt` under co-convergence. -/
theorem RatCauchySeq.lt_congr {x x' y y' : RatCauchySeq} (hx : x ≈ x') (hy : y ≈ y')
    (hlt : x.lt y) : x'.lt y' := by
  rcases hlt with ⟨ε, hε, N, hN⟩; rcases hx (ε / 3) (by positivity) with ⟨N1, hN1⟩
  rcases hy (ε / 3) (by positivity) with ⟨N2, hN2⟩
  refine ⟨ε / 3, by positivity, max N (max N1 N2), fun m hm ↦ ?_⟩
  have h1 := hN m (le_trans (le_max_left _ _) hm)
  have h2 := abs_lt.mp (hN1 m (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm))
  have h3 := abs_lt.mp (hN2 m (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm))
  linarith

/-- Cotransitivity of `RatCauchySeq.lt`: `x < y → x < z ∨ z < y`. -/
theorem RatCauchySeq.lt_cotrans {x y : RatCauchySeq} (hlt : x.lt y) (z : RatCauchySeq) :
    x.lt z ∨ z.lt y := by
  rcases hlt with ⟨ε, hε, N, hN⟩
  rcases x.isCauchy (ε / 8) (by positivity) with ⟨N1, hN1⟩
  rcases y.isCauchy (ε / 8) (by positivity) with ⟨N2, hN2⟩
  rcases z.isCauchy (ε / 8) (by positivity) with ⟨N3, hN3⟩
  let M := max N (max N1 (max N2 N3)); have hM := hN M (le_max_left _ _)
  rcases le_or_gt (ε / 2) (z.seq M - x.seq M) with hcmp | hcmp
  · left; refine ⟨ε / 4, by positivity, M, fun m hm ↦ ?_⟩
    have hx := abs_lt.mp (hN1 m (by omega) M (by omega))
    have hz := abs_lt.mp (hN3 m (by omega) M (by omega)); linarith
  · right; refine ⟨ε / 4, by positivity, M, fun m hm ↦ ?_⟩
    have hy := abs_lt.mp (hN2 m (by omega) M (by omega))
    have hz := abs_lt.mp (hN3 m (by omega) M (by omega)); linarith

/-- Canonical Bishop inequality on `RatCauchySeq`: `x ≠ᵢ y ↔ x < y ∨ y < x`. -/
instance RatCauchySeq.instIneq : Ineq RatCauchySeq where
  toSetoid := RatCauchySeq.instSetoid
  ineq x y := x.lt y ∨ y.lt x
  irrefl_of_equiv {x y} hxy hne := by
    have hlt : ∀ {a b : RatCauchySeq}, a ≈ b → a.lt b → False := fun hab ⟨ε, hε, N, hN⟩ ↦ by
      rcases hab ε hε with ⟨N1, hN1⟩; have h1 := hN (max N N1) (le_max_left _ _)
      have h2 := abs_lt.mp (hN1 (max N N1) (le_max_right _ _)); linarith
    exact hne.elim (hlt hxy) (hlt (Setoid.symm hxy))

theorem RatCauchySeq.ineq_iff (x y : RatCauchySeq) : (x ≠ᵢ y) ↔ x.lt y ∨ y.lt x := Iff.rfl

/-- `RatCauchySeq.instIneq` is extensional. -/
instance RatCauchySeq.instIsExtIneq : IsExtIneq RatCauchySeq where
  ext hx hy h := h.elim (fun h1 ↦ Or.inl (lt_congr hx hy h1)) (fun h2 ↦ Or.inr (lt_congr hy hx h2))

/-- `RatCauchySeq.instIneq` is an apartness relation. -/
instance RatCauchySeq.instIsApartness : IsApartness RatCauchySeq where
  symm h := h.symm
  cotrans h z := h.elim
    (fun h1 ↦ (lt_cotrans h1 z).elim (fun a ↦ Or.inl (Or.inr a)) (fun b ↦ Or.inr (Or.inl b)))
    (fun h2 ↦ (lt_cotrans h2 z).elim (fun a ↦ Or.inr (Or.inr a)) (fun b ↦ Or.inl (Or.inl b)))

private lemma rat_geom_ico_sum (a : ℕ) :
    ∀ n : ℕ, ∑ k ∈ Finset.Ico a (a + n), (1 / 2 : ℚ) ^ (k + 2) =
      (1 / 2 : ℚ) ^ (a + 1) - (1 / 2 : ℚ) ^ (a + n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [show a + (n + 1) = a + n + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      rat_geom_ico_sum a n, pow_succ]; ring

private lemma rat_ico_sum_lt (α : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) < (1 / 2 : ℚ) ^ (a + 1) := by
  have h1 : (∑ i ∈ Finset.Ico a b, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) ≤
      ∑ i ∈ Finset.Ico a b, (1 / 2 : ℚ) ^ (i + 2) :=
    Finset.sum_le_sum fun i _ ↦ by cases α i <;> simp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [rat_geom_ico_sum a d] at h1
  linarith [show (0 : ℚ) < (1 / 2 : ℚ) ^ (a + d + 1) by positivity]

private lemma rat_half_pow_lt (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, (1 / 2 : ℚ) ^ (N + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  have hpow : (N : ℚ) + 1 ≤ (2 : ℚ) ^ (N + 1) := by
    have hnat : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self; exact_mod_cast hnat.le
  rw [one_div, inv_pow]; exact (inv_anti₀ (by positivity) hpow).trans_eq (one_div _).symm

private noncomputable def ratSeriesSeq (α : ℕ → Bool) : RatCauchySeq where
  seq m := ∑ k ∈ Finset.range m, if α k then (1 / 2 : ℚ) ^ (k + 2) else 0
  isCauchy ε hε := by
    obtain ⟨N, hN⟩ := rat_half_pow_lt ε hε; refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hb : ∀ a b : ℕ, N ≤ a → a ≤ b →
        (∑ i ∈ Finset.Ico a b, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) < ε := fun a b ha hab ↦
      lt_of_lt_of_le (rat_ico_sum_lt α hab)
        ((pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans hN.le)
    rcases le_total k m with hkm | hmk
    · have hd : (∑ i ∈ Finset.range m, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) -
          (∑ i ∈ Finset.range k, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) =
          ∑ i ∈ Finset.Ico k m, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0 := by
        rw [← Finset.sum_range_add_sum_Ico _ hkm]; ring
      rw [hd, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by cases α i <;> positivity)]
      exact hb k m hk hkm
    · have hd : (∑ i ∈ Finset.range m, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) -
          (∑ i ∈ Finset.range k, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) =
          -(∑ i ∈ Finset.Ico m k, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0) := by
        rw [← Finset.sum_range_add_sum_Ico _ hmk]; ring
      rw [hd, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by cases α i <;> positivity)]
      exact hb m k hm hmk

private lemma ratSeriesSeq_le_of_prefix_false (α : ℕ → Bool) (n m : ℕ)
    (hfalse : ∀ k ≤ n, α k = false) : (ratSeriesSeq α).seq m ≤ (1 / 2 : ℚ) ^ (n + 2) := by
  by_cases hm : m ≤ n + 1
  · have hz : (ratSeriesSeq α).seq m = 0 := by
      change ∑ k ∈ Finset.range m, (if α k then (1 / 2 : ℚ) ^ (k + 2) else 0) = 0
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [hfalse k (by have := Finset.mem_range.mp hk; omega)]
    rw [hz]; positivity
  · have hm' : n + 1 ≤ m := by omega
    have hs : (ratSeriesSeq α).seq m =
        ∑ k ∈ Finset.Ico (n + 1) m, if α k then (1 / 2 : ℚ) ^ (k + 2) else 0 := by
      change (∑ k ∈ Finset.range m, _) = _; rw [← Finset.sum_range_add_sum_Ico _ hm']
      have h0 : ∑ k ∈ Finset.range (n + 1), (if α k then (1 / 2 : ℚ) ^ (k + 2) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [hfalse k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [h0, zero_add]
    rw [hs]; exact (rat_ico_sum_lt α hm').le

private lemma ratSeriesSeq_ge_of_true (α : ℕ → Bool) {k m : ℕ} (hk : α k = true) (hm : k + 1 ≤ m) :
    (1 / 2 : ℚ) ^ (k + 2) ≤ (ratSeriesSeq α).seq m := by
  have hle := Finset.single_le_sum (f := fun i ↦ if α i then (1 / 2 : ℚ) ^ (i + 2) else 0)
    (fun i _ ↦ by cases α i <;> positivity) (Finset.mem_range.mpr hm)
  simpa [hk, ratSeriesSeq] using hle

/-- `prp: first2`(i) on `RatCauchySeq`: distributivity `(D_ℕ)` for Bishop's Cauchy reals
(`RatCauchySeq`) implies `LPO`. -/
theorem hasIneqDistributivity_ratCauchySeq_nat :
    HasIneqDistributivity RatCauchySeq ℕ → LPO := by
  intro hdist α
  let z0 : RatCauchySeq := RatCauchySeq.ofRat 0
  let A : CompSubset RatCauchySeq := (ExtSubset.singleton z0).toCompSubset
  let F : ℕ → CompSubset RatCauchySeq := fun n ↦
    let cn := RatCauchySeq.ofRat ((1 / 2 : ℚ) ^ (n + 2))
    { pos := ⟨{x : RatCauchySeq | cn.lt x}, fun hxy hx ↦
        RatCauchySeq.lt_congr (Setoid.refl cn) hxy hx⟩
      neg := ⟨{x : RatCauchySeq | ¬ cn.lt x}, fun hxy hx hlt ↦
        hx (RatCauchySeq.lt_congr (Setoid.refl cn) (Setoid.symm hxy) hlt)⟩
      disj := fun x hx y hy ↦ (RatCauchySeq.lt_cotrans hx y).elim (False.elim ∘ hy) Or.inr }
  let xα : RatCauchySeq := ratSeriesSeq α
  have hneg_lhs : xα ∈ (A.inter (CompSubset.iUnion F)).neg := by
    rw [hdist A F]; simp only [CompSubset.neg_iUnion, CompSubset.neg_inter,
      ExtSubset.mem_iInter_iff, ExtSubset.mem_union_iff, A, ExtSubset.toCompSubset_neg]
    intro n
    rcases prefix_decide_bool α n with ⟨k, _, hα⟩ | hfalse
    · exact Or.inl <| ExtSubset.mem_singleton_ineqCompl_iff.mpr <| Or.inr
        ⟨(1 / 2 : ℚ) ^ (k + 2), by positivity, k + 1, fun m hm ↦ by
          simpa [z0, RatCauchySeq.ofRat] using ratSeriesSeq_ge_of_true α hα hm⟩
    · refine Or.inr fun ⟨ε, hε, N, hN⟩ ↦ ?_
      have h1 := hN N le_rfl; have h2 := ratSeriesSeq_le_of_prefix_false α n N hfalse
      change ε ≤ xα.seq N - (1 / 2 : ℚ) ^ (n + 2) at h1; linarith
  simp only [CompSubset.neg_inter, CompSubset.neg_iUnion, ExtSubset.mem_union_iff,
    ExtSubset.mem_iInter_iff, A, ExtSubset.toCompSubset_neg] at hneg_lhs
  rcases hneg_lhs with hA0 | hF0
  · have hlt : z0.lt xα := (ExtSubset.mem_singleton_ineqCompl_iff.mp hA0).elim
      (fun ⟨ε, hε, N, hN⟩ ↦ by
        have hxN := hN N le_rfl
        have hnonneg : 0 ≤ xα.seq N := by
          change 0 ≤ ∑ i ∈ Finset.range N, if α i then (1 / 2 : ℚ) ^ (i + 2) else 0
          exact Finset.sum_nonneg fun i _ ↦ by cases α i <;> positivity
        change ε ≤ 0 - xα.seq N at hxN; linarith) id
    rcases hlt with ⟨ε, hε, N, hN⟩; obtain ⟨M, hM⟩ := rat_half_pow_lt ε hε
    rcases prefix_decide_bool α M with ⟨k, _, hα⟩ | hfalse
    · exact Or.inl ⟨k, hα⟩
    · have h1 := hN N le_rfl; have h2 := ratSeriesSeq_le_of_prefix_false α M N hfalse
      have hpow : (1 / 2 : ℚ) ^ (M + 2) ≤ (1 / 2 : ℚ) ^ (M + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      change ε ≤ xα.seq N - 0 at h1; linarith
  · refine Or.inr fun n ↦ ?_; cases hn : α n
    · rfl
    · refine False.elim (hF0 (n + 1) ⟨(1 / 2 : ℚ) ^ (n + 3), by positivity, n + 1, fun m hm ↦ ?_⟩)
      have hge := ratSeriesSeq_ge_of_true α hn hm
      have hpow : (1 / 2 : ℚ) ^ (n + 2) = 2 * (1 / 2 : ℚ) ^ (n + 3) := by rw [pow_succ]; ring
      change (1 / 2 : ℚ) ^ (n + 3) ≤ xα.seq m - (1 / 2 : ℚ) ^ (n + 3); linarith

end RatCauchySeqIneq

end Papers.arxiv_2312_17095
