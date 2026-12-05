module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.MinkowskiDefs

/-!
# Szlam's Asymmetric Ramsey-Type Theory and Subregular Colorings

Formalization of the Section 4 asymmetric Ramsey-type framework relating unit-distance-free sets,
translate avoidance, Szlam numbers `szlamNumber`, chromatic numbers, regular/subregular proper
colorings, and additive-isometry invariance:

* **Predicates and Szlam number**: `AvoidsUnitDist`, `AvoidsAllTranslates`,
  `RamseyTranslateProperty`, `szlamNumber`, `ramseyTranslateProperty_zero`,
  `ramseyTranslateProperty_mono`, `bddAbove_ramseyTranslateProperty_of_not`,
  `isGreatest_szlamNumber`, `szlamNumber_lt_of_not_ramseyTranslateProperty`.
* **Szlam's Lemma I**: `szlam_one_subregular`, `szlam_one`, `szlam_one_colorable`,
  `szlam_one_chromaticNumber_le`, `chromaticNumber_le_szlamNumber_add_one`.
* **Szlam's Lemma II**: `szlam_two`, `szlam_two_exists`.
* **Subregular converse**: `theorem_two_subset`, `szlamNumber_lt_of_isSubregularBy`,
  `bddAbove_ramseyTranslateProperty_of_isSubregularBy`, `theorem_two`.
* **Exact minimum subregular characterization**: `szlamNumber_add_one_eq_min_subregular`.
* **Additive-isometry transfer**: `ramseyTranslateProperty_iff_of_addIsometryEquiv`,
  `bddAbove_ramseyTranslateProperty_iff_of_addIsometryEquiv`, `szlamNumber_eq_of_addIsometryEquiv`,
  `minkowskiClosedBallOneIsometryEquiv`, `minkowskiClosedBallOneIsometryEquiv_add`.

## Main declarations

* `AvoidsUnitDist`, `avoidsUnitDist_def`, `avoidsUnitDist_iff`, `AvoidsAllTranslates`,
  `avoidsAllTranslates_def`, `avoidsAllTranslates_iff`, `RamseyTranslateProperty`,
  `ramseyTranslateProperty_def`, `ramseyTranslateProperty_iff`, `szlamNumber`, `szlamNumber_def`.
* `ramseyTranslateProperty_zero`, `ramseyTranslateProperty_mono`,
  `bddAbove_ramseyTranslateProperty_of_not`, `isGreatest_szlamNumber`,
  `szlamNumber_lt_of_not_ramseyTranslateProperty`.
* `szlam_one_subregular`, `szlam_one`, `szlam_one_colorable`, `szlam_one_chromaticNumber_le`,
  `chromaticNumber_le_szlamNumber_add_one`.
* `szlam_two`, `szlam_two_exists`.
* `theorem_two_subset`, `szlamNumber_lt_of_isSubregularBy`,
  `bddAbove_ramseyTranslateProperty_of_isSubregularBy`, `theorem_two`.
* `szlamNumber_add_one_eq_min_subregular`.
* `ramseyTranslateProperty_iff_of_addIsometryEquiv`,
  `bddAbove_ramseyTranslateProperty_iff_of_addIsometryEquiv`, `szlamNumber_eq_of_addIsometryEquiv`,
  `minkowskiClosedBallOneIsometryEquiv`, `minkowskiClosedBallOneIsometryEquiv_apply`,
  `minkowskiClosedBallOneIsometryEquiv_symm_apply`, `minkowskiClosedBallOneIsometryEquiv_add`.

## Source correspondence

* `szines.tex`, Section 4 (`\label{Szlam}`, lines 434--486,
  `arXiv:2301.13695v1`): Szlam numbers, and line 483 characterization (repaired).

## Formalization Notes

* Line 483 states that `k_n(C)` equals the minimum `k` admitting a subregular `k`-coloring,
  omitting `+ 1`; the exact identity is `szlamNumber_add_one_eq_min_subregular`.
* Lines 474--482: for a subregular `k`-coloring, the negated shift image
  has cardinality at most `k` (`theorem_two_subset`) and extends to cardinality `k` when
  `Infinite E` (`theorem_two`).
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph
open scoped Pointwise

/-! ### Unit-Distance Avoidance, Translate Avoidance, and Szlam Numbers -/

section Predicates

/-- A subset `R` of a metric space `E` avoids unit distance if no two points in `R` lie at
distance `1`. -/
def AvoidsUnitDist {E : Type*} [MetricSpace E] (R : Set E) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, Dist.dist x y ≠ 1

/-- Definitional unfolding of `AvoidsUnitDist`. -/
theorem avoidsUnitDist_def {E : Type*} [MetricSpace E] (R : Set E) :
    AvoidsUnitDist R ↔ ∀ x ∈ R, ∀ y ∈ R, Dist.dist x y ≠ 1 := by exact Iff.rfl

/-- Characterization of `AvoidsUnitDist`. -/
@[simp, grind =]
theorem avoidsUnitDist_iff {E : Type*} [MetricSpace E] (R : Set E) :
    AvoidsUnitDist R ↔ ∀ x ∈ R, ∀ y ∈ R, Dist.dist x y ≠ 1 := by exact Iff.rfl

/-- A subset `B` of an additive commutative group `E` avoids all translates of `K` if no
translate `K + m` is contained in `B`. -/
def AvoidsAllTranslates {E : Type*} [AddCommGroup E] (B K : Set E) : Prop :=
  ∀ m : E, ¬ ((fun x ↦ x + m) '' K ⊆ B)

/-- Definitional unfolding of `AvoidsAllTranslates`. -/
theorem avoidsAllTranslates_def {E : Type*} [AddCommGroup E] (B K : Set E) :
    AvoidsAllTranslates B K ↔ ∀ m : E, ¬ ((fun x ↦ x + m) '' K ⊆ B) := by exact Iff.rfl

/-- Characterization of `AvoidsAllTranslates`. -/
@[simp, grind =]
theorem avoidsAllTranslates_iff {E : Type*} [AddCommGroup E] (B K : Set E) :
    AvoidsAllTranslates B K ↔ ∀ m : E, ¬ ((fun x ↦ x + m) '' K ⊆ B) := by exact Iff.rfl

/-- The asymmetric Ramsey translate property at threshold `k` on a metric additive group `E`: for
every finite configuration `K` of cardinality at most `k` and every red-blue partition `(R, Rᶜ)`,
either `R` contains two points at unit distance or `Rᶜ` contains a translate of `K`. -/
def RamseyTranslateProperty (E : Type*) [MetricSpace E] [AddCommGroup E] (k : ℕ) : Prop :=
  ∀ (K : Finset E), K.card ≤ k → ∀ R : Set E,
    ¬ AvoidsUnitDist R ∨ ¬ AvoidsAllTranslates Rᶜ (K : Set E)

/-- Definitional unfolding of `RamseyTranslateProperty`. -/
theorem ramseyTranslateProperty_def (E : Type*) [MetricSpace E] [AddCommGroup E] (k : ℕ) :
    RamseyTranslateProperty E k ↔
      ∀ (K : Finset E), K.card ≤ k → ∀ R : Set E,
        ¬ AvoidsUnitDist R ∨ ¬ AvoidsAllTranslates Rᶜ (K : Set E) := by exact Iff.rfl

/-- Characterization of `RamseyTranslateProperty`. -/
@[simp, grind =]
theorem ramseyTranslateProperty_iff (E : Type*) [MetricSpace E] [AddCommGroup E] (k : ℕ) :
    RamseyTranslateProperty E k ↔
      ∀ (K : Finset E), K.card ≤ k → ∀ R : Set E,
        ¬ AvoidsUnitDist R ∨ ¬ AvoidsAllTranslates Rᶜ (K : Set E) := by exact Iff.rfl

/-- The Szlam number `szlamNumber E` of a metric additive group `E`: the supremum of all `k : ℕ`
satisfying `RamseyTranslateProperty E k`. -/
noncomputable def szlamNumber (E : Type*) [MetricSpace E] [AddCommGroup E] : ℕ :=
  sSup {k : ℕ | RamseyTranslateProperty E k}

/-- Definitional unfolding of `szlamNumber`. -/
theorem szlamNumber_def (E : Type*) [MetricSpace E] [AddCommGroup E] :
    szlamNumber E = sSup {k : ℕ | RamseyTranslateProperty E k} := by rfl

/-- `RamseyTranslateProperty E 0` holds for every metric additive group `E`. -/
theorem ramseyTranslateProperty_zero (E : Type*) [MetricSpace E] [AddCommGroup E] :
    RamseyTranslateProperty E 0 := by
  intro K hK R
  right
  have hK0 : K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hK)
  subst hK0
  intro hAv
  exact hAv 0 (by simp)

/-- `RamseyTranslateProperty E` is downward closed in the configuration-size bound `k`. -/
theorem ramseyTranslateProperty_mono {E : Type*} [MetricSpace E] [AddCommGroup E]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : RamseyTranslateProperty E k₂) :
    RamseyTranslateProperty E k₁ :=
  fun K hK R ↦ h K (hK.trans hk) R

/-- If `¬ RamseyTranslateProperty E k`, then `{m : ℕ | RamseyTranslateProperty E m}` is bounded
above by `k`. -/
theorem bddAbove_ramseyTranslateProperty_of_not {E : Type*} [MetricSpace E] [AddCommGroup E]
    {k : ℕ} (h : ¬ RamseyTranslateProperty E k) :
    BddAbove {m : ℕ | RamseyTranslateProperty E m} := by
  refine ⟨k, fun m hm ↦ ?_⟩
  by_contra hlt
  exact h (ramseyTranslateProperty_mono (Nat.lt_of_not_ge hlt).le hm)

/-- Whenever `BddAbove {k : ℕ | RamseyTranslateProperty E k}`, `szlamNumber E` is the greatest
element of `{k : ℕ | RamseyTranslateProperty E k}`. -/
theorem isGreatest_szlamNumber {E : Type*} [MetricSpace E] [AddCommGroup E]
    (hbdd : BddAbove {k : ℕ | RamseyTranslateProperty E k}) :
    IsGreatest {k : ℕ | RamseyTranslateProperty E k} (szlamNumber E) :=
  ⟨Nat.sSup_mem ⟨0, ramseyTranslateProperty_zero E⟩ hbdd, fun _ hk ↦ le_csSup hbdd hk⟩

/-- If `¬ RamseyTranslateProperty E k`, then `szlamNumber E < k`. -/
theorem szlamNumber_lt_of_not_ramseyTranslateProperty {E : Type*} [MetricSpace E] [AddCommGroup E]
    {k : ℕ} (h : ¬ RamseyTranslateProperty E k) : szlamNumber E < k := by
  have hbdd := bddAbove_ramseyTranslateProperty_of_not h
  have hmem := (isGreatest_szlamNumber hbdd).1
  by_contra hle
  exact h (ramseyTranslateProperty_mono (Nat.le_of_not_lt hle) hmem)

end Predicates

/-! ### Szlam's Lemma I -/

section SzlamOne

private lemma avoidsAllTranslates_nonempty {E : Type*} [AddCommGroup E] {B : Set E}
    {K : Finset E} (hB : AvoidsAllTranslates B (K : Set E)) : K.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  exact hB 0 (by simp)

private lemma dist_add_right_of_isIsometricVAdd {E : Type*} [MetricSpace E] [AddCommGroup E]
    [IsIsometricVAdd E E] (x y a : E) : Dist.dist (x + a) (y + a) = Dist.dist x y := by
  simp

/-- Szlam's Lemma I (subregular proper coloring construction): if a finite `k`-point configuration
`K` and a unit-distance-avoiding set `R` satisfy `AvoidsAllTranslates Rᶜ (K : Set E)` in a
translation-invariant metric additive group `E`, then `unitDistGraph E` admits a subregular proper
`k`-coloring `c` and a family `v : Fin k → E` with `IsSubregularBy c R v`. -/
theorem szlam_one_subregular {E : Type*} [MetricSpace E] [AddCommGroup E] [IsIsometricVAdd E E]
    {k : ℕ} {K : Finset E} {R : Set E} (hcard : K.card = k) (hR : AvoidsUnitDist R)
    (hB : AvoidsAllTranslates Rᶜ (K : Set E)) :
    ∃ c : (unitDistGraph E).Coloring (Fin k),
      IsSubregularColoring (c : E → Fin k) ∧ ∃ v : Fin k → E, IsSubregularBy c R v := by
  classical
  have hKne : K.Nonempty := avoidsAllTranslates_nonempty hB
  have hk_pos : 0 < k := hcard ▸ Finset.card_pos.mpr hKne
  let e : Fin k ≃ K := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let a : Fin k → E := fun i ↦ (e i).1
  have hex : ∀ x : E, ∃ i : Fin k, x + a i ∈ R := by
    intro x
    have hnot := hB x
    rw [Set.subset_def] at hnot
    push Not at hnot
    obtain ⟨_, ⟨y, hyK, rfl⟩, hyR⟩ := hnot
    have hyR' : x + y ∈ R := by simpa [add_comm] using hyR
    refine ⟨e.symm ⟨y, hyK⟩, ?_⟩
    simpa [a] using hyR'
  let cFn : E → Fin k := fun x ↦
    if x + a ⟨0, hk_pos⟩ ∈ R then ⟨0, hk_pos⟩ else Classical.choose (hex x)
  have hcFn_mem : ∀ x : E, x + a (cFn x) ∈ R := by
    intro x
    dsimp [cFn]
    split_ifs with h0
    · exact h0
    · exact Classical.choose_spec (hex x)
  have hcFn_valid : ∀ {x y : E}, (unitDistGraph E).Adj x y → cFn x ≠ cFn y := by
    intro x y hxy hcol
    rw [unitDistGraph_adj] at hxy
    have hdx : Dist.dist (x + a (cFn x)) (y + a (cFn x)) = 1 := by
      rw [dist_add_right_of_isIsometricVAdd, hxy]
    exact hR (x + a (cFn x)) (hcFn_mem x) (y + a (cFn x)) (hcol ▸ hcFn_mem y) hdx
  let c : (unitDistGraph E).Coloring (Fin k) := Coloring.mk cFn hcFn_valid
  refine ⟨c, ?_, fun i ↦ -a i, ?_⟩
  · rw [isSubregularColoring_iff]
    intro i
    refine ⟨a ⟨0, i.pos⟩ - a i, ?_⟩
    intro x hx
    change cFn x = i at hx
    have hxR : x + a i ∈ R := hx ▸ hcFn_mem x
    let y : E := x + a i - a ⟨0, i.pos⟩
    have hy0 : y + a ⟨0, hk_pos⟩ ∈ R := by
      have heq : a ⟨0, hk_pos⟩ = a ⟨0, i.pos⟩ := rfl
      rw [heq]
      simpa [y] using hxR
    have hcy : cFn y = ⟨0, i.pos⟩ := by
      dsimp [cFn]
      split_ifs
      rfl
    exact ⟨y, hcy, by simp [y]⟩
  · rw [isSubregularBy_iff]
    refine ⟨hR, fun i x hx ↦ ?_⟩
    change cFn x = i at hx
    exact ⟨x + a i, hx ▸ hcFn_mem x, by simp⟩

/-- Szlam's Lemma I: if a finite `k`-point configuration `K` and a unit-distance-avoiding set `R`
satisfy `AvoidsAllTranslates Rᶜ (K : Set E)`, then `unitDistGraph E` admits a proper
`k`-coloring `c` and a family `v : Fin k → E` with `IsSubregularBy c R v`. -/
theorem szlam_one {E : Type*} [MetricSpace E] [AddCommGroup E] [IsIsometricVAdd E E]
    {k : ℕ} {K : Finset E} {R : Set E} (hcard : K.card = k) (hR : AvoidsUnitDist R)
    (hB : AvoidsAllTranslates Rᶜ (K : Set E)) :
    ∃ c : (unitDistGraph E).Coloring (Fin k), ∃ v : Fin k → E, IsSubregularBy c R v :=
  let ⟨c, _, v, hv⟩ := szlam_one_subregular hcard hR hB
  ⟨c, v, hv⟩

/-- Szlam's Lemma I (colorability form): existence of a `k`-point configuration `K` and a
unit-distance-avoiding set `R` with `AvoidsAllTranslates Rᶜ (K : Set E)` implies `unitDistGraph E`
is `k`-colorable. -/
theorem szlam_one_colorable {E : Type*} [MetricSpace E] [AddCommGroup E] [IsIsometricVAdd E E]
    {k : ℕ} (h : ∃ (K : Finset E) (R : Set E),
      K.card = k ∧ AvoidsUnitDist R ∧ AvoidsAllTranslates Rᶜ (K : Set E)) :
    (unitDistGraph E).Colorable k :=
  let ⟨_, _, hcard, hR, hB⟩ := h
  let ⟨c, _⟩ := szlam_one hcard hR hB
  ⟨c⟩

/-- Szlam's Lemma I (chromatic-number bound): existence of a `k`-point configuration `K` and a
unit-distance-avoiding set `R` with `AvoidsAllTranslates Rᶜ (K : Set E)` implies
`(unitDistGraph E).chromaticNumber ≤ k`. -/
theorem szlam_one_chromaticNumber_le {E : Type*} [MetricSpace E] [AddCommGroup E]
    [IsIsometricVAdd E E] {k : ℕ}
    (h : ∃ (K : Finset E) (R : Set E),
      K.card = k ∧ AvoidsUnitDist R ∧ AvoidsAllTranslates Rᶜ (K : Set E)) :
    (unitDistGraph E).chromaticNumber ≤ k :=
  (szlam_one_colorable h).chromaticNumber_le

/-- Chromatic-number upper bound by Szlam's number: whenever
`BddAbove {k : ℕ | RamseyTranslateProperty E k}`,
`(unitDistGraph E).chromaticNumber ≤ szlamNumber E + 1`. -/
theorem chromaticNumber_le_szlamNumber_add_one {E : Type*} [MetricSpace E] [AddCommGroup E]
    [IsIsometricVAdd E E] (hbdd : BddAbove {k : ℕ | RamseyTranslateProperty E k}) :
    (unitDistGraph E).chromaticNumber ≤ szlamNumber E + 1 := by
  have hnot : ¬ RamseyTranslateProperty E (szlamNumber E + 1) := by
    intro hmem
    have hle := (isGreatest_szlamNumber hbdd).2 hmem
    omega
  rw [ramseyTranslateProperty_iff] at hnot
  push Not at hnot
  obtain ⟨K, hKcard, R, hR, hB⟩ := hnot
  have hcol : (unitDistGraph E).Colorable K.card :=
    szlam_one_colorable ⟨K, R, rfl, hR, hB⟩
  exact_mod_cast (hcol.mono hKcard).chromaticNumber_le

end SzlamOne

/-! ### Szlam's Lemma II -/

section SzlamTwo

private lemma dist_neg_neg_of_isIsometricVAdd {E : Type*} [MetricSpace E] [AddCommGroup E]
    [IsIsometricVAdd E E] (x y : E) : Dist.dist (-x) (-y) = Dist.dist x y := by
  have h := dist_vadd (x + y) (-x) (-y)
  have h1 : (x + y) +ᵥ (-x) = y := by simp [vadd_eq_add]
  have h2 : (x + y) +ᵥ (-y) = x := by simp [vadd_eq_add]
  rw [h1, h2, _root_.dist_comm] at h
  exact h.symm

/-- Szlam's Lemma II: given a regular proper `k`-coloring `c` of `unitDistGraph E` realized by
shift vectors `v : Fin k → E` (`{x | c x = i} = (· + v i) '' {x | c x = 0}`), the negated `0`-th
color class `R = Neg.neg '' {x | c x = 0}` avoids unit distance and there exists a `k`-point
configuration `K : Finset E` with `(K : Set E) = Set.range v` whose translates are all avoided by
`Rᶜ`. -/
theorem szlam_two {E : Type*} [MetricSpace E] [AddCommGroup E] [IsIsometricVAdd E E]
    {k : ℕ} [NeZero k] (c : (unitDistGraph E).Coloring (Fin k)) {v : Fin k → E}
    (hv : ∀ i : Fin k, {x : E | c x = i} = (fun x ↦ x + v i) '' {x : E | c x = 0}) :
    ∃ K : Finset E, (K : Set E) = Set.range v ∧ K.card = k ∧
      AvoidsUnitDist (Neg.neg '' {x : E | c x = 0}) ∧
      AvoidsAllTranslates (Neg.neg '' {x : E | c x = 0})ᶜ (K : Set E) := by
  classical
  have hc_reg : IsRegularColoring (c : E → Fin k) :=
    (isRegularColoring_iff_zero (c : E → Fin k)).mpr fun i ↦ ⟨v i, hv i⟩
  have hC0_ne : {x : E | c x = 0}.Nonempty := hc_reg.nonempty_colorClass 0
  have hv_inj : Function.Injective v := by
    intro i j hij
    obtain ⟨x₀, hx₀⟩ := hC0_ne
    have hi : x₀ + v i ∈ {x : E | c x = i} := by
      rw [hv i]
      exact ⟨x₀, hx₀, rfl⟩
    have hj : x₀ + v j ∈ {x : E | c x = j} := by
      rw [hv j]
      exact ⟨x₀, hx₀, rfl⟩
    change c (x₀ + v i) = i at hi
    change c (x₀ + v j) = j at hj
    rw [hij] at hi
    exact hi.symm.trans hj
  refine ⟨Finset.univ.image v, by simp, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ hv_inj, Finset.card_fin]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hd
    rw [dist_neg_neg_of_isIsometricVAdd] at hd
    exact c.valid (unitDistGraph_adj.mpr hd) (hx.trans hy.symm)
  · intro m hsub
    let j : Fin k := c (-m)
    have hmem : -m ∈ {x : E | c x = j} := rfl
    rw [hv j] at hmem
    obtain ⟨x, hx, hxm⟩ := hmem
    have hvjm : v j + m = -x := by
      dsimp only at hxm
      have hsum : x + (v j + m) = 0 := by
        rw [← add_assoc, hxm, neg_add_cancel]
      exact eq_neg_of_add_eq_zero_right hsum
    have hblue : v j + m ∈ (Neg.neg '' {x : E | c x = 0})ᶜ :=
      hsub ⟨v j, Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ j)), rfl⟩
    exact hblue ⟨x, hx, hvjm.symm⟩

/-- Szlam's Lemma II (existential form): any regular proper `k`-coloring of `unitDistGraph E`
yields a `k`-point configuration `K` and a unit-distance-avoiding set `R` such that `Rᶜ` avoids all
translates of `K`, and hence `szlamNumber E < k`. -/
theorem szlam_two_exists {E : Type*} [MetricSpace E] [AddCommGroup E] [IsIsometricVAdd E E]
    {k : ℕ} (c : (unitDistGraph E).Coloring (Fin k)) (hc : IsRegularColoring (c : E → Fin k)) :
    (∃ (K : Finset E) (R : Set E),
      K.card = k ∧ AvoidsUnitDist R ∧ AvoidsAllTranslates Rᶜ (K : Set E)) ∧
      szlamNumber E < k := by
  have hk_ne : NeZero k := ⟨(Fin.pos (c 0)).ne'⟩
  obtain ⟨v, _, hv⟩ := @IsRegularColoring.exists_shift_zero E _ k hk_ne (c : E → Fin k) hc
  obtain ⟨K, _, hcard, hR, hB⟩ := szlam_two c hv
  refine ⟨⟨K, Neg.neg '' {x : E | c x = 0}, hcard, hR, hB⟩, ?_⟩
  refine szlamNumber_lt_of_not_ramseyTranslateProperty ?_
  intro hram
  rcases hram K hcard.le (Neg.neg '' {x : E | c x = 0}) with hnotR | hnotB
  · exact hnotR hR
  · exact hnotB hB

end SzlamTwo

/-! ### Subregular Converse -/

section TheoremTwo

/-- Subregular converse on the negated shift image: if `c : (unitDistGraph E).Coloring (Fin k)`
satisfies `IsSubregularBy c C₁ v`, then there exists `K : Finset E` with
`(K : Set E) = Set.range (fun i ↦ -v i)` of cardinality at most `k` such that `C₁` avoids unit
distance, `C₁ᶜ` avoids all translates of `K`, and `szlamNumber E < k`. -/
theorem theorem_two_subset {E : Type*} [MetricSpace E] [AddCommGroup E]
    {k : ℕ} {c : (unitDistGraph E).Coloring (Fin k)} {C₁ : Set E} {v : Fin k → E}
    (hsub : IsSubregularBy c C₁ v) :
    (∃ K : Finset E, (K : Set E) = Set.range (fun i ↦ -v i) ∧
      K.card ≤ k ∧ AvoidsUnitDist C₁ ∧ AvoidsAllTranslates C₁ᶜ (K : Set E)) ∧
      szlamNumber E < k := by
  classical
  rw [isSubregularBy_iff] at hsub
  obtain ⟨hC₁_dist, hcov⟩ := hsub
  let K : Finset E := Finset.univ.image (fun i ↦ -v i)
  have hcard : K.card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have hR : AvoidsUnitDist C₁ := hC₁_dist
  have hB : AvoidsAllTranslates C₁ᶜ (K : Set E) := by
    intro m hm
    let i : Fin k := c m
    have hmem : m ∈ {x : E | c x = i} := rfl
    obtain ⟨x, hxC₁, hxm⟩ := hcov i hmem
    dsimp only at hxm
    have hneg : -v i + m = x := by
      rw [← hxm]
      abel
    have hblue : -v i + m ∈ C₁ᶜ :=
      hm ⟨-v i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩
    exact hblue (hneg ▸ hxC₁)
  refine ⟨⟨K, by simp [K], hcard, hR, hB⟩, ?_⟩
  refine szlamNumber_lt_of_not_ramseyTranslateProperty ?_
  intro hram
  rcases hram K hcard C₁ with hnotR | hnotB
  · exact hnotR hR
  · exact hnotB hB

/-- Any subregular coloring witness `IsSubregularBy c C₁ v` implies `szlamNumber E < k`. -/
theorem szlamNumber_lt_of_isSubregularBy {E : Type*} [MetricSpace E] [AddCommGroup E] {k : ℕ}
    {c : (unitDistGraph E).Coloring (Fin k)} {C₁ : Set E} {v : Fin k → E}
    (hsub : IsSubregularBy c C₁ v) : szlamNumber E < k :=
  (theorem_two_subset hsub).2

/-- Any subregular coloring witness `IsSubregularBy c C₁ v` implies that
`{m : ℕ | RamseyTranslateProperty E m}` is bounded above. -/
theorem bddAbove_ramseyTranslateProperty_of_isSubregularBy {E : Type*} [MetricSpace E]
    [AddCommGroup E] {k : ℕ} {c : (unitDistGraph E).Coloring (Fin k)} {C₁ : Set E}
    {v : Fin k → E} (hsub : IsSubregularBy c C₁ v) :
    BddAbove {m : ℕ | RamseyTranslateProperty E m} := by
  obtain ⟨⟨K, _, hcard, hR, hB⟩, _⟩ := theorem_two_subset hsub
  refine bddAbove_ramseyTranslateProperty_of_not (k := k) fun hram ↦ ?_
  rcases hram K hcard C₁ with hnotR | hnotB
  · exact hnotR hR
  · exact hnotB hB

/-- Subregular converse on infinite metric additive groups: if `c : (unitDistGraph E).Coloring
(Fin k)` satisfies `IsSubregularBy c C₁ v` and `[Infinite E]`, then there exists a `k`-point
configuration `K : Finset E` containing every `-v i` such that `C₁` avoids unit distance and
`C₁ᶜ` avoids all translates of `K`. -/
theorem theorem_two {E : Type*} [MetricSpace E] [AddCommGroup E] [Infinite E] {k : ℕ}
    {c : (unitDistGraph E).Coloring (Fin k)} {C₁ : Set E} {v : Fin k → E}
    (hsub : IsSubregularBy c C₁ v) :
    ∃ K : Finset E, K.card = k ∧ (∀ i : Fin k, -v i ∈ K) ∧
      AvoidsUnitDist C₁ ∧ AvoidsAllTranslates C₁ᶜ (K : Set E) := by
  classical
  obtain ⟨⟨K₀, hK₀_eq, hcard, hR, hB⟩, _⟩ := theorem_two_subset hsub
  obtain ⟨K, hK₀K, hKcard⟩ := Infinite.exists_superset_card_eq K₀ k hcard
  refine ⟨K, hKcard, fun i ↦ ?_, hR, ?_⟩
  · apply hK₀K
    rw [← Finset.mem_coe, hK₀_eq]
    exact ⟨i, rfl⟩
  · intro m hm
    apply hB m
    exact Set.Subset.trans (Set.image_mono (Finset.coe_subset.mpr hK₀K)) hm

end TheoremTwo

/-! ### Exact Minimum Subregular Characterization -/

section MinSubregular

/-- Exact minimum-subregular characterization: whenever `BddAbove {m : ℕ |
RamseyTranslateProperty E m}` holds in a translation-invariant metric additive group `E`,
`szlamNumber E + 1` equals the smallest positive `k` admitting a subregular proper `k`-coloring of
`unitDistGraph E`. -/
theorem szlamNumber_add_one_eq_min_subregular {E : Type*} [MetricSpace E] [AddCommGroup E]
    [IsIsometricVAdd E E] (hbdd : BddAbove {m : ℕ | RamseyTranslateProperty E m}) :
    szlamNumber E + 1 =
      sInf {k : ℕ | 0 < k ∧ ∃ c : (unitDistGraph E).Coloring (Fin k),
        IsSubregularColoring (c : E → Fin k)} := by
  let S : Set ℕ :=
    {k : ℕ | 0 < k ∧ ∃ c : (unitDistGraph E).Coloring (Fin k),
      IsSubregularColoring (c : E → Fin k)}
  change szlamNumber E + 1 = sInf S
  have hm_mem : RamseyTranslateProperty E (szlamNumber E) := (isGreatest_szlamNumber hbdd).1
  have hm1_not : ¬ RamseyTranslateProperty E (szlamNumber E + 1) := by
    intro hmem
    have hle := (isGreatest_szlamNumber hbdd).2 hmem
    omega
  rw [ramseyTranslateProperty_iff] at hm1_not
  push Not at hm1_not
  obtain ⟨K, hK_le, R, hR, hB⟩ := hm1_not
  have hK_eq : K.card = szlamNumber E + 1 := by
    refine le_antisymm hK_le ?_
    by_contra hlt
    have hle : K.card ≤ szlamNumber E := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
    rcases hm_mem K hle R with hnotR | hnotB
    · exact hnotR hR
    · exact hnotB hB
  obtain ⟨c, hc, _⟩ := szlam_one_subregular hK_eq hR hB
  have hm1_mem : szlamNumber E + 1 ∈ S := ⟨Nat.succ_pos _, c, hc⟩
  refine le_antisymm ?_ (Nat.sInf_le hm1_mem)
  refine le_csInf ⟨szlamNumber E + 1, hm1_mem⟩ ?_
  rintro k ⟨_, c', hc'⟩
  obtain ⟨C₁, v, hsub⟩ := hc'.exists_isSubregularBy
  exact Nat.succ_le_of_lt (szlamNumber_lt_of_isSubregularBy hsub)

end MinSubregular

/-! ### Additive-Isometry Transfer -/

section AdditiveIsometryTransfer

private lemma avoidsUnitDist_image_iff {E F : Type*} [MetricSpace E] [MetricSpace F]
    (e : E ≃ᵢ F) (R : Set E) : AvoidsUnitDist (e '' R) ↔ AvoidsUnitDist R := by
  simp only [avoidsUnitDist_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e.dist_eq]

private lemma avoidsAllTranslates_image_iff {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (e : E ≃ F) (hadd : ∀ x y : E, e (x + y) = e x + e y) (B K : Set E) :
    AvoidsAllTranslates (e '' B) (e '' K) ↔ AvoidsAllTranslates B K := by
  simp only [avoidsAllTranslates_iff]
  constructor
  · intro h m hm
    apply h (e m)
    rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    dsimp only
    rw [← hadd]
    exact ⟨x + m, hm ⟨x, hxK, rfl⟩, rfl⟩
  · intro h n hn
    apply h (e.symm n)
    rintro _ ⟨x, hxK, rfl⟩
    have hex : e x + n ∈ e '' B := hn ⟨e x, ⟨x, hxK, rfl⟩, rfl⟩
    rw [← e.apply_symm_apply n, ← hadd] at hex
    obtain ⟨y, hyB, hy⟩ := hex
    rwa [e.injective hy] at hyB

private lemma ramseyTranslateProperty_of_addIsometryEquiv {A B : Type*} [MetricSpace A]
    [AddCommGroup A] [MetricSpace B] [AddCommGroup B] (f : A ≃ᵢ B)
    (hf : ∀ x y : A, f (x + y) = f x + f y) (k : ℕ)
    (hram : RamseyTranslateProperty B k) : RamseyTranslateProperty A k := by
  intro K hK R
  classical
  have hcard : (K.image f).card ≤ k := Finset.card_image_le.trans hK
  have himg : (f '' R)ᶜ = f '' Rᶜ := by
    ext y
    constructor
    · intro hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      intro hmem
      exact hy ⟨f.symm y, hmem, f.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
      exact hx (f.injective hzx ▸ hz)
  rcases hram (K.image f) hcard (f '' R) with hnotR | hnotB
  · left
    rwa [avoidsUnitDist_image_iff] at hnotR
  · right
    rw [himg, Finset.coe_image] at hnotB
    exact fun hB ↦ hnotB ((avoidsAllTranslates_image_iff f.toEquiv hf Rᶜ (K : Set A)).mpr hB)

/-- An additive isometric equivalence `e : E ≃ᵢ F` preserves `RamseyTranslateProperty` at every
threshold `k`. -/
theorem ramseyTranslateProperty_iff_of_addIsometryEquiv {E F : Type*} [MetricSpace E]
    [AddCommGroup E] [MetricSpace F] [AddCommGroup F] (e : E ≃ᵢ F)
    (hadd : ∀ x y : E, e (x + y) = e x + e y) (k : ℕ) :
    RamseyTranslateProperty E k ↔ RamseyTranslateProperty F k := by
  have he_symm_add : ∀ u v : F, e.symm (u + v) = e.symm u + e.symm v := fun u v ↦ by
    apply e.injective
    rw [hadd, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨ramseyTranslateProperty_of_addIsometryEquiv e.symm he_symm_add k,
    ramseyTranslateProperty_of_addIsometryEquiv e hadd k⟩

/-- An additive isometric equivalence `e : E ≃ᵢ F` preserves `BddAbove` of
`{k : ℕ | RamseyTranslateProperty · k}`. -/
theorem bddAbove_ramseyTranslateProperty_iff_of_addIsometryEquiv {E F : Type*}
    [MetricSpace E] [AddCommGroup E] [MetricSpace F] [AddCommGroup F] (e : E ≃ᵢ F)
    (hadd : ∀ x y : E, e (x + y) = e x + e y) :
    BddAbove {k : ℕ | RamseyTranslateProperty E k} ↔
      BddAbove {k : ℕ | RamseyTranslateProperty F k} := by
  have hset : {k : ℕ | RamseyTranslateProperty E k} = {k : ℕ | RamseyTranslateProperty F k} :=
    Set.ext fun k ↦ ramseyTranslateProperty_iff_of_addIsometryEquiv e hadd k
  rw [hset]

/-- An additive isometric equivalence `e : E ≃ᵢ F` preserves `szlamNumber`. -/
theorem szlamNumber_eq_of_addIsometryEquiv {E F : Type*} [MetricSpace E] [AddCommGroup E]
    [MetricSpace F] [AddCommGroup F] (e : E ≃ᵢ F) (hadd : ∀ x y : E, e (x + y) = e x + e y) :
    szlamNumber E = szlamNumber F := by
  have hset : {k : ℕ | RamseyTranslateProperty E k} = {k : ℕ | RamseyTranslateProperty F k} :=
    Set.ext fun k ↦ ramseyTranslateProperty_iff_of_addIsometryEquiv e hadd k
  rw [szlamNumber_def, szlamNumber_def, hset]

/-- Canonical additive isometric equivalence between `MinkowskiNormedSpace (closedBall 0 1) _`
and the underlying normed space `E`. -/
noncomputable def minkowskiClosedBallOneIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    MinkowskiNormedSpace (closedBall (0 : E) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos) ≃ᵢ E where
  toEquiv := (MinkowskiNormedSpace.linearEquiv _ _).toEquiv
  isometry_toFun x y := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      MinkowskiNormedSpace.norm_eq_gauge, MinkowskiNormedSpace.ofMinkowski_sub,
      gauge_closedBall zero_le_one, div_one]
    rfl

/-- Evaluation of `minkowskiClosedBallOneIsometryEquiv`. -/
@[simp, grind =]
theorem minkowskiClosedBallOneIsometryEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (x : MinkowskiNormedSpace (closedBall (0 : E) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)) :
    minkowskiClosedBallOneIsometryEquiv x = x.ofMinkowski := by rfl

/-- Inverse evaluation of `minkowskiClosedBallOneIsometryEquiv`. -/
@[simp, grind =]
theorem minkowskiClosedBallOneIsometryEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) :
    (minkowskiClosedBallOneIsometryEquiv (E := E)).symm x =
      MinkowskiNormedSpace.toMinkowski _ _ x := by rfl

/-- Additivity of `minkowskiClosedBallOneIsometryEquiv`. -/
theorem minkowskiClosedBallOneIsometryEquiv_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (x y : MinkowskiNormedSpace (closedBall (0 : E) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)) :
    minkowskiClosedBallOneIsometryEquiv (x + y) =
      minkowskiClosedBallOneIsometryEquiv x + minkowskiClosedBallOneIsometryEquiv y := by rfl

end AdditiveIsometryTransfer

end Papers.arxiv_2301_13695
