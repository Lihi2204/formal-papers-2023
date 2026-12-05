module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Plastic pairs of
   metric spaces", arXiv:2301.06589, https://arxiv.org/abs/2301.06589v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127435. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06589.FiniteSharpness
import Mathlib.Tactic.Linarith

/-!
# An Infinite Strongly Plastic Metric Space That Is Not Uniformly EC-Plastic

This module formalizes Section 2.3 of V. Kadets and O. Zavarzina, *Plastic pairs of metric spaces*
(`arXiv:2301.06589v1`), constructing an infinite metric space `NonUniformPlasticSpace` as a
countable disjoint union of finite sharp pieces `Option (Fin (2 * n + 5))` whose inter-piece
distances equal `3 / 2`. Every noncontractive self-map of `NonUniformPlasticSpace` preserves each
piece bijectively and is therefore a bijective isometry, making the space strongly plastic and
EC-plastic, while piece-supported permutations drive the self-plasticity modulus to `0` on
`(0, 1)`, refuting uniform EC-plasticity. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_06589.NonUniformPlasticSpace`,
  `Papers.arxiv_2301_06589.instMetricSpaceNonUniformPlasticSpace`,
  `Papers.arxiv_2301_06589.instInfiniteNonUniformPlasticSpace`: the countable metric disjoint
  union `Σ n : ℕ, Option (Fin (2 * n + 5))`.
- `Papers.arxiv_2301_06589.plasticityModulus_nonUniformPlasticSpace_eq_zero`,
  `Papers.arxiv_2301_06589.not_isUniformlyECPlasticSpace_nonUniformPlasticSpace`,
  `Papers.arxiv_2301_06589.not_isUniformlyStronglyPlasticSpace_nonUniformPlasticSpace`:
  vanishing of the plasticity modulus for `ε ∈ (0, 1)` and failure of uniform EC-plasticity.
- `Papers.arxiv_2301_06589.bijective_and_isometry_of_isNoncontractive_nonUniformPlasticSpace`,
  `Papers.arxiv_2301_06589.isStronglyPlasticSpace_nonUniformPlasticSpace`,
  `Papers.arxiv_2301_06589.isECPlasticSpace_nonUniformPlasticSpace`,
  `Papers.arxiv_2301_06589.exists_infinite_stronglyPlastic_not_uniformlyECPlastic`: strong
  plasticity and EC-plasticity of `NonUniformPlasticSpace`.

## Source correspondence

- `main.tex`, Section 2.3 (`\label{subsec-finite-applic}`,
  lines 368–401):
  - Construction of `X = ⋃_{n=1}^∞ X_n` (lines 375–386): `NonUniformPlasticSpace`,
    `instMetricSpaceNonUniformPlasticSpace`, `instInfiniteNonUniformPlasticSpace`
  - Step **(A)** (lines 387–388): `plasticityModulus_nonUniformPlasticSpace_eq_zero`,
    `not_isUniformlyECPlasticSpace_nonUniformPlasticSpace`,
    `not_isUniformlyStronglyPlasticSpace_nonUniformPlasticSpace`
  - Step **(B)** (lines 389–393):
    `bijective_and_isometry_of_isNoncontractive_nonUniformPlasticSpace`,
    `isStronglyPlasticSpace_nonUniformPlasticSpace`,
    `isECPlasticSpace_nonUniformPlasticSpace`,
    `exists_infinite_stronglyPlastic_not_uniformlyECPlastic`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06589

open Function Set
open scoped ENNReal

/-! ### Piece parameters and finite sharp blocks with sentinel points -/

/-- Distance lower-bound parameter `a_n = 1 + 1 / (10 * (n + 1))` on the `n`-th finite piece. -/
noncomputable def pieceOffset (n : ℕ) : ℝ :=
  1 + 1 / (10 * ((n : ℝ) + 1))

/-- Unfolding equation for `pieceOffset`. -/
theorem pieceOffset_def (n : ℕ) : pieceOffset n = 1 + 1 / (10 * ((n : ℝ) + 1)) := by rfl

private lemma one_lt_pieceOffset (n : ℕ) : 1 < pieceOffset n := by
  have hpos : 0 < 1 / (10 * ((n : ℝ) + 1)) := div_pos one_pos (by positivity)
  linarith [pieceOffset_def n]

private lemma pieceOffset_le (n : ℕ) : pieceOffset n ≤ 11 / 10 := by
  have h1 : (10 : ℝ) ≤ 10 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [pieceOffset_def n, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) h1]

private lemma pieceOffset_strictAnti {k m : ℕ} (hkm : k < m) :
    pieceOffset m < pieceOffset k := by
  have hlt : 10 * ((k : ℝ) + 1) < 10 * ((m : ℝ) + 1) := by
    have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
    linarith
  have hdiv := one_div_lt_one_div_of_lt (by positivity : 0 < 10 * ((k : ℝ) + 1)) hlt
  linarith [pieceOffset_def m, pieceOffset_def k]

/-- Contraction defect bound `δ_n = 1 / (M(2 * n + 5) - 1)` on the `n`-th finite piece. -/
noncomputable def pieceDefect (n : ℕ) : ℝ :=
  1 / ((maxOrbitPeriod (2 * n + 5) : ℝ) - 1)

/-- Unfolding equation for `pieceDefect`. -/
theorem pieceDefect_def (n : ℕ) :
    pieceDefect n = 1 / ((maxOrbitPeriod (2 * n + 5) : ℝ) - 1) := by rfl

private lemma pieceDefect_pos (n : ℕ) : 0 < pieceDefect n := by
  rw [pieceDefect_def]
  exact div_pos one_pos (maxOrbitPeriod_cast_sub_one_pos (by omega))

private lemma exists_pieceDefect_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, pieceDefect n < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hM : ((n : ℝ) + 1) ≤ (maxOrbitPeriod (2 * n + 5) : ℝ) - 1 := by
    rw [maxOrbitPeriod_two_mul_add_five]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  have hle : pieceDefect n ≤ 1 / ((n : ℝ) + 1) :=
    pieceDefect_def n ▸ one_div_le_one_div_of_le hn_pos hM
  have h1 : 1 < δ * ((n : ℝ) + 1) := by
    have := (div_lt_iff₀ hδ).mp (by linarith : 1 / δ < (n : ℝ) + 1)
    linarith
  exact ⟨n, hle.trans_lt ((div_lt_iff₀ hn_pos).mpr h1)⟩

private lemma pieceSharpExists (n : ℕ) :
    ∃ (m : MetricSpace (Fin (2 * n + 5))) (f : Fin (2 * n + 5) → Fin (2 * n + 5)),
      Bijective f ∧
      (∀ u v : Fin (2 * n + 5), u ≠ v →
        @dist (Fin (2 * n + 5)) m.toDist u v ∈ Set.Icc (pieceOffset n) (pieceOffset n + 1)) ∧
      (∃ x₁ y₁ : Fin (2 * n + 5),
        @dist (Fin (2 * n + 5)) m.toDist (f x₁) (f y₁) =
          @dist (Fin (2 * n + 5)) m.toDist x₁ y₁ + 1) ∧
      (∀ u v : Fin (2 * n + 5),
        @dist (Fin (2 * n + 5)) m.toDist u v - pieceDefect n ≤
          @dist (Fin (2 * n + 5)) m.toDist (f u) (f v)) := by
  simpa only [pieceDefect_def] using
    exists_sharpFiniteMetricSpace (N := 2 * n + 5) (by omega) zero_lt_one
      (one_lt_pieceOffset n).le

@[instance_reducible]
private noncomputable def pieceBaseMetric (n : ℕ) : MetricSpace (Fin (2 * n + 5)) :=
  (pieceSharpExists n).choose

private noncomputable def pieceBaseMap (n : ℕ) : Fin (2 * n + 5) → Fin (2 * n + 5) :=
  (pieceSharpExists n).choose_spec.choose

private lemma pieceBaseSpec (n : ℕ) :
    Bijective (pieceBaseMap n) ∧
    (∀ u v : Fin (2 * n + 5), u ≠ v →
      @dist (Fin (2 * n + 5)) (pieceBaseMetric n).toDist u v ∈
        Set.Icc (pieceOffset n) (pieceOffset n + 1)) ∧
    (∃ x₁ y₁ : Fin (2 * n + 5),
      @dist (Fin (2 * n + 5)) (pieceBaseMetric n).toDist
        (pieceBaseMap n x₁) (pieceBaseMap n y₁) =
        @dist (Fin (2 * n + 5)) (pieceBaseMetric n).toDist x₁ y₁ + 1) ∧
    (∀ u v : Fin (2 * n + 5),
      @dist (Fin (2 * n + 5)) (pieceBaseMetric n).toDist u v - pieceDefect n ≤
        @dist (Fin (2 * n + 5)) (pieceBaseMetric n).toDist
          (pieceBaseMap n u) (pieceBaseMap n v)) :=
  (pieceSharpExists n).choose_spec.choose_spec

/-- Intra-piece metric on `Option (Fin (2 * n + 5))` adjoining sentinel `none` at distance
`pieceOffset n + 1` from every `some x`. -/
noncomputable def pieceDist (n : ℕ) :
    Option (Fin (2 * n + 5)) → Option (Fin (2 * n + 5)) → ℝ
  | none, none => 0
  | none, some _ => pieceOffset n + 1
  | some _, none => pieceOffset n + 1
  | some x, some y => @dist (Fin (2 * n + 5)) (pieceBaseMetric n).toDist x y

private lemma pieceDist_self (n : ℕ) (u : Option (Fin (2 * n + 5))) : pieceDist n u u = 0 := by
  cases u with
  | none => rfl
  | some x => exact @dist_self (Fin (2 * n + 5)) (pieceBaseMetric n).toPseudoMetricSpace x

private lemma pieceDist_comm (n : ℕ) (u v : Option (Fin (2 * n + 5))) :
    pieceDist n u v = pieceDist n v u := by
  cases u <;> cases v
  · rfl
  · rfl
  · rfl
  · exact @dist_comm (Fin (2 * n + 5)) (pieceBaseMetric n).toPseudoMetricSpace _ _

private lemma pieceDist_mem_Icc (n : ℕ) {u v : Option (Fin (2 * n + 5))} (huv : u ≠ v) :
    pieceDist n u v ∈ Set.Icc (pieceOffset n) (pieceOffset n + 1) := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some _ => dsimp [pieceDist]; exact ⟨by linarith, le_rfl⟩
  | some x =>
    cases v with
    | none => dsimp [pieceDist]; exact ⟨by linarith, le_rfl⟩
    | some y => exact (pieceBaseSpec n).2.1 x y fun h ↦ huv (congrArg some h)

private lemma pieceDist_nonneg (n : ℕ) (u v : Option (Fin (2 * n + 5))) :
    0 ≤ pieceDist n u v := by
  by_cases huv : u = v
  · subst huv; simp [pieceDist_self]
  · linarith [(pieceDist_mem_Icc n huv).1, one_lt_pieceOffset n]

private lemma pieceDist_le_offset_add_one (n : ℕ) (u v : Option (Fin (2 * n + 5))) :
    pieceDist n u v ≤ pieceOffset n + 1 := by
  by_cases huv : u = v
  · subst huv; linarith [pieceDist_self n u, one_lt_pieceOffset n]
  · exact (pieceDist_mem_Icc n huv).2

@[instance_reducible]
private noncomputable def pieceMetricSpace (n : ℕ) :
    MetricSpace (Option (Fin (2 * n + 5))) where
  dist := pieceDist n
  dist_self := pieceDist_self n
  dist_comm := pieceDist_comm n
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw; linarith [pieceDist_self n u, pieceDist_nonneg n u v, pieceDist_nonneg n v u]
    · by_cases huv : u = v
      · subst huv; simp [pieceDist_self]
      · by_cases hvw : v = w
        · subst hvw; simp [pieceDist_self]
        · linarith [(pieceDist_mem_Icc n huw).2, (pieceDist_mem_Icc n huv).1,
            (pieceDist_mem_Icc n hvw).1, one_lt_pieceOffset n]
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne; linarith [(pieceDist_mem_Icc n hne).1, one_lt_pieceOffset n]

private noncomputable def pieceMap (n : ℕ) :
    Option (Fin (2 * n + 5)) → Option (Fin (2 * n + 5)) :=
  Option.map (pieceBaseMap n)

private lemma pieceMap_bijective (n : ℕ) : Bijective (pieceMap n) := by
  let e : Fin (2 * n + 5) ≃ Fin (2 * n + 5) :=
    Equiv.ofBijective (pieceBaseMap n) (pieceBaseSpec n).1
  have heq : pieceMap n = Equiv.optionCongr e := by ext (_ | _) <;> rfl
  exact heq ▸ (Equiv.optionCongr e).bijective

private lemma pieceMap_contr (n : ℕ) (u v : Option (Fin (2 * n + 5))) :
    pieceDist n u v - pieceDefect n ≤ pieceDist n (pieceMap n u) (pieceMap n v) := by
  have hpos := (pieceDefect_pos n).le
  cases u <;> cases v
  · simp [pieceDist, pieceMap, hpos]
  · simp [pieceDist, pieceMap, hpos]
  · simp [pieceDist, pieceMap, hpos]
  · exact (pieceBaseSpec n).2.2.2 _ _

/-! ### Countable metric disjoint union `NonUniformPlasticSpace` -/

/-- The countable disjoint union `Σ n : ℕ, Option (Fin (2 * n + 5))` of sharp finite pieces with
sentinel points, carrying intra-piece metrics `pieceDist` and inter-piece distance `3 / 2`. -/
@[expose] def NonUniformPlasticSpace : Type :=
  Σ n : ℕ, Option (Fin (2 * n + 5))

/-- Canonical constructor embedding piece `n` into `NonUniformPlasticSpace`. -/
def NonUniformPlasticSpace.mk (n : ℕ) (u : Option (Fin (2 * n + 5))) : NonUniformPlasticSpace :=
  ⟨n, u⟩

/-- Distance function on `NonUniformPlasticSpace`, equal to `pieceDist` within each piece and
`3 / 2` between distinct pieces. -/
noncomputable def nonUniformPlasticDist :
    NonUniformPlasticSpace → NonUniformPlasticSpace → ℝ
  | ⟨n, u⟩, ⟨m, v⟩ => if h : n = m then pieceDist m (h ▸ u) v else (3 : ℝ) / 2

private lemma nonUniformPlasticDist_mk_same (n : ℕ) (u v : Option (Fin (2 * n + 5))) :
    nonUniformPlasticDist (NonUniformPlasticSpace.mk n u) (NonUniformPlasticSpace.mk n v) =
      pieceDist n u v := by
  simp [NonUniformPlasticSpace.mk, nonUniformPlasticDist]

private lemma nonUniformPlasticDist_mk_ne {n m : ℕ} (h : n ≠ m)
    (u : Option (Fin (2 * n + 5))) (v : Option (Fin (2 * m + 5))) :
    nonUniformPlasticDist (NonUniformPlasticSpace.mk n u) (NonUniformPlasticSpace.mk m v) =
      (3 : ℝ) / 2 := by
  simp [NonUniformPlasticSpace.mk, nonUniformPlasticDist, h]

/-- Metric space instance on `NonUniformPlasticSpace` with intra-piece distance `pieceDist n` and
inter-piece distance `3 / 2`. -/
noncomputable instance instMetricSpaceNonUniformPlasticSpace :
    MetricSpace NonUniformPlasticSpace where
  dist := nonUniformPlasticDist
  dist_self := fun ⟨n, u⟩ ↦ by
    change nonUniformPlasticDist (NonUniformPlasticSpace.mk n u)
      (NonUniformPlasticSpace.mk n u) = 0
    rw [nonUniformPlasticDist_mk_same, pieceDist_self]
  dist_comm := fun ⟨n, u⟩ ⟨m, v⟩ ↦ by
    change nonUniformPlasticDist (NonUniformPlasticSpace.mk n u)
      (NonUniformPlasticSpace.mk m v) =
      nonUniformPlasticDist (NonUniformPlasticSpace.mk m v) (NonUniformPlasticSpace.mk n u)
    by_cases hnm : n = m
    · subst hnm; rw [nonUniformPlasticDist_mk_same, nonUniformPlasticDist_mk_same, pieceDist_comm]
    · rw [nonUniformPlasticDist_mk_ne hnm, nonUniformPlasticDist_mk_ne (Ne.symm hnm)]
  dist_triangle := fun ⟨n, u⟩ ⟨m, v⟩ ⟨l, w⟩ ↦ by
    change nonUniformPlasticDist (NonUniformPlasticSpace.mk n u)
        (NonUniformPlasticSpace.mk l w) ≤
      nonUniformPlasticDist (NonUniformPlasticSpace.mk n u) (NonUniformPlasticSpace.mk m v) +
        nonUniformPlasticDist (NonUniformPlasticSpace.mk m v) (NonUniformPlasticSpace.mk l w)
    have hnonneg : ∀ a x b y, 0 ≤ nonUniformPlasticDist
        (NonUniformPlasticSpace.mk a x) (NonUniformPlasticSpace.mk b y) := fun a x b y ↦ by
      by_cases hab : a = b
      · subst hab; rw [nonUniformPlasticDist_mk_same]; exact pieceDist_nonneg a x y
      · rw [nonUniformPlasticDist_mk_ne hab]; norm_num
    by_cases hpr : NonUniformPlasticSpace.mk n u = NonUniformPlasticSpace.mk l w
    · rw [← hpr, nonUniformPlasticDist_mk_same, pieceDist_self]
      linarith [hnonneg n u m v, hnonneg m v n u]
    · by_cases hpq : NonUniformPlasticSpace.mk n u = NonUniformPlasticSpace.mk m v
      · rw [← hpq, nonUniformPlasticDist_mk_same, pieceDist_self]; linarith
      · by_cases hqr : NonUniformPlasticSpace.mk m v = NonUniformPlasticSpace.mk l w
        · rw [hqr, nonUniformPlasticDist_mk_same, pieceDist_self]; linarith
        · by_cases hnl : n = l
          · subst hnl
            rw [nonUniformPlasticDist_mk_same]
            have huw : u ≠ w := fun h ↦ hpr (congrArg _ h)
            have hub := (pieceDist_mem_Icc n huw).2
            have ha_le := pieceOffset_le n
            by_cases hnm : n = m
            · subst hnm
              rw [nonUniformPlasticDist_mk_same, nonUniformPlasticDist_mk_same]
              have huv : u ≠ v := fun h ↦ hpq (congrArg _ h)
              have hvw : v ≠ w := fun h ↦ hqr (congrArg _ h)
              linarith [(pieceDist_mem_Icc n huv).1, (pieceDist_mem_Icc n hvw).1,
                one_lt_pieceOffset n]
            · rw [nonUniformPlasticDist_mk_ne hnm, nonUniformPlasticDist_mk_ne (Ne.symm hnm)]
              linarith
          · rw [nonUniformPlasticDist_mk_ne hnl]
            by_cases hnm : n = m
            · subst hnm
              rw [nonUniformPlasticDist_mk_same, nonUniformPlasticDist_mk_ne hnl]
              have huv : u ≠ v := fun h ↦ hpq (congrArg _ h)
              linarith [(pieceDist_mem_Icc n huv).1, one_lt_pieceOffset n]
            · rw [nonUniformPlasticDist_mk_ne hnm]
              by_cases hml : m = l
              · subst hml
                rw [nonUniformPlasticDist_mk_same]
                have hvw : v ≠ w := fun h ↦ hqr (congrArg _ h)
                linarith [(pieceDist_mem_Icc m hvw).1, one_lt_pieceOffset m]
              · rw [nonUniformPlasticDist_mk_ne hml]; linarith
  eq_of_dist_eq_zero := fun {p q} h ↦ by
    rcases p with ⟨n, u⟩; rcases q with ⟨m, v⟩
    change nonUniformPlasticDist (NonUniformPlasticSpace.mk n u)
      (NonUniformPlasticSpace.mk m v) = 0 at h
    by_cases hnm : n = m
    · subst hnm
      rw [nonUniformPlasticDist_mk_same] at h
      exact congrArg (NonUniformPlasticSpace.mk n)
        (@eq_of_dist_eq_zero _ (pieceMetricSpace n) u v h)
    · rw [nonUniformPlasticDist_mk_ne hnm] at h; linarith

/-- `NonUniformPlasticSpace` is infinite via the sentinel embedding `n ↦ mk n none`. -/
instance instInfiniteNonUniformPlasticSpace : Infinite NonUniformPlasticSpace :=
  Infinite.of_injective (fun n : ℕ ↦ NonUniformPlasticSpace.mk n none)
    fun _ _ h ↦ (Sigma.mk.inj h).1

/-- Distance between two points in the same piece `n` of `NonUniformPlasticSpace`. -/
@[simp] theorem dist_mk_same (n : ℕ) (u v : Option (Fin (2 * n + 5))) :
    dist (NonUniformPlasticSpace.mk n u) (NonUniformPlasticSpace.mk n v) = pieceDist n u v :=
  nonUniformPlasticDist_mk_same n u v

/-- Distance between two points in distinct pieces `n ≠ m` of `NonUniformPlasticSpace`. -/
theorem dist_mk_ne {n m : ℕ} (h : n ≠ m)
    (u : Option (Fin (2 * n + 5))) (v : Option (Fin (2 * m + 5))) :
    dist (NonUniformPlasticSpace.mk n u) (NonUniformPlasticSpace.mk m v) = (3 : ℝ) / 2 :=
  nonUniformPlasticDist_mk_ne h u v

/-! ### Part (A): Failure of uniform EC-plasticity -/

private noncomputable def pieceExtEquiv (n : ℕ) :
    NonUniformPlasticSpace ≃ NonUniformPlasticSpace :=
  let e := Equiv.ofBijective (pieceMap n) (pieceMap_bijective n)
  { toFun := fun ⟨m, u⟩ ↦
      if h : m = n then NonUniformPlasticSpace.mk n (e (h ▸ u))
      else NonUniformPlasticSpace.mk m u
    invFun := fun ⟨m, u⟩ ↦
      if h : m = n then NonUniformPlasticSpace.mk n (e.symm (h ▸ u))
      else NonUniformPlasticSpace.mk m u
    left_inv := fun ⟨m, u⟩ ↦ by
      dsimp [NonUniformPlasticSpace.mk]
      by_cases h : m = n
      · subst h; simp; rfl
      · simp [h]; rfl
    right_inv := fun ⟨m, u⟩ ↦ by
      dsimp [NonUniformPlasticSpace.mk]
      by_cases h : m = n
      · subst h; simp; rfl
      · simp [h]; rfl }

private lemma pieceExtEquiv_mk_same (n : ℕ) (u : Option (Fin (2 * n + 5))) :
    pieceExtEquiv n (NonUniformPlasticSpace.mk n u) =
      NonUniformPlasticSpace.mk n (pieceMap n u) := by
  simp [pieceExtEquiv, NonUniformPlasticSpace.mk]; rfl

private lemma pieceExtEquiv_mk_ne {n m : ℕ} (h : m ≠ n) (u : Option (Fin (2 * m + 5))) :
    pieceExtEquiv n (NonUniformPlasticSpace.mk m u) = NonUniformPlasticSpace.mk m u := by
  simp [pieceExtEquiv, NonUniformPlasticSpace.mk, h]; rfl

private lemma plasticityModulus_le_pieceDefect (n : ℕ) {ε : ℝ} (hε : ε < 1) :
    Metric.plasticityModulus NonUniformPlasticSpace NonUniformPlasticSpace ε ≤
      ENNReal.ofReal (pieceDefect n) := by
  obtain ⟨x₁, y₁, hexp_n⟩ := (pieceBaseSpec n).2.2.1
  refine Metric.plasticityModulus_le_of_exists_bijective (pieceExtEquiv n).bijective ?_ ?_
  · refine ⟨NonUniformPlasticSpace.mk n (some x₁), NonUniformPlasticSpace.mk n (some y₁), ?_⟩
    rw [pieceExtEquiv_mk_same, pieceExtEquiv_mk_same, dist_mk_same, dist_mk_same]
    change pieceDist n (some x₁) (some y₁) + ε <
      pieceDist n (some (pieceBaseMap n x₁)) (some (pieceBaseMap n y₁))
    simp only [pieceDist]; linarith
  · rintro ⟨m, u⟩ ⟨l, v⟩
    change dist (NonUniformPlasticSpace.mk m u) (NonUniformPlasticSpace.mk l v) - pieceDefect n ≤
      dist (pieceExtEquiv n (NonUniformPlasticSpace.mk m u))
        (pieceExtEquiv n (NonUniformPlasticSpace.mk l v))
    have hpos := (pieceDefect_pos n).le
    by_cases hml : m = l
    · subst hml
      by_cases hmn : m = n
      · subst hmn
        rw [pieceExtEquiv_mk_same, pieceExtEquiv_mk_same, dist_mk_same, dist_mk_same]
        exact pieceMap_contr m u v
      · rw [pieceExtEquiv_mk_ne hmn, pieceExtEquiv_mk_ne hmn]; linarith
    · have himg : ∀ k w, ∃ w',
          pieceExtEquiv n (NonUniformPlasticSpace.mk k w) = NonUniformPlasticSpace.mk k w' := by
        intro k w
        by_cases hk : k = n
        · subst hk; exact ⟨pieceMap k w, pieceExtEquiv_mk_same k w⟩
        · exact ⟨w, pieceExtEquiv_mk_ne hk w⟩
      obtain ⟨u', hu'⟩ := himg m u
      obtain ⟨v', hv'⟩ := himg l v
      rw [hu', hv', dist_mk_ne hml, dist_mk_ne hml]; linarith

/-- For every `ε ∈ (0, 1)`, the self-plasticity modulus of `NonUniformPlasticSpace` vanishes. -/
theorem plasticityModulus_nonUniformPlasticSpace_eq_zero {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Metric.plasticityModulus NonUniformPlasticSpace NonUniformPlasticSpace ε = 0 := by
  refine le_antisymm ?_ zero_le
  by_contra! hpos
  let c : ℝ :=
    (min (Metric.plasticityModulus NonUniformPlasticSpace NonUniformPlasticSpace ε) 1).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos (lt_min hpos zero_lt_one).ne' (by simp)
  obtain ⟨n, hn⟩ := exists_pieceDefect_lt hc_pos
  have hle := plasticityModulus_le_pieceDefect n hε.2
  have hlt : ENNReal.ofReal (pieceDefect n) < ENNReal.ofReal c :=
    (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hn
  have hc_le : ENNReal.ofReal c ≤
      Metric.plasticityModulus NonUniformPlasticSpace NonUniformPlasticSpace ε := by
    rw [ENNReal.ofReal_toReal (by simp)]
    exact min_le_left _ _
  exact (hle.trans_lt (hlt.trans_le hc_le)).false

/-- For every `ε ∈ (0, 1)`, the strong plasticity modulus of `NonUniformPlasticSpace` vanishes. -/
theorem strongPlasticityModulus_nonUniformPlasticSpace_eq_zero {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Metric.strongPlasticityModulus NonUniformPlasticSpace NonUniformPlasticSpace ε = 0 :=
  le_zero_iff.mp (Metric.strongPlasticityModulus_le_plasticityModulus.trans_eq
    (plasticityModulus_nonUniformPlasticSpace_eq_zero hε))

/-- `NonUniformPlasticSpace` is not uniformly EC-plastic. -/
theorem not_isUniformlyECPlasticSpace_nonUniformPlasticSpace :
    ¬ Metric.IsUniformlyECPlasticSpace NonUniformPlasticSpace := by
  intro h
  have hpos := Metric.isUniformlyECPlasticSpace_iff.mp h (1 / 2) (by norm_num)
  rw [plasticityModulus_nonUniformPlasticSpace_eq_zero ⟨by norm_num, by norm_num⟩] at hpos
  exact lt_irrefl 0 hpos

/-- `NonUniformPlasticSpace` is not uniformly strongly plastic. -/
theorem not_isUniformlyStronglyPlasticSpace_nonUniformPlasticSpace :
    ¬ Metric.IsUniformlyStronglyPlasticSpace NonUniformPlasticSpace :=
  fun h ↦ not_isUniformlyECPlasticSpace_nonUniformPlasticSpace h.isUniformlyECPlasticSpace

/-! ### Part (B): Strong plasticity of `NonUniformPlasticSpace` -/

private lemma fst_eq_of_ge_of_offset_add_one_le_dist {k : ℕ} {p q : NonUniformPlasticSpace}
    (hp : k ≤ p.1) (hq : k ≤ q.1) (hdist : pieceOffset k + 1 ≤ dist p q) :
    p.1 = k ∧ q.1 = k := by
  rcases p with ⟨m₁, u₁⟩; rcases q with ⟨m₂, u₂⟩
  change k ≤ m₁ at hp; change k ≤ m₂ at hq
  change pieceOffset k + 1 ≤
    dist (NonUniformPlasticSpace.mk m₁ u₁) (NonUniformPlasticSpace.mk m₂ u₂) at hdist
  change m₁ = k ∧ m₂ = k
  by_cases hm : m₁ = m₂
  · subst hm
    rw [dist_mk_same] at hdist
    have hle : pieceOffset k + 1 ≤ pieceOffset m₁ + 1 :=
      hdist.trans (pieceDist_le_offset_add_one m₁ u₁ u₂)
    by_contra! hne
    linarith [pieceOffset_strictAnti (by omega : k < m₁)]
  · rw [dist_mk_ne hm] at hdist
    linarith [one_lt_pieceOffset k]

private lemma piece_invariant_and_surjective_of_isNoncontractive
    {f : NonUniformPlasticSpace → NonUniformPlasticSpace} (hf : Metric.IsNoncontractive f) :
    ∀ k : ℕ,
      (∀ u : Option (Fin (2 * k + 5)), (f (NonUniformPlasticSpace.mk k u)).1 = k) ∧
      (∀ v : Option (Fin (2 * k + 5)),
        ∃ u : Option (Fin (2 * k + 5)),
          f (NonUniformPlasticSpace.mk k u) = NonUniformPlasticSpace.mk k v) := by
  have hnc := Metric.isNoncontractive_iff.mp hf
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hge : ∀ {m : ℕ}, k ≤ m → ∀ u : Option (Fin (2 * m + 5)),
        k ≤ (f (NonUniformPlasticSpace.mk m u)).1 := by
      intro m hkm u
      by_contra! hlt
      rcases fp : f (NonUniformPlasticSpace.mk m u) with ⟨j, w⟩
      have hjk : j < k := by simpa [fp] using hlt
      obtain ⟨u₀, hu₀⟩ := (ih j hjk).2 w
      have heq : NonUniformPlasticSpace.mk j u₀ = NonUniformPlasticSpace.mk m u :=
        hf.injective (hu₀.trans fp.symm)
      have hjm : j = m := (Sigma.mk.inj heq).1
      omega
    have hfst : ∀ u : Option (Fin (2 * k + 5)), (f (NonUniformPlasticSpace.mk k u)).1 = k := by
      have h0 : dist (NonUniformPlasticSpace.mk k (some 0))
          (NonUniformPlasticSpace.mk k none) = pieceOffset k + 1 := by
        rw [dist_mk_same]; rfl
      have hnone : (f (NonUniformPlasticSpace.mk k none)).1 = k :=
        (fst_eq_of_ge_of_offset_add_one_le_dist (hge le_rfl _) (hge le_rfl _)
          (h0 ▸ hnc (NonUniformPlasticSpace.mk k (some 0))
            (NonUniformPlasticSpace.mk k none))).2
      rintro (_ | x)
      · exact hnone
      · have hx : dist (NonUniformPlasticSpace.mk k (some x))
            (NonUniformPlasticSpace.mk k none) = pieceOffset k + 1 := by
          rw [dist_mk_same]; rfl
        exact (fst_eq_of_ge_of_offset_add_one_le_dist (hge le_rfl _) (hge le_rfl _)
          (hx ▸ hnc (NonUniformPlasticSpace.mk k (some x))
            (NonUniformPlasticSpace.mk k none))).1
    have hex : ∀ u, ∃ y, f (NonUniformPlasticSpace.mk k u) = NonUniformPlasticSpace.mk k y := by
      intro u
      rcases hfu : f (NonUniformPlasticSpace.mk k u) with ⟨j, y⟩
      have hjk : j = k := by simpa [hfu] using hfst u
      subst hjk; exact ⟨y, rfl⟩
    refine ⟨hfst, fun v ↦ ?_⟩
    let g : Option (Fin (2 * k + 5)) → Option (Fin (2 * k + 5)) := fun u ↦ (hex u).choose
    have hg_eq : ∀ u, f (NonUniformPlasticSpace.mk k u) = NonUniformPlasticSpace.mk k (g u) :=
      fun u ↦ (hex u).choose_spec
    have hg_inj : Injective g := fun u₁ u₂ h ↦ by
      have h1 : f (NonUniformPlasticSpace.mk k u₁) = f (NonUniformPlasticSpace.mk k u₂) := by
        rw [hg_eq u₁, hg_eq u₂, h]
      exact eq_of_heq (Sigma.mk.inj (hf.injective h1)).2
    obtain ⟨u, rfl⟩ := Finite.surjective_of_injective hg_inj v
    exact ⟨u, hg_eq u⟩

/-- Every noncontractive self-map on `NonUniformPlasticSpace` is a bijective isometry. -/
theorem bijective_and_isometry_of_isNoncontractive_nonUniformPlasticSpace
    {f : NonUniformPlasticSpace → NonUniformPlasticSpace} (hf : Metric.IsNoncontractive f) :
    Bijective f ∧ Isometry f := by
  have hnc := Metric.isNoncontractive_iff.mp hf
  have hpiece := piece_invariant_and_surjective_of_isNoncontractive hf
  have hbij : Bijective f := ⟨hf.injective, fun ⟨k, v⟩ ↦ by
    obtain ⟨u, hu⟩ := (hpiece k).2 v
    exact ⟨NonUniformPlasticSpace.mk k u, hu⟩⟩
  refine ⟨hbij, Isometry.of_dist_eq fun ⟨k, u⟩ ⟨m, v⟩ ↦ ?_⟩
  change dist (f (NonUniformPlasticSpace.mk k u)) (f (NonUniformPlasticSpace.mk m v)) =
    dist (NonUniformPlasticSpace.mk k u) (NonUniformPlasticSpace.mk m v)
  have hex : ∀ n (x : Option (Fin (2 * n + 5))),
      ∃ y, f (NonUniformPlasticSpace.mk n x) = NonUniformPlasticSpace.mk n y := fun n x ↦ by
    rcases hfx : f (NonUniformPlasticSpace.mk n x) with ⟨j, y⟩
    have hjn : j = n := by simpa [hfx] using (hpiece n).1 x
    subst hjn; exact ⟨y, rfl⟩
  by_cases hkm : k = m
  · subst hkm
    let g : Option (Fin (2 * k + 5)) → Option (Fin (2 * k + 5)) := fun x ↦ (hex k x).choose
    have hg_eq : ∀ x, f (NonUniformPlasticSpace.mk k x) = NonUniformPlasticSpace.mk k (g x) :=
      fun x ↦ (hex k x).choose_spec
    have hg_nc : @Metric.IsNoncontractive (Option (Fin (2 * k + 5))) (Option (Fin (2 * k + 5)))
        (pieceMetricSpace k).toPseudoMetricSpace (pieceMetricSpace k).toPseudoMetricSpace g := by
      rw [@Metric.isNoncontractive_iff _ _
        (pieceMetricSpace k).toPseudoMetricSpace (pieceMetricSpace k).toPseudoMetricSpace]
      intro x₁ x₂
      have h1 := hnc (NonUniformPlasticSpace.mk k x₁) (NonUniformPlasticSpace.mk k x₂)
      rw [hg_eq x₁, hg_eq x₂, dist_mk_same, dist_mk_same] at h1
      exact h1
    have hsp := @Metric.isStronglyPlasticSpace_of_finite (Option (Fin (2 * k + 5)))
      (pieceMetricSpace k) _
    have hg_iso := (@Metric.isStronglyPlasticSpace_iff _
      (pieceMetricSpace k).toPseudoMetricSpace).mp hsp g hg_nc
    rw [hg_eq u, hg_eq v, dist_mk_same, dist_mk_same]
    exact @Isometry.dist_eq _ _
      (pieceMetricSpace k).toPseudoMetricSpace (pieceMetricSpace k).toPseudoMetricSpace g hg_iso
      u v
  · obtain ⟨u', hu'⟩ := hex k u
    obtain ⟨v', hv'⟩ := hex m v
    rw [hu', hv', dist_mk_ne hkm, dist_mk_ne hkm]

/-- `NonUniformPlasticSpace` is strongly plastic. -/
theorem isStronglyPlasticSpace_nonUniformPlasticSpace :
    Metric.IsStronglyPlasticSpace NonUniformPlasticSpace :=
  Metric.isStronglyPlasticSpace_iff.mpr fun _ hf ↦
    (bijective_and_isometry_of_isNoncontractive_nonUniformPlasticSpace hf).2

/-- `NonUniformPlasticSpace` is expand-contract plastic (EC-plastic). -/
theorem isECPlasticSpace_nonUniformPlasticSpace :
    Metric.IsECPlasticSpace NonUniformPlasticSpace :=
  isStronglyPlasticSpace_nonUniformPlasticSpace.isECPlasticSpace

/-- There exists an infinite metric space that is strongly plastic (and hence EC-plastic) yet
fails to be uniformly EC-plastic. -/
theorem exists_infinite_stronglyPlastic_not_uniformlyECPlastic :
    ∃ (X : Type) (_ : MetricSpace X),
      Infinite X ∧ Metric.IsStronglyPlasticSpace X ∧
        Metric.IsECPlasticSpace X ∧ ¬ Metric.IsUniformlyECPlasticSpace X :=
  ⟨NonUniformPlasticSpace, inferInstance, inferInstance,
    isStronglyPlasticSpace_nonUniformPlasticSpace, isECPlasticSpace_nonUniformPlasticSpace,
    not_isUniformlyECPlasticSpace_nonUniformPlasticSpace⟩

end Papers.arxiv_2301_06589
