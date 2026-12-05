module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, "The Role of Dimension in
   the Online Chasing Problem", arXiv:2307.09350, https://arxiv.org/abs/2307.09350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Infsep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metric-Dimension Preliminaries (`γ`-Cover Dimension and Assouad Dimension)

This module formalizes Section 3 and Appendix A of
Hristo Papazov, *"The Role of Dimension in the Online Chasing Problem"* (`arXiv:2307.09350`).

## Main definitions

* `Papers.arxiv_2307_09350.openCoveringNumber`: smallest cardinality `N_r(E) ∈ ℕ∞` of a family
  of open balls of radius `r` in `X` covering `E ⊆ X`.
* `Papers.arxiv_2307_09350.gammaCoverConst` and `gammaCoverDim`: the `γ`-cover constant `λ_γ(X)`
  and `γ`-cover dimension `dim_γ(X) = log_γ(λ_γ(X))` (Definition 3.1).
* `Papers.arxiv_2307_09350.IsDoublingSpace`: doubling metric spaces (`dim_γ(X) < ∞`).
* `Papers.arxiv_2307_09350.IsEpsNet`: `ε`-nets of a subset of a metric space (Definition A.1).
* `Papers.arxiv_2307_09350.assouadDim`: the Assouad dimension `dim_A(X)` (Definition 3.5).

## Main results

* `Papers.arxiv_2307_09350.doubling_vector` (Lemma 3.2):
  `d ≤ dim_γ(E) ≤ d log_γ(1 + 2γ)` for any `d`-dimensional real normed space `E` and `γ > 1`.
* `Papers.arxiv_2307_09350.doubling_submetric` (Lemma 3.3):
  `dim_γ(Y) ≤ (2 + log_γ 2) dim_γ(X)` for any metric subspace `Y ⊆ X` and `γ > 1`.
* `Papers.arxiv_2307_09350.doubling_union_singleton_counterexample`,
  `doubling_union_unconditional`, and `doubling_union` (Lemma 3.4):
  counterexample showing the literal equality fails when both pieces are singletons, together with
  the sharp repair `dim_γ(Z) = max(dim_γ(X), dim_γ(Y))` when at least one piece is nontrivial
  (and `max(dim_γ(X), dim_γ(Y), log_γ 2)` unconditionally).
* `Papers.arxiv_2307_09350.doubling_assouad` (Lemma 3.6):
  `dim_A(X) < ∞ ↔ IsDoublingSpace X` and `dim_A(X) ≤ dim_γ(X)` for all `γ > 1`.
* `Papers.arxiv_2307_09350.assouad_vector` (Lemma 3.7):
  `dim_A(E) = d` for any `d`-dimensional real normed space `E`.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal
open MeasureTheory

/-! ### Open-Ball Covering Number `N_r(E)` -/

/-- The open-ball covering number `N_r(E) ∈ ℕ∞`: the smallest cardinality of a set `C ⊆ X` such
that `E ⊆ ⋃ x ∈ C, Metric.ball x r`. -/
noncomputable def openCoveringNumber {X : Type*} [PseudoMetricSpace X] (r : ℝ) (E : Set X) : ℕ∞ :=
  ⨅ (C : Set X) (_ : E ⊆ ⋃ x ∈ C, Metric.ball x r), C.encard

/-- Covering `E` by `C` bounds `openCoveringNumber r E ≤ C.encard`. -/
theorem openCoveringNumber_le_encard {X : Type*} [PseudoMetricSpace X] {r : ℝ} {E C : Set X}
    (hC : E ⊆ ⋃ x ∈ C, Metric.ball x r) : openCoveringNumber r E ≤ C.encard :=
  iInf₂_le C hC

/-- Lower-bounding `openCoveringNumber r E` by checking every cover `C`. -/
theorem le_openCoveringNumber {X : Type*} [PseudoMetricSpace X] {r : ℝ} {E : Set X} {k : ℕ∞}
    (h : ∀ C : Set X, (E ⊆ ⋃ x ∈ C, Metric.ball x r) → k ≤ C.encard) :
    k ≤ openCoveringNumber r E :=
  le_iInf₂ h

/-- Covering `E` by a finite set `C : Finset X` bounds `openCoveringNumber r E ≤ C.card`. -/
theorem openCoveringNumber_le_card {X : Type*} [PseudoMetricSpace X] {r : ℝ} {E : Set X}
    {C : Finset X} (hC : E ⊆ ⋃ x ∈ (C : Set X), Metric.ball x r) :
    openCoveringNumber r E ≤ C.card := by
  simpa [Set.encard_coe_eq_coe_finsetCard] using openCoveringNumber_le_encard hC

/-- The empty set has covering number `0`. -/
theorem openCoveringNumber_empty {X : Type*} [PseudoMetricSpace X] (r : ℝ) :
    openCoveringNumber r (∅ : Set X) = 0 :=
  le_antisymm (by simpa using openCoveringNumber_le_encard (C := (∅ : Set X)) (by simp))
    zero_le

/-- Monotonicity of `openCoveringNumber` in the set `E`. -/
theorem openCoveringNumber_mono_set {X : Type*} [PseudoMetricSpace X] {r : ℝ} {A B : Set X}
    (h : A ⊆ B) : openCoveringNumber r A ≤ openCoveringNumber r B :=
  le_iInf₂ fun _ hC ↦ openCoveringNumber_le_encard (h.trans hC)

/-- Antitonicity of `openCoveringNumber` in the radius `r`. -/
theorem openCoveringNumber_anti_radius {X : Type*} [PseudoMetricSpace X] {r₁ r₂ : ℝ} {E : Set X}
    (h : r₁ ≤ r₂) : openCoveringNumber r₂ E ≤ openCoveringNumber r₁ E :=
  le_iInf₂ fun _ hC ↦ openCoveringNumber_le_encard <|
    hC.trans (Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_ball h)

/-- A nonempty set has covering number at least `1`. -/
theorem one_le_openCoveringNumber_of_nonempty {X : Type*} [PseudoMetricSpace X] {r : ℝ} {E : Set X}
    (hE : E.Nonempty) : 1 ≤ openCoveringNumber r E := by
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨x, hx⟩ := hE
  obtain ⟨y, hyC, _⟩ := Set.mem_iUnion₂.mp (hC hx)
  exact Set.one_le_encard_iff_nonempty.mpr ⟨y, hyC⟩

/-- Subadditivity of `openCoveringNumber` on binary unions. -/
theorem openCoveringNumber_union_le {X : Type*} [PseudoMetricSpace X] (r : ℝ) (A B : Set X) :
    openCoveringNumber r (A ∪ B) ≤ openCoveringNumber r A + openCoveringNumber r B := by
  by_cases hA : openCoveringNumber r A = ⊤
  · simp [hA]
  by_cases hB : openCoveringNumber r B = ⊤
  · simp [hB]
  -- Both infima in `ℕ∞` are attained.
  have hex : ∀ (S : Set X), openCoveringNumber r S ≠ ⊤ →
      ∃ C : Set X, (S ⊆ ⋃ x ∈ C, Metric.ball x r) ∧ C.encard = openCoveringNumber r S := by
    intro S hS
    lift openCoveringNumber r S to ℕ using hS with n hn
    have hlt : openCoveringNumber r S < (n + 1 : ℕ∞) := by
      rw [← hn]; exact_mod_cast Nat.lt_succ_self n
    rw [openCoveringNumber, iInf_lt_iff] at hlt
    rcases hlt with ⟨C, hlt2⟩
    rw [iInf_lt_iff] at hlt2
    rcases hlt2 with ⟨hC, hcard⟩
    refine ⟨C, hC, le_antisymm (Order.le_of_lt_add_one hcard) ?_⟩
    rw [hn]
    exact openCoveringNumber_le_encard hC
  obtain ⟨C₁, hC₁, hc₁⟩ := hex A hA
  obtain ⟨C₂, hC₂, hc₂⟩ := hex B hB
  have hcov : A ∪ B ⊆ ⋃ x ∈ C₁ ∪ C₂, Metric.ball x r := by
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hC₁ hz)
      exact Set.mem_iUnion₂.mpr ⟨y, Or.inl hy, hzy⟩
    · obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hC₂ hz)
      exact Set.mem_iUnion₂.mpr ⟨y, Or.inr hy, hzy⟩
  calc openCoveringNumber r (A ∪ B) ≤ (C₁ ∪ C₂).encard := openCoveringNumber_le_encard hcov
    _ ≤ C₁.encard + C₂.encard := Set.encard_union_le C₁ C₂
    _ = openCoveringNumber r A + openCoveringNumber r B := by rw [hc₁, hc₂]

/-- Whenever `openCoveringNumber r E < ⊤`, the minimum is attained by a finite set
`C : Finset X`. -/
theorem exists_finset_cover_eq_openCoveringNumber {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {E : Set X} (h : openCoveringNumber r E ≠ ⊤) :
    ∃ C : Finset X, (E ⊆ ⋃ x ∈ (C : Set X), Metric.ball x r) ∧
      (C.card : ℕ∞) = openCoveringNumber r E := by
  lift openCoveringNumber r E to ℕ using h with n hn
  have hlt : openCoveringNumber r E < (n + 1 : ℕ∞) := by
    rw [← hn]; exact_mod_cast Nat.lt_succ_self n
  rw [openCoveringNumber, iInf_lt_iff] at hlt
  rcases hlt with ⟨S, hlt2⟩
  rw [iInf_lt_iff] at hlt2
  rcases hlt2 with ⟨hS, hcard⟩
  have hfin : S.Finite := Set.encard_lt_top_iff.mp (lt_trans hcard (by simp))
  refine ⟨hfin.toFinset, by simpa using hS, ?_⟩
  have hcard_eq : (hfin.toFinset.card : ℕ∞) = S.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
  rw [hcard_eq]
  refine le_antisymm (Order.le_of_lt_add_one hcard) ?_
  rw [hn]
  exact openCoveringNumber_le_encard hS

/-- If `E` is covered by `≤ n` open balls of radius `r₁ > 0`, and every open ball of radius `r₁`
is covered by `≤ k` open balls of radius `r₂`, covering numbers multiply. -/
theorem openCoveringNumber_le_mul_of_ball_cover {X : Type*} [PseudoMetricSpace X]
    {r₁ r₂ : ℝ} (hr1 : 0 < r₁) {E : Set X} {k : ℕ∞}
    (hk : ∀ x : X, openCoveringNumber r₂ (Metric.ball x r₁) ≤ k) :
    openCoveringNumber r₂ E ≤ openCoveringNumber r₁ E * k := by
  by_cases hE : openCoveringNumber r₁ E = ⊤
  · by_cases hk0 : k = 0
    · subst hk0
      have hempty : E = ∅ := by
        by_contra hne
        obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have h1 := one_le_openCoveringNumber_of_nonempty (r := r₂)
          ⟨x, Metric.mem_ball_self hr1⟩
        exact absurd (h1.trans (hk x)) (by decide)
      simp [hempty, openCoveringNumber_empty]
    · rw [hE, ENat.top_mul hk0]; exact le_top
  · by_cases hkt : k = ⊤
    · by_cases hE0 : openCoveringNumber r₁ E = 0
      · have hempty : E = ∅ := by
          by_contra hne
          have h1 := one_le_openCoveringNumber_of_nonempty (r := r₁)
            (Set.nonempty_iff_ne_empty.mpr hne)
          rw [hE0] at h1
          exact absurd h1 (by decide)
        simp [hempty, openCoveringNumber_empty]
      · rw [hkt, ENat.mul_top hE0]; exact le_top
    · classical
      obtain ⟨C, hC, hCcard⟩ := exists_finset_cover_eq_openCoveringNumber hE
      have hsub : ∀ x ∈ C, ∃ D : Finset X,
          (Metric.ball x r₁ ⊆ ⋃ y ∈ (D : Set X), Metric.ball y r₂) ∧ (D.card : ℕ∞) ≤ k := by
        intro x _
        have hx_ne : openCoveringNumber r₂ (Metric.ball x r₁) ≠ ⊤ :=
          ne_top_of_le_ne_top hkt (hk x)
        obtain ⟨D, hD, hDcard⟩ := exists_finset_cover_eq_openCoveringNumber hx_ne
        exact ⟨D, hD, hDcard.le.trans (hk x)⟩
      choose D hDcov hDcard using hsub
      let U : Finset X := C.biUnion fun x ↦ if hx : x ∈ C then D x hx else ∅
      have hUcov : E ⊆ ⋃ y ∈ (U : Set X), Metric.ball y r₂ := by
        intro z hz
        obtain ⟨x, hxC, hzx⟩ := Set.mem_iUnion₂.mp (hC hz)
        have hxC' : x ∈ C := by simpa using hxC
        obtain ⟨y, hyD, hzy⟩ := Set.mem_iUnion₂.mp (hDcov x hxC' hzx)
        refine Set.mem_iUnion₂.mpr ⟨y, ?_, hzy⟩
        simp only [Finset.mem_coe, Finset.mem_biUnion, U]
        exact ⟨x, hxC', by simpa [hxC'] using hyD⟩
      lift k to ℕ using hkt with kn hkn
      have hUcard : (U.card : ℕ∞) ≤ (C.card : ℕ∞) * (kn : ℕ∞) := by
        have h1 : U.card ≤ ∑ x ∈ C, (if hx : x ∈ C then D x hx else ∅).card :=
          Finset.card_biUnion_le
        have h2 : ∑ x ∈ C, (if hx : x ∈ C then D x hx else ∅).card ≤ C.card * kn := by
          calc ∑ x ∈ C, (if hx : x ∈ C then D x hx else ∅).card
              ≤ ∑ _x ∈ C, kn := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                simp only [hx, ↓reduceDIte]
                exact_mod_cast hDcard x hx
            _ = C.card * kn := by simp
        exact_mod_cast h1.trans h2
      calc openCoveringNumber r₂ E ≤ (U.card : ℕ∞) := openCoveringNumber_le_card hUcov
        _ ≤ (C.card : ℕ∞) * (kn : ℕ∞) := hUcard
        _ = openCoveringNumber r₁ E * (kn : ℕ∞) := by rw [hCcard]

/-! ### `γ`-Cover Constant, `γ`-Cover Dimension, and Doubling Spaces (Definition 3.1) -/

/-- The `γ`-cover constant `λ_γ(X) ∈ ℕ∞` of a metric space `(X, d)` (Definition 3.1):
`λ_γ = sup_{x ∈ X, R > 0} N_{R / γ}(B(x, R))`. -/
noncomputable def gammaCoverConst (X : Type*) [PseudoMetricSpace X] (γ : ℝ) : ℕ∞ :=
  ⨆ (x : X) (R : ℝ) (_ : 0 < R), openCoveringNumber (R / γ) (Metric.ball x R)

/-- Every open ball `B(x, R)` (`R > 0`) can be covered by at most `λ_γ(X)` open balls of radius
`R / γ`. -/
theorem openCoveringNumber_ball_le_gammaCoverConst {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ} (x : X) {R : ℝ} (hR : 0 < R) :
    openCoveringNumber (R / γ) (Metric.ball x R) ≤ gammaCoverConst X γ :=
  le_iSup_of_le x (le_iSup_of_le R (le_iSup_of_le hR le_rfl))

/-- Iterating the `γ`-cover `k` times bounds `N_{R / γ^k}(B(x, R)) ≤ (λ_γ(X))^k`. -/
theorem openCoveringNumber_ball_div_pow_le {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ} (hγ : 1 < γ) (x : X) {R : ℝ} (hR : 0 < R) :
    ∀ k : ℕ, openCoveringNumber (R / γ ^ k) (Metric.ball x R) ≤ (gammaCoverConst X γ) ^ k
  | 0 => by
    simp only [pow_zero, div_one]
    exact openCoveringNumber_le_card (C := {x}) (by simp)
  | k + 1 => by
    have hγ_pos : 0 < γ := by linarith
    have hRk_pos : 0 < R / γ ^ k := div_pos hR (pow_pos hγ_pos k)
    have hstep := openCoveringNumber_le_mul_of_ball_cover
      (r₁ := R / γ ^ k) (r₂ := R / γ ^ (k + 1)) hRk_pos (E := Metric.ball x R)
      (k := gammaCoverConst X γ) (fun y ↦ by
        have hdiv : (R / γ ^ k) / γ = R / γ ^ (k + 1) := by
          rw [div_div, pow_succ]
        rw [← hdiv]
        exact openCoveringNumber_ball_le_gammaCoverConst y hRk_pos)
    have ih := openCoveringNumber_ball_div_pow_le hγ x hR k
    calc openCoveringNumber (R / γ ^ (k + 1)) (Metric.ball x R)
        ≤ openCoveringNumber (R / γ ^ k) (Metric.ball x R) * gammaCoverConst X γ := hstep
      _ ≤ (gammaCoverConst X γ) ^ k * gammaCoverConst X γ := by gcongr
      _ = (gammaCoverConst X γ) ^ (k + 1) := (pow_succ _ _).symm

/-- For any nontrivial metric space and `γ > 1`, `2 ≤ λ_γ(X)`. -/
theorem two_le_gammaCoverConst_of_nontrivial (X : Type*) [MetricSpace X] [Nontrivial X]
    {γ : ℝ} (hγ : 1 < γ) : 2 ≤ gammaCoverConst X γ := by
  by_contra hlt
  push Not at hlt
  have hle1 : gammaCoverConst X γ ≤ 1 := Order.le_of_lt_add_one hlt
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  set R : ℝ := 2 * dist x y
  have hR_pos : 0 < R := by positivity
  -- For every `k`, `B(x, R)` can be covered by at most `1^k = 1` open ball of radius `R / γ^k`.
  have hdist_lt : ∀ k : ℕ, dist x y < 2 * (R / γ ^ k) := by
    intro k
    have hcov := openCoveringNumber_ball_div_pow_le hγ x hR_pos k
    have hle_one : openCoveringNumber (R / γ ^ k) (Metric.ball x R) ≤ 1 := by
      calc openCoveringNumber (R / γ ^ k) (Metric.ball x R)
          ≤ (gammaCoverConst X γ) ^ k := hcov
        _ ≤ 1 ^ k := pow_le_pow_left' hle1 k
        _ = 1 := one_pow k
    obtain ⟨C, hCcov, hCcard⟩ :=
      exists_finset_cover_eq_openCoveringNumber (ne_top_of_le_ne_top (by simp) hle_one)
    have hC1 : C.card ≤ 1 := by exact_mod_cast hCcard.le.trans hle_one
    have hx_mem : x ∈ Metric.ball x R := Metric.mem_ball_self hR_pos
    have hy_mem : y ∈ Metric.ball x R := by
      rw [Metric.mem_ball, dist_comm]
      dsimp only [R]; linarith
    obtain ⟨z₁, hz₁C, hxz₁⟩ := Set.mem_iUnion₂.mp (hCcov hx_mem)
    obtain ⟨z₂, hz₂C, hyz₂⟩ := Set.mem_iUnion₂.mp (hCcov hy_mem)
    have hz_eq : z₁ = z₂ := Finset.card_le_one.mp hC1 z₁ hz₁C z₂ hz₂C
    subst hz_eq
    rw [Metric.mem_ball] at hxz₁ hyz₂
    calc dist x y ≤ dist x z₁ + dist z₁ y := dist_triangle x z₁ y
      _ = dist x z₁ + dist y z₁ := by rw [dist_comm z₁ y]
      _ < R / γ ^ k + R / γ ^ k := add_lt_add hxz₁ hyz₂
      _ = 2 * (R / γ ^ k) := by ring
  -- Pick `k` with `4 < γ^k` to obtain a contradiction.
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 : ℝ) hγ
  have h1 := hdist_lt k
  have hγk_pos : 0 < γ ^ k := pow_pos (by linarith) k
  have h2 : 2 * (R / γ ^ k) < dist x y := by
    dsimp only [R]
    rw [mul_div_assoc', div_lt_iff₀ hγk_pos]
    nlinarith
  linarith

/-- The `γ`-cover dimension `dim_γ(X) = log_γ(λ_γ(X)) ∈ [0, ∞]` (Definition 3.1). -/
noncomputable def gammaCoverDim (X : Type*) [PseudoMetricSpace X] (γ : ℝ) : ℝ≥0∞ :=
  if gammaCoverConst X γ = ⊤ then ⊤
  else ENNReal.ofReal (Real.logb γ ((gammaCoverConst X γ).toNat : ℝ))

/-- When `λ_γ(X) = n` is finite, `dim_γ(X) = log_γ(n)`. -/
theorem gammaCoverDim_of_const_eq_coe {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {n : ℕ}
    (h : gammaCoverConst X γ = (n : ℕ∞)) :
    gammaCoverDim X γ = ENNReal.ofReal (Real.logb γ (n : ℝ)) := by
  simp [gammaCoverDim, h]

/-- `dim_γ(X) = ⊤` iff `λ_γ(X) = ⊤`. -/
theorem gammaCoverDim_eq_top_iff (X : Type*) [PseudoMetricSpace X] (γ : ℝ) :
    gammaCoverDim X γ = ⊤ ↔ gammaCoverConst X γ = ⊤ := by
  unfold gammaCoverDim
  split_ifs with h
  · simp [h]
  · simp [h, ENNReal.ofReal_ne_top]

/-- Monotonicity of `gammaCoverDim` in `gammaCoverConst` for `γ > 1`. -/
theorem gammaCoverDim_le_of_const_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ : ℝ} (hγ : 1 < γ) (h : gammaCoverConst X γ ≤ gammaCoverConst Y γ) :
    gammaCoverDim X γ ≤ gammaCoverDim Y γ := by
  by_cases hY : gammaCoverConst Y γ = ⊤
  · rw [(gammaCoverDim_eq_top_iff Y γ).mpr hY]
    exact le_top
  · have hX : gammaCoverConst X γ ≠ ⊤ := ne_top_of_le_ne_top hY h
    lift gammaCoverConst X γ to ℕ using hX with m hm
    lift gammaCoverConst Y γ to ℕ using hY with n hn
    rw [gammaCoverDim_of_const_eq_coe hm.symm, gammaCoverDim_of_const_eq_coe hn.symm]
    have hmn : m ≤ n := by exact_mod_cast h
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Real.logb_zero]
    · refine ENNReal.ofReal_le_ofReal ?_
      exact Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
        (Nat.cast_le.mpr hmn)

/-- Upper-bounding `gammaCoverConst X γ` by bounding all open ball covering numbers. -/
theorem gammaCoverConst_le {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {k : ℕ∞}
    (h : ∀ (x : X) (R : ℝ), 0 < R → openCoveringNumber (R / γ) (Metric.ball x R) ≤ k) :
    gammaCoverConst X γ ≤ k :=
  iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ h x R hR

/-- Strict lower bound characterization of `gammaCoverConst X γ`. -/
theorem lt_gammaCoverConst_iff {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {k : ℕ∞} :
    k < gammaCoverConst X γ ↔
      ∃ (x : X) (R : ℝ), 0 < R ∧ k < openCoveringNumber (R / γ) (Metric.ball x R) := by
  simp only [gammaCoverConst, lt_iSup_iff, exists_prop]

/-- An isometric embedding `f : A → B` transfers `dim_γ(A) ≤ dim_γ(range f)` for `γ > 1`. -/
theorem gammaCoverDim_le_range_of_isometry {A B : Type*} [MetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (hf : Isometry f) {γ : ℝ} (hγ : 1 < γ) :
    gammaCoverDim A γ ≤ gammaCoverDim (Set.range f) γ := by
  apply gammaCoverDim_le_of_const_le hγ
  refine gammaCoverConst_le fun a r hr ↦ ?_
  let b : Set.range f := ⟨f a, a, rfl⟩
  have hcov : openCoveringNumber (r / γ) (Metric.ball a r) ≤
      openCoveringNumber (r / γ) (Metric.ball b r) := by
    refine le_iInf₂ fun C hC ↦ ?_
    let preC : Set A := { x : A | ∃ y ∈ C, y.1 = f x }
    have hpre_cov : Metric.ball a r ⊆ ⋃ x ∈ preC, Metric.ball x (r / γ) := by
      intro w hw
      have hfw : (⟨f w, w, rfl⟩ : Set.range f) ∈ Metric.ball b r := by
        change dist (f w) (f a) < r
        rwa [hf.dist_eq]
      obtain ⟨y, hyC, hwy⟩ := Set.mem_iUnion₂.mp (hC hfw)
      obtain ⟨u, hu⟩ := y.2
      refine Set.mem_iUnion₂.mpr ⟨u, ⟨y, hyC, hu.symm⟩, ?_⟩
      rw [Metric.mem_ball, ← hf.dist_eq, hu]
      exact hwy
    have hcard : preC.encard ≤ C.encard := by
      have himg : (fun x ↦ (⟨f x, x, rfl⟩ : Set.range f)) '' preC ⊆ C := by
        rintro _ ⟨x, ⟨y, hyC, hyx⟩, rfl⟩
        have hxy : (⟨f x, x, rfl⟩ : Set.range f) = y := Subtype.ext hyx.symm
        change (⟨f x, x, rfl⟩ : Set.range f) ∈ C
        rwa [hxy]
      have hinj : Function.Injective (fun x ↦ (⟨f x, x, rfl⟩ : Set.range f)) :=
        fun _ _ h ↦ hf.injective (congrArg Subtype.val h)
      rw [← hinj.encard_image preC]
      exact Set.encard_le_encard himg
    exact (openCoveringNumber_le_encard hpre_cov).trans hcard
  exact hcov.trans (openCoveringNumber_ball_le_gammaCoverConst b hr)

/-- A metric space is **doubling** if its `2`-cover dimension is finite (equivalently, its
`γ`-cover dimension is finite for any/all `γ > 1`). -/
def IsDoublingSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  gammaCoverDim X 2 ≠ ⊤

/-- Changing the scale factor `γ`: for `1 < α` and `1 < β`,
`λ_β(X) ≤ (λ_α(X))^⌈log_α β⌉`. -/
theorem gammaCoverConst_le_pow (X : Type*) [PseudoMetricSpace X] {α β : ℝ}
    (hα : 1 < α) (hβ : 1 < β) :
    gammaCoverConst X β ≤ (gammaCoverConst X α) ^ Nat.ceil (Real.logb α β) := by
  refine iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
  set k := Nat.ceil (Real.logb α β)
  have hlog : Real.logb α β ≤ (k : ℝ) := Nat.le_ceil _
  have hβ_le : β ≤ α ^ k := by
    have h1 : α ^ Real.logb α β = β := Real.rpow_logb (by linarith) (ne_of_gt hα) (by linarith)
    rw [← h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hα.le hlog
  have hrad : R / α ^ k ≤ R / β :=
    div_le_div_of_nonneg_left hR.le (by linarith) hβ_le
  exact (openCoveringNumber_anti_radius hrad).trans (openCoveringNumber_ball_div_pow_le hα x hR k)

/-- Finiteness of `dim_γ(X)` is independent of `γ > 1`. -/
theorem gammaCoverDim_ne_top_iff_isDoublingSpace (X : Type*) [PseudoMetricSpace X]
    {γ : ℝ} (hγ : 1 < γ) : gammaCoverDim X γ ≠ ⊤ ↔ IsDoublingSpace X := by
  unfold IsDoublingSpace
  rw [ne_eq, gammaCoverDim_eq_top_iff, ne_eq, gammaCoverDim_eq_top_iff]
  constructor
  · intro hγ_fin h2_top
    have h := gammaCoverConst_le_pow X hγ (by norm_num : (1 : ℝ) < 2)
    rw [h2_top] at h
    have hpow : (gammaCoverConst X γ) ^ Nat.ceil (Real.logb γ 2) ≠ ⊤ := by
      lift gammaCoverConst X γ to ℕ using hγ_fin with n hn
      rw [← Nat.cast_pow]
      exact ENat.natCast_ne_top _
    exact hpow (top_le_iff.mp h)
  · intro h2_fin hγ_top
    have h := gammaCoverConst_le_pow X (by norm_num : (1 : ℝ) < 2) hγ
    rw [hγ_top] at h
    have hpow : (gammaCoverConst X 2) ^ Nat.ceil (Real.logb 2 γ) ≠ ⊤ := by
      lift gammaCoverConst X 2 to ℕ using h2_fin with n hn
      rw [← Nat.cast_pow]
      exact ENat.natCast_ne_top _
    exact hpow (top_le_iff.mp h)

/-! ### `ε`-Nets (Definition A.1) and Volume Packing on Normed Vector Spaces -/

/-- An `ε`-net of `E ⊆ X` (Definition A.1): a subset `N ⊆ E` whose open `ε`-balls cover `E`
and whose distinct points are at distance at least `ε`. -/
def IsEpsNet {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (E N : Set X) : Prop :=
  N ⊆ E ∧ (E ⊆ ⋃ x ∈ N, Metric.ball x ε) ∧ N.Pairwise fun x y ↦ ε ≤ dist x y

/-- An `ε`-net of `E` is contained in `E`. -/
theorem IsEpsNet.subset {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {E N : Set X}
    (h : IsEpsNet ε E N) : N ⊆ E := h.1

/-- Open `ε`-balls centered on an `ε`-net of `E` cover `E`. -/
theorem IsEpsNet.cover {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {E N : Set X}
    (h : IsEpsNet ε E N) : E ⊆ ⋃ x ∈ N, Metric.ball x ε := h.2.1

/-- Distinct points of an `ε`-net are at distance at least `ε`. -/
theorem IsEpsNet.pairwise {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {E N : Set X}
    (h : IsEpsNet ε E N) : N.Pairwise fun x y ↦ ε ≤ dist x y := h.2.2

/-- An `ε`-net of `E` has cardinality at least `N_ε(E)`. -/
theorem IsEpsNet.le_encard {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    {E N : Set X} (h : IsEpsNet ε E N) : openCoveringNumber ε E ≤ N.encard :=
  openCoveringNumber_le_encard h.cover

/-- Any `ε`-separated subset of `E` has cardinality at most `N_{ε / 2}(E)`. -/
theorem encard_le_openCoveringNumber_half_of_pairwise {X : Type*} [PseudoMetricSpace X]
    {ε : ℝ} {E N : Set X} (hsub : N ⊆ E) (hsep : N.Pairwise fun x y ↦ ε ≤ dist x y) :
    N.encard ≤ openCoveringNumber (ε / 2) E := by
  refine le_openCoveringNumber fun C hC ↦ ?_
  have hmap : ∀ x : N, ∃ c : C, dist x.1 c.1 < ε / 2 := fun x ↦ by
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hC (hsub x.2))
    exact ⟨⟨c, hcC⟩, hxc⟩
  choose f hf using hmap
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hval_ne : x.1 ≠ y.1 := fun heq ↦ hne (Subtype.ext heq)
    have h1 : ε ≤ dist x.1 y.1 := hsep x.2 y.2 hval_ne
    have h2 : dist x.1 (f x).1 < ε / 2 := hf x
    have h3 : dist y.1 (f x).1 < ε / 2 := by rw [hxy]; exact hf y
    have h4 : dist x.1 y.1 ≤ dist x.1 (f x).1 + dist (f x).1 y.1 := dist_triangle _ _ _
    rw [dist_comm (f x).1 y.1] at h4
    linarith
  have hle := ENat.card_le_card_of_injective hfinj
  simpa [Set.encard_eq_coe_toFinset_card, ENat.card_coe_set_eq] using hle

/-- Every subset `E` of a pseudometric space admits an `ε`-net for any `ε > 0`. -/
theorem exists_isEpsNet {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) (E : Set X) :
    ∃ N : Set X, IsEpsNet ε E N := by
  let S : Set (Set X) := { A | A ⊆ E ∧ A.Pairwise fun x y ↦ ε ≤ dist x y }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs ↦ (hc hs).1
    · intro x hx y hy hxy
      obtain ⟨s₁, hs₁, hxs₁⟩ := Set.mem_sUnion.mp hx
      obtain ⟨s₂, hs₂, hys₂⟩ := Set.mem_sUnion.mp hy
      rcases hch.total hs₁ hs₂ with hsub | hsub
      · exact (hc hs₂).2 (hsub hxs₁) hys₂ hxy
      · exact (hc hs₁).2 hxs₁ (hsub hys₂) hxy
  obtain ⟨N, hNS, hNmax⟩ := zorn_subset S hchain
  refine ⟨N, hNS.1, ?_, hNS.2⟩
  intro x hxE
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hnot
  have hxN : x ∉ N := fun hx ↦ lt_irrefl 0 (lt_of_lt_of_le hε (by simpa using hnot x hx))
  have hN'S : insert x N ∈ S := by
    refine ⟨Set.insert_subset hxE hNS.1, ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | haN <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbN
    · exact absurd rfl hab
    · exact hnot b hbN
    · rw [dist_comm]; exact hnot a haN
    · exact hNS.2 haN hbN hab
  have hsub : insert x N ⊆ N := hNmax hN'S (Set.subset_insert x N)
  exact hxN (hsub (Set.mem_insert x N))

/-- Volume packing and covering bounds on any finite-dimensional real normed space `E` of
dimension `d` (used for Lemmas 3.2 and 3.7): for every `x : E` and `0 < r < R`,
`(R / r)^d ≤ N_r(B(x, R)) ≤ (1 + 2 R / r)^d`. -/
theorem openCoveringNumber_ball_normedSpace_bounds (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x : E) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ENNReal.ofReal ((R / r) ^ Module.finrank ℝ E) ≤
      (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ∧
    (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * R / r) ^ Module.finrank ℝ E) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let μ : Measure E := b.addHaar
  have _ : μ.IsAddHaarMeasure := by
    dsimp only [μ]
    rw [Module.Basis.addHaar_def]
    infer_instance
  have hμ1_pos : 0 < μ (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hμ1_ne_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hμ1_ne_zero : μ (Metric.ball (0 : E) 1) ≠ 0 := hμ1_pos.ne'
  set d := Module.finrank ℝ E
  have hR_pos : 0 < R := lt_trans hr hR
  constructor
  · -- Lower bound: subadditivity of Haar measure.
    by_cases htop : openCoveringNumber r (Metric.ball x R) = ⊤
    · simp [htop]
    · obtain ⟨C, hCcov, hCcard⟩ := exists_finset_cover_eq_openCoveringNumber htop
      have hmeas : μ (Metric.ball x R) ≤ (C.card : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by
        calc μ (Metric.ball x R) ≤ μ (⋃ y ∈ (C : Set E), Metric.ball y r) := measure_mono hCcov
          _ ≤ ∑ y ∈ C, μ (Metric.ball y r) := measure_biUnion_finset_le C _
          _ = ∑ _y ∈ C, μ (Metric.ball (0 : E) r) := by
              refine Finset.sum_congr rfl fun y _ ↦ Measure.addHaar_ball_center μ y r
          _ = (C.card : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by simp
      rw [Measure.addHaar_ball_of_pos μ x hR_pos, Measure.addHaar_ball_of_pos μ 0 hr,
        ← mul_assoc] at hmeas
      have hpow : ENNReal.ofReal (R ^ d) ≤ (C.card : ℝ≥0∞) * ENNReal.ofReal (r ^ d) :=
        (ENNReal.mul_le_mul_iff_left hμ1_ne_zero hμ1_ne_top).mp hmeas
      have hrd_pos : 0 < r ^ d := pow_pos hr d
      have hrd_ne0 : ENNReal.ofReal (r ^ d) ≠ 0 := ENNReal.ofReal_pos.mpr hrd_pos |>.ne'
      have hdiv : ENNReal.ofReal (R ^ d) / ENNReal.ofReal (r ^ d) ≤ (C.card : ℝ≥0∞) :=
        (ENNReal.div_le_iff_le_mul (Or.inl hrd_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr hpow
      have hdiv_eq : ENNReal.ofReal (R ^ d) / ENNReal.ofReal (r ^ d) =
          ENNReal.ofReal ((R / r) ^ d) := by
        rw [← ENNReal.ofReal_div_of_pos hrd_pos, div_pow]
      rw [hdiv_eq] at hdiv
      have hcard_cast : (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) = (C.card : ℝ≥0∞) := by
        rw [← hCcard]; simp
      rwa [hcard_cast]
  · -- Upper bound: volume packing of disjoint `(r / 2)`-balls around an `r`-net.
    obtain ⟨N, hNsub, hNcov, hNsep⟩ := exists_isEpsNet hr (Metric.ball x R)
    have hdisj : N.PairwiseDisjoint fun y ↦ Metric.ball y (r / 2) := by
      intro y₁ hy₁ y₂ hy₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rw [Metric.mem_ball] at hz₁ hz₂
      have hsep := hNsep hy₁ hy₂ hne
      have htri : dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
      rw [dist_comm y₁ z] at htri
      linarith
    have hball_sub : ∀ y ∈ N, Metric.ball y (r / 2) ⊆ Metric.ball x (R + r / 2) := by
      intro y hy z hz
      rw [Metric.mem_ball] at hz ⊢
      have hyx : dist y x < R := hNsub hy
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < r / 2 + R := add_lt_add hz hyx
        _ = R + r / 2 := add_comm _ _
    have hN_fin_bound : ∀ F : Finset E, (F : Set E) ⊆ N →
        (F.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * R / r) ^ d) := by
      intro F hF
      have hFdisj : (F : Set E).PairwiseDisjoint fun y ↦ Metric.ball y (r / 2) :=
        hdisj.subset hF
      have hFmeas : (F.card : ℝ≥0∞) * μ (Metric.ball (0 : E) (r / 2)) ≤
          μ (Metric.ball x (R + r / 2)) := by
        calc (F.card : ℝ≥0∞) * μ (Metric.ball (0 : E) (r / 2))
            = ∑ _y ∈ F, μ (Metric.ball (0 : E) (r / 2)) := by simp
          _ = ∑ y ∈ F, μ (Metric.ball y (r / 2)) := by
              refine Finset.sum_congr rfl fun y _ ↦ (Measure.addHaar_ball_center μ y _).symm
          _ = μ (⋃ y ∈ F, Metric.ball y (r / 2)) := by
              rw [measure_biUnion_finset hFdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
          _ ≤ μ (Metric.ball x (R + r / 2)) := by
              refine measure_mono (Set.iUnion₂_subset fun y hy ↦ hball_sub y (hF hy))
      have hr2_pos : 0 < r / 2 := by positivity
      have hR2_pos : 0 < R + r / 2 := by positivity
      rw [Measure.addHaar_ball_of_pos μ 0 hr2_pos,
        Measure.addHaar_ball_of_pos μ x hR2_pos, ← mul_assoc] at hFmeas
      have hpow : (F.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d) ≤
          ENNReal.ofReal ((R + r / 2) ^ d) :=
        (ENNReal.mul_le_mul_iff_left hμ1_ne_zero hμ1_ne_top).mp hFmeas
      have hr2d_pos : 0 < (r / 2) ^ d := pow_pos hr2_pos d
      have hr2d_ne0 : ENNReal.ofReal ((r / 2) ^ d) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hr2d_pos).ne'
      have hdiv : (F.card : ℝ≥0∞) ≤
          ENNReal.ofReal ((R + r / 2) ^ d) / ENNReal.ofReal ((r / 2) ^ d) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hr2d_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr hpow
      have hdiv_eq : ENNReal.ofReal ((R + r / 2) ^ d) / ENNReal.ofReal ((r / 2) ^ d) =
          ENNReal.ofReal ((1 + 2 * R / r) ^ d) := by
        rw [← ENNReal.ofReal_div_of_pos hr2d_pos, ← div_pow]
        congr 2
        field_simp [hr.ne']
        ring
      rwa [hdiv_eq] at hdiv
    -- Deduce that `N` is finite and bound `N.encard`.
    have hN_fin : N.Finite := by
      by_contra hinf
      obtain ⟨M, hM⟩ := exists_nat_gt ((1 + 2 * R / r) ^ d)
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
      have hle := hN_fin_bound F hFsub
      rw [hFcard] at hle
      have hlt : ENNReal.ofReal ((1 + 2 * R / r) ^ d) < (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by
          by_contra hM0
          push Not at hM0
          have h0 : M = 0 := Nat.le_zero.mp hM0
          subst h0
          have hpos : 0 < (1 + 2 * R / r) ^ d := by positivity
          linarith)) |>.mpr hM
      exact not_lt_of_ge hle hlt
    have hcard_le := hN_fin_bound hN_fin.toFinset (by simp)
    have hcov_le : openCoveringNumber r (Metric.ball x R) ≤ hN_fin.toFinset.card :=
      openCoveringNumber_le_card (by simpa using hNcov)
    calc (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞)
        ≤ ((hN_fin.toFinset.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov_le
      _ = (hN_fin.toFinset.card : ℝ≥0∞) := by simp
      _ ≤ ENNReal.ofReal ((1 + 2 * R / r) ^ d) := hcard_le

/-- **Lemma 3.2**: For any `γ > 1` and any finite-dimensional real
normed space `E` of dimension `d`, `d ≤ dim_γ(E) ≤ d log_γ(1 + 2γ)`. -/
theorem doubling_vector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {γ : ℝ} (hγ : 1 < γ) :
    ENNReal.ofReal (Module.finrank ℝ E : ℝ) ≤ gammaCoverDim E γ ∧
    gammaCoverDim E γ ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * Real.logb γ (1 + 2 * γ)) := by
  set d := Module.finrank ℝ E
  have hγ_pos : 0 < γ := by linarith
  -- Upper bound on `λ_γ(E)`.
  have hconst_le : (gammaCoverConst E γ : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * γ) ^ d) := by
    have hsup : gammaCoverConst E γ ≤ Nat.floor ((1 + 2 * γ) ^ d) := by
      refine iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
      have hRr : R / γ < R := (div_lt_iff₀ hγ_pos).mpr (by nlinarith)
      have hup := (openCoveringNumber_ball_normedSpace_bounds E x (div_pos hR hγ_pos) hRr).2
      have hratio : 1 + 2 * R / (R / γ) = 1 + 2 * γ := by field_simp [hR.ne', hγ_pos.ne']
      rw [hratio] at hup
      have hne_top : openCoveringNumber (R / γ) (Metric.ball x R) ≠ ⊤ := by
        intro htop
        rw [htop] at hup
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hup)
      lift openCoveringNumber (R / γ) (Metric.ball x R) to ℕ using hne_top with n hn
      have hle_real : (n : ℝ) ≤ (1 + 2 * γ) ^ d := by
        have h1 : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal ((1 + 2 * γ) ^ d) := by
          simpa using hup
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      exact_mod_cast Nat.le_floor hle_real
    have hne : gammaCoverConst E γ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hsup
    lift gammaCoverConst E γ to ℕ using hne with m hm
    have hm_le : m ≤ Nat.floor ((1 + 2 * γ) ^ d) := by exact_mod_cast hsup
    have hm_real : (m : ℝ) ≤ (1 + 2 * γ) ^ d :=
      (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (by positivity))
    simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hm_real
  -- Lower bound on `λ_γ(E)`.
  have hconst_ge : ENNReal.ofReal (γ ^ d) ≤ (gammaCoverConst E γ : ℝ≥0∞) := by
    have h1 : (1 : ℝ) / γ < 1 := (div_lt_iff₀ hγ_pos).mpr (by linarith)
    have hlow := (openCoveringNumber_ball_normedSpace_bounds E 0 (div_pos zero_lt_one hγ_pos) h1).1
    have hratio : (1 : ℝ) / (1 / γ) = γ := by field_simp [hγ_pos.ne']
    rw [hratio] at hlow
    have hle := openCoveringNumber_ball_le_gammaCoverConst (X := E) (γ := γ) 0 zero_lt_one
    exact hlow.trans (ENat.toENNReal_mono hle)
  have hne_top : gammaCoverConst E γ ≠ ⊤ := by
    intro htop
    rw [htop] at hconst_le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hconst_le)
  lift gammaCoverConst E γ to ℕ using hne_top with n hn
  rw [gammaCoverDim_of_const_eq_coe hn.symm]
  have hn_ge : γ ^ d ≤ (n : ℝ) := by
    have h1 : ENNReal.ofReal (γ ^ d) ≤ ENNReal.ofReal (n : ℝ) := by
      simpa [ENNReal.ofReal_natCast] using hconst_ge
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp h1
  have hn_le : (n : ℝ) ≤ (1 + 2 * γ) ^ d := by
    have h1 : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal ((1 + 2 * γ) ^ d) := by
      simpa [ENNReal.ofReal_natCast] using hconst_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (pow_pos hγ_pos d) hn_ge
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.logb_le_logb_of_le hγ (pow_pos hγ_pos d) hn_ge
    rwa [Real.logb_pow, Real.logb_self_eq_one hγ, mul_one] at hlog
  · refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.logb_le_logb_of_le hγ hn_pos hn_le
    rwa [Real.logb_pow] at hlog

/-- **Lemma 3.3**: For any `γ > 1` and metric subspace `Y ⊆ X`,
`dim_γ(Y) ≤ (2 + log_γ 2) * dim_γ(X)`. -/
theorem doubling_submetric {X : Type*} [PseudoMetricSpace X] (Y : Set X)
    {γ : ℝ} (hγ : 1 < γ) :
    gammaCoverDim Y γ ≤ ENNReal.ofReal (2 + Real.logb γ 2) * gammaCoverDim X γ := by
  have hγ_pos : 0 < γ := by linarith
  set k : ℕ := Nat.ceil (Real.logb γ (2 * γ))
  have hconst_le : gammaCoverConst Y γ ≤ (gammaCoverConst X γ) ^ k := by
    refine iSup_le fun y ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
    have h2γ_gt1 : 1 < 2 * γ := by linarith
    have h2γ_le : 2 * γ ≤ γ ^ k := by
      have h1 : γ ^ Real.logb γ (2 * γ) = 2 * γ :=
        Real.rpow_logb hγ_pos hγ.ne' (by linarith)
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hγ.le (Nat.le_ceil _)
    have hrad : R / γ ^ k ≤ R / (2 * γ) :=
      div_le_div_of_nonneg_left hR.le (by linarith) h2γ_le
    have hXcov : openCoveringNumber (R / (2 * γ)) (Metric.ball (y : X) R) ≤
        (gammaCoverConst X γ) ^ k :=
      (openCoveringNumber_anti_radius hrad).trans
        (openCoveringNumber_ball_div_pow_le hγ (y : X) hR k)
    by_cases htop : (gammaCoverConst X γ) ^ k = ⊤
    · rw [htop]; exact le_top
    · classical
      obtain ⟨C, hCcov, hCcard⟩ :=
        exists_finset_cover_eq_openCoveringNumber (ne_top_of_le_ne_top htop hXcov)
      let C_nonempty :=
        C.filter fun x ↦ (Metric.ball (y : X) R ∩ Metric.ball x (R / (2 * γ)) ∩ Y).Nonempty
      -- Pick one representative in `Y` from each nonempty intersection.
      have hrep : ∀ x ∈ C_nonempty, ∃ z : Y, (z : X) ∈ Metric.ball x (R / (2 * γ)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨z, ⟨_, hzx⟩, hzY⟩ := hx.2
        exact ⟨⟨z, hzY⟩, hzx⟩
      choose f hf using hrep
      let D : Finset Y := C_nonempty.attach.image fun x ↦ f x.1 x.2
      have hDcov : Metric.ball y R ⊆ ⋃ z ∈ (D : Set Y), Metric.ball z (R / γ) := by
        intro w hw
        have hwX : (w : X) ∈ Metric.ball (y : X) R := hw
        obtain ⟨x, hxC, hwx⟩ := Set.mem_iUnion₂.mp (hCcov hwX)
        have hxC' : x ∈ C := by simpa using hxC
        have hxne : x ∈ C_nonempty := by
          rw [Finset.mem_filter]
          exact ⟨hxC', ⟨w, ⟨hwX, hwx⟩, w.2⟩⟩
        refine Set.mem_iUnion₂.mpr ⟨f x hxne, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, D]
          exact ⟨x, hxne, rfl⟩
        · change dist (w : X) (f x hxne : X) < R / γ
          have hfx : dist (f x hxne : X) x < R / (2 * γ) := hf x hxne
          have hwx' : dist (w : X) x < R / (2 * γ) := hwx
          calc dist (w : X) (f x hxne : X)
              ≤ dist (w : X) x + dist x (f x hxne : X) := dist_triangle _ _ _
            _ = dist (w : X) x + dist (f x hxne : X) x := by rw [dist_comm x]
            _ < R / (2 * γ) + R / (2 * γ) := add_lt_add hwx' hfx
            _ = R / γ := by field_simp [hγ_pos.ne']; ring
      have hDcard : D.card ≤ C.card := by
        calc D.card ≤ C_nonempty.attach.card := Finset.card_image_le
          _ = C_nonempty.card := Finset.card_attach
          _ ≤ C.card := Finset.card_filter_le _ _
      calc openCoveringNumber (R / γ) (Metric.ball y R)
          ≤ (D.card : ℕ∞) := openCoveringNumber_le_card hDcov
        _ ≤ (C.card : ℕ∞) := by exact_mod_cast hDcard
        _ = openCoveringNumber (R / (2 * γ)) (Metric.ball (y : X) R) := hCcard
        _ ≤ (gammaCoverConst X γ) ^ k := hXcov
  have hk_le : (k : ℝ) ≤ 2 + Real.logb γ 2 := by
    have hlog_eq : Real.logb γ (2 * γ) = 1 + Real.logb γ 2 := by
      rw [Real.logb_mul (by norm_num) hγ_pos.ne', Real.logb_self_eq_one hγ, add_comm]
    have hlog_nn : 0 ≤ Real.logb γ (2 * γ) := by
      rw [hlog_eq]
      have : 0 ≤ Real.logb γ 2 := Real.logb_nonneg hγ (by norm_num)
      linarith
    have hlt := Nat.ceil_lt_add_one hlog_nn
    linarith
  have hcoef_pos : 0 < 2 + Real.logb γ 2 := by
    have : 0 ≤ Real.logb γ 2 := Real.logb_nonneg hγ (by norm_num)
    linarith
  by_cases hX : gammaCoverConst X γ = ⊤
  · rw [(gammaCoverDim_eq_top_iff X γ).mpr hX,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef_pos).ne']
    exact le_top
  · lift gammaCoverConst X γ to ℕ using hX with n hn
    have hY_ne_top : gammaCoverConst Y γ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hconst_le
      rw [← Nat.cast_pow]
      exact ENat.natCast_ne_top _
    lift gammaCoverConst Y γ to ℕ using hY_ne_top with m hm
    rw [gammaCoverDim_of_const_eq_coe hn.symm, gammaCoverDim_of_const_eq_coe hm.symm]
    have hmn : m ≤ n ^ k := by exact_mod_cast hconst_le
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Real.logb_zero]
    · have hk1 : 1 ≤ k := by
        have h1 : 1 ≤ Real.logb γ (2 * γ) := by
          rw [Real.logb_mul (by norm_num) hγ_pos.ne', Real.logb_self_eq_one hγ]
          linarith [Real.logb_nonneg hγ (by norm_num : (1 : ℝ) ≤ 2)]
        exact Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by
          have hle : Real.logb γ (2 * γ) ≤ (k : ℝ) := Nat.le_ceil _
          rw [hk0] at hle; simp at hle; linarith
      have hn_pos : (0 : ℝ) < n := by
        have hnk : 0 < n ^ k := lt_of_lt_of_le (Nat.pos_of_ne_zero hm0) hmn
        have hn0 : n ≠ 0 := by
          intro h0; subst h0
          rw [zero_pow (by omega)] at hnk
          exact lt_irrefl 0 hnk
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← ENNReal.ofReal_mul hcoef_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog1 : Real.logb γ (m : ℝ) ≤ (k : ℝ) * Real.logb γ (n : ℝ) := by
        have hle : Real.logb γ (m : ℝ) ≤ Real.logb γ ((n : ℝ) ^ k) :=
          Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
            (by exact_mod_cast hmn)
        rwa [Real.logb_pow] at hle
      have hlogn_nn : 0 ≤ Real.logb γ (n : ℝ) :=
        Real.logb_nonneg hγ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
          intro h0; subst h0; simp at hn_pos))
      exact hlog1.trans (mul_le_mul_of_nonneg_right hk_le hlogn_nn)

/-! ### Lemma 3.4: Counterexample for Singletons and Sharp Repair -/

/-- **Counterexample to literal Lemma 3.4** when both pieces are
singletons: in `Z = ({0} ∪ {1} : Set ℝ)` with `X = {0}` and `Y = {1}`, we have
`d(X, Y) = 1 ≥ 2γ max(diam X, diam Y) = 0`, yet `dim_γ(Z) = log_γ 2 > 0 = max(dim_γ X, dim_γ Y)`. -/
theorem doubling_union_singleton_counterexample {γ : ℝ} (hγ : 1 < γ) :
    let Z : Set ℝ := {(0 : ℝ), 1}
    let X : Set Z := {⟨0, by simp [Z]⟩}
    let Y : Set Z := {⟨1, by simp [Z]⟩}
    X ∪ Y = Set.univ ∧
    2 * γ * max (Metric.diam X) (Metric.diam Y) ≤ Metric.infDist (⟨0, by simp [Z]⟩ : Z) Y ∧
    gammaCoverDim Z γ ≠ max (gammaCoverDim X γ) (gammaCoverDim Y γ) := by
  intro Z X Y
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨z, hz⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true, X, Y]
    rcases hz with rfl | rfl <;> [left; right] <;> rfl
  · have hX0 : Metric.diam X = 0 := Metric.diam_singleton
    have hY0 : Metric.diam Y = 0 := Metric.diam_singleton
    rw [hX0, hY0, max_self, mul_zero]
    exact Metric.infDist_nonneg
  · have hdimX : gammaCoverDim X γ = 0 := by
      have hconst : gammaCoverConst X γ = (1 : ℕ) := by
        apply le_antisymm
        · refine iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
          exact openCoveringNumber_le_card (C := {x}) fun z _ ↦ by
            have hzx : z = x := Subsingleton.elim z x
            subst hzx
            exact Set.mem_iUnion₂.mpr ⟨z, by simp, Metric.mem_ball_self (div_pos hR (by linarith))⟩
        · exact le_trans (one_le_openCoveringNumber_of_nonempty
            ⟨⟨⟨0, by simp [Z]⟩, rfl⟩, Metric.mem_ball_self zero_lt_one⟩)
            (openCoveringNumber_ball_le_gammaCoverConst _ zero_lt_one)
      rw [gammaCoverDim_of_const_eq_coe hconst]
      simp [Real.logb_one]
    have hdimY : gammaCoverDim Y γ = 0 := by
      have hconst : gammaCoverConst Y γ = (1 : ℕ) := by
        apply le_antisymm
        · refine iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
          exact openCoveringNumber_le_card (C := {x}) fun z _ ↦ by
            have hzx : z = x := Subsingleton.elim z x
            subst hzx
            exact Set.mem_iUnion₂.mpr ⟨z, by simp, Metric.mem_ball_self (div_pos hR (by linarith))⟩
        · exact le_trans (one_le_openCoveringNumber_of_nonempty
            ⟨⟨⟨1, by simp [Z]⟩, rfl⟩, Metric.mem_ball_self zero_lt_one⟩)
            (openCoveringNumber_ball_le_gammaCoverConst _ zero_lt_one)
      rw [gammaCoverDim_of_const_eq_coe hconst]
      simp [Real.logb_one]
    rw [hdimX, hdimY, max_self]
    have hZ_nontriv : Nontrivial Z := ⟨⟨⟨0, by simp [Z]⟩, ⟨1, by simp [Z]⟩, by simp⟩⟩
    have h2 : 2 ≤ gammaCoverConst Z γ := two_le_gammaCoverConst_of_nontrivial Z hγ
    have hpos : 0 < gammaCoverDim Z γ := by
      by_cases htop : gammaCoverConst Z γ = ⊤
      · rw [(gammaCoverDim_eq_top_iff Z γ).mpr htop]; simp
      · lift gammaCoverConst Z γ to ℕ using htop with n hn
        rw [gammaCoverDim_of_const_eq_coe hn.symm]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
        exact ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (Real.logb_pos hγ one_lt_two)
          (Real.logb_le_logb_of_le hγ (by norm_num) hn2))
    exact hpos.ne'

private theorem gammaCoverConst_subspace_le_of_separated {Z : Type*} [PseudoMetricSpace Z]
    (X Y : Set Z) (hXY_union : X ∪ Y = Set.univ) (hXbdd : Bornology.IsBounded X)
    {γ : ℝ} (hγ : 1 < γ) {D : ℝ} (hD_sep : ∀ x ∈ X, ∀ y ∈ Y, D ≤ dist x y)
    (hD_diam : 2 * γ * Metric.diam X ≤ D) :
    gammaCoverConst X γ ≤ gammaCoverConst Z γ := by
  have hγ_pos : 0 < γ := by linarith
  refine iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
  by_cases hRD : R ≤ D
  · have hle : openCoveringNumber (R / γ) (Metric.ball x R) ≤
        openCoveringNumber (R / γ) (Metric.ball (x : Z) R) := by
      refine le_iInf₂ fun C hC ↦ ?_
      let C_X : Set X := { w : X | (w : Z) ∈ C }
      have hC_X_cov : Metric.ball x R ⊆ ⋃ w ∈ C_X, Metric.ball w (R / γ) := by
        intro p hp
        obtain ⟨z, hzC, hpz⟩ := Set.mem_iUnion₂.mp
          (hC (show (p : Z) ∈ Metric.ball (x : Z) R from hp))
        have hzX : z ∈ X := by
          have hzu : z ∈ X ∪ Y := by rw [hXY_union]; trivial
          rcases hzu with hzX | hzY
          · exact hzX
          · exfalso
            have h1 : D ≤ dist (p : Z) z := hD_sep p.1 p.2 z hzY
            have h2 : dist (p : Z) z < R / γ := hpz
            have h3 : R / γ < R := (div_lt_iff₀ hγ_pos).mpr (by nlinarith)
            linarith
        exact Set.mem_iUnion₂.mpr ⟨⟨z, hzX⟩, hzC, hpz⟩
      have hcard : C_X.encard ≤ C.encard := by
        have hsub : Subtype.val '' C_X ⊆ C := by
          rintro z ⟨w, hw, rfl⟩; exact hw
        rw [← Subtype.val_injective.encard_image C_X]
        exact Set.encard_le_encard hsub
      exact (openCoveringNumber_le_encard hC_X_cov).trans hcard
    exact hle.trans (openCoveringNumber_ball_le_gammaCoverConst (x : Z) hR)
  · push Not at hRD
    have hRγ_gt : Metric.diam X < R / γ := by
      rw [lt_div_iff₀ hγ_pos]
      have hdiam_nn : 0 ≤ Metric.diam X := Metric.diam_nonneg
      nlinarith
    have hle1 : openCoveringNumber (R / γ) (Metric.ball x R) ≤ 1 := by
      refine openCoveringNumber_le_card (C := {x}) fun p _ ↦ ?_
      refine Set.mem_iUnion₂.mpr ⟨x, by simp, ?_⟩
      change dist (p : Z) (x : Z) < R / γ
      exact (Metric.dist_le_diam_of_mem hXbdd p.2 x.2).trans_lt hRγ_gt
    exact hle1.trans <| (one_le_openCoveringNumber_of_nonempty
      ⟨(x : Z), Metric.mem_ball_self hR⟩).trans
      (openCoveringNumber_ball_le_gammaCoverConst (x : Z) hR)

private theorem openCoveringNumber_ball_le_subtype {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} {z : Z} {R r : ℝ} (hsub : Metric.ball z R ⊆ S) (hz : z ∈ S) :
    openCoveringNumber r (Metric.ball z R) ≤
      openCoveringNumber r (Metric.ball (⟨z, hz⟩ : S) R) := by
  refine le_iInf₂ fun C hC ↦ ?_
  have himg : Metric.ball z R ⊆ ⋃ w ∈ (Subtype.val '' C), Metric.ball w r := by
    intro p hp
    have hpS : p ∈ S := hsub hp
    obtain ⟨w, hwC, hpw⟩ := Set.mem_iUnion₂.mp
      (hC (show (⟨p, hpS⟩ : S) ∈ Metric.ball (⟨z, hz⟩ : S) R from hp))
    exact Set.mem_iUnion₂.mpr ⟨w.1, ⟨w, hwC, rfl⟩, hpw⟩
  exact (openCoveringNumber_le_encard himg).trans (Set.encard_image_le _ _)

private theorem logb_two_le_gammaCoverDim_of_nontrivial {W : Type*} [MetricSpace W] [Nontrivial W]
    {γ : ℝ} (hγ : 1 < γ) : ENNReal.ofReal (Real.logb γ 2) ≤ gammaCoverDim W γ := by
  have h2 := two_le_gammaCoverConst_of_nontrivial W hγ
  by_cases htop : gammaCoverConst W γ = ⊤
  · rw [(gammaCoverDim_eq_top_iff W γ).mpr htop]; exact le_top
  · lift gammaCoverConst W γ to ℕ using htop with n hn
    rw [gammaCoverDim_of_const_eq_coe hn.symm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.logb_le_logb_of_le hγ (by norm_num) (by exact_mod_cast h2)

/-- **Sharp unconditional form of Lemma 3.4**:
If `Z = X ∪ Y` where `X, Y` are nonempty bounded subsets separated by
`d(X, Y) ≥ 2γ max(diam X, diam Y)` with `d(X, Y) > 0`, then
`λ_γ(Z) = max(max(λ_γ(X), λ_γ(Y)), 2)` and `dim_γ(Z) = max(max(dim_γ(X), dim_γ(Y)), log_γ 2)`. -/
theorem doubling_union_unconditional {Z : Type*} [PseudoMetricSpace Z] (X Y : Set Z)
    (hXY_union : X ∪ Y = Set.univ) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXbdd : Bornology.IsBounded X) (hYbdd : Bornology.IsBounded Y)
    {γ : ℝ} (hγ : 1 < γ)
    {D : ℝ} (hD_pos : 0 < D) (hD_sep : ∀ x ∈ X, ∀ y ∈ Y, D ≤ dist x y)
    (hD_diam : 2 * γ * max (Metric.diam X) (Metric.diam Y) ≤ D) :
    gammaCoverConst Z γ = max (max (gammaCoverConst X γ) (gammaCoverConst Y γ)) 2 ∧
    gammaCoverDim Z γ =
      max (max (gammaCoverDim X γ) (gammaCoverDim Y γ)) (ENNReal.ofReal (Real.logb γ 2)) := by
  classical
  have hγ_pos : 0 < γ := by linarith
  have hconst_eq :
      gammaCoverConst Z γ = max (max (gammaCoverConst X γ) (gammaCoverConst Y γ)) 2 := by
    apply le_antisymm
    · -- Upper bound: every ball `B(z, R)` either lies wholly in `X` or `Y`, or hits both.
      refine iSup_le fun z ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
      by_cases hboth : (Metric.ball z R ∩ X).Nonempty ∧ (Metric.ball z R ∩ Y).Nonempty
      · obtain ⟨⟨x, hxz, hxX⟩, ⟨y, hyz, hyY⟩⟩ := hboth
        have hR_gt : D / 2 < R := by
          have h1 : D ≤ dist x y := hD_sep x hxX y hyY
          have h2 : dist x y < 2 * R := by
            calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
              _ = dist x z + dist y z := by rw [dist_comm z y]
              _ < R + R := add_lt_add hxz hyz
              _ = 2 * R := by ring
          linarith
        have hRγ_gt : max (Metric.diam X) (Metric.diam Y) < R / γ := by
          rw [lt_div_iff₀ hγ_pos]
          linarith
        have hcov : Metric.ball z R ⊆ ⋃ w ∈ ({x, y} : Finset Z), Metric.ball w (R / γ) := by
          intro p _
          have hp : p ∈ X ∨ p ∈ Y := by
            have : p ∈ X ∪ Y := by rw [hXY_union]; trivial
            exact this
          rcases hp with hpX | hpY
          · refine Set.mem_iUnion₂.mpr ⟨x, by simp, ?_⟩
            rw [Metric.mem_ball]
            calc dist p x ≤ Metric.diam X := Metric.dist_le_diam_of_mem hXbdd hpX hxX
              _ ≤ max (Metric.diam X) (Metric.diam Y) := le_max_left _ _
              _ < R / γ := hRγ_gt
          · refine Set.mem_iUnion₂.mpr ⟨y, by simp, ?_⟩
            rw [Metric.mem_ball]
            calc dist p y ≤ Metric.diam Y := Metric.dist_le_diam_of_mem hYbdd hpY hyY
              _ ≤ max (Metric.diam X) (Metric.diam Y) := le_max_right _ _
              _ < R / γ := hRγ_gt
        have hle2 : openCoveringNumber (R / γ) (Metric.ball z R) ≤ 2 := by
          calc openCoveringNumber (R / γ) (Metric.ball z R)
              ≤ (({x, y} : Finset Z).card : ℕ∞) := openCoveringNumber_le_card (by simpa using hcov)
            _ ≤ 2 := by exact_mod_cast Finset.card_le_two
        exact hle2.trans (le_max_right _ _)
      · have hsub_or : Metric.ball z R ⊆ X ∨ Metric.ball z R ⊆ Y := by
          by_cases hXhit : (Metric.ball z R ∩ X).Nonempty
          · left
            have hYempty : Metric.ball z R ∩ Y = ∅ :=
              Set.not_nonempty_iff_eq_empty.mp fun hYhit ↦ hboth ⟨hXhit, hYhit⟩
            intro p hp
            have hpu : p ∈ X ∪ Y := by rw [hXY_union]; trivial
            rcases hpu with hpX | hpY
            · exact hpX
            · exfalso
              have : p ∈ Metric.ball z R ∩ Y := ⟨hp, hpY⟩
              rw [hYempty] at this
              exact this
          · right
            have hXempty : Metric.ball z R ∩ X = ∅ := Set.not_nonempty_iff_eq_empty.mp hXhit
            intro p hp
            have hpu : p ∈ X ∪ Y := by rw [hXY_union]; trivial
            rcases hpu with hpX | hpY
            · exfalso
              have : p ∈ Metric.ball z R ∩ X := ⟨hp, hpX⟩
              rw [hXempty] at this
              exact this
            · exact hpY
        rcases hsub_or with hsubX | hsubY
        · have hzX : z ∈ X := hsubX (Metric.mem_ball_self hR)
          exact (openCoveringNumber_ball_le_subtype hsubX hzX).trans <|
            (openCoveringNumber_ball_le_gammaCoverConst (⟨z, hzX⟩ : X) hR).trans <|
            (le_max_left _ _).trans (le_max_left _ _)
        · have hzY : z ∈ Y := hsubY (Metric.mem_ball_self hR)
          exact (openCoveringNumber_ball_le_subtype hsubY hzY).trans <|
            (openCoveringNumber_ball_le_gammaCoverConst (⟨z, hzY⟩ : Y) hR).trans <|
            (le_max_right _ _).trans (le_max_left _ _)
    · -- Lower bound: `max(λ_γ(X), λ_γ(Y), 2) ≤ λ_γ(Z)`.
      refine max_le (max_le ?_ ?_) ?_
      · exact gammaCoverConst_subspace_le_of_separated X Y hXY_union hXbdd hγ hD_sep
          ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hD_diam)
      · exact gammaCoverConst_subspace_le_of_separated Y X (by rwa [Set.union_comm]) hYbdd hγ
          (fun y hy x hx ↦ by rw [dist_comm]; exact hD_sep x hx y hy)
          ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hD_diam)
      · obtain ⟨x₀, hx₀⟩ := hXne
        obtain ⟨y₀, hy₀⟩ := hYne
        set d₀ := dist x₀ y₀
        have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hD_pos (hD_sep x₀ hx₀ y₀ hy₀)
        by_contra hlt
        push Not at hlt
        have hle1 : gammaCoverConst Z γ ≤ 1 := Order.le_of_lt_add_one hlt
        set R : ℝ := 2 * d₀
        have hR_pos : 0 < R := by positivity
        have hdist_lt : ∀ k : ℕ, d₀ < 2 * (R / γ ^ k) := by
          intro k
          have hle_one : openCoveringNumber (R / γ ^ k) (Metric.ball x₀ R) ≤ 1 := by
            calc openCoveringNumber (R / γ ^ k) (Metric.ball x₀ R)
                ≤ (gammaCoverConst Z γ) ^ k := openCoveringNumber_ball_div_pow_le hγ x₀ hR_pos k
              _ ≤ 1 ^ k := pow_le_pow_left' hle1 k
              _ = 1 := one_pow k
          obtain ⟨C, hCcov, hCcard⟩ :=
            exists_finset_cover_eq_openCoveringNumber (ne_top_of_le_ne_top (by simp) hle_one)
          have hC1 : C.card ≤ 1 := by exact_mod_cast hCcard.le.trans hle_one
          obtain ⟨z₁, hz₁C, hxz₁⟩ := Set.mem_iUnion₂.mp (hCcov (Metric.mem_ball_self hR_pos))
          obtain ⟨z₂, hz₂C, hyz₂⟩ := Set.mem_iUnion₂.mp (hCcov (show y₀ ∈ Metric.ball x₀ R by
            rw [Metric.mem_ball, dist_comm]; dsimp only [R]; linarith))
          have hz_eq : z₁ = z₂ := Finset.card_le_one.mp hC1 z₁ hz₁C z₂ hz₂C
          subst hz_eq
          rw [Metric.mem_ball] at hxz₁ hyz₂
          calc d₀ ≤ dist x₀ z₁ + dist z₁ y₀ := dist_triangle x₀ z₁ y₀
            _ = dist x₀ z₁ + dist y₀ z₁ := by rw [dist_comm z₁ y₀]
            _ < R / γ ^ k + R / γ ^ k := add_lt_add hxz₁ hyz₂
            _ = 2 * (R / γ ^ k) := by ring
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 : ℝ) hγ
        have h1 := hdist_lt k
        have hγk_pos : 0 < γ ^ k := pow_pos hγ_pos k
        have h2 : 2 * (R / γ ^ k) < d₀ := by
          dsimp only [R]; rw [mul_div_assoc', div_lt_iff₀ hγk_pos]; nlinarith
        linarith
  refine ⟨hconst_eq, ?_⟩
  by_cases hX : gammaCoverConst X γ = ⊤
  · have hZ : gammaCoverConst Z γ = ⊤ := by rw [hconst_eq, hX]; simp
    rw [(gammaCoverDim_eq_top_iff Z γ).mpr hZ, (gammaCoverDim_eq_top_iff X γ).mpr hX]; simp
  · by_cases hY : gammaCoverConst Y γ = ⊤
    · have hZ : gammaCoverConst Z γ = ⊤ := by rw [hconst_eq, hY]; simp
      rw [(gammaCoverDim_eq_top_iff Z γ).mpr hZ, (gammaCoverDim_eq_top_iff Y γ).mpr hY]; simp
    · lift gammaCoverConst X γ to ℕ using hX with a ha
      lift gammaCoverConst Y γ to ℕ using hY with b hb
      have hZ_coe : gammaCoverConst Z γ = ((max (max a b) 2 : ℕ) : ℕ∞) := by
        rw [hconst_eq]
        norm_cast
      rw [gammaCoverDim_of_const_eq_coe hZ_coe, gammaCoverDim_of_const_eq_coe ha.symm,
        gammaCoverDim_of_const_eq_coe hb.symm]
      have hlog_mono_nat : ∀ u v : ℕ, 2 ≤ max u v →
          Real.logb γ ((max u v : ℕ) : ℝ) = max (Real.logb γ (u : ℝ)) (Real.logb γ (v : ℝ)) := by
        intro u v huv
        rcases le_total u v with h | h
        · rw [max_eq_right h, max_eq_right]
          rcases eq_or_ne u 0 with rfl | hu0
          · simp only [Nat.cast_zero, Real.logb_zero]
            exact Real.logb_nonneg hγ (by
              have hv2 : 2 ≤ v := by simpa [max_eq_right h] using huv
              exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hv2)
          · exact Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0))
              (Nat.cast_le.mpr h)
        · rw [max_eq_left h, max_eq_left]
          rcases eq_or_ne v 0 with rfl | hv0
          · simp only [Nat.cast_zero, Real.logb_zero]
            exact Real.logb_nonneg hγ (by
              have hu2 : 2 ≤ u := by simpa [max_eq_left h] using huv
              exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hu2)
          · exact Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0))
              (Nat.cast_le.mpr h)
      have hlog_eq : Real.logb γ ((max (max a b) 2 : ℕ) : ℝ) =
          max (max (Real.logb γ (a : ℝ)) (Real.logb γ (b : ℝ))) (Real.logb γ 2) := by
        rw [hlog_mono_nat (max a b) 2 (le_max_right _ _), Nat.cast_ofNat]
        rcases le_total (max a b) 2 with h | h
        · have ha2 : Real.logb γ (a : ℝ) ≤ Real.logb γ 2 := by
            rcases eq_or_ne a 0 with rfl | ha0
            · simp [Real.logb_nonneg hγ (by norm_num : (1 : ℝ) ≤ 2)]
            · exact Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0))
                (by exact_mod_cast (le_max_left a b).trans h)
          have hb2 : Real.logb γ (b : ℝ) ≤ Real.logb γ 2 := by
            rcases eq_or_ne b 0 with rfl | hb0
            · simp [Real.logb_nonneg hγ (by norm_num : (1 : ℝ) ≤ 2)]
            · exact Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0))
                (by exact_mod_cast (le_max_right a b).trans h)
          have hab2 : Real.logb γ ((max a b : ℕ) : ℝ) ≤ Real.logb γ 2 := by
            rcases eq_or_ne (max a b) 0 with h0 | hne0
            · rw [h0]; simp [Real.logb_nonneg hγ (by norm_num : (1 : ℝ) ≤ 2)]
            · exact Real.logb_le_logb_of_le hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0))
                (by exact_mod_cast h)
          rw [max_eq_right hab2, max_eq_right (max_le ha2 hb2)]
        · rw [hlog_mono_nat a b h]
      rw [hlog_eq, ENNReal.ofReal_max, ENNReal.ofReal_max]

/-- **Repaired Lemma 3.4**: When at least one of the two well-separated
subspaces `X, Y` is nontrivial (contains at least two points),
`dim_γ(Z) = max(dim_γ(X), dim_γ(Y))`. -/
theorem doubling_union {Z : Type*} [MetricSpace Z] (X Y : Set Z)
    (hXY_union : X ∪ Y = Set.univ) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXbdd : Bornology.IsBounded X) (hYbdd : Bornology.IsBounded Y)
    (hnontriv : Nontrivial X ∨ Nontrivial Y)
    {γ : ℝ} (hγ : 1 < γ)
    {D : ℝ} (hD_pos : 0 < D) (hD_sep : ∀ x ∈ X, ∀ y ∈ Y, D ≤ dist x y)
    (hD_diam : 2 * γ * max (Metric.diam X) (Metric.diam Y) ≤ D) :
    gammaCoverDim Z γ = max (gammaCoverDim X γ) (gammaCoverDim Y γ) := by
  have hun := (doubling_union_unconditional X Y hXY_union hXne hYne hXbdd hYbdd hγ hD_pos hD_sep
    hD_diam).2
  rw [hun]
  refine max_eq_left ?_
  rcases hnontriv with hX | hY
  · exact (logb_two_le_gammaCoverDim_of_nontrivial (W := X) hγ).trans (le_max_left _ _)
  · exact (logb_two_le_gammaCoverDim_of_nontrivial (W := Y) hγ).trans (le_max_right _ _)

/-! ### Assouad Dimension (Definition 3.5) and Lemmas 3.6–3.7 -/

/-- The **Assouad dimension** `dim_A(X) ∈ [0, ∞]` of a metric space `(X, d)` (Definition 3.5):
infimum of `s ≥ 0` such that `∃ C > 0`, `∀ x ∈ X`, `∀ 0 < r < R`, `N_r(B(x, R)) ≤ C (R / r)^s`. -/
noncomputable def assouadDim (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  sInf { ρ : ℝ≥0∞ | ∃ s : ℝ≥0, ρ = (s : ℝ≥0∞) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r R : ℝ), 0 < r → r < R →
      (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤ ENNReal.ofReal (C * (R / r) ^ (s : ℝ)) }

/-- Upper bound witness criterion for `assouadDim X ≤ s`. -/
theorem assouadDim_le_of_bound {X : Type*} [PseudoMetricSpace X] {s : ℝ≥0} {C : ℝ} (hC : 0 < C)
    (h : ∀ (x : X) (r R : ℝ), 0 < r → r < R →
      (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤ ENNReal.ofReal (C * (R / r) ^ (s : ℝ))) :
    assouadDim X ≤ (s : ℝ≥0∞) :=
  sInf_le ⟨s, rfl, C, hC, h⟩

/-- Lower bound criterion for `ρ ≤ assouadDim X`. -/
theorem le_assouadDim_of_forall_bound {X : Type*} [PseudoMetricSpace X] {ρ : ℝ≥0∞}
    (h : ∀ (s : ℝ≥0) (C : ℝ), 0 < C →
      (∀ (x : X) (r R : ℝ), 0 < r → r < R →
        (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤
          ENNReal.ofReal (C * (R / r) ^ (s : ℝ))) →
      ρ ≤ (s : ℝ≥0∞)) :
    ρ ≤ assouadDim X :=
  le_sInf fun _ ⟨s, hs, C, hC, hbound⟩ ↦ hs ▸ h s C hC hbound

/-- Strict upper bound characterization of `assouadDim X`. -/
theorem assouadDim_lt_iff {X : Type*} [PseudoMetricSpace X] {ρ : ℝ≥0∞} :
    assouadDim X < ρ ↔
      ∃ (t : ℝ≥0), (t : ℝ≥0∞) < ρ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (x : X) (r R : ℝ), 0 < r → r < R →
          (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤
            ENNReal.ofReal (C * (R / r) ^ (t : ℝ)) := by
  unfold assouadDim
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨t, rfl, C, hC, hbound⟩, hlt⟩
    exact ⟨t, hlt, C, hC, hbound⟩
  · rintro ⟨t, hlt, C, hC, hbound⟩
    exact ⟨(t : ℝ≥0∞), ⟨t, rfl, C, hC, hbound⟩, hlt⟩

/-- Any finite metric space has Assouad dimension `0`. -/
theorem assouadDim_eq_zero_of_finite (X : Type*) [PseudoMetricSpace X] [Finite X] :
    assouadDim X = 0 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [← le_zero_iff, ← ENNReal.coe_zero]
  refine assouadDim_le_of_bound (C := (Fintype.card X : ℝ) + 1) (by positivity) ?_
  intro x r R hr _
  have hcov : Metric.ball x R ⊆ ⋃ y ∈ (Finset.univ : Finset X), Metric.ball y r := fun z _ ↦
    Set.mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, Metric.mem_ball_self hr⟩
  have hle := openCoveringNumber_le_card (C := Finset.univ) (by simpa using hcov)
  calc (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞)
      ≤ ((Fintype.card X : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hle
    _ = ENNReal.ofReal (Fintype.card X : ℝ) := by simp [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((Fintype.card X : ℝ) + 1) * (R / r) ^ ((0 : ℝ≥0) : ℝ)) := by
        simp only [NNReal.coe_zero, Real.rpow_zero, mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lemma 3.6** (`\label{doubling_assouad}`, inequality part): for every `γ > 1`,
`dim_A(X) ≤ dim_γ(X)`. -/
theorem assouadDim_le_gammaCoverDim (X : Type*) [PseudoMetricSpace X] {γ : ℝ} (hγ : 1 < γ) :
    assouadDim X ≤ gammaCoverDim X γ := by
  by_cases htop : gammaCoverDim X γ = ⊤
  · rw [htop]; exact le_top
  · have hconst_ne : gammaCoverConst X γ ≠ ⊤ :=
      (gammaCoverDim_eq_top_iff X γ).not.mp htop
    lift gammaCoverConst X γ to ℕ using hconst_ne with m hm
    have hdim_eq : gammaCoverDim X γ = ENNReal.ofReal (Real.logb γ (m : ℝ)) :=
      gammaCoverDim_of_const_eq_coe hm.symm
    rw [hdim_eq]
    rcases eq_or_ne m 0 with rfl | hm0
    · -- `λ_γ = 0` means `X` is empty!
      have hXempty : IsEmpty X := by
        refine ⟨fun x ↦ ?_⟩
        have h1 := one_le_openCoveringNumber_of_nonempty (r := 1 / γ)
          ⟨x, Metric.mem_ball_self zero_lt_one⟩
        have hle := openCoveringNumber_ball_le_gammaCoverConst (X := X) (γ := γ) x zero_lt_one
        rw [← hm] at hle
        exact absurd (h1.trans hle) (by decide)
      have h0 : assouadDim X = 0 := assouadDim_eq_zero_of_finite X
      simp [h0]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hlog_nn : 0 ≤ Real.logb γ (m : ℝ) := Real.logb_nonneg hγ hm_ge1
      let s : ℝ≥0 := ⟨Real.logb γ (m : ℝ), hlog_nn⟩
      rw [ENNReal.ofReal_eq_coe_nnreal hlog_nn]
      refine assouadDim_le_of_bound (s := s) (C := (m : ℝ)) hm_pos fun x r R hr hR ↦ ?_
      have hγ_pos : 0 < γ := by linarith
      set α : ℝ := R / r
      have hα_gt1 : 1 < α := (one_lt_div hr).mpr hR
      set k : ℕ := Nat.ceil (Real.logb γ α)
      have hk_pos : 1 ≤ k := by
        have hlog_pos : 0 < Real.logb γ α := Real.logb_pos hγ hα_gt1
        exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
          have hle : Real.logb γ α ≤ (k : ℝ) := Nat.le_ceil _
          rw [h0] at hle; simp at hle; linarith
      have hα_le : α ≤ γ ^ k := by
        have h1 : γ ^ Real.logb γ α = α := Real.rpow_logb hγ_pos hγ.ne' (by linarith)
        rw [← h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hγ.le (Nat.le_ceil _)
      have hrad : R / γ ^ k ≤ r := by
        rw [div_le_iff₀ (pow_pos hγ_pos k)]
        have := (div_le_iff₀ hr).mp hα_le
        linarith
      have hcov : openCoveringNumber r (Metric.ball x R) ≤ ((m ^ k : ℕ) : ℕ∞) := by
        calc openCoveringNumber r (Metric.ball x R)
            ≤ openCoveringNumber (R / γ ^ k) (Metric.ball x R) :=
              openCoveringNumber_anti_radius hrad
          _ ≤ (gammaCoverConst X γ) ^ k :=
              openCoveringNumber_ball_div_pow_le hγ x (lt_trans hr hR) k
          _ = (m : ℕ∞) ^ k := by rw [← hm]
          _ = ((m ^ k : ℕ) : ℕ∞) := (Nat.cast_pow m k).symm
      have hpow_le : ((m : ℝ) ^ k) ≤ (m : ℝ) * α ^ (s : ℝ) := by
        have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ Real.logb γ α := by
          have hlt := Nat.ceil_lt_add_one (Real.logb_nonneg hγ hα_gt1.le)
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_pos
          linarith
        have hγ_k1 : γ ^ (k - 1) ≤ α := by
          have h1 : γ ^ Real.logb γ α = α := Real.rpow_logb hγ_pos hγ.ne' (by linarith)
          rw [← h1, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hγ.le hk1_le
        have hmk : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        rw [hmk]
        refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
        have hms : (m : ℝ) = γ ^ (s : ℝ) := (Real.rpow_logb hγ_pos hγ.ne' hm_pos).symm
        calc (m : ℝ) ^ (k - 1) = (γ ^ (s : ℝ)) ^ ((k - 1 : ℕ) : ℝ) := by
              rw [← hms, Real.rpow_natCast]
          _ = (γ ^ ((k - 1 : ℕ) : ℝ)) ^ (s : ℝ) := by
              rw [← Real.rpow_mul hγ_pos.le, mul_comm, Real.rpow_mul hγ_pos.le]
          _ = (γ ^ (k - 1)) ^ (s : ℝ) := by rw [Real.rpow_natCast]
          _ ≤ α ^ (s : ℝ) := Real.rpow_le_rpow (pow_nonneg hγ_pos.le _) hγ_k1 s.coe_nonneg
      calc (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞)
          ≤ (((m ^ k : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov
        _ = ENNReal.ofReal ((m : ℝ) ^ k) := by
            simp [ENNReal.ofReal_natCast, Nat.cast_pow]
        _ ≤ ENNReal.ofReal ((m : ℝ) * α ^ (s : ℝ)) := ENNReal.ofReal_le_ofReal hpow_le

/-- **Lemma 3.6**: A metric space has finite Assouad dimension if and
only if it is doubling, and `dim_A(X) ≤ dim_γ(X)` for every `γ > 1`. -/
theorem doubling_assouad (X : Type*) [PseudoMetricSpace X] :
    (assouadDim X ≠ ⊤ ↔ IsDoublingSpace X) ∧
    ∀ {γ : ℝ}, 1 < γ → assouadDim X ≤ gammaCoverDim X γ := by
  refine ⟨⟨?_, ?_⟩, fun hγ ↦ assouadDim_le_gammaCoverDim X hγ⟩
  · intro hfin
    rw [assouadDim, ne_eq, sInf_eq_top] at hfin
    push Not at hfin
    obtain ⟨ρ, ⟨s, rfl, C, hC, hbound⟩, _⟩ := hfin
    unfold IsDoublingSpace
    rw [ne_eq, gammaCoverDim_eq_top_iff]
    have hconst : gammaCoverConst X 2 ≤ Nat.floor (C * (2 : ℝ) ^ (s : ℝ)) := by
      refine iSup_le fun x ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
      have h1 := hbound x (R / 2) R (by positivity) (by linarith)
      have hratio : R / (R / 2) = 2 := by field_simp [hR.ne']
      rw [hratio] at h1
      have hne : openCoveringNumber (R / 2) (Metric.ball x R) ≠ ⊤ := by
        intro htop; rw [htop] at h1
        exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
      lift openCoveringNumber (R / 2) (Metric.ball x R) to ℕ using hne with n hn
      have hle : (n : ℝ) ≤ C * (2 : ℝ) ^ (s : ℝ) := by
        have h2 : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (s : ℝ)) := by
          simpa [ENNReal.ofReal_natCast] using h1
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))).mp h2
      exact_mod_cast Nat.le_floor hle
    exact ne_top_of_le_ne_top (by simp) hconst
  · intro hdoub
    exact ne_top_of_le_ne_top hdoub (assouadDim_le_gammaCoverDim X (by norm_num : (1 : ℝ) < 2))

/-- **Lemma 3.7**: Every finite-dimensional real normed space `E` of
dimension `d` has Assouad dimension `dim_A(E) = d`. -/
theorem assouad_vector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    assouadDim E = (Module.finrank ℝ E : ℝ≥0∞) := by
  set d := Module.finrank ℝ E
  apply le_antisymm
  · -- Upper bound: `N_r(B(x, R)) ≤ (1 + 2 R / r)^d ≤ 3^d (R / r)^d`.
    have hle := assouadDim_le_of_bound (X := E) (s := (d : ℝ≥0)) (C := (3 : ℝ) ^ d) (by positivity)
      fun x r R hr hR ↦ ?_
    · simpa using hle
    · have hup := (openCoveringNumber_ball_normedSpace_bounds E x hr hR).2
      refine hup.trans (ENNReal.ofReal_le_ofReal ?_)
      have hratio : 1 < R / r := (one_lt_div hr).mpr hR
      have hbase : 1 + 2 * R / r ≤ 3 * (R / r) := by
        rw [mul_div_assoc]; linarith
      have hR_pos : 0 < R := lt_trans hr hR
      calc (1 + 2 * R / r) ^ d ≤ (3 * (R / r)) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
        _ = (3 : ℝ) ^ d * (R / r) ^ d := mul_pow _ _ _
        _ = (3 : ℝ) ^ d * (R / r) ^ ((d : ℝ≥0) : ℝ) := by
            simp [Real.rpow_natCast]
  · -- Lower bound: if `N_r(B(0, R)) ≤ C (R / r)^s` for all `0 < r < R`, then `d ≤ s`.
    refine le_sInf ?_
    rintro ρ ⟨s, rfl, C, hC, hbound⟩
    have hds : (d : ℝ) ≤ (s : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < (d : ℝ) - (s : ℝ) := by linarith
      -- Choose `t = 2^(k + 1) > 1` with `C < t^(d - s)`.
      have hbase_gt1 : 1 < (2 : ℝ) ^ ((d : ℝ) - (s : ℝ)) :=
        Real.one_lt_rpow one_lt_two hdiff
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hbase_gt1
      set t : ℝ := (2 : ℝ) ^ (k + 1)
      have ht_gt1 : 1 < t := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k)
      have ht_pos : 0 < t := by linarith
      have hC_lt : C < t ^ ((d : ℝ) - (s : ℝ)) := by
        have hpow_eq : t ^ ((d : ℝ) - (s : ℝ)) = ((2 : ℝ) ^ ((d : ℝ) - (s : ℝ))) ^ (k + 1) := by
          dsimp only [t]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hpow_eq, pow_succ]
        have h1 : ((2 : ℝ) ^ ((d : ℝ) - (s : ℝ))) ^ k * 1 <
            ((2 : ℝ) ^ ((d : ℝ) - (s : ℝ))) ^ k * (2 : ℝ) ^ ((d : ℝ) - (s : ℝ)) :=
          mul_lt_mul_of_pos_left hbase_gt1 (pow_pos (by linarith) k)
        linarith
      have hlow := (openCoveringNumber_ball_normedSpace_bounds E 0 zero_lt_one ht_gt1).1
      have hup := hbound 0 1 t zero_lt_one ht_gt1
      have hcomb : ENNReal.ofReal (t ^ d) ≤ ENNReal.ofReal (C * t ^ (s : ℝ)) := by
        have h1 := hlow.trans hup
        simpa [div_one] using h1
      have hreal : t ^ d ≤ C * t ^ (s : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.rpow_nonneg ht_pos.le _))).mp hcomb
      have hts_pos : 0 < t ^ (s : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have htd_eq : t ^ d = t ^ ((d : ℝ) - (s : ℝ)) * t ^ (s : ℝ) := by
        rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_natCast]
      rw [htd_eq] at hreal
      have hleC : t ^ ((d : ℝ) - (s : ℝ)) ≤ C := le_of_mul_le_mul_right hreal hts_pos
      linarith
    exact_mod_cast hds

end Papers.arxiv_2307_09350
