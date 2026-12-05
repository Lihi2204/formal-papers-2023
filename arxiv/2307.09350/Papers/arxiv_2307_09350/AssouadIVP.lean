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

public import Papers.arxiv_2307_09350.AssouadTree

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate-Value Property for the Assouad Dimension (Theorem 3.8)

This module gives an unconditional proof under standard Lean axioms of Theorem `\ref{ivp}`
(Chen–Wu–Wei and Wen–Wu) from Section 3 of Hristo Papazov, *"The Role of Dimension in the Online
Chasing Problem"* (`arXiv:2307.09350`).

## Main results

* `Papers.arxiv_2307_09350.assouadDim_le_of_isometry`: isometric embeddings preserve Assouad
  dimension upper bounds (`Isometry f → dim_A(A) ≤ dim_A(B)`).
* `Papers.arxiv_2307_09350.assouadDim_mono_set`: monotonicity of Assouad dimension under
  subspaces (`A ⊆ B → dim_A(A) ≤ dim_A(B)`).
* `Papers.arxiv_2307_09350.assouadDim_union`: finite stability of Assouad dimension
  (`dim_A(A ∪ B) = max(dim_A(A), dim_A(B))`).
* `Papers.arxiv_2307_09350.assouad_ivp_countable` (Wen–Wu bullet of Theorem `\ref{ivp}`): for
  every doubling metric space `(X, d)` and every `0 ≤ ρ < dim_A(X)`, there exists a countable
  subspace `Y ⊆ X` with `dim_A(Y) = ρ` (proved in full generality without requiring boundedness).
* `Papers.arxiv_2307_09350.assouad_ivp` (Chen–Wu–Wei bullet of Theorem `\ref{ivp}`): for every
  doubling metric space `(X, d)` and every `0 ≤ ρ ≤ dim_A(X)`, there exists a subspace `Y ⊆ X`
  with `dim_A(Y) = ρ`.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal

/-! ### Basic Monotonicity, Isometry Invariance, and Finite Stability of Assouad Dimension -/

/-- Shifting centers of an `(r / 2)`-cover in `B` to an isometric preimage in `A` gives an
`r`-cover in `A` of no greater cardinality. -/
private theorem openCoveringNumber_le_half_of_isometry {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {f : A → B} (hf : Isometry f) {E : Set A} {r : ℝ} :
    openCoveringNumber r E ≤ openCoveringNumber (r / 2) (f '' E) := by
  refine le_openCoveringNumber fun C hC ↦ ?_
  let C_hit : Set B := { c ∈ C | ∃ a ∈ E, dist (f a) c < r / 2 }
  have hex : ∀ c : C_hit, ∃ a : A, a ∈ E ∧ dist (f a) c.1 < r / 2 := fun c ↦ c.2.2
  choose φ hφE hφd using hex
  let C' : Set A := Set.range φ
  have hcov : E ⊆ ⋃ a ∈ C', Metric.ball a r := by
    intro x hx
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hC ⟨x, hx, rfl⟩)
    let c' : C_hit := ⟨c, hcC, x, hx, hxc⟩
    refine Set.mem_iUnion₂.mpr ⟨φ c', ⟨c', rfl⟩, ?_⟩
    rw [Metric.mem_ball, ← hf.dist_eq]
    calc dist (f x) (f (φ c'))
        ≤ dist (f x) c + dist c (f (φ c')) := dist_triangle _ _ _
      _ = dist (f x) c + dist (f (φ c')) c := by rw [dist_comm c (f (φ c'))]
      _ < r / 2 + r / 2 := add_lt_add hxc (hφd c')
      _ = r := add_halves r
  have hcard : C'.encard ≤ C.encard := by
    calc C'.encard = (Set.range φ).encard := rfl
      _ ≤ ENat.card C_hit := by
          rw [← Set.image_univ, ← ENat.card_coe_set_eq]
          calc (φ '' Set.univ).encard ≤ (Set.univ : Set C_hit).encard := Set.encard_image_le _ _
            _ = ENat.card C_hit := Set.encard_univ _
      _ = C_hit.encard := ENat.card_coe_set_eq C_hit
      _ ≤ C.encard := Set.encard_le_encard fun _ hc ↦ hc.1
  exact (openCoveringNumber_le_encard hcov).trans hcard

/-- An isometric map `f : A → B` satisfies `dim_A(A) ≤ dim_A(B)`. -/
theorem assouadDim_le_of_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (hf : Isometry f) : assouadDim A ≤ assouadDim B := by
  refine le_assouadDim_of_forall_bound fun s C hC hbound ↦ ?_
  refine assouadDim_le_of_bound (s := s) (C := C * (2 : ℝ) ^ (s : ℝ)) (by positivity) ?_
  intro a r R hr hR
  have himg : f '' Metric.ball a R ⊆ Metric.ball (f a) R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, hf.dist_eq]
    exact hx
  have hcov : openCoveringNumber r (Metric.ball a R) ≤
      openCoveringNumber (r / 2) (Metric.ball (f a) R) :=
    (openCoveringNumber_le_half_of_isometry hf).trans (openCoveringNumber_mono_set himg)
  have hb := hbound (f a) (r / 2) R (by positivity) (by linarith)
  have hratio : R / (r / 2) = 2 * (R / r) := by field_simp [hr.ne']
  rw [hratio, Real.mul_rpow (by norm_num) (div_nonneg (lt_trans hr hR).le hr.le)] at hb
  calc (openCoveringNumber r (Metric.ball a R) : ℝ≥0∞)
      ≤ (openCoveringNumber (r / 2) (Metric.ball (f a) R) : ℝ≥0∞) := ENat.toENNReal_mono hcov
    _ ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (s : ℝ) * (R / r) ^ (s : ℝ))) := hb
    _ = ENNReal.ofReal (C * (2 : ℝ) ^ (s : ℝ) * (R / r) ^ (s : ℝ)) := by ring_nf

/-- Monotonicity of Assouad dimension under subspaces: `A ⊆ B → dim_A(A) ≤ dim_A(B)`. -/
theorem assouadDim_mono_set {X : Type*} [PseudoMetricSpace X] {A B : Set X} (hAB : A ⊆ B) :
    assouadDim A ≤ assouadDim B :=
  assouadDim_le_of_isometry (f := Set.inclusion hAB) (Isometry.of_dist_eq fun _ _ ↦ rfl)

/-- Every subspace `A ⊆ X` has `dim_A(A) ≤ dim_A(X)`. -/
theorem assouadDim_le_self {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    assouadDim A ≤ assouadDim X :=
  assouadDim_le_of_isometry (f := Subtype.val) (Isometry.of_dist_eq fun _ _ ↦ rfl)

/-- The Assouad dimension of `Set.univ : Set X` equals `dim_A(X)`. -/
theorem assouadDim_univ (X : Type*) [PseudoMetricSpace X] :
    assouadDim (Set.univ : Set X) = assouadDim X :=
  le_antisymm (assouadDim_le_self Set.univ)
    (assouadDim_le_of_isometry (f := fun x : X ↦ (⟨x, trivial⟩ : (Set.univ : Set X)))
      (Isometry.of_dist_eq fun _ _ ↦ rfl))

/-- An isometric map `f : A → B` preserves Assouad dimension on its image:
`dim_A(range f) = dim_A(A)`. -/
theorem assouadDim_range_eq {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (hf : Isometry f) : assouadDim (Set.range f) = assouadDim A := by
  apply le_antisymm
  · let g : Set.range f → A := fun y ↦ y.2.choose
    have hg : Isometry g := Isometry.of_dist_eq fun y₁ y₂ ↦ by
      rw [← hf.dist_eq, y₁.2.choose_spec, y₂.2.choose_spec]
      rfl
    exact assouadDim_le_of_isometry hg
  · exact assouadDim_le_of_isometry (f := fun a ↦ (⟨f a, a, rfl⟩ : Set.range f))
      (Isometry.of_dist_eq fun x y ↦ hf.dist_eq x y)

/-- Utility: `u ≤ v` in `ℝ≥0∞` if every finite `t : ℝ≥0` strictly above `v` satisfies `u ≤ t`. -/
private theorem ennreal_le_of_forall_nnreal_gt {u v : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, v < (t : ℝ≥0∞) → u ≤ (t : ℝ≥0∞)) : u ≤ v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hvw, hwu⟩ := exists_between hlt
  have hw_ne : w ≠ ⊤ := ne_top_of_lt hwu
  have hcoe : (w.toNNReal : ℝ≥0∞) = w := ENNReal.coe_toNNReal hw_ne
  have hle := h w.toNNReal (hcoe.symm ▸ hvw)
  rw [hcoe] at hle
  exact not_lt_of_ge hle hwu

/-- Finite stability of Assouad dimension: `dim_A(A ∪ B) = max(dim_A(A), dim_A(B))`. -/
theorem assouadDim_union {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    assouadDim (A ∪ B : Set X) = max (assouadDim A) (assouadDim B) := by
  apply le_antisymm
  · refine ennreal_le_of_forall_nnreal_gt fun t ht ↦ ?_
    have hA_lt : assouadDim A < (t : ℝ≥0∞) := lt_of_le_of_lt (le_max_left _ _) ht
    have hB_lt : assouadDim B < (t : ℝ≥0∞) := lt_of_le_of_lt (le_max_right _ _) ht
    obtain ⟨tA, htA, CA, hCA, hbA⟩ := assouadDim_lt_iff.mp hA_lt
    obtain ⟨tB, htB, CB, hCB, hbB⟩ := assouadDim_lt_iff.mp hB_lt
    have htA_le : (tA : ℝ) ≤ (t : ℝ) := by exact_mod_cast htA.le
    have htB_le : (tB : ℝ) ≤ (t : ℝ) := by exact_mod_cast htB.le
    have hpart : ∀ (S : Set X) (hS : S ⊆ A ∪ B) (tS : ℝ≥0) (CS : ℝ),
        (tS : ℝ) ≤ (t : ℝ) → 0 < CS →
        (∀ (x : S) (r R : ℝ), 0 < r → r < R →
          (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤
            ENNReal.ofReal (CS * (R / r) ^ (tS : ℝ))) →
        ∀ (z : (A ∪ B : Set X)) (r R : ℝ), 0 < r → r < R →
          (openCoveringNumber r { w : (A ∪ B : Set X) | w ∈ Metric.ball z R ∧ w.1 ∈ S } : ℝ≥0∞) ≤
            ENNReal.ofReal (CS * (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ)) := by
      intro S hS tS CS htS hCS hbS z r R hr hR
      let E : Set (A ∪ B : Set X) := { w | w ∈ Metric.ball z R ∧ w.1 ∈ S }
      by_cases hE : E.Nonempty
      · obtain ⟨a₀, ha₀_ball, ha₀S⟩ := hE
        have hcov : openCoveringNumber r E ≤
            openCoveringNumber r (Metric.ball (⟨a₀.1, ha₀S⟩ : S) (2 * R)) := by
          refine le_openCoveringNumber fun C hC ↦ ?_
          let C' : Set (A ∪ B : Set X) := (Set.inclusion hS) '' C
          have hC'_cov : E ⊆ ⋃ w ∈ C', Metric.ball w r := by
            intro w ⟨hw_ball, hwS⟩
            have hw_in : (⟨w.1, hwS⟩ : S) ∈ Metric.ball (⟨a₀.1, ha₀S⟩ : S) (2 * R) := by
              change dist w.1 a₀.1 < 2 * R
              calc dist w.1 a₀.1 ≤ dist w.1 z.1 + dist z.1 a₀.1 := dist_triangle _ _ _
                _ = dist w.1 z.1 + dist a₀.1 z.1 := by rw [dist_comm z.1 a₀.1]
                _ < R + R := add_lt_add hw_ball ha₀_ball
                _ = 2 * R := by ring
            obtain ⟨c, hcC, hwc⟩ := Set.mem_iUnion₂.mp (hC hw_in)
            exact Set.mem_iUnion₂.mpr ⟨Set.inclusion hS c, ⟨c, hcC, rfl⟩, hwc⟩
          exact (openCoveringNumber_le_encard hC'_cov).trans (Set.encard_image_le _ _)
        have h1 := hbS ⟨a₀.1, ha₀S⟩ r (2 * R) hr (by linarith)
        have hratio_ge1 : (1 : ℝ) ≤ 2 * R / r := by rw [one_le_div hr]; linarith
        have hpow : (2 * R / r) ^ (tS : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ) := by
          calc (2 * R / r) ^ (tS : ℝ) ≤ (2 * R / r) ^ (t : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hratio_ge1 htS
            _ = (2 * (R / r)) ^ (t : ℝ) := by rw [mul_div_assoc]
            _ = (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ) :=
                Real.mul_rpow (by norm_num) (div_nonneg (lt_trans hr hR).le hr.le)
        calc (openCoveringNumber r E : ℝ≥0∞)
            ≤ (openCoveringNumber r (Metric.ball (⟨a₀.1, ha₀S⟩ : S) (2 * R)) : ℝ≥0∞) :=
              ENat.toENNReal_mono hcov
          _ ≤ ENNReal.ofReal (CS * (2 * R / r) ^ (tS : ℝ)) := h1
          _ ≤ ENNReal.ofReal (CS * ((2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hCS.le)
          _ = ENNReal.ofReal (CS * (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ)) := by ring_nf
      · have hE0 : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
        change (openCoveringNumber r E : ℝ≥0∞) ≤ _
        rw [hE0, openCoveringNumber_empty]
        simp
    refine assouadDim_le_of_bound (s := t) (C := (CA + CB) * (2 : ℝ) ^ (t : ℝ)) (by positivity) ?_
    intro z r R hr hR
    let EA : Set (A ∪ B : Set X) := { w | w ∈ Metric.ball z R ∧ w.1 ∈ A }
    let EB : Set (A ∪ B : Set X) := { w | w ∈ Metric.ball z R ∧ w.1 ∈ B }
    have hsplit : Metric.ball z R ⊆ EA ∪ EB := by
      intro w hw
      rcases w.2 with hwA | hwB
      · exact Or.inl ⟨hw, hwA⟩
      · exact Or.inr ⟨hw, hwB⟩
    have hunion_le : openCoveringNumber r (Metric.ball z R) ≤
        openCoveringNumber r EA + openCoveringNumber r EB :=
      (openCoveringNumber_mono_set hsplit).trans (openCoveringNumber_union_le r EA EB)
    have hEA := hpart A Set.subset_union_left tA CA htA_le hCA hbA z r R hr hR
    have hEB := hpart B Set.subset_union_right tB CB htB_le hCB hbB z r R hr hR
    have hRpos : 0 < R := lt_trans hr hR
    calc (openCoveringNumber r (Metric.ball z R) : ℝ≥0∞)
        ≤ ((openCoveringNumber r EA + openCoveringNumber r EB : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_mono hunion_le
      _ = (openCoveringNumber r EA : ℝ≥0∞) + (openCoveringNumber r EB : ℝ≥0∞) :=
          ENat.toENNReal_add _ _
      _ ≤ ENNReal.ofReal (CA * (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ)) +
            ENNReal.ofReal (CB * (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ)) := add_le_add hEA hEB
      _ = ENNReal.ofReal ((CA + CB) * (2 : ℝ) ^ (t : ℝ) * (R / r) ^ (t : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · exact max_le (assouadDim_mono_set Set.subset_union_left)
      (assouadDim_mono_set Set.subset_union_right)

/-- Adding a finite set does not change the Assouad dimension. -/
theorem assouadDim_union_finite {X : Type*} [PseudoMetricSpace X] {F B : Set X}
    (hF : F.Finite) : assouadDim (F ∪ B : Set X) = assouadDim B := by
  have : Finite F := hF.to_subtype
  simp [assouadDim_union, assouadDim_eq_zero_of_finite F]

/-- Finite stability over finite indexed unions:
`dim_A(⋃ i ∈ s, S i) = sup_{i ∈ s} dim_A(S i)`. -/
theorem assouadDim_biUnion_finset {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι)
    (S : ι → Set X) :
    assouadDim (⋃ i ∈ s, S i : Set X) = s.sup (fun i ↦ assouadDim (S i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), S i : Set X) = ∅ := by simp
    rw [hempty, Finset.sup_empty, bot_eq_zero]
    exact assouadDim_eq_zero_of_finite (∅ : Set X)
  | @insert a s ha ih =>
    have hset : (⋃ i ∈ insert a s, S i : Set X) = S a ∪ (⋃ i ∈ s, S i : Set X) := by
      ext x; simp
    rw [hset, assouadDim_union, ih, Finset.sup_insert]

/-! ### Shared Helpers for the Approximate Intermediate-Value Property -/

/-- Any `ε`-separated subset inside a ball of a doubling space is finite. -/
private theorem finite_of_isDoublingSpace_separated {Z : Type*} [PseudoMetricSpace Z]
    (hZ : IsDoublingSpace Z) {x : Z} {R ε : ℝ} (hε : 0 < ε) {N : Set Z}
    (hsub : N ⊆ Metric.ball x R) (hsep : N.Pairwise fun u v ↦ ε ≤ dist u v) : N.Finite := by
  by_cases hR : 0 < R
  · have htop : gammaCoverConst Z 2 ≠ ⊤ :=
      (gammaCoverDim_eq_top_iff Z 2).not.mp
        ((gammaCoverDim_ne_top_iff_isDoublingSpace Z one_lt_two).mpr hZ)
    lift gammaCoverConst Z 2 to ℕ using htop with lam2 hlam2
    set k : ℕ := Nat.ceil (Real.logb 2 (2 * R / ε))
    have hrad : R / (2 : ℝ) ^ k ≤ ε / 2 := by
      have h2k : 2 * R / ε ≤ (2 : ℝ) ^ k := by
        by_cases h1 : 1 ≤ 2 * R / ε
        · have hlog := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
            (show (0 : ℝ) < 2 * R / ε by positivity)
          rw [← hlog, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        · push Not at h1
          exact h1.le.trans (one_le_pow₀ (by norm_num))
      rw [div_le_div_iff₀ (pow_pos (by norm_num) k) (by norm_num)]
      have hmul := (div_le_iff₀ hε).mp h2k
      linarith only [hmul]
    have h1 : N.encard ≤ openCoveringNumber (ε / 2) (Metric.ball x R) :=
      encard_le_openCoveringNumber_half_of_pairwise hsub hsep
    have h2 : openCoveringNumber (ε / 2) (Metric.ball x R) ≤
        openCoveringNumber (R / (2 : ℝ) ^ k) (Metric.ball x R) :=
      openCoveringNumber_anti_radius hrad
    have h3 : openCoveringNumber (R / (2 : ℝ) ^ k) (Metric.ball x R) ≤ ((lam2 ^ k : ℕ) : ℕ∞) := by
      calc openCoveringNumber (R / (2 : ℝ) ^ k) (Metric.ball x R)
          ≤ (gammaCoverConst Z 2) ^ k := openCoveringNumber_ball_div_pow_le one_lt_two x hR k
        _ = ((lam2 ^ k : ℕ) : ℕ∞) := by rw [← hlam2, Nat.cast_pow]
    exact Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) (h1.trans (h2.trans h3)))
  · have hemp : Metric.ball x R = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hR)
    rw [hemp] at hsub
    rw [Set.subset_empty_iff.mp hsub]
    exact Set.finite_empty

/-- Finite geometric series upper bound: for `0 ≤ q < 1`, `∑ m < n, q ^ m ≤ 1 / (1 - q)`. -/
private theorem geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, q ^ m ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1q]
  have hmul : (∑ m ∈ Finset.range n, q ^ m) * (q - 1) = q ^ n - 1 := geom_sum_mul q n
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  linarith only [hmul, hqn]

/-- Turning a finite `(r / 2)`-cover in `Z` of `Metric.ball w.1 R ∩ W` into an `openCoveringNumber`
bound inside the subspace `W`. -/
private theorem openCoveringNumber_ball_sub_le_of_finset_half_cover {Z : Type*}
    [PseudoMetricSpace Z] {W : Set Z} {w : W} {r R B : ℝ} (C : Finset Z)
    (hcov : Metric.ball w.1 R ∩ W ⊆ ⋃ y ∈ C, Metric.ball y (r / 2))
    (hcard : (C.card : ℝ) ≤ B) :
    (openCoveringNumber r (Metric.ball w R) : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  have himg : Subtype.val '' Metric.ball w R ⊆ Metric.ball w.1 R ∩ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, x.2⟩
  have h1 : openCoveringNumber r (Metric.ball w R) ≤ (C.card : ℕ∞) := by
    calc openCoveringNumber r (Metric.ball w R)
        ≤ openCoveringNumber (r / 2) (Subtype.val '' Metric.ball w R) :=
          openCoveringNumber_le_half_of_isometry (f := Subtype.val)
            (Isometry.of_dist_eq fun _ _ ↦ rfl)
      _ ≤ openCoveringNumber (r / 2) (Metric.ball w.1 R ∩ W) := openCoveringNumber_mono_set himg
      _ ≤ (C.card : ℕ∞) := openCoveringNumber_le_card (by simpa using hcov)
  calc (openCoveringNumber r (Metric.ball w R) : ℝ≥0∞)
      ≤ ((C.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono h1
    _ = ENNReal.ofReal (C.card : ℝ) := by simp [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hcard

/-- Lower-bounding `assouadDim W` from a sequence of separated finite subsets `F_k ⊆ W` of
growing depth `N_k ≥ k + 1`. -/
private theorem le_assouadDim_of_seq_finsets {Z : Type*} [PseudoMetricSpace Z] {W : Set Z}
    {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ : 0 < γ)
    (hseq : ∀ k : ℕ, ∃ (N : ℕ) (R : ℝ) (x : Z) (F : Finset Z),
      k + 1 ≤ N ∧ 0 < R ∧ (F : Set Z) ⊆ W ∧ (F : Set Z) ⊆ Metric.ball x R ∧
      ((F : Set Z).Pairwise fun u v ↦ R / (M : ℝ) ^ N ≤ dist u v) ∧
      (1 / 4 : ℝ) * (M : ℝ) ^ (γ * (N : ℝ)) ≤ (F.card : ℝ)) :
    ENNReal.ofReal γ ≤ assouadDim W := by
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_gt1]
  refine le_assouadDim_of_forall_bound fun t C hC hbound ↦ ?_
  have hγt : γ ≤ (t : ℝ) := by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := γ - (t : ℝ)
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hbase_gt1 : 1 < (M : ℝ) ^ δ := Real.one_lt_rpow hM_gt1 hδ
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * C * (4 : ℝ) ^ (t : ℝ)) hbase_gt1
    obtain ⟨N, R, x, F, hNk, hR, hFW, hFball, hFsep, hFcard⟩ := hseq k
    have hF_ne : F.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.card_empty, Nat.cast_zero] at hFcard
      exact not_lt_of_ge hFcard (by positivity)
    obtain ⟨w₀, hw₀F⟩ := hF_ne
    let w₀W : W := ⟨w₀, hFW hw₀F⟩
    let FW : Set W := { u : W | u.1 ∈ F }
    have hFW_sub : FW ⊆ Metric.ball w₀W (2 * R) := by
      intro u hu
      change dist u.1 w₀ < 2 * R
      have h1 : dist u.1 x < R := hFball hu
      have h2 : dist w₀ x < R := hFball hw₀F
      have htri := dist_triangle u.1 x w₀
      rw [dist_comm x w₀] at htri
      linarith only [htri, h1, h2]
    have hFW_sep : FW.Pairwise fun u v ↦ R / (M : ℝ) ^ N ≤ dist u v := fun u hu v hv huv ↦
      hFsep hu hv (fun h ↦ huv (Subtype.ext h))
    have hFW_encard : FW.encard = (F.card : ℕ∞) := by
      have himg : Subtype.val '' FW = (F : Set Z) := by
        ext y
        simp only [Set.mem_image, FW, Set.mem_ofPred_eq, Finset.mem_coe]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hy ↦ ⟨⟨y, hFW hy⟩, hy, rfl⟩⟩
      rw [← Subtype.val_injective.encard_image FW, himg, Set.encard_coe_eq_coe_finsetCard]
    have hcov_ge : (F.card : ℕ∞) ≤
        openCoveringNumber (R / (M : ℝ) ^ N / 2) (Metric.ball w₀W (2 * R)) := by
      rw [← hFW_encard]
      exact encard_le_openCoveringNumber_half_of_pairwise hFW_sub hFW_sep
    have hrad_lt : R / (M : ℝ) ^ N / 2 < 2 * R := by
      have hMN_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ N := one_le_pow₀ hM_gt1.le
      have hdiv : R / (M : ℝ) ^ N ≤ R := div_le_self hR.le hMN_ge1
      linarith only [hdiv, hR]
    have hb := hbound w₀W (R / (M : ℝ) ^ N / 2) (2 * R) (by positivity) hrad_lt
    have hratio : (2 * R) / (R / (M : ℝ) ^ N / 2) = 4 * (M : ℝ) ^ N := by
      field_simp [hR.ne', (pow_pos hM_pos N).ne']
      norm_num
    rw [hratio] at hb
    have hF_enn : ENNReal.ofReal (F.card : ℝ) ≤ ENNReal.ofReal (C * (4 * (M : ℝ) ^ N) ^ (t : ℝ)) :=
      calc ENNReal.ofReal (F.card : ℝ) = ((F.card : ℕ∞) : ℝ≥0∞) := by simp [ENNReal.ofReal_natCast]
        _ ≤ (openCoveringNumber (R / (M : ℝ) ^ N / 2) (Metric.ball w₀W (2 * R)) : ℝ≥0∞) :=
            ENat.toENNReal_mono hcov_ge
        _ ≤ ENNReal.ofReal (C * (4 * (M : ℝ) ^ N) ^ (t : ℝ)) := hb
    have hF_real : (F.card : ℝ) ≤ C * (4 : ℝ) ^ (t : ℝ) * (M : ℝ) ^ ((t : ℝ) * (N : ℝ)) := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hF_enn
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hM_pos.le N), ← Real.rpow_natCast,
        ← Real.rpow_mul hM_pos.le, mul_comm (N : ℝ) (t : ℝ), ← mul_assoc] at h1
      exact h1
    have hcomb : (M : ℝ) ^ (γ * (N : ℝ)) ≤
        4 * C * (4 : ℝ) ^ (t : ℝ) * (M : ℝ) ^ ((t : ℝ) * (N : ℝ)) := by
      linarith only [hFcard, hF_real]
    have hsplit : (M : ℝ) ^ (γ * (N : ℝ)) =
        (M : ℝ) ^ (δ * (N : ℝ)) * (M : ℝ) ^ ((t : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_add hM_pos]; congr 1; dsimp only [δ]; ring
    rw [hsplit] at hcomb
    have hle_const : (M : ℝ) ^ (δ * (N : ℝ)) ≤ 4 * C * (4 : ℝ) ^ (t : ℝ) :=
      le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hM_pos _)
    have hpow_le : ((M : ℝ) ^ δ) ^ k ≤ (M : ℝ) ^ (δ * (N : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hM_gt1.le
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k ≤ N)) hδ.le)
    linarith only [hk, hpow_le, hle_const]
  rw [ENNReal.ofReal_eq_coe_nnreal hγ.le]
  exact_mod_cast hγt

/-- Extract an Assouad witness `(t, C_t)` for `Z` with `b ≤ (t : ℝ) * (b / s) ≤ u` whenever
`assouadDim Z = s` and `0 < b < min s u`. -/
private theorem exists_upper_witness {Z : Type*} [PseudoMetricSpace Z] {b s : ℝ} (hb : 0 < b)
    (hs : 0 < s) (hZs : assouadDim Z = ENNReal.ofReal s) {u : ℝ≥0}
    (hu : ENNReal.ofReal b < (u : ℝ≥0∞)) :
    ∃ (t : ℝ≥0) (C_t : ℝ), 0 < C_t ∧ b ≤ (t : ℝ) * (b / s) ∧ (t : ℝ) * (b / s) ≤ (u : ℝ) ∧
      ∀ (z : Z) (r R : ℝ), 0 < r → r < R →
        (openCoveringNumber r (Metric.ball z R) : ℝ≥0∞) ≤
          ENNReal.ofReal (C_t * (R / r) ^ (t : ℝ)) := by
  have hθ0 : 0 < b / s := div_pos hb hs
  have hb_lt_u : b < (u : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hb.le] at hu; exact_mod_cast hu
  have hs_lt : assouadDim Z < ENNReal.ofReal ((u : ℝ) / (b / s)) := by
    rw [hZs]
    refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (lt_trans hb hb_lt_u) hθ0)).mpr ?_
    rw [lt_div_iff₀ hθ0]
    have : s * (b / s) = b := by field_simp [hs.ne']
    linarith only [this, hb_lt_u]
  obtain ⟨t, ht_lt, C_t, hCt, hZbound⟩ := assouadDim_lt_iff.mp hs_lt
  have hs_le_t : s ≤ (t : ℝ) := by
    have hle : assouadDim Z ≤ (t : ℝ≥0∞) := assouadDim_le_of_bound hCt hZbound
    rw [hZs, ENNReal.ofReal_eq_coe_nnreal hs.le] at hle; exact_mod_cast hle
  have he_ge_b : b ≤ (t : ℝ) * (b / s) := by
    have h1 : s * (b / s) ≤ (t : ℝ) * (b / s) := mul_le_mul_of_nonneg_right hs_le_t hθ0.le
    have h2 : s * (b / s) = b := by field_simp [hs.ne']
    linarith only [h1, h2]
  have he_le_u : (t : ℝ) * (b / s) ≤ (u : ℝ) := by
    have ht_real : (t : ℝ) < (u : ℝ) / (b / s) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (div_nonneg u.coe_nonneg hθ0.le)] at ht_lt
      exact_mod_cast ht_lt
    exact ((lt_div_iff₀ hθ0).mp ht_real).le
  exact ⟨t, C_t, hCt, he_ge_b, he_le_u, hZbound⟩

/-! ### Approximate Intermediate-Value Property (Case 2 and Case 1) -/

/-- Case 2 of the approximate IVP: there exists a ball `B(p₀, r₀)` with `dim_A(B(p₀, r₀)) > α`. -/
private theorem assouad_approx_ivp_case2 {Z : Type*} [PseudoMetricSpace Z]
    (hZ : IsDoublingSpace Z) {lam2 q : ℕ} (hlam2_ge : 2 ≤ lam2)
    (hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞)) (hq : 5 ≤ q)
    {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hbs : b < s) (hZs : assouadDim Z = ENNReal.ofReal s)
    (hscale :
      2 * ((Nat.log 2 (lam2 ^ (q + 1)) + 1 : ℕ) : ℝ) ≤
        (((2 ^ q : ℕ) : ℝ)) ^ (((s - (s * (a / b) + s) / 2) / 2)))
    (p₀ : Z) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball₀ : ENNReal.ofReal ((((s * (a / b) + s) / 2) + s) / 2) <
      assouadDim (Metric.ball p₀ r₀ : Set Z)) :
    ∃ W : Set Z, ENNReal.ofReal a ≤ assouadDim W ∧ assouadDim W ≤ ENNReal.ofReal b := by
  classical
  set M : ℕ := 2 ^ q
  set θ : ℝ := b / s
  set β : ℝ := (s * (a / b) + s) / 2
  set α : ℝ := (β + s) / 2
  have hs_pos : 0 < s := by linarith
  have hb_pos : 0 < b := by linarith
  have hθ0 : 0 < θ := div_pos hb_pos hs_pos
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_gt1]
  have hβθ_gt_a : a < β * θ := by
    dsimp only [β, θ]
    have h1 : s * (a / b) < s := (mul_lt_iff_lt_one_right hs_pos).mpr ((div_lt_one hb_pos).mpr hab)
    have h2 : s * (a / b) * (b / s) = a := by field_simp [hb_pos.ne', hs_pos.ne']
    have h3 : s * (b / s) = b := by field_simp [hs_pos.ne']
    nlinarith only [h1, h2, h3, hab, hθ0]
  have hβθ_pos : 0 < β * θ := lt_trans ha hβθ_gt_a
  -- Shrinking lemma: if `dim_A(B(p, r)) > α`, then for any `ε > 0` there is `q ∈ B(p, r)`
  -- with `dim_A(B(q, ε)) > α`.
  have hshrink : ∀ (p : Z) (r ε : ℝ), 0 < ε →
      ENNReal.ofReal α < assouadDim (Metric.ball p r : Set Z) →
      ∃ q' ∈ Metric.ball p r, ENNReal.ofReal α < assouadDim (Metric.ball q' ε : Set Z) := by
    intro p r ε hε hrich
    obtain ⟨N_set, hN⟩ := exists_isEpsNet hε (Metric.ball p r)
    have hN_fin : N_set.Finite :=
      finite_of_isDoublingSpace_separated hZ hε hN.subset hN.pairwise
    let N_fin : Finset Z := hN_fin.toFinset
    have hsub : Metric.ball p r ⊆ ⋃ q' ∈ N_fin, Metric.ball q' ε := by
      intro x hx
      obtain ⟨q', hq'N, hxq'⟩ := Set.mem_iUnion₂.mp (hN.cover hx)
      exact Set.mem_iUnion₂.mpr ⟨q', hN_fin.mem_toFinset.mpr hq'N, hxq'⟩
    have hsup_gt : ENNReal.ofReal α < N_fin.sup (fun q' ↦ assouadDim (Metric.ball q' ε : Set Z)) :=
      lt_of_lt_of_le hrich ((assouadDim_mono_set hsub).trans_eq (assouadDim_biUnion_finset _ _))
    by_contra hall
    push Not at hall
    have hle : N_fin.sup (fun q' ↦ assouadDim (Metric.ball q' ε : Set Z)) ≤ ENNReal.ofReal α :=
      Finset.sup_le fun q' hq' ↦ hall q' (hN.subset (hN_fin.mem_toFinset.mp hq'))
    exact not_lt_of_ge hle hsup_gt
  -- Pick `N_min ≥ 1` so `(1/2) M^((β θ) N_min) ≥ 2`.
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (4 : ℝ) (Real.one_lt_rpow hM_gt1 hβθ_pos)
  set N_min : ℕ := max 1 N₀
  have hcard_ge2 : ∀ N : ℕ, N_min ≤ N → 2 ≤ (1 / 2 : ℝ) * (M : ℝ) ^ ((β * θ) * (N : ℝ)) := by
    intro N hN
    have h1 : (4 : ℝ) < (M : ℝ) ^ ((β * θ) * (N : ℝ)) := by
      calc (4 : ℝ) < ((M : ℝ) ^ (β * θ)) ^ N₀ := hN₀
        _ = (M : ℝ) ^ ((β * θ) * (N₀ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
        _ ≤ (M : ℝ) ^ ((β * θ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hM_gt1.le
              (mul_le_mul_of_nonneg_left (by exact_mod_cast le_trans (le_max_right 1 N₀) hN)
                hβθ_pos.le)
    linarith only [h1]
  -- Single-step extractor from `(k, p, r)`.
  let N_of : ℕ → ℕ := fun k ↦ max (k + 1) N_min
  have hstep_ex : ∀ (k : ℕ) (pr : Z × ℝ),
      ∃ data : (Z × ℝ) × (ℝ × Z × Finset Z),
        0 < pr.2 → ENNReal.ofReal α < assouadDim (Metric.ball pr.1 pr.2 : Set Z) →
        let p' := data.1.1; let r' := data.1.2
        let Rk := data.2.1; let xk := data.2.2.1; let Fk := data.2.2.2
        0 < r' ∧ r' ≤ pr.2 / 100 ∧ r' ≤ (Rk / (M : ℝ) ^ (N_of k)) / 100 ∧
        p' ∈ Metric.ball pr.1 pr.2 ∧
        ENNReal.ofReal α < assouadDim (Metric.ball p' r' : Set Z) ∧
        0 < Rk ∧ (Fk : Set Z) ⊆ Metric.ball pr.1 pr.2 ∧ (Fk : Set Z) ⊆ Metric.ball xk Rk ∧
        ((Fk : Set Z).Pairwise fun u v ↦ Rk / (M : ℝ) ^ (N_of k) ≤ dist u v) ∧
        (1 / 2 : ℝ) * (M : ℝ) ^ ((β * θ) * (N_of k : ℝ)) ≤ (Fk.card : ℝ) ∧
        ∀ (t : ℝ≥0) (C_t : ℝ), 0 < C_t →
          (∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
            (openCoveringNumber r1 (Metric.ball z R1) : ℝ≥0∞) ≤
              ENNReal.ofReal (C_t * (R1 / r1) ^ (t : ℝ))) →
          ∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
            ∃ C : Finset Z, (C : Set Z) ⊆ Fk ∧
              Metric.ball z R1 ∩ (Fk : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r1 ∧
              (C.card : ℝ) ≤
                ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
                  ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ)) * (R1 / r1) ^ ((t : ℝ) * θ) := by
    intro k pr
    by_cases hok : 0 < pr.2 ∧ ENNReal.ofReal α < assouadDim (Metric.ball pr.1 pr.2 : Set Z)
    · have hNk : 1 ≤ N_of k := le_trans (by omega : 1 ≤ k + 1) (le_max_left _ _)
      obtain ⟨xk, Rk, Fk, hRk, hFk_ball_p, hFk_ball_x, hFk_sep, hFk_card, hFk_cov⟩ :=
        exists_uniform_pruned_finset hlam2_ge hlam2 hq ha hab hbs hscale hok.2 hNk
      set r' : ℝ := min (pr.2 / 100) ((Rk / (M : ℝ) ^ (N_of k)) / 100)
      have hr'_pos : 0 < r' := lt_min (by linarith only [hok.1]) (by positivity)
      obtain ⟨p', hp'_mem, hp'_rich⟩ := hshrink pr.1 pr.2 r' hr'_pos hok.2
      exact ⟨((p', r'), (Rk, xk, Fk)), fun _ _ ↦
        ⟨hr'_pos, min_le_left _ _, min_le_right _ _, hp'_mem, hp'_rich, hRk, hFk_ball_p,
          hFk_ball_x, hFk_sep, hFk_card, hFk_cov⟩⟩
    · exact ⟨((pr.1, 1), (1, pr.1, ∅)), fun h1 h2 ↦ absurd ⟨h1, h2⟩ hok⟩
  choose stepFn hstepFn using hstep_ex
  let prSeq : ℕ → Z × ℝ := Nat.rec (p₀, r₀) fun k prev ↦ (stepFn k prev).1
  have hpr_ok : ∀ k : ℕ, 0 < (prSeq k).2 ∧
      ENNReal.ofReal α < assouadDim (Metric.ball (prSeq k).1 (prSeq k).2 : Set Z) := by
    intro k
    induction k with
    | zero => exact ⟨hr₀, hball₀⟩
    | succ k ih =>
      have hs := hstepFn k (prSeq k) ih.1 ih.2
      exact ⟨hs.1, hs.2.2.2.2.1⟩
  let p_seq : ℕ → Z := fun k ↦ (prSeq k).1
  let r_seq : ℕ → ℝ := fun k ↦ (prSeq k).2
  let R_seq : ℕ → ℝ := fun k ↦ (stepFn k (prSeq k)).2.1
  let x_seq : ℕ → Z := fun k ↦ (stepFn k (prSeq k)).2.2.1
  let F_seq : ℕ → Finset Z := fun k ↦ (stepFn k (prSeq k)).2.2.2
  let F'_seq : ℕ → Finset Z := fun k ↦
    (F_seq k).filter (fun x ↦ 20 * r_seq (k + 1) ≤ dist (p_seq (k + 1)) x)
  have hstep : ∀ k : ℕ,
      0 < r_seq (k + 1) ∧ r_seq (k + 1) ≤ r_seq k / 100 ∧
      r_seq (k + 1) ≤ (R_seq k / (M : ℝ) ^ (N_of k)) / 100 ∧
      p_seq (k + 1) ∈ Metric.ball (p_seq k) (r_seq k) ∧
      0 < R_seq k ∧ (F_seq k : Set Z) ⊆ Metric.ball (p_seq k) (r_seq k) ∧
      (F_seq k : Set Z) ⊆ Metric.ball (x_seq k) (R_seq k) ∧
      ((F_seq k : Set Z).Pairwise fun u v ↦ R_seq k / (M : ℝ) ^ (N_of k) ≤ dist u v) ∧
      (1 / 2 : ℝ) * (M : ℝ) ^ ((β * θ) * (N_of k : ℝ)) ≤ ((F_seq k).card : ℝ) ∧
      ∀ (t : ℝ≥0) (C_t : ℝ), 0 < C_t →
        (∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
          (openCoveringNumber r1 (Metric.ball z R1) : ℝ≥0∞) ≤
            ENNReal.ofReal (C_t * (R1 / r1) ^ (t : ℝ))) →
        ∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
          ∃ C : Finset Z, (C : Set Z) ⊆ F_seq k ∧
            Metric.ball z R1 ∩ (F_seq k : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r1 ∧
            (C.card : ℝ) ≤
              ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
                ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ)) * (R1 / r1) ^ ((t : ℝ) * θ) := by
    intro k
    have hs := hstepFn k (prSeq k) (hpr_ok k).1 (hpr_ok k).2
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2⟩
  -- Geometric decay of `r_seq` and nested ball containment of tails.
  have hr_decay : ∀ a j, a ≤ j → r_seq j ≤ r_seq a / (100 : ℝ) ^ (j - a) := by
    intro a j haj
    induction j, haj using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      have h1 := (hstep j).2.1
      have hsub : j + 1 - a = (j - a) + 1 := by omega
      rw [hsub, pow_succ, ← div_div]
      exact h1.trans (div_le_div_of_nonneg_right ih (by norm_num))
  have hp_close : ∀ a j, a ≤ j → dist (p_seq j) (p_seq a) + 2 * r_seq j ≤ 2 * r_seq a := by
    intro a j haj
    induction j, haj using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      have h1 : dist (p_seq (j + 1)) (p_seq j) < r_seq j := (hstep j).2.2.2.1
      have h2 : r_seq (j + 1) ≤ r_seq j / 100 := (hstep j).2.1
      have htri := dist_triangle (p_seq (j + 1)) (p_seq j) (p_seq a)
      linarith only [htri, h1, h2, ih, (hpr_ok j).1]
  have htail_ball : ∀ a j, a ≤ j → ∀ x ∈ F'_seq j, dist x (p_seq a) < 2 * r_seq a := by
    intro a j haj x hx
    have hxF : x ∈ F_seq j := (Finset.mem_filter.mp hx).1
    have h1 : dist x (p_seq j) < r_seq j := (hstep j).2.2.2.2.2.1 hxF
    have h2 := hp_close a j haj
    have htri := dist_triangle x (p_seq j) (p_seq a)
    linarith only [htri, h1, h2, (hpr_ok j).1]
  have hsep_levels : ∀ k j, k < j → ∀ x ∈ F'_seq k, ∀ y ∈ F'_seq j,
      18 * r_seq (k + 1) < dist x y := by
    intro k j hkj x hx y hy
    have h1 : 20 * r_seq (k + 1) ≤ dist (p_seq (k + 1)) x := (Finset.mem_filter.mp hx).2
    have h2 : dist y (p_seq (k + 1)) < 2 * r_seq (k + 1) := htail_ball (k + 1) j hkj y hy
    have htri := dist_triangle (p_seq (k + 1)) y x
    rw [dist_comm (p_seq (k + 1)) y, dist_comm y x] at htri
    linarith only [h1, h2, htri]
  -- At most one point is removed from `F_seq k` to form `F'_seq k`.
  have hF'_card : ∀ k : ℕ, (1 / 4 : ℝ) * (M : ℝ) ^ ((β * θ) * (N_of k : ℝ)) ≤
      ((F'_seq k).card : ℝ) := by
    intro k
    let rem := (F_seq k).filter (fun x ↦ ¬ (20 * r_seq (k + 1) ≤ dist (p_seq (k + 1)) x))
    have hrem_le1 : rem.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      by_contra hne
      have huF : u ∈ F_seq k := (Finset.mem_filter.mp hu).1
      have hvF : v ∈ F_seq k := (Finset.mem_filter.mp hv).1
      have hu_lt : dist (p_seq (k + 1)) u < 20 * r_seq (k + 1) :=
        not_le.mp (Finset.mem_filter.mp hu).2
      have hv_lt : dist (p_seq (k + 1)) v < 20 * r_seq (k + 1) :=
        not_le.mp (Finset.mem_filter.mp hv).2
      have hsep := (hstep k).2.2.2.2.2.2.2.1 huF hvF hne
      have hr_le := (hstep k).2.2.1
      have htri := dist_triangle u (p_seq (k + 1)) v
      rw [dist_comm u (p_seq (k + 1))] at htri
      have hd_pos : 0 < R_seq k / (M : ℝ) ^ (N_of k) := div_pos (hstep k).2.2.2.2.1 (by positivity)
      linarith only [htri, hu_lt, hv_lt, hsep, hr_le, hd_pos]
    have hsum : (F'_seq k).card + rem.card = (F_seq k).card :=
      Finset.card_filter_add_card_filter_not _
    have hF_ge := (hstep k).2.2.2.2.2.2.2.2.1
    have hF_ge2 : (2 : ℝ) ≤ ((F_seq k).card : ℝ) :=
      (hcard_ge2 (N_of k) (le_max_right _ _)).trans hF_ge
    have hrem_r : (rem.card : ℝ) ≤ 1 := by exact_mod_cast hrem_le1
    have hsum_r : ((F'_seq k).card : ℝ) + (rem.card : ℝ) = ((F_seq k).card : ℝ) := by
      exact_mod_cast hsum
    linarith only [hF_ge, hF_ge2, hrem_r, hsum_r]
  let W : Set Z := ⋃ k : ℕ, (F'_seq k : Set Z)
  refine ⟨W, ?_, ?_⟩
  · -- Lower bound `a ≤ assouadDim W`.
    have hge : ENNReal.ofReal (β * θ) ≤ assouadDim W := by
      refine le_assouadDim_of_seq_finsets hM_ge2 hβθ_pos fun k ↦ ?_
      refine ⟨N_of k, R_seq k, x_seq k, F'_seq k, le_max_left _ _, (hstep k).2.2.2.2.1,
        Set.subset_iUnion (fun j ↦ (F'_seq j : Set Z)) k,
        (Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans (hstep k).2.2.2.2.2.2.1,
        (hstep k).2.2.2.2.2.2.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
        hF'_card k⟩
    exact (ENNReal.ofReal_le_ofReal hβθ_gt_a.le).trans hge
  · -- Upper bound `assouadDim W ≤ b`.
    refine ennreal_le_of_forall_nnreal_gt fun u hu ↦ ?_
    obtain ⟨t, C_t, hCt, he_ge_b, he_le_u, hZbound⟩ :=
      exists_upper_witness hb_pos hs_pos hZs hu
    set e : ℝ := (t : ℝ) * θ
    set C_u : ℝ := ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
      ((4 * (M : ℝ) ^ 2) ^ e)
    have hCu_pos : 0 < C_u := by
      have hlam_pos : (0 : ℝ) < ((lam2 ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_pos (by omega : 0 < lam2)
      have hmax_pos : 0 < max 1 C_t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    set q_geom : ℝ := (100 : ℝ) ^ (-b)
    have hq_nn : 0 ≤ q_geom := Real.rpow_nonneg (by norm_num) _
    have hq_lt1 : q_geom < 1 := by
      dsimp only [q_geom]
      rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
      exact Or.inr (Real.one_lt_rpow (by norm_num) hb_pos)
    set C_tot : ℝ := C_u * (2 : ℝ) ^ e + 1 + C_u * (8 : ℝ) ^ e * (1 / (1 - q_geom))
    have hCtot_pos : 0 < C_tot := by
      have h1q : 0 < 1 - q_geom := sub_pos.mpr hq_lt1
      positivity
    refine assouadDim_le_of_bound (s := u) (C := C_tot) hCtot_pos fun w r R hr hR ↦ ?_
    have hRr_gt1 : 1 < R / r := (one_lt_div hr).mpr hR
    have hRr_pow_le : (R / r) ^ e ≤ (R / r) ^ (u : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hRr_gt1.le he_le_u
    have hRr_pow_ge1 : 1 ≤ (R / r) ^ e :=
      Real.one_le_rpow hRr_gt1.le (by linarith only [hb_pos, he_ge_b])
    -- Find smallest index `k₀` where `B(w.1, R)` hits `F'_seq k₀`.
    have hex_hit : ∃ k : ℕ, (Metric.ball w.1 R ∩ (F'_seq k : Set Z)).Nonempty := by
      obtain ⟨kw, hkw⟩ := Set.mem_iUnion.mp w.2
      exact ⟨kw, w.1, Metric.mem_ball_self (lt_trans hr hR), hkw⟩
    let k₀ := Nat.find hex_hit
    have hk₀_hit : (Metric.ball w.1 R ∩ (F'_seq k₀ : Set Z)).Nonempty := Nat.find_spec hex_hit
    have hk₀_min : ∀ j < k₀, ¬ (Metric.ball w.1 R ∩ (F'_seq j : Set Z)).Nonempty :=
      fun j hj ↦ Nat.find_min hex_hit hj
    -- Cover `j = k₀` at radius `r / 2`.
    obtain ⟨C₀, _, hC₀_cov, hC₀_card⟩ :=
      (hstep k₀).2.2.2.2.2.2.2.2.2 t C_t hCt hZbound w.1 (r / 2) R (by positivity) (by linarith)
    have hC₀_le : (C₀.card : ℝ) ≤ C_u * (2 : ℝ) ^ e * (R / r) ^ e := by
      have hrat : R / (r / 2) = 2 * (R / r) := by field_simp [hr.ne']
      rw [hrat, Real.mul_rpow (by norm_num) (div_nonneg (lt_trans hr hR).le hr.le)] at hC₀_card
      calc (C₀.card : ℝ) ≤ C_u * ((2 : ℝ) ^ e * (R / r) ^ e) := hC₀_card
        _ = C_u * (2 : ℝ) ^ e * (R / r) ^ e := by ring
    by_cases hother : ∃ j > k₀, (Metric.ball w.1 R ∩ (F'_seq j : Set Z)).Nonempty
    · obtain ⟨j₁, hj₁_gt, y₁, hy₁_ball, hy₁F⟩ := hother
      obtain ⟨x₀, hx₀_ball, hx₀F⟩ := hk₀_hit
      have hsep := hsep_levels k₀ j₁ hj₁_gt x₀ hx₀F y₁ hy₁F
      have htri := dist_triangle x₀ w.1 y₁
      rw [dist_comm w.1 y₁] at htri
      have hR_gt : 9 * r_seq (k₀ + 1) < R := by
        linarith only [hsep, htri, Metric.mem_ball.mp hx₀_ball, Metric.mem_ball.mp hy₁_ball]
      -- Find smallest `j_tail ≥ k₀ + 1` with `8 * r_seq j_tail ≤ r`.
      have htail_ex : ∃ m : ℕ, 8 * r_seq (k₀ + 1 + m) ≤ r := by
        obtain ⟨m, hm⟩ :=
          pow_unbounded_of_one_lt (8 * r_seq (k₀ + 1) / r) (by norm_num : (1 : ℝ) < 100)
        refine ⟨m, ?_⟩
        have hdec := hr_decay (k₀ + 1) (k₀ + 1 + m) (Nat.le_add_right _ _)
        rw [Nat.add_sub_cancel_left] at hdec
        have h1 : 8 * r_seq (k₀ + 1) < (100 : ℝ) ^ m * r := (div_lt_iff₀ hr).mp hm
        have h2 : 8 * (r_seq (k₀ + 1) / (100 : ℝ) ^ m) < r := by
          rw [mul_div_assoc', div_lt_iff₀ (pow_pos (by norm_num) m)]
          linarith only [h1]
        linarith only [hdec, h2]
      let m_tail := Nat.find htail_ex
      set j_tail : ℕ := k₀ + 1 + m_tail
      have hj_tail_sat : 8 * r_seq j_tail ≤ r := Nat.find_spec htail_ex
      have hmid_gt : ∀ m < m_tail, r < 8 * r_seq (k₀ + 1 + m) :=
        fun m hm ↦ not_le.mp (Nat.find_min htail_ex hm)
      -- Cover each middle level `k₀ + 1 + m` (`m < m_tail`).
      have hmid_cov : ∀ m : ℕ, ∃ Cm : Finset Z,
          m < m_tail →
          (F'_seq (k₀ + 1 + m) : Set Z) ⊆ ⋃ y ∈ Cm, Metric.ball y (r / 2) ∧
          (Cm.card : ℝ) ≤ C_u * (8 : ℝ) ^ e * (R / r) ^ e * q_geom ^ m := by
        intro m
        by_cases hm : m < m_tail
        · set j := k₀ + 1 + m
          have hrj_gt : r / 2 < 4 * r_seq j := by linarith only [hmid_gt m hm]
          obtain ⟨Cm, _, hCm_cov, hCm_card⟩ :=
            (hstep j).2.2.2.2.2.2.2.2.2 t C_t hCt hZbound (p_seq j) (r / 2) (4 * r_seq j)
              (by positivity) hrj_gt
          refine ⟨Cm, fun _ ↦ ⟨?_, ?_⟩⟩
          · intro x hx
            have hxF : x ∈ F_seq j := (Finset.mem_filter.mp hx).1
            have hxb : x ∈ Metric.ball (p_seq j) (r_seq j) := (hstep j).2.2.2.2.2.1 hxF
            have hxb4 : x ∈ Metric.ball (p_seq j) (4 * r_seq j) := by
              rw [Metric.mem_ball] at hxb ⊢
              linarith only [hxb, (hpr_ok j).1]
            exact hCm_cov ⟨hxb4, hxF⟩
          · have hrat : 4 * r_seq j / (r / 2) = 8 * (r_seq j / r) := by
              field_simp [hr.ne']; ring
            rw [hrat, Real.mul_rpow (by norm_num) (div_nonneg (hpr_ok j).1.le hr.le)] at hCm_card
            have hdec := hr_decay (k₀ + 1) j (Nat.le_add_right _ _)
            rw [Nat.add_sub_cancel_left] at hdec
            have hrj_le : r_seq j / r ≤ (R / r) * ((100 : ℝ) ^ m)⁻¹ := by
              have h1 : r_seq (k₀ + 1) ≤ R := by linarith only [hR_gt, (hpr_ok (k₀ + 1)).1]
              have h2 : r_seq j ≤ R / (100 : ℝ) ^ m :=
                hdec.trans (div_le_div_of_nonneg_right h1 (pow_nonneg (by norm_num) m))
              calc r_seq j / r ≤ (R / (100 : ℝ) ^ m) / r := div_le_div_of_nonneg_right h2 hr.le
                _ = (R / r) * ((100 : ℝ) ^ m)⁻¹ := by ring
            have hpow_le : (r_seq j / r) ^ e ≤ (R / r) ^ e * q_geom ^ m := by
              have h1 : (r_seq j / r) ^ e ≤ ((R / r) * ((100 : ℝ) ^ m)⁻¹) ^ e :=
                Real.rpow_le_rpow (div_nonneg (hpr_ok j).1.le hr.le) hrj_le
                  (by linarith only [hb_pos, he_ge_b])
              rw [Real.mul_rpow (div_nonneg (lt_trans hr hR).le hr.le) (by positivity)] at h1
              have hinv_le : (((100 : ℝ) ^ m)⁻¹) ^ e ≤ q_geom ^ m := by
                rw [Real.inv_rpow (pow_nonneg (by norm_num) m), ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
                have hqpow : q_geom ^ m = (100 : ℝ) ^ (-(b * (m : ℝ))) := by
                  dsimp only [q_geom]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  congr 1; ring
                rw [hqpow]
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith only [he_ge_b, hmnn]
              calc (r_seq j / r) ^ e ≤ (R / r) ^ e * (((100 : ℝ) ^ m)⁻¹) ^ e := h1
                _ ≤ (R / r) ^ e * q_geom ^ m :=
                    mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg (by positivity) _)
            calc (Cm.card : ℝ) ≤ C_u * ((8 : ℝ) ^ e * (r_seq j / r) ^ e) := hCm_card
              _ ≤ C_u * ((8 : ℝ) ^ e * ((R / r) ^ e * q_geom ^ m)) := by gcongr
              _ = C_u * (8 : ℝ) ^ e * (R / r) ^ e * q_geom ^ m := by ring
        · exact ⟨∅, fun h ↦ absurd h hm⟩
      choose C_mid hC_mid using hmid_cov
      let C_all : Finset Z :=
        C₀ ∪ {p_seq j_tail} ∪ (Finset.range m_tail).biUnion C_mid
      have hCall_cov : Metric.ball w.1 R ∩ W ⊆ ⋃ y ∈ C_all, Metric.ball y (r / 2) := by
        intro x ⟨hx_ball, hxW⟩
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxW
        have hj_ge : k₀ ≤ j := by
          by_contra hlt
          exact hk₀_min j (not_le.mp hlt) ⟨x, hx_ball, hxj⟩
        rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
        · obtain ⟨y, hyC, hxy⟩ :=
            Set.mem_iUnion₂.mp (hC₀_cov ⟨hx_ball, (Finset.mem_filter.mp hxj).1⟩)
          exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hyC), hxy⟩
        · by_cases hj_tail : j_tail ≤ j
          · refine Set.mem_iUnion₂.mpr
              ⟨p_seq j_tail, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_singleton_self _)), ?_⟩
            rw [Metric.mem_ball]
            have hd := htail_ball j_tail j hj_tail x hxj
            linarith only [hd, hj_tail_sat, (hpr_ok j_tail).1]
          · set m := j - (k₀ + 1)
            have hm_lt : m < m_tail := by omega
            have hj_eq : k₀ + 1 + m = j := by omega
            have hxj' : x ∈ (F'_seq (k₀ + 1 + m) : Set Z) := hj_eq.symm ▸ hxj
            obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.mp ((hC_mid m hm_lt).1 hxj')
            refine Set.mem_iUnion₂.mpr ⟨y, Finset.mem_union_right _ ?_, hxy⟩
            exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, hyC⟩
      have hCall_card : (C_all.card : ℝ) ≤ C_tot * (R / r) ^ (u : ℝ) := by
        have hnat : C_all.card ≤ C₀.card + 1 + ∑ m ∈ Finset.range m_tail, (C_mid m).card := by
          calc C_all.card
              ≤ (C₀ ∪ {p_seq j_tail}).card + ((Finset.range m_tail).biUnion C_mid).card :=
                Finset.card_union_le _ _
            _ ≤ (C₀.card + ({p_seq j_tail} : Finset Z).card) +
                  ∑ m ∈ Finset.range m_tail, (C_mid m).card :=
                Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
            _ = C₀.card + 1 + ∑ m ∈ Finset.range m_tail, (C_mid m).card := by simp
        have hsum_le : ∑ m ∈ Finset.range m_tail, ((C_mid m).card : ℝ) ≤
            C_u * (8 : ℝ) ^ e * (R / r) ^ e * (1 / (1 - q_geom)) := by
          calc ∑ m ∈ Finset.range m_tail, ((C_mid m).card : ℝ)
              ≤ ∑ m ∈ Finset.range m_tail, C_u * (8 : ℝ) ^ e * (R / r) ^ e * q_geom ^ m :=
                Finset.sum_le_sum fun m hm ↦ (hC_mid m (Finset.mem_range.mp hm)).2
            _ = C_u * (8 : ℝ) ^ e * (R / r) ^ e * ∑ m ∈ Finset.range m_tail, q_geom ^ m :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C_u * (8 : ℝ) ^ e * (R / r) ^ e * (1 / (1 - q_geom)) :=
                mul_le_mul_of_nonneg_left (geom_sum_le_inv hq_nn hq_lt1 m_tail) (by positivity)
        have hr1 : (C_all.card : ℝ) ≤
            (C₀.card : ℝ) + 1 + ∑ m ∈ Finset.range m_tail, ((C_mid m).card : ℝ) := by
          exact_mod_cast hnat
        have hr2 : (C_all.card : ℝ) ≤ C_tot * (R / r) ^ e := by
          dsimp only [C_tot]
          linarith only [hr1, hC₀_le, hsum_le, hRr_pow_ge1]
        exact hr2.trans (mul_le_mul_of_nonneg_left hRr_pow_le hCtot_pos.le)
      exact openCoveringNumber_ball_sub_le_of_finset_half_cover C_all hCall_cov hCall_card
    · -- Only `k₀` hits `Metric.ball w.1 R`.
      have hcov₀ : Metric.ball w.1 R ∩ W ⊆ ⋃ y ∈ C₀, Metric.ball y (r / 2) := by
        intro x ⟨hx_ball, hxW⟩
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxW
        have hj_eq : j = k₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hk₀_min j hlt ⟨x, hx_ball, hxj⟩
          · exact hother ⟨j, hgt, x, hx_ball, hxj⟩
        subst hj_eq
        exact hC₀_cov ⟨hx_ball, (Finset.mem_filter.mp hxj).1⟩
      have hcard₀ : (C₀.card : ℝ) ≤ C_tot * (R / r) ^ (u : ℝ) := by
        have h1 : C_u * (2 : ℝ) ^ e ≤ C_tot := by
          dsimp only [C_tot]
          have h1q : 0 < 1 - q_geom := sub_pos.mpr hq_lt1
          have hnn : 0 ≤ C_u * (8 : ℝ) ^ e * (1 / (1 - q_geom)) := by positivity
          linarith only [hnn]
        calc (C₀.card : ℝ) ≤ C_u * (2 : ℝ) ^ e * (R / r) ^ e := hC₀_le
          _ ≤ C_tot * (R / r) ^ e :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
          _ ≤ C_tot * (R / r) ^ (u : ℝ) := mul_le_mul_of_nonneg_left hRr_pow_le hCtot_pos.le
      exact openCoveringNumber_ball_sub_le_of_finset_half_cover C₀ hcov₀ hcard₀

/-- Case 1 of the approximate IVP: every open ball `B(p, r)` has `dim_A(B(p, r)) ≤ α`, so every
ball complement `(B(z_*, S))ᶜ` has `dim_A > α`. -/
private theorem assouad_approx_ivp_case1 {Z : Type*} [PseudoMetricSpace Z]
    {lam2 q : ℕ} (hlam2_ge : 2 ≤ lam2)
    (hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞)) (hq : 5 ≤ q)
    {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hbs : b < s) (hZs : assouadDim Z = ENNReal.ofReal s)
    (hscale :
      2 * ((Nat.log 2 (lam2 ^ (q + 1)) + 1 : ℕ) : ℝ) ≤
        (((2 ^ q : ℕ) : ℝ)) ^ (((s - (s * (a / b) + s) / 2) / 2)))
    (hballs : ∀ (p : Z) (r : ℝ), 0 < r →
      assouadDim (Metric.ball p r : Set Z) ≤ ENNReal.ofReal ((((s * (a / b) + s) / 2) + s) / 2)) :
    ∃ W : Set Z, ENNReal.ofReal a ≤ assouadDim W ∧ assouadDim W ≤ ENNReal.ofReal b := by
  classical
  set M : ℕ := 2 ^ q
  set θ : ℝ := b / s
  set β : ℝ := (s * (a / b) + s) / 2
  set α : ℝ := (β + s) / 2
  have hs_pos : 0 < s := by linarith
  have hb_pos : 0 < b := by linarith
  have hθ0 : 0 < θ := div_pos hb_pos hs_pos
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_gt1]
  have hβθ_gt_a : a < β * θ := by
    dsimp only [β, θ]
    have h1 : s * (a / b) < s := (mul_lt_iff_lt_one_right hs_pos).mpr ((div_lt_one hb_pos).mpr hab)
    have h2 : s * (a / b) * (b / s) = a := by field_simp [hb_pos.ne', hs_pos.ne']
    have h3 : s * (b / s) = b := by field_simp [hs_pos.ne']
    nlinarith only [h1, h2, h3, hab, hθ0]
  have hβθ_pos : 0 < β * θ := lt_trans ha hβθ_gt_a
  have hα_lt_s : α < s := by
    dsimp only [α, β]
    have h1 : s * (a / b) < s := (mul_lt_iff_lt_one_right hs_pos).mpr ((div_lt_one hb_pos).mpr hab)
    linarith only [h1]
  -- `Z` is nonempty since `dim_A(Z) = s > 0`.
  have hZ_ne : Nonempty Z := by
    by_contra hemp
    have : IsEmpty Z := not_nonempty_iff.mp hemp
    have h0 : assouadDim Z = 0 := assouadDim_eq_zero_of_finite Z
    rw [h0] at hZs
    exact absurd hZs.symm (ENNReal.ofReal_pos.mpr hs_pos).ne'
  obtain ⟨z₀⟩ := hZ_ne
  -- Every ball complement `(B(z₀, S))ᶜ` has `dim_A > α`.
  have hcompl_rich : ∀ S : ℝ, 0 < S →
      ENNReal.ofReal α < assouadDim ((Metric.ball z₀ S)ᶜ : Set Z) := by
    intro S hS
    have hunion : (Metric.ball z₀ S) ∪ (Metric.ball z₀ S)ᶜ = Set.univ := Set.union_compl_self _
    have hmax : ENNReal.ofReal s =
        max (assouadDim (Metric.ball z₀ S : Set Z))
          (assouadDim ((Metric.ball z₀ S)ᶜ : Set Z)) := by
      rw [← assouadDim_union, hunion, assouadDim_univ, hZs]
    have hlt_s : ENNReal.ofReal α < ENNReal.ofReal s :=
      (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hα_lt_s
    have hball_le : assouadDim (Metric.ball z₀ S : Set Z) ≤ ENNReal.ofReal α := hballs z₀ S hS
    by_contra hle
    push Not at hle
    have hmax_le : max (assouadDim (Metric.ball z₀ S : Set Z))
        (assouadDim ((Metric.ball z₀ S)ᶜ : Set Z)) ≤ ENNReal.ofReal α := max_le hball_le hle
    rw [← hmax] at hmax_le
    exact not_lt_of_ge hmax_le hlt_s
  -- Single-step extractor from `(k, S_k)`.
  have hstep_ex : ∀ (k : ℕ) (S : ℝ),
      ∃ data : ℝ × (ℝ × Z × Finset Z),
        1 ≤ S →
        let S' := data.1; let Rk := data.2.1; let xk := data.2.2.1; let Fk := data.2.2.2
        100 * S ≤ S' ∧ (∀ y ∈ Fk, dist z₀ y < S') ∧
        0 < Rk ∧ (Fk : Set Z) ⊆ (Metric.ball z₀ (100 * S))ᶜ ∧ (Fk : Set Z) ⊆ Metric.ball xk Rk ∧
        ((Fk : Set Z).Pairwise fun u v ↦ Rk / (M : ℝ) ^ (k + 1) ≤ dist u v) ∧
        (1 / 2 : ℝ) * (M : ℝ) ^ ((β * θ) * ((k + 1 : ℕ) : ℝ)) ≤ (Fk.card : ℝ) ∧
        ∀ (t : ℝ≥0) (C_t : ℝ), 0 < C_t →
          (∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
            (openCoveringNumber r1 (Metric.ball z R1) : ℝ≥0∞) ≤
              ENNReal.ofReal (C_t * (R1 / r1) ^ (t : ℝ))) →
          ∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
            ∃ C : Finset Z, (C : Set Z) ⊆ Fk ∧
              Metric.ball z R1 ∩ (Fk : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r1 ∧
              (C.card : ℝ) ≤
                ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
                  ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ)) * (R1 / r1) ^ ((t : ℝ) * θ) := by
    intro k S
    by_cases hS : 1 ≤ S
    · obtain ⟨xk, Rk, Fk, hRk, hFk_out, hFk_ball, hFk_sep, hFk_card, hFk_cov⟩ :=
        exists_uniform_pruned_finset hlam2_ge hlam2 hq ha hab hbs hscale
          (hcompl_rich (100 * S) (by linarith only [hS])) (Nat.succ_pos k)
      have hFk_ne : Fk.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [h0, Finset.card_empty, Nat.cast_zero] at hFk_card
        exact not_lt_of_ge hFk_card (by positivity)
      set S' : ℝ := max (100 * S) (Fk.sup' hFk_ne (fun y ↦ dist z₀ y) + 1)
      refine ⟨(S', (Rk, xk, Fk)), fun _ ↦ ⟨le_max_left _ _, fun y hy ↦ ?_, hRk, hFk_out, hFk_ball,
        hFk_sep, hFk_card, hFk_cov⟩⟩
      have hle : dist z₀ y ≤ Fk.sup' hFk_ne (fun y ↦ dist z₀ y) := Finset.le_sup' _ hy
      have hmax : Fk.sup' hFk_ne (fun y ↦ dist z₀ y) + 1 ≤ S' := le_max_right _ _
      linarith only [hle, hmax]
    · exact ⟨(100, (1, z₀, ∅)), fun h ↦ absurd h hS⟩
  choose stepFn hstepFn using hstep_ex
  let S_seq : ℕ → ℝ := Nat.rec 1 fun k prev ↦ (stepFn k prev).1
  have hS_ge1 : ∀ k : ℕ, (100 : ℝ) ^ k ≤ S_seq k := by
    intro k
    induction k with
    | zero => simp [S_seq]
    | succ k ih =>
      have hge1 : 1 ≤ S_seq k := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans ih
      have h1 := (hstepFn k (S_seq k) hge1).1
      change 100 * S_seq k ≤ S_seq (k + 1) at h1
      rw [pow_succ']
      linarith only [h1, ih]
  let R_seq : ℕ → ℝ := fun k ↦ (stepFn k (S_seq k)).2.1
  let x_seq : ℕ → Z := fun k ↦ (stepFn k (S_seq k)).2.2.1
  let F_seq : ℕ → Finset Z := fun k ↦ (stepFn k (S_seq k)).2.2.2
  have hstep : ∀ k : ℕ,
      100 * S_seq k ≤ S_seq (k + 1) ∧ (∀ y ∈ F_seq k, dist z₀ y < S_seq (k + 1)) ∧
      0 < R_seq k ∧ (F_seq k : Set Z) ⊆ (Metric.ball z₀ (100 * S_seq k))ᶜ ∧
      (F_seq k : Set Z) ⊆ Metric.ball (x_seq k) (R_seq k) ∧
      ((F_seq k : Set Z).Pairwise fun u v ↦ R_seq k / (M : ℝ) ^ (k + 1) ≤ dist u v) ∧
      (1 / 2 : ℝ) * (M : ℝ) ^ ((β * θ) * ((k + 1 : ℕ) : ℝ)) ≤ ((F_seq k).card : ℝ) ∧
      ∀ (t : ℝ≥0) (C_t : ℝ), 0 < C_t →
        (∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
          (openCoveringNumber r1 (Metric.ball z R1) : ℝ≥0∞) ≤
            ENNReal.ofReal (C_t * (R1 / r1) ^ (t : ℝ))) →
        ∀ (z : Z) (r1 R1 : ℝ), 0 < r1 → r1 < R1 →
          ∃ C : Finset Z, (C : Set Z) ⊆ F_seq k ∧
            Metric.ball z R1 ∩ (F_seq k : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r1 ∧
            (C.card : ℝ) ≤
              ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
                ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ)) * (R1 / r1) ^ ((t : ℝ) * θ) :=
    fun k ↦ hstepFn k (S_seq k) ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans (hS_ge1 k))
  have hS_pos : ∀ k : ℕ, 0 < S_seq k := fun k ↦
    lt_of_lt_of_le (pow_pos (by norm_num) k) (hS_ge1 k)
  have hS_growth : ∀ a b : ℕ, a ≤ b → (100 : ℝ) ^ (b - a) * S_seq a ≤ S_seq b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 := (hstep b).1
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
      linarith only [h1, ih]
  have hsep_levels : ∀ j k, j < k → ∀ x ∈ F_seq j, ∀ y ∈ F_seq k,
      99 * S_seq k < dist x y := by
    intro j k hjk x hx y hy
    have hx_lt : dist z₀ x < S_seq (j + 1) := (hstep j).2.1 x hx
    have hS_le : S_seq (j + 1) ≤ S_seq k := by
      have h1 := hS_growth (j + 1) k hjk
      have hpow : (1 : ℝ) ≤ (100 : ℝ) ^ (k - (j + 1)) := one_le_pow₀ (by norm_num)
      nlinarith only [h1, hpow, hS_pos (j + 1)]
    have hy_ge : 100 * S_seq k ≤ dist y z₀ := by
      have hmem := (hstep k).2.2.2.1 hy
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hmem
      exact hmem
    have htri := dist_triangle y x z₀
    rw [dist_comm x z₀, dist_comm y x] at htri
    linarith only [hx_lt, hS_le, hy_ge, htri]
  let W : Set Z := ⋃ k : ℕ, (F_seq k : Set Z)
  refine ⟨W, ?_, ?_⟩
  · -- Lower bound `a ≤ assouadDim W`.
    have hge : ENNReal.ofReal (β * θ) ≤ assouadDim W := by
      refine le_assouadDim_of_seq_finsets hM_ge2 hβθ_pos fun k ↦ ?_
      refine ⟨k + 1, R_seq k, x_seq k, F_seq k, le_rfl, (hstep k).2.2.1,
        Set.subset_iUnion (fun j ↦ (F_seq j : Set Z)) k,
        (hstep k).2.2.2.2.1, (hstep k).2.2.2.2.2.1, ?_⟩
      have h1 := (hstep k).2.2.2.2.2.2.1
      have hnn : 0 ≤ (M : ℝ) ^ ((β * θ) * ((k + 1 : ℕ) : ℝ)) := by positivity
      linarith only [h1, hnn]
    exact (ENNReal.ofReal_le_ofReal hβθ_gt_a.le).trans hge
  · -- Upper bound `assouadDim W ≤ b`.
    refine ennreal_le_of_forall_nnreal_gt fun u hu ↦ ?_
    obtain ⟨t, C_t, hCt, he_ge_b, he_le_u, hZbound⟩ :=
      exists_upper_witness hb_pos hs_pos hZs hu
    set e : ℝ := (t : ℝ) * θ
    set C_u : ℝ := ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
      ((4 * (M : ℝ) ^ 2) ^ e)
    have hCu_pos : 0 < C_u := by
      have hlam_pos : (0 : ℝ) < ((lam2 ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_pos (by omega : 0 < lam2)
      have hmax_pos : 0 < max 1 C_t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    set q_geom : ℝ := (100 : ℝ) ^ (-b)
    have hq_nn : 0 ≤ q_geom := Real.rpow_nonneg (by norm_num) _
    have hq_lt1 : q_geom < 1 := by
      dsimp only [q_geom]
      rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
      exact Or.inr (Real.one_lt_rpow (by norm_num) hb_pos)
    set C_tot : ℝ := C_u * (2 : ℝ) ^ e + 1 + C_u * (2 : ℝ) ^ e * (1 / (1 - q_geom))
    have hCtot_pos : 0 < C_tot := by
      have h1q : 0 < 1 - q_geom := sub_pos.mpr hq_lt1
      positivity
    refine assouadDim_le_of_bound (s := u) (C := C_tot) hCtot_pos fun w r R hr hR ↦ ?_
    have hRr_gt1 : 1 < R / r := (one_lt_div hr).mpr hR
    have hRr_pow_le : (R / r) ^ e ≤ (R / r) ^ (u : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hRr_gt1.le he_le_u
    have hRr_pow_ge1 : 1 ≤ (R / r) ^ e :=
      Real.one_le_rpow hRr_gt1.le (by linarith only [hb_pos, he_ge_b])
    -- Find largest hitting index `k₀`.
    obtain ⟨kw, hkw⟩ := Set.mem_iUnion.mp w.2
    obtain ⟨K_max, hK_max⟩ :=
      pow_unbounded_of_one_lt (S_seq (kw + 1) + R) (by norm_num : (1 : ℝ) < 100)
    have hhit_lt : ∀ k : ℕ, (Metric.ball w.1 R ∩ (F_seq k : Set Z)).Nonempty → k < K_max := by
      intro k ⟨y, hy_ball, hyF⟩
      by_contra hge
      push Not at hge
      have h1 : S_seq (kw + 1) + R < (100 : ℝ) ^ k :=
        lt_of_lt_of_le hK_max (pow_le_pow_right₀ (by norm_num) hge)
      have h2 : dist z₀ w.1 < S_seq (kw + 1) := (hstep kw).2.1 w.1 hkw
      have h3 : 100 * S_seq k ≤ dist y z₀ := by
        have hmem := (hstep k).2.2.2.1 hyF
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hmem
        exact hmem
      have h4 := hS_ge1 k
      have htri := dist_triangle y w.1 z₀
      rw [dist_comm w.1 z₀] at htri
      linarith only [h1, h2, h3, h4, htri, Metric.mem_ball.mp hy_ball, hS_pos k]
    let H : Finset ℕ :=
      (Finset.range K_max).filter (fun k ↦ (Metric.ball w.1 R ∩ (F_seq k : Set Z)).Nonempty)
    have hH_ne : H.Nonempty := by
      have hhit_kw : (Metric.ball w.1 R ∩ (F_seq kw : Set Z)).Nonempty :=
        ⟨w.1, Metric.mem_ball_self (lt_trans hr hR), hkw⟩
      exact ⟨kw, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hhit_lt kw hhit_kw), hhit_kw⟩⟩
    let k₀ := H.max' hH_ne
    have hk₀_hit : (Metric.ball w.1 R ∩ (F_seq k₀ : Set Z)).Nonempty :=
      (Finset.mem_filter.mp (Finset.max'_mem H hH_ne)).2
    have hk₀_max : ∀ j, (Metric.ball w.1 R ∩ (F_seq j : Set Z)).Nonempty → j ≤ k₀ := fun j hj ↦
      Finset.le_max' H j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hhit_lt j hj), hj⟩)
    obtain ⟨C₀, _, hC₀_cov, hC₀_card⟩ :=
      (hstep k₀).2.2.2.2.2.2.2 t C_t hCt hZbound w.1 (r / 2) R (by positivity) (by linarith)
    have hC₀_le : (C₀.card : ℝ) ≤ C_u * (2 : ℝ) ^ e * (R / r) ^ e := by
      have hrat : R / (r / 2) = 2 * (R / r) := by field_simp [hr.ne']
      rw [hrat, Real.mul_rpow (by norm_num) (div_nonneg (lt_trans hr hR).le hr.le)] at hC₀_card
      calc (C₀.card : ℝ) ≤ C_u * ((2 : ℝ) ^ e * (R / r) ^ e) := hC₀_card
        _ = C_u * (2 : ℝ) ^ e * (R / r) ^ e := by ring
    by_cases hother : ∃ j < k₀, (Metric.ball w.1 R ∩ (F_seq j : Set Z)).Nonempty
    · obtain ⟨j₁, hj₁_lt, x₁, hx₁_ball, hx₁F⟩ := hother
      obtain ⟨y₀, hy₀_ball, hy₀F⟩ := hk₀_hit
      have hsep := hsep_levels j₁ k₀ hj₁_lt x₁ hx₁F y₀ hy₀F
      have htri := dist_triangle x₁ w.1 y₀
      rw [dist_comm w.1 y₀] at htri
      have hR_gt : 49 * S_seq k₀ < R := by
        linarith only [hsep, htri, Metric.mem_ball.mp hx₁_ball, Metric.mem_ball.mp hy₀_ball,
          hS_pos k₀]
      -- Cover each `j < k₀` with `r / 2 < S_seq (j + 1)`.
      have hlow_cov : ∀ j : ℕ, ∃ Cj : Finset Z,
          j < k₀ → r / 2 < S_seq (j + 1) →
          (F_seq j : Set Z) ⊆ ⋃ y ∈ Cj, Metric.ball y (r / 2) ∧
          (Cj.card : ℝ) ≤ C_u * (2 : ℝ) ^ e * (R / r) ^ e * q_geom ^ (k₀ - 1 - j) := by
        intro j
        by_cases hcond : j < k₀ ∧ r / 2 < S_seq (j + 1)
        · obtain ⟨Cj, _, hCj_cov, hCj_card⟩ :=
            (hstep j).2.2.2.2.2.2.2 t C_t hCt hZbound z₀ (r / 2) (S_seq (j + 1))
              (by positivity) hcond.2
          refine ⟨Cj, fun _ _ ↦ ⟨?_, ?_⟩⟩
          · intro x hx
            have hxb : x ∈ Metric.ball z₀ (S_seq (j + 1)) := by
              rw [Metric.mem_ball, dist_comm]; exact (hstep j).2.1 x hx
            exact hCj_cov ⟨hxb, hx⟩
          · have hrat : S_seq (j + 1) / (r / 2) = 2 * (S_seq (j + 1) / r) := by
              field_simp [hr.ne']
            rw [hrat, Real.mul_rpow (by norm_num)
              (div_nonneg (hS_pos (j + 1)).le hr.le)] at hCj_card
            have hgr := hS_growth (j + 1) k₀ hcond.1
            have hsub_eq : k₀ - (j + 1) = k₀ - 1 - j := by omega
            rw [hsub_eq] at hgr
            have hSj_le : S_seq (j + 1) / r ≤ (R / r) * ((100 : ℝ) ^ (k₀ - 1 - j))⁻¹ := by
              have h1 : S_seq k₀ ≤ R := by linarith only [hR_gt, hS_pos k₀]
              have h2 : S_seq (j + 1) ≤ R / (100 : ℝ) ^ (k₀ - 1 - j) := by
                rw [le_div_iff₀ (pow_pos (by norm_num) _), mul_comm]
                exact hgr.trans h1
              calc S_seq (j + 1) / r ≤ (R / (100 : ℝ) ^ (k₀ - 1 - j)) / r :=
                    div_le_div_of_nonneg_right h2 hr.le
                _ = (R / r) * ((100 : ℝ) ^ (k₀ - 1 - j))⁻¹ := by ring
            have hpow_le : (S_seq (j + 1) / r) ^ e ≤ (R / r) ^ e * q_geom ^ (k₀ - 1 - j) := by
              have h1 : (S_seq (j + 1) / r) ^ e ≤
                  ((R / r) * ((100 : ℝ) ^ (k₀ - 1 - j))⁻¹) ^ e :=
                Real.rpow_le_rpow (div_nonneg (hS_pos (j + 1)).le hr.le) hSj_le
                  (by linarith only [hb_pos, he_ge_b])
              rw [Real.mul_rpow (div_nonneg (lt_trans hr hR).le hr.le) (by positivity)] at h1
              have hinv_le : (((100 : ℝ) ^ (k₀ - 1 - j))⁻¹) ^ e ≤ q_geom ^ (k₀ - 1 - j) := by
                rw [Real.inv_rpow (pow_nonneg (by norm_num) _), ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
                have hqpow : q_geom ^ (k₀ - 1 - j) =
                    (100 : ℝ) ^ (-(b * ((k₀ - 1 - j : ℕ) : ℝ))) := by
                  dsimp only [q_geom]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  congr 1; ring
                rw [hqpow]
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hmnn : (0 : ℝ) ≤ ((k₀ - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith only [he_ge_b, hmnn]
              calc (S_seq (j + 1) / r) ^ e ≤ (R / r) ^ e * (((100 : ℝ) ^ (k₀ - 1 - j))⁻¹) ^ e := h1
                _ ≤ (R / r) ^ e * q_geom ^ (k₀ - 1 - j) :=
                    mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg (by positivity) _)
            calc (Cj.card : ℝ) ≤ C_u * ((2 : ℝ) ^ e * (S_seq (j + 1) / r) ^ e) := hCj_card
              _ ≤ C_u * ((2 : ℝ) ^ e * ((R / r) ^ e * q_geom ^ (k₀ - 1 - j))) := by gcongr
              _ = C_u * (2 : ℝ) ^ e * (R / r) ^ e * q_geom ^ (k₀ - 1 - j) := by ring
        · exact ⟨∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
      choose C_low hC_low using hlow_cov
      let J_big : Finset ℕ := (Finset.range k₀).filter (fun j ↦ r / 2 < S_seq (j + 1))
      let C_all : Finset Z := C₀ ∪ {z₀} ∪ J_big.biUnion C_low
      have hCall_cov : Metric.ball w.1 R ∩ W ⊆ ⋃ y ∈ C_all, Metric.ball y (r / 2) := by
        intro x ⟨hx_ball, hxW⟩
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxW
        have hj_le : j ≤ k₀ := hk₀_max j ⟨x, hx_ball, hxj⟩
        rcases eq_or_lt_of_le hj_le with rfl | hj_lt
        · obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.mp (hC₀_cov ⟨hx_ball, hxj⟩)
          exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hyC), hxy⟩
        · by_cases hbig : r / 2 < S_seq (j + 1)
          · obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.mp ((hC_low j hj_lt hbig).1 hxj)
            have hj_mem : j ∈ J_big := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hbig⟩
            exact Set.mem_iUnion₂.mpr
              ⟨y, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_mem, hyC⟩), hxy⟩
          · push Not at hbig
            refine Set.mem_iUnion₂.mpr
              ⟨z₀, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_singleton_self _)), ?_⟩
            rw [Metric.mem_ball, dist_comm]
            exact lt_of_lt_of_le ((hstep j).2.1 x hxj) hbig
      have hCall_card : (C_all.card : ℝ) ≤ C_tot * (R / r) ^ (u : ℝ) := by
        have hnat : C_all.card ≤ C₀.card + 1 + ∑ j ∈ J_big, (C_low j).card := by
          calc C_all.card
              ≤ (C₀ ∪ {z₀}).card + (J_big.biUnion C_low).card := Finset.card_union_le _ _
            _ ≤ (C₀.card + ({z₀} : Finset Z).card) + ∑ j ∈ J_big, (C_low j).card :=
                Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
            _ = C₀.card + 1 + ∑ j ∈ J_big, (C_low j).card := by simp
        have hsum_le : ∑ j ∈ J_big, ((C_low j).card : ℝ) ≤
            C_u * (2 : ℝ) ^ e * (R / r) ^ e * (1 / (1 - q_geom)) := by
          have h1 : ∑ j ∈ J_big, ((C_low j).card : ℝ) ≤
              ∑ j ∈ J_big, C_u * (2 : ℝ) ^ e * (R / r) ^ e * q_geom ^ (k₀ - 1 - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨hjr, hjb⟩ := Finset.mem_filter.mp hj
            exact (hC_low j (Finset.mem_range.mp hjr) hjb).2
          have h2 : ∑ j ∈ J_big, q_geom ^ (k₀ - 1 - j) ≤ ∑ m ∈ Finset.range k₀, q_geom ^ m := by
            have hle_range : ∑ j ∈ J_big, q_geom ^ (k₀ - 1 - j) ≤
                ∑ j ∈ Finset.range k₀, q_geom ^ (k₀ - 1 - j) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ pow_nonneg hq_nn _
            have hrev : ∑ j ∈ Finset.range k₀, q_geom ^ (k₀ - 1 - j) =
                ∑ m ∈ Finset.range k₀, q_geom ^ m :=
              Finset.sum_range_reflect (fun m ↦ q_geom ^ m) k₀
            exact hrev ▸ hle_range
          calc ∑ j ∈ J_big, ((C_low j).card : ℝ)
              ≤ ∑ j ∈ J_big, C_u * (2 : ℝ) ^ e * (R / r) ^ e * q_geom ^ (k₀ - 1 - j) := h1
            _ = C_u * (2 : ℝ) ^ e * (R / r) ^ e * ∑ j ∈ J_big, q_geom ^ (k₀ - 1 - j) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C_u * (2 : ℝ) ^ e * (R / r) ^ e * (1 / (1 - q_geom)) :=
                mul_le_mul_of_nonneg_left (h2.trans (geom_sum_le_inv hq_nn hq_lt1 k₀))
                  (by positivity)
        have hr1 : (C_all.card : ℝ) ≤ (C₀.card : ℝ) + 1 + ∑ j ∈ J_big, ((C_low j).card : ℝ) := by
          exact_mod_cast hnat
        have hr2 : (C_all.card : ℝ) ≤ C_tot * (R / r) ^ e := by
          dsimp only [C_tot]
          linarith only [hr1, hC₀_le, hsum_le, hRr_pow_ge1]
        exact hr2.trans (mul_le_mul_of_nonneg_left hRr_pow_le hCtot_pos.le)
      exact openCoveringNumber_ball_sub_le_of_finset_half_cover C_all hCall_cov hCall_card
    · have hcov₀ : Metric.ball w.1 R ∩ W ⊆ ⋃ y ∈ C₀, Metric.ball y (r / 2) := by
        intro x ⟨hx_ball, hxW⟩
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxW
        have hj_eq : j = k₀ := by
          have hj_le := hk₀_max j ⟨x, hx_ball, hxj⟩
          by_contra hne
          exact hother ⟨j, lt_of_le_of_ne hj_le hne, x, hx_ball, hxj⟩
        subst hj_eq
        exact hC₀_cov ⟨hx_ball, hxj⟩
      have hcard₀ : (C₀.card : ℝ) ≤ C_tot * (R / r) ^ (u : ℝ) := by
        have h1 : C_u * (2 : ℝ) ^ e ≤ C_tot := by
          dsimp only [C_tot]
          have h1q : 0 < 1 - q_geom := sub_pos.mpr hq_lt1
          have hnn : 0 ≤ C_u * (2 : ℝ) ^ e * (1 / (1 - q_geom)) := by positivity
          linarith only [hnn]
        calc (C₀.card : ℝ) ≤ C_u * (2 : ℝ) ^ e * (R / r) ^ e := hC₀_le
          _ ≤ C_tot * (R / r) ^ e :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
          _ ≤ C_tot * (R / r) ^ (u : ℝ) := mul_le_mul_of_nonneg_left hRr_pow_le hCtot_pos.le
      exact openCoveringNumber_ball_sub_le_of_finset_half_cover C₀ hcov₀ hcard₀

/-- Approximate intermediate-value property: in any doubling space `Z`, for any
`0 < a < b < dim_A(Z)`, there exists a subset `W ⊆ Z` with `a ≤ dim_A(W) ≤ b`. -/
private theorem assouad_approx_ivp {Z : Type*} [PseudoMetricSpace Z] (hZ : IsDoublingSpace Z)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb_lt : ENNReal.ofReal b < assouadDim Z) :
    ∃ W : Set Z, ENNReal.ofReal a ≤ assouadDim W ∧ assouadDim W ≤ ENNReal.ofReal b := by
  have hZ_fin : assouadDim Z ≠ ⊤ := (doubling_assouad Z).1.mpr hZ
  set s : ℝ := (assouadDim Z).toReal
  have hZs : assouadDim Z = ENNReal.ofReal s := (ENNReal.ofReal_toReal hZ_fin).symm
  have hbs : b < s := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) (hZs ▸ hb_lt)
  have hs_pos : 0 < s := by linarith
  have hb_pos : 0 < b := by linarith
  have htop : gammaCoverConst Z 2 ≠ ⊤ :=
    (gammaCoverDim_eq_top_iff Z 2).not.mp
      ((gammaCoverDim_ne_top_iff_isDoublingSpace Z one_lt_two).mpr hZ)
  lift gammaCoverConst Z 2 to ℕ using htop with lam0 hlam0
  set lam2 : ℕ := max 2 lam0
  have hlam2_ge : 2 ≤ lam2 := le_max_left _ _
  have hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞) := by
    rw [← hlam0]; exact_mod_cast le_max_right 2 lam0
  have hε_pos : 0 < (s - (s * (a / b) + s) / 2) / 2 := by
    have h1 : s * (a / b) < s := (mul_lt_iff_lt_one_right hs_pos).mpr ((div_lt_one hb_pos).mpr hab)
    linarith only [h1]
  obtain ⟨q, hq, hscale⟩ := exists_dyadic_scale lam2 hε_pos
  by_cases hcase2 : ∃ (p : Z) (r : ℝ), 0 < r ∧
      ENNReal.ofReal ((((s * (a / b) + s) / 2) + s) / 2) < assouadDim (Metric.ball p r : Set Z)
  · obtain ⟨p₀, r₀, hr₀, hball₀⟩ := hcase2
    exact assouad_approx_ivp_case2 hZ hlam2_ge hlam2 hq ha hab hbs hZs hscale p₀ hr₀ hball₀
  · push Not at hcase2
    exact assouad_approx_ivp_case1 hlam2_ge hlam2 hq ha hab hbs hZs hscale hcase2

/-! ### Theorem 3.8: Exact Intermediate-Value Property (Countable & General) -/

/-- **Theorem 3.8 (`\label{ivp}`, Wen–Wu countable bullet)**: For every doubling metric space `X`
and every `0 ≤ ρ < dim_A(X)`, there exists a countable subspace `Y ⊆ X` with `dim_A(Y) = ρ`.
(Proved unconditionally under standard Lean axioms, without assuming boundedness.) -/
theorem assouad_ivp_countable {X : Type*} [PseudoMetricSpace X] (hX : IsDoublingSpace X)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ENNReal.ofReal ρ < assouadDim X) :
    ∃ Y : Set X, Y.Countable ∧ assouadDim Y = ENNReal.ofReal ρ := by
  classical
  rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
  · exact ⟨∅, Set.countable_empty, by simp [assouadDim_eq_zero_of_finite (∅ : Set X)]⟩
  · have hX_fin : assouadDim X ≠ ⊤ := (doubling_assouad X).1.mpr hX
    set s : ℝ := (assouadDim X).toReal
    have hXs : assouadDim X = ENNReal.ofReal s := (ENNReal.ofReal_toReal hX_fin).symm
    have hρs : ρ < s := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) (hXs ▸ hρ_lt)
    set δ₀ : ℝ := (s - ρ) / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
    -- Build decreasing chain `U : ℕ → Set X` squeezing `dim_A(U k)` down to `ρ`.
    have hnext_ex : ∀ (k : ℕ) (U : Set X), ∃ U' : Set X,
        ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ k) < assouadDim U →
        U' ⊆ U ∧ ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ (k + 1)) < assouadDim U' ∧
          assouadDim U' ≤ ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ k) := by
      intro k U
      by_cases hU : ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ k) < assouadDim U
      · have hU_doub : IsDoublingSpace U :=
          (doubling_assouad U).1.mp (ne_top_of_le_ne_top hX_fin (assouadDim_le_self U))
        set a : ℝ := ρ + (3 / 4) * (δ₀ / (2 : ℝ) ^ k)
        set b : ℝ := ρ + (7 / 8) * (δ₀ / (2 : ℝ) ^ k)
        have hd_pos : 0 < δ₀ / (2 : ℝ) ^ k := div_pos hδ₀_pos (pow_pos (by norm_num) k)
        have ha_pos : 0 < a := by dsimp only [a]; linarith only [hρ_pos, hd_pos]
        have hab : a < b := by dsimp only [a, b]; linarith only [hd_pos]
        have hb_lt : ENNReal.ofReal b < assouadDim U :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρ_pos, hd_pos])).mpr
            (by dsimp only [b]; linarith only [hd_pos])) hU.le
        obtain ⟨W, hWa, hWb⟩ := assouad_approx_ivp hU_doub ha_pos hab hb_lt
        let U' : Set X := Subtype.val '' W
        have hU'_eq : assouadDim U' = assouadDim W := by
          have hrng : U' = Set.range (fun w : W ↦ (w.1.1 : X)) := by
            ext x
            simp only [U', Set.mem_image, Set.mem_range, Subtype.exists]
            exact ⟨fun ⟨u, hu, huW, hux⟩ ↦ ⟨u, hu, huW, hux⟩,
              fun ⟨u, hu, huW, hux⟩ ↦ ⟨u, hu, huW, hux⟩⟩
          rw [hrng]
          exact assouadDim_range_eq (Isometry.of_dist_eq fun _ _ ↦ rfl)
        refine ⟨U', fun _ ↦ ⟨?_, ?_, ?_⟩⟩
        · rintro _ ⟨u, _, rfl⟩; exact u.2
        · rw [hU'_eq]
          have hlt_a : ρ + δ₀ / (2 : ℝ) ^ (k + 1) < a := by
            dsimp only [a]; rw [pow_succ, ← div_div]; linarith only [hd_pos]
          exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hlt_a) hWa
        · rw [hU'_eq]
          exact hWb.trans (ENNReal.ofReal_le_ofReal (by dsimp only [b]; linarith only [hd_pos]))
      · exact ⟨U, fun h ↦ absurd h hU⟩
    choose nextU hnextU using hnext_ex
    let U : ℕ → Set X := Nat.rec Set.univ nextU
    have hU_rich : ∀ k : ℕ, ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ k) < assouadDim ↥(U k) := by
      intro k
      induction k with
      | zero =>
        change ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ 0) < assouadDim (Set.univ : Set X)
        simp only [pow_zero, div_one, assouadDim_univ, hXs]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρ_pos, hρs])).mpr
          (by dsimp only [δ₀]; linarith only [hρs])
      | succ k ih => exact (hnextU k (U k) ih).2.1
    have hU_anti : ∀ k : ℕ, U (k + 1) ⊆ U k := fun k ↦ (hnextU k (U k) (hU_rich k)).1
    have hU_sub : ∀ k j : ℕ, k ≤ j → U j ⊆ U k := by
      intro k j hkj
      induction j, hkj using Nat.le_induction with
      | base => exact Set.Subset.rfl
      | succ j _ ih => exact (hU_anti j).trans ih
    have hU_up : ∀ k : ℕ, assouadDim ↥(U (k + 1)) ≤ ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ k) :=
      fun k ↦ (hnextU k (U k) (hU_rich k)).2.2
    -- From each `U k`, extract a finite separated witness `F k ⊆ U k` violating `(ρ, 2 ^ k)`.
    have hF_ex : ∀ k : ℕ, ∃ (F : Set X) (x : X) (r R : ℝ),
        F.Finite ∧ F ⊆ U k ∧ F ⊆ Metric.ball x R ∧ 0 < r ∧ r < R ∧
        (F.Pairwise fun u v ↦ r ≤ dist u v) ∧
        ENNReal.ofReal ((2 : ℝ) ^ k * (R / r) ^ ρ) < (F.encard : ℝ≥0∞) := by
      intro k
      have hρ_lt_Uk : ENNReal.ofReal ρ < assouadDim ↥(U k) :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith only [div_pos hδ₀_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)]))
          (hU_rich k).le
      have hfail : ¬ ∀ (x : ↥(U k)) (r R : ℝ), 0 < r → r < R →
          (openCoveringNumber r (Metric.ball x R) : ℝ≥0∞) ≤
            ENNReal.ofReal ((2 : ℝ) ^ k * (R / r) ^ ρ) := by
        intro hall
        have hle := assouadDim_le_of_bound (s := ⟨ρ, hρ_nn⟩) (C := (2 : ℝ) ^ k) (by positivity) hall
        rw [ENNReal.ofReal_eq_coe_nnreal hρ_nn] at hρ_lt_Uk
        exact not_lt_of_ge hle hρ_lt_Uk
      push Not at hfail
      obtain ⟨xU, r, R, hr, hR, hgt⟩ := hfail
      obtain ⟨N_U, hNU⟩ := exists_isEpsNet hr (Metric.ball xU R)
      let F : Set X := Subtype.val '' N_U
      have hF_sub_U : F ⊆ U k := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hF_sub_ball : F ⊆ Metric.ball xU.1 R := by rintro _ ⟨u, hu, rfl⟩; exact hNU.subset hu
      have hF_sep : F.Pairwise fun u v ↦ r ≤ dist u v := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        exact hNU.pairwise hu hv (fun h ↦ hne (congrArg Subtype.val h))
      have hF_fin : F.Finite := finite_of_isDoublingSpace_separated hX hr hF_sub_ball hF_sep
      have hF_gt : ENNReal.ofReal ((2 : ℝ) ^ k * (R / r) ^ ρ) < (F.encard : ℝ≥0∞) := by
        calc ENNReal.ofReal ((2 : ℝ) ^ k * (R / r) ^ ρ)
            < (openCoveringNumber r (Metric.ball xU R) : ℝ≥0∞) := hgt
          _ ≤ (N_U.encard : ℝ≥0∞) := ENat.toENNReal_mono hNU.le_encard
          _ = (F.encard : ℝ≥0∞) := by rw [Subtype.val_injective.encard_image N_U]
      exact ⟨F, xU.1, r, R, hF_fin, hF_sub_U, hF_sub_ball, hr, hR, hF_sep, hF_gt⟩
    choose F_seq x_seq r_seq R_seq hF_fin hF_U hF_ball hr_pos hr_lt hF_sep hF_gt using hF_ex
    let Y : Set X := ⋃ k : ℕ, F_seq k
    refine ⟨Y, Set.countable_iUnion fun k ↦ (hF_fin k).countable, le_antisymm ?_ ?_⟩
    · -- Upper bound `assouadDim Y ≤ ρ`.
      refine ennreal_le_of_forall_nnreal_gt fun t ht ↦ ?_
      have hρ_lt_t : ρ < (t : ℝ) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hρ_nn] at ht
        exact_mod_cast ht
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ₀ / ((t : ℝ) - ρ)) one_lt_two
      have hsplit : Y = (⋃ j ∈ Finset.range (k + 1), F_seq j) ∪ (⋃ m : ℕ, F_seq (k + 1 + m)) := by
        ext x
        simp only [Y, Set.mem_iUnion, Set.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjk : j < k + 1
          · exact Or.inl ⟨j, hjk, hj⟩
          · exact Or.inr ⟨j - (k + 1), by rwa [Nat.add_sub_of_le (not_lt.mp hjk)]⟩
        · rintro (⟨j, _, hj⟩ | ⟨m, hm⟩)
          · exact ⟨j, hj⟩
          · exact ⟨k + 1 + m, hm⟩
      have hfin_pref : (⋃ j ∈ Finset.range (k + 1), F_seq j).Finite :=
        (Finset.range (k + 1)).finite_toSet.biUnion fun j _ ↦ hF_fin j
      have htail_sub : (⋃ m : ℕ, F_seq (k + 1 + m)) ⊆ U (k + 1) :=
        Set.iUnion_subset fun m ↦
          (hF_U (k + 1 + m)).trans (hU_sub (k + 1) (k + 1 + m) (Nat.le_add_right _ _))
      have hδ_lt : δ₀ / (2 : ℝ) ^ k < (t : ℝ) - ρ := by
        rw [div_lt_iff₀ (pow_pos (by norm_num) k)]
        have h1 := (div_lt_iff₀ (sub_pos.mpr hρ_lt_t)).mp hk
        linarith only [h1]
      calc assouadDim Y = assouadDim (⋃ m : ℕ, F_seq (k + 1 + m) : Set X) := by
            rw [hsplit, assouadDim_union_finite hfin_pref]
        _ ≤ assouadDim (U (k + 1)) := assouadDim_mono_set htail_sub
        _ ≤ ENNReal.ofReal (ρ + δ₀ / (2 : ℝ) ^ k) := hU_up k
        _ ≤ ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_le_ofReal (by linarith only [hδ_lt])
        _ = (t : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal t.coe_nonneg
    · -- Lower bound `ρ ≤ assouadDim Y`.
      refine le_assouadDim_of_forall_bound fun t C hC hbound ↦ ?_
      have hρt : ρ ≤ (t : ℝ) := by
        by_contra hlt
        push Not at hlt
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * (4 : ℝ) ^ (t : ℝ)) one_lt_two
        have hFk_ne : (F_seq k).Nonempty := by
          by_contra hemp
          have hgtk := hF_gt k
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.encard_empty] at hgtk
          simp at hgtk
        obtain ⟨z₀, hz₀F⟩ := hFk_ne
        let z₀Y : Y := ⟨z₀, Set.mem_iUnion.mpr ⟨k, hz₀F⟩⟩
        let FY : Set Y := { u : Y | u.1 ∈ F_seq k }
        have hFY_sub : FY ⊆ Metric.ball z₀Y (2 * R_seq k) := by
          intro u hu
          change dist u.1 z₀ < 2 * R_seq k
          have h1 : dist u.1 (x_seq k) < R_seq k := hF_ball k hu
          have h2 : dist z₀ (x_seq k) < R_seq k := hF_ball k hz₀F
          have htri := dist_triangle u.1 (x_seq k) z₀
          rw [dist_comm (x_seq k) z₀] at htri
          linarith only [htri, h1, h2]
        have hFY_sep : FY.Pairwise fun u v ↦ r_seq k ≤ dist u v := fun u hu v hv huv ↦
          hF_sep k hu hv (fun h ↦ huv (Subtype.ext h))
        have hFY_encard : FY.encard = (F_seq k).encard := by
          have himg : Subtype.val '' FY = F_seq k := by
            ext y
            simp only [Set.mem_image, FY, Set.mem_ofPred_eq]
            exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hy ↦ ⟨⟨y, Set.mem_iUnion.mpr ⟨k, hy⟩⟩, hy, rfl⟩⟩
          rw [← Subtype.val_injective.encard_image FY, himg]
        have hcov_ge : (F_seq k).encard ≤
            openCoveringNumber (r_seq k / 2) (Metric.ball z₀Y (2 * R_seq k)) := by
          rw [← hFY_encard]
          exact encard_le_openCoveringNumber_half_of_pairwise hFY_sub hFY_sep
        have hrk_pos : 0 < r_seq k := hr_pos k
        have hRk_pos : 0 < R_seq k := lt_trans hrk_pos (hr_lt k)
        have hb := hbound z₀Y (r_seq k / 2) (2 * R_seq k) (by positivity)
          (by linarith only [hrk_pos, hr_lt k])
        have hrat : (2 * R_seq k) / (r_seq k / 2) = 4 * (R_seq k / r_seq k) := by
          field_simp [hrk_pos.ne']; ring
        rw [hrat, Real.mul_rpow (by norm_num) (div_nonneg hRk_pos.le hrk_pos.le)] at hb
        have hlt_enn : ENNReal.ofReal ((2 : ℝ) ^ k * (R_seq k / r_seq k) ^ ρ) <
            ENNReal.ofReal (C * ((4 : ℝ) ^ (t : ℝ) * (R_seq k / r_seq k) ^ (t : ℝ))) :=
          lt_of_lt_of_le (hF_gt k) ((ENat.toENNReal_mono hcov_ge).trans hb)
        have hlt_real : (2 : ℝ) ^ k * (R_seq k / r_seq k) ^ ρ <
            C * ((4 : ℝ) ^ (t : ℝ) * (R_seq k / r_seq k) ^ (t : ℝ)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
        have hrat_ge1 : 1 ≤ R_seq k / r_seq k := ((one_lt_div (hr_pos k)).mpr (hr_lt k)).le
        have hpow_le : (R_seq k / r_seq k) ^ (t : ℝ) ≤ (R_seq k / r_seq k) ^ ρ :=
          Real.rpow_le_rpow_of_exponent_le hrat_ge1 hlt.le
        have hpow_pos : 0 < (R_seq k / r_seq k) ^ ρ :=
          Real.rpow_pos_of_pos (div_pos (lt_trans (hr_pos k) (hr_lt k)) (hr_pos k)) ρ
        have h2k_lt : (2 : ℝ) ^ k * (R_seq k / r_seq k) ^ ρ <
            (C * (4 : ℝ) ^ (t : ℝ)) * (R_seq k / r_seq k) ^ ρ := by
          have hstep1 : C * ((4 : ℝ) ^ (t : ℝ) * (R_seq k / r_seq k) ^ (t : ℝ)) ≤
              (C * (4 : ℝ) ^ (t : ℝ)) * (R_seq k / r_seq k) ^ ρ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hC.le
          linarith only [hlt_real, hstep1]
        have h2k_c : (2 : ℝ) ^ k < C * (4 : ℝ) ^ (t : ℝ) :=
          lt_of_mul_lt_mul_right h2k_lt hpow_pos.le
        linarith only [hk, h2k_c]
      rw [ENNReal.ofReal_eq_coe_nnreal hρ_nn]
      exact_mod_cast hρt

/-- **Theorem 3.8 (`\label{ivp}`, Chen–Wu–Wei general bullet)**: For every doubling metric space `X`
and every `0 ≤ ρ ≤ dim_A(X)`, there exists a subspace `Y ⊆ X` with `dim_A(Y) = ρ`. -/
theorem assouad_ivp {X : Type*} [PseudoMetricSpace X] (hX : IsDoublingSpace X)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_le : ENNReal.ofReal ρ ≤ assouadDim X) :
    ∃ Y : Set X, assouadDim Y = ENNReal.ofReal ρ := by
  rcases eq_or_lt_of_le hρ_le with heq | hlt
  · exact ⟨Set.univ, by rw [assouadDim_univ, heq]⟩
  · obtain ⟨Y, _, hY⟩ := assouad_ivp_countable hX hρ_nn hlt
    exact ⟨Y, hY⟩

end Papers.arxiv_2307_09350
