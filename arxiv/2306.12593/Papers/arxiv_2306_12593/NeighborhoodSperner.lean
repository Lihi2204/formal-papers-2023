module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12593.NeighborhoodKKM
import Mathlib.Tactic.Linarith

/-!
# Neighborhood Sperner Lemma on the Cube

This module formalizes the Neighborhood Sperner Lemma and its equivalence with the Neighborhood
KKM-Lebesgue Theorem from Section 1 (`1_introduction.tex:235-243`) and Section 3
(`3_sperner.tex:1-101`) of Vander Woude, Dixon, Pavan, Radcliffe, and Vinodchandran,
*Neighborhood Variants of the KKM Lemma, Lebesgue Covering Theorem, and Sperner's Lemma on the
Cube* (`arXiv:2306.12593`), building on `Papers.«arxiv-2306.12593».NeighborhoodKKM`.

## Main declarations

- `isProximate_half_of_le`, `isProximate_min_half`: reducing any `ρ`-proximate subset of
  `[0, 1]^d` to radius `min ρ (1 / 2)` by rounding coordinates to Boolean face vertices.
- `neighborhood_sperner_of_le_min`: the small-radius regime `0 < ε ≤ min ρ (1 / 2)`, where both
  ceiling bounds collapse to `1`.
- `spernerWitness`, `spernerExtension`, `spernerExtension_isSLKKMColoring`,
  `spernerExtension_openBallColors_subset`: the induced SLKKM coloring on `unitCube d` via
  face-local proximate witnesses and the metric ball color-containment lemma.
- `neighborhood_sperner_lemma`, `neighborhood_sperner_lemma_finset`,
  `neighborhood_sperner_lemma_full`, `neighborhood_sperner_lemma_half`,
  `neighborhood_sperner_two_pow`: the Neighborhood Sperner Lemma (`sperner-variant`) handling
  `d = 0`, infinite color sets via compactness, finite color sets via `spernerExtension`, and
  the `1 / 2 < ε` midpoint `2 ^ d` lower bound.
- `neighborhood_kkm_lebesgue_of_neighborhood_sperner`: recovery of
  `neighborhood_kkm_lebesgue_theorem` from `neighborhood_sperner_lemma` at `Λ = unitCube d` and
  `ρ = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open Set CubicalKKM

section ProximateReduction

/-- **Proximate radius reduction (`3_sperner.tex`, Claim A)**: if `Λ` is `ρ`-proximate with
`1 / 2 ≤ ρ`, then `Λ` is `(1 / 2)`-proximate. -/
theorem isProximate_half_of_le {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ}
    (hΛ : IsProximate Λ ρ) : 1 / 2 ≤ ρ → IsProximate Λ (1 / 2) := by
  intro _
  classical
  refine isProximate_iff.mpr ⟨(isProximate_iff.mp hΛ).1, by norm_num, fun F hF x hx ↦ ?_⟩
  obtain ⟨S, hS, rfl⟩ := isCubeFace_iff.mp hF
  let v : Fin d → Bool := fun i ↦
    if S i = ({1} : Set ℝ) then true
    else if S i = ({0} : Set ℝ) then false
    else decide (1 / 2 ≤ x i)
  have hv_zero : ∀ i, S i = ({0} : Set ℝ) → v i = false := fun i h0 ↦ by
    simp [v, h0]
  have hv_one : ∀ i, S i = ({1} : Set ℝ) → v i = true := fun i h1 ↦ by
    simp [v, h1]
  have hv_icc : ∀ i, S i = Set.Icc 0 1 → v i = decide (1 / 2 ≤ x i) := fun i hI ↦ by
    have hne1 : S i ≠ ({1} : Set ℝ) := fun h ↦ by
      have hmem : (0 : ℝ) ∈ ({1} : Set ℝ) := (hI.symm.trans h) ▸ ⟨le_rfl, zero_le_one⟩
      norm_num at hmem
    have hne0 : S i ≠ ({0} : Set ℝ) := fun h ↦ by
      have hmem : (1 : ℝ) ∈ ({0} : Set ℝ) := (hI.symm.trans h) ▸ ⟨zero_le_one, le_rfl⟩
      norm_num at hmem
    simp [v, hne1, hne0]
  have hvF : vertexVec v ∈ Set.pi Set.univ S := by
    intro i _
    rcases hS i with h0 | h1 | hI
    · simp [vertexVec_apply, hv_zero i h0, h0]
    · simp [vertexVec_apply, hv_one i h1, h1]
    · rw [hI]
      exact mem_unitCube_iff.mp (vertexVec_mem_unitCube v) i
  have hdist : dist x (vertexVec v) ≤ 1 / 2 := by
    rw [dist_pi_le_iff (by norm_num)]
    intro i
    have hxi : x i ∈ S i := hx i trivial
    rw [Real.dist_eq]
    rcases hS i with h0 | h1 | hI
    · rw [h0, Set.mem_singleton_iff] at hxi
      simp [vertexVec_apply, hv_zero i h0, hxi]
    · rw [h1, Set.mem_singleton_iff] at hxi
      simp [vertexVec_apply, hv_one i h1, hxi]
    · rw [hI, Set.mem_Icc] at hxi
      by_cases hx_half : 1 / 2 ≤ x i
      · simp only [vertexVec_apply, hv_icc i hI, hx_half, decide_true, ↓reduceIte]
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · simp only [vertexVec_apply, hv_icc i hI, hx_half, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
  exact ⟨vertexVec v, ⟨hvF, hΛ.vertexVec_mem v⟩, hdist⟩

/-- Every `ρ`-proximate set is `(min ρ (1 / 2))`-proximate. -/
theorem isProximate_min_half {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ}
    (hΛ : IsProximate Λ ρ) : IsProximate Λ (min ρ (1 / 2)) := by
  by_cases hρ : 1 / 2 ≤ ρ
  · rw [min_eq_right hρ]
    exact isProximate_half_of_le hΛ hρ
  · rw [min_eq_left (le_of_not_ge hρ)]
    exact hΛ

private lemma ceil_pow_eq_one_of_pos_of_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (d : ℕ) :
    Nat.ceil (a ^ d) = 1 := by
  have hpow0 : 0 < a ^ d := pow_pos ha0 d
  have hpow1 : a ^ d ≤ 1 := pow_le_one₀ ha0.le ha1
  exact le_antisymm (Nat.ceil_le.mpr (by simpa using hpow1))
    (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpow0))

private lemma ceil_one_add_div_eq_one_of_le_min {ρ ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ min ρ (1 / 2)) (d : ℕ) :
    Nat.ceil ((1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2)))) ^ d) = 1 := by
  have hmin_le : min ρ (1 / 2) ≤ 1 / 2 := min_le_right ρ (1 / 2)
  have hpos_den : 0 < 1 + (ε - min ρ (1 / 2)) := by linarith
  have hpos_base : 0 < 1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2))) := by
    have heq : 1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2))) =
        (1 + 2 * (ε - min ρ (1 / 2))) / (1 + (ε - min ρ (1 / 2))) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by linarith) hpos_den
  have hle_one : 1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2))) ≤ 1 := by
    have hdiv : (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2))) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpos_den.le
    linarith
  exact ceil_pow_eq_one_of_pos_of_le_one hpos_base hle_one d

private lemma ceil_one_add_two_thirds_eq_one_of_le_min {ρ ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ min ρ (1 / 2)) (d : ℕ) :
    Nat.ceil ((1 + 2 / 3 * (ε - min ρ (1 / 2))) ^ d) = 1 := by
  have hmin_le : min ρ (1 / 2) ≤ 1 / 2 := min_le_right ρ (1 / 2)
  exact ceil_pow_eq_one_of_pos_of_le_one (by linarith) (by linarith) d

/-- **Small-radius case (`3_sperner.tex`, Claim B)**: when `0 < ε ≤ min ρ (1 / 2)`, both
ceiling expressions evaluate to `1`, and any point of `Λ` witnesses at least one color inside
its `ε`-ball. -/
theorem neighborhood_sperner_of_le_min {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (χ : Λ → C) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ min ρ (1 / 2)) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2)))) ^ d) : ℕ∞) ≤
          (openBallColors χ p ε).encard ∧
        (Nat.ceil ((1 + 2 / 3 * (ε - min ρ (1 / 2))) ^ d) : ℕ∞) ≤
          (openBallColors χ p ε).encard := by
  obtain ⟨y₀, hy₀Λ⟩ := hΛ.nonempty
  refine ⟨y₀, (isProximate_iff.mp hΛ).1 hy₀Λ, ?_⟩
  have hmem : χ ⟨y₀, hy₀Λ⟩ ∈ openBallColors χ y₀ ε :=
    (mem_openBallColors_iff χ y₀ ε _).mpr ⟨⟨y₀, hy₀Λ⟩, Metric.mem_ball_self hε, rfl⟩
  have hpos : (1 : ℕ∞) ≤ (openBallColors χ y₀ ε).encard :=
    Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨_, hmem⟩)
  rw [ceil_one_add_div_eq_one_of_le_min hε hε_le d,
    ceil_one_add_two_thirds_eq_one_of_le_min hε hε_le d, Nat.cast_one]
  exact ⟨hpos, hpos⟩

end ProximateReduction

section SpernerExtension

/-- For any `ρ`-proximate set `Λ` and `x ∈ unitCube d`, the intersection of `smallestFace x.1`,
`Λ`, and `Metric.closedBall x.1 (min ρ (1 / 2))` is nonempty. -/
theorem spernerWitness_nonempty {d : ℕ} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (x : unitCube d) :
    (smallestFace x.1 ∩ Λ ∩ Metric.closedBall x.1 (min ρ (1 / 2))).Nonempty :=
  (isProximate_iff_inter_closedBall_nonempty.mp (isProximate_min_half hΛ)).2.2
    (smallestFace x.1) (isCubeFace_smallestFace x.1) x.1 (mem_smallestFace_self x.2)

/-- Chosen witness point in `smallestFace x.1 ∩ Λ ∩ Metric.closedBall x.1 (min ρ (1 / 2))`
for `x ∈ unitCube d`. -/
noncomputable def spernerWitness {d : ℕ} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (x : unitCube d) : Λ :=
  ⟨(spernerWitness_nonempty hΛ x).some, (spernerWitness_nonempty hΛ x).some_mem.1.2⟩

/-- Unfolding identity for `spernerWitness`. -/
theorem spernerWitness_def {d : ℕ} {ρ : ℝ} {Λ : Set (Fin d → ℝ)} (hΛ : IsProximate Λ ρ) :
    spernerWitness hΛ = fun x : unitCube d ↦
      (⟨(spernerWitness_nonempty hΛ x).some, (spernerWitness_nonempty hΛ x).some_mem.1.2⟩ : Λ) :=
  (rfl)

/-- Every `spernerWitness hΛ x` lies in `smallestFace x.1`. -/
theorem spernerWitness_mem_smallestFace {d : ℕ} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (x : unitCube d) :
    (spernerWitness hΛ x).1 ∈ smallestFace x.1 :=
  (spernerWitness_nonempty hΛ x).some_mem.1.1

/-- Every `spernerWitness hΛ x` lies in `Metric.closedBall x.1 (min ρ (1 / 2))`. -/
theorem spernerWitness_mem_closedBall {d : ℕ} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (x : unitCube d) :
    (spernerWitness hΛ x).1 ∈ Metric.closedBall x.1 (min ρ (1 / 2)) :=
  (spernerWitness_nonempty hΛ x).some_mem.2

/-- Metric bound `dist (spernerWitness hΛ x).1 x.1 ≤ min ρ (1 / 2)`. -/
theorem dist_spernerWitness_le {d : ℕ} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (x : unitCube d) :
    dist (spernerWitness hΛ x).1 x.1 ≤ min ρ (1 / 2) :=
  Metric.mem_closedBall.mp (spernerWitness_mem_closedBall hΛ x)

/-- Induced coloring `unitCube d → C` assigning to each `x ∈ unitCube d` the color `χ` at
`spernerWitness hΛ x`. -/
noncomputable def spernerExtension {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (χ : Λ → C) : unitCube d → C :=
  fun x ↦ χ (spernerWitness hΛ x)

/-- Unfolding identity for `spernerExtension`. -/
theorem spernerExtension_def {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (χ : Λ → C) :
    spernerExtension hΛ χ = fun x ↦ χ (spernerWitness hΛ x) := (rfl)

/-- Pointwise evaluation of `spernerExtension`. -/
@[simp, grind =]
theorem spernerExtension_apply {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) (χ : Λ → C) (x : unitCube d) :
    spernerExtension hΛ χ x = χ (spernerWitness hΛ x) := (rfl)

/-- **Non-opposite-face coloring subclaim (`sperner-variant-subclaim-non-spanning-coloring`)**:
the induced coloring `spernerExtension hΛ χ` is an SLKKM coloring of `unitCube d`. -/
theorem spernerExtension_isSLKKMColoring {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) :
    IsSLKKMColoring (unitCube d) (spernerExtension hΛ χ) := by
  refine isSLKKMColoring_iff.mpr fun x₀ x₁ hOpp ↦ ?_
  obtain ⟨F₀, F₁, hF, hx₀F, hx₁F⟩ := onOppositeFaces_iff_exists_oppositeFaces.mp hOpp
  have hy₀F : (spernerWitness hΛ x₀).1 ∈ F₀ :=
    smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_left hF) hx₀F
      (spernerWitness_mem_smallestFace hΛ x₀)
  have hy₁F : (spernerWitness hΛ x₁).1 ∈ F₁ :=
    smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_right hF) hx₁F
      (spernerWitness_mem_smallestFace hΛ x₁)
  exact hχ.ne_of_onOppositeFaces
    (onOppositeFaces_iff_exists_oppositeFaces.mpr ⟨F₀, F₁, hF, hy₀F, hy₁F⟩)

/-- **Color-containment subclaim (`sperner-variant-subclaim-containment`)**: every color seen by
`spernerExtension hΛ χ` in the `(ε - min ρ (1 / 2))`-ball at `p` is seen by `χ` in the `ε`-ball
at `p`. -/
theorem spernerExtension_openBallColors_subset {d : ℕ} {C : Type*} {ρ : ℝ}
    {Λ : Set (Fin d → ℝ)} (hΛ : IsProximate Λ ρ) (χ : Λ → C) (p : Fin d → ℝ) (ε : ℝ) :
    openBallColors (spernerExtension hΛ χ) p (ε - min ρ (1 / 2)) ⊆ openBallColors χ p ε := by
  rintro c hc
  obtain ⟨x, hx_ball, rfl⟩ := (mem_openBallColors_iff _ p _ c).mp hc
  refine (mem_openBallColors_iff χ p ε _).mpr ⟨spernerWitness hΛ x, ?_, rfl⟩
  rw [Metric.mem_ball] at hx_ball ⊢
  have hdist_yx : dist (spernerWitness hΛ x).1 x.1 ≤ min ρ (1 / 2) :=
    dist_spernerWitness_le hΛ x
  have htri : dist (spernerWitness hΛ x).1 p ≤ dist (spernerWitness hΛ x).1 x.1 + dist x.1 p :=
    dist_triangle (spernerWitness hΛ x).1 x.1 p
  linarith

end SpernerExtension

section MainTheorems

/-- Combined form of the **Neighborhood Sperner Lemma (`sperner-variant`)**, yielding both the
general `1 + (ε - ρ') / (1 + (ε - ρ'))` bound and the `ε ≤ 1 / 2` specialization
`1 + 2 / 3 * (ε - ρ')` at the same point `p ∈ unitCube d`, where `ρ' = min ρ (1 / 2)`. -/
theorem neighborhood_sperner_lemma_full {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2)))) ^ d) : ℕ∞) ≤
          (openBallColors χ p ε).encard ∧
        (ε ≤ 1 / 2 →
          (Nat.ceil ((1 + 2 / 3 * (ε - min ρ (1 / 2))) ^ d) : ℕ∞) ≤
            (openBallColors χ p ε).encard) := by
  by_cases hd0 : d = 0
  · subst hd0
    have h0v : (0 : Fin 0 → ℝ) = vertexVec (fun _ : Fin 0 ↦ false) := Subsingleton.elim _ _
    have h0Λ : (0 : Fin 0 → ℝ) ∈ Λ := h0v ▸ hΛ.vertexVec_mem _
    refine ⟨0, zero_mem_unitCube 0, ?_⟩
    have hmem : χ ⟨0, h0Λ⟩ ∈ openBallColors χ 0 ε :=
      (mem_openBallColors_iff χ 0 ε _).mpr ⟨⟨0, h0Λ⟩, Metric.mem_ball_self hε, rfl⟩
    have hpos : (1 : ℕ∞) ≤ (openBallColors χ 0 ε).encard :=
      Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨_, hmem⟩)
    simp only [pow_zero, Nat.ceil_one, Nat.cast_one]
    exact ⟨hpos, fun _ ↦ hpos⟩
  · by_cases hfin : (Set.range χ).Finite
    · by_cases hε_le : ε ≤ min ρ (1 / 2)
      · obtain ⟨p, hp, h1, h2⟩ := neighborhood_sperner_of_le_min hΛ χ hε hε_le
        exact ⟨p, hp, h1, fun _ ↦ h2⟩
      · have hε_gt : min ρ (1 / 2) < ε := lt_of_not_ge hε_le
        have hε' : 0 < ε - min ρ (1 / 2) := sub_pos.mpr hε_gt
        obtain ⟨p, hp, hgen, hhalf⟩ :=
          neighborhood_kkm_lebesgue_full (spernerExtension_isSLKKMColoring hΛ hχ) hε'
        have henc :
            (openBallColors (spernerExtension hΛ χ) p (ε - min ρ (1 / 2))).encard ≤
              (openBallColors χ p ε).encard :=
          Set.encard_le_encard (spernerExtension_openBallColors_subset hΛ χ p ε)
        have hmin_nonneg : 0 ≤ min ρ (1 / 2) := le_min (isProximate_iff.mp hΛ).2.1 (by norm_num)
        refine ⟨p, hp, hgen.trans henc, fun hε_half ↦ ?_⟩
        exact (hhalf (by linarith)).trans henc
    · obtain ⟨t, ht_cov⟩ :=
        (isCompact_unitCube d).elim_finite_subcover
          (fun p : unitCube d ↦ Metric.ball p.1 ε)
          (fun _ ↦ Metric.isOpen_ball)
          (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
      have hrange_sub : Set.range χ ⊆ ⋃ p ∈ t, openBallColors χ p.1 ε := by
        rintro c ⟨x, rfl⟩
        obtain ⟨p, hp_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_cov ((isProximate_iff.mp hΛ).1 x.2))
        exact Set.mem_iUnion₂.mpr ⟨p, hp_mem, (mem_openBallColors_iff χ p.1 ε (χ x)).mpr
          ⟨x, hx_ball, rfl⟩⟩
      have hex_inf : ∃ p ∈ t, (openBallColors χ p.1 ε).Infinite := by
        by_contra hall
        push Not at hall
        have hunion_fin : (⋃ p ∈ t, openBallColors χ p.1 ε).Finite :=
          t.finite_toSet.biUnion fun p hp ↦ hall p hp
        exact hfin (hunion_fin.subset hrange_sub)
      obtain ⟨p, -, hp_inf⟩ := hex_inf
      refine ⟨p.1, p.2, ?_⟩
      rw [hp_inf.encard_eq]
      exact ⟨le_top, fun _ ↦ le_top⟩

/-- **Neighborhood Sperner Lemma (`sperner-variant`)**: for any `ρ`-proximate set `Λ ⊆ [0, 1]^d`,
SLKKM coloring `χ : Λ → C`, and `ε > 0`, there exists `p ∈ unitCube d` whose open `ℓ_∞` `ε`-ball
intersects at least `⌈(1 + (ε - ρ') / (1 + (ε - ρ'))) ^ d⌉₊` distinct colors, where
`ρ' = min ρ (1 / 2)`. -/
theorem neighborhood_sperner_lemma {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2)))) ^ d) : ℕ∞) ≤
        (openBallColors χ p ε).encard := by
  obtain ⟨p, hp, hcard, _⟩ := neighborhood_sperner_lemma_full hΛ hχ hε
  exact ⟨p, hp, hcard⟩

/-- Finset-witness variant of `neighborhood_sperner_lemma`. -/
theorem neighborhood_sperner_lemma_finset {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d, ∃ s : Finset C,
      Nat.ceil ((1 + (ε - min ρ (1 / 2)) / (1 + (ε - min ρ (1 / 2)))) ^ d) ≤ s.card ∧
        ∀ c ∈ s, c ∈ openBallColors χ p ε := by
  obtain ⟨p, hp, hcard⟩ := neighborhood_sperner_lemma hΛ hχ hε
  obtain ⟨u, hu_sub, hu_card⟩ := Set.exists_subset_encard_eq hcard
  have hu_fin : u.Finite := Set.finite_of_encard_eq_coe hu_card
  refine ⟨p, hp, hu_fin.toFinset, ?_, fun c hc ↦ hu_sub ((hu_fin.mem_toFinset).mp hc)⟩
  have h_eq := hu_fin.encard_eq_coe_toFinset_card
  rw [hu_card] at h_eq
  exact (Nat.cast_injective h_eq).le

/-- Specialization of `neighborhood_sperner_lemma` for `ε ≤ 1 / 2` with the cleaner
`1 + 2 / 3 * (ε - min ρ (1 / 2))` base. -/
theorem neighborhood_sperner_lemma_half {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + 2 / 3 * (ε - min ρ (1 / 2))) ^ d) : ℕ∞) ≤
        (openBallColors χ p ε).encard := by
  obtain ⟨p, hp, _, hhalf⟩ := neighborhood_sperner_lemma_full hΛ hχ hε
  exact ⟨p, hp, hhalf hε_half⟩

/-- Tight `2 ^ d` color lower bound for `1 / 2 < ε` achieved at the midpoint
`fun _ ↦ 1 / 2 ∈ unitCube d`. -/
theorem neighborhood_sperner_two_pow {d : ℕ} {C : Type*} {ρ : ℝ} {Λ : Set (Fin d → ℝ)}
    (hΛ : IsProximate Λ ρ) {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {ε : ℝ}
    (hε : 1 / 2 < ε) :
    let p : Fin d → ℝ := fun _ ↦ 1 / 2
    p ∈ unitCube d ∧ (2 ^ d : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  let p : Fin d → ℝ := fun _ ↦ 1 / 2
  have hp_mem : p ∈ unitCube d := mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hp_mem, ?_⟩
  let f : (Fin d → Bool) → C := fun v ↦ χ ⟨vertexVec v, hΛ.vertexVec_mem v⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact hχ.ne_of_onOppositeFaces (onOppositeFaces_vertexVec_of_ne hne) huv
  have hsub : Set.range f ⊆ openBallColors χ p ε := by
    rintro c ⟨v, rfl⟩
    refine (mem_openBallColors_iff χ p ε _).mpr ⟨⟨vertexVec v, hΛ.vertexVec_mem v⟩, ?_, rfl⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
    intro i
    change |vertexVec v i - 1 / 2| < ε
    rw [vertexVec_apply]
    cases v i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num <;> exact hε
  have henc : (Set.range f).encard = (2 ^ d : ℕ∞) := by
    rw [← Set.image_univ, hf_inj.encard_image, Set.finite_univ.encard_eq_coe_toFinset_card,
      Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact henc ▸ Set.encard_le_encard hsub

/-- **Equivalence with the Neighborhood KKM-Lebesgue Theorem
(`equivalence-of-neighborhood-sperner-kkm-lebesgue`)**: specializing `neighborhood_sperner_lemma`
to `Λ = unitCube d` and `ρ = 0` (`isProximate_unitCube_zero d`) recovers
`neighborhood_kkm_lebesgue_theorem`. -/
theorem neighborhood_kkm_lebesgue_of_neighborhood_sperner {d : ℕ} {C : Type*}
    {χ : unitCube d → C} (hχ : IsSLKKMColoring (unitCube d) χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  obtain ⟨p, hp, hcard⟩ := neighborhood_sperner_lemma (isProximate_unitCube_zero d) hχ hε
  have hmin : min (0 : ℝ) (1 / 2) = 0 := min_eq_left (by norm_num)
  rw [hmin, sub_zero] at hcard
  exact ⟨p, hp, hcard⟩

end MainTheorems

end Papers.arxiv_2306_12593
