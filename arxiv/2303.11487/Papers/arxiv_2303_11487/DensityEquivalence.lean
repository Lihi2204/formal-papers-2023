module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11487.Defs

/-!
# Density-Style Orbital Pseudometric, Uniform Equivalence, and Metric Independence

Definitions and equivalence theorems for the density-style mean orbital pseudometric $\widetilde{E}$
on topological dynamical systems $(X, T)$, proved under standard Lean axioms: finite-horizon
permutation mismatch counts (`permMismatchCard`, `minPermMismatchCard`), upper asymptotic
permutation-mismatch density (`upperPermMismatchDensity`), the density-style pseudometric
$\widetilde{E}$ (`meanOrbitalDensityDist`), finite-horizon and asymptotic sandwich inequalities,
uniform equivalence between $\bar{E}$ and $\widetilde{E}$, and topological metric independence of
$\bar{E}$ on compact metrizable spaces.

## Main declarations

* `Papers.arxiv_2303_11487.permMismatchCard`,
  `Papers.arxiv_2303_11487.minPermMismatchCard`,
  `Papers.arxiv_2303_11487.upperPermMismatchDensity`,
  `Papers.arxiv_2303_11487.meanOrbitalDensityDist`,
  `Papers.arxiv_2303_11487.meanOrbitalDensityDist_triangle`.
* `Papers.arxiv_2303_11487.permMismatchCard_sandwich`,
  `Papers.arxiv_2303_11487.minPermMismatchCard_sandwich`,
  `Papers.arxiv_2303_11487.meanOrbitalDist_sandwich`.
* `Papers.arxiv_2303_11487.meanOrbitalDist_uniformEquiv_meanOrbitalDensityDist`,
  `Papers.arxiv_2303_11487.meanOrbitalDist_uniformEquiv_of_compatible_metric`.

## Source correspondence

* `arXiv:2303.11487v1`: Section 3 (`\label{lemma:1}`, and Remark 3.2 on metric independence).
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ENNReal

/-! ### Density-Style Orbital Pseudometric and Uniform Equivalence -/

section MeanOrbitalDensityDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Number of indices `k : Fin n` where `dist (T^[k] x) (T^[σ k] y) > δ`. -/
noncomputable def permMismatchCard (T : X → X) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x y : X) (δ : ℝ) : ℕ :=
  (@Finset.filter (Fin n) (fun k ↦ δ < dist (T^[k.1] x) (T^[(σ k).1] y))
    (Classical.decPred _) Finset.univ).card

theorem permMismatchCard_def (T : X → X) (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : X) (δ : ℝ) :
    permMismatchCard T n σ x y δ =
      (@Finset.filter (Fin n) (fun k ↦ δ < dist (T^[k.1] x) (T^[(σ k).1] y))
        (Classical.decPred _) Finset.univ).card := by rfl

/-- Minimum mismatch count
$\Delta_n(x, y, \delta) = \min_{\sigma \in S_n} \Delta_\sigma(x, y, \delta)$. -/
noncomputable def minPermMismatchCard (T : X → X) (n : ℕ) (x y : X) (δ : ℝ) : ℕ :=
  sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦ permMismatchCard T n σ x y δ)

theorem minPermMismatchCard_def (T : X → X) (n : ℕ) (x y : X) (δ : ℝ) :
    minPermMismatchCard T n x y δ =
      sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦ permMismatchCard T n σ x y δ) := by rfl

/-- Upper asymptotic permutation-mismatch density
$\bar{d}(\Delta(x, y, \delta)) = \limsup_{n \to \infty} \Delta_n(x, y, \delta) / n$. -/
noncomputable def upperPermMismatchDensity (T : X → X) (x y : X) (δ : ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) atTop

theorem upperPermMismatchDensity_def (T : X → X) (x y : X) (δ : ℝ) :
    upperPermMismatchDensity T x y δ =
      limsup (fun n : ℕ ↦ (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) atTop := by rfl

/-- Density-style mean orbital pseudometric
$\widetilde{E}(x, y) = \inf \{ \varepsilon > 0 \mid
\bar{d}(\Delta(x, y, \varepsilon)) < \varepsilon \}$. -/
noncomputable def meanOrbitalDensityDist (T : X → X) (x y : X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ upperPermMismatchDensity T x y ε < ε}

theorem meanOrbitalDensityDist_def (T : X → X) (x y : X) :
    meanOrbitalDensityDist T x y =
      sInf {ε : ℝ | 0 < ε ∧ upperPermMismatchDensity T x y ε < ε} := by rfl

private lemma minPermMismatchCard_le_perm (T : X → X) (n : ℕ) (x y : X) (δ : ℝ)
    (σ : Equiv.Perm (Fin n)) : minPermMismatchCard T n x y δ ≤ permMismatchCard T n σ x y δ :=
  Nat.sInf_le ⟨σ, rfl⟩

private lemma exists_perm_minPermMismatchCard_eq (T : X → X) (n : ℕ) (x y : X) (δ : ℝ) :
    ∃ σ : Equiv.Perm (Fin n), minPermMismatchCard T n x y δ = permMismatchCard T n σ x y δ :=
  let ⟨σ, hσ⟩ := Nat.sInf_mem (s := Set.range fun σ : Equiv.Perm (Fin n) ↦
    permMismatchCard T n σ x y δ) ⟨_, 1, rfl⟩
  ⟨σ, hσ.symm⟩

private lemma mismatchRatio_nonneg (T : X → X) (x y : X) (δ : ℝ) (n : ℕ) :
    0 ≤ (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma mismatchRatio_le_one (T : X → X) (x y : X) (δ : ℝ) (n : ℕ) :
    (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    have hle : minPermMismatchCard T n x y δ ≤ n :=
      (minPermMismatchCard_le_perm T n x y δ 1).trans
        ((Finset.card_le_card (@Finset.filter_subset (Fin n) _ (Classical.decPred _)
          Finset.univ)).trans_eq (by simp))
    exact Nat.cast_le.mpr hle

private lemma isBoundedUnder_mismatchRatio (T : X → X) (x y : X) (δ : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) :=
  isBoundedUnder_of ⟨1, mismatchRatio_le_one T x y δ⟩

private lemma isCoboundedUnder_mismatchRatio (T : X → X) (x y : X) (δ : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Filter.Eventually.of_forall (mismatchRatio_nonneg T x y δ))

/-- Nonnegativity of `upperPermMismatchDensity`. -/
theorem upperPermMismatchDensity_nonneg (T : X → X) (x y : X) (δ : ℝ) :
    0 ≤ upperPermMismatchDensity T x y δ :=
  le_limsup_of_frequently_le (Filter.Frequently.of_forall (mismatchRatio_nonneg T x y δ))
    (isBoundedUnder_mismatchRatio T x y δ)

/-- Upper bound `upperPermMismatchDensity T x y δ ≤ 1`. -/
theorem upperPermMismatchDensity_le_one (T : X → X) (x y : X) (δ : ℝ) :
    upperPermMismatchDensity T x y δ ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_mismatchRatio T x y δ)
    (Filter.Eventually.of_forall (mismatchRatio_le_one T x y δ))

/-- Antitonicity of `upperPermMismatchDensity` in the threshold `δ`. -/
theorem upperPermMismatchDensity_anti (T : X → X) (x y : X) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    upperPermMismatchDensity T x y δ₂ ≤ upperPermMismatchDensity T x y δ₁ := by
  refine limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right ?_
    (Nat.cast_nonneg n)) (isCoboundedUnder_mismatchRatio T x y δ₂)
    (isBoundedUnder_mismatchRatio T x y δ₁)
  obtain ⟨σ, hσ⟩ := exists_perm_minPermMismatchCard_eq T n x y δ₁
  refine Nat.cast_le.mpr ((minPermMismatchCard_le_perm T n x y δ₂ σ).trans (hσ ▸ ?_))
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hδ.trans_lt hk.2⟩

/-- Symmetry of `upperPermMismatchDensity`. -/
theorem upperPermMismatchDensity_comm (T : X → X) (x y : X) (δ : ℝ) :
    upperPermMismatchDensity T x y δ = upperPermMismatchDensity T y x δ := by
  have hcard : ∀ (n : ℕ) (a b : X) (σ : Equiv.Perm (Fin n)),
      permMismatchCard T n σ a b δ = permMismatchCard T n σ⁻¹ b a δ := fun n a b σ ↦ by
    classical
    refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hinv : σ⁻¹ (σ k) = k := by simp
      rw [hinv, dist_comm]; exact hk
    · intro j hj
      have hinv : σ (σ⁻¹ j) = j := by simp
      refine ⟨σ⁻¹ j, ?_, hinv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hinv, dist_comm]; exact hj
  have hmin : ∀ n, minPermMismatchCard T n x y δ = minPermMismatchCard T n y x δ := fun n ↦ by
    obtain ⟨σ₁, hσ₁⟩ := exists_perm_minPermMismatchCard_eq T n x y δ
    obtain ⟨σ₂, hσ₂⟩ := exists_perm_minPermMismatchCard_eq T n y x δ
    exact le_antisymm
      (hσ₂ ▸ hcard n y x σ₂ ▸ minPermMismatchCard_le_perm T n x y δ σ₂⁻¹)
      (hσ₁ ▸ hcard n x y σ₁ ▸ minPermMismatchCard_le_perm T n y x δ σ₁⁻¹)
  simp only [upperPermMismatchDensity_def, hmin]

private lemma orbitalDensitySet_bddBelow (T : X → X) (x y : X) :
    BddBelow {ε : ℝ | 0 < ε ∧ upperPermMismatchDensity T x y ε < ε} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonnegativity of `meanOrbitalDensityDist`. -/
theorem meanOrbitalDensityDist_nonneg (T : X → X) (x y : X) :
    0 ≤ meanOrbitalDensityDist T x y :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Upper bound `meanOrbitalDensityDist T x y ≤ 1`. -/
theorem meanOrbitalDensityDist_le_one (T : X → X) (x y : X) :
    meanOrbitalDensityDist T x y ≤ 1 :=
  le_of_forall_pos_le_add fun ε hε ↦ csInf_le (orbitalDensitySet_bddBelow T x y)
    ⟨by linarith, (upperPermMismatchDensity_le_one T x y (1 + ε)).trans_lt (by linarith)⟩

/-- Upper bound for `meanOrbitalDensityDist` from a mismatch-density witness. -/
theorem meanOrbitalDensityDist_le_of_upperPermMismatchDensity_lt {T : X → X} {x y : X} {δ : ℝ}
    (hδ : 0 < δ) (hd : upperPermMismatchDensity T x y δ < δ) :
    meanOrbitalDensityDist T x y ≤ δ :=
  csInf_le (orbitalDensitySet_bddBelow T x y) ⟨hδ, hd⟩

private lemma exists_upperPermMismatchDensity_lt_of_lt {T : X → X} {x y : X} {r : ℝ}
    (hr : meanOrbitalDensityDist T x y < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ upperPermMismatchDensity T x y δ < δ :=
  let ⟨δ, ⟨hδ0, hδd⟩, hδr⟩ := (csInf_lt_iff (orbitalDensitySet_bddBelow T x y)
    ⟨2, by norm_num, (upperPermMismatchDensity_le_one T x y 2).trans_lt (by norm_num)⟩).mp hr
  ⟨δ, hδ0, hδr, hδd⟩

/-- Strict threshold implication: `meanOrbitalDensityDist T x y < ε` implies
`upperPermMismatchDensity T x y ε < ε`. -/
theorem upperPermMismatchDensity_lt_of_meanOrbitalDensityDist_lt {T : X → X} {x y : X} {ε : ℝ}
    (h : meanOrbitalDensityDist T x y < ε) : upperPermMismatchDensity T x y ε < ε := by
  obtain ⟨δ, _, hδε, hδd⟩ := exists_upperPermMismatchDensity_lt_of_lt h
  exact (upperPermMismatchDensity_anti T x y hδε.le).trans_lt (hδd.trans hδε)

/-- Self-distance vanishes for `meanOrbitalDensityDist`. -/
@[simp, grind =]
theorem meanOrbitalDensityDist_self (T : X → X) (x : X) : meanOrbitalDensityDist T x x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (meanOrbitalDensityDist_nonneg T x x)
  rw [zero_add]
  refine meanOrbitalDensityDist_le_of_upperPermMismatchDensity_lt hε ?_
  have hmin0 : ∀ n, minPermMismatchCard T n x x ε = 0 := fun n ↦
    Nat.eq_zero_of_le_zero <| (minPermMismatchCard_le_perm T n x x ε 1).trans_eq (by
      simp [permMismatchCard_def, not_lt.mpr hε.le])
  simpa [upperPermMismatchDensity_def, hmin0] using hε

/-- Symmetry of `meanOrbitalDensityDist`. -/
theorem meanOrbitalDensityDist_comm (T : X → X) (x y : X) :
    meanOrbitalDensityDist T x y = meanOrbitalDensityDist T y x := by
  simp only [meanOrbitalDensityDist_def, upperPermMismatchDensity_comm]

/-- Triangle inequality for `meanOrbitalDensityDist`. -/
theorem meanOrbitalDensityDist_triangle (T : X → X) (x y z : X) :
    meanOrbitalDensityDist T x z ≤
      meanOrbitalDensityDist T x y + meanOrbitalDensityDist T y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁0, hδ₁lt, hδ₁d⟩ := exists_upperPermMismatchDensity_lt_of_lt
    (lt_add_of_pos_right (meanOrbitalDensityDist T x y) (half_pos hε))
  obtain ⟨δ₂, hδ₂0, hδ₂lt, hδ₂d⟩ := exists_upperPermMismatchDensity_lt_of_lt
    (lt_add_of_pos_right (meanOrbitalDensityDist T y z) (half_pos hε))
  have hcard_le : ∀ n : ℕ, minPermMismatchCard T n x z (δ₁ + δ₂) ≤
      minPermMismatchCard T n x y δ₁ + minPermMismatchCard T n y z δ₂ := fun n ↦ by
    classical
    obtain ⟨σ, hσ⟩ := exists_perm_minPermMismatchCard_eq T n x y δ₁
    obtain ⟨τ, hτ⟩ := exists_perm_minPermMismatchCard_eq T n y z δ₂
    rw [hσ, hτ]
    refine (minPermMismatchCard_le_perm T n x z (δ₁ + δ₂) (σ.trans τ)).trans ?_
    let A := @Finset.filter (Fin n) (fun k ↦ δ₁ < dist (T^[k.1] x) (T^[(σ k).1] y))
      (Classical.decPred _) Finset.univ
    let B := @Finset.filter (Fin n) (fun k ↦ δ₂ < dist (T^[(σ k).1] y) (T^[(τ (σ k)).1] z))
      (Classical.decPred _) Finset.univ
    let C := @Finset.filter (Fin n) (fun k ↦ δ₁ + δ₂ < dist (T^[k.1] x) (T^[(τ (σ k)).1] z))
      (Classical.decPred _) Finset.univ
    have hsub : C ⊆ A ∪ B := fun k hk ↦ by
      simp only [C, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hnot; push Not at hnot
      linarith [dist_triangle (T^[k.1] x) (T^[(σ k).1] y) (T^[(τ (σ k)).1] z)]
    have hB_card : B.card = permMismatchCard T n τ y z δ₂ :=
      Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk)
        (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ by
          have hinv : σ (σ⁻¹ j) = j := by simp
          refine ⟨σ⁻¹ j, ?_, hinv⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [hinv]
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le A B)).trans_eq
      (by rw [hB_card]; rfl)
  have hdens : upperPermMismatchDensity T x z (δ₁ + δ₂) < δ₁ + δ₂ :=
    ((limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ by
      rw [Pi.add_apply, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le n) (Nat.cast_nonneg n))
      (isCoboundedUnder_mismatchRatio T x z (δ₁ + δ₂))
      (isBoundedUnder_le_add (isBoundedUnder_mismatchRatio T x y δ₁)
        (isBoundedUnder_mismatchRatio T y z δ₂))).trans
      (limsup_add_le (isBoundedUnder_of ⟨0, mismatchRatio_nonneg T x y δ₁⟩)
        (isBoundedUnder_mismatchRatio T x y δ₁) (isCoboundedUnder_mismatchRatio T y z δ₂)
        (isBoundedUnder_mismatchRatio T y z δ₂))).trans_lt (add_lt_add hδ₁d hδ₂d)
  linarith [meanOrbitalDensityDist_le_of_upperPermMismatchDensity_lt (add_pos hδ₁0 hδ₂0) hdens]

/-- Finite-horizon permutation sandwich inequality: for any `σ : Equiv.Perm (Fin n)` and `δ : ℝ`,
`δ * Δ_σ ≤ ∑ k, d(T^k x, T^{σ k} y) ≤ D * Δ_σ + δ * (n - Δ_σ)`. -/
theorem permMismatchCard_sandwich [BoundedSpace X] (T : X → X) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x y : X) (δ : ℝ) :
    δ * (permMismatchCard T n σ x y δ : ℝ) ≤
        ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) ∧
      ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) ≤
        Metric.diam (Set.univ : Set X) * (permMismatchCard T n σ x y δ : ℝ) +
          δ * ((n - permMismatchCard T n σ x y δ : ℕ) : ℝ) := by
  classical
  set S := @Finset.filter (Fin n) (fun k ↦ δ < dist (T^[k.1] x) (T^[(σ k).1] y))
    (Classical.decPred _) Finset.univ
  set U := (Finset.univ : Finset (Fin n)) \ S
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  have hScard : S.card = permMismatchCard T n σ x y δ := rfl
  have hUcard : U.card = n - permMismatchCard T n σ x y δ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  refine ⟨?_, ?_⟩
  · calc δ * (permMismatchCard T n σ x y δ : ℝ)
        = ∑ _k ∈ S, δ := by rw [Finset.sum_const, nsmul_eq_mul, hScard, mul_comm]
      _ ≤ ∑ k ∈ S, dist (T^[k.1] x) (T^[(σ k).1] y) :=
          Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      _ ≤ ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ dist_nonneg
  · rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S),
      Finset.sum_union disjoint_sdiff_self_right]
    refine add_le_add
      ((Finset.sum_le_sum fun _ _ ↦
        Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hScard, mul_comm]))
      ((Finset.sum_le_sum fun k hk ↦ not_lt.mp fun hlt ↦
        (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hUcard, mul_comm]))

/-- Finite-horizon optimal sandwich inequality bounding `meanOrbitalDistN T n x y` from below and
above in terms of `minPermMismatchCard T n x y δ / n`. -/
theorem minPermMismatchCard_sandwich [BoundedSpace X] (T : X → X) {n : ℕ} (hn : 1 ≤ n)
    (x y : X) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * ((minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) ≤ meanOrbitalDistN T n x y ∧
      meanOrbitalDistN T n x y ≤
        Metric.diam (Set.univ : Set X) * ((minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) +
          δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_meanOrbitalDistN_eq T hn x y
    rw [hσ, show δ * ((minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) =
      (n : ℝ)⁻¹ * (δ * (minPermMismatchCard T n x y δ : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (minPermMismatchCard_le_perm T n x y δ σ)) hδ).trans
      (permMismatchCard_sandwich T n σ x y δ).1) (inv_nonneg.mpr hn_pos.le)
  · obtain ⟨σ, hσ⟩ := exists_perm_minPermMismatchCard_eq T n x y δ
    refine (meanOrbitalDistN_le_perm T n x y σ).trans ?_
    have hsub_le : ((n - permMismatchCard T n σ x y δ : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    calc (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y)
        ≤ (n : ℝ)⁻¹ * (Metric.diam (Set.univ : Set X) * (permMismatchCard T n σ x y δ : ℝ) +
            δ * ((n - permMismatchCard T n σ x y δ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (permMismatchCard_sandwich T n σ x y δ).2
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * (Metric.diam (Set.univ : Set X) * (permMismatchCard T n σ x y δ : ℝ) +
            δ * (n : ℝ)) := by gcongr
      _ = Metric.diam (Set.univ : Set X) * ((minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)) +
            δ := by
          rw [← hσ]; field_simp [hn_pos.ne']

/-- Asymptotic sandwich inequality:
`δ * upperPermMismatchDensity T x y δ ≤ meanOrbitalDist T x y` and
`meanOrbitalDist T x y ≤ Metric.diam Set.univ * upperPermMismatchDensity T x y δ + δ`. -/
theorem meanOrbitalDist_sandwich [BoundedSpace X] (T : X → X) (x y : X) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * upperPermMismatchDensity T x y δ ≤ meanOrbitalDist T x y ∧
      meanOrbitalDist T x y ≤
        Metric.diam (Set.univ : Set X) * upperPermMismatchDensity T x y δ + δ := by
  rw [meanOrbitalDist_def]
  let u : ℕ → ℝ := fun n ↦ (minPermMismatchCard T n x y δ : ℝ) / (n : ℝ)
  set D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hu_nn : ∀ n, 0 ≤ u n := mismatchRatio_nonneg T x y δ
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_mismatchRatio T x y δ
  refine ⟨?_, ?_⟩
  · have hmul : δ * upperPermMismatchDensity T x y δ ≤ limsup (fun n ↦ δ * u n) atTop := by
      simpa [upperPermMismatchDensity_def, u, liminf_const, Pi.mul_def, mul_comm] using
        le_limsup_mul (f := atTop) (u := u) (v := fun _ ↦ δ) (Filter.Frequently.of_forall hu_nn)
          hu_bdd (Filter.Eventually.of_forall fun _ ↦ hδ) isBoundedUnder_const
    exact hmul.trans (limsup_le_limsup
      ((eventually_ge_atTop 1).mono fun n hn ↦ (minPermMismatchCard_sandwich T hn x y hδ).1)
      (isCoboundedUnder_le_of_eventually_le atTop
        (Filter.Eventually.of_forall fun n ↦ mul_nonneg hδ (hu_nn n)))
      (isBoundedUnder_meanOrbitalDistN T x y))
  · have hbdd_Du : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ D * u n) :=
      isBoundedUnder_of ⟨D * 1, fun n ↦
        mul_le_mul_of_nonneg_left (mismatchRatio_le_one T x y δ n) hD⟩
    have hle1 : limsup (fun n ↦ meanOrbitalDistN T n x y) atTop ≤
        limsup (fun n ↦ D * u n + δ) atTop :=
      limsup_le_limsup ((eventually_ge_atTop 1).mono fun n hn ↦
        (minPermMismatchCard_sandwich T hn x y hδ).2) (isCoboundedUnder_meanOrbitalDistN T x y)
        (isBoundedUnder_le_add hbdd_Du isBoundedUnder_const)
    have hadd : limsup (fun n ↦ D * u n + δ) atTop ≤ limsup (fun n ↦ D * u n) atTop + δ := by
      simpa [limsup_const, Pi.add_def] using limsup_add_le (f := atTop) (u := fun n ↦ D * u n)
        (v := fun _ ↦ δ) (isBoundedUnder_of ⟨0, fun n ↦ mul_nonneg hD (hu_nn n)⟩) hbdd_Du
        (isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun _ ↦ hδ))
        isBoundedUnder_const
    have hmul : limsup (fun n ↦ D * u n) atTop ≤ D * upperPermMismatchDensity T x y δ := by
      simpa [upperPermMismatchDensity_def, u, limsup_const, Pi.mul_def] using
        limsup_mul_le (f := atTop) (u := fun _ ↦ D) (v := u)
          (Filter.Frequently.of_forall fun _ ↦ hD) isBoundedUnder_const
          (Filter.Eventually.of_forall hu_nn) hu_bdd
    exact hle1.trans (hadd.trans (add_le_add_left hmul δ))

/-- **Uniform equivalence between $\bar{E}$ and $\widetilde{E}$**: on any bounded pseudometric space
`(X, d)` and any map `T : X → X`, `meanOrbitalDist T` and `meanOrbitalDensityDist T` are uniformly
equivalent. -/
theorem meanOrbitalDist_uniformEquiv_meanOrbitalDensityDist [BoundedSpace X] (T : X → X) :
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X,
        meanOrbitalDist T x y < δ → meanOrbitalDensityDist T x y < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X,
        meanOrbitalDensityDist T x y < δ → meanOrbitalDist T x y < ε) := by
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · refine ⟨(ε / 2) ^ 2, sq_pos_of_pos (half_pos hε), fun x y hxy ↦ ?_⟩
    have hhalf : 0 < ε / 2 := half_pos hε
    have hlt : upperPermMismatchDensity T x y (ε / 2) < ε / 2 :=
      lt_of_mul_lt_mul_left ((meanOrbitalDist_sandwich T x y hhalf.le).1.trans_lt
        (by rwa [sq] at hxy)) hhalf.le
    exact (meanOrbitalDensityDist_le_of_upperPermMismatchDensity_lt hhalf hlt).trans_lt
      (half_lt_self hε)
  · set D : ℝ := Metric.diam (Set.univ : Set X)
    have h1D : 0 < 1 + D := by linarith [Metric.diam_nonneg (s := (Set.univ : Set X))]
    refine ⟨ε / (1 + D), div_pos hε h1D, fun x y hxy ↦ ?_⟩
    obtain ⟨δ, hδ0, hδlt, hδd⟩ := exists_upperPermMismatchDensity_lt_of_lt hxy
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    have hbound : D * upperPermMismatchDensity T x y δ + δ ≤ (1 + D) * δ := by
      nlinarith [mul_le_mul_of_nonneg_left hδd.le hD_nn]
    exact (meanOrbitalDist_sandwich T x y hδ0.le).2.trans_lt (hbound.trans_lt
      ((mul_lt_mul_of_pos_left hδlt h1D).trans_eq (mul_div_cancel₀ ε h1D.ne')))

end MeanOrbitalDensityDist

section MetricIndependence

/-- **Metric independence of $\bar{E}$**: if two metrics `m₁` and `m₂` induce the same topology on
a compact space `X`, then the induced mean orbital pseudometrics are uniformly equivalent. -/
theorem meanOrbitalDist_uniformEquiv_of_compatible_metric {X : Type*}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (T : X → X) :
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X,
        @meanOrbitalDist X m₁.toPseudoMetricSpace T x y < δ →
          @meanOrbitalDist X m₂.toPseudoMetricSpace T x y < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X,
        @meanOrbitalDist X m₂.toPseudoMetricSpace T x y < δ →
          @meanOrbitalDist X m₁.toPseudoMetricSpace T x y < ε) := by
  have hcomp₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace := htop ▸ hcomp
  have hone_dir : ∀ (a b : MetricSpace X),
      a.toUniformSpace.toTopologicalSpace = b.toUniformSpace.toTopologicalSpace →
      @CompactSpace X a.toUniformSpace.toTopologicalSpace →
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X,
        @meanOrbitalDist X a.toPseudoMetricSpace T x y < δ →
          @meanOrbitalDist X b.toPseudoMetricSpace T x y < ε := by
    intro a b hab hca ε hε
    have hcb : @CompactSpace X b.toUniformSpace.toTopologicalSpace := hab ▸ hca
    have hbdd_a : @BoundedSpace X a.toPseudoMetricSpace.toBornology := by
      let _ : MetricSpace X := a; exact ⟨isCompact_univ.isBounded⟩
    have hbdd_b : @BoundedSpace X b.toPseudoMetricSpace.toBornology := by
      let _ : MetricSpace X := b; exact ⟨isCompact_univ.isBounded⟩
    obtain ⟨η, hη, hE_of_dens⟩ :=
      (@meanOrbitalDist_uniformEquiv_meanOrbitalDensityDist X b.toPseudoMetricSpace hbdd_b T).2
        ε hε
    have hid_uc : @UniformContinuous X X a.toUniformSpace b.toUniformSpace id :=
      @CompactSpace.uniformContinuous_of_continuous X X a.toUniformSpace b.toUniformSpace hca _
        (by rw [hab]; exact continuous_id)
    obtain ⟨γ, hγ, hγ_uc⟩ :=
      (@Metric.uniformContinuous_iff X X a.toPseudoMetricSpace b.toPseudoMetricSpace id).mp
        hid_uc (η / 2) (half_pos hη)
    set r : ℝ := min (γ / 2) (η / 2)
    have hr : 0 < r := lt_min (half_pos hγ) (half_pos hη)
    obtain ⟨δ, hδ, hdens_of_E⟩ :=
      (@meanOrbitalDist_uniformEquiv_meanOrbitalDensityDist X a.toPseudoMetricSpace hbdd_a T).1 r hr
    refine ⟨δ, hδ, fun x y hxy ↦ hE_of_dens x y ?_⟩
    have hda : @upperPermMismatchDensity X a.toPseudoMetricSpace T x y r < r :=
      @upperPermMismatchDensity_lt_of_meanOrbitalDensityDist_lt X a.toPseudoMetricSpace T x y r
        (hdens_of_E x y hxy)
    have hmono_n : ∀ n : ℕ, @minPermMismatchCard X b.toPseudoMetricSpace T n x y (η / 2) ≤
        @minPermMismatchCard X a.toPseudoMetricSpace T n x y r := fun n ↦ by
      obtain ⟨σ, hσ⟩ := @exists_perm_minPermMismatchCard_eq X a.toPseudoMetricSpace T n x y r
      rw [hσ]
      refine (@minPermMismatchCard_le_perm X b.toPseudoMetricSpace T n x y (η / 2) σ).trans
        (Finset.card_le_card fun k hk ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hnot; push Not at hnot
      have hlt_γ : @dist X a.toDist (T^[k.1] x) (T^[(σ k).1] y) < γ :=
        hnot.trans_lt ((min_le_left (γ / 2) (η / 2)).trans_lt (half_lt_self hγ))
      exact hk.not_ge (hγ_uc hlt_γ).le
    have hdb : @upperPermMismatchDensity X b.toPseudoMetricSpace T x y (η / 2) ≤
        @upperPermMismatchDensity X a.toPseudoMetricSpace T x y r :=
      limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmono_n n)) (Nat.cast_nonneg n))
        (@isCoboundedUnder_mismatchRatio X b.toPseudoMetricSpace T x y (η / 2))
        (@isBoundedUnder_mismatchRatio X a.toPseudoMetricSpace T x y r)
    exact (@meanOrbitalDensityDist_le_of_upperPermMismatchDensity_lt X b.toPseudoMetricSpace
      T x y (η / 2) (half_pos hη) (hdb.trans_lt (hda.trans_le (min_le_right _ _)))).trans_lt
      (half_lt_self hη)
  exact ⟨hone_dir m₁ m₂ htop hcomp, hone_dir m₂ m₁ htop.symm hcomp₂⟩

end MetricIndependence

end Papers.arxiv_2303_11487

end
