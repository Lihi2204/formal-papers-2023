module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.SphereRotation
public import Papers.arxiv_2301_06414.TangentSpan

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Incidence Partition, Extremal Tangency Function $\Theta$, and Cleared-Denominator Lift Polynomial

Formalizes the incidence partition subsets (`liftedIncidencePairsOnZeroLocus`, `spheresOnZeroLocus`,
`spheresNotOnZeroLocus`), the extremal tangency count function `Theta`, and the
cleared-denominator polynomial `clearedLiftPoly` from Section 3.1 of Conrad Crowley and Marco
Vitturi, *A conditional bound on sphere tangencies in all dimensions* (`arXiv:2301.06414`).

## Main declarations

* **Incidence partition sets**:
  `liftedIncidencePairsOnZeroLocus`, `liftedIncidencePairsOnZeroLocus_def`,
  `mem_liftedIncidencePairsOnZeroLocus_iff`, `liftedIncidencePairsOnZeroLocus_subset`,
  `spheresOnZeroLocus`, `spheresOnZeroLocus_def`, `mem_spheresOnZeroLocus_iff`,
  `spheresOnZeroLocus_subset`, `spheresNotOnZeroLocus`, `spheresNotOnZeroLocus_def`,
  `mem_spheresNotOnZeroLocus_iff`, `card_spheresNotOnZeroLocus_add_card_spheresOnZeroLocus`,
  `liftedIncidencePairs_spheresOnZeroLocus_subset`,
  `disjoint_sdiff_liftedIncidencePairsOnZeroLocus`, `card_liftedIncidencePairs_eq_sdiff_add`,
  `disjoint_sdiff_liftedIncidencePairs_spheresOnZeroLocus`,
  `card_liftedIncidencePairsOnZeroLocus_eq_sdiff_add`.
* **Extremal function `Theta`**:
  `Theta`, `theta_def`, `theta_eq_sSup`, `bddAbove_theta_set`, `nonempty_theta_set`,
  `theta_nonneg_and_le_sq`, `card_tangentPairs_le_theta`, `theta_eq_sSup_liftedIncidencePairs`.
* **Cleared-denominator polynomial `clearedLiftPoly`**:
  `clearedLiftPoly`, `clearedLiftPoly_def`, `totalDegree_clearedLiftPoly_le`,
  `eval_clearedLiftPoly_of_mem_betaLift`, `isAlgebraicSubvarietyOfDegree_clearedLiftPoly`.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial

/-! ### Coordinate splitting helpers -/

section CoordHelpers

private def xySumEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n ⊕ Fin (n - 1) ≃ Fin (2 * n - 1) where
  toFun := Sum.elim (xIdx hn) (yIdx hn)
  invFun k := if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv s := by
    rcases s with i | j <;> dsimp
    · simp [i.isLt]
    · have hlt : ¬ n + j.1 < n := by omega
      simp [hlt]
  right_inv k := by
    dsimp; split_ifs with h <;> ext <;> simp; omega

private lemma sum_xy_split {n : ℕ} {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n)
    (f : Fin (2 * n - 1) → M) :
    ∑ k : Fin (2 * n - 1), f k =
      (∑ i : Fin n, f (xIdx hn i)) + ∑ j : Fin (n - 1), f (yIdx hn j) := by
  rw [← Equiv.sum_comp (xySumEquiv hn) f, Fintype.sum_sum_type]; rfl

private lemma prod_xy_split {n : ℕ} {M : Type*} [CommMonoid M] (hn : 1 ≤ n)
    (f : Fin (2 * n - 1) → M) :
    ∏ k : Fin (2 * n - 1), f k =
      (∏ i : Fin n, f (xIdx hn i)) * ∏ j : Fin (n - 1), f (yIdx hn j) := by
  rw [← Equiv.prod_comp (xySumEquiv hn) f, Fintype.prod_sum_type]; rfl

end CoordHelpers

/-! ### Incidence partition sets and extremal function `Theta` -/

section IncidencePartitionAndTheta

variable {n : ℕ}

/-- The finset `I_{Z(P)}(𝒞)` of ordered distinct incident pairs `(β₁, β₂)` in
`liftedIncidencePairs hn 𝒞` whose intersection meets `{z | eval z P = 0}`. -/
noncomputable def liftedIncidencePairsOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    Finset (Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ)) := by
  classical exact (liftedIncidencePairs hn 𝒞).filter fun p ↦ ∃ z ∈ p.1 ∩ p.2, eval z P = 0

/-- Definitional membership characterization of `liftedIncidencePairsOnZeroLocus`. -/
theorem liftedIncidencePairsOnZeroLocus_def (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    ∀ p, p ∈ liftedIncidencePairsOnZeroLocus hn 𝒞 P ↔
      p ∈ liftedIncidencePairs hn 𝒞 ∧ ∃ z ∈ p.1 ∩ p.2, eval z P = 0 := by
  classical intro p; rw [liftedIncidencePairsOnZeroLocus, Finset.mem_filter]

@[simp, grind =]
theorem mem_liftedIncidencePairsOnZeroLocus_iff (hn : 1 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ}
    {p : Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ)} :
    p ∈ liftedIncidencePairsOnZeroLocus hn 𝒞 P ↔
      p ∈ liftedIncidencePairs hn 𝒞 ∧ ∃ z ∈ p.1 ∩ p.2, eval z P = 0 :=
  liftedIncidencePairsOnZeroLocus_def hn 𝒞 P p

/-- Every pair in `liftedIncidencePairsOnZeroLocus hn 𝒞 P` belongs to
`liftedIncidencePairs hn 𝒞`. -/
theorem liftedIncidencePairsOnZeroLocus_subset (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    liftedIncidencePairsOnZeroLocus hn 𝒞 P ⊆ liftedIncidencePairs hn 𝒞 := fun _ hp ↦
  (mem_liftedIncidencePairsOnZeroLocus_iff hn).mp hp |>.1

/-- The subcollection `𝒞_{Z(P)}` of spheres `σ ∈ 𝒞` whose lifted variety `betaLift hn σ` is
contained in `{z | eval z P = 0}`. -/
noncomputable def spheresOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    Finset (Sphere (EuclideanSpace ℝ (Fin n))) := by
  classical exact 𝒞.filter fun σ ↦ betaLift hn σ ⊆ {z | eval z P = 0}

/-- Definitional membership characterization of `spheresOnZeroLocus`. -/
theorem spheresOnZeroLocus_def (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    ∀ σ, σ ∈ spheresOnZeroLocus hn 𝒞 P ↔ σ ∈ 𝒞 ∧ betaLift hn σ ⊆ {z | eval z P = 0} := by
  classical intro σ; rw [spheresOnZeroLocus, Finset.mem_filter]

@[simp, grind =]
theorem mem_spheresOnZeroLocus_iff (hn : 1 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ}
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} :
    σ ∈ spheresOnZeroLocus hn 𝒞 P ↔ σ ∈ 𝒞 ∧ betaLift hn σ ⊆ {z | eval z P = 0} :=
  spheresOnZeroLocus_def hn 𝒞 P σ

/-- `spheresOnZeroLocus hn 𝒞 P` is a subcollection of `𝒞`. -/
theorem spheresOnZeroLocus_subset (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    spheresOnZeroLocus hn 𝒞 P ⊆ 𝒞 := fun _ hσ ↦
  (mem_spheresOnZeroLocus_iff hn).mp hσ |>.1

/-- The complement `𝒞 \ 𝒞_{Z(P)}` of spheres in `𝒞` not lying in `spheresOnZeroLocus hn 𝒞 P`. -/
noncomputable def spheresNotOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    Finset (Sphere (EuclideanSpace ℝ (Fin n))) := by
  classical exact 𝒞 \ spheresOnZeroLocus hn 𝒞 P

/-- Definitional membership characterization of `spheresNotOnZeroLocus`. -/
theorem spheresNotOnZeroLocus_def (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    ∀ σ, σ ∈ spheresNotOnZeroLocus hn 𝒞 P ↔
      σ ∈ 𝒞 ∧ σ ∉ spheresOnZeroLocus hn 𝒞 P := by
  classical intro σ; rw [spheresNotOnZeroLocus, Finset.mem_sdiff]

@[simp, grind =]
theorem mem_spheresNotOnZeroLocus_iff (hn : 1 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ}
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} :
    σ ∈ spheresNotOnZeroLocus hn 𝒞 P ↔
      σ ∈ 𝒞 ∧ σ ∉ spheresOnZeroLocus hn 𝒞 P :=
  spheresNotOnZeroLocus_def hn 𝒞 P σ

/-- Partition cardinality identity `|𝒞 \ 𝒞_{Z(P)}| + |𝒞_{Z(P)}| = |𝒞|`. -/
theorem card_spheresNotOnZeroLocus_add_card_spheresOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    (spheresNotOnZeroLocus hn 𝒞 P).card + (spheresOnZeroLocus hn 𝒞 P).card = 𝒞.card := by
  classical exact Finset.card_sdiff_add_card_eq_card (spheresOnZeroLocus_subset hn 𝒞 P)

/-- Every incidence pair among lifted spheres in `spheresOnZeroLocus hn 𝒞 P` lies on `Z(P)`. -/
theorem liftedIncidencePairs_spheresOnZeroLocus_subset (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    liftedIncidencePairs hn (spheresOnZeroLocus hn 𝒞 P) ⊆
      liftedIncidencePairsOnZeroLocus hn 𝒞 P := by
  rintro ⟨B₁, B₂⟩ hp
  rw [mem_liftedIncidencePairs_iff hn] at hp
  rcases hp with ⟨h1, h2, hne, ⟨z, hz⟩⟩
  obtain ⟨σ₁, hσ₁, rfl⟩ := (mem_liftedFinset_iff hn).mp h1
  obtain ⟨σ₂, hσ₂, rfl⟩ := (mem_liftedFinset_iff hn).mp h2
  rw [mem_spheresOnZeroLocus_iff hn] at hσ₁ hσ₂
  rw [mem_liftedIncidencePairsOnZeroLocus_iff hn, mem_liftedIncidencePairs_iff hn]
  exact ⟨⟨(mem_liftedFinset_iff hn).mpr ⟨σ₁, hσ₁.1, rfl⟩,
    (mem_liftedFinset_iff hn).mpr ⟨σ₂, hσ₂.1, rfl⟩, hne, ⟨z, hz⟩⟩, z, hz, hσ₁.2 hz.1⟩

/-- `I₁ = I(𝒞) \ I_{Z(P)}(𝒞)` and `I₂ = I_{Z(P)}(𝒞)` are disjoint. -/
theorem disjoint_sdiff_liftedIncidencePairsOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    Disjoint (liftedIncidencePairs hn 𝒞 \ liftedIncidencePairsOnZeroLocus hn 𝒞 P)
      (liftedIncidencePairsOnZeroLocus hn 𝒞 P) :=
  disjoint_sdiff_self_left

/-- Cardinality decomposition `|I(𝒞)| = |I₁| + |I₂|`. -/
theorem card_liftedIncidencePairs_eq_sdiff_add (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    (liftedIncidencePairs hn 𝒞).card =
      (liftedIncidencePairs hn 𝒞 \ liftedIncidencePairsOnZeroLocus hn 𝒞 P).card +
        (liftedIncidencePairsOnZeroLocus hn 𝒞 P).card :=
  (Finset.card_sdiff_add_card_eq_card (liftedIncidencePairsOnZeroLocus_subset hn 𝒞 P)).symm

/-- `I₃ = I_{Z(P)}(𝒞) \ I(𝒞_{Z(P)})` and `I₄ = I(𝒞_{Z(P)})` are disjoint. -/
theorem disjoint_sdiff_liftedIncidencePairs_spheresOnZeroLocus (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    Disjoint (liftedIncidencePairsOnZeroLocus hn 𝒞 P \
        liftedIncidencePairs hn (spheresOnZeroLocus hn 𝒞 P))
      (liftedIncidencePairs hn (spheresOnZeroLocus hn 𝒞 P)) :=
  disjoint_sdiff_self_left

/-- Cardinality decomposition `|I₂| = |I₃| + |I₄|`. -/
theorem card_liftedIncidencePairsOnZeroLocus_eq_sdiff_add (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    (liftedIncidencePairsOnZeroLocus hn 𝒞 P).card =
      (liftedIncidencePairsOnZeroLocus hn 𝒞 P \
          liftedIncidencePairs hn (spheresOnZeroLocus hn 𝒞 P)).card +
        (liftedIncidencePairs hn (spheresOnZeroLocus hn 𝒞 P)).card :=
  (Finset.card_sdiff_add_card_eq_card
    (liftedIncidencePairs_spheresOnZeroLocus_subset hn 𝒞 P)).symm

/-- The extremal tangency count `Θ(D, B, M)` over finite positive-radius `(B, D)`-non-degenerate
sphere collections in `ℝⁿ` of cardinality at most `M` (guarded to `0` for `M < 0`). -/
noncomputable def Theta (n : ℕ) (D B M : ℝ) : ℝ :=
  if 0 ≤ M then
    sSup ((fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
        ((tangentPairs 𝒞).card : ℝ)) ''
      {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M})
  else 0

/-- Definitional formula for `Papers.arxiv_2301_06414.Theta`. -/
theorem theta_def (n : ℕ) (D B M : ℝ) :
    Theta n D B M =
      if 0 ≤ M then
        sSup ((fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
            ((tangentPairs 𝒞).card : ℝ)) ''
          {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M})
      else 0 := by unfold Theta; rfl

/-- For `0 ≤ M`, `Theta n D B M` equals the `sSup` over collections of size at most `M`. -/
theorem theta_eq_sSup (n : ℕ) (D B : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Theta n D B M =
      sSup ((fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
          ((tangentPairs 𝒞).card : ℝ)) ''
        {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M}) := by
  rw [theta_def]; split_ifs; rfl

private lemma isNonDegenerate_empty (B D : ℝ) :
    IsNonDegenerate (∅ : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) B D := by
  rw [isNonDegenerate_iff, noThreeMutuallyTangent_iff]
  exact ⟨fun _ h₁ ↦ (Finset.notMem_empty _ h₁).elim,
    fun _ hσ ↦ (Finset.notMem_empty _ hσ).elim⟩

private lemma card_tangentPairs_le_sq
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    (tangentPairs 𝒞).card ≤ 𝒞.card ^ 2 := by
  have hsub : tangentPairs 𝒞 ⊆ 𝒞 ×ˢ 𝒞 := fun p hp ↦ by
    have h := mem_tangentPairs_iff.mp hp
    exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, sq])

/-- The set defining `Theta n D B M` is bounded above by `M ^ 2` for `0 ≤ M`. -/
theorem bddAbove_theta_set (n : ℕ) (D B : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    BddAbove ((fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
        ((tangentPairs 𝒞).card : ℝ)) ''
      {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M}) := by
  refine ⟨M ^ 2, ?_⟩
  rintro _ ⟨𝒞, ⟨_, _, hcard⟩, rfl⟩
  have hnat : ((tangentPairs 𝒞).card : ℝ) ≤ (𝒞.card : ℝ) ^ 2 := by
    exact_mod_cast card_tangentPairs_le_sq 𝒞
  exact hnat.trans (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) 𝒞.card]) hcard)

/-- For `0 ≤ M`, the set defining `Theta n D B M` is nonempty (witnessed by `∅`). -/
theorem nonempty_theta_set (n : ℕ) (D B : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ((fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
        ((tangentPairs 𝒞).card : ℝ)) ''
      {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M}).Nonempty := by
  refine ⟨0, ∅, ⟨fun _ hσ ↦ (Finset.notMem_empty _ hσ).elim, isNonDegenerate_empty B D,
    by simpa using hM⟩, ?_⟩
  have hem : tangentPairs (∅ : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) = ∅ := by
    ext p; simp [mem_tangentPairs_iff]
  simp [hem]

/-- Trivial quadratic bounds `0 ≤ Theta n D B M ∧ Theta n D B M ≤ M ^ 2` for `0 ≤ M`. -/
theorem theta_nonneg_and_le_sq (n : ℕ) (D B : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ Theta n D B M ∧ Theta n D B M ≤ M ^ 2 := by
  rw [theta_eq_sSup n D B hM]
  refine ⟨?_, ?_⟩
  · have hmem : (0 : ℝ) ∈ (fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
        ((tangentPairs 𝒞).card : ℝ)) ''
        {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M} := by
      refine ⟨∅, ⟨fun _ hσ ↦ (Finset.notMem_empty _ hσ).elim, isNonDegenerate_empty B D,
        by simpa using hM⟩, ?_⟩
      have hem : tangentPairs (∅ : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) = ∅ := by
        ext p; simp [mem_tangentPairs_iff]
      simp [hem]
    exact le_csSup (bddAbove_theta_set n D B hM) hmem
  · refine csSup_le (nonempty_theta_set n D B hM) ?_
    rintro _ ⟨𝒞, ⟨_, _, hcard⟩, rfl⟩
    have hnat : ((tangentPairs 𝒞).card : ℝ) ≤ (𝒞.card : ℝ) ^ 2 := by
      exact_mod_cast card_tangentPairs_le_sq 𝒞
    exact hnat.trans (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) 𝒞.card]) hcard)

/-- Any positive-radius `(B, D)`-non-degenerate collection `𝒞` of size at most `M` satisfies
`(tangentPairs 𝒞).card ≤ Theta n D B M`. -/
theorem card_tangentPairs_le_theta {n : ℕ} {D B M : ℝ}
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) (hnd : IsNonDegenerate 𝒞 B D)
    (hcard : (𝒞.card : ℝ) ≤ M) :
    ((tangentPairs 𝒞).card : ℝ) ≤ Theta n D B M := by
  have hM : 0 ≤ M := (Nat.cast_nonneg 𝒞.card).trans hcard
  rw [theta_eq_sSup n D B hM]
  exact le_csSup (bddAbove_theta_set n D B hM) ⟨𝒞, ⟨hpos, hnd, hcard⟩, rfl⟩

/-- For `2 ≤ n` and `0 ≤ M`, `Theta n D B M` equals the supremum of
`(liftedIncidencePairs hn 𝒞).card` over equator-avoiding, positive-radius, `(B, D)`-non-degenerate
collections of size at most `M`. -/
theorem theta_eq_sSup_liftedIncidencePairs {n : ℕ} (hn : 2 ≤ n) (D B : ℝ) {M : ℝ}
    (hM : 0 ≤ M) :
    Theta n D B M =
      sSup ((fun 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) ↦
          ((liftedIncidencePairs (by omega) 𝒞).card : ℝ)) ''
        {𝒞 | (∀ σ ∈ 𝒞, 0 < σ.radius) ∧ IsNonDegenerate 𝒞 B D ∧ (𝒞.card : ℝ) ≤ M ∧
          ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
            x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
              x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩}) := by
  rw [theta_eq_sSup n D B hM]
  congr 1; ext y; constructor
  · rintro ⟨𝒞, ⟨hpos, hnd, hcard⟩, rfl⟩
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_avoiding_equator hn 𝒞 hpos
    let 𝒞' := mapSphereFinset U 𝒞
    have heq' : ∀ τ₁ ∈ 𝒞', ∀ τ₂ ∈ 𝒞', τ₁ ≠ τ₂ → ∀ z, AreTangentAt τ₁ τ₂ z →
        z ⟨n - 1, by omega⟩ ≠ τ₁.center ⟨n - 1, by omega⟩ ∧
          z ⟨n - 1, by omega⟩ ≠ τ₂.center ⟨n - 1, by omega⟩ := by
      intro τ₁ hτ₁ τ₂ hτ₂ hne z htan
      obtain ⟨σ₁, hσ₁, rfl⟩ := mem_mapSphereFinset_iff.mp hτ₁
      obtain ⟨σ₂, hσ₂, rfl⟩ := mem_mapSphereFinset_iff.mp hτ₂
      have hz' : AreTangentAt σ₁ σ₂ (U.symm z) := by
        rw [← areTangentAt_mapSphere_iff U, LinearIsometryEquiv.apply_symm_apply]; exact htan
      simpa [mapSphere_center] using
        hU σ₁ hσ₁ σ₂ hσ₂ (fun h ↦ hne (congrArg (mapSphere U) h)) (U.symm z) hz'
    refine ⟨𝒞', ⟨pos_radius_mapSphereFinset U hpos, hnd.mapSphereFinset U,
      by simpa [𝒞', card_mapSphereFinset] using hcard, heq'⟩, ?_⟩
    dsimp only
    exact_mod_cast ((card_tangentPairs_eq_card_liftedIncidencePairs hn
      (pos_radius_mapSphereFinset U hpos) heq').symm.trans (card_tangentPairs_mapSphereFinset U 𝒞))
  · rintro ⟨𝒞, ⟨hpos, hnd, hcard, heq⟩, rfl⟩
    refine ⟨𝒞, ⟨hpos, hnd, hcard⟩, ?_⟩
    dsimp only
    exact_mod_cast card_tangentPairs_eq_card_liftedIncidencePairs hn hpos heq

end IncidencePartitionAndTheta

/-! ### Cleared-denominator polynomial `clearedLiftPoly` -/

section ClearedLiftPoly

variable {n : ℕ}

/-- The cleared-denominator polynomial
$\tilde{P}_\sigma(X) := P(X, (X_1 - x_1^\sigma)/(X_n - x_n^\sigma), \ldots)
(X_n - x_n^\sigma)^{\deg P}$ in `ℝ[X₁, ..., Xₙ]`. -/
noncomputable def clearedLiftPoly (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ P.support,
    C (P.coeff s) * (∏ i : Fin n, X i ^ s (xIdx hn i)) *
      (∏ j : Fin (n - 1),
        (X ⟨j.1, by omega⟩ - C (σ.center ⟨j.1, by omega⟩)) ^ s (yIdx hn j)) *
      (X ⟨n - 1, by omega⟩ - C (σ.center ⟨n - 1, by omega⟩)) ^
        (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j))

/-- Definitional formula for `Papers.arxiv_2301_06414.clearedLiftPoly`. -/
theorem clearedLiftPoly_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    clearedLiftPoly hn σ P =
      ∑ s ∈ P.support,
        C (P.coeff s) * (∏ i : Fin n, X i ^ s (xIdx hn i)) *
          (∏ j : Fin (n - 1),
            (X ⟨j.1, by omega⟩ - C (σ.center ⟨j.1, by omega⟩)) ^ s (yIdx hn j)) *
          (X ⟨n - 1, by omega⟩ - C (σ.center ⟨n - 1, by omega⟩)) ^
            (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j)) := by
  unfold clearedLiftPoly; rfl

private lemma sum_xIdx_add_sum_yIdx_le_totalDegree (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} {s : Fin (2 * n - 1) →₀ ℕ}
    (hs : s ∈ P.support) :
    (∑ i : Fin n, s (xIdx hn i)) + ∑ j : Fin (n - 1), s (yIdx hn j) ≤ P.totalDegree := by
  have hle := le_totalDegree hs
  have hsum : s.sum (fun _ e ↦ e) = ∑ k : Fin (2 * n - 1), s k :=
    Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)
  rw [hsum, sum_xy_split hn] at hle; exact hle

private lemma totalDegree_X_sub_C_le_one (i : Fin n) (c : ℝ) :
    (X i - C c : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))

/-- The total degree of `clearedLiftPoly hn σ P` is at most `2 * P.totalDegree`. -/
theorem totalDegree_clearedLiftPoly_le (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (P : MvPolynomial (Fin (2 * n - 1)) ℝ) :
    (clearedLiftPoly hn σ P).totalDegree ≤ 2 * P.totalDegree := by
  rw [clearedLiftPoly_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hxy := sum_xIdx_add_sum_yIdx_le_totalDegree hn hs
  have h1 : (C (P.coeff s) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 0 := (totalDegree_C _).le
  have h2 : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ s (xIdx hn i)).totalDegree ≤
      ∑ i : Fin n, s (xIdx hn i) :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
      (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega))
  have h3 : (∏ j : Fin (n - 1),
      (X ⟨j.1, by omega⟩ - C (σ.center ⟨j.1, by omega⟩) : MvPolynomial (Fin n) ℝ) ^
        s (yIdx hn j)).totalDegree ≤ ∑ j : Fin (n - 1), s (yIdx hn j) :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ ↦
      (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (totalDegree_X_sub_C_le_one _ _)).trans_eq (Nat.mul_one _)))
  have h4 : ((X ⟨n - 1, by omega⟩ - C (σ.center ⟨n - 1, by omega⟩) :
      MvPolynomial (Fin n) ℝ) ^
        (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j))).totalDegree ≤
      P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j) :=
    (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (totalDegree_X_sub_C_le_one _ _)).trans_eq (Nat.mul_one _))
  have hm := (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ((totalDegree_mul _ _).trans (add_le_add h1 h2)) h3)) h4)
  omega

/-- Evaluation of `clearedLiftPoly hn σ P` at `splitX hn z` for any `z ∈ betaLift hn σ`. -/
theorem eval_clearedLiftPoly_of_mem_betaLift (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (P : MvPolynomial (Fin (2 * n - 1)) ℝ)
    {z : Fin (2 * n - 1) → ℝ} (hz : z ∈ betaLift hn σ) :
    eval (splitX hn z) (clearedLiftPoly hn σ P) =
      eval z P *
        (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ P.totalDegree := by
  have hbeta := (mem_beta_iff hn σ z).mp (betaLift_subset_beta hn σ hz)
  set d : ℝ := z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩
  have hy_eq : ∀ j : Fin (n - 1),
      z (xIdx hn ⟨j.1, by omega⟩) - σ.center ⟨j.1, by omega⟩ = z (yIdx hn j) * d := fun j ↦ by
    have hj := hbeta.2 j
    rw [eval_liftTangentPoly_eq, sub_eq_zero, splitY_apply] at hj
    rw [← hj]; ring
  rw [clearedLiftPoly_def, eval_sum]
  have hcongr : ∑ s ∈ P.support, eval (splitX hn z)
        (C (P.coeff s) * (∏ i : Fin n, X i ^ s (xIdx hn i)) *
          (∏ j : Fin (n - 1),
            (X ⟨j.1, by omega⟩ - C (σ.center ⟨j.1, by omega⟩)) ^ s (yIdx hn j)) *
          (X ⟨n - 1, by omega⟩ - C (σ.center ⟨n - 1, by omega⟩)) ^
            (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j))) =
      ∑ s ∈ P.support, eval z (monomial s (P.coeff s)) * d ^ P.totalDegree := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsum_y : ∑ j : Fin (n - 1), s (yIdx hn j) ≤ P.totalDegree :=
      le_trans (Nat.le_add_left _ _) (sum_xIdx_add_sum_yIdx_le_totalDegree hn hs)
    simp only [map_mul, eval_C, eval_prod, map_pow, eval_sub, eval_X, splitX_apply]
    have hprod_y : (∏ j : Fin (n - 1),
          (z (xIdx hn ⟨j.1, by omega⟩) - σ.center ⟨j.1, by omega⟩) ^ s (yIdx hn j)) =
        (∏ j : Fin (n - 1), z (yIdx hn j) ^ s (yIdx hn j)) *
          d ^ (∑ j : Fin (n - 1), s (yIdx hn j)) := by
      rw [Finset.prod_congr rfl fun j _ ↦ by rw [hy_eq j, mul_pow],
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hpow_d : d ^ (∑ j : Fin (n - 1), s (yIdx hn j)) *
        d ^ (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j)) = d ^ P.totalDegree := by
      rw [← pow_add, Nat.add_sub_cancel' hsum_y]
    have hprod_xy : (∏ i : Fin n, z (xIdx hn i) ^ s (xIdx hn i)) *
        (∏ j : Fin (n - 1), z (yIdx hn j) ^ s (yIdx hn j)) =
        s.prod (fun k e ↦ z k ^ e) := by
      rw [← prod_xy_split hn (fun k ↦ z k ^ s k)]
      exact (Finsupp.prod_of_support_subset s (Finset.subset_univ _)
        (fun k e ↦ z k ^ e) (fun _ _ ↦ pow_zero _)).symm
    rw [hprod_y, eval_monomial]
    calc
      P.coeff s * (∏ i : Fin n, z (xIdx hn i) ^ s (xIdx hn i)) *
          ((∏ j : Fin (n - 1), z (yIdx hn j) ^ s (yIdx hn j)) *
            d ^ (∑ j : Fin (n - 1), s (yIdx hn j))) *
          d ^ (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j))
          = P.coeff s * ((∏ i : Fin n, z (xIdx hn i) ^ s (xIdx hn i)) *
              (∏ j : Fin (n - 1), z (yIdx hn j) ^ s (yIdx hn j))) *
              (d ^ (∑ j : Fin (n - 1), s (yIdx hn j)) *
                d ^ (P.totalDegree - ∑ j : Fin (n - 1), s (yIdx hn j))) := by ring
      _ = P.coeff s * s.prod (fun k e ↦ z k ^ e) * d ^ P.totalDegree := by
          rw [hprod_xy, hpow_d]
  rw [hcongr, ← Finset.sum_mul, ← eval_sum, ← P.as_sum]

/-- If `σ ∈ 𝒞` is not in `spheresOnZeroLocus hn 𝒞 P` (`0 < σ.radius`) and `2 * P.totalDegree ≤ D`
(`1 ≤ D`), then `clearedLiftPoly hn σ P ≠ 0`, `σ` is not contained in its zero locus, and
`Z(spherePoly σ, clearedLiftPoly hn σ P)` is a proper algebraic subvariety of `σ` of degree at
most `2 * D`. -/
theorem isAlgebraicSubvarietyOfDegree_clearedLiftPoly (hn : 1 ≤ n) {D : ℕ} (hD : 1 ≤ D)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} (hP_deg : 2 * P.totalDegree ≤ D)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius)
    (hσ : σ ∈ 𝒞) (hnot : σ ∉ spheresOnZeroLocus hn 𝒞 P) :
    clearedLiftPoly hn σ P ≠ 0 ∧
      ¬ ((σ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        {x | eval (fun i ↦ x i) (clearedLiftPoly hn σ P) = 0}) ∧
      IsAlgebraicSubvarietyOfDegree σ (2 * (D : ℝ))
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
          TauCeti.affineZeroLocus ![spherePoly σ, clearedLiftPoly hn σ P]) := by
  have hnot_sub : ¬ (betaLift hn σ ⊆ {z | eval z P = 0}) := fun hsub ↦
    hnot ((mem_spheresOnZeroLocus_iff hn).mpr ⟨hσ, hsub⟩)
  obtain ⟨z', hz', hz'_nz⟩ := Set.not_subset.mp hnot_sub
  have hz'_prop := (mem_betaLift_iff hn hpos z').mp hz'
  let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (splitX hn z')
  have hd'_nz : z' (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr hz'_prop.2.1
  have hev_nz : eval (fun i ↦ x' i) (clearedLiftPoly hn σ P) ≠ 0 := by
    have hev := eval_clearedLiftPoly_of_mem_betaLift hn P hz'
    change eval (splitX hn z') (clearedLiftPoly hn σ P) ≠ 0
    rw [hev]
    exact mul_ne_zero hz'_nz (pow_ne_zero _ hd'_nz)
  have hpoly_nz : clearedLiftPoly hn σ P ≠ 0 := fun h0 ↦
    hev_nz (by rw [h0, map_zero])
  refine ⟨hpoly_nz, fun hsub ↦ hev_nz (hsub hz'_prop.1), ?_⟩
  let f : Fin 2 → MvPolynomial (Fin n) ℝ := ![spherePoly σ, clearedLiftPoly hn σ P]
  have hΓ_sub : ((fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
      TauCeti.affineZeroLocus f) ⊂ (σ : Set (EuclideanSpace ℝ (Fin n))) := by
    refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · have hx0 := (TauCeti.mem_affineZeroLocus.mp hx) 0
      simp only [f, Matrix.cons_val_zero] at hx0
      exact (mem_sphere_iff_eval_spherePoly_eq_zero hpos.le).mpr hx0
    · have hx'1 := (TauCeti.mem_affineZeroLocus.mp (hsub hz'_prop.1)) 1
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx'1
      exact hev_nz hx'1
  have hf_nz : ∀ i : Fin 2, f i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact spherePoly_ne_zero hn σ
    · exact hpoly_nz
  have hf_deg : ((∏ i : Fin 2, max 1 (f i).totalDegree : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
    have hdeg_c := (totalDegree_clearedLiftPoly_le hn σ P).trans hP_deg
    have hprod : ∏ i : Fin 2, max 1 (f i).totalDegree ≤ 2 * D := by
      rw [Fin.prod_univ_two]
      change max 1 (spherePoly σ).totalDegree * max 1 (clearedLiftPoly hn σ P).totalDegree ≤ 2 * D
      rw [totalDegree_spherePoly hn σ, show max 1 2 = 2 by omega]
      exact Nat.mul_le_mul_left 2 (max_le hD hdeg_c)
    exact_mod_cast hprod
  exact isAlgebraicSubvarietyOfDegree_iff.mpr ⟨hΓ_sub, 2, f, hf_nz, hf_deg, rfl⟩

end ClearedLiftPoly

end Papers.arxiv_2301_06414
