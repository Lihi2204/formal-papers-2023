module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Boqing Xue, "New-type
   Quasirandom Groups and Applications", arXiv:2308.01504, https://arxiv.org/abs/2308.01504,
   DOI: https://doi.org/10.1007/s00041-024-10118-7. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarDistance.Circle
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2308_01504.PlanarRigidMotion
public import Papers.arxiv_2308_01504.SemidirectMixing

import PaperLib.Combinatorics.PlanarDistance.Fourier
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic

/-!
# Planar Distance Incidences and Product Growth in $X_t$

This module formalizes Section 1.2 (lines 482–493) and Section 5 (lines 828–837) of
`arXiv:2308.01504` under standard Lean axioms, reusing `PlanarDistance.planarNormSq`,
`PlanarDistance.planarDistCount`, and `PlanarDistance.abs_planarDistCount_sub_le`:

1. **Planar quadratic distance bridge**:
   invariance of `PlanarDistance.planarNormSq` under `rigidApply` via `finTwoArrowEquiv`.
2. **2D Iosevich–Rudnev finite-field distance discrepancy**:
   `abs_planarDistCount_map_sub_le` and upper/lower threshold bounds
   `planarDistCount_map_bounds_of_ge` when `4 * q ^ (3 / 2) ≤ |E|`.
3. **Rigid-motion correspondence `X_t` and energy bound**:
   `existsUnique_rigidApply_eq`, `distanceMotions`, `card_distanceMotions`, and the fiber energy
   bound `rightMulEnergy_distanceMotions_le`.
4. **Product growth (`Theorem \ref{group_gen_distance}`) and proof-exponent erratum**:
   `distanceMotions_product_growth`, `distanceGrowthExp`, `distanceMotions_rpow_growth`,
   `distanceMotions_rpow_growth_eq`, the concrete non-vacuous witness
   `distanceMotions_nonvacuous_witness` over `ZMod 17`, and the counterexample
   `erratum_proof_exponent_counterexample` to the paper's unnormalized proof-exponent claim
   $\delta(\alpha) = \min\{2 - \alpha, 2\alpha - 3\}$.

## Main declarations

* `Papers.arxiv_2308_01504.planarNormSq_rigidApply`: invariance of
  `PlanarDistance.planarNormSq` under `rigidApply`.
* `Papers.arxiv_2308_01504.abs_planarDistCount_map_sub_le`,
  `Papers.arxiv_2308_01504.planarDistCount_map_bounds_of_ge`: 2D Iosevich–Rudnev discrepancy
  and threshold bounds via `PlanarDistance.abs_planarDistCount_sub_le`.
* `Papers.arxiv_2308_01504.existsUnique_rigidApply_eq`,
  `Papers.arxiv_2308_01504.distanceMotions`, `Papers.arxiv_2308_01504.card_distanceMotions`,
  `Papers.arxiv_2308_01504.rightMulEnergy_distanceMotions_le`: correspondence and energy bound.
* `Papers.arxiv_2308_01504.distanceMotions_product_growth`,
  `Papers.arxiv_2308_01504.distanceGrowthExp`,
  `Papers.arxiv_2308_01504.distanceMotions_rpow_growth`,
  `Papers.arxiv_2308_01504.distanceMotions_rpow_growth_eq`,
  `Papers.arxiv_2308_01504.distanceMotions_nonvacuous_witness`,
  `Papers.arxiv_2308_01504.erratum_proof_exponent_counterexample`: growth theorem, witness,
  and erratum counterexample.

## Source correspondence

* Section 1.2 (`main.tex`, lines 482–493) and Section 5 (`main.tex`, lines 828–837):
  `planarNormSq_rigidApply`, `abs_planarDistCount_map_sub_le`,
  `planarDistCount_map_bounds_of_ge`, `existsUnique_rigidApply_eq`, `distanceMotions`,
  `card_distanceMotions`, `rightMulEnergy_distanceMotions_le`, `distanceMotions_product_growth`,
  `distanceMotions_rpow_growth`, `erratum_proof_exponent_counterexample`.

## Formalization Notes

In `main.tex` (line 836), the proof of `Theorem \ref{group_gen_distance}` concludes
$\delta(\alpha) = \min\{2 - \alpha, 2\alpha - 3\}$ from
$\lvert X_t X_t \rvert \gg q^{\min\{2 - \alpha, 2\alpha - 3\}} \lvert X_t \rvert$. Since
$\lvert X_t \rvert \asymp q^{2\alpha - 1}$ with $2\alpha - 1 \in (2, 3)$, the normalized
exponent is $\delta(\alpha) = \min\{2 - \alpha, 2\alpha - 3\} / (2\alpha - 1)$
(`distanceGrowthExp`); `erratum_proof_exponent_counterexample` refutes the unnormalized exponent
at $\alpha = 7 / 4$.
-/

public section

namespace Papers.arxiv_2308_01504

open scoped Finset Matrix MatrixGroups Pointwise Papers.arxiv_2308_01504

/-! ### 1. Planar quadratic distance bridge and `rigidApply` invariance -/

section PlanarDistanceBridge

private lemma planarNormSq_finTwoArrowEquiv_sub_eq_dotProduct {R : Type*} [CommRing R]
    (x y : Fin 2 → R) :
    PlanarDistance.planarNormSq (finTwoArrowEquiv R x - finTwoArrowEquiv R y) =
      dotProduct (x - y) (x - y) := by
  change (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = dotProduct (x - y) (x - y)
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
  ring

/-- Planar rigid motions preserve `PlanarDistance.planarNormSq`. -/
theorem planarNormSq_rigidApply {R : Type*} [CommRing R] (g : RigidMotionGroup R)
    (x y : Fin 2 → R) :
    PlanarDistance.planarNormSq
        (finTwoArrowEquiv R (rigidApply g x) - finTwoArrowEquiv R (rigidApply g y)) =
      PlanarDistance.planarNormSq (finTwoArrowEquiv R x - finTwoArrowEquiv R y) := by
  rw [planarNormSq_finTwoArrowEquiv_sub_eq_dotProduct, rigidApply_dotProduct_sub,
    ← planarNormSq_finTwoArrowEquiv_sub_eq_dotProduct]

end PlanarDistanceBridge

/-! ### 2. 2D Iosevich–Rudnev finite-field distance discrepancy -/

section IosevichRudnev2D

/-- **2D Iosevich–Rudnev finite-field distance discrepancy** for `E ⊆ F²`:
`|(planarDistCount t (E.map ...) (E.map ...) : ℝ) - (#E : ℝ) ^ 2 / q| ≤ 2 * √q * #E`. -/
theorem abs_planarDistCount_map_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F)) {t : F} (ht : t ≠ 0) :
    |(PlanarDistance.planarDistCount t
          (E.map (finTwoArrowEquiv F).toEmbedding)
          (E.map (finTwoArrowEquiv F).toEmbedding) : ℝ) -
        (#E : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F) * (#E : ℝ) := by
  have h := PlanarDistance.abs_planarDistCount_sub_le hF ht
    (E.map (finTwoArrowEquiv F).toEmbedding) (E.map (finTwoArrowEquiv F).toEmbedding)
  rw [Finset.card_map, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)] at h
  exact h

/-- Lower and upper bounds on the segment-incidence count `planarDistCount` when
`4 * |F| ^ (3 / 2) ≤ |E|` and `t ≠ 0`, together with existence of a distance-`t` pair in `E`. -/
theorem planarDistCount_map_bounds_of_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {E : Finset (Fin 2 → F)}
    (hE : 4 * (Fintype.card F : ℝ) ^ (3 / 2 : ℝ) ≤ (#E : ℝ)) {t : F} (ht : t ≠ 0) :
    (1 / 2 : ℝ) * (#E : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤
        (PlanarDistance.planarDistCount t
          (E.map (finTwoArrowEquiv F).toEmbedding)
          (E.map (finTwoArrowEquiv F).toEmbedding) : ℝ) ∧
      (PlanarDistance.planarDistCount t
          (E.map (finTwoArrowEquiv F).toEmbedding)
          (E.map (finTwoArrowEquiv F).toEmbedding) : ℝ) ≤
        (3 / 2 : ℝ) * (#E : ℝ) ^ 2 / (Fintype.card F : ℝ) ∧
      ∃ u ∈ E, ∃ v ∈ E,
        PlanarDistance.planarNormSq (finTwoArrowEquiv F u - finTwoArrowEquiv F v) = t := by
  set n : ℕ := PlanarDistance.planarDistCount t
    (E.map (finTwoArrowEquiv F).toEmbedding) (E.map (finTwoArrowEquiv F).toEmbedding)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set M : ℝ := (#E : ℝ) ^ 2 / (Fintype.card F : ℝ)
  have hq_sqrt :
      (Fintype.card F : ℝ) ^ (3 / 2 : ℝ) =
        (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]
    congr 1; norm_num
  have h4sqrt : 4 * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F) ≤ (#E : ℝ) := by
    linarith [hq_sqrt]
  have herr : 2 * Real.sqrt (Fintype.card F) * (#E : ℝ) ≤ (1 / 2 : ℝ) * M := by
    dsimp only [M]
    rw [← mul_div_assoc, le_div_iff₀ hq_pos]
    have hmul := mul_le_mul_of_nonneg_right h4sqrt (Nat.cast_nonneg (#E))
    linarith
  have hdisc := abs_planarDistCount_map_sub_le hF E ht
  have hbound : |(n : ℝ) - M| ≤ (1 / 2 : ℝ) * M := hdisc.trans herr
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hbound
  have hlow : (1 / 2 : ℝ) * (#E : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤ (n : ℝ) := by
    dsimp only [M] at hlo; rw [mul_div_assoc]; linarith
  have hhigh : (n : ℝ) ≤ (3 / 2 : ℝ) * (#E : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
    dsimp only [M] at hhi; rw [mul_div_assoc]; linarith
  have hE_pos : 0 < (#E : ℝ) := lt_of_lt_of_le (by positivity) hE
  have hlow_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hlow
  have hcard_pos : 0 < n := by exact_mod_cast hlow_pos
  dsimp only [n] at hcard_pos
  rw [PlanarDistance.planarDistCount_def] at hcard_pos
  obtain ⟨⟨p₁, p₂⟩, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [PlanarDistance.mem_planarDistPairs_iff, Finset.mem_map, Finset.mem_map] at hp
  obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hdist⟩ := hp
  exact ⟨hlow, hhigh, u, hu, v, hv, hdist⟩

end IosevichRudnev2D

/-! ### 3. Rigid-motion correspondence `X_t` and fiber energy bound -/

section DistanceMotions

private lemma rigidApply_injective {R : Type*} [CommRing R] (g : RigidMotionGroup R) :
    Function.Injective (rigidApply g) := by
  intro x y hxy
  have hinv := congrArg (rigidApply g⁻¹) hxy
  rwa [← rigidApply_mul, ← rigidApply_mul, inv_mul_cancel, rigidApply_one, rigidApply_one] at hinv

/-- For any two pairs `(x, y)` and `(u₀, v₀)` in `F²` of equal nonzero quadratic distance, there
is a unique rigid motion `g ∈ RigidMotionGroup F` mapping `x ↦ u₀` and `y ↦ v₀`. -/
theorem existsUnique_rigidApply_eq {F : Type*} [Field F] (u₀ v₀ x y : Fin 2 → F)
    (ht : PlanarDistance.planarNormSq (finTwoArrowEquiv F x - finTwoArrowEquiv F y) ≠ 0)
    (heq :
      PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) =
        PlanarDistance.planarNormSq (finTwoArrowEquiv F x - finTwoArrowEquiv F y)) :
    ∃! g : RigidMotionGroup F, rigidApply g x = u₀ ∧ rigidApply g y = v₀ := by
  let d : Fin 2 → F := y - x
  let w : Fin 2 → F := v₀ - u₀
  let t : F := PlanarDistance.planarNormSq (finTwoArrowEquiv F x - finTwoArrowEquiv F y)
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = t := by
    change d 0 ^ 2 + d 1 ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    simp only [d, Pi.sub_apply]
    ring
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = t := by
    rw [show t = PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀)
      from heq.symm]
    change w 0 ^ 2 + w 1 ^ 2 = (u₀ 0 - v₀ 0) ^ 2 + (u₀ 1 - v₀ 1) ^ 2
    simp only [w, Pi.sub_apply]
    ring
  let a : F := (d 0 * w 0 + d 1 * w 1) / t
  let b : F := (d 0 * w 1 - d 1 * w 0) / t
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnum : (d 0 * w 0 + d 1 * w 1) ^ 2 + (d 0 * w 1 - d 1 * w 0) ^ 2 = t ^ 2 := by
      calc (d 0 * w 0 + d 1 * w 1) ^ 2 + (d 0 * w 1 - d 1 * w 0) ^ 2
          = (d 0 ^ 2 + d 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
        _ = t * t := by rw [hd_sq, hw_sq]
        _ = t ^ 2 := by ring
    dsimp only [a, b]
    rw [div_pow, div_pow, ← add_div, hnum, div_self (pow_ne_zero 2 ht)]
  let θ : Matrix.specialOrthogonalGroup (Fin 2) F :=
    ⟨!![a, -b; b, a], (mem_so2_iff _).mpr ⟨a, b, rfl, hab⟩⟩
  have hθd : θ.1 *ᵥ d = w := by
    have h0 : (θ.1 *ᵥ d) 0 = w 0 := by
      simp only [θ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [a, b]
      field_simp [ht]
      rw [div_eq_iff ht]
      linear_combination w 0 * hd_sq
    have h1 : (θ.1 *ᵥ d) 1 = w 1 := by
      simp only [θ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [a, b]
      field_simp [ht]
      rw [div_eq_iff ht]
      linear_combination w 1 * hd_sq
    ext i
    fin_cases i <;> [exact h0; exact h1]
  let z : Multiplicative (Fin 2 → F) := Multiplicative.ofAdd (u₀ - θ.1 *ᵥ x)
  let g : RigidMotionGroup F := ⟨z, θ⟩
  refine ⟨g, ⟨?_, ?_⟩, fun g' ⟨hx', hy'⟩ ↦ ?_⟩
  · dsimp only [g, z]
    rw [rigidApply_apply, toAdd_ofAdd]
    abel
  · calc rigidApply g y = (u₀ - θ.1 *ᵥ x) + θ.1 *ᵥ y := by
          dsimp only [g, z]
          rw [rigidApply_apply, toAdd_ofAdd]
      _ = u₀ + θ.1 *ᵥ d := by rw [Matrix.mulVec_sub]; abel
      _ = u₀ + w := by rw [hθd]
      _ = v₀ := by dsimp only [w]; abel
  · obtain ⟨a', b', hM', _⟩ := (mem_so2_iff g'.right.1).mp g'.right.2
    have hdiff : g'.right.1 *ᵥ d = w := by
      calc g'.right.1 *ᵥ d = g'.right.1 *ᵥ y - g'.right.1 *ᵥ x := Matrix.mulVec_sub _ _ _
        _ = (g'.left.toAdd + g'.right.1 *ᵥ y) - (g'.left.toAdd + g'.right.1 *ᵥ x) := by abel
        _ = rigidApply g' y - rigidApply g' x := by rw [rigidApply_def, rigidApply_def]
        _ = w := by rw [hx', hy']
    have h0 := congrFun hdiff 0
    have h1 := congrFun hdiff 1
    simp only [hM', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have ha' : a' = a := by
      have hmul : a' * t = d 0 * w 0 + d 1 * w 1 := by
        rw [← hd_sq, ← h0, ← h1]; ring
      exact eq_div_of_mul_eq ht hmul
    have hb' : b' = b := by
      have hmul : b' * t = d 0 * w 1 - d 1 * w 0 := by
        rw [← hd_sq, ← h0, ← h1]; ring
      exact eq_div_of_mul_eq ht hmul
    have hright : g'.right = θ := Subtype.ext (by rw [hM', ha', hb'])
    have hleft : g'.left = z := Multiplicative.toAdd.injective <| by
      have hx'' : g'.left.toAdd + g'.right.1 *ᵥ x = u₀ := by rwa [← rigidApply_def]
      rw [toAdd_ofAdd, ← hright]
      exact eq_sub_of_add_eq hx''
    exact SemidirectProduct.ext hleft hright

/-- The set `X_t` of rigid motions carrying some pair `(x, y) ∈ E × E` of quadratic distance
`PlanarDistance.planarNormSq (finTwoArrowEquiv R u₀ - finTwoArrowEquiv R v₀)` onto `(u₀, v₀)`. -/
noncomputable def distanceMotions {R : Type*} [CommRing R] [Fintype R]
    (E : Finset (Fin 2 → R)) (u₀ v₀ : Fin 2 → R) : Finset (RigidMotionGroup R) :=
  let _ := Classical.propDecidable
  let _ := instFintypeSO2 R
  let _ := instFintypeSemidirectProduct (rigidAction R)
  Finset.univ.filter fun g ↦
    ∃ x ∈ E, ∃ y ∈ E,
      PlanarDistance.planarNormSq (finTwoArrowEquiv R x - finTwoArrowEquiv R y) =
        PlanarDistance.planarNormSq (finTwoArrowEquiv R u₀ - finTwoArrowEquiv R v₀) ∧
      rigidApply g x = u₀ ∧ rigidApply g y = v₀

/-- Definitional formula for `distanceMotions`. -/
theorem distanceMotions_def {R : Type*} [CommRing R] [Fintype R]
    (E : Finset (Fin 2 → R)) (u₀ v₀ : Fin 2 → R) :
    distanceMotions E u₀ v₀ =
      let _ := Classical.propDecidable
      let _ := instFintypeSO2 R
      let _ := instFintypeSemidirectProduct (rigidAction R)
      Finset.univ.filter fun g ↦
        ∃ x ∈ E, ∃ y ∈ E,
          PlanarDistance.planarNormSq (finTwoArrowEquiv R x - finTwoArrowEquiv R y) =
            PlanarDistance.planarNormSq (finTwoArrowEquiv R u₀ - finTwoArrowEquiv R v₀) ∧
          rigidApply g x = u₀ ∧ rigidApply g y = v₀ := by
  rfl

/-- Membership characterization for `distanceMotions`. -/
@[simp, grind =]
theorem mem_distanceMotions_iff {R : Type*} [CommRing R] [Fintype R]
    (E : Finset (Fin 2 → R)) (u₀ v₀ : Fin 2 → R) (g : RigidMotionGroup R) :
    g ∈ distanceMotions E u₀ v₀ ↔
      ∃ x ∈ E, ∃ y ∈ E,
        PlanarDistance.planarNormSq (finTwoArrowEquiv R x - finTwoArrowEquiv R y) =
          PlanarDistance.planarNormSq (finTwoArrowEquiv R u₀ - finTwoArrowEquiv R v₀) ∧
        rigidApply g x = u₀ ∧ rigidApply g y = v₀ := by
  simp [distanceMotions_def]

/-- When `PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) ≠ 0`,
`distanceMotions E u₀ v₀` has cardinality `PlanarDistance.planarDistCount`. -/
theorem card_distanceMotions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E : Finset (Fin 2 → F)) {u₀ v₀ : Fin 2 → F}
    (ht : PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) ≠ 0) :
    #(distanceMotions E u₀ v₀) =
      PlanarDistance.planarDistCount
        (PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀))
        (E.map (finTwoArrowEquiv F).toEmbedding)
        (E.map (finTwoArrowEquiv F).toEmbedding) := by
  classical
  rw [PlanarDistance.planarDistCount_def]
  symm
  let t := PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀)
  let S := PlanarDistance.planarDistPairs t
    (E.map (finTwoArrowEquiv F).toEmbedding) (E.map (finTwoArrowEquiv F).toEmbedding)
  have huniq : ∀ p ∈ S, ∃! g : RigidMotionGroup F,
      rigidApply g ((finTwoArrowEquiv F).symm p.1) = u₀ ∧
      rigidApply g ((finTwoArrowEquiv F).symm p.2) = v₀ := by
    intro p hp
    have hdist : PlanarDistance.planarNormSq (p.1 - p.2) = t :=
      (PlanarDistance.mem_planarDistPairs_iff.mp hp).2.2
    have hdist' :
        PlanarDistance.planarNormSq
            (finTwoArrowEquiv F ((finTwoArrowEquiv F).symm p.1) -
              finTwoArrowEquiv F ((finTwoArrowEquiv F).symm p.2)) = t := by
      simpa using hdist
    exact existsUnique_rigidApply_eq u₀ v₀ _ _ (hdist'.symm ▸ ht) hdist'.symm
  refine Finset.card_bij
    (fun p hp ↦ (huniq p hp).choose)
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun g hg ↦ ?_)
  · have hp' := PlanarDistance.mem_planarDistPairs_iff.mp hp
    have hx_mem : (finTwoArrowEquiv F).symm p.1 ∈ E := by
      obtain ⟨x, hx, hxp⟩ := Finset.mem_map.mp hp'.1
      rw [← hxp, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact hx
    have hy_mem : (finTwoArrowEquiv F).symm p.2 ∈ E := by
      obtain ⟨y, hy, hyp⟩ := Finset.mem_map.mp hp'.2.1
      rw [← hyp, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact hy
    have hdist :
        PlanarDistance.planarNormSq
            (finTwoArrowEquiv F ((finTwoArrowEquiv F).symm p.1) -
              finTwoArrowEquiv F ((finTwoArrowEquiv F).symm p.2)) = t := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hp'.2.2
    have hg_spec := (huniq p hp).choose_spec.1
    exact (mem_distanceMotions_iff E u₀ v₀ _).mpr
      ⟨_, hx_mem, _, hy_mem, hdist, hg_spec.1, hg_spec.2⟩
  · have hg1 := (huniq p₁ hp₁).choose_spec.1
    have hg2 := (huniq p₂ hp₂).choose_spec.1
    rw [← heq] at hg2
    have hx : (finTwoArrowEquiv F).symm p₁.1 = (finTwoArrowEquiv F).symm p₂.1 :=
      rigidApply_injective _ (hg1.1.trans hg2.1.symm)
    have hy : (finTwoArrowEquiv F).symm p₁.2 = (finTwoArrowEquiv F).symm p₂.2 :=
      rigidApply_injective _ (hg1.2.trans hg2.2.symm)
    exact Prod.ext ((finTwoArrowEquiv F).symm.injective hx)
      ((finTwoArrowEquiv F).symm.injective hy)
  · obtain ⟨x, hx, y, hy, hdist, hgx, hgy⟩ := (mem_distanceMotions_iff E u₀ v₀ g).mp hg
    have hpS : (finTwoArrowEquiv F x, finTwoArrowEquiv F y) ∈ S :=
      PlanarDistance.mem_planarDistPairs_iff.mpr
        ⟨Finset.mem_map_of_mem _ hx, Finset.mem_map_of_mem _ hy, hdist⟩
    refine ⟨(finTwoArrowEquiv F x, finTwoArrowEquiv F y), hpS, ?_⟩
    exact ((huniq _ hpS).choose_spec.2 g (by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ⟨hgx, hgy⟩)).symm

/-- Fiber energy upper bound (`main.tex`, lines 830–831):
`rightMulEnergy X_t X_t ≤ #X_t ^ 3 * #E`. -/
theorem rightMulEnergy_distanceMotions_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E : Finset (Fin 2 → F)) (u₀ v₀ : Fin 2 → F) :
    rightMulEnergy (distanceMotions E u₀ v₀) (distanceMotions E u₀ v₀) ≤
      #(distanceMotions E u₀ v₀) ^ 3 * #E := by
  classical
  let X := distanceMotions E u₀ v₀
  let S := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun p ↦
    p.1.1.right * p.2.1.right = p.1.2.right * p.2.2.right
  have hx_wit : ∀ g : RigidMotionGroup F, g ∈ X → ∃ x ∈ E, rigidApply g x = u₀ := fun g hg ↦ by
    obtain ⟨x, hx, _, _, _, hgx, _⟩ := (mem_distanceMotions_iff E u₀ v₀ g).mp hg
    exact ⟨x, hx, hgx⟩
  let pickX : RigidMotionGroup F → Fin 2 → F := fun g ↦
    if hg : g ∈ X then (hx_wit g hg).choose else 0
  have hpick_mem : ∀ g ∈ X, pickX g ∈ E := fun g hg ↦ by
    dsimp only [pickX]; split_ifs
    exact (hx_wit g hg).choose_spec.1
  have hpick_apply : ∀ g ∈ X, rigidApply g (pickX g) = u₀ := fun g hg ↦ by
    dsimp only [pickX]; split_ifs
    exact (hx_wit g hg).choose_spec.2
  rw [rightMulEnergy_def]
  have hle : #S ≤ #(((X ×ˢ X) ×ˢ X) ×ˢ E) := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (((p.1.1, p.1.2), p.2.1), pickX p.2.2)) ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.1.2.1⟩, hpick_mem p.2.2 hp.1.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h11 : p₁.1.1 = p₂.1.1 := congrArg (·.1.1.1) heq
      have h12 : p₁.1.2 = p₂.1.2 := congrArg (·.1.1.2) heq
      have h21 : p₁.2.1 = p₂.2.1 := congrArg (·.1.2) heq
      have hx_eq : pickX p₁.2.2 = pickX p₂.2.2 := congrArg (·.2) heq
      have hr_mul : p₁.1.2.right * p₁.2.2.right = p₁.1.2.right * p₂.2.2.right := by
        rw [← hp₁.2, h11, h21, hp₂.2, h12]
      have hr : p₁.2.2.right = p₂.2.2.right := mul_left_cancel hr_mul
      have hap₁ := hpick_apply p₁.2.2 hp₁.1.2.2
      have hap₂ := hpick_apply p₂.2.2 hp₂.1.2.2
      rw [← hx_eq, rigidApply_def, ← hr] at hap₂
      have hl_add : p₁.2.2.left.toAdd = p₂.2.2.left.toAdd := by
        have hsum := hap₁.trans hap₂.symm
        rw [rigidApply_def] at hsum
        exact add_right_cancel hsum
      have hl : p₁.2.2.left = p₂.2.2.left := Multiplicative.toAdd.injective hl_add
      have h22 : p₁.2.2 = p₂.2.2 := SemidirectProduct.ext hl hr
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  refine hle.trans_eq ?_
  simp only [Finset.card_product]
  ring

end DistanceMotions

/-! ### 4. Theorem `group_gen_distance`, non-vacuous witness, and `L836` erratum counterexample -/

section ProductGrowthAndErratum

private lemma card_piFinset_right_eq_rightMulEnergy {N H : Type*} [Group N] [Group H]
    [DecidableEq H] {φ : H →* MulAut N} (X Y : Finset (N ⋊[φ] H)) :
    #((Fintype.piFinset ![X, Y] ×ˢ Fintype.piFinset ![X, Y]).filter fun p ↦
        orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) =
      rightMulEnergy X Y := by
  classical
  let XY : Fin 2 → Finset (N ⋊[φ] H) := ![X, Y]
  let P := Fintype.piFinset XY
  have hord2 : ∀ u : Fin 2 → N ⋊[φ] H, orderedProd u = u 0 * u 1 := fun u ↦ by
    rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]; rfl
  have hm : ∀ z : Fin 2 → N ⋊[φ] H,
      (orderedProd z).right = orderedProd (fun i ↦ (z i).right) :=
    map_orderedProd (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H)
  rw [rightMulEnergy_def]
  refine Finset.card_bij (fun p _ ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
    refine ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, ⟨hp.1.1.2, hp.1.2.2⟩⟩, ?_⟩
    have h2 := hp.2
    rw [← hm p.1, ← hm p.2, hord2 p.1, hord2 p.2] at h2
    exact h2
  · exact Prod.ext
      (funext fun i ↦ by fin_cases i <;> [exact congrArg (·.1.1) h; exact congrArg (·.2.1) h])
      (funext fun i ↦ by fin_cases i <;> [exact congrArg (·.1.2) h; exact congrArg (·.2.2) h])
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(![q.1.1, q.2.1], ![q.1.2, q.2.2]), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, ?_⟩
    rw [← hm, ← hm, hord2, hord2]
    exact hq.2

/-- **Product growth for distance-induced rigid motions (`Theorem \ref{group_gen_distance}`, second
bound)**:
if `4 * |F| ^ (3 / 2) ≤ |E|`, `t ≠ 0`, and
`PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) = t`, then
`|X_t * X_t| ≥ (1 / 8) * min (|F| * |E|) (|E| ^ 4 / |F| ^ 4)`. -/
theorem distanceMotions_product_growth {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {E : Finset (Fin 2 → F)}
    (hE : 4 * (Fintype.card F : ℝ) ^ (3 / 2 : ℝ) ≤ (#E : ℝ))
    {t : F} (ht : t ≠ 0) {u₀ v₀ : Fin 2 → F}
    (hdist : PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) = t) :
    (#(distanceMotions E u₀ v₀ * distanceMotions E u₀ v₀) : ℝ) ≥
      (1 / 8 : ℝ) *
        min ((Fintype.card F : ℝ) * (#E : ℝ)) ((#E : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) := by
  classical
  let _ := instFintypeSO2 F
  let _ := instFintypeSemidirectProduct (rigidAction F)
  let X := distanceMotions E u₀ v₀
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : 0 < (#E : ℝ) := lt_of_lt_of_le (by positivity) hE
  have hinc := planarDistCount_map_bounds_of_ge hF hE ht
  have hX_card : (#X : ℝ) =
      (PlanarDistance.planarDistCount t
        (E.map (finTwoArrowEquiv F).toEmbedding)
        (E.map (finTwoArrowEquiv F).toEmbedding) : ℝ) := by
    exact_mod_cast (card_distanceMotions E (hdist.symm ▸ ht)).trans (congrArg (fun r ↦
      PlanarDistance.planarDistCount r _ _) hdist)
  have hX_lo : (1 / 2 : ℝ) * (#E : ℝ) ^ 2 / q ≤ (#X : ℝ) := hX_card ▸ hinc.1
  have hX_pos : 0 < (#X : ℝ) := lt_of_lt_of_le (by positivity) hX_lo
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX_pos)
  obtain ⟨g₀, hg₀⟩ := hX_ne
  have hgrowth := semidirect_product_growth (rigidMotion_isQuasirandomOn hF) (k := 2) (by omega)
    ![X, X]
  rw [prodFinset_pair, card_piFinset_right_eq_rightMulEnergy] at hgrowth
  have hcardN : (Fintype.card (Multiplicative (Fin 2 → F)) : ℝ) = q ^ 2 := by
    have h1 : Fintype.card (Multiplicative (Fin 2 → F)) = Fintype.card F ^ 2 := by
      rw [Nat.card_eq_fintype_card.symm, Nat.card_congr Multiplicative.toAdd,
        Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    dsimp only [q]; exact_mod_cast h1
  have hcardG : (Fintype.card (RigidMotionGroup F) : ℝ) = q ^ 2 * (so2Order F : ℝ) := by
    dsimp only [q]; exact_mod_cast card_rigidMotion F hF
  have hQ_pos : (0 : ℝ) < (so2Order F : ℝ) := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : 0 < so2Order F)
  have hprod_X : (∏ i : Fin 2, (#(![X, X] i) : ℝ)) = (#X : ℝ) ^ 2 := by
    simp [Fin.prod_univ_two, sq]
  have hprod_X2 : (∏ i : Fin 2, (#(![X, X] i) : ℝ) ^ 2) = (#X : ℝ) ^ 4 := by
    simp [Fin.prod_univ_two]; ring
  have hEdot_pos : 0 < (rightMulEnergy X X : ℝ) := by
    have hpos : 0 < rightMulEnergy X X := by
      rw [rightMulEnergy_def]
      exact Finset.card_pos.mpr ⟨((g₀, g₀), (g₀, g₀)), by simp [hg₀]⟩
    exact_mod_cast hpos
  have hEdot_le : (rightMulEnergy X X : ℝ) ≤ (#X : ℝ) ^ 3 * (#E : ℝ) := by
    exact_mod_cast rightMulEnergy_distanceMotions_le E u₀ v₀
  rw [hcardN, hcardG, hprod_X, hprod_X2] at hgrowth
  simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hgrowth
  have hterm1 :
      (1 / 4 : ℝ) * (q * (#E : ℝ)) ≤ q ^ 2 / (rightMulEnergy X X : ℝ) * (#X : ℝ) ^ 4 := by
    have hstep1 :
        q ^ 2 / ((#X : ℝ) ^ 3 * (#E : ℝ)) * (#X : ℝ) ^ 4 ≤
          q ^ 2 / (rightMulEnergy X X : ℝ) * (#X : ℝ) ^ 4 := by
      gcongr
    have hstep2 :
        (1 / 2 : ℝ) * (q * (#E : ℝ)) ≤ q ^ 2 * (#X : ℝ) / (#E : ℝ) := by
      rw [le_div_iff₀ hE_pos]
      have hmul := mul_le_mul_of_nonneg_left hX_lo (sq_nonneg q)
      refine le_trans ?_ hmul
      field_simp [hq_pos.ne']
      ring_nf; rfl
    have hstep3 :
        q ^ 2 * (#X : ℝ) / (#E : ℝ) = q ^ 2 / ((#X : ℝ) ^ 3 * (#E : ℝ)) * (#X : ℝ) ^ 4 := by
      field_simp [hX_pos.ne', hE_pos.ne']
    have hqE_nn : 0 ≤ q * (#E : ℝ) := by positivity
    linarith
  have hterm2 :
      (1 / 4 : ℝ) * ((#E : ℝ) ^ 4 / q ^ 4) ≤
        (so2Order F : ℝ) / (q ^ 2 * (so2Order F : ℝ)) * (#X : ℝ) ^ 2 := by
    have hsimp :
        (so2Order F : ℝ) / (q ^ 2 * (so2Order F : ℝ)) * (#X : ℝ) ^ 2 = (#X : ℝ) ^ 2 / q ^ 2 := by
      field_simp [hq_pos.ne', hQ_pos.ne']
    rw [hsimp]
    have hsq : ((1 / 2 : ℝ) * (#E : ℝ) ^ 2 / q) ^ 2 ≤ (#X : ℝ) ^ 2 := by gcongr
    calc (1 / 4 : ℝ) * ((#E : ℝ) ^ 4 / q ^ 4)
        = ((1 / 2 : ℝ) * (#E : ℝ) ^ 2 / q) ^ 2 / q ^ 2 := by ring
      _ ≤ (#X : ℝ) ^ 2 / q ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg q)
  have hmin :
      (1 / 4 : ℝ) * min (q * (#E : ℝ)) ((#E : ℝ) ^ 4 / q ^ 4) ≤
        min (q ^ 2 / (rightMulEnergy X X : ℝ) * (#X : ℝ) ^ 4)
          ((so2Order F : ℝ) / (q ^ 2 * (so2Order F : ℝ)) * (#X : ℝ) ^ 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min hterm1 hterm2
  linarith

/-- Normalized growth exponent $\delta(\alpha) = \min\{2 - \alpha, 2\alpha - 3\} / (2\alpha - 1)$
for `Theorem \ref{group_gen_distance}`. -/
noncomputable def distanceGrowthExp (α : ℝ) : ℝ :=
  min (2 - α) (2 * α - 3) / (2 * α - 1)

/-- Definitional formula for `distanceGrowthExp`. -/
theorem distanceGrowthExp_def :
    distanceGrowthExp = fun α ↦ min (2 - α) (2 * α - 3) / (2 * α - 1) := by
  rfl

/-- Pointwise evaluation of `distanceGrowthExp`. -/
@[simp, grind =]
theorem distanceGrowthExp_apply (α : ℝ) :
    distanceGrowthExp α = min (2 - α) (2 * α - 3) / (2 * α - 1) := by
  rfl

/-- For `3 / 2 < α < 2`, `distanceGrowthExp α` is strictly positive. -/
theorem distanceGrowthExp_pos {α : ℝ} (h1 : 3 / 2 < α) (h2 : α < 2) :
    0 < distanceGrowthExp α := by
  rw [distanceGrowthExp_apply]
  exact div_pos (lt_min (by linarith) (by linarith)) (by linarith)

/-- **Normalized power growth for distance-induced rigid motions
(`Theorem \ref{group_gen_distance}`)**:
for `3 / 2 < α < 2` and `c₁ * q ^ α ≤ #E ≤ c₂ * q ^ α` with `4 ≤ c₁ * q ^ (α - 3 / 2)`,
`|X_t * X_t| ≥ (1 / 8) * (min c₁ (c₁ ^ 4) / c₂ ^ (2 * (1 + δ))) * (2 / 3) ^ (1 + δ) *`
`|X_t| ^ (1 + δ)`, where `δ = distanceGrowthExp α`. -/
theorem distanceMotions_rpow_growth {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {α c₁ c₂ : ℝ} (h1 : 3 / 2 < α) (h2 : α < 2)
    (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) {E : Finset (Fin 2 → F)}
    (hE_lo : c₁ * (Fintype.card F : ℝ) ^ α ≤ (#E : ℝ))
    (hE_hi : (#E : ℝ) ≤ c₂ * (Fintype.card F : ℝ) ^ α)
    (hE_thresh : 4 ≤ c₁ * (Fintype.card F : ℝ) ^ (α - 3 / 2 : ℝ))
    {t : F} (ht : t ≠ 0) {u₀ v₀ : Fin 2 → F}
    (hdist : PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) = t) :
    (#(distanceMotions E u₀ v₀ * distanceMotions E u₀ v₀) : ℝ) ≥
      (1 / 8 : ℝ) *
        ((min c₁ (c₁ ^ 4) / c₂ ^ (2 * (1 + distanceGrowthExp α))) *
          (2 / 3 : ℝ) ^ (1 + distanceGrowthExp α)) *
        (#(distanceMotions E u₀ v₀) : ℝ) ^ (1 + distanceGrowthExp α) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  set X := distanceMotions E u₀ v₀
  set δ := distanceGrowthExp α
  have h1_lt_card : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hc2 : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hE_ge4 : 4 * q ^ (3 / 2 : ℝ) ≤ (#E : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hE_thresh (Real.rpow_nonneg hq_pos.le (3 / 2 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hq_pos, show (α - 3 / 2 : ℝ) + 3 / 2 = α by ring] at hmul
    exact hmul.trans hE_lo
  have hprod := distanceMotions_product_growth hF hE_ge4 ht hdist
  have hinc := planarDistCount_map_bounds_of_ge hF hE_ge4 ht
  have hX_card : (#X : ℝ) =
      (PlanarDistance.planarDistCount t
        (E.map (finTwoArrowEquiv F).toEmbedding)
        (E.map (finTwoArrowEquiv F).toEmbedding) : ℝ) := by
    exact_mod_cast (card_distanceMotions E (hdist.symm ▸ ht)).trans (congrArg (fun r ↦
      PlanarDistance.planarDistCount r _ _) hdist)
  have hX_hi : (#X : ℝ) ≤ (3 / 2 : ℝ) * c₂ ^ 2 * q ^ (2 * α - 1) := by
    calc (#X : ℝ)
        = (PlanarDistance.planarDistCount t
            (E.map (finTwoArrowEquiv F).toEmbedding)
            (E.map (finTwoArrowEquiv F).toEmbedding) : ℝ) := hX_card
      _ ≤ (3 / 2 : ℝ) * (#E : ℝ) ^ 2 / q := hinc.2.1
      _ ≤ (3 / 2 : ℝ) * (c₂ * q ^ α) ^ 2 / q := by gcongr
      _ = (3 / 2 : ℝ) * c₂ ^ 2 * ((q ^ α) ^ 2 / q) := by ring
      _ = (3 / 2 : ℝ) * c₂ ^ 2 * q ^ (2 * α - 1) := by
          congr 1
          rw [← Real.rpow_natCast (q ^ α) 2, ← Real.rpow_mul hq_pos.le,
            show q ^ (α * (2 : ℕ)) / q = q ^ (α * 2) / q ^ (1 : ℝ) by norm_num,
            ← Real.rpow_sub hq_pos]
          congr 1; ring
  have hδ_pos : 0 < δ := distanceGrowthExp_pos h1 h2
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h2α_pos : 0 < 2 * α - 1 := by linarith
  have hexp_id : (1 + δ) * (2 * α - 1) = min (1 + α) (4 * α - 4) := by
    dsimp only [δ, distanceGrowthExp]
    field_simp [h2α_pos.ne']
    rw [add_min]
    have hl : (2 * α - 1) + (2 - α) = 1 + α := by ring
    have hr : (2 * α - 1) + (2 * α - 3) = 4 * α - 4 := by ring
    rw [hl, hr]
    congr 1
    ring
  have hq_exp :
      (2 / 3 : ℝ) ^ (1 + δ) / c₂ ^ (2 * (1 + δ)) * (#X : ℝ) ^ (1 + δ) ≤
        q ^ min (1 + α) (4 * α - 4) := by
    have hle1 : ((2 / 3 : ℝ) / c₂ ^ 2) * (#X : ℝ) ≤ q ^ (2 * α - 1) := by
      calc ((2 / 3 : ℝ) / c₂ ^ 2) * (#X : ℝ)
          ≤ ((2 / 3 : ℝ) / c₂ ^ 2) * ((3 / 2 : ℝ) * c₂ ^ 2 * q ^ (2 * α - 1)) := by
            gcongr
        _ = q ^ (2 * α - 1) := by field_simp [hc2.ne']
    have hpow := Real.rpow_le_rpow (by positivity) hle1 h1δ_pos.le
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.div_rpow (by norm_num) (sq_nonneg c₂),
      ← Real.rpow_natCast c₂ 2, ← Real.rpow_mul hc2.le,
      ← Real.rpow_mul hq_pos.le, show (2 * α - 1) * (1 + δ) = min (1 + α) (4 * α - 4) by
        linarith [hexp_id],
      show ((2 : ℕ) : ℝ) * (1 + δ) = 2 * (1 + δ) by norm_num] at hpow
    exact hpow
  have hq_term1 : c₁ * q ^ (1 + α) ≤ q * (#E : ℝ) := by
    calc c₁ * q ^ (1 + α) = q * (c₁ * q ^ α) := by
          rw [Real.rpow_add hq_pos, Real.rpow_one]; ring
      _ ≤ q * (#E : ℝ) := by gcongr
  have hq_term2 : c₁ ^ 4 * q ^ (4 * α - 4) ≤ (#E : ℝ) ^ 4 / q ^ 4 := by
    calc c₁ ^ 4 * q ^ (4 * α - 4)
        = (c₁ * q ^ α) ^ 4 / q ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast (q ^ α) 4, ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_natCast q 4, mul_div_assoc, ← Real.rpow_sub hq_pos,
            show α * (4 : ℕ) - (4 : ℕ) = 4 * α - 4 by norm_num; ring]
      _ ≤ (#E : ℝ) ^ 4 / q ^ 4 := by gcongr
  have hmin_q :
      min c₁ (c₁ ^ 4) * q ^ min (1 + α) (4 * α - 4) ≤
        min (q * (#E : ℝ)) ((#E : ℝ) ^ 4 / q ^ 4) := by
    have hq_min_le1 : q ^ min (1 + α) (4 * α - 4) ≤ q ^ (1 + α) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (min_le_left _ _)
    have hq_min_le2 : q ^ min (1 + α) (4 * α - 4) ≤ q ^ (4 * α - 4) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (min_le_right _ _)
    refine le_min ?_ ?_
    · calc min c₁ (c₁ ^ 4) * q ^ min (1 + α) (4 * α - 4)
          ≤ c₁ * q ^ (1 + α) := by
            gcongr; exact min_le_left _ _
        _ ≤ q * (#E : ℝ) := hq_term1
    · calc min c₁ (c₁ ^ 4) * q ^ min (1 + α) (4 * α - 4)
          ≤ c₁ ^ 4 * q ^ (4 * α - 4) := by
            gcongr; exact min_le_right _ _
        _ ≤ (#E : ℝ) ^ 4 / q ^ 4 := hq_term2
  have hmin_X :
      ((min c₁ (c₁ ^ 4) / c₂ ^ (2 * (1 + δ))) * (2 / 3 : ℝ) ^ (1 + δ)) * (#X : ℝ) ^ (1 + δ) ≤
        min (q * (#E : ℝ)) ((#E : ℝ) ^ 4 / q ^ 4) := by
    have hc_nn : 0 ≤ min c₁ (c₁ ^ 4) := le_min hc1.le (pow_nonneg hc1.le 4)
    have hmul := mul_le_mul_of_nonneg_left hq_exp hc_nn
    refine le_trans ?_ (hmul.trans hmin_q)
    apply le_of_eq
    ring
  calc (#(X * X) : ℝ)
      ≥ (1 / 8 : ℝ) * min (q * (#E : ℝ)) ((#E : ℝ) ^ 4 / q ^ 4) := hprod
    _ ≥ (1 / 8 : ℝ) *
          (((min c₁ (c₁ ^ 4) / c₂ ^ (2 * (1 + δ))) * (2 / 3 : ℝ) ^ (1 + δ)) *
            (#X : ℝ) ^ (1 + δ)) := by gcongr
    _ = (1 / 8 : ℝ) *
          ((min c₁ (c₁ ^ 4) / c₂ ^ (2 * (1 + δ))) * (2 / 3 : ℝ) ^ (1 + δ)) *
          (#X : ℝ) ^ (1 + δ) := by ring

/-- Exact specialization of `distanceMotions_rpow_growth` for `c₁ = c₂ = 1`
(`|E| = |F| ^ α` with `4 ≤ |F| ^ (α - 3 / 2)`). -/
theorem distanceMotions_rpow_growth_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {α : ℝ} (h1 : 3 / 2 < α) (h2 : α < 2) {E : Finset (Fin 2 → F)}
    (hE_eq : (#E : ℝ) = (Fintype.card F : ℝ) ^ α)
    (hE_thresh : 4 ≤ (Fintype.card F : ℝ) ^ (α - 3 / 2 : ℝ))
    {t : F} (ht : t ≠ 0) {u₀ v₀ : Fin 2 → F}
    (hdist : PlanarDistance.planarNormSq (finTwoArrowEquiv F u₀ - finTwoArrowEquiv F v₀) = t) :
    (#(distanceMotions E u₀ v₀ * distanceMotions E u₀ v₀) : ℝ) ≥
      (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ (1 + distanceGrowthExp α) *
        (#(distanceMotions E u₀ v₀) : ℝ) ^ (1 + distanceGrowthExp α) := by
  have h := distanceMotions_rpow_growth hF h1 h2 (c₁ := 1) (c₂ := 1) one_pos le_rfl
    (by rw [one_mul, hE_eq]) (by rw [one_mul, hE_eq]) (by rwa [one_mul]) ht hdist
  simpa using h

/-- Non-vacuous joint witness for `distanceMotions_product_growth` over `ZMod 17`:
all standing hypotheses hold jointly for `E = Finset.univ`, `u₀ = ![0, 0]`, `v₀ = ![1, 0]`,
`t = 1`. -/
theorem distanceMotions_nonvacuous_witness :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let E : Finset (Fin 2 → ZMod 17) := Finset.univ
    let u₀ : Fin 2 → ZMod 17 := ![0, 0]
    let v₀ : Fin 2 → ZMod 17 := ![1, 0]
    ringChar (ZMod 17) ≠ 2 ∧
      4 * (Fintype.card (ZMod 17) : ℝ) ^ (3 / 2 : ℝ) ≤ (#E : ℝ) ∧
      (1 : ZMod 17) ≠ 0 ∧
      PlanarDistance.planarNormSq
          (finTwoArrowEquiv (ZMod 17) u₀ - finTwoArrowEquiv (ZMod 17) v₀) = (1 : ZMod 17) ∧
      (1 / 8 : ℝ) *
          min ((Fintype.card (ZMod 17) : ℝ) * (#E : ℝ))
            ((#E : ℝ) ^ 4 / (Fintype.card (ZMod 17) : ℝ) ^ 4) ≤
        (#(distanceMotions E u₀ v₀ * distanceMotions E u₀ v₀) : ℝ) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let E : Finset (Fin 2 → ZMod 17) := Finset.univ
  let u₀ : Fin 2 → ZMod 17 := ![0, 0]
  let v₀ : Fin 2 → ZMod 17 := ![1, 0]
  have hchar : ringChar (ZMod 17) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hE_card : (#E : ℝ) = 289 := by
    have h : #E = 289 := by simp [E, ZMod.card]
    exact_mod_cast h
  have hcard17 : (Fintype.card (ZMod 17) : ℝ) = 17 := by simp [ZMod.card]
  have hthresh : 4 * (Fintype.card (ZMod 17) : ℝ) ^ (3 / 2 : ℝ) ≤ (#E : ℝ) := by
    rw [hcard17, hE_card]
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) ?_
    rw [mul_pow, ← Real.rpow_natCast ((17 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ht : (1 : ZMod 17) ≠ 0 := one_ne_zero
  have hdist : PlanarDistance.planarNormSq
      (finTwoArrowEquiv (ZMod 17) u₀ - finTwoArrowEquiv (ZMod 17) v₀) = (1 : ZMod 17) := by
    simp [u₀, v₀, PlanarDistance.planarNormSq_def]
  exact ⟨hchar, hthresh, ht, hdist, distanceMotions_product_growth hchar hthresh ht hdist⟩

/-- **Erratum counterexample (`main.tex`, line 836)**:
the proof of `Theorem \ref{group_gen_distance}` claims $\delta(\alpha) = \min\{2 - \alpha,
2\alpha - 3\}$ (`= 1 / 4` at `α = 7 / 4`). For every `C > 0`, there exist an odd prime `p`,
a subset `E ⊆ (ZMod p)²` with `p ^ (7 / 4) ≤ |E| ≤ 2 * p ^ (7 / 4)`, a nonzero `t : ZMod p`,
and `u₀, v₀ ∈ E` with
`planarNormSq (finTwoArrowEquiv (ZMod p) u₀ - finTwoArrowEquiv (ZMod p) v₀) = t`
such that `|X_t * X_t| < C * |X_t| ^ (1 + min (2 - 7 / 4) (2 * (7 / 4) - 3))`. -/
theorem erratum_proof_exponent_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (p : ℕ) (hp : p.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      p ≠ 2 ∧
      ∃ (E : Finset (Fin 2 → ZMod p)) (t : ZMod p), ∃ u₀ ∈ E, ∃ v₀ ∈ E,
        t ≠ 0 ∧
        PlanarDistance.planarNormSq (finTwoArrowEquiv (ZMod p) u₀ - finTwoArrowEquiv (ZMod p) v₀) =
          t ∧
        (p : ℝ) ^ (7 / 4 : ℝ) ≤ (#E : ℝ) ∧ (#E : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 4 : ℝ) ∧
        (#(distanceMotions E u₀ v₀ * distanceMotions E u₀ v₀) : ℝ) <
          C * (#(distanceMotions E u₀ v₀) : ℝ) ^
            (1 + min (2 - (7 / 4 : ℝ)) (2 * (7 / 4 : ℝ) - 3)) := by
  let K : ℝ := C * (1 / 2 : ℝ) ^ (5 / 4 : ℝ)
  have hK_pos : 0 < K := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  let N : ℕ := max 256 (Nat.ceil ((2 / K) ^ 8) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hp256 : 256 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp_quarter4 : (4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
    rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hp_pos.le]
    norm_num
    exact hp256
  have hp_74_ge : 4 * (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ (7 / 4 : ℝ) := by
    calc 4 * (p : ℝ) ^ (3 / 2 : ℝ)
        ≤ (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) := by gcongr
      _ = (p : ℝ) ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_add hp_pos]; congr 1; norm_num
  have hp_74_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (7 / 4 : ℝ) :=
    Real.one_le_rpow hp_ge1 (by norm_num)
  have hp_74_le_sq : 2 * (p : ℝ) ^ (7 / 4 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hp_quarter2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
    calc 2 * (p : ℝ) ^ (7 / 4 : ℝ)
        ≤ (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (7 / 4 : ℝ) := by gcongr
      _ = (p : ℝ) ^ 2 := by
          rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + 7 / 4 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
  let m : ℕ := Nat.ceil ((p : ℝ) ^ (7 / 4 : ℝ))
  have hm_lo : (p : ℝ) ^ (7 / 4 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_hi : (m : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 4 : ℝ) := by
    have hlt : (m : ℝ) < (p : ℝ) ^ (7 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm_le_sq : m ≤ Fintype.card (Fin 2 → ZMod p) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hm_hi.trans hp_74_le_sq
  obtain ⟨E, _, hE_card⟩ := Finset.exists_subset_card_eq hm_le_sq
  have hE_lo : (p : ℝ) ^ (7 / 4 : ℝ) ≤ (#E : ℝ) := by rwa [hE_card]
  have hE_hi : (#E : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 4 : ℝ) := by rwa [hE_card]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hE_thresh : 4 * (Fintype.card (ZMod p) : ℝ) ^ (3 / 2 : ℝ) ≤ (#E : ℝ) := by
    rw [ZMod.card]; exact hp_74_ge.trans hE_lo
  have ht1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hinc := planarDistCount_map_bounds_of_ge hchar hE_thresh ht1
  obtain ⟨u₀, hu₀, v₀, hv₀, hdist⟩ := hinc.2.2
  let _ := instFintypeSO2 (ZMod p)
  let _ := instFintypeSemidirectProduct (rigidAction (ZMod p))
  let X := distanceMotions E u₀ v₀
  have hX_card : (#X : ℝ) =
      (PlanarDistance.planarDistCount 1
        (E.map (finTwoArrowEquiv (ZMod p)).toEmbedding)
        (E.map (finTwoArrowEquiv (ZMod p)).toEmbedding) : ℝ) := by
    exact_mod_cast (card_distanceMotions E (hdist.symm ▸ ht1)).trans (congrArg (fun r ↦
      PlanarDistance.planarDistCount r _ _) hdist)
  have hX_lo : (1 / 2 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ) ≤ (#X : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (#E : ℝ) ^ 2 / (p : ℝ) ≤ (#X : ℝ) := by
      rw [ZMod.card] at hinc
      exact hX_card ▸ hinc.1
    have h2 : ((p : ℝ) ^ (7 / 4 : ℝ)) ^ 2 / (p : ℝ) = (p : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (7 / 4 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
      conv_lhs => arg 2; rw [← Real.rpow_one (p : ℝ)]
      rw [← Real.rpow_sub hp_pos]
      congr 1; norm_num
    calc (1 / 2 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ)
        = (1 / 2 : ℝ) * ((p : ℝ) ^ (7 / 4 : ℝ)) ^ 2 / (p : ℝ) := by rw [← h2]; ring
      _ ≤ (1 / 2 : ℝ) * (#E : ℝ) ^ 2 / (p : ℝ) := by gcongr
      _ ≤ (#X : ℝ) := h1
  have hXX_hi : (#(X * X) : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
    have hcard_le : #(X * X) ≤ Fintype.card (RigidMotionGroup (ZMod p)) := Finset.card_le_univ _
    have hG_card : Fintype.card (RigidMotionGroup (ZMod p)) = p ^ 2 * so2Order (ZMod p) := by
      simpa [ZMod.card] using card_rigidMotion (ZMod p) hchar
    have hso2_le : (so2Order (ZMod p) : ℝ) ≤ 2 * (p : ℝ) := by
      have hz := coe_so2Order hchar
      rw [ZMod.card] at hz
      have hle : (so2Order (ZMod p) : ℤ) ≤ (p : ℤ) + 1 := by
        rcases epsChar_eq_one_or_neg_one (F := ZMod p) with h | h <;> linarith
      have hreal : (so2Order (ZMod p) : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hle
      linarith
    have hle_R : (#(X * X) : ℝ) ≤ (p : ℝ) ^ 2 * (so2Order (ZMod p) : ℝ) := by
      have hnat : #(X * X) ≤ p ^ 2 * so2Order (ZMod p) := hG_card ▸ hcard_le
      exact_mod_cast hnat
    calc (#(X * X) : ℝ) ≤ (p : ℝ) ^ 2 * (so2Order (ZMod p) : ℝ) := hle_R
      _ ≤ (p : ℝ) ^ 2 * (2 * (p : ℝ)) := by gcongr
      _ = 2 * (p : ℝ) ^ 3 := by ring
  have hp_pow_lt : (2 / K) ^ 8 < (p : ℝ) := by
    have hN2 : Nat.ceil ((2 / K) ^ 8) + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
    have hN2_R : (Nat.ceil ((2 / K) ^ 8) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hN2
    linarith [Nat.le_ceil ((2 / K) ^ 8)]
  have hp_eighth : 2 < K * (p : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow : 2 / K < (p : ℝ) ^ (1 / 8 : ℝ) := by
      calc 2 / K = ((2 / K) ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast (2 / K) 8, ← Real.rpow_mul (by positivity)]
            norm_num
        _ < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_lt_rpow (by positivity) hp_pow_lt (by norm_num)
    exact ((div_lt_iff₀ hK_pos).mp hpow).trans_eq (mul_comm _ _)
  have hexp_val : 1 + min (2 - (7 / 4 : ℝ)) (2 * (7 / 4 : ℝ) - 3) = (5 / 4 : ℝ) := by norm_num
  have hrhs_gt : 2 * (p : ℝ) ^ 3 < C * (#X : ℝ) ^ (5 / 4 : ℝ) := by
    have hpow_le : ((1 / 2 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ)) ^ (5 / 4 : ℝ) ≤ (#X : ℝ) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hX_lo (by norm_num)
    have hpow_eq :
        C * ((1 / 2 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ)) ^ (5 / 4 : ℝ) =
          (K * (p : ℝ) ^ (1 / 8 : ℝ)) * (p : ℝ) ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hp_pos.le,
        show (5 / 2 : ℝ) * (5 / 4 : ℝ) = 1 / 8 + (3 : ℕ) by norm_num,
        Real.rpow_add hp_pos, Real.rpow_natCast]
      dsimp only [K]; ring
    calc 2 * (p : ℝ) ^ 3 < (K * (p : ℝ) ^ (1 / 8 : ℝ)) * (p : ℝ) ^ 3 := by gcongr
      _ = C * ((1 / 2 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ)) ^ (5 / 4 : ℝ) := hpow_eq.symm
      _ ≤ C * (#X : ℝ) ^ (5 / 4 : ℝ) := by gcongr
  refine ⟨p, hp_prime, hp2, E, 1, u₀, hu₀, v₀, hv₀, ht1, hdist, hE_lo, hE_hi, ?_⟩
  rw [hexp_val]
  exact lt_of_le_of_lt hXX_hi hrhs_gt

end ProductGrowthAndErratum

end Papers.arxiv_2308_01504
