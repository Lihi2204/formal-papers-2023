module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.MUBShadow
public import Papers.arxiv_2308_07014.MeasurementLemmas

import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Power Iteration for MUB Classical Shadows (`arXiv:2308.07014`)

This module formalizes the classical post-processing half of fast pure-state tomography
(`Lemma 9`, `main.tex:638-640`):

1. **Rademacher Paley–Zygmund anti-concentration**: exact 2nd-moment identity and 4th-moment
   hypercontractive bound for real/complex Rademacher inner products, showing that for every
   `n`-qubit unit vector `v`, at least `1 / 24` of all `2^{2^n}` Rademacher starting vectors have
   squared overlap `≥ 1 / (2 * 2^n)` with `v`.
2. **Spectral gap and power-iteration convergence**: for any Hermitian matrix `H` within
   operator-norm error `η ≤ 1 / 16` of a rank-1 pure state `|ψ⟩⟨ψ|`, `H` has a unique top
   eigenvalue `≥ 1 - η` and all other eigenvalues in `[-η, η]`, so `T` steps of power iteration
   from a good Rademacher seed achieve trace distance `≤ √(3η)`.
3. **Multi-restart amplification (`tomographyPostProcess_good`)**: taking the maximum Rayleigh
   quotient over `R` independent Rademacher restarts boosts the success probability to at least
   `1 - (23 / 24)^R`.

## Main definitions

* `Papers.arxiv_2308_07014.ketZero`: canonical `n`-qubit computational zero state `|0^n⟩`.
* `Papers.arxiv_2308_07014.rademacherVec`: normalized `n`-qubit Rademacher state vector.
* `Papers.arxiv_2308_07014.normalizeState`, `powerIter`, `argmaxRayleigh`: normalized power
  iteration and Rayleigh-quotient selection.
* `Papers.arxiv_2308_07014.tomographyPostProcess`, `tomographyPostProcessOps`: randomized
  power-iteration post-processing and its explicit classical operation count.

## Main results

* `Papers.arxiv_2308_07014.tomographyPostProcess_good`: randomized power-iteration recovery
  guarantee (`≤ (23 / 24)^R` failure probability).
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Matrix
open scoped BigOperators Matrix InnerProductSpace

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Canonical `n`-qubit computational zero state `|0^n⟩`. -/
noncomputable def ketZero (n : ℕ) : QubitHilbert (Fin n) :=
  EuclideanSpace.single (0 : Fin n → ZMod 2) (1 : ℂ)

/-- The canonical computational zero state `ketZero n` is a unit vector. -/
theorem norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 := by
  simp [ketZero]

/-! ### 1. Rademacher fourth moment and Paley–Zygmund anti-concentration -/

private def rademacherSign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

private lemma rademacherSign_sq (b : ZMod 2) : rademacherSign b ^ 2 = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> norm_num [rademacherSign]

private lemma sum_rademacherSign : (∑ b : ZMod 2, rademacherSign b) = 0 := by
  have hsum : ∀ f : ZMod 2 → ℝ, (∑ b : ZMod 2, f b) = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  rw [hsum]
  norm_num [rademacherSign]

private lemma sum_rademacherSign_pow_three : (∑ b : ZMod 2, rademacherSign b ^ 3) = 0 := by
  have hsum : ∀ f : ZMod 2 → ℝ, (∑ b : ZMod 2, f b) = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  rw [hsum]
  norm_num [rademacherSign]

private lemma sum_rademacherSign_prod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (∑ b : ι → ZMod 2, rademacherSign (b x) * rademacherSign (b y)) =
      if x = y then (2 ^ Fintype.card ι : ℝ) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have h1 : ∀ b : ι → ZMod 2, rademacherSign (b x) * rademacherSign (b x) = 1 := fun b ↦ by
      rw [← sq, rademacherSign_sq]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp only [hxy, ↓reduceIte]
    let e : (ι → ZMod 2) ≃ (ZMod 2 × ({j : ι // j ≠ x} → ZMod 2)) :=
      { toFun := fun b ↦ (b x, fun j ↦ b j.1)
        invFun := fun p j ↦ if hj : j = x then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun b ↦ by funext j; by_cases hj : j = x <;> simp [hj]
        right_inv := fun ⟨c, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    rw [Fintype.sum_equiv e _ (fun p ↦
      rademacherSign p.1 * rademacherSign (p.2 ⟨y, Ne.symm hxy⟩)) fun b ↦ by simp [e]]
    rw [Fintype.sum_prod_type]
    have hpull :
        (∑ c : ZMod 2, ∑ g : {j : ι // j ≠ x} → ZMod 2,
            rademacherSign c * rademacherSign (g ⟨y, Ne.symm hxy⟩)) =
          (∑ c : ZMod 2, rademacherSign c) *
            ∑ g : {j : ι // j ≠ x} → ZMod 2, rademacherSign (g ⟨y, Ne.symm hxy⟩) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hpull, sum_rademacherSign, zero_mul]

private lemma sum_rademacherSign_prod_four_vanish {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι) (x y z w : ι)
    (ht : (t = x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w) ∨
      (t ≠ x ∧ t = y ∧ t ≠ z ∧ t ≠ w) ∨
      (t ≠ x ∧ t ≠ y ∧ t = z ∧ t ≠ w) ∨
      (t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t = w) ∨
      (t = x ∧ t = y ∧ t = z ∧ t ≠ w) ∨
      (t = x ∧ t = y ∧ t ≠ z ∧ t = w) ∨
      (t = x ∧ t ≠ y ∧ t = z ∧ t = w) ∨
      (t ≠ x ∧ t = y ∧ t = z ∧ t = w)) :
    (∑ b : ι → ZMod 2,
        rademacherSign (b x) * rademacherSign (b y) *
          rademacherSign (b z) * rademacherSign (b w)) = 0 := by
  let e : (ι → ZMod 2) ≃ (ZMod 2 × ({j : ι // j ≠ t} → ZMod 2)) :=
    { toFun := fun b ↦ (b t, fun j ↦ b j.1)
      invFun := fun p j ↦ if hj : j = t then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun b ↦ by funext j; by_cases hj : j = t <;> simp [hj]
      right_inv := fun ⟨c, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  have hkill1 : ∀ F : ({j : ι // j ≠ t} → ZMod 2) → ℝ,
      (∑ p : ZMod 2 × ({j : ι // j ≠ t} → ZMod 2), rademacherSign p.1 * F p.2) = 0 := fun F ↦ by
    rw [Fintype.sum_prod_type]
    have h : (∑ c : ZMod 2, ∑ g : {j : ι // j ≠ t} → ZMod 2, rademacherSign c * F g) =
        (∑ c : ZMod 2, rademacherSign c) * ∑ g, F g := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h, sum_rademacherSign, zero_mul]
  have hkill3 : ∀ F : ({j : ι // j ≠ t} → ZMod 2) → ℝ,
      (∑ p : ZMod 2 × ({j : ι // j ≠ t} → ZMod 2), rademacherSign p.1 ^ 3 * F p.2) = 0 :=
    fun F ↦ by
      rw [Fintype.sum_prod_type]
      have h : (∑ c : ZMod 2, ∑ g : {j : ι // j ≠ t} → ZMod 2, rademacherSign c ^ 3 * F g) =
          (∑ c : ZMod 2, rademacherSign c ^ 3) * ∑ g, F g := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
      rw [h, sum_rademacherSign_pow_three, zero_mul]
  rcases ht with ⟨rfl, hy, hz, hw⟩ | ⟨hx, rfl, hz, hw⟩ | ⟨hx, hy, rfl, hw⟩ |
      ⟨hx, hy, hz, rfl⟩ | ⟨rfl, rfl, rfl, hw⟩ | ⟨rfl, rfl, hz, rfl⟩ |
      ⟨rfl, hy, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 *
        (rademacherSign (p.2 ⟨y, Ne.symm hy⟩) * rademacherSign (p.2 ⟨z, Ne.symm hz⟩) *
          rademacherSign (p.2 ⟨w, Ne.symm hw⟩))) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill1 (fun g ↦ rademacherSign (g ⟨y, Ne.symm hy⟩) * rademacherSign (g ⟨z, Ne.symm hz⟩) *
      rademacherSign (g ⟨w, Ne.symm hw⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 *
        (rademacherSign (p.2 ⟨x, Ne.symm hx⟩) * rademacherSign (p.2 ⟨z, Ne.symm hz⟩) *
          rademacherSign (p.2 ⟨w, Ne.symm hw⟩))) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill1 (fun g ↦ rademacherSign (g ⟨x, Ne.symm hx⟩) * rademacherSign (g ⟨z, Ne.symm hz⟩) *
      rademacherSign (g ⟨w, Ne.symm hw⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 *
        (rademacherSign (p.2 ⟨x, Ne.symm hx⟩) * rademacherSign (p.2 ⟨y, Ne.symm hy⟩) *
          rademacherSign (p.2 ⟨w, Ne.symm hw⟩))) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill1 (fun g ↦ rademacherSign (g ⟨x, Ne.symm hx⟩) * rademacherSign (g ⟨y, Ne.symm hy⟩) *
      rademacherSign (g ⟨w, Ne.symm hw⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 *
        (rademacherSign (p.2 ⟨x, Ne.symm hx⟩) * rademacherSign (p.2 ⟨y, Ne.symm hy⟩) *
          rademacherSign (p.2 ⟨z, Ne.symm hz⟩))) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill1 (fun g ↦ rademacherSign (g ⟨x, Ne.symm hx⟩) * rademacherSign (g ⟨y, Ne.symm hy⟩) *
      rademacherSign (g ⟨z, Ne.symm hz⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 ^ 3 *
        rademacherSign (p.2 ⟨w, Ne.symm hw⟩)) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill3 (fun g ↦ rademacherSign (g ⟨w, Ne.symm hw⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 ^ 3 *
        rademacherSign (p.2 ⟨z, Ne.symm hz⟩)) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill3 (fun g ↦ rademacherSign (g ⟨z, Ne.symm hz⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 ^ 3 *
        rademacherSign (p.2 ⟨y, Ne.symm hy⟩)) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill3 (fun g ↦ rademacherSign (g ⟨y, Ne.symm hy⟩))
  · rw [Fintype.sum_equiv e _ (fun p ↦ rademacherSign p.1 ^ 3 *
        rademacherSign (p.2 ⟨x, Ne.symm hx⟩)) fun b ↦ by simp only [e, Equiv.coe_fn_mk]; ring]
    exact hkill3 (fun g ↦ rademacherSign (g ⟨x, Ne.symm hx⟩))

private lemma rademacher_second_moment_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) :
    (∑ b : ι → ZMod 2, (∑ x : ι, rademacherSign (b x) * a x) ^ 2) =
      (2 ^ Fintype.card ι : ℝ) * ∑ x : ι, a x ^ 2 := by
  have hexp : ∀ b : ι → ZMod 2,
      (∑ x : ι, rademacherSign (b x) * a x) ^ 2 =
        ∑ x : ι, ∑ y : ι, (a x * a y) * (rademacherSign (b x) * rademacherSign (b y)) :=
    fun b ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ x : ι,
      (∑ b : ι → ZMod 2, ∑ y : ι, (a x * a y) * (rademacherSign (b x) * rademacherSign (b y))) =
        ∑ y : ι, (a x * a y) * ∑ b : ι → ZMod 2, rademacherSign (b x) * rademacherSign (b y) :=
    fun x ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hswap, sum_rademacherSign_prod_two]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [sq, mul_comm]
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma rademacher_fourth_moment_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) :
    (∑ b : ι → ZMod 2, (∑ x : ι, rademacherSign (b x) * a x) ^ 4) ≤
      3 * (2 ^ Fintype.card ι : ℝ) * (∑ x : ι, a x ^ 2) ^ 2 := by
  have hexp : ∀ b : ι → ZMod 2,
      (∑ x : ι, rademacherSign (b x) * a x) ^ 4 =
        ∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
          (a x * a y * a z * a w) *
            (rademacherSign (b x) * rademacherSign (b y) *
              rademacherSign (b z) * rademacherSign (b w)) := fun b ↦ by
    calc (∑ x : ι, rademacherSign (b x) * a x) ^ 4
        = (∑ x : ι, rademacherSign (b x) * a x) *
            ((∑ y : ι, rademacherSign (b y) * a y) *
              ((∑ z : ι, rademacherSign (b z) * a z) *
                (∑ w : ι, rademacherSign (b w) * a w))) := by ring
      _ = ∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
            (a x * a y * a z * a w) *
              (rademacherSign (b x) * rademacherSign (b y) *
                rademacherSign (b z) * rademacherSign (b w)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
            Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  have hprod4 : ∀ x y z w : ι,
      (∑ b : ι → ZMod 2,
          rademacherSign (b x) * rademacherSign (b y) *
            rademacherSign (b z) * rademacherSign (b w)) =
        if (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z) then
          (2 ^ Fintype.card ι : ℝ)
        else 0 := by
    intro x y z w
    by_cases hp : (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z)
    · simp only [hp, ↓reduceIte]
      have h1 : ∀ b : ι → ZMod 2,
          rademacherSign (b x) * rademacherSign (b y) *
            rademacherSign (b z) * rademacherSign (b w) = 1 := fun b ↦ by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc rademacherSign (b x) * rademacherSign (b x) *
                  rademacherSign (b z) * rademacherSign (b z)
              = rademacherSign (b x) ^ 2 * rademacherSign (b z) ^ 2 := by ring
            _ = 1 := by rw [rademacherSign_sq, rademacherSign_sq, mul_one]
        · calc rademacherSign (b x) * rademacherSign (b y) *
                  rademacherSign (b x) * rademacherSign (b y)
              = rademacherSign (b x) ^ 2 * rademacherSign (b y) ^ 2 := by ring
            _ = 1 := by rw [rademacherSign_sq, rademacherSign_sq, mul_one]
        · calc rademacherSign (b x) * rademacherSign (b y) *
                  rademacherSign (b y) * rademacherSign (b x)
              = rademacherSign (b x) ^ 2 * rademacherSign (b y) ^ 2 := by ring
            _ = 1 := by rw [rademacherSign_sq, rademacherSign_sq, mul_one]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast; rfl
    · simp only [hp, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        have hzw : z ≠ w := fun h ↦ hp (Or.inl ⟨rfl, h⟩)
        by_cases hxz : x = z
        · subst hxz
          exact sum_rademacherSign_prod_four_vanish x x x x w
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hzw⟩)))))
        · exact sum_rademacherSign_prod_four_vanish z x x z w
            (Or.inr (Or.inr (Or.inl ⟨Ne.symm hxz, Ne.symm hxz, rfl, hzw⟩)))
      · by_cases hxz : x = z
        · subst hxz
          have hyw : y ≠ w := fun h ↦ hp (Or.inr (Or.inl ⟨rfl, h⟩))
          exact sum_rademacherSign_prod_four_vanish y x y x w
            (Or.inr (Or.inl ⟨Ne.symm hxy, rfl, Ne.symm hxy, hyw⟩))
        · by_cases hxw : x = w
          · subst hxw
            have hyz : y ≠ z := fun h ↦ hp (Or.inr (Or.inr ⟨rfl, h⟩))
            exact sum_rademacherSign_prod_four_vanish y x y z x
              (Or.inr (Or.inl ⟨Ne.symm hxy, rfl, hyz, Ne.symm hxy⟩))
          · exact sum_rademacherSign_prod_four_vanish x x y z w (Or.inl ⟨rfl, hxy, hxz, hxw⟩)
  have hcomm :
      (∑ b : ι → ZMod 2, (∑ x : ι, rademacherSign (b x) * a x) ^ 4) =
        ∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
          (a x * a y * a z * a w) *
            if (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z) then
              (2 ^ Fintype.card ι : ℝ)
            else 0 := by
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.mul_sum, hprod4 x y z w]
  rw [hcomm]
  have hbound_term : ∀ x y z w : ι,
      (a x * a y * a z * a w) *
          (if (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z) then
            (2 ^ Fintype.card ι : ℝ) else 0) ≤
        (2 ^ Fintype.card ι : ℝ) *
          ((if x = y ∧ z = w then a x ^ 2 * a z ^ 2 else 0) +
           (if x = z ∧ y = w then a x ^ 2 * a y ^ 2 else 0) +
           (if x = w ∧ y = z then a x ^ 2 * a y ^ 2 else 0)) := by
    intro x y z w
    by_cases hp : (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z)
    · simp only [hp, ↓reduceIte]
      have h1 : 0 ≤ (if x = y ∧ z = w then a x ^ 2 * a z ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if x = z ∧ y = w then a x ^ 2 * a y ^ 2 else 0) := by
        split_ifs <;> positivity
      have h3 : 0 ≤ (if x = w ∧ y = z then a x ^ 2 * a y ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2n : (0 : ℝ) ≤ (2 ^ Fintype.card ι : ℝ) := by positivity
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hle : a x * a x * a z * a z ≤
            (if x = x ∧ z = z then a x ^ 2 * a z ^ 2 else 0) +
            (if x = z ∧ x = z then a x ^ 2 * a x ^ 2 else 0) +
            (if x = z ∧ x = z then a x ^ 2 * a x ^ 2 else 0) := by
          have heq : a x * a x * a z * a z = a x ^ 2 * a z ^ 2 := by ring
          simp only [true_and, ↓reduceIte]; linarith
        nlinarith
      · have hle : a x * a y * a x * a y ≤
            (if x = y ∧ x = y then a x ^ 2 * a x ^ 2 else 0) +
            (if x = x ∧ y = y then a x ^ 2 * a y ^ 2 else 0) +
            (if x = y ∧ y = x then a x ^ 2 * a y ^ 2 else 0) := by
          have heq : a x * a y * a x * a y = a x ^ 2 * a y ^ 2 := by ring
          simp only [true_and, ↓reduceIte]; linarith
        nlinarith
      · have hle : a x * a y * a y * a x ≤
            (if x = y ∧ y = x then a x ^ 2 * a y ^ 2 else 0) +
            (if x = y ∧ y = x then a x ^ 2 * a y ^ 2 else 0) +
            (if x = x ∧ y = y then a x ^ 2 * a y ^ 2 else 0) := by
          have heq : a x * a y * a y * a x = a x ^ 2 * a y ^ 2 := by ring
          simp only [true_and, ↓reduceIte]; linarith
        nlinarith
    · simp only [hp, ↓reduceIte, mul_zero]
      have h1 : 0 ≤ (if x = y ∧ z = w then a x ^ 2 * a z ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if x = z ∧ y = w then a x ^ 2 * a y ^ 2 else 0) := by
        split_ifs <;> positivity
      have h3 : 0 ≤ (if x = w ∧ y = z then a x ^ 2 * a y ^ 2 else 0) := by
        split_ifs <;> positivity
      positivity
  have hsum_le :
      (∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
        (a x * a y * a z * a w) *
          (if (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z) then
            (2 ^ Fintype.card ι : ℝ) else 0)) ≤
      (2 ^ Fintype.card ι : ℝ) *
        ((∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι, if x = y ∧ z = w then a x ^ 2 * a z ^ 2 else 0) +
         (∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι, if x = z ∧ y = w then a x ^ 2 * a y ^ 2 else 0) +
         (∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι, if x = w ∧ y = z then a x ^ 2 * a y ^ 2 else 0)) := by
    calc _ ≤ ∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
            (2 ^ Fintype.card ι : ℝ) *
              ((if x = y ∧ z = w then a x ^ 2 * a z ^ 2 else 0) +
               (if x = z ∧ y = w then a x ^ 2 * a y ^ 2 else 0) +
               (if x = w ∧ y = z then a x ^ 2 * a y ^ 2 else 0)) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ hbound_term x y z w
      _ = _ := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : (∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
      if x = y ∧ z = w then a x ^ 2 * a z ^ 2 else 0) = (∑ x : ι, a x ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z]
      · simp
      · intro w _ hwz; simp [Ne.symm hwz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hyx
      exact Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hyx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 : (∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
      if x = z ∧ y = w then a x ^ 2 * a y ^ 2 else 0) = (∑ x : ι, a x ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro w _ hwy; simp [Ne.symm hwy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hzx
      exact Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hzx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs3 : (∑ x : ι, ∑ y : ι, ∑ z : ι, ∑ w : ι,
      if x = w ∧ y = z then a x ^ 2 * a y ^ 2 else 0) = (∑ x : ι, a x ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hwx; simp [Ne.symm hwx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hzy
      exact Finset.sum_eq_zero fun w _ ↦ by simp [hzy.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs1, hs2, hs3] at hsum_le
  linarith

/-- Normalized `n`-qubit Rademacher state vector `r_b(x) = 2^{-n/2} (-1)^{b(x)}`. -/
noncomputable def rademacherVec (n : ℕ) (b : (Fin n → ZMod 2) → ZMod 2) : QubitHilbert (Fin n) :=
  WithLp.toLp 2 fun x : Fin n → ZMod 2 ↦
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ * rademacherSign (b x) : ℝ) : ℂ)

/-- Every `n`-qubit Rademacher vector `rademacherVec n b` is a unit vector. -/
theorem norm_rademacherVec (n : ℕ) (b : (Fin n → ZMod 2) → ZMod 2) :
    ‖rademacherVec n b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ x : Fin n → ZMod 2, ‖(rademacherVec n b).ofLp x‖ ^ 2) = 1 := by
    have hterm : ∀ x : Fin n → ZMod 2,
        ‖(rademacherVec n b).ofLp x‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ := fun x ↦ by
      simp only [rademacherVec, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        rademacherSign_sq, mul_one, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  rw [hsum, Real.sqrt_one]

private lemma rademacher_paley_zygmund {n : ℕ} {v : QubitHilbert (Fin n)} (hv : ‖v‖ = 1)
    [DecidablePred fun b : (Fin n → ZMod 2) → ZMod 2 ↦
      1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ v (rademacherVec n b)‖ ^ 2] :
    (((Finset.univ.filter fun b : (Fin n → ZMod 2) → ZMod 2 ↦
        1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ v (rademacherVec n b)‖ ^ 2).card : ℝ) /
      (2 ^ (2 ^ n) : ℝ)) ≥ 1 / 24 := by
  let ι := Fin n → ZMod 2
  have hcardι : Fintype.card ι = 2 ^ n := by
    simp [ι, ZMod.card, Fintype.card_fin]
  let a : ι → ℝ := fun x ↦ (v.ofLp x).re
  let c : ι → ℝ := fun x ↦ (v.ofLp x).im
  have hnorm_ac : (∑ x : ι, a x ^ 2) + (∑ x : ι, c x ^ 2) = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [a, c, sq]
  let S : (ι → ZMod 2) → ℝ := fun b ↦
    (∑ x : ι, rademacherSign (b x) * a x) ^ 2 + (∑ x : ι, rademacherSign (b x) * c x) ^ 2
  have hS_eq : ∀ b : ι → ZMod 2,
      ‖inner ℂ v (rademacherVec n b)‖ ^ 2 = (2 ^ n : ℝ)⁻¹ * S b := by
    intro b
    have hinner : inner ℂ v (rademacherVec n b) =
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ x : ι, (rademacherSign (b x) : ℂ) * (starRingEnd ℂ) (v.ofLp x) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [rademacherVec, RCLike.inner_apply, Complex.ofReal_mul]
      ring
    rw [hinner, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (∑ x : ι, (rademacherSign (b x) : ℂ) * (starRingEnd ℂ) (v.ofLp x)).re =
        ∑ x : ι, rademacherSign (b x) * a x := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [a]
    have him : (∑ x : ι, (rademacherSign (b x) : ℂ) * (starRingEnd ℂ) (v.ofLp x)).im =
        -(∑ x : ι, rademacherSign (b x) * c x) := by
      rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [c]
    rw [hre, him]
    dsimp only [S]
    ring
  have hES : (∑ b : ι → ZMod 2, S b) = (2 ^ (2 ^ n) : ℝ) := by
    simp only [S, Finset.sum_add_distrib, rademacher_second_moment_real, hcardι]
    rw [← mul_add, hnorm_ac, mul_one]
  have hES2 : (∑ b : ι → ZMod 2, S b ^ 2) ≤ 6 * (2 ^ (2 ^ n) : ℝ) := by
    have hterm : ∀ b : ι → ZMod 2,
        S b ^ 2 ≤ 2 * (∑ x : ι, rademacherSign (b x) * a x) ^ 4 +
          2 * (∑ x : ι, rademacherSign (b x) * c x) ^ 4 := fun b ↦ by
      dsimp only [S]
      nlinarith [sq_nonneg ((∑ x : ι, rademacherSign (b x) * a x) ^ 2 -
        (∑ x : ι, rademacherSign (b x) * c x) ^ 2)]
    calc ∑ b : ι → ZMod 2, S b ^ 2
        ≤ ∑ b : ι → ZMod 2, (2 * (∑ x : ι, rademacherSign (b x) * a x) ^ 4 +
            2 * (∑ x : ι, rademacherSign (b x) * c x) ^ 4) := Finset.sum_le_sum fun b _ ↦ hterm b
      _ = 2 * (∑ b : ι → ZMod 2, (∑ x : ι, rademacherSign (b x) * a x) ^ 4) +
            2 * (∑ b : ι → ZMod 2, (∑ x : ι, rademacherSign (b x) * c x) ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (3 * (2 ^ (2 ^ n) : ℝ) * (∑ x : ι, a x ^ 2) ^ 2) +
            2 * (3 * (2 ^ (2 ^ n) : ℝ) * (∑ x : ι, c x ^ 2) ^ 2) := by
          have ha4 := rademacher_fourth_moment_real a
          have hc4 := rademacher_fourth_moment_real c
          rw [hcardι] at ha4 hc4
          linarith
      _ ≤ 6 * (2 ^ (2 ^ n) : ℝ) * ((∑ x : ι, a x ^ 2) + (∑ x : ι, c x ^ 2)) ^ 2 := by
          have hnn1 : 0 ≤ ∑ x : ι, a x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hnn2 : 0 ≤ ∑ x : ι, c x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hprod : 0 ≤ (∑ x : ι, a x ^ 2) * (∑ x : ι, c x ^ 2) := mul_nonneg hnn1 hnn2
          have h2n : (0 : ℝ) ≤ (2 ^ (2 ^ n) : ℝ) := by positivity
          nlinarith
      _ = 6 * (2 ^ (2 ^ n) : ℝ) := by rw [hnorm_ac, one_pow, mul_one]
  set G : Finset (ι → ZMod 2) := Finset.univ.filter fun b ↦
    1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ v (rademacherVec n b)‖ ^ 2
  have hG_iff : ∀ b : ι → ZMod 2, b ∈ G ↔ (1 / 2 : ℝ) ≤ S b := fun b ↦ by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, hS_eq b]
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [one_div, mul_inv, mul_comm ((2 : ℝ)⁻¹), mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]
    norm_num
  have hsplit : (2 ^ (2 ^ n) : ℝ) ≤ (2 ^ (2 ^ n) : ℝ) / 2 + ∑ b ∈ G, S b := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ι → ZMod 2)))
      (p := fun b ↦ b ∈ G) S)
    have hGeq : Finset.univ.filter (fun b ↦ b ∈ G) = G := by ext b; simp
    rw [hGeq, hES] at hpart
    have hsmall : (∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ G), S b) ≤ (2 ^ (2 ^ n) : ℝ) / 2 := by
      calc ∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ G), S b
          ≤ ∑ _ ∈ Finset.univ.filter (fun b ↦ b ∉ G), (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hnot : b ∉ G := (Finset.mem_filter.mp hb).2
            rw [hG_iff] at hnot
            linarith
        _ ≤ ∑ _ : ι → ZMod 2, (1 / 2 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num
        _ = (2 ^ (2 ^ n) : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, hcardι,
              nsmul_eq_mul]
            push_cast; ring
    linarith
  have hcs : (∑ b ∈ G, S b) ^ 2 ≤ (G.card : ℝ) * ∑ b ∈ G, S b ^ 2 := by
    simpa [one_pow, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq G (fun _ ↦ (1 : ℝ)) S
  have hG_S2 : (∑ b ∈ G, S b ^ 2) ≤ 6 * (2 ^ (2 ^ n) : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hES2
  have hNpos : (0 : ℝ) < (2 ^ (2 ^ n) : ℝ) := by positivity
  have hhalf_sq : ((2 ^ (2 ^ n) : ℝ) / 2) ^ 2 ≤ (G.card : ℝ) * (6 * (2 ^ (2 ^ n) : ℝ)) := by
    have h1 : (2 ^ (2 ^ n) : ℝ) / 2 ≤ ∑ b ∈ G, S b := by linarith
    have h2 : ((2 ^ (2 ^ n) : ℝ) / 2) ^ 2 ≤ (∑ b ∈ G, S b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (G.card : ℝ) * (∑ b ∈ G, S b ^ 2) ≤ (G.card : ℝ) * (6 * (2 ^ (2 ^ n) : ℝ)) :=
      mul_le_mul_of_nonneg_left hG_S2 (Nat.cast_nonneg _)
    linarith
  rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hNpos]
  nlinarith

/-! ### 2. Spectral gap and power-iteration convergence for rank-1 perturbations -/

/-- Normalize a vector in `QubitHilbert (Fin n)`, falling back to `ketZero n` if it is zero. -/
noncomputable def normalizeState {n : ℕ} (v : QubitHilbert (Fin n)) : QubitHilbert (Fin n) :=
  @ite _ (‖v‖ = 0) (Classical.propDecidable _) (ketZero n) (((‖v‖⁻¹ : ℝ) : ℂ) • v)

/-- `normalizeState v` always has Euclidean norm `1`. -/
theorem norm_normalizeState {n : ℕ} (v : QubitHilbert (Fin n)) :
    ‖normalizeState v‖ = 1 := by
  classical
  unfold normalizeState
  split_ifs with h0
  · exact norm_ketZero n
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]

/-- On any nonzero vector, `normalizeState v` rescales `v` by `‖v‖⁻¹`. -/
theorem normalizeState_of_ne_zero {n : ℕ} {v : QubitHilbert (Fin n)} (hv : ‖v‖ ≠ 0) :
    normalizeState v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  simp only [normalizeState, hv, ↓reduceIte]

/-- `T` steps of power iteration on `H` starting from `v`, returning the normalized iterate. -/
noncomputable def powerIter {n : ℕ} (H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    ℕ → QubitHilbert (Fin n) → QubitHilbert (Fin n)
  | 0, v => normalizeState v
  | T + 1, v => normalizeState (H.toEuclideanLin (powerIter H T v))

/-- Every power-iteration output `powerIter H T v` is a unit vector. -/
theorem norm_powerIter {n : ℕ} (H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (T : ℕ) (v : QubitHilbert (Fin n)) :
    ‖powerIter H T v‖ = 1 := by
  cases T <;> exact norm_normalizeState _

private lemma powerIter_eq_scale_pow {n : ℕ} (H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (T : ℕ) (v : QubitHilbert (Fin n))
    (hnonzero : ∀ t ≤ T, (H.toEuclideanLin ^ t) v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ powerIter H T v = (c : ℂ) • (H.toEuclideanLin ^ T) v := by
  induction T with
  | zero =>
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (hnonzero 0 le_rfl)
      refine ⟨‖v‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr (hnonzero 0 le_rfl)), ?_⟩
      simp [powerIter, normalizeState, hv0]
  | succ T ih =>
      obtain ⟨c, hc, hT⟩ := ih (fun t ht ↦ hnonzero t (Nat.le_succ_of_le ht))
      have hsucc_ne : (H.toEuclideanLin ^ (T + 1)) v ≠ 0 := hnonzero (T + 1) le_rfl
      have hstep_eq : H.toEuclideanLin (powerIter H T v) =
          (c : ℂ) • (H.toEuclideanLin ^ (T + 1)) v := by
        rw [hT, map_smul, pow_succ', mul_apply_eq_comp]
      have hstep_ne : H.toEuclideanLin (powerIter H T v) ≠ 0 := by
        rw [hstep_eq]
        exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hsucc_ne
      have hnorm_ne : ‖H.toEuclideanLin (powerIter H T v)‖ ≠ 0 := norm_ne_zero_iff.mpr hstep_ne
      refine ⟨‖H.toEuclideanLin (powerIter H T v)‖⁻¹ * c,
        mul_pos (inv_pos.mpr (norm_pos_iff.mpr hstep_ne)) hc, ?_⟩
      simp only [powerIter, normalizeState, hnorm_ne, ↓reduceIte]
      rw [hstep_eq, smul_smul, Complex.ofReal_mul]

/-- Choose the candidate state with maximum Rayleigh quotient `\mathrm{Re}\langle w, H w\rangle`
from a nonempty finite family `cand : Fin R → QubitHilbert (Fin n)` (`R > 0`). -/
noncomputable def argmaxRayleigh {n R : ℕ} (hR : 0 < R)
    (H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (cand : Fin R → QubitHilbert (Fin n)) : QubitHilbert (Fin n) :=
  let scores : Fin R → ℝ := fun j ↦ (inner ℂ (cand j) (H.toEuclideanLin (cand j))).re
  let best := Finset.exists_max_image (Finset.univ : Finset (Fin R)) scores
    ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  cand best.choose

private lemma argmaxRayleigh_mem {n R : ℕ} (hR : 0 < R)
    (H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (cand : Fin R → QubitHilbert (Fin n)) :
    ∃ j : Fin R, argmaxRayleigh hR H cand = cand j :=
  ⟨_, rfl⟩

private lemma argmaxRayleigh_ge {n R : ℕ} (hR : 0 < R)
    (H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (cand : Fin R → QubitHilbert (Fin n)) (j : Fin R) :
    (inner ℂ (cand j) (H.toEuclideanLin (cand j))).re ≤
      (inner ℂ (argmaxRayleigh hR H cand) (H.toEuclideanLin (argmaxRayleigh hR H cand))).re := by
  let scores : Fin R → ℝ := fun i ↦ (inner ℂ (cand i) (H.toEuclideanLin (cand i))).re
  let best := Finset.exists_max_image (Finset.univ : Finset (Fin R)) scores
    ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  exact best.choose_spec.2 j (Finset.mem_univ j)

/-- Classical randomized power-iteration post-processing for MUB classical shadows. -/
noncomputable def tomographyPostProcess (n M R T : ℕ) (hR : 0 < R)
    (f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2))
    (seeds : Fin R → (Fin n → ZMod 2) → ZMod 2) : QubitHilbert (Fin n) :=
  let H := mubEmpiricalShadow n M f
  argmaxRayleigh hR H fun j ↦ powerIter H T (rademacherVec n (seeds j))

/-- The output of `tomographyPostProcess` is always a unit vector. -/
theorem norm_tomographyPostProcess (n M R T : ℕ) (hR : 0 < R)
    (f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2))
    (seeds : Fin R → (Fin n → ZMod 2) → ZMod 2) :
    ‖tomographyPostProcess n M R T hR f seeds‖ = 1 := by
  obtain ⟨j, hj⟩ := argmaxRayleigh_mem hR (mubEmpiricalShadow n M f)
    (fun j ↦ powerIter (mubEmpiricalShadow n M f) T (rademacherVec n (seeds j)))
  rw [tomographyPostProcess, hj]
  exact norm_powerIter _ _ _

/-- Explicit classical operation count of `tomographyPostProcess`:
tallying `M` MUB outcomes into a histogram (`M * (n + 1)` ops) plus `R` restarts of `T + 1`
histogram-based MUB matvecs and Rayleigh-quotient evaluations. -/
def tomographyPostProcessOps (n M R T : ℕ) : ℕ :=
  M * (n + 1) + R * (T + 1) * ((2 ^ n + 1) * (6 * n ^ 2 + 20 * n + 4) * 2 ^ n + 2 ^ n)

/-- Explicit arithmetic formula for `tomographyPostProcessOps`. -/
theorem tomographyPostProcessOps_eq (n M R T : ℕ) :
    tomographyPostProcessOps n M R T =
      M * (n + 1) + R * (T + 1) * ((2 ^ n + 1) * (6 * n ^ 2 + 20 * n + 4) * 2 ^ n + 2 ^ n) := by
  rfl

/-- `tomographyPostProcessOps` is monotone in `(n, M, T)`. -/
theorem tomographyPostProcessOps_mono {n₁ n₂ M₁ M₂ R T₁ T₂ : ℕ}
    (hn : n₁ ≤ n₂) (hM : M₁ ≤ M₂) (hT : T₁ ≤ T₂) :
    tomographyPostProcessOps n₁ M₁ R T₁ ≤ tomographyPostProcessOps n₂ M₂ R T₂ := by
  dsimp only [tomographyPostProcessOps]
  have h2m : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by norm_num) hn
  have hm2 : n₁ ^ 2 ≤ n₂ ^ 2 := Nat.pow_le_pow_left hn 2
  refine Nat.add_le_add (Nat.mul_le_mul hM (Nat.add_le_add_right hn 1)) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul_left R (Nat.add_le_add_right hT 1)) ?_
  refine Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right h2m 1)
    (by omega)) h2m) h2m

private lemma hermitian_rayleigh_eq_sum_eigenvalues {n : ℕ}
    {H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} (hH : H.IsHermitian)
    (w : QubitHilbert (Fin n)) :
    (inner ℂ w (H.toEuclideanLin w)).re =
      ∑ i : Fin n → ZMod 2, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr w i‖ ^ 2 := by
  have hw : w = ∑ i : Fin n → ZMod 2, hH.eigenvectorBasis.repr w i • hH.eigenvectorBasis i :=
    (hH.eigenvectorBasis.sum_repr w).symm
  have hHw : H.toEuclideanLin w = ∑ i : Fin n → ZMod 2,
      (hH.eigenvectorBasis.repr w i * (hH.eigenvalues i : ℂ)) • hH.eigenvectorBasis i := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis i, smul_smul]
    rfl
  have hinner : inner ℂ w (H.toEuclideanLin w) =
      inner ℂ (∑ i : Fin n → ZMod 2, hH.eigenvectorBasis.repr w i • hH.eigenvectorBasis i)
        (∑ i : Fin n → ZMod 2,
          (hH.eigenvectorBasis.repr w i * (hH.eigenvalues i : ℂ)) • hH.eigenvectorBasis i) := by
    rw [← hw, ← hHw]
  rw [hinner, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hH.eigenvectorBasis.orthonormal.1 i]
    simp only [RCLike.ofReal_one, one_pow, mul_one]
    have h1 : (starRingEnd ℂ) (hH.eigenvectorBasis.repr w i) *
        (hH.eigenvectorBasis.repr w i * (hH.eigenvalues i : ℂ)) =
        ((hH.eigenvalues i * ‖hH.eigenvectorBasis.repr w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
    rw [h1, Complex.ofReal_re]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, hH.eigenvectorBasis.orthonormal.2 (Ne.symm hji),
      mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pureState_rayleigh_eq {n : ℕ} (ψ w : QubitHilbert (Fin n)) :
    (inner ℂ w ((Cslib.Quantum.pureState ψ).toEuclideanLin w)).re =
      ‖inner ℂ ψ w‖ ^ 2 := by
  have heq : (Cslib.Quantum.pureState ψ).toEuclideanLin w = (inner ℂ ψ w) • ψ := by
    ext a
    change ((Cslib.Quantum.pureState ψ) *ᵥ w.ofLp) a = inner ℂ ψ w * ψ.ofLp a
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Cslib.Quantum.pureState_apply, RCLike.inner_apply, Complex.star_def]
    ring
  rw [heq, inner_smul_right]
  have h1 : inner ℂ w ψ = (starRingEnd ℂ) (inner ℂ ψ w) := (inner_conj_symm w ψ).symm
  rw [h1, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma spectral_gap_of_rank_one_perturb {n : ℕ}
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    {H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} (hH : H.IsHermitian)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hclose : ∀ x : QubitHilbert (Fin n),
      ‖(H - Cslib.Quantum.pureState ψ).toEuclideanLin x‖ ≤ η * ‖x‖) :
    ∃ i₁ : Fin n → ZMod 2,
      1 - η ≤ hH.eigenvalues i₁ ∧
      ∀ j : Fin n → ZMod 2, j ≠ i₁ → |hH.eigenvalues j| ≤ η := by
  have hRayψ : 1 - η ≤ (inner ℂ ψ (H.toEuclideanLin ψ)).re := by
    have hdiff : (inner ℂ ψ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin ψ)).re =
        (inner ℂ ψ (H.toEuclideanLin ψ)).re - 1 := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re,
        pureState_rayleigh_eq, inner_self_eq_norm_sq_to_K, hψ]
      simp
    have habs : |(inner ℂ ψ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin ψ)).re| ≤ η := by
      calc |(inner ℂ ψ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin ψ)).re|
          ≤ ‖inner ℂ ψ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin ψ)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖ψ‖ * ‖(H - Cslib.Quantum.pureState ψ).toEuclideanLin ψ‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (η * 1) := by
            rw [hψ, one_mul]
            simpa [hψ] using hclose ψ
        _ = η := by ring
    linarith [(abs_le.mp habs).1]
  have hsum1 : ∑ i : Fin n → ZMod 2, ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.repr.norm_map ψ
    rw [hψ, EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (· ^ 2) h1
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsq
  have hex : ∃ i₁ : Fin n → ZMod 2, 1 - η ≤ hH.eigenvalues i₁ := by
    by_contra hall
    push Not at hall
    have hpos : ∃ i₀ : Fin n → ZMod 2, 0 < ‖hH.eigenvectorBasis.repr ψ i₀‖ ^ 2 := by
      by_contra h0
      push Not at h0
      have hz : ∑ i : Fin n → ZMod 2, ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (sq_nonneg _)
      linarith
    rcases hpos with ⟨i₀, hi₀⟩
    have hlt : ∑ i : Fin n → ZMod 2, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 <
        1 - η := by
      calc ∑ i : Fin n → ZMod 2, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2
          < ∑ i : Fin n → ZMod 2, (1 - η) * ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 :=
            Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hall i).le (sq_nonneg _))
              ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hall i₀) hi₀⟩
        _ = 1 - η := by rw [← Finset.mul_sum, hsum1, mul_one]
    rw [hermitian_rayleigh_eq_sum_eigenvalues hH ψ] at hRayψ
    linarith
  rcases hex with ⟨i₁, hi₁⟩
  refine ⟨i₁, hi₁, fun j hj ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let v₁ := hH.eigenvectorBasis i₁
  let vj := hH.eigenvectorBasis j
  have hv₁1 : ‖v₁‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₁
  have hvj1 : ‖vj‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have horth : inner ℂ v₁ vj = 0 := hH.eigenvectorBasis.orthonormal.2 hj.symm
  have horth' : inner ℂ vj v₁ = 0 := hH.eigenvectorBasis.orthonormal.2 hj
  have hbound_orth : ∀ w : QubitHilbert (Fin n), inner ℂ ψ w = 0 →
      ‖H.toEuclideanLin w‖ ≤ η * ‖w‖ := fun w hw ↦ by
    have hρw : (Cslib.Quantum.pureState ψ).toEuclideanLin w = 0 := by
      ext a
      change ((Cslib.Quantum.pureState ψ) *ᵥ w.ofLp) a = 0
      have h1 : (Cslib.Quantum.pureState ψ).toEuclideanLin w = (inner ℂ ψ w) • ψ := by
        ext q
        change ((Cslib.Quantum.pureState ψ) *ᵥ w.ofLp) q = inner ℂ ψ w * ψ.ofLp q
        rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Cslib.Quantum.pureState_apply, RCLike.inner_apply, Complex.star_def]
        ring
      have h2 := congrFun (congrArg WithLp.ofLp h1) a
      simpa [hw] using h2
    have hsub : (H - Cslib.Quantum.pureState ψ).toEuclideanLin w = H.toEuclideanLin w := by
      rw [map_sub, LinearMap.sub_apply, hρw, sub_zero]
    rw [← hsub]
    exact hclose w
  let a := inner ℂ ψ v₁
  let b := inner ℂ ψ vj
  by_cases hb : b = 0
  · have hle := hbound_orth vj hb
    have heig : H.toEuclideanLin vj = (hH.eigenvalues j : ℂ) • vj :=
      hH.toEuclideanLin_eigenvectorBasis j
    rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hvj1, mul_one, mul_one] at hle
    linarith
  · let w := b • v₁ - a • vj
    have hw_orth : inner ℂ ψ w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      ring
    have hw_norm_sq : ‖w‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 := by
      have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w w := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have h2 : inner ℂ w w = ((‖b‖ ^ 2 + ‖a‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [w]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          horth, horth', inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁1, hvj1]
        simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, sub_zero, zero_sub,
          sub_neg_eq_add]
        rw [Complex.conj_mul', Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow,
          Complex.ofReal_pow]
      exact Complex.ofReal_injective (h1.trans h2)
    have hHw_eq : H.toEuclideanLin w =
        (b * (hH.eigenvalues i₁ : ℂ)) • v₁ - (a * (hH.eigenvalues j : ℂ)) • vj := by
      dsimp only [w]
      rw [map_sub, map_smul, map_smul, hH.toEuclideanLin_eigenvectorBasis i₁,
        hH.toEuclideanLin_eigenvectorBasis j, smul_smul, smul_smul]
      rfl
    have hHw_norm_sq : ‖H.toEuclideanLin w‖ ^ 2 =
        hH.eigenvalues i₁ ^ 2 * ‖b‖ ^ 2 + hH.eigenvalues j ^ 2 * ‖a‖ ^ 2 := by
      have h1 : ((‖H.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (H.toEuclideanLin w) (H.toEuclideanLin w) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have h2 : inner ℂ (H.toEuclideanLin w) (H.toEuclideanLin w) =
          ((hH.eigenvalues i₁ ^ 2 * ‖b‖ ^ 2 + hH.eigenvalues j ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [hHw_eq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          horth, horth', inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁1, hvj1]
        simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, sub_zero, zero_sub,
          sub_neg_eq_add]
        rw [Complex.conj_mul', Complex.conj_mul', norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          ← Complex.ofReal_pow, ← Complex.ofReal_pow, mul_pow, mul_pow, sq_abs, sq_abs,
          ← Complex.ofReal_add]
        congr 1; ring
      exact Complex.ofReal_injective (h1.trans h2)
    have hle_sq : ‖H.toEuclideanLin w‖ ^ 2 ≤ η ^ 2 * ‖w‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hbound_orth w hw_orth) 2
      simpa [mul_pow] using h
    rw [hHw_norm_sq, hw_norm_sq] at hle_sq
    have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    have hlam1_gt : η ^ 2 < hH.eigenvalues i₁ ^ 2 := by nlinarith
    have hlamj_gt : η ^ 2 < hH.eigenvalues j ^ 2 := by
      rw [← sq_abs (hH.eigenvalues j)]
      nlinarith [abs_nonneg (hH.eigenvalues j)]
    nlinarith [sq_nonneg ‖a‖]

private lemma powerIter_rayleigh_ge {n : ℕ}
    {H : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} (hH : H.IsHermitian)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {i₁ : Fin n → ZMod 2} (hi₁ : 1 - η ≤ hH.eigenvalues i₁)
    (hrest : ∀ j : Fin n → ZMod 2, j ≠ i₁ → |hH.eigenvalues j| ≤ η)
    {r : QubitHilbert (Fin n)} (hr1 : ‖r‖ = 1)
    (hgood : 1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ (hH.eigenvectorBasis i₁) r‖ ^ 2)
    {T : ℕ} (hT : 2 * (2 ^ n : ℝ) * ((1 / 15 : ℝ) ^ (2 * T)) ≤ η / 2) :
    1 - 2 * η ≤ (inner ℂ (powerIter H T r) (H.toEuclideanLin (powerIter H T r))).re := by
  have hpow_repr : ∀ (t : ℕ) (j : Fin n → ZMod 2),
      hH.eigenvectorBasis.repr ((H.toEuclideanLin ^ t) r) j =
        (hH.eigenvalues j : ℂ) ^ t * hH.eigenvectorBasis.repr r j := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih =>
        intro j
        have hstep : (H.toEuclideanLin ^ (t + 1)) r =
            H.toEuclideanLin ((H.toEuclideanLin ^ t) r) := by
          rw [pow_succ', mul_apply_eq_comp]
        rw [hstep, OrthonormalBasis.repr_apply_apply]
        have hself : H.toEuclideanLin = H.toEuclideanLin.adjoint := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
        conv_lhs => rw [hself]
        rw [LinearMap.adjoint_inner_right, ← hself, hH.toEuclideanLin_eigenvectorBasis j,
          inner_smul_left]
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal,
          ← OrthonormalBasis.repr_apply_apply, ih j, ← mul_assoc, pow_succ']
  have hnonzero : ∀ t ≤ T, (H.toEuclideanLin ^ t) r ≠ 0 := by
    intro t _ ht0
    have hcoord := congrArg (fun x ↦ hH.eigenvectorBasis.repr x i₁) ht0
    rw [map_zero, hpow_repr t i₁] at hcoord
    have hlam_ne : (hH.eigenvalues i₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hr_ne : hH.eigenvectorBasis.repr r i₁ ≠ 0 := by
      intro h0
      have hpos : 0 < ‖inner ℂ (hH.eigenvectorBasis i₁) r‖ ^ 2 :=
        lt_of_lt_of_le (by positivity) hgood
      rw [← OrthonormalBasis.repr_apply_apply, h0, norm_zero, zero_pow (by norm_num)] at hpos
      exact lt_irrefl 0 hpos
    exact mul_ne_zero (pow_ne_zero t hlam_ne) hr_ne (by simpa using hcoord)
  obtain ⟨c, hc, hw_eq⟩ := powerIter_eq_scale_pow H T r hnonzero
  set w := powerIter H T r
  have hw1 : ‖w‖ = 1 := norm_powerIter H T r
  have hcomp_w : ∀ j : Fin n → ZMod 2,
      ‖hH.eigenvectorBasis.repr w j‖ ^ 2 =
        c ^ 2 * (hH.eigenvalues j ^ (2 * T) * ‖hH.eigenvectorBasis.repr r j‖ ^ 2) := fun j ↦ by
    rw [hw_eq, map_smul, PiLp.smul_apply, hpow_repr T j, norm_smul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, ← pow_mul, mul_comm T 2, pow_mul, sq_abs, ← pow_mul]
  have hsum_w : ∑ j : Fin n → ZMod 2, ‖hH.eigenvectorBasis.repr w j‖ ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.repr.norm_map w
    rw [hw1, EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (· ^ 2) h1
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsq
  have hsum_r : ∑ j : Fin n → ZMod 2, ‖hH.eigenvectorBasis.repr r j‖ ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.repr.norm_map r
    rw [hr1, EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (· ^ 2) h1
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsq
  set tail := ∑ j ∈ Finset.univ.erase i₁, ‖hH.eigenvectorBasis.repr w j‖ ^ 2
  have htop_tail : ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 + tail = 1 := by
    dsimp only [tail]
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ ‖hH.eigenvectorBasis.repr w j‖ ^ 2)
      (Finset.mem_univ i₁), hsum_w]
  have htail_le : tail ≤ (η / 2) * ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 := by
    have htail_bd : tail ≤ c ^ 2 * η ^ (2 * T) := by
      dsimp only [tail]
      calc ∑ j ∈ Finset.univ.erase i₁, ‖hH.eigenvectorBasis.repr w j‖ ^ 2
          = ∑ j ∈ Finset.univ.erase i₁,
              c ^ 2 * (hH.eigenvalues j ^ (2 * T) * ‖hH.eigenvectorBasis.repr r j‖ ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ hcomp_w j
        _ ≤ ∑ j ∈ Finset.univ.erase i₁,
              c ^ 2 * (η ^ (2 * T) * ‖hH.eigenvectorBasis.repr r j‖ ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjne : j ≠ i₁ := Finset.ne_of_mem_erase hj
            have hpow_le : hH.eigenvalues j ^ (2 * T) ≤ η ^ (2 * T) := by
              rw [pow_mul, ← sq_abs, ← pow_mul]
              exact pow_le_pow_left₀ (abs_nonneg _) (hrest j hjne) (2 * T)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)) (sq_nonneg _)
        _ ≤ ∑ j : Fin n → ZMod 2, c ^ 2 * (η ^ (2 * T) * ‖hH.eigenvectorBasis.repr r j‖ ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = c ^ 2 * η ^ (2 * T) * ∑ j : Fin n → ZMod 2, ‖hH.eigenvectorBasis.repr r j‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = c ^ 2 * η ^ (2 * T) := by rw [hsum_r, mul_one]
    have htop_ge : c ^ 2 * ((1 - η) ^ (2 * T) * (1 / (2 * (2 ^ n : ℝ)))) ≤
        ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 := by
      rw [hcomp_w i₁]
      have hpow_ge : (1 - η) ^ (2 * T) ≤ hH.eigenvalues i₁ ^ (2 * T) :=
        pow_le_pow_left₀ (by linarith) hi₁ (2 * T)
      have hr_ge : 1 / (2 * (2 ^ n : ℝ)) ≤ ‖hH.eigenvectorBasis.repr r i₁‖ ^ 2 := by
        simpa [OrthonormalBasis.repr_apply_apply] using hgood
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpow_ge hr_ge (by positivity) (pow_nonneg (by linarith) _)) (sq_nonneg _)
    have hratio : η / (1 - η) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hratio_pow : (η / (1 - η)) ^ (2 * T) ≤ (1 / 15 : ℝ) ^ (2 * T) :=
      pow_le_pow_left₀ (div_nonneg hη0.le (by linarith)) hratio (2 * T)
    have hη_pow : η ^ (2 * T) ≤ (η / 2) * ((1 - η) ^ (2 * T) * (1 / (2 * (2 ^ n : ℝ)))) := by
      have h1 : 2 * (2 ^ n : ℝ) * (η / (1 - η)) ^ (2 * T) ≤ η / 2 :=
        (mul_le_mul_of_nonneg_left hratio_pow (by positivity)).trans hT
      have hpos1 : (0 : ℝ) < (1 - η) ^ (2 * T) := pow_pos (by linarith) _
      have hpos2 : (0 : ℝ) < 2 * (2 ^ n : ℝ) := by positivity
      rw [div_pow] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hpos1.le
      have h3 : 2 * (2 ^ n : ℝ) * (η ^ (2 * T) / (1 - η) ^ (2 * T)) * (1 - η) ^ (2 * T) =
          2 * (2 ^ n : ℝ) * η ^ (2 * T) := by
        field_simp [hpos1.ne']
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hpos2).le
      have h5 : 2 * (2 ^ n : ℝ) * η ^ (2 * T) * (2 * (2 ^ n : ℝ))⁻¹ = η ^ (2 * T) := by
        field_simp [hpos2.ne']
      rw [h5] at h4
      simpa [one_div, mul_assoc] using h4
    calc tail ≤ c ^ 2 * η ^ (2 * T) := htail_bd
      _ ≤ c ^ 2 * ((η / 2) * ((1 - η) ^ (2 * T) * (1 / (2 * (2 ^ n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hη_pow (sq_nonneg _)
      _ = (η / 2) * (c ^ 2 * ((1 - η) ^ (2 * T) * (1 / (2 * (2 ^ n : ℝ))))) := by ring
      _ ≤ (η / 2) * ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_left htop_ge (by positivity)
  have htail_le_half : tail ≤ η / 2 := by
    have htop_le1 : ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 ≤ 1 := by
      have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    nlinarith
  rw [hermitian_rayleigh_eq_sum_eigenvalues hH w,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  have htail_ray :
      -η * tail ≤ ∑ j ∈ Finset.univ.erase i₁,
        hH.eigenvalues j * ‖hH.eigenvectorBasis.repr w j‖ ^ 2 := by
    calc -η * tail = ∑ j ∈ Finset.univ.erase i₁, (-η) * ‖hH.eigenvectorBasis.repr w j‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.univ.erase i₁, hH.eigenvalues j * ‖hH.eigenvectorBasis.repr w j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hge : -η ≤ hH.eigenvalues j := (abs_le.mp (hrest j (Finset.ne_of_mem_erase hj))).1
            exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
  have htop_ray : (1 - η) * (1 - tail) ≤
      hH.eigenvalues i₁ * ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 := by
    have heq : ‖hH.eigenvectorBasis.repr w i₁‖ ^ 2 = 1 - tail := by linarith
    rw [heq]
    have htail_le1 : tail ≤ 1 := by linarith
    exact mul_le_mul_of_nonneg_right hi₁ (by linarith)
  have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- **Randomized power-iteration guarantee**: for any fixed MUB shadow `f` within operator-norm
error `η ≤ 1 / 16` of `|ψ⟩⟨ψ|` and `T` with `2 * 2^n * (1/15)^(2T) ≤ η / 2`, over `R > 0`
independent uniform Rademacher starting vectors, `tomographyPostProcess` returns a unit state
within trace distance `√(3η)` of `|ψ⟩` with failure probability at most `(23/24)^R`. -/
theorem tomographyPostProcess_good {n M R T : ℕ} (hR : 0 < R)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hclose : ∀ x : QubitHilbert (Fin n),
      ‖(mubEmpiricalShadow n M f - Cslib.Quantum.pureState ψ).toEuclideanLin x‖ ≤ η * ‖x‖)
    (hT : 2 * (2 ^ n : ℝ) * ((1 / 15 : ℝ) ^ (2 * T)) ≤ η / 2)
    (pSeeds : PMF (Fin R → (Fin n → ZMod 2) → ZMod 2))
    (hpSeeds : ∀ s, pSeeds s = ∏ _ : Fin R, ((2 ^ (2 ^ n) : ℕ) : ENNReal)⁻¹) :
    (pSeeds.toOuterMeasure {s |
      Real.sqrt (3 * η) <
        Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState (tomographyPostProcess n M R T hR f s))}).toReal ≤
      (23 / 24 : ℝ) ^ R := by
  classical
  let H := mubEmpiricalShadow n M f
  have hH : H.IsHermitian := mubEmpiricalShadow_isHermitian n M f
  obtain ⟨i₁, hi₁, hrest⟩ := spectral_gap_of_rank_one_perturb hψ hH hη0 hη1 hclose
  let v₁ := hH.eigenvectorBasis i₁
  have hv₁1 : ‖v₁‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₁
  let BadSeed : Set ((Fin n → ZMod 2) → ZMod 2) :=
    {b | ‖inner ℂ v₁ (rademacherVec n b)‖ ^ 2 < 1 / (2 * (2 ^ n : ℝ))}
  have hsub : {s : Fin R → (Fin n → ZMod 2) → ZMod 2 |
      Real.sqrt (3 * η) <
        Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState (tomographyPostProcess n M R T hR f s))} ⊆
      {s | ∀ j : Fin R, s j ∈ BadSeed} := by
    intro s hs j
    by_contra hnot
    change ¬ (‖inner ℂ v₁ (rademacherVec n (s j))‖ ^ 2 < 1 / (2 * (2 ^ n : ℝ))) at hnot
    push Not at hnot
    have hray_j := powerIter_rayleigh_ge hH hη0 hη1 hi₁ hrest (norm_rademacherVec n (s j)) hnot hT
    set φ := tomographyPostProcess n M R T hR f s
    have hφ1 : ‖φ‖ = 1 := norm_tomographyPostProcess n M R T hR f s
    have hray_φ : 1 - 2 * η ≤ (inner ℂ φ (H.toEuclideanLin φ)).re :=
      hray_j.trans
        (argmaxRayleigh_ge hR H (fun i ↦ powerIter H T (rademacherVec n (s i))) j)
    have hdiff_φ : |(inner ℂ φ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin φ)).re| ≤ η := by
      calc |(inner ℂ φ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin φ)).re|
          ≤ ‖inner ℂ φ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin φ)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖(H - Cslib.Quantum.pureState ψ).toEuclideanLin φ‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (η * 1) := by rw [hφ1, one_mul]; simpa [hφ1] using hclose φ
        _ = η := by ring
    have hfid : 1 - 3 * η ≤ ‖inner ℂ ψ φ‖ ^ 2 := by
      have heq : (inner ℂ φ ((H - Cslib.Quantum.pureState ψ).toEuclideanLin φ)).re =
          (inner ℂ φ (H.toEuclideanLin φ)).re - ‖inner ℂ ψ φ‖ ^ 2 := by
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, pureState_rayleigh_eq]
      linarith [(abs_le.mp hdiff_φ).2]
    have htd : Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) ≤
        Real.sqrt (3 * η) := by
      rw [traceDistance_pureState hψ hφ1]
      exact Real.sqrt_le_sqrt (by linarith)
    exact lt_irrefl _ (lt_of_lt_of_le hs htd)
  let BadFin : Finset ((Fin n → ZMod 2) → ZMod 2) :=
    Finset.univ.filter fun b ↦ ¬ (1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ v₁ (rademacherVec n b)‖ ^ 2)
  have hbad_card : (BadFin.card : ℝ) / (2 ^ (2 ^ n) : ℝ) ≤ 23 / 24 := by
    have hgood := rademacher_paley_zygmund hv₁1
    set GoodFin := Finset.univ.filter fun b : (Fin n → ZMod 2) → ZMod 2 ↦
      1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ v₁ (rademacherVec n b)‖ ^ 2
    have hsum_card : GoodFin.card + BadFin.card = 2 ^ (2 ^ n) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun b : (Fin n → ZMod 2) → ZMod 2 ↦
          1 / (2 * (2 ^ n : ℝ)) ≤ ‖inner ℂ v₁ (rademacherVec n b)‖ ^ 2)
        (fun _ ↦ (1 : ℕ))
      have htot : (Finset.univ : Finset ((Fin n → ZMod 2) → ZMod 2)).card = 2 ^ (2 ^ n) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simpa [GoodFin, BadFin, htot] using h1
    have hsum_r : (GoodFin.card : ℝ) + (BadFin.card : ℝ) = (2 ^ (2 ^ n) : ℝ) := by
      exact_mod_cast hsum_card
    have hpos : (0 : ℝ) < (2 ^ (2 ^ n) : ℝ) := by positivity
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hpos] at hgood
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hprob_eq : (pSeeds.toOuterMeasure {s | ∀ j : Fin R, s j ∈ BadSeed}).toReal =
      ((BadFin.card : ℝ) / (2 ^ (2 ^ n) : ℝ)) ^ R := by
    have hdec : ∀ s : Fin R → (Fin n → ZMod 2) → ZMod 2,
        (∀ j, s j ∈ BadSeed) ↔ ∀ j, s j ∈ BadFin := fun s ↦ by
      refine forall_congr' fun j ↦ ?_
      simp [BadSeed, BadFin]
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ ↦ by
        by_cases hs : ∀ j, s j ∈ BadSeed
        · rw [Set.indicator_of_mem hs]; exact pSeeds.apply_ne_top s
        · rw [Set.indicator_of_notMem hs]; exact ENNReal.zero_ne_top]
    have hterm : ∀ s : Fin R → (Fin n → ZMod 2) → ZMod 2,
        ({s | ∀ j : Fin R, s j ∈ BadSeed}.indicator (⇑pSeeds) s).toReal =
          ∏ j : Fin R, if s j ∈ BadFin then ((2 ^ (2 ^ n) : ℝ))⁻¹ else 0 := fun s ↦ by
      by_cases hs : ∀ j, s j ∈ BadSeed
      · rw [Set.indicator_of_mem hs, hpSeeds s, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : s j ∈ BadFin := (hdec s).mp hs j
        simp only [hj, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        push_cast; rfl
      · rw [Set.indicator_of_notMem hs, ENNReal.toReal_zero]
        have hex : ∃ j : Fin R, s j ∉ BadFin := by
          by_contra hall
          push Not at hall
          exact hs ((hdec s).mpr hall)
        rcases hex with ⟨j₀, hj₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])).symm
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (b : (Fin n → ZMod 2) → ZMod 2) ↦
      if b ∈ BadFin then ((2 ^ (2 ^ n) : ℝ))⁻¹ else 0)]
    have hinner : (∑ b : (Fin n → ZMod 2) → ZMod 2,
        if b ∈ BadFin then ((2 ^ (2 ^ n) : ℝ))⁻¹ else 0) =
        (BadFin.card : ℝ) / (2 ^ (2 ^ n) : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    simp_rw [hinner]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmono : (pSeeds.toOuterMeasure {s |
      Real.sqrt (3 * η) <
        Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState (tomographyPostProcess n M R T hR f s))}).toReal ≤
      (pSeeds.toOuterMeasure {s | ∀ j : Fin R, s j ∈ BadSeed}).toReal :=
    ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSeeds _))
      (pSeeds.toOuterMeasure.mono hsub)
  rw [hprob_eq] at hmono
  exact hmono.trans (pow_le_pow_left₀ (by positivity) hbad_card R)

end

end Papers.arxiv_2308_07014
