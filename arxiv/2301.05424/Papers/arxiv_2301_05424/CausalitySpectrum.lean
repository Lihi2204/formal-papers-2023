module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "A Causal Formulation
   of Dissipative Relativistic Fluid Dynamics with or without Diffusion", arXiv:2301.05424 (v1),
   https://arxiv.org/abs/2301.05424v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05424.HyperbolicityCausality
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# HKM Definiteness, Causality, Sharp Causality, and Characteristic Speeds

Formalization of the remaining Section 4 results of `arXiv:2301.05424v1`:
1. Covariant Hughes--Kato--Marsden (HKM) definiteness (`IsHKMDefinite`, `IsHKMFluidDefinite`),
   their sharp algebraic characterizations `0 < σ ∧ 0 < 4 / 3 * η + tildeZeta` (and `χ < chiMaxHKM`
   in the polytropic regime), and a concrete numerical counterexample for `χ > chiMaxHKM`,
   plus rest-frame HKM matrix definiteness.
2. Causality (`IsCausalSymbol`, `IsCausalFluidSymbol`, equivalent to `η ≤ σ` / `χ ≤ chiStar`)
   and sharp causality (`σ = η` / `χ = chiStar`, null symbol vanishing, timelike/spacelike
   definiteness).
3. Characteristic speed spectrum (`CharSpeed`, `CharFluidSpeed`, exact 4-block orthogonal
   decomposition showing `λ² = 1 ∨ σ λ² = η`, subluminal bound `|λ| ≤ 1 ↔ η ≤ σ`, and
   strict luminality `|λ| = 1 ↔ σ = η`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_05424

open PseudoEuclidean TauCeti.Manifold
open scoped BigOperators Matrix

/-! ### 1. Hughes-Kato-Marsden Definiteness -/

section HKMDefiniteness

/-- Covariant Hughes--Kato--Marsden (HKM) definiteness condition for the 5×5 principal symbol
at 4-velocity `U`: there exists a timelike covector `H` with `-M(H)` positive definite and `M(N)`
positive definite for every nonzero `N` Minkowski-orthogonal to `H`. -/
def IsHKMDefinite (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  ∃ H : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin H ∧
    (-symbolMat η tildeZeta σ χ μ θ U H).PosDef ∧
    ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
      (symbolMat η tildeZeta σ χ μ θ U N).PosDef

/-- Definitional unfolding of `IsHKMDefinite`. -/
theorem isHKMDefinite_def : IsHKMDefinite = fun η tildeZeta σ χ μ θ U ↦
    ∃ H : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin H ∧
      (-symbolMat η tildeZeta σ χ μ θ U H).PosDef ∧
      ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
        (symbolMat η tildeZeta σ χ μ θ U N).PosDef := by rfl

/-- Characterization of `IsHKMDefinite` by definition. -/
@[simp] theorem isHKMDefinite_apply (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) :
    IsHKMDefinite η tildeZeta σ χ μ θ U ↔
      ∃ H : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin H ∧
        (-symbolMat η tildeZeta σ χ μ θ U H).PosDef ∧
        ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
          (symbolMat η tildeZeta σ χ μ θ U N).PosDef := by exact Iff.rfl

/-- Covariant HKM definiteness condition for the 4×4 diffusion-free (`μ = 0`) fluid symbol. -/
def IsHKMFluidDefinite (η tildeZeta σ χ θ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  ∃ H : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin H ∧
    (-symbolFluidMat η tildeZeta σ χ θ U H).PosDef ∧
    ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
      (symbolFluidMat η tildeZeta σ χ θ U N).PosDef

/-- Definitional unfolding of `IsHKMFluidDefinite`. -/
theorem isHKMFluidDefinite_def : IsHKMFluidDefinite = fun η tildeZeta σ χ θ U ↦
    ∃ H : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin H ∧
      (-symbolFluidMat η tildeZeta σ χ θ U H).PosDef ∧
      ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
        (symbolFluidMat η tildeZeta σ χ θ U N).PosDef := by rfl

/-- Characterization of `IsHKMFluidDefinite` by definition. -/
@[simp] theorem isHKMFluidDefinite_apply (η tildeZeta σ χ θ : ℝ) (U : Fin 4 → ℝ) :
    IsHKMFluidDefinite η tildeZeta σ χ θ U ↔
      ∃ H : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin H ∧
        (-symbolFluidMat η tildeZeta σ χ θ U H).PosDef ∧
        ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
          (symbolFluidMat η tildeZeta σ χ θ U N).PosDef := by exact Iff.rfl

private theorem bilinear_polarize {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (u v : n → ℝ) :
    (u + v) ⬝ᵥ (M *ᵥ (u + v)) - (u - v) ⬝ᵥ (M *ᵥ (u - v)) = 4 * (u ⬝ᵥ (M *ᵥ v)) := by
  have hsym : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
    simpa [star_trivial] using (hM.star_dotProduct_mulVec_comm u v).symm
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, hsym]
  ring

private theorem eq_of_quadForm_eq {n : Type*} [Fintype n] {M R : Matrix n n ℝ}
    (hM : M.IsHermitian) (hR : R.IsHermitian) (hQ : ∀ v, v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (R *ᵥ v)) :
    M = R := by
  classical
  have hbil : ∀ u v, u ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (R *ᵥ v) := fun u v ↦ by
    have h4 : 4 * (u ⬝ᵥ (M *ᵥ v)) = 4 * (u ⬝ᵥ (R *ᵥ v)) := by
      rw [← bilinear_polarize hM, ← bilinear_polarize hR, hQ (u + v), hQ (u - v)]
    linarith
  ext a b
  have h := hbil (Pi.single a 1) (Pi.single b 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private theorem exists_nonzero_orth {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (z : Fin 4 → ℝ) :
    ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ minkowskiInner U w = 0 ∧ minkowskiInner z w = 0 := by
  have hU0 : U 0 ≠ 0 := hU.apply_zero_ne_zero
  let a : ℝ := z 1 - z 0 * U 1 / U 0
  let b : ℝ := z 2 - z 0 * U 2 / U 0
  let s : Fin 3 → ℝ := if a = 0 ∧ b = 0 then ![1, 0, 0] else ![-b, a, 0]
  let w : Fin 4 → ℝ := Fin.cons (α := fun _ ↦ ℝ) ((U 1 * s 0 + U 2 * s 1 + U 3 * s 2) / U 0) s
  have hw0 : w 0 = (U 1 * s 0 + U 2 * s 1 + U 3 * s 2) / U 0 := rfl
  have hw1 : w 1 = s 0 := rfl
  have hw2 : w 2 = s 1 := rfl
  have hw3 : w 3 = s 2 := rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hw
    have hs0 : s 0 = 0 := by rw [← hw1]; exact congrFun hw 1
    have hs1 : s 1 = 0 := by rw [← hw2]; exact congrFun hw 2
    by_cases hab : a = 0 ∧ b = 0
    · dsimp only [s] at hs0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h)] at hs0; norm_num at hs0
    · dsimp only [s] at hs0 hs1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)] at hs0 hs1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at hs0 hs1
      exact hab ⟨hs1, hs0⟩
  · rw [minkowskiInner_apply, hw0, hw1, hw2, hw3]; field_simp [hU0]; ring
  · rw [minkowskiInner_apply, hw0, hw1, hw2, hw3]
    by_cases hab : a = 0 ∧ b = 0
    · have hs : s = ![1, 0, 0] := ite_eq_left_iff.mpr fun h ↦ absurd hab h
      have ha : z 1 * U 0 - z 0 * U 1 = 0 := by
        have h1 : a = 0 := hab.1; dsimp only [a] at h1; field_simp [hU0] at h1; linarith
      rw [hs]; norm_num; field_simp [hU0]; linarith
    · have hs : s = ![-b, a, 0] := ite_eq_right_iff.mpr fun h ↦ absurd h hab
      rw [hs]; dsimp only [a, b]; norm_num; field_simp [hU0]; ring

/-- For any unit timelike 4-velocity `U`, there exists a unit spacelike vector `N` orthogonal
to `U`. -/
theorem exists_unit_orth {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) :
    ∃ N : Fin 4 → ℝ, minkowskiInner U N = 0 ∧ minkowskiInner N N = 1 := by
  obtain ⟨w, hw0, hUw, _⟩ := exists_nonzero_orth hU 0
  have hw_nonneg : 0 ≤ minkowskiInner w w := minkowskiInner_self_nonneg_of_orth hU hUw
  have hw_ne : minkowskiInner w w ≠ 0 :=
    mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUw).mp hw0
  have hw_pos : 0 < minkowskiInner w w := lt_of_le_of_ne hw_nonneg hw_ne.symm
  let r : ℝ := Real.sqrt (minkowskiInner w w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · rw [minkowskiInner_smul_right, hUw, mul_zero]
  · rw [minkowskiInner_smul_left, minkowskiInner_smul_right, ← mul_assoc]
    have hr2 : r ^ 2 = minkowskiInner w w := Real.sq_sqrt hw_pos.le
    field_simp [hr_pos.ne']; rw [hr2]

private theorem lowerIndex_ne_zero_iff (v : Fin 4 → ℝ) : lowerIndex v ≠ 0 ↔ v ≠ 0 :=
  ⟨fun h hv ↦ h (by ext α; simp [hv]),
    fun hv h ↦ hv (by rw [← lowerIndex_lowerIndex v, h]; ext α; simp)⟩

private theorem snoc_zero_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    Fin.snoc (α := fun _ ↦ ℝ) v 0 ≠ 0 :=
  fun h ↦ hv (by ext i; simpa [Fin.snoc_castSucc] using congrFun h i.castSucc)

private theorem snoc_zero_last (v : Fin 4 → ℝ) : Fin.snoc (α := fun _ ↦ ℝ) v 0 4 = 0 := by
  rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]

private theorem fin5_ne_zero_cases {V : Fin 5 → ℝ} (hV : V ≠ 0) :
    Fin.init V ≠ 0 ∨ V 4 ≠ 0 := by
  by_cases h4 : V 4 = 0
  · refine Or.inl fun hinit ↦ hV ?_
    ext a; cases a using Fin.lastCases with
    | last => exact h4
    | cast i => exact congrFun hinit i
  · exact Or.inr h4

private theorem vel_sq_add_orth_pos {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) {v : Fin 4 → ℝ}
    (hv : v ≠ 0) :
    0 < velParallel U (lowerIndex v) ^ 2 +
      minkowskiInner (velOrth U (lowerIndex v)) (velOrth U (lowerIndex v)) := by
  set w := lowerIndex v
  have hw_ne : w ≠ 0 := (lowerIndex_ne_zero_iff v).mpr hv
  have ho_nonneg : 0 ≤ minkowskiInner (velOrth U w) (velOrth U w) :=
    minkowskiInner_self_nonneg_of_orth hU (minkowskiInner_velOrth hU w)
  by_cases hp : velParallel U w = 0
  · have ho_ne : velOrth U w ≠ 0 := fun ho0 ↦ hw_ne (by rw [vel_decomp U w, hp, ho0]; simp)
    have ho_pos : 0 < minkowskiInner (velOrth U w) (velOrth U w) :=
      lt_of_le_of_ne ho_nonneg
        (Ne.symm (mt (minkowskiInner_self_eq_zero_iff_of_orth hU
          (minkowskiInner_velOrth hU w)).mp ho_ne))
    linarith [sq_nonneg (velParallel U w)]
  · linarith [sq_pos_of_ne_zero hp]

private theorem minkowskiInner_zero_left (v : Fin 4 → ℝ) : minkowskiInner 0 v = 0 := by
  simp [minkowskiInner_apply]

private theorem minkowskiInner_zero_right (v : Fin 4 → ℝ) : minkowskiInner v 0 = 0 := by
  simp [minkowskiInner_apply]

private theorem quad5_pos_of_pos_coeffs {c₁ c₂ c₃ : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hc3 : 0 < c₃) {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) {V : Fin 5 → ℝ} (hV : V ≠ 0) :
    0 < c₁ * velParallel U (lowerIndex (Fin.init V)) ^ 2 +
      c₂ * minkowskiInner (velOrth U (lowerIndex (Fin.init V)))
        (velOrth U (lowerIndex (Fin.init V))) +
      c₃ * V 4 ^ 2 := by
  set p := velParallel U (lowerIndex (Fin.init V))
  set q := minkowskiInner (velOrth U (lowerIndex (Fin.init V)))
    (velOrth U (lowerIndex (Fin.init V)))
  have hq : 0 ≤ q := minkowskiInner_self_nonneg_of_orth hU (minkowskiInner_velOrth hU _)
  rcases fin5_ne_zero_cases hV with hinit | h4
  · have hpq := vel_sq_add_orth_pos hU hinit
    change 0 < p ^ 2 + q at hpq
    by_cases hq0 : q = 0
    · have hp2 : 0 < p ^ 2 := by linarith
      nlinarith [mul_pos hc1 hp2, mul_nonneg hc2.le hq, mul_nonneg hc3.le (sq_nonneg (V 4))]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      nlinarith [mul_nonneg hc1.le (sq_nonneg p), mul_pos hc2 hq_pos,
        mul_nonneg hc3.le (sq_nonneg (V 4))]
  · have h3 : 0 < c₃ * V 4 ^ 2 := mul_pos hc3 (sq_pos_of_ne_zero h4)
    nlinarith [mul_nonneg hc1.le (sq_nonneg p), mul_nonneg hc2.le hq]

private theorem symbolMat_quadForm_snoc_zero (η tildeZeta σ χ μ θ : ℝ) {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (ξ v : Fin 4 → ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) v 0 ⬝ᵥ
        (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v 0) =
      v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v) := by
  rw [symbolMat_quadForm η tildeZeta σ χ μ θ hU ξ _,
    symbolFluidMat_quadForm η tildeZeta σ χ θ hU ξ v, snoc_zero_last, Fin.init_snoc]
  ring

private theorem symbolMat_timelike_neg_posDef_of_lowerU (η tildeZeta σ χ μ θ : ℝ)
    {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hθ : 0 < θ) (hχ : 0 < χ) (hσ : 0 < σ)
    (hμ : 0 < μ) :
    (-symbolMat η tildeZeta σ χ μ θ U (lowerIndex U)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (symbolMat_isHermitian η tildeZeta σ χ μ θ U (lowerIndex U)).neg fun V hV ↦ ?_
  rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial, neg_pos,
    symbolMat_quadForm η tildeZeta σ χ μ θ hU (lowerIndex U) V]
  have hζ : lowerIndex (lowerIndex U) = U := lowerIndex_lowerIndex U
  have hp : velParallel U U = 1 := by rw [velParallel_eq, (isUnitTimelike_eq U).mp hU]; ring
  have ho : velOrth U U = 0 := by rw [velOrth_eq, (isUnitTimelike_eq U).mp hU]; simp
  rw [hζ, hp, ho]
  simp only [minkowskiInner_zero_left, one_pow, zero_sub, mul_neg, mul_one, mul_zero,
    add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hpos := quad5_pos_of_pos_coeffs (mul_pos hχ (sq_pos_of_pos hθ)) (mul_pos hσ hθ) hμ hU hV
  linarith

private theorem symbolFluidMat_timelike_neg_posDef_of_lowerU (η tildeZeta σ χ θ : ℝ)
    {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hθ : 0 < θ) (hχ : 0 < χ) (hσ : 0 < σ) :
    (-symbolFluidMat η tildeZeta σ χ θ U (lowerIndex U)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (symbolFluidMat_isHermitian η tildeZeta σ χ θ U (lowerIndex U)).neg fun v hv ↦ ?_
  rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial,
    ← symbolMat_quadForm_snoc_zero η tildeZeta σ χ 1 θ hU (lowerIndex U) v]
  simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using
    (Matrix.posDef_iff_dotProduct_mulVec.mp
      (symbolMat_timelike_neg_posDef_of_lowerU η tildeZeta σ χ 1 θ hU hθ hχ hσ one_pos)).2
      (snoc_zero_ne_zero hv)

private theorem orth_quad_pos_est {b p q r η tildeZeta χ θ : ℝ}
    (hb : 0 < b) (hq : 0 ≤ q) (hr : r ^ 2 ≤ b * q) (hpq : 0 < p ^ 2 + q)
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (htz : 0 < 4 / 3 * η + tildeZeta) :
    0 < χ * θ ^ 2 * b * p ^ 2 + η * θ * b * q + (1 / 3 * η + tildeZeta) * θ * r ^ 2 := by
  by_cases hq0 : q = 0
  · have hr_sq : r ^ 2 = 0 := le_antisymm (by simpa [hq0] using hr) (sq_nonneg r)
    have hp_pos : 0 < p ^ 2 := by linarith
    have h1 : 0 < χ * θ ^ 2 * b * p ^ 2 := by positivity
    rw [hq0, hr_sq]
    linarith
  · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hqr_pos : 0 < η * θ * b * q + (1 / 3 * η + tildeZeta) * θ * r ^ 2 := by
      by_cases hge : 0 ≤ 1 / 3 * η + tildeZeta
      · have h1 : 0 < η * θ * b * q := by positivity
        have h2 : 0 ≤ (1 / 3 * η + tildeZeta) * θ * r ^ 2 := by positivity
        linarith
      · have hcoef : (1 / 3 * η + tildeZeta) * θ ≤ 0 :=
          (mul_neg_of_neg_of_pos (not_le.mp hge) hθ).le
        have hbound := mul_le_mul_of_nonpos_left hr hcoef
        have hpos : 0 < (4 / 3 * η + tildeZeta) * θ * b * q := by positivity
        linarith
    linarith [show 0 ≤ χ * θ ^ 2 * b * p ^ 2 by positivity]

private theorem symbolMat_orth_posDef_of_orth (η tildeZeta σ χ μ θ : ℝ)
    {U N : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hμ : 0 < μ) (htz : 0 < 4 / 3 * η + tildeZeta) (hN : N ≠ 0)
    (hUN : minkowskiInner (lowerIndex U) N = 0) :
    (symbolMat η tildeZeta σ χ μ θ U N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (symbolMat_isHermitian η tildeZeta σ χ μ θ U N) fun V hV ↦ ?_
  rw [star_trivial, symbolMat_quadForm η tildeZeta σ χ μ θ hU N V]
  set ζ := lowerIndex N
  have hζ_ne : ζ ≠ 0 := (lowerIndex_ne_zero_iff N).mpr hN
  have hUζ : minkowskiInner U ζ = 0 := by
    rw [← lowerIndex_lowerIndex U, minkowskiInner_lowerIndex]
    exact hUN
  have hpζ : velParallel U ζ = 0 := by rw [velParallel_eq, hUζ, neg_zero]
  have hoζ : velOrth U ζ = ζ := by rw [velOrth_eq, hUζ, zero_smul, add_zero]
  have hb_nonneg : 0 ≤ minkowskiInner ζ ζ := minkowskiInner_self_nonneg_of_orth hU hUζ
  have hb_ne : minkowskiInner ζ ζ ≠ 0 :=
    mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUζ).mp hζ_ne
  have hb_pos : 0 < minkowskiInner ζ ζ := lt_of_le_of_ne hb_nonneg hb_ne.symm
  rw [hpζ, hoζ]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero]
  set b := minkowskiInner ζ ζ
  set p := velParallel U (lowerIndex (Fin.init V))
  set w_o := velOrth U (lowerIndex (Fin.init V))
  set q := minkowskiInner w_o w_o
  set r := minkowskiInner ζ w_o
  have hq : 0 ≤ q := minkowskiInner_self_nonneg_of_orth hU (minkowskiInner_velOrth hU _)
  have hr : r ^ 2 ≤ b * q := sq_minkowskiInner_orth_le hU hUζ (minkowskiInner_velOrth hU _)
  rcases fin5_ne_zero_cases hV with hinit | h4
  · have hpq : 0 < p ^ 2 + q := vel_sq_add_orth_pos hU hinit
    have hmain := orth_quad_pos_est hb_pos hq hr hpq hθ hη hχ htz
    linarith [show 0 ≤ μ * b * V 4 ^ 2 by positivity]
  · have h4pos : 0 < μ * b * V 4 ^ 2 := mul_pos (mul_pos hμ hb_pos) (sq_pos_of_ne_zero h4)
    have hmain_nn : 0 ≤ χ * θ ^ 2 * b * p ^ 2 + η * θ * b * q +
        (1 / 3 * η + tildeZeta) * θ * r ^ 2 := by
      by_cases hpq0 : p ^ 2 + q = 0
      · have hq0 : q = 0 := by nlinarith [sq_nonneg p]
        have hr0 : r ^ 2 = 0 := le_antisymm (by simpa [hq0] using hr) (sq_nonneg r)
        rw [hq0, hr0]
        simp only [mul_zero, add_zero]
        positivity
      · exact (orth_quad_pos_est hb_pos hq hr
          (lt_of_le_of_ne (by positivity) (Ne.symm hpq0)) hθ hη hχ htz).le
    linarith

private theorem symbolFluidMat_orth_posDef_of_orth (η tildeZeta σ χ θ : ℝ)
    {U N : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (htz : 0 < 4 / 3 * η + tildeZeta) (hN : N ≠ 0)
    (hUN : minkowskiInner (lowerIndex U) N = 0) :
    (symbolFluidMat η tildeZeta σ χ θ U N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (symbolFluidMat_isHermitian η tildeZeta σ χ θ U N) fun v hv ↦ ?_
  rw [star_trivial, ← symbolMat_quadForm_snoc_zero η tildeZeta σ χ 1 θ hU N v]
  simpa [star_trivial] using
    (Matrix.posDef_iff_dotProduct_mulVec.mp
      (symbolMat_orth_posDef_of_orth η tildeZeta σ χ 1 θ hU hθ hη hχ one_pos htz hN hUN)).2
      (snoc_zero_ne_zero hv)

private theorem sigma_pos_of_fluid_timelike_neg_posDef {η tildeZeta σ χ θ : ℝ} {U H : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η)
    (hH_time : IsTimelikeVec minkowskiBilin H)
    (hPos : ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < -(v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U H *ᵥ v))) :
    0 < σ := by
  set ζ := lowerIndex H
  obtain ⟨w, hw0, hUw, hζw⟩ := exists_nonzero_orth hU (velOrth U ζ)
  have hvpos := hPos (lowerIndex w) ((lowerIndex_ne_zero_iff w).mpr hw0)
  rw [neg_pos, symbolFluidMat_quadForm η tildeZeta σ χ θ hU H (lowerIndex w)] at hvpos
  rw [lowerIndex_lowerIndex] at hvpos
  have hpw : velParallel U w = 0 := by rw [velParallel_eq, hUw, neg_zero]
  have how : velOrth U w = w := by rw [velOrth_eq, hUw, zero_smul, add_zero]
  rw [hpw, how, hζw] at hvpos
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, add_zero] at hvpos
  have hq_ne : minkowskiInner w w ≠ 0 :=
    mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUw).mp hw0
  have hq : 0 < minkowskiInner w w :=
    lt_of_le_of_ne (minkowskiInner_self_nonneg_of_orth hU hUw) hq_ne.symm
  have hH_lt : minkowskiInner ζ ζ < 0 := by
    dsimp only [ζ]
    rw [minkowskiInner_lowerIndex]
    exact (isTimelikeVec_minkowskiBilin_iff H).mp hH_time
  rw [minkowskiInner_decomp hU ζ ζ] at hH_lt
  set a := velParallel U ζ
  set b := minkowskiInner (velOrth U ζ) (velOrth U ζ)
  have hb_nonneg : 0 ≤ b := minkowskiInner_self_nonneg_of_orth hU (minkowskiInner_velOrth hU ζ)
  have ha2_pos : 0 < a ^ 2 := by linarith
  have hfactor : 0 < (σ * a ^ 2 - η * b) * θ * minkowskiInner w w := by linarith
  have hdiff : 0 < σ * a ^ 2 - η * b :=
    pos_of_mul_pos_left (pos_of_mul_pos_left hfactor hq.le) hθ.le
  have hηb : 0 ≤ η * b := mul_nonneg hη.le hb_nonneg
  have hσa2 : 0 < σ * a ^ 2 := by linarith
  exact pos_of_mul_pos_left hσa2 ha2_pos.le

private theorem four_third_eta_add_tildeZeta_pos_of_fluid_orth_posDef
    {η tildeZeta σ χ θ : ℝ} {U H : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ)
    (hOrth : ∀ N : Fin 4 → ℝ, N ≠ 0 → minkowskiInner H N = 0 →
      ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U N *ᵥ v)) :
    0 < 4 / 3 * η + tildeZeta := by
  obtain ⟨ζ, hζ_ne, hUζ, hHζ⟩ := exists_nonzero_orth hU (lowerIndex H)
  let N := lowerIndex ζ
  have hN : N ≠ 0 := (lowerIndex_ne_zero_iff ζ).mpr hζ_ne
  have hHN : minkowskiInner H N = 0 := by
    dsimp only [N]
    rw [← lowerIndex_lowerIndex H, minkowskiInner_lowerIndex]
    exact hHζ
  have hpos := hOrth N hN hHN N hN
  rw [symbolFluidMat_quadForm η tildeZeta σ χ θ hU N N] at hpos
  have hζN : lowerIndex N = ζ := lowerIndex_lowerIndex ζ
  have hpζ : velParallel U ζ = 0 := by rw [velParallel_eq, hUζ, neg_zero]
  have hoζ : velOrth U ζ = ζ := by rw [velOrth_eq, hUζ, zero_smul, add_zero]
  rw [hζN, hpζ, hoζ] at hpos
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, zero_add] at hpos
  have hs_ne : minkowskiInner ζ ζ ≠ 0 :=
    mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUζ).mp hζ_ne
  have hs : 0 < minkowskiInner ζ ζ :=
    lt_of_le_of_ne (minkowskiInner_self_nonneg_of_orth hU hUζ) hs_ne.symm
  have hid : 0 < (4 / 3 * η + tildeZeta) * θ * minkowskiInner ζ ζ ^ 2 := by linarith
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hid (sq_pos_of_ne_zero hs.ne').le) hθ.le

/-- Exact algebraic characterization of covariant HKM definiteness (`IsHKMDefinite`) for the
5×5 principal symbol. -/
theorem isHKMDefinite_iff {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ) :
    IsHKMDefinite η tildeZeta σ χ μ θ U ↔ 0 < σ ∧ 0 < 4 / 3 * η + tildeZeta := by
  constructor
  · intro hHKM
    obtain ⟨H, hHtime, hNeg, hPos⟩ := (isHKMDefinite_apply _ _ _ _ _ _ _).mp hHKM
    refine ⟨?_, ?_⟩
    · refine sigma_pos_of_fluid_timelike_neg_posDef (tildeZeta := tildeZeta) (χ := χ)
        hU hθ hη hHtime fun v hv ↦ ?_
      rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ μ θ hU H v]
      simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp hNeg).2 (snoc_zero_ne_zero hv)
    · refine four_third_eta_add_tildeZeta_pos_of_fluid_orth_posDef (σ := σ) (χ := χ) (H := H)
        hU hθ fun N hN hHN v hv ↦ ?_
      rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ μ θ hU N v]
      simpa [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp (hPos N hN hHN)).2 (snoc_zero_ne_zero hv)
  · rintro ⟨hσ, htz⟩
    refine (isHKMDefinite_apply _ _ _ _ _ _ _).mpr ⟨lowerIndex U, ?_, ?_, ?_⟩
    · rw [isTimelikeVec_minkowskiBilin_iff, minkowskiInner_lowerIndex, (isUnitTimelike_eq U).mp hU]
      norm_num
    · exact symbolMat_timelike_neg_posDef_of_lowerU η tildeZeta σ χ μ θ hU hθ hχ hσ hμ
    · exact fun N hN hUN ↦ symbolMat_orth_posDef_of_orth η tildeZeta σ χ μ θ hU hθ hη hχ hμ htz
        hN hUN

/-- When `σ = (4 / 3) η + tildeZeta`, covariant HKM definiteness holds iff `σ > 0`. -/
theorem isHKMDefinite_iff_sigma_pos {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    IsHKMDefinite η tildeZeta σ χ μ θ U ↔ 0 < σ := by
  rw [isHKMDefinite_iff hU hθ hη hχ hμ, ← hrel, and_self]

/-- In the ideal polytropic regime, covariant HKM definiteness holds iff `χ < chiMaxHKM`. -/
theorem isHKMDefinite_polytropic_iff {m γ θ h η ζ χ μ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hact : IsDissipationActive η ζ χ μ) :
    IsHKMDefinite η (tildeZeta m γ θ h η ζ χ μ) (sigmaCoeff m γ θ h η ζ χ μ) χ μ θ U ↔
      χ < chiMaxHKM m γ θ h η ζ μ := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rcases (isDissipationActive_iff η ζ χ μ).mp hact with ⟨hη, _, hχ, hμ⟩
  rw [isHKMDefinite_iff_sigma_pos hU hθ hη hχ hμ (sigmaCoeff_eq hγ1 hγ2 hm hmh)]
  exact sigmaCoeff_pos_iff hθ hm hmh hγ1 hγ2

/-- Violation of `0 < σ` makes covariant HKM definiteness fail. -/
theorem not_isHKMDefinite_of_sigma_le_zero {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hσ : σ ≤ 0) :
    ¬ IsHKMDefinite η tildeZeta σ χ μ θ U := by
  intro hHKM
  obtain ⟨H, hHtime, hNeg, _⟩ := (isHKMDefinite_apply _ _ _ _ _ _ _).mp hHKM
  have hpos : 0 < σ := sigma_pos_of_fluid_timelike_neg_posDef (tildeZeta := tildeZeta) (χ := χ)
      hU hθ hη hHtime fun v hv ↦ by
    rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ μ θ hU H v]
    simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using
      (Matrix.posDef_iff_dotProduct_mulVec.mp hNeg).2 (snoc_zero_ne_zero hv)
  linarith

/-- Explicit numerical counterexample: at `m = 1, γ = 3 / 2, θ = 1, n = 1, η = 1,
ζ = 0, μ = 1`, taking `χ = 5 > chiMaxHKM (= 38 / 9)` violates HKM definiteness while
satisfying every standing ideal polytropic and active dissipation hypothesis. -/
theorem poly_chiMaxHKM_counterexample :
    let m : ℝ := 1
    let γ : ℝ := 3 / 2
    let θ : ℝ := 1
    let n : ℝ := 1
    let p : ℝ := n * θ
    let ρ : ℝ := 3
    let h : ℝ := specificEnthalpy ρ p n
    let η : ℝ := 1
    let ζ : ℝ := 0
    let χ : ℝ := 5
    let μ : ℝ := 1
    IsPolytropicParams m γ ∧ IsPolytropicEOS m γ ρ p n ∧ p = n * θ ∧ m < h ∧
      IsDissipationActive η ζ χ μ ∧ 0 < θ ∧ IsUnitTimelike restVelocity ∧
      chiMaxHKM m γ θ h η ζ μ < χ ∧
      ¬ IsHKMDefinite η (tildeZeta m γ θ h η ζ χ μ) (sigmaCoeff m γ θ h η ζ χ μ)
        χ μ θ restVelocity := by
  dsimp only
  have hh : specificEnthalpy 3 (1 * 1) 1 = 4 := by
    rw [specificEnthalpy_apply]; norm_num
  have hpoly : IsPolytropicParams 1 (3 / 2) := by
    rw [isPolytropicParams_iff]; norm_num
  have heos : IsPolytropicEOS 1 (3 / 2) 3 (1 * 1) 1 := by
    rw [isPolytropicEOS_iff]; norm_num
  have hact : IsDissipationActive 1 0 5 1 := by
    rw [isDissipationActive_iff]; norm_num
  have hchi : chiMaxHKM 1 (3 / 2) 1 (specificEnthalpy 3 (1 * 1) 1) 1 0 1 < 5 := by
    rw [hh, chiMaxHKM_apply]; norm_num
  have hnot : ¬ IsHKMDefinite 1 (tildeZeta 1 (3 / 2) 1 (specificEnthalpy 3 (1 * 1) 1) 1 0 5 1)
      (sigmaCoeff 1 (3 / 2) 1 (specificEnthalpy 3 (1 * 1) 1) 1 0 5 1) 5 1 1 restVelocity := by
    rw [isHKMDefinite_polytropic_iff hpoly (by rw [hh]; norm_num) one_pos
      isUnitTimelike_restVelocity hact]
    exact not_lt.mpr hchi.le
  exact ⟨hpoly, heos, rfl, by rw [hh]; norm_num, hact, one_pos, isUnitTimelike_restVelocity,
    hchi, hnot⟩

/-- Rest-frame timelike HKM matrix `-M(U_♭)` at `U = restVelocity` is positive definite when
`θ, σ, χ, μ > 0`. -/
theorem symbolMat_rest_time_neg_posDef (η tildeZeta σ χ μ θ : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hχ : 0 < χ) (hμ : 0 < μ) :
    (-symbolMat η tildeZeta σ χ μ θ restVelocity (lowerIndex restVelocity)).PosDef :=
  symbolMat_timelike_neg_posDef_of_lowerU η tildeZeta σ χ μ θ isUnitTimelike_restVelocity
    hθ hχ hσ hμ

private theorem restVelocity_orth_of_spatial_unit {N : Fin 4 → ℝ}
    (hN0 : N 0 = 0) (hN1 : ∑ k : Fin 3, N k.succ ^ 2 = 1) :
    N ≠ 0 ∧ minkowskiInner (lowerIndex restVelocity) N = 0 :=
  ⟨fun h0 ↦ by simp [h0] at hN1, by simp [minkowskiInner_apply, lowerIndex_apply, hN0]⟩

/-- Rest-frame spacelike HKM matrix `M(N)` at `U = restVelocity` is positive definite for unit
spatial `N` when `θ, η, χ, μ > 0` and `(4 / 3) η + tildeZeta > 0`. -/
theorem symbolMat_rest_space_posDef (η tildeZeta σ χ μ θ : ℝ) {N : Fin 4 → ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ) (htz : 0 < 4 / 3 * η + tildeZeta)
    (hN0 : N 0 = 0) (hN1 : ∑ k : Fin 3, N k.succ ^ 2 = 1) :
    (symbolMat η tildeZeta σ χ μ θ restVelocity N).PosDef :=
  let ⟨hN, hUN⟩ := restVelocity_orth_of_spatial_unit hN0 hN1
  symbolMat_orth_posDef_of_orth η tildeZeta σ χ μ θ isUnitTimelike_restVelocity
    hθ hη hχ hμ htz hN hUN

/-- Exact algebraic characterization of covariant HKM definiteness (`IsHKMFluidDefinite`) for the
4×4 diffusion-free (`μ = 0`) fluid symbol. -/
theorem isHKMFluidDefinite_iff {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) :
    IsHKMFluidDefinite η tildeZeta σ χ θ U ↔ 0 < σ ∧ 0 < 4 / 3 * η + tildeZeta := by
  constructor
  · intro hHKM
    obtain ⟨H, hHtime, hNeg, hPos⟩ := (isHKMFluidDefinite_apply _ _ _ _ _ _).mp hHKM
    refine ⟨?_, ?_⟩
    · refine sigma_pos_of_fluid_timelike_neg_posDef (tildeZeta := tildeZeta) (χ := χ)
        hU hθ hη hHtime fun v hv ↦ ?_
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hNeg).2 hv
      simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using hpos
    · refine four_third_eta_add_tildeZeta_pos_of_fluid_orth_posDef (σ := σ) (χ := χ) (H := H)
        hU hθ fun N hN hHN v hv ↦ ?_
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (hPos N hN hHN)).2 hv
  · rintro ⟨hσ, htz⟩
    refine (isHKMFluidDefinite_apply _ _ _ _ _ _).mpr ⟨lowerIndex U, ?_, ?_, ?_⟩
    · rw [isTimelikeVec_minkowskiBilin_iff, minkowskiInner_lowerIndex, (isUnitTimelike_eq U).mp hU]
      norm_num
    · exact symbolFluidMat_timelike_neg_posDef_of_lowerU η tildeZeta σ χ θ hU hθ hχ hσ
    · exact fun N hN hUN ↦ symbolFluidMat_orth_posDef_of_orth η tildeZeta σ χ θ hU hθ hη hχ htz
        hN hUN

/-- When `σ = (4 / 3) η + tildeZeta`, 4×4 fluid HKM definiteness holds iff `σ > 0`. -/
theorem isHKMFluidDefinite_iff_sigma_pos {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    IsHKMFluidDefinite η tildeZeta σ χ θ U ↔ 0 < σ := by
  rw [isHKMFluidDefinite_iff hU hθ hη hχ, ← hrel, and_self]

/-- In the diffusion-free (`μ = 0`) ideal polytropic regime, 4×4 fluid HKM definiteness holds iff
`χ < chiMaxHKM`. -/
theorem isHKMFluidDefinite_polytropic_iff {m γ θ h η ζ χ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hnd : IsDissipationNoDiff η ζ χ 0) :
    IsHKMFluidDefinite η (tildeZeta m γ θ h η ζ χ 0) (sigmaCoeff m γ θ h η ζ χ 0) χ θ U ↔
      χ < chiMaxHKM m γ θ h η ζ 0 := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rcases (isDissipationNoDiff_iff η ζ χ 0).mp hnd with ⟨hη, _, hχ, _⟩
  rw [isHKMFluidDefinite_iff_sigma_pos hU hθ hη hχ (sigmaCoeff_eq hγ1 hγ2 hm hmh)]
  exact sigmaCoeff_pos_iff hθ hm hmh hγ1 hγ2

/-- Violation of `0 < σ` makes 4×4 fluid HKM definiteness fail. -/
theorem not_isHKMFluidDefinite_of_sigma_le_zero {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hσ : σ ≤ 0) :
    ¬ IsHKMFluidDefinite η tildeZeta σ χ θ U := by
  intro hHKM
  obtain ⟨H, hHtime, hNeg, _⟩ := (isHKMFluidDefinite_apply _ _ _ _ _ _).mp hHKM
  have hpos : 0 < σ := sigma_pos_of_fluid_timelike_neg_posDef (tildeZeta := tildeZeta) (χ := χ)
      hU hθ hη hHtime fun v hv ↦ by
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hNeg).2 hv
    simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using hp
  linarith

/-- Rest-frame timelike 4×4 fluid HKM matrix `-M_{fluid}(U_♭)` is positive definite when
`θ, σ, χ > 0`. -/
theorem symbolFluidMat_rest_time_neg_posDef (η tildeZeta σ χ θ : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hχ : 0 < χ) :
    (-symbolFluidMat η tildeZeta σ χ θ restVelocity (lowerIndex restVelocity)).PosDef :=
  symbolFluidMat_timelike_neg_posDef_of_lowerU η tildeZeta σ χ θ isUnitTimelike_restVelocity
    hθ hχ hσ

/-- Rest-frame spacelike 4×4 fluid HKM matrix `M_{fluid}(N)` is positive definite for unit spatial
`N` when `θ, η, χ > 0` and `(4 / 3) η + tildeZeta > 0`. -/
theorem symbolFluidMat_rest_space_posDef (η tildeZeta σ χ θ : ℝ) {N : Fin 4 → ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (htz : 0 < 4 / 3 * η + tildeZeta)
    (hN0 : N 0 = 0) (hN1 : ∑ k : Fin 3, N k.succ ^ 2 = 1) :
    (symbolFluidMat η tildeZeta σ χ θ restVelocity N).PosDef :=
  let ⟨hN, hUN⟩ := restVelocity_orth_of_spatial_unit hN0 hN1
  symbolFluidMat_orth_posDef_of_orth η tildeZeta σ χ θ isUnitTimelike_restVelocity
    hθ hη hχ htz hN hUN

end HKMDefiniteness

/-! ### 2. Causality and Sharp Causality -/

section Causality

/-- Causality condition for the 5×5 principal symbol at 4-velocity `U`: `-M(ξ)` is positive
definite for every timelike covector `ξ`. -/
def IsCausalSymbol (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
    (-symbolMat η tildeZeta σ χ μ θ U ξ).PosDef

/-- Definitional unfolding of `IsCausalSymbol`. -/
theorem isCausalSymbol_def : IsCausalSymbol = fun η tildeZeta σ χ μ θ U ↦
    ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
      (-symbolMat η tildeZeta σ χ μ θ U ξ).PosDef := by rfl

/-- Characterization of `IsCausalSymbol` by definition. -/
@[simp] theorem isCausalSymbol_apply (η tildeZeta σ χ μ θ : ℝ) (U : Fin 4 → ℝ) :
    IsCausalSymbol η tildeZeta σ χ μ θ U ↔
      ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
        (-symbolMat η tildeZeta σ χ μ θ U ξ).PosDef := by exact Iff.rfl

/-- Causality condition for the 4×4 diffusion-free (`μ = 0`) fluid symbol at 4-velocity `U`:
`-M_{fluid}(ξ)` is positive definite for every timelike covector `ξ`. -/
def IsCausalFluidSymbol (η tildeZeta σ χ θ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
    (-symbolFluidMat η tildeZeta σ χ θ U ξ).PosDef

/-- Definitional unfolding of `IsCausalFluidSymbol`. -/
theorem isCausalFluidSymbol_def : IsCausalFluidSymbol = fun η tildeZeta σ χ θ U ↦
    ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
      (-symbolFluidMat η tildeZeta σ χ θ U ξ).PosDef := by rfl

/-- Characterization of `IsCausalFluidSymbol` by definition. -/
@[simp] theorem isCausalFluidSymbol_apply (η tildeZeta σ χ θ : ℝ) (U : Fin 4 → ℝ) :
    IsCausalFluidSymbol η tildeZeta σ χ θ U ↔
      ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
        (-symbolFluidMat η tildeZeta σ χ θ U ξ).PosDef := by exact Iff.rfl

private theorem eta_le_sigma_of_fluid_causal {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η)
    (hC : ∀ ξ : Fin 4 → ℝ, IsTimelikeVec minkowskiBilin ξ →
      ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < -(v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v))) :
    η ≤ σ := by
  obtain ⟨N, hUN, hNN⟩ := exists_unit_orth hU
  obtain ⟨w, hw0, hUw, hNw⟩ := exists_nonzero_orth hU N
  have hq_ne : minkowskiInner w w ≠ 0 :=
    mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUw).mp hw0
  have hq : 0 < minkowskiInner w w :=
    lt_of_le_of_ne (minkowskiInner_self_nonneg_of_orth hU hUw) hq_ne.symm
  have hbound : ∀ t : ℝ, 1 < t → η < σ * t ^ 2 := by
    intro t ht
    let ζ : Fin 4 → ℝ := t • U + N
    let ξ : Fin 4 → ℝ := lowerIndex ζ
    have hζζ : minkowskiInner ζ ζ = -(t ^ 2) + 1 := by
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
        minkowskiInner_smul_right, minkowskiInner_comm N U, hUN, hNN, (isUnitTimelike_eq U).mp hU]
      ring
    have hξ_time : IsTimelikeVec minkowskiBilin ξ := by
      rw [isTimelikeVec_minkowskiBilin_iff, show ξ = lowerIndex ζ from rfl,
        minkowskiInner_lowerIndex, hζζ]
      nlinarith
    have hvpos := hC ξ hξ_time (lowerIndex w) ((lowerIndex_ne_zero_iff w).mpr hw0)
    rw [neg_pos, symbolFluidMat_quadForm η tildeZeta σ χ θ hU ξ (lowerIndex w),
      lowerIndex_lowerIndex, lowerIndex_lowerIndex] at hvpos
    have hUζ : minkowskiInner U ζ = -t := by
      dsimp only [ζ]
      rw [minkowskiInner_add_right, minkowskiInner_smul_right, (isUnitTimelike_eq U).mp hU, hUN]
      ring
    have hpζ : velParallel U ζ = t := by rw [velParallel_eq, hUζ]; ring
    have hoζ : velOrth U ζ = N := by
      dsimp only [ζ]
      rw [velOrth_eq, hUζ, neg_smul, add_comm (t • U) N, add_assoc, add_neg_cancel, add_zero]
    have hpw : velParallel U w = 0 := by rw [velParallel_eq, hUw, neg_zero]
    have how : velOrth U w = w := by rw [velOrth_eq, hUw, zero_smul, add_zero]
    rw [hpζ, hoζ, hpw, how, hNN, hNw] at hvpos
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, add_zero] at hvpos
    have hfac : 0 < (σ * t ^ 2 - η) * θ * minkowskiInner w w := by linarith
    have hdiff : 0 < σ * t ^ 2 - η :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hfac hq.le) hθ.le
    linarith
  by_contra hlt
  push Not at hlt
  by_cases hσ : σ ≤ 0
  · have h2 : η < σ * (2 : ℝ) ^ 2 := hbound 2 (by norm_num)
    nlinarith
  · push Not at hσ
    let r : ℝ := (1 + η / σ) / 2
    have hr1 : 1 < r := by
      have h1 : 1 < η / σ := (one_lt_div hσ).mpr hlt
      dsimp only [r]; linarith
    have ht1 : 1 < Real.sqrt r := (Real.lt_sqrt zero_le_one).mpr (by simpa using hr1)
    have hbt := hbound (Real.sqrt r) ht1
    rw [Real.sq_sqrt (by linarith)] at hbt
    have hmul : σ * r = (σ + η) / 2 := by dsimp only [r]; field_simp [hσ.ne']
    linarith

private theorem causal_quad_pos_of_eta_le_sigma {η tildeZeta σ χ μ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hrel : σ = 4 / 3 * η + tildeZeta) (hησ : η ≤ σ)
    (hξ : IsTimelikeVec minkowskiBilin ξ) {V : Fin 5 → ℝ} (hV : V ≠ 0) :
    0 < -(V ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ V)) := by
  rw [symbolMat_quadForm η tildeZeta σ χ μ θ hU ξ V]
  set ζ := lowerIndex ξ
  have hζ_lt : minkowskiInner ζ ζ < 0 := by
    rw [show ζ = lowerIndex ξ from rfl, minkowskiInner_lowerIndex]
    exact (isTimelikeVec_minkowskiBilin_iff ξ).mp hξ
  rw [minkowskiInner_decomp hU ζ ζ] at hζ_lt
  set a := velParallel U ζ
  set b := minkowskiInner (velOrth U ζ) (velOrth U ζ)
  have hsub : 0 < a ^ 2 - b := by linarith
  set p := velParallel U (lowerIndex (Fin.init V))
  set w_o := velOrth U (lowerIndex (Fin.init V))
  set q := minkowskiInner w_o w_o
  set r := minkowskiInner (velOrth U ζ) w_o
  have hq : 0 ≤ q := minkowskiInner_self_nonneg_of_orth hU (minkowskiInner_velOrth hU _)
  have hr : r ^ 2 ≤ b * q :=
    sq_minkowskiInner_orth_le hU (minkowskiInner_velOrth hU ζ) (minkowskiInner_velOrth hU _)
  have htz : 1 / 3 * η + tildeZeta = σ - η := by linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le hη hησ
  have hr_bound : (σ - η) * r ^ 2 ≤ (σ - η) * (b * q) :=
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hησ)
  have hpos_lower := quad5_pos_of_pos_coeffs (mul_pos (mul_pos hχ (sq_pos_of_pos hθ)) hsub)
    (mul_pos (mul_pos hσ_pos hsub) hθ) (mul_pos hμ hsub) hU hV
  change 0 < χ * θ ^ 2 * (a ^ 2 - b) * p ^ 2 + σ * (a ^ 2 - b) * θ * q +
    μ * (a ^ 2 - b) * V 4 ^ 2 at hpos_lower
  rw [htz]
  nlinarith

/-- Exact algebraic characterization of causality (`IsCausalSymbol`) when `σ = (4 / 3) η +
tildeZeta`: `-M(ξ)` is positive definite for all timelike `ξ` iff `η ≤ σ`. -/
theorem isCausalSymbol_iff_of_rel {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    IsCausalSymbol η tildeZeta σ χ μ θ U ↔ η ≤ σ := by
  constructor
  · intro hC
    refine eta_le_sigma_of_fluid_causal (tildeZeta := tildeZeta) (χ := χ)
      hU hθ hη fun ξ hξ v hv ↦ ?_
    rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ μ θ hU ξ v]
    simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using
      (Matrix.posDef_iff_dotProduct_mulVec.mp
        ((isCausalSymbol_apply _ _ _ _ _ _ _).mp hC ξ hξ)).2 (snoc_zero_ne_zero hv)
  · intro hησ ξ hξ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (symbolMat_isHermitian η tildeZeta σ χ μ θ U ξ).neg fun V hV ↦ ?_
    rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial]
    exact causal_quad_pos_of_eta_le_sigma hU hθ hη hχ hμ hrel hησ hξ hV

/-- Causality implies covariant HKM definiteness (`IsHKMDefinite`) when `σ = (4 / 3) η +
tildeZeta`. -/
theorem IsCausalSymbol.isHKMDefinite {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hC : IsCausalSymbol η tildeZeta σ χ μ θ U)
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    IsHKMDefinite η tildeZeta σ χ μ θ U := by
  have hησ : η ≤ σ := (isCausalSymbol_iff_of_rel hU hθ hη hχ hμ hrel).mp hC
  exact (isHKMDefinite_iff_sigma_pos hU hθ hη hχ hμ hrel).mpr (lt_of_lt_of_le hη hησ)

/-- In the ideal polytropic regime, causality holds iff `-(1 / 3) η ≤ tildeZeta`. -/
theorem isCausalSymbol_polytropic_iff_tildeZeta {m γ θ h η ζ χ μ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hact : IsDissipationActive η ζ χ μ) :
    IsCausalSymbol η (tildeZeta m γ θ h η ζ χ μ) (sigmaCoeff m γ θ h η ζ χ μ) χ μ θ U ↔
      -(1 / 3) * η ≤ tildeZeta m γ θ h η ζ χ μ := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rcases (isDissipationActive_iff η ζ χ μ).mp hact with ⟨hη, _, hχ, hμ⟩
  rw [isCausalSymbol_iff_of_rel hU hθ hη hχ hμ (sigmaCoeff_eq hγ1 hγ2 hm hmh)]
  exact (tildeZeta_ge_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmh).symm

/-- In the ideal polytropic regime, causality holds iff `χ ≤ chiStar`. -/
theorem isCausalSymbol_polytropic_iff {m γ θ h η ζ χ μ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hact : IsDissipationActive η ζ χ μ) :
    IsCausalSymbol η (tildeZeta m γ θ h η ζ χ μ) (sigmaCoeff m γ θ h η ζ χ μ) χ μ θ U ↔
      χ ≤ chiStar m γ θ h η ζ μ := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rw [isCausalSymbol_polytropic_iff_tildeZeta hpoly hmh hθ hU hact]
  exact tildeZeta_ge_neg_third_iff hθ hm hmh hγ1 hγ2

private theorem sharpCausality_quadForm_of_eq {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hrel : σ = 4 / 3 * η + tildeZeta) (hση : σ = η)
    (ξ : Fin 4 → ℝ) (V : Fin 5 → ℝ) :
    V ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ V) =
      minkowskiInner ξ ξ *
        (χ * θ ^ 2 * velParallel U (lowerIndex (Fin.init V)) ^ 2 +
          η * θ * minkowskiInner (velOrth U (lowerIndex (Fin.init V)))
            (velOrth U (lowerIndex (Fin.init V))) +
          μ * V 4 ^ 2) := by
  rw [symbolMat_quadForm η tildeZeta σ χ μ θ hU ξ V]
  have htz : 1 / 3 * η + tildeZeta = 0 := by linarith
  have hξ : minkowskiInner (velOrth U (lowerIndex ξ)) (velOrth U (lowerIndex ξ)) -
      velParallel U (lowerIndex ξ) ^ 2 = minkowskiInner ξ ξ := by
    rw [← minkowskiInner_lowerIndex ξ ξ, minkowskiInner_decomp hU (lowerIndex ξ) (lowerIndex ξ)]
    ring
  have hA : minkowskiInner (velOrth U (lowerIndex ξ)) (velOrth U (lowerIndex ξ)) =
      minkowskiInner ξ ξ + velParallel U (lowerIndex ξ) ^ 2 := by linarith
  rw [htz, hση, hA]
  ring

private theorem sigma_eq_eta_of_fluid_null_zero {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ)
    (hnull : ∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
      ∀ v : Fin 4 → ℝ, v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v) = 0) :
    σ = η := by
  obtain ⟨N, hUN, hNN⟩ := exists_unit_orth hU
  obtain ⟨w, hw0, hUw, hNw⟩ := exists_nonzero_orth hU N
  have hq_ne : minkowskiInner w w ≠ 0 :=
    mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUw).mp hw0
  let ξ : Fin 4 → ℝ := lowerIndex (U + N)
  have hξ_null : IsNullVec minkowskiBilin ξ := by
    rw [isNullVec_minkowskiBilin_iff, show ξ = lowerIndex (U + N) from rfl,
      minkowskiInner_lowerIndex, minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_add_right, minkowskiInner_comm N U, (isUnitTimelike_eq U).mp hU, hUN, hNN]
    ring
  have h0 := hnull ξ hξ_null (lowerIndex w)
  rw [symbolFluidMat_quadForm η tildeZeta σ χ θ hU ξ (lowerIndex w),
    lowerIndex_lowerIndex, lowerIndex_lowerIndex] at h0
  have hUun : minkowskiInner U (U + N) = -1 := by
    rw [minkowskiInner_add_right, (isUnitTimelike_eq U).mp hU, hUN, add_zero]
  have hpζ : velParallel U (U + N) = 1 := by rw [velParallel_eq, hUun, neg_neg]
  have hoζ : velOrth U (U + N) = N := by
    rw [velOrth_eq, hUun, neg_one_smul]; abel
  have hpw : velParallel U w = 0 := by rw [velParallel_eq, hUw, neg_zero]
  have how : velOrth U w = w := by rw [velOrth_eq, hUw, zero_smul, add_zero]
  rw [hpζ, hoζ, hpw, how, hNN, hNw] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, add_zero, one_pow, mul_one] at h0
  have hfac : (η - σ) * θ * minkowskiInner w w = 0 := by linarith
  have hdiff : η - σ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hq_ne)).resolve_right hθ.ne'
  linarith

/-- Sharp causality factorization identity: when `σ = (4 / 3) η + tildeZeta` and `θ > 0`, `σ = η`
holds iff the 5×5 symbol quadratic form factors as `⟨ξ, ξ⟩` times the canonical orthogonal form. -/
theorem sharpCausality_quadForm_iff {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hrel : σ = 4 / 3 * η + tildeZeta) :
    σ = η ↔
      ∀ ξ V, V ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ V) =
        minkowskiInner ξ ξ *
          (χ * θ ^ 2 * velParallel U (lowerIndex (Fin.init V)) ^ 2 +
            η * θ * minkowskiInner (velOrth U (lowerIndex (Fin.init V)))
              (velOrth U (lowerIndex (Fin.init V))) +
            μ * V 4 ^ 2) := by
  refine ⟨fun hση ξ V ↦ sharpCausality_quadForm_of_eq hU hrel hση ξ V, fun hforall ↦ ?_⟩
  obtain ⟨N, hUN, hNN⟩ := exists_unit_orth hU
  let V : Fin 5 → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (lowerIndex N) 0
  have hspec := hforall (lowerIndex U) V
  rw [symbolMat_quadForm η tildeZeta σ χ μ θ hU (lowerIndex U) V, lowerIndex_lowerIndex] at hspec
  have hpU : velParallel U U = 1 := by rw [velParallel_eq, (isUnitTimelike_eq U).mp hU]; ring
  have hoU : velOrth U U = 0 := by rw [velOrth_eq, (isUnitTimelike_eq U).mp hU]; simp
  have hV4 : V 4 = 0 := snoc_zero_last (lowerIndex N)
  have hVi : lowerIndex (Fin.init V) = N := by
    rw [show Fin.init V = lowerIndex N from Fin.init_snoc _ _, lowerIndex_lowerIndex]
  have hpN : velParallel U N = 0 := by rw [velParallel_eq, hUN, neg_zero]
  have hoN : velOrth U N = N := by rw [velOrth_eq, hUN, zero_smul, add_zero]
  have hUU : minkowskiInner (lowerIndex U) (lowerIndex U) = -1 := by
    rw [minkowskiInner_lowerIndex, (isUnitTimelike_eq U).mp hU]
  rw [hpU, hoU, hV4, hVi, hpN, hoN, hUU, hNN] at hspec
  simp only [minkowskiInner_zero_left, one_pow, zero_sub, mul_neg, mul_one, mul_zero,
    zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hspec
  exact mul_right_cancel₀ hθ.ne' (by linarith)

/-- Under sharp causality (`σ = η`, `tildeZeta = -(1 / 3) η`), `-M(ξ)` is positive definite for
every timelike covector `ξ`. -/
theorem symbolMat_sharp_timelike_neg_posDef {η tildeZeta σ χ μ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hση : σ = η) (htz : tildeZeta = -(1 / 3) * η) (hξ : IsTimelikeVec minkowskiBilin ξ) :
    (-symbolMat η tildeZeta σ χ μ θ U ξ).PosDef := by
  have hrel : σ = 4 / 3 * η + tildeZeta := by linarith
  exact ((isCausalSymbol_iff_of_rel hU hθ hη hχ hμ hrel).mpr hση.ge) ξ hξ

/-- Under sharp causality (`σ = η`, `tildeZeta = -(1 / 3) η`), `M(ξ)` is positive definite for
every spacelike covector `ξ`. -/
theorem symbolMat_sharp_spacelike_posDef {η tildeZeta σ χ μ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hση : σ = η) (htz : tildeZeta = -(1 / 3) * η) (hξ : IsSpacelikeVec minkowskiBilin ξ) :
    (symbolMat η tildeZeta σ χ μ θ U ξ).PosDef := by
  have hrel : σ = 4 / 3 * η + tildeZeta := by linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (symbolMat_isHermitian η tildeZeta σ χ μ θ U ξ) fun V hV ↦ ?_
  rw [star_trivial, sharpCausality_quadForm_of_eq hU hrel hση ξ V]
  have hξ_pos : 0 < minkowskiInner ξ ξ := (isSpacelikeVec_minkowskiBilin_iff ξ).mp hξ
  have hpos := quad5_pos_of_pos_coeffs (mul_pos hχ (sq_pos_of_pos hθ)) (mul_pos hη hθ) hμ hU hV
  exact mul_pos hξ_pos (by linarith)

/-- Under sharp causality (`σ = η`, `tildeZeta = -(1 / 3) η`), `M(ξ) = 0` identically for every
null covector `ξ` (`⟨ξ, ξ⟩ = 0`). -/
theorem symbolMat_sharp_null_eq_zero {η tildeZeta σ χ μ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hση : σ = η) (htz : tildeZeta = -(1 / 3) * η)
    (hξ : IsNullVec minkowskiBilin ξ) :
    symbolMat η tildeZeta σ χ μ θ U ξ = 0 := by
  have hrel : σ = 4 / 3 * η + tildeZeta := by linarith
  have hξ0 : minkowskiInner ξ ξ = 0 := (isNullVec_minkowskiBilin_iff ξ).mp hξ
  refine eq_of_quadForm_eq (symbolMat_isHermitian η tildeZeta σ χ μ θ U ξ)
    Matrix.isHermitian_zero fun V ↦ ?_
  rw [sharpCausality_quadForm_of_eq hU hrel hση ξ V, hξ0, zero_mul, Matrix.zero_mulVec,
    dotProduct_zero]

/-- Sharp causality characterization for the 5×5 symbol: when `σ = (4 / 3) η + tildeZeta`,
`σ = η` holds iff `-M(ξ)` is positive definite for timelike `ξ`, `M(ξ)` is positive definite for
spacelike `ξ`, and `M(ξ) = 0` for null `ξ`. -/
theorem sharpCausality_iff {η tildeZeta σ χ μ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    σ = η ↔
      IsCausalSymbol η tildeZeta σ χ μ θ U ∧
      (∀ ξ : Fin 4 → ℝ, IsSpacelikeVec minkowskiBilin ξ →
        (symbolMat η tildeZeta σ χ μ θ U ξ).PosDef) ∧
      (∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
        symbolMat η tildeZeta σ χ μ θ U ξ = 0) := by
  refine ⟨fun hση ↦ ?_, fun ⟨_, _, hnull⟩ ↦ ?_⟩
  · have htz : tildeZeta = -(1 / 3) * η := by linarith
    refine ⟨(isCausalSymbol_iff_of_rel hU hθ hη hχ hμ hrel).mpr hση.ge,
      fun ξ hξ ↦ symbolMat_sharp_spacelike_posDef hU hθ hη hχ hμ hση htz hξ,
      fun ξ hξ ↦ symbolMat_sharp_null_eq_zero hU hση htz hξ⟩
  · refine sigma_eq_eta_of_fluid_null_zero (tildeZeta := tildeZeta) (χ := χ) hU hθ fun ξ hξ v ↦ ?_
    rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ μ θ hU ξ v, hnull ξ hξ,
      Matrix.zero_mulVec, dotProduct_zero]

/-- In the ideal polytropic regime, sharp causality holds iff `χ = chiStar`. -/
theorem sharpCausality_polytropic_iff {m γ θ h η ζ χ μ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hact : IsDissipationActive η ζ χ μ) :
    (IsCausalSymbol η (tildeZeta m γ θ h η ζ χ μ) (sigmaCoeff m γ θ h η ζ χ μ) χ μ θ U ∧
      (∀ ξ : Fin 4 → ℝ, IsSpacelikeVec minkowskiBilin ξ →
        (symbolMat η (tildeZeta m γ θ h η ζ χ μ)
          (sigmaCoeff m γ θ h η ζ χ μ) χ μ θ U ξ).PosDef) ∧
      (∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
        symbolMat η (tildeZeta m γ θ h η ζ χ μ)
          (sigmaCoeff m γ θ h η ζ χ μ) χ μ θ U ξ = 0)) ↔
      χ = chiStar m γ θ h η ζ μ := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rcases (isDissipationActive_iff η ζ χ μ).mp hact with ⟨hη, _, hχ, hμ⟩
  rw [← sharpCausality_iff hU hθ hη hχ hμ (sigmaCoeff_eq hγ1 hγ2 hm hmh)]
  rw [← tildeZeta_eq_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmh]
  exact tildeZeta_eq_neg_third_iff hθ hm hmh hγ1 hγ2

/-- Exact algebraic characterization of causality (`IsCausalFluidSymbol`) for the 4×4
diffusion-free (`μ = 0`) fluid symbol when `σ = (4 / 3) η + tildeZeta`. -/
theorem isCausalFluidSymbol_iff_of_rel {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    IsCausalFluidSymbol η tildeZeta σ χ θ U ↔ η ≤ σ := by
  constructor
  · intro hC
    refine eta_le_sigma_of_fluid_causal (tildeZeta := tildeZeta) (χ := χ)
      hU hθ hη fun ξ hξ v hv ↦ ?_
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
      ((isCausalFluidSymbol_apply _ _ _ _ _ _).mp hC ξ hξ)).2 hv
    simpa [Matrix.neg_mulVec, dotProduct_neg, star_trivial] using hpos
  · intro hησ ξ hξ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (symbolFluidMat_isHermitian η tildeZeta σ χ θ U ξ).neg fun v hv ↦ ?_
    rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial]
    rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ 1 θ hU ξ v]
    exact causal_quad_pos_of_eta_le_sigma hU hθ hη hχ one_pos hrel hησ hξ
      (snoc_zero_ne_zero hv)

/-- 4×4 fluid causality implies 4×4 fluid HKM definiteness when `σ = (4 / 3) η + tildeZeta`. -/
theorem IsCausalFluidSymbol.isHKMFluidDefinite {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hC : IsCausalFluidSymbol η tildeZeta σ χ θ U)
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    IsHKMFluidDefinite η tildeZeta σ χ θ U := by
  have hησ : η ≤ σ := (isCausalFluidSymbol_iff_of_rel hU hθ hη hχ hrel).mp hC
  exact (isHKMFluidDefinite_iff_sigma_pos hU hθ hη hχ hrel).mpr (lt_of_lt_of_le hη hησ)

/-- In the diffusion-free (`μ = 0`) ideal polytropic regime, 4×4 fluid causality holds iff
`-(1 / 3) η ≤ tildeZeta`. -/
theorem isCausalFluidSymbol_polytropic_iff_tildeZeta {m γ θ h η ζ χ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hnd : IsDissipationNoDiff η ζ χ 0) :
    IsCausalFluidSymbol η (tildeZeta m γ θ h η ζ χ 0) (sigmaCoeff m γ θ h η ζ χ 0) χ θ U ↔
      -(1 / 3) * η ≤ tildeZeta m γ θ h η ζ χ 0 := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rcases (isDissipationNoDiff_iff η ζ χ 0).mp hnd with ⟨hη, _, hχ, _⟩
  rw [isCausalFluidSymbol_iff_of_rel hU hθ hη hχ (sigmaCoeff_eq hγ1 hγ2 hm hmh)]
  exact (tildeZeta_ge_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmh).symm

/-- In the diffusion-free (`μ = 0`) ideal polytropic regime, 4×4 fluid causality holds iff
`χ ≤ chiStar`. -/
theorem isCausalFluidSymbol_polytropic_iff {m γ θ h η ζ χ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hnd : IsDissipationNoDiff η ζ χ 0) :
    IsCausalFluidSymbol η (tildeZeta m γ θ h η ζ χ 0) (sigmaCoeff m γ θ h η ζ χ 0) χ θ U ↔
      χ ≤ chiStar m γ θ h η ζ 0 := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rw [isCausalFluidSymbol_polytropic_iff_tildeZeta hpoly hmh hθ hU hnd]
  exact tildeZeta_ge_neg_third_iff hθ hm hmh hγ1 hγ2

/-- Sharp causality factorization identity for the 4×4 fluid symbol (`μ = 0`). -/
theorem sharpCausality_fluid_quadForm_iff {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hrel : σ = 4 / 3 * η + tildeZeta) :
    σ = η ↔
      ∀ ξ v, v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v) =
        minkowskiInner ξ ξ *
          (χ * θ ^ 2 * velParallel U (lowerIndex v) ^ 2 +
            η * θ * minkowskiInner (velOrth U (lowerIndex v)) (velOrth U (lowerIndex v))) := by
  refine ⟨fun hση ξ v ↦ ?_, fun hforall ↦ ?_⟩
  · rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ 0 θ hU ξ v,
      sharpCausality_quadForm_of_eq hU hrel hση ξ (Fin.snoc (α := fun _ ↦ ℝ) v 0),
      Fin.init_snoc, snoc_zero_last]
    ring
  · obtain ⟨N, hUN, hNN⟩ := exists_unit_orth hU
    have hspec := hforall (lowerIndex U) (lowerIndex N)
    rw [symbolFluidMat_quadForm η tildeZeta σ χ θ hU (lowerIndex U) (lowerIndex N),
      lowerIndex_lowerIndex, lowerIndex_lowerIndex] at hspec
    have hpU : velParallel U U = 1 := by rw [velParallel_eq, (isUnitTimelike_eq U).mp hU]; ring
    have hoU : velOrth U U = 0 := by rw [velOrth_eq, (isUnitTimelike_eq U).mp hU]; simp
    have hpN : velParallel U N = 0 := by rw [velParallel_eq, hUN, neg_zero]
    have hoN : velOrth U N = N := by rw [velOrth_eq, hUN, zero_smul, add_zero]
    have hUU : minkowskiInner (lowerIndex U) (lowerIndex U) = -1 := by
      rw [minkowskiInner_lowerIndex, (isUnitTimelike_eq U).mp hU]
    rw [hpU, hoU, hpN, hoN, hUU, hNN] at hspec
    simp only [minkowskiInner_zero_left, one_pow, zero_sub, mul_neg, mul_one, mul_zero,
      zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hspec
    exact mul_right_cancel₀ hθ.ne' (by linarith)

/-- Under sharp causality (`σ = η`, `tildeZeta = -(1 / 3) η`), `-M_{fluid}(ξ)` is positive
definite for every timelike `ξ`. -/
theorem symbolFluidMat_sharp_timelike_neg_posDef {η tildeZeta σ χ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hση : σ = η) (htz : tildeZeta = -(1 / 3) * η) (hξ : IsTimelikeVec minkowskiBilin ξ) :
    (-symbolFluidMat η tildeZeta σ χ θ U ξ).PosDef := by
  have hrel : σ = 4 / 3 * η + tildeZeta := by linarith
  exact ((isCausalFluidSymbol_iff_of_rel hU hθ hη hχ hrel).mpr hση.ge) ξ hξ

/-- Under sharp causality (`σ = η`, `tildeZeta = -(1 / 3) η`), `M_{fluid}(ξ)` is positive
definite for every spacelike `ξ`. -/
theorem symbolFluidMat_sharp_spacelike_posDef {η tildeZeta σ χ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hση : σ = η) (htz : tildeZeta = -(1 / 3) * η) (hξ : IsSpacelikeVec minkowskiBilin ξ) :
    (symbolFluidMat η tildeZeta σ χ θ U ξ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (symbolFluidMat_isHermitian η tildeZeta σ χ θ U ξ) fun v hv ↦ ?_
  rw [star_trivial, ← symbolMat_quadForm_snoc_zero η tildeZeta σ χ 1 θ hU ξ v]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp
    (symbolMat_sharp_spacelike_posDef hU hθ hη hχ one_pos hση htz hξ)).2 (snoc_zero_ne_zero hv)

/-- Under sharp causality (`σ = η`, `tildeZeta = -(1 / 3) η`), `M_{fluid}(ξ) = 0` identically
for every null `ξ`. -/
theorem symbolFluidMat_sharp_null_eq_zero {η tildeZeta σ χ θ : ℝ} {U ξ : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hση : σ = η) (htz : tildeZeta = -(1 / 3) * η)
    (hξ : IsNullVec minkowskiBilin ξ) :
    symbolFluidMat η tildeZeta σ χ θ U ξ = 0 := by
  have hrel : σ = 4 / 3 * η + tildeZeta := by linarith
  have hξ0 : minkowskiInner ξ ξ = 0 := (isNullVec_minkowskiBilin_iff ξ).mp hξ
  refine eq_of_quadForm_eq (symbolFluidMat_isHermitian η tildeZeta σ χ θ U ξ)
    Matrix.isHermitian_zero fun v ↦ ?_
  rw [← symbolMat_quadForm_snoc_zero η tildeZeta σ χ 0 θ hU ξ v,
    sharpCausality_quadForm_of_eq hU hrel hση ξ (Fin.snoc (α := fun _ ↦ ℝ) v 0), hξ0, zero_mul,
    Matrix.zero_mulVec, dotProduct_zero]

/-- Sharp causality characterization for the 4×4 fluid symbol (`μ = 0`): when `σ = (4 / 3) η +
tildeZeta`, `σ = η` holds iff `-M_{fluid}(ξ)` is positive definite for timelike `ξ`, `M_{fluid}(ξ)`
is positive definite for spacelike `ξ`, and `M_{fluid}(ξ) = 0` for null `ξ`. -/
theorem sharpCausality_fluid_iff {η tildeZeta σ χ θ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    σ = η ↔
      IsCausalFluidSymbol η tildeZeta σ χ θ U ∧
      (∀ ξ : Fin 4 → ℝ, IsSpacelikeVec minkowskiBilin ξ →
        (symbolFluidMat η tildeZeta σ χ θ U ξ).PosDef) ∧
      (∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
        symbolFluidMat η tildeZeta σ χ θ U ξ = 0) := by
  refine ⟨fun hση ↦ ?_, fun ⟨_, _, hnull⟩ ↦ ?_⟩
  · have htz : tildeZeta = -(1 / 3) * η := by linarith
    refine ⟨(isCausalFluidSymbol_iff_of_rel hU hθ hη hχ hrel).mpr hση.ge,
      fun ξ hξ ↦ symbolFluidMat_sharp_spacelike_posDef hU hθ hη hχ hση htz hξ,
      fun ξ hξ ↦ symbolFluidMat_sharp_null_eq_zero hU hση htz hξ⟩
  · exact sigma_eq_eta_of_fluid_null_zero hU hθ fun ξ hξ v ↦ by
      rw [hnull ξ hξ, Matrix.zero_mulVec, dotProduct_zero]

/-- In the diffusion-free (`μ = 0`) ideal polytropic regime, sharp fluid causality holds iff
`χ = chiStar`. -/
theorem sharpCausality_fluid_polytropic_iff {m γ θ h η ζ χ : ℝ} {U : Fin 4 → ℝ}
    (hpoly : IsPolytropicParams m γ) (hmh : m < h) (hθ : 0 < θ) (hU : IsUnitTimelike U)
    (hnd : IsDissipationNoDiff η ζ χ 0) :
    (IsCausalFluidSymbol η (tildeZeta m γ θ h η ζ χ 0)
        (sigmaCoeff m γ θ h η ζ χ 0) χ θ U ∧
      (∀ ξ : Fin 4 → ℝ, IsSpacelikeVec minkowskiBilin ξ →
        (symbolFluidMat η (tildeZeta m γ θ h η ζ χ 0)
          (sigmaCoeff m γ θ h η ζ χ 0) χ θ U ξ).PosDef) ∧
      (∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
        symbolFluidMat η (tildeZeta m γ θ h η ζ χ 0)
          (sigmaCoeff m γ θ h η ζ χ 0) χ θ U ξ = 0)) ↔
      χ = chiStar m γ θ h η ζ 0 := by
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  rcases (isDissipationNoDiff_iff η ζ χ 0).mp hnd with ⟨hη, _, hχ, _⟩
  rw [← sharpCausality_fluid_iff hU hθ hη hχ (sigmaCoeff_eq hγ1 hγ2 hm hmh)]
  rw [← tildeZeta_eq_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmh]
  exact tildeZeta_eq_neg_third_iff hθ hm hmh hγ1 hγ2

end Causality

/-! ### 3. Characteristic Spectrum -/

section CharacteristicSpectrum

/-- Characteristic speed condition for the 5×5 principal symbol along direction `N` relative to
`U`: `det(M(λ U_♭ + N_♭)) = 0`. -/
def CharSpeed (η tildeZeta σ χ μ θ : ℝ) (U N : Fin 4 → ℝ) (lam : ℝ) : Prop :=
  (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N))).det = 0

/-- Definitional unfolding of `CharSpeed`. -/
theorem charSpeed_def : CharSpeed = fun η tildeZeta σ χ μ θ U N lam ↦
    (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N))).det = 0 := by rfl

/-- Characterization of `CharSpeed` by definition. -/
@[simp] theorem charSpeed_apply (η tildeZeta σ χ μ θ : ℝ) (U N : Fin 4 → ℝ) (lam : ℝ) :
    CharSpeed η tildeZeta σ χ μ θ U N lam ↔
      (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N))).det = 0 := by
  exact Iff.rfl

/-- Characteristic speed condition for the 4×4 diffusion-free (`μ = 0`) fluid symbol along
direction `N` relative to `U`: `det(M_{fluid}(λ U_♭ + N_♭)) = 0`. -/
def CharFluidSpeed (η tildeZeta σ χ θ : ℝ) (U N : Fin 4 → ℝ) (lam : ℝ) : Prop :=
  (symbolFluidMat η tildeZeta σ χ θ U (lowerIndex (lam • U + N))).det = 0

/-- Definitional unfolding of `CharFluidSpeed`. -/
theorem charFluidSpeed_def : CharFluidSpeed = fun η tildeZeta σ χ θ U N lam ↦
    (symbolFluidMat η tildeZeta σ χ θ U (lowerIndex (lam • U + N))).det = 0 := by rfl

/-- Characterization of `CharFluidSpeed` by definition. -/
@[simp] theorem charFluidSpeed_apply (η tildeZeta σ χ θ : ℝ) (U N : Fin 4 → ℝ) (lam : ℝ) :
    CharFluidSpeed η tildeZeta σ χ θ U N lam ↔
      (symbolFluidMat η tildeZeta σ χ θ U (lowerIndex (lam • U + N))).det = 0 := by
  exact Iff.rfl

private theorem symbolMat_bilin_snoc_zero (η tildeZeta σ χ μ θ : ℝ) (U ξ u v : Fin 4 → ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) u 0 ⬝ᵥ
        (symbolMat η tildeZeta σ χ μ θ U ξ *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v 0) =
      u ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U ξ *ᵥ v) := by
  rw [symbolFluidMat_eq_submatrix (μ := μ)]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_castSucc (n := 4),
    Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_mul, add_zero]

/-- Four-block orthogonal decomposition of the 5×5 characteristic quadratic form at
`ξ = lowerIndex (λ U + N)` for unit timelike `U` and unit spacelike `N ⟂ U`. -/
theorem symbolMat_char_quadForm (η tildeZeta σ χ μ θ : ℝ) {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hrel : σ = 4 / 3 * η + tildeZeta) (lam : ℝ) (V : Fin 5 → ℝ) :
    let p := velParallel U (lowerIndex (Fin.init V))
    let w_o := velOrth U (lowerIndex (Fin.init V))
    let alpha := minkowskiInner N w_o
    let w_trans := w_o - alpha • N
    V ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ V) =
      χ * θ ^ 2 * (1 - lam ^ 2) * p ^ 2 +
      σ * θ * (1 - lam ^ 2) * alpha ^ 2 +
      (η - σ * lam ^ 2) * θ * minkowskiInner w_trans w_trans +
      μ * (1 - lam ^ 2) * V 4 ^ 2 := by
  intro p w_o alpha w_trans
  rw [symbolMat_quadForm η tildeZeta σ χ μ θ hU (lowerIndex (lam • U + N)) V]
  have hζ : lowerIndex (lowerIndex (lam • U + N)) = lam • U + N := lowerIndex_lowerIndex _
  have hUζ : minkowskiInner U (lam • U + N) = -lam := by
    rw [minkowskiInner_add_right, minkowskiInner_smul_right, (isUnitTimelike_eq U).mp hU, hUN]
    ring
  have hpζ : velParallel U (lam • U + N) = lam := by rw [velParallel_eq, hUζ]; ring
  have hoζ : velOrth U (lam • U + N) = N := by
    rw [velOrth_eq, hUζ, neg_smul, add_comm (lam • U) N, add_assoc, add_neg_cancel, add_zero]
  rw [hζ, hpζ, hoζ, hNN]
  have hwt : minkowskiInner w_trans w_trans = minkowskiInner w_o w_o - alpha ^ 2 := by
    dsimp only [w_trans]
    rw [sub_eq_add_neg, ← neg_smul, minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_add_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_comm w_o N, hNN]
    dsimp only [alpha]
    ring
  have hwo : minkowskiInner (velOrth U (lowerIndex (Fin.init V)))
      (velOrth U (lowerIndex (Fin.init V))) = alpha ^ 2 + minkowskiInner w_trans w_trans := by
    change minkowskiInner w_o w_o = _; linarith
  have htz : 1 / 3 * η + tildeZeta = σ - η := by linarith
  rw [hwo, htz]
  dsimp only [p, w_o, alpha]
  ring

/-- Four-block orthogonal decomposition of the 4×4 fluid characteristic quadratic form at
`ξ = lowerIndex (λ U + N)` for unit timelike `U` and unit spacelike `N ⟂ U`. -/
theorem symbolFluidMat_char_quadForm (η tildeZeta σ χ θ : ℝ) {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hrel : σ = 4 / 3 * η + tildeZeta) (lam : ℝ) (v : Fin 4 → ℝ) :
    let p := velParallel U (lowerIndex v)
    let w_o := velOrth U (lowerIndex v)
    let alpha := minkowskiInner N w_o
    let w_trans := w_o - alpha • N
    v ⬝ᵥ (symbolFluidMat η tildeZeta σ χ θ U (lowerIndex (lam • U + N)) *ᵥ v) =
      χ * θ ^ 2 * (1 - lam ^ 2) * p ^ 2 +
      σ * θ * (1 - lam ^ 2) * alpha ^ 2 +
      (η - σ * lam ^ 2) * θ * minkowskiInner w_trans w_trans := by
  intro p w_o alpha w_trans
  rw [← symbolMat_bilin_snoc_zero η tildeZeta σ χ 0 θ U _ v v,
    symbolMat_char_quadForm η tildeZeta σ χ 0 θ hU hUN hNN hrel lam _,
    Fin.init_snoc, snoc_zero_last v]
  dsimp only [p, w_o, alpha, w_trans]; ring

private theorem symbolMat_char_bilinForm (η tildeZeta σ χ μ θ : ℝ) {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hrel : σ = 4 / 3 * η + tildeZeta) (lam : ℝ) (W V : Fin 5 → ℝ) :
    let pW := velParallel U (lowerIndex (Fin.init W))
    let pV := velParallel U (lowerIndex (Fin.init V))
    let wW := velOrth U (lowerIndex (Fin.init W))
    let wV := velOrth U (lowerIndex (Fin.init V))
    let aW := minkowskiInner N wW
    let aV := minkowskiInner N wV
    let wtW := wW - aW • N
    let wtV := wV - aV • N
    W ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ V) =
      χ * θ ^ 2 * (1 - lam ^ 2) * (pW * pV) +
      σ * θ * (1 - lam ^ 2) * (aW * aV) +
      (η - σ * lam ^ 2) * θ * minkowskiInner wtW wtV +
      μ * (1 - lam ^ 2) * (W 4 * V 4) := by
  intro pW pV wW wV aW aV wtW wtV
  have hp_add : velParallel U (lowerIndex (Fin.init (W + V))) = pW + pV := by
    simp [pW, pV, velParallel_apply, lowerIndex_apply, Fin.init_def]; ring
  have hp_sub : velParallel U (lowerIndex (Fin.init (W - V))) = pW - pV := by
    simp [pW, pV, velParallel_apply, lowerIndex_apply, Fin.init_def]; ring
  have hwt_add : velOrth U (lowerIndex (Fin.init (W + V))) -
      minkowskiInner N (velOrth U (lowerIndex (Fin.init (W + V)))) • N = wtW + wtV := by
    ext α; simp [wtW, wtV, aW, aV, wW, wV, velOrth_apply, lowerIndex_apply, minkowskiInner_apply,
      Fin.init_def]; ring
  have hwt_sub : velOrth U (lowerIndex (Fin.init (W - V))) -
      minkowskiInner N (velOrth U (lowerIndex (Fin.init (W - V)))) • N = wtW - wtV := by
    ext α; simp [wtW, wtV, aW, aV, wW, wV, velOrth_apply, lowerIndex_apply, minkowskiInner_apply,
      Fin.init_def]; ring
  have ha_add : minkowskiInner N (velOrth U (lowerIndex (Fin.init (W + V)))) = aW + aV := by
    simp [aW, aV, wW, wV, velOrth_apply, lowerIndex_apply, minkowskiInner_apply, Fin.init_def]; ring
  have ha_sub : minkowskiInner N (velOrth U (lowerIndex (Fin.init (W - V)))) = aW - aV := by
    simp [aW, aV, wW, wV, velOrth_apply, lowerIndex_apply, minkowskiInner_apply, Fin.init_def]; ring
  have hmink : minkowskiInner (wtW + wtV) (wtW + wtV) -
      minkowskiInner (wtW - wtV) (wtW - wtV) = 4 * minkowskiInner wtW wtV := by
    simp [minkowskiInner_apply]; ring
  have hpol := bilinear_polarize
    (symbolMat_isHermitian η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N))) W V
  rw [symbolMat_char_quadForm η tildeZeta σ χ μ θ hU hUN hNN hrel lam (W + V),
    symbolMat_char_quadForm η tildeZeta σ χ μ θ hU hUN hNN hrel lam (W - V),
    hp_add, hp_sub, hwt_add, hwt_sub, ha_add, ha_sub, Pi.add_apply, Pi.sub_apply] at hpol
  have hpol4 : 4 * (W ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ V)) =
      4 * (χ * θ ^ 2 * (1 - lam ^ 2) * (pW * pV) + σ * θ * (1 - lam ^ 2) * (aW * aV) +
        (η - σ * lam ^ 2) * θ * minkowskiInner wtW wtV + μ * (1 - lam ^ 2) * (W 4 * V 4)) := by
    linear_combination -hpol + (η - σ * lam ^ 2) * θ * hmink
  linarith

private theorem char_orth_eqns_of_snoc_zero {η tildeZeta σ χ : ℝ} (μ : ℝ) {θ lam : ℝ}
    {U N : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0)
    (hNN : minkowskiInner N N = 1) (hθ : 0 < θ) (hχ : 0 < χ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) (V : Fin 5 → ℝ)
    (hW : ∀ u : Fin 4 → ℝ, Fin.snoc (α := fun _ ↦ ℝ) u 0 ⬝ᵥ
      (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ V) = 0) :
    (1 - lam ^ 2) * velParallel U (lowerIndex (Fin.init V)) = 0 ∧
    (1 - lam ^ 2) * minkowskiInner N (velOrth U (lowerIndex (Fin.init V))) = 0 ∧
    (η - σ * lam ^ 2) * minkowskiInner
      (velOrth U (lowerIndex (Fin.init V)) -
        minkowskiInner N (velOrth U (lowerIndex (Fin.init V))) • N)
      (velOrth U (lowerIndex (Fin.init V)) -
        minkowskiInner N (velOrth U (lowerIndex (Fin.init V))) • N) = 0 := by
  let w_o := velOrth U (lowerIndex (Fin.init V))
  let a := minkowskiInner N w_o
  let wt := w_o - a • N
  have hUwt : minkowskiInner U wt = 0 := by
    dsimp only [wt]
    rw [sub_eq_add_neg, ← neg_smul, minkowskiInner_add_right, minkowskiInner_smul_right,
      minkowskiInner_velOrth hU, hUN, mul_zero, add_zero]
  have hNwt : minkowskiInner N wt = 0 := by
    dsimp only [wt]
    rw [sub_eq_add_neg, ← neg_smul, minkowskiInner_add_right, minkowskiInner_smul_right, hNN]
    dsimp only [a]; ring
  have h1 := hW (lowerIndex U)
  have h2 := hW (lowerIndex N)
  have h3 := hW (lowerIndex wt)
  rw [symbolMat_char_bilinForm η tildeZeta σ χ μ θ hU hUN hNN hrel lam] at h1 h2 h3
  have hpU : velParallel U U = 1 := by rw [velParallel_eq, (isUnitTimelike_eq U).mp hU]; ring
  have hoU : velOrth U U = 0 := by rw [velOrth_eq, (isUnitTimelike_eq U).mp hU]; simp
  have hpN : velParallel U N = 0 := by rw [velParallel_eq, hUN, neg_zero]
  have hoN : velOrth U N = N := by rw [velOrth_eq, hUN, zero_smul, add_zero]
  have hpwt : velParallel U wt = 0 := by rw [velParallel_eq, hUwt, neg_zero]
  have howt : velOrth U wt = wt := by rw [velOrth_eq, hUwt, zero_smul, add_zero]
  rw [Fin.init_snoc, snoc_zero_last, lowerIndex_lowerIndex, hpU, hoU,
    minkowskiInner_zero_right] at h1
  rw [Fin.init_snoc, snoc_zero_last, lowerIndex_lowerIndex, hpN, hoN, hNN] at h2
  rw [Fin.init_snoc, snoc_zero_last, lowerIndex_lowerIndex, hpwt, howt, hNwt] at h3
  simp only [zero_smul, one_smul, sub_zero, sub_self, minkowskiInner_zero_left, mul_zero,
    zero_mul, add_zero, zero_add] at h1 h2 h3
  refine ⟨(mul_eq_zero.mp (by linear_combination h1)).resolve_left
      (show χ * θ ^ 2 ≠ 0 by positivity),
    (mul_eq_zero.mp (by linear_combination h2)).resolve_left (show σ * θ ≠ 0 by positivity),
    (mul_eq_zero.mp (by linear_combination h3)).resolve_left hθ.ne'⟩

private theorem char_forward_of_orth {η σ lam : ℝ} {U N v : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hv : v ≠ 0)
    (hp : (1 - lam ^ 2) * velParallel U (lowerIndex v) = 0)
    (ha : (1 - lam ^ 2) * minkowskiInner N (velOrth U (lowerIndex v)) = 0)
    (ht : (η - σ * lam ^ 2) *
      minkowskiInner (velOrth U (lowerIndex v) - minkowskiInner N (velOrth U (lowerIndex v)) • N)
        (velOrth U (lowerIndex v) - minkowskiInner N (velOrth U (lowerIndex v)) • N) = 0) :
    lam ^ 2 = 1 ∨ σ * lam ^ 2 = η := by
  by_cases h1 : 1 - lam ^ 2 = 0
  · exact Or.inl (by linarith)
  · have hp0 : velParallel U (lowerIndex v) = 0 := (mul_eq_zero.mp hp).resolve_left h1
    have ha0 : minkowskiInner N (velOrth U (lowerIndex v)) = 0 :=
      (mul_eq_zero.mp ha).resolve_left h1
    set w := lowerIndex v
    set wt := velOrth U w - minkowskiInner N (velOrth U w) • N
    have hw_eq : wt = w := by
      dsimp only [wt]; rw [ha0, zero_smul, sub_zero]
      conv_rhs => rw [vel_decomp U w, hp0, zero_smul, zero_add]
    have hwt_ne : wt ≠ 0 := by rw [hw_eq]; exact (lowerIndex_ne_zero_iff v).mpr hv
    have hUwt : minkowskiInner U wt = 0 := by
      dsimp only [wt]; rw [sub_eq_add_neg, ← neg_smul, minkowskiInner_add_right,
        minkowskiInner_smul_right, minkowskiInner_velOrth hU, hUN, mul_zero, add_zero]
    have hwt_sq : minkowskiInner wt wt ≠ 0 :=
      mt (minkowskiInner_self_eq_zero_iff_of_orth hU hUwt).mp hwt_ne
    rcases mul_eq_zero.mp ht with h0 | h0
    · exact Or.inr (by linarith)
    · exact absurd h0 hwt_sq

private theorem char_one_snoc_mulVec_zero {η tildeZeta σ χ : ℝ} (μ : ℝ) {θ lam : ℝ}
    {U N : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0)
    (hNN : minkowskiInner N N = 1) (hrel : σ = 4 / 3 * η + tildeZeta) (hlam : lam ^ 2 = 1) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∀ W : Fin 5 → ℝ,
      W ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ
        Fin.snoc (α := fun _ ↦ ℝ) v 0) = 0 := by
  have hU_ne : U ≠ 0 := fun h0 ↦ hU.apply_zero_ne_zero (congrFun h0 0)
  refine ⟨lowerIndex U, (lowerIndex_ne_zero_iff U).mpr hU_ne, fun W ↦ ?_⟩
  rw [symbolMat_char_bilinForm η tildeZeta σ χ μ θ hU hUN hNN hrel lam, Fin.init_snoc,
    snoc_zero_last, lowerIndex_lowerIndex]
  have hoU : velOrth U U = 0 := by rw [velOrth_eq, (isUnitTimelike_eq U).mp hU]; simp
  have h1lam : 1 - lam ^ 2 = 0 := by linarith
  rw [hoU, h1lam, minkowskiInner_zero_right]
  simp [minkowskiInner_apply]

private theorem char_sigma_snoc_mulVec_zero {η tildeZeta σ χ : ℝ} (μ : ℝ) {θ lam : ℝ}
    {U N : Fin 4 → ℝ} (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0)
    (hNN : minkowskiInner N N = 1) (hrel : σ = 4 / 3 * η + tildeZeta) (hlam : σ * lam ^ 2 = η) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∀ W : Fin 5 → ℝ,
      W ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ
        Fin.snoc (α := fun _ ↦ ℝ) v 0) = 0 := by
  obtain ⟨wt0, hwt0_ne, hUwt0, hNwt0⟩ := exists_nonzero_orth hU N
  refine ⟨lowerIndex wt0, (lowerIndex_ne_zero_iff wt0).mpr hwt0_ne, fun W ↦ ?_⟩
  rw [symbolMat_char_bilinForm η tildeZeta σ χ μ θ hU hUN hNN hrel lam, Fin.init_snoc,
    snoc_zero_last, lowerIndex_lowerIndex]
  have hpwt : velParallel U wt0 = 0 := by rw [velParallel_eq, hUwt0, neg_zero]
  have howt : velOrth U wt0 = wt0 := by rw [velOrth_eq, hUwt0, zero_smul, add_zero]
  have hηlam : η - σ * lam ^ 2 = 0 := by linarith
  rw [hpwt, howt, hNwt0, hηlam]
  ring

/-- Exact characteristic speed spectrum for the 5×5 system (`μ > 0`, `σ > 0`):
`λ` is a characteristic speed iff `λ² = 1` or `σ λ² = η`. -/
theorem charSpeed_iff {η tildeZeta σ χ μ θ : ℝ} {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hθ : 0 < θ) (hχ : 0 < χ) (hμ : 0 < μ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) (lam : ℝ) :
    CharSpeed η tildeZeta σ χ μ θ U N lam ↔ lam ^ 2 = 1 ∨ σ * lam ^ 2 = η := by
  rw [charSpeed_apply, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨V, hV, hMV⟩
    have hW : ∀ W : Fin 5 → ℝ,
        W ⬝ᵥ (symbolMat η tildeZeta σ χ μ θ U (lowerIndex (lam • U + N)) *ᵥ V) = 0 :=
      fun W ↦ by rw [hMV, dotProduct_zero]
    obtain ⟨hp, ha, ht⟩ :=
      char_orth_eqns_of_snoc_zero μ hU hUN hNN hθ hχ hσ hrel V fun u ↦ hW (Fin.snoc u 0)
    have h4 := hW (Pi.single (M := fun _ : Fin 5 ↦ ℝ) 4 1)
    rw [symbolMat_char_bilinForm η tildeZeta σ χ μ θ hU hUN hNN hrel lam,
      show Fin.init (Pi.single (M := fun _ : Fin 5 ↦ ℝ) 4 1) = 0 from
        by ext i; fin_cases i <;> rfl] at h4
    have h4' : (μ = 0 ∨ 1 - lam ^ 2 = 0) ∨ V 4 = 0 := by
      simpa [velParallel_apply, velOrth_apply, lowerIndex_apply, minkowskiInner_apply] using h4
    rcases fin5_ne_zero_cases hV with hinit | hV4
    · exact char_forward_of_orth hU hUN hinit hp ha ht
    · rcases h4' with (hμ0 | h1) | h0
      · exact absurd hμ0 hμ.ne'
      · exact Or.inl (by linarith)
      · exact absurd h0 hV4
  · rintro (hlam | hlam)
    · obtain ⟨v, hv, hW⟩ := char_one_snoc_mulVec_zero μ hU hUN hNN hrel hlam
      exact ⟨Fin.snoc v 0, snoc_zero_ne_zero hv, funext fun b ↦ by
        simpa [← single_dotProduct _ 1 b] using hW (Pi.single b 1)⟩
    · obtain ⟨v, hv, hW⟩ := char_sigma_snoc_mulVec_zero μ hU hUN hNN hrel hlam
      exact ⟨Fin.snoc v 0, snoc_zero_ne_zero hv, funext fun b ↦ by
        simpa [← single_dotProduct _ 1 b] using hW (Pi.single b 1)⟩

/-- Exact characteristic speed spectrum for the 4×4 diffusion-free (`μ = 0`) fluid symbol
(`σ > 0`): `λ` is a characteristic speed iff `λ² = 1` or `σ λ² = η`. -/
theorem charFluidSpeed_iff {η tildeZeta σ χ θ : ℝ} {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hθ : 0 < θ) (hχ : 0 < χ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) (lam : ℝ) :
    CharFluidSpeed η tildeZeta σ χ θ U N lam ↔ lam ^ 2 = 1 ∨ σ * lam ^ 2 = η := by
  rw [charFluidSpeed_apply, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hMv⟩
    obtain ⟨hp, ha, ht⟩ := char_orth_eqns_of_snoc_zero 0 hU hUN hNN hθ hχ hσ hrel
      (Fin.snoc (α := fun _ ↦ ℝ) v 0) fun u ↦ by
        rw [symbolMat_bilin_snoc_zero, hMv, dotProduct_zero]
    rw [Fin.init_snoc] at hp ha ht
    exact char_forward_of_orth hU hUN hv hp ha ht
  · rintro (hlam | hlam)
    · obtain ⟨v, hv, hW⟩ := char_one_snoc_mulVec_zero (η := η) (tildeZeta := tildeZeta)
        (σ := σ) (χ := χ) (θ := θ) 0 hU hUN hNN hrel hlam
      exact ⟨v, hv, funext fun b ↦ by
        have hb := hW (Fin.snoc (α := fun _ ↦ ℝ) (Pi.single b 1) 0)
        rw [symbolMat_bilin_snoc_zero, single_dotProduct, one_mul] at hb; exact hb⟩
    · obtain ⟨v, hv, hW⟩ := char_sigma_snoc_mulVec_zero (η := η) (tildeZeta := tildeZeta)
        (σ := σ) (χ := χ) (θ := θ) 0 hU hUN hNN hrel hlam
      exact ⟨v, hv, funext fun b ↦ by
        have hb := hW (Fin.snoc (α := fun _ ↦ ℝ) (Pi.single b 1) 0)
        rw [symbolMat_bilin_snoc_zero, single_dotProduct, one_mul] at hb; exact hb⟩

private theorem all_subluminal_iff_of_spec {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {P : ℝ → Prop} (hspec : ∀ lam : ℝ, P lam ↔ lam ^ 2 = 1 ∨ σ * lam ^ 2 = η) :
    (∀ lam : ℝ, P lam → |lam| ≤ 1) ↔ η ≤ σ := by
  constructor
  · intro hall
    let lam : ℝ := Real.sqrt (η / σ)
    have hlam_sq : lam ^ 2 = η / σ := Real.sq_sqrt (div_nonneg hη.le hσ.le)
    have hchar : P lam := (hspec lam).mpr (Or.inr (by rw [hlam_sq, mul_div_cancel₀ _ hσ.ne']))
    have hle : lam ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one lam).mpr (hall lam hchar)
    rwa [hlam_sq, div_le_one hσ] at hle
  · intro hησ lam hchar
    rw [← sq_le_one_iff_abs_le_one]
    rcases (hspec lam).mp hchar with h1 | h2
    · exact h1.le
    · exact le_of_mul_le_mul_left (by linarith : σ * lam ^ 2 ≤ σ * 1) hσ

private theorem all_luminal_iff_of_spec {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {P : ℝ → Prop} (hspec : ∀ lam : ℝ, P lam ↔ lam ^ 2 = 1 ∨ σ * lam ^ 2 = η) :
    (∀ lam : ℝ, P lam → |lam| = 1) ↔ σ = η := by
  constructor
  · intro hall
    let lam : ℝ := Real.sqrt (η / σ)
    have hlam_sq : lam ^ 2 = η / σ := Real.sq_sqrt (div_nonneg hη.le hσ.le)
    have hchar : P lam := (hspec lam).mpr (Or.inr (by rw [hlam_sq, mul_div_cancel₀ _ hσ.ne']))
    have h1 : lam ^ 2 = 1 := by rw [← sq_abs, hall lam hchar, one_pow]
    rw [hlam_sq, div_eq_one_iff_eq hσ.ne'] at h1
    exact h1.symm
  · intro hση lam hchar
    have hsq : lam ^ 2 = 1 := by
      rcases (hspec lam).mp hchar with h1 | h2
      · exact h1
      · exact mul_left_cancel₀ hσ.ne' (by linarith : σ * lam ^ 2 = σ * 1)
    rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> norm_num

/-- All characteristic speeds of the 5×5 symbol are subluminal (`|λ| ≤ 1`) iff `η ≤ σ`. -/
theorem all_charSpeed_subluminal_iff {η tildeZeta σ χ μ θ : ℝ} {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    (∀ lam : ℝ, CharSpeed η tildeZeta σ χ μ θ U N lam → |lam| ≤ 1) ↔ η ≤ σ :=
  all_subluminal_iff_of_spec hη hσ (charSpeed_iff hU hUN hNN hθ hχ hμ hσ hrel)

/-- All characteristic speeds of the 5×5 symbol are strictly luminal (`|λ| = 1`) iff `σ = η`. -/
theorem all_charSpeed_luminal_iff {η tildeZeta σ χ μ θ : ℝ} {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hμ : 0 < μ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    (∀ lam : ℝ, CharSpeed η tildeZeta σ χ μ θ U N lam → |lam| = 1) ↔ σ = η :=
  all_luminal_iff_of_spec hη hσ (charSpeed_iff hU hUN hNN hθ hχ hμ hσ hrel)

/-- All characteristic speeds of the 4×4 fluid symbol are subluminal (`|λ| ≤ 1`) iff `η ≤ σ`. -/
theorem all_charFluidSpeed_subluminal_iff {η tildeZeta σ χ θ : ℝ} {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    (∀ lam : ℝ, CharFluidSpeed η tildeZeta σ χ θ U N lam → |lam| ≤ 1) ↔ η ≤ σ :=
  all_subluminal_iff_of_spec hη hσ (charFluidSpeed_iff hU hUN hNN hθ hχ hσ hrel)

/-- All characteristic speeds of the 4×4 fluid symbol are strictly luminal (`|λ| = 1`) iff
`σ = η`. -/
theorem all_charFluidSpeed_luminal_iff {η tildeZeta σ χ θ : ℝ} {U N : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hUN : minkowskiInner U N = 0) (hNN : minkowskiInner N N = 1)
    (hθ : 0 < θ) (hη : 0 < η) (hχ : 0 < χ) (hσ : 0 < σ)
    (hrel : σ = 4 / 3 * η + tildeZeta) :
    (∀ lam : ℝ, CharFluidSpeed η tildeZeta σ χ θ U N lam → |lam| = 1) ↔ σ = η :=
  all_luminal_iff_of_spec hη hσ (charFluidSpeed_iff hU hUN hNN hθ hχ hσ hrel)

end CharacteristicSpectrum

attribute [nolint defsWithUnderscore] IsHKMDefinite IsHKMFluidDefinite
  IsCausalSymbol IsCausalFluidSymbol CharSpeed CharFluidSpeed

end Papers.arxiv_2301_05424

end
