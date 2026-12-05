module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09555.Defs
public import PaperLib.NumberTheory.EpsteinZeta.EpsteinZeta
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Macroscopic Elastic Moduli and Lattice Sums (`arXiv:2312.09555v1`)

Formalizes Sections 2–4 of Maharana and Ramola (`stress_correlation.tex`, lines 127–292):
- **Sec. 2**: harmonic derivative, Eq. (210), unique `C²` LJ cutoff constants, `ljPairLength`.
- **Sec. 3**: triangular/FCC neighbor norms, sublattice parity (`2 L²`, `4 L³`), `ZLattice` links,
  packing fraction bounds, and `18`-neighbor 2D LJ cutoff shell count.
- **Sec. 4 (Harmonic)**: Eqs. (217)/(225), bulk modulus + Eq. (241) `d = 3` erratum, 2D bulk &
  affine shear moduli (Eqs. 261, 267), Young's modulus (Eq. 273), Poisson's ratio (Eq. 274).
- **Sec. 4 (2D LJ, Eqs. 281–291)**: `ljTriangularSumA`/`B` bounds, Eqs. (281)–(282) errata
  disproof + witness, repaired shear/bulk moduli, and Cauchy relation (`B = 2 G`, `ν = 1 / 3`).
-/

public section

namespace Papers.arxiv_2312_09555

open Filter MeasureTheory Real Topology
open scoped Pointwise

/-! ### 1. Potentials and Quenched Interaction Lengths (Section 2) -/

/-- Radial derivative of `harmonicPairPotential K a` for `r < a` is `-(K / a) * (1 - r / a)`.
With `K_eff = 2 * K` and `a = 2 * a₀`, `-V'(R₀)` matches `(K / a₀) * (1 - R₀ / (2 * a₀))`
(Eq. 210). -/
theorem harmonicPotential_hasDerivAt {K a r : ℝ} (ha : 0 < a) (hra : r < a) :
    HasDerivAt (harmonicPairPotential K a) (-(K / a) * (1 - r / a)) r := by
  have heq : harmonicPairPotential K a =ᶠ[𝓝 r] fun x ↦ (K / 2) * (1 - x / a) ^ 2 := by
    filter_upwards [Iio_mem_nhds hra] with x hx; exact harmonicPairPotential_of_lt hx
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x / a) (-(1 / a)) r := by
    simpa [one_div] using ((hasDerivAt_id r).div_const a).const_sub 1
  refine (((h1.pow 2).const_mul (K / 2)).congr_of_eventuallyEq heq).congr_deriv ?_
  push_cast; field_simp [ha.ne']

/-- Radial factor of `harmonicForceVec (2 * K) (2 * a₀)` matches Eq. (210) on
`0 < ‖x‖ < 2 * a₀`. -/
theorem harmonicForceVec_radial_eq_eq210 {d : ℕ} {K a₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ha₀ : 0 < a₀) (hx0 : x ≠ 0) (hx : ‖x‖ < 2 * a₀) :
    harmonicForceVec (2 * K) (2 * a₀) x =
      ((K / a₀) * (1 - ‖x‖ / (2 * a₀)) / ‖x‖) • x := by
  rw [harmonicForceVec_of_lt hx hx0]; congr 1; field_simp [ha₀.ne']

/-- Exact quartic smoothing coefficient `c₄` solving `V = V' = V'' = 0` at `r / a = 2.5`. -/
noncomputable def ljSmoothC4 : ℝ := (94623744 : ℝ) / 152587890625

/-- Exact quadratic smoothing coefficient `c₂` solving `V = V' = V'' = 0` at `r / a = 2.5`. -/
noncomputable def ljSmoothC2 : ℝ := -(59213568 : ℝ) / 6103515625

/-- Exact constant shift coefficient `c₀` solving `V = V' = V'' = 0` at `r / a = 2.5`. -/
noncomputable def ljSmoothC0 : ℝ := (9885312 : ℝ) / 244140625

/-- Definitional value of `ljSmoothC4`. -/
theorem ljSmoothC4_def : ljSmoothC4 = (94623744 : ℝ) / 152587890625 := by rfl
/-- Definitional value of `ljSmoothC2`. -/
theorem ljSmoothC2_def : ljSmoothC2 = -(59213568 : ℝ) / 6103515625 := by rfl
/-- Definitional value of `ljSmoothC0`. -/
theorem ljSmoothC0_def : ljSmoothC0 = (9885312 : ℝ) / 244140625 := by rfl

/-- Uniqueness of the `C²` cutoff-smoothing constants at `u = 5 / 2`. -/
theorem ljSmoothedPotential_smooth_coeffs_iff (c₀ c₂ c₄ : ℝ) :
    ((5 / 2 : ℝ)⁻¹ ^ 12 - (5 / 2 : ℝ)⁻¹ ^ 6 + c₀ + c₂ * (5 / 2 : ℝ) ^ 2 +
        c₄ * (5 / 2 : ℝ) ^ 4 = 0 ∧
      -12 * (5 / 2 : ℝ)⁻¹ ^ 13 + 6 * (5 / 2 : ℝ)⁻¹ ^ 7 + 2 * c₂ * (5 / 2 : ℝ) +
        4 * c₄ * (5 / 2 : ℝ) ^ 3 = 0 ∧
      156 * (5 / 2 : ℝ)⁻¹ ^ 14 - 42 * (5 / 2 : ℝ)⁻¹ ^ 8 + 2 * c₂ +
        12 * c₄ * (5 / 2 : ℝ) ^ 2 = 0) ↔
      c₀ = ljSmoothC0 ∧ c₂ = ljSmoothC2 ∧ c₄ = ljSmoothC4 := by
  rw [ljSmoothC0_def, ljSmoothC2_def, ljSmoothC4_def]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩; norm_num

private lemma hasDerivAt_const_div_pow {a r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    HasDerivAt (fun x : ℝ ↦ (a / x) ^ n) (-(n : ℝ) * a ^ n / r ^ (n + 1)) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ a / x) (-a / r ^ 2) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hr).const_mul a
  refine (hinv.pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel]
      rw [div_pow, pow_succ r (m + 1), pow_succ r m]; field_simp [hr]; ring

private lemma hasDerivAt_of_le_cutoff_zero {f f' : ℝ → ℝ} {r₀ : ℝ}
    (hf : HasDerivAt f (f' r₀) r₀) (hf0 : f r₀ = 0) (hf'0 : f' r₀ = 0) :
    HasDerivAt (fun x : ℝ ↦ if x < r₀ then f x else 0) 0 r₀ := by
  have hfo := hasDerivAt_iff_isLittleO.mp hf
  rw [hf0, hf'0] at hfo; simp only [sub_zero, smul_zero] at hfo
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc; filter_upwards [Asymptotics.isLittleO_iff.mp hfo hc] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx ⊢
  simp only [lt_irrefl, ↓reduceIte, sub_zero, smul_zero]
  by_cases hlt : x < r₀
  · simp only [hlt, ↓reduceIte]; exact hx
  · simp only [hlt, ↓reduceIte, abs_zero]; exact mul_nonneg hc.le (abs_nonneg _)

/-- `ljSmoothedPotential K a ljSmoothC0 ljSmoothC2 ljSmoothC4` is `C²`-smooth across
`r = (5 / 2) * a`. -/
theorem ljSmoothedPotential_smooth_at_cutoff {K a : ℝ} (ha : 0 < a) :
    let V := ljSmoothedPotential K a ljSmoothC0 ljSmoothC2 ljSmoothC4
    V ((5 / 2 : ℝ) * a) = 0 ∧
      HasDerivAt V 0 ((5 / 2 : ℝ) * a) ∧
      HasDerivAt (deriv V) 0 ((5 / 2 : ℝ) * a) := by
  intro V; set r₀ : ℝ := (5 / 2 : ℝ) * a; have hr₀ : 0 < r₀ := by positivity
  let f : ℝ → ℝ := fun r ↦ 4 * K * ((a / r) ^ 12 - (a / r) ^ 6 + ljSmoothC0 +
    ljSmoothC2 * (r / a) ^ 2 + ljSmoothC4 * (r / a) ^ 4)
  let f' : ℝ → ℝ := fun r ↦ (4 * K / a) * (-12 * (a / r) ^ 13 + 6 * (a / r) ^ 7 +
    2 * ljSmoothC2 * (r / a) + 4 * ljSmoothC4 * (r / a) ^ 3)
  let f'' : ℝ → ℝ := fun r ↦ (4 * K / a ^ 2) * (156 * (a / r) ^ 14 - 42 * (a / r) ^ 8 +
    2 * ljSmoothC2 + 12 * ljSmoothC4 * (r / a) ^ 2)
  have hra {r : ℝ} : HasDerivAt (fun x : ℝ ↦ x / a) (1 / a) r := (hasDerivAt_id r).div_const a
  have hf_d {r : ℝ} (hr : 0 < r) : HasDerivAt f (f' r) r := by
    refine ((((((hasDerivAt_const_div_pow hr.ne' 12).sub (hasDerivAt_const_div_pow hr.ne' 6)).add
      (hasDerivAt_const r ljSmoothC0)).add ((hra.pow 2).const_mul ljSmoothC2)).add
      ((hra.pow 4).const_mul ljSmoothC4)).const_mul (4 * K)).congr_deriv ?_
    dsimp [f']; field_simp [ha.ne', hr.ne']; ring
  have hf'_d {r : ℝ} (hr : 0 < r) : HasDerivAt f' (f'' r) r := by
    refine (((((hasDerivAt_const_div_pow hr.ne' 13).const_mul (-12 : ℝ)).add
      ((hasDerivAt_const_div_pow hr.ne' 7).const_mul (6 : ℝ))).add
      (hra.const_mul (2 * ljSmoothC2))).add
      ((hra.pow 3).const_mul (4 * ljSmoothC4))).const_mul (4 * K / a) |>.congr_deriv ?_
    dsimp [f'']; field_simp [ha.ne', hr.ne']; ring
  have ⟨hval0, hval1, hval2⟩ : f r₀ = 0 ∧ f' r₀ = 0 ∧ f'' r₀ = 0 := by
    dsimp [f, f', f'', r₀]; rw [ljSmoothC0_def, ljSmoothC2_def, ljSmoothC4_def]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [ha.ne']; norm_num)
  have hV_eq : V = fun r ↦ if r < r₀ then f r else 0 :=
    funext (ljSmoothedPotential_def K a ljSmoothC0 ljSmoothC2 ljSmoothC4)
  have hV_d0 : HasDerivAt V 0 r₀ := hV_eq ▸ hasDerivAt_of_le_cutoff_zero (hf_d hr₀) hval0 hval1
  have hdV_eq : deriv V =ᶠ[𝓝 r₀] fun r ↦ if r < r₀ then f' r else 0 := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr
    split_ifs with hlt
    · exact (Filter.EventuallyEq.deriv_eq <| Filter.Eventually.mono (Iio_mem_nhds hlt)
        fun _ hx ↦ ljSmoothedPotential_of_lt hx).trans (hf_d hr).deriv
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · exact hV_d0.deriv
      · exact (Filter.EventuallyEq.deriv_eq <| Filter.Eventually.mono (Ioi_mem_nhds hgt)
          fun _ hx ↦ ljSmoothedPotential_of_le hx.le).trans (deriv_const r 0)
  exact ⟨ljSmoothedPotential_of_le (le_refl r₀), hV_d0,
    (hasDerivAt_of_le_cutoff_zero (hf'_d hr₀) hval1 hval2).congr_of_eventuallyEq hdV_eq⟩

/-- Equivalence between `ljPairLength` (Eq. 162) and `ljInteractionLength` (Eq. 169). -/
theorem ljPairLength_eq_ljInteractionLength (lamSS lamSL lamLL η : ℝ) (t₁ t₂ : Bool) :
    let tR : Bool → ℝ := fun b ↦ if b then 1 else 0
    ljPairLength lamSS lamSL lamLL η t₁ t₂ =
      ljInteractionLength lamSS lamSL lamLL η (tR t₁) (tR t₂) := by
  cases t₁ <;> cases t₂ <;> simp [ljPairLength_def, ljInteractionLength_def] <;> ring

/-! ### 2. Lattice Geometry and Packing Fractions (Section 3) -/

/-- Each of the six 2D triangular nearest-neighbor vectors has norm `R₀` (for `0 ≤ R₀`). -/
theorem triangularNeighbors_norm {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (j : Fin 6) :
    ‖triangularNeighbors R₀ j‖ = R₀ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hR₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases j <;> simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Each of the twelve 3D FCC nearest-neighbor vectors has norm `R₀` (for `0 ≤ R₀`). -/
theorem fccNeighbors_norm {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (j : Fin 12) :
    ‖fccNeighbors R₀ j‖ = R₀ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hR₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases j <;> simp [fccNeighbors_def] <;> ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma card_fin_two_mul_parity_filter (k L : ℕ) :
    ((Finset.univ : Finset (Fin (2 * L))).filter (fun y ↦ (k + y.val) % 2 = 0)).card = L := by
  symm; conv_lhs => rw [← Finset.card_fin L]
  refine Finset.card_bij (fun y _ ↦ ⟨2 * y.val + k % 2, by omega⟩)
    (fun y _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congr_arg Fin.val h; dsimp at hv; omega))
    (fun x hx ↦ ⟨⟨x.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; dsimp; omega)⟩)

/-- On a `2 * L × 2 * L` square grid, `(nx + ny) % 2 = 0` has cardinality `2 * L ^ 2`. -/
theorem triangularLattice_sublattice_card (L : ℕ) :
    ((Finset.univ : Finset (Fin (2 * L) × Fin (2 * L))).filter
      (fun p ↦ (p.1.val + p.2.val) % 2 = 0)).card = 2 * L ^ 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]; simp only [← Finset.card_filter,
    card_fin_two_mul_parity_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]; ring

/-- On a `2 * L × 2 * L × 2 * L` cubic grid, `(nx + ny + nz) % 2 = 0` has card `4 * L ^ 3`. -/
theorem fccLattice_sublattice_card (L : ℕ) :
    ((Finset.univ : Finset (Fin (2 * L) × Fin (2 * L) × Fin (2 * L))).filter
      (fun p ↦ (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0)).card = 4 * L ^ 3 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp only [← Finset.card_filter, card_fin_two_mul_parity_filter, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma span_smul_range {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (c : ℝ) (f g : ι → E) (hfg : ∀ i, g i = c • f i) :
    Submodule.span ℤ (Set.range g) = c • Submodule.span ℤ (Set.range f) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩; rw [hfg i]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro x hx; obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    clear hx; induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; rw [← hfg i]; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add _ _ _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul k _ _ hy => rw [smul_comm]; exact Submodule.smul_mem _ k hy

/-- The 2D triangular lattice generated by `triangularBasisVecs R₀` equals
`(R₀ * √(√3 / 2)) • ZLattice.unitTriangularLattice`. -/
theorem triangularLattice_link_unitTriangularLattice (R₀ : ℝ) :
    Submodule.span ℤ (Set.range (triangularBasisVecs R₀)) =
      (R₀ * Real.sqrt (Real.sqrt 3 / 2)) • ZLattice.unitTriangularLattice := by
  rw [ZLattice.unitTriangularLattice_def, ZLattice.planarParamLattice_def]
  set y : ℝ := Real.sqrt 3 / 2; have hy : 0 < y := by positivity
  have hsy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  refine span_smul_range (R₀ * Real.sqrt y) _ _ fun i ↦ ?_
  fin_cases i <;> ext k <;> fin_cases k
  · simp [triangularBasisVecs_zero, mul_assoc, mul_inv_cancel₀ hsy_ne]
  · simp [triangularBasisVecs_zero]
  · simp [triangularBasisVecs_one]; field_simp [hsy_ne]
  · simp only [Fin.mk_one, Fin.isValue, triangularBasisVecs_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [Real.mul_self_sqrt hy.le]; dsimp [y]; ring

/-- The 3D FCC lattice generated by `fccBasisVecs R₀` equals
`((R₀ / √2) * 2 ^ (1 / 3)) • ZLattice.fccUnitLattice`. -/
theorem fccLattice_link_fccUnitLattice (R₀ : ℝ) :
    Submodule.span ℤ (Set.range (fccBasisVecs R₀)) =
      ((R₀ / Real.sqrt 2) * (2 : ℝ) ^ ((1 : ℝ) / 3)) • ZLattice.fccUnitLattice := by
  rw [ZLattice.fccUnitLattice_def, smul_smul,
    show ((R₀ / Real.sqrt 2) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ (-(1 : ℝ) / 3) =
      R₀ / Real.sqrt 2 by rw [mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num]
  refine span_smul_range (R₀ / Real.sqrt 2) _ _ fun i ↦ ?_
  fin_cases i <;> ext k <;> fin_cases k <;> simp [fccBasisVecs_def]

private lemma pi_div_bounds {c lo hi : ℝ} (hc : 0 < c) (hlo : (lo * c) ^ 2 < 3.1415 ^ 2)
    (hhi : 3.1416 ^ 2 < (hi * c) ^ 2) (hlo_nn : 0 ≤ lo) (hhi_nn : 0 ≤ hi) :
    lo < Real.pi / c ∧ Real.pi / c < hi :=
  ⟨(lt_div_iff₀ hc).mpr (by linarith [Real.pi_gt_d4,
      (sq_lt_sq₀ (mul_nonneg hlo_nn hc.le) (by norm_num)).mp hlo]),
   (div_lt_iff₀ hc).mpr (by linarith [Real.pi_lt_d4,
      (sq_lt_sq₀ (by norm_num) (mul_nonneg hhi_nn hc.le)).mp hhi])⟩

/-- Certified bounds `0.9068 < triangularPackingFraction < 0.9070`. -/
theorem triangularPackingFraction_bounds :
    (0.9068 : ℝ) < triangularPackingFraction ∧ triangularPackingFraction < (0.9070 : ℝ) := by
  rw [triangularPackingFraction_def]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact pi_div_bounds (by positivity) (by rw [mul_pow, mul_pow, hsq3]; norm_num)
    (by rw [mul_pow, mul_pow, hsq3]; norm_num) (by norm_num) (by norm_num)

/-- Certified bounds `0.740 < fccPackingFraction < 0.741`. -/
theorem fccPackingFraction_bounds :
    (0.740 : ℝ) < fccPackingFraction ∧ fccPackingFraction < (0.741 : ℝ) := by
  rw [fccPackingFraction_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact pi_div_bounds (by positivity) (by rw [mul_pow, mul_pow, hsq2]; norm_num)
    (by rw [mul_pow, mul_pow, hsq2]; norm_num) (by norm_num) (by norm_num)

/-- Finite set of integer pairs `(m, n)` inside `0 < m² + mn + n² ≤ 6`. -/
def ljCutoffPairsFinset : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
    (fun p ↦ 0 < p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ 6)

/-- Definitional expansion of `ljCutoffPairsFinset`. -/
theorem ljCutoffPairsFinset_def :
    ljCutoffPairsFinset = (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
      (fun p ↦ 0 < p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ 6) := by rfl

/-- Characterization of the 2D triangular LJ cutoff pairs `0 < m² + mn + n² ≤ (5/2)²`. -/
theorem mem_ljCutoffPairsFinset (p : ℤ × ℤ) :
    p ∈ ljCutoffPairsFinset ↔ 0 < p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ∧
      ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) ≤ (5 / 2 : ℝ) ^ 2 := by
  rw [ljCutoffPairsFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun ⟨_, hpos, hle⟩ ↦ ⟨hpos, (Int.cast_le.mpr hle).trans (by norm_num)⟩,
    fun ⟨hpos, hleR⟩ ↦ ?_⟩
  have h4Z : 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) ≤ 25 := by exact_mod_cast (by linarith :
    (4 : ℝ) * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) ≤ 25)
  have hm_sq : 3 * p.1 ^ 2 ≤ 25 := by nlinarith [sq_nonneg (p.1 + 2 * p.2)]
  have hn_sq : 3 * p.2 ^ 2 ≤ 25 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hpos, by omega⟩

/-- Squared Euclidean norm of `m • v₀ + n • v₁` on the 2D triangular lattice. -/
theorem triangularBasisVecs_linear_norm_sq (R₀ : ℝ) (m n : ℤ) :
    ‖m • triangularBasisVecs R₀ 0 + n • triangularBasisVecs R₀ 1‖ ^ 2 =
      R₀ ^ 2 * ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, triangularBasisVecs_zero, triangularBasisVecs_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul, mul_zero]
  push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Exact 18-neighbor count within the 2D triangular LJ cutoff (`6 + 6 + 6 = 18`, next shell
`7`). -/
theorem triangular_lj_cutoff_neighbor_count :
    ljCutoffPairsFinset.card = 18 ∧
      (ljCutoffPairsFinset.filter (fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1)).card = 6 ∧
      (ljCutoffPairsFinset.filter (fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 3)).card = 6 ∧
      (ljCutoffPairsFinset.filter (fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 4)).card = 6 ∧
      (2 : ℤ) ^ 2 + 2 * 1 + 1 ^ 2 = 7 ∧ (5 / 2 : ℝ) ^ 2 < 7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/-! ### 3. Harmonic Macroscopic Pressure and Elastic Moduli (Section 4) -/

/-- Exact harmonic crystalline pressure formula (Eq. 217). -/
noncomputable def harmonicCrystallinePressure (d : ℕ) (z₀ K ρN0 φ₀ φ : ℝ) : ℝ :=
  (z₀ * K * ρN0 / d) * (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) * (1 - (φ₀ / φ) ^ (1 / (d : ℝ)))

/-- Definitional expansion of `harmonicCrystallinePressure`. -/
theorem harmonicCrystallinePressure_def (d : ℕ) (z₀ K ρN0 φ₀ φ : ℝ) :
    harmonicCrystallinePressure d z₀ K ρN0 φ₀ φ = (z₀ * K * ρN0 / d) *
      (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) * (1 - (φ₀ / φ) ^ (1 / (d : ℝ))) := by rfl

/-- Isotropically strained harmonic crystalline pressure under `(1 + ε)` expansion (Eq. 225). -/
noncomputable def harmonicStrainedPressure (d : ℕ) (z₀ K ρN0 φ₀ φ ε : ℝ) : ℝ :=
  (z₀ * K * ρN0 / (d * (1 + ε) ^ (d - 1))) *
    (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) * (1 - (1 + ε) * (φ₀ / φ) ^ (1 / (d : ℝ)))

/-- Definitional expansion of `harmonicStrainedPressure`. -/
theorem harmonicStrainedPressure_def (d : ℕ) (z₀ K ρN0 φ₀ φ ε : ℝ) :
    harmonicStrainedPressure d z₀ K ρN0 φ₀ φ ε = (z₀ * K * ρN0 / (d * (1 + ε) ^ (d - 1))) *
      (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) * (1 - (1 + ε) * (φ₀ / φ) ^ (1 / (d : ℝ))) := by rfl

@[simp]
theorem harmonicStrainedPressure_zero (d : ℕ) (z₀ K ρN0 φ₀ φ : ℝ) :
    harmonicStrainedPressure d z₀ K ρN0 φ₀ φ 0 =
      harmonicCrystallinePressure d z₀ K ρN0 φ₀ φ := by
  simp [harmonicStrainedPressure_def, harmonicCrystallinePressure_def]

/-- Exact `d`-dimensional harmonic bulk modulus `-V dP/dV`. -/
noncomputable def harmonicBulkModulus (d : ℕ) (z₀ K ρN0 φ₀ φ : ℝ) : ℝ :=
  (z₀ * K * ρN0 / (d : ℝ) ^ 2) * (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) *
    (((d : ℝ) - 1) - ((d : ℝ) - 2) * (φ₀ / φ) ^ (1 / (d : ℝ)))

/-- Definitional expansion of `harmonicBulkModulus`. -/
theorem harmonicBulkModulus_def (d : ℕ) (z₀ K ρN0 φ₀ φ : ℝ) :
    harmonicBulkModulus d z₀ K ρN0 φ₀ φ = (z₀ * K * ρN0 / (d : ℝ) ^ 2) *
      (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) *
      (((d : ℝ) - 1) - ((d : ℝ) - 2) * (φ₀ / φ) ^ (1 / (d : ℝ))) := by rfl

/-- Exact 2D harmonic bulk modulus `(√3 K / (4 a₀²)) (φ / φ₀)^(1/2)` (line 244). -/
noncomputable def harmonicBulkModulus2D (K a₀ φ₀ φ : ℝ) : ℝ :=
  (Real.sqrt 3 * K / (4 * a₀ ^ 2)) * (φ / φ₀) ^ (1 / 2 : ℝ)

/-- Definitional expansion of `harmonicBulkModulus2D`. -/
theorem harmonicBulkModulus2D_def (K a₀ φ₀ φ : ℝ) : harmonicBulkModulus2D K a₀ φ₀ φ =
    (Real.sqrt 3 * K / (4 * a₀ ^ 2)) * (φ / φ₀) ^ (1 / 2 : ℝ) := by rfl

/-- Exact 2D triangular affine shear stress `⟨Σ_{xy}⟩` under shear `x' = x + γ y` (Eq. 261). -/
noncomputable def triangularAffineShearStress (N : ℕ) (V K a₀ R₀ γ : ℝ) : ℝ :=
  (3 * (N : ℝ) * K * R₀ / (2 * V * a₀)) *
    (-(R₀ / (2 * a₀)) * γ + (1 / Real.sqrt 3) *
      ((γ - 1 / Real.sqrt 3) / Real.sqrt (1 + (γ - 1 / Real.sqrt 3) ^ 2) +
        (γ + 1 / Real.sqrt 3) / Real.sqrt (1 + (γ + 1 / Real.sqrt 3) ^ 2)))

/-- Definitional expansion of `triangularAffineShearStress`. -/
theorem triangularAffineShearStress_def (N : ℕ) (V K a₀ R₀ γ : ℝ) :
    triangularAffineShearStress N V K a₀ R₀ γ = (3 * (N : ℝ) * K * R₀ / (2 * V * a₀)) *
      (-(R₀ / (2 * a₀)) * γ + (1 / Real.sqrt 3) *
        ((γ - 1 / Real.sqrt 3) / Real.sqrt (1 + (γ - 1 / Real.sqrt 3) ^ 2) +
          (γ + 1 / Real.sqrt 3) / Real.sqrt (1 + (γ + 1 / Real.sqrt 3) ^ 2))) := by rfl

/-- Exact 2D harmonic shear modulus `(√3 K / (2 a₀²)) (1 - 3/4 (φ / φ₀)^(1/2))` (Eq. 267). -/
noncomputable def harmonicShearModulus2D (K a₀ φ₀ φ : ℝ) : ℝ :=
  (Real.sqrt 3 * K / (2 * a₀ ^ 2)) * (1 - (3 / 4 : ℝ) * (φ / φ₀) ^ (1 / 2 : ℝ))

/-- Definitional expansion of `harmonicShearModulus2D`. -/
theorem harmonicShearModulus2D_def (K a₀ φ₀ φ : ℝ) : harmonicShearModulus2D K a₀ φ₀ φ =
    (Real.sqrt 3 * K / (2 * a₀ ^ 2)) * (1 - (3 / 4 : ℝ) * (φ / φ₀) ^ (1 / 2 : ℝ)) := by rfl

/-- Planar Young's modulus `E = 4 B G / (B + G)` (Eq. 273). -/
noncomputable def planarYoungsModulus (B G : ℝ) : ℝ := 4 * B * G / (B + G)

/-- Definitional expansion of `planarYoungsModulus`. -/
theorem planarYoungsModulus_def (B G : ℝ) :
    planarYoungsModulus B G = 4 * B * G / (B + G) := by rfl

/-- Planar Poisson's ratio `ν = (B - G) / (B + G)` (Eq. 274). -/
noncomputable def planarPoissonsRatio (B G : ℝ) : ℝ := (B - G) / (B + G)

/-- Definitional expansion of `planarPoissonsRatio`. -/
theorem planarPoissonsRatio_def (B G : ℝ) : planarPoissonsRatio B G = (B - G) / (B + G) := by rfl

/-- Virial dot product for `harmonicForceVec (2 * K) (2 * a₀)` at bond length `R₀ < 2 a₀`. -/
theorem harmonicForceVec_inner_eq {d : ℕ} {K a₀ R₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ha₀ : 0 < a₀) (hR₀ : 0 < R₀) (hlt : R₀ < 2 * a₀) (hx : ‖x‖ = R₀) :
    ∑ μ : Fin d, x μ * harmonicForceVec (2 * K) (2 * a₀) x μ =
      (K * R₀ / a₀) * (1 - R₀ / (2 * a₀)) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ hR₀)
  rw [harmonicForceVec_radial_eq_eq210 ha₀ hx0 (hx ▸ hlt), hx]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ μ : Fin d, x μ * (((K / a₀) * (1 - R₀ / (2 * a₀)) / R₀) * x μ) =
      ((K / a₀) * (1 - R₀ / (2 * a₀)) / R₀) * ∑ μ : Fin d, x μ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hsum, ← EuclideanSpace.real_norm_sq_eq, hx]; field_simp [ha₀.ne', hR₀.ne']

private lemma harmonic_rpow_ratio {d : ℕ} {φ₀ φ : ℝ} (hφ₀ : 0 < φ₀) (hφ : 0 < φ) :
    (φ₀ / φ) ^ (-1 : ℝ) * (φ₀ / φ) ^ (1 / (d : ℝ)) = (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) :=
  (Real.rpow_add (div_pos hφ₀ hφ) (-1) (1 / (d : ℝ))).symm

private lemma harmonic_N_eq {N : ℕ} {V ρN0 φ₀ φ : ℝ} (hV : V ≠ 0)
    (hρ : (N : ℝ) / V = ρN0 * (φ / φ₀)) :
    (N : ℝ) = V * ρN0 * (φ₀ / φ) ^ (-1 : ℝ) := by
  have := congr_arg (· * V) hρ; rw [div_mul_cancel₀ _ hV] at this
  rw [Real.rpow_neg_one, inv_div]; linarith

/-- Exact harmonic crystalline pressure (Eq. 217), using `N / V = ρN0 * (φ / φ₀)` (fixing line
221's prose typo `(φ / φ₀)^(1/d)`). -/
theorem harmonic_pressure_eq {d N z₀ : ℕ} {V K a₀ ρN0 φ₀ φ : ℝ}
    {r f : Fin N → Fin z₀ → Fin d → ℝ}
    (hd : 0 < d) (ha₀ : 0 < a₀) (hφ₀ : 0 < φ₀) (hφ : 0 < φ) (hV : 0 < V)
    (hρ : (N : ℝ) / V = ρN0 * (φ / φ₀))
    (hpair : ∀ i j, ∑ μ : Fin d, r i j μ * f i j μ =
      (K * crystallineSpacing d a₀ φ₀ φ / a₀) *
        (1 - crystallineSpacing d a₀ φ₀ φ / (2 * a₀))) :
    virialPressure V r f =
      ((z₀ : ℝ) * (N : ℝ) * K * crystallineSpacing d a₀ φ₀ φ / (2 * (d : ℝ) * V * a₀)) *
        (1 - crystallineSpacing d a₀ φ₀ φ / (2 * a₀)) ∧
      virialPressure V r f = harmonicCrystallinePressure d z₀ K ρN0 φ₀ φ := by
  set R₀ := crystallineSpacing d a₀ φ₀ φ
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hvp : virialPressure V r f =
      ((z₀ : ℝ) * (N : ℝ) * K * R₀ / (2 * (d : ℝ) * V * a₀)) * (1 - R₀ / (2 * a₀)) := by
    rw [virialPressure_def]; simp only [virialStress_apply]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm),
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne, hV.ne', ha₀.ne']
  refine ⟨hvp, ?_⟩
  rw [hvp, harmonicCrystallinePressure_def]; dsimp only [R₀]
  rw [crystallineSpacing_def d a₀ φ₀ φ, harmonic_N_eq hV.ne' hρ, ← harmonic_rpow_ratio hφ₀ hφ]
  field_simp [hd_ne, hV.ne', ha₀.ne']

/-- Strained harmonic crystalline pressure under `R₀' = (1 + ε) * R₀`, `V' = (1 + ε)^d * V`
(Eq. 225). -/
theorem harmonic_strained_pressure_eq {d N z₀ : ℕ} {V K a₀ ρN0 φ₀ φ ε : ℝ}
    (hd : 0 < d) (ha₀ : 0 < a₀) (hφ₀ : 0 < φ₀) (hφ : 0 < φ) (hV : 0 < V)
    (hε : 1 + ε ≠ 0) (hρ : (N : ℝ) / V = ρN0 * (φ / φ₀)) :
    let R₀' := (1 + ε) * crystallineSpacing d a₀ φ₀ φ
    let V' := (1 + ε) ^ d * V
    ((z₀ : ℝ) * (N : ℝ) * K * R₀' / (2 * (d : ℝ) * V' * a₀)) * (1 - R₀' / (2 * a₀)) =
      harmonicStrainedPressure d z₀ K ρN0 φ₀ φ ε := by
  intro R₀' V'; rw [harmonicStrainedPressure_def]
  have hpow_d : (1 + ε) ^ d = (1 + ε) ^ (d - 1) * (1 + ε) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  dsimp only [R₀', V']; rw [crystallineSpacing_def d a₀ φ₀ φ, harmonic_N_eq hV.ne' hρ,
    hpow_d, ← harmonic_rpow_ratio hφ₀ hφ]; field_simp [hd_ne, hV.ne', ha₀.ne', hε]

/-- Derivative of `harmonicStrainedPressure` with respect to linear strain `ε` at `ε = 0`. -/
theorem hasDerivAt_harmonic_strained_pressure {d : ℕ} (hd : 0 < d) (z₀ K ρN0 φ₀ φ : ℝ)
    (hφ₀ : 0 < φ₀) (hφ : 0 < φ) :
    HasDerivAt (harmonicStrainedPressure d z₀ K ρN0 φ₀ φ)
      (-(d : ℝ) * harmonicBulkModulus d z₀ K ρN0 φ₀ φ) 0 := by
  let u : ℝ := (φ₀ / φ) ^ (1 / (d : ℝ))
  let c : ℝ := z₀ * K * ρN0 * (φ₀ / φ) ^ (-1 + 1 / (d : ℝ)) / (d : ℝ)
  have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε) 1 0 := (hasDerivAt_id 0).const_add 1
  have hnum : HasDerivAt (fun ε : ℝ ↦ 1 - (1 + ε) * u) (-u) 0 := by
    simpa using (hlin.mul_const u).const_sub 1
  have hden : HasDerivAt (fun ε : ℝ ↦ (1 + ε) ^ (d - 1)) ((d : ℝ) - 1) 0 := by
    refine (hlin.pow (d - 1)).congr_deriv ?_; simp [Nat.cast_sub hd]
  rw [show harmonicStrainedPressure d z₀ K ρN0 φ₀ φ =
      fun ε ↦ c * ((1 - (1 + ε) * u) / (1 + ε) ^ (d - 1)) from
    funext fun ε ↦ by rw [harmonicStrainedPressure_def]; dsimp [c, u]; ring]
  refine ((hnum.div hden (by simp)).const_mul c).congr_deriv ?_
  rw [harmonicBulkModulus_def]; dsimp [c, u]; simp only [add_zero, one_pow, mul_one, div_one]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']; ring

/-- Exact `d`-dimensional bulk modulus `-V dP/dV` via the volumetric strain `(1 + ε)^d - 1`. -/
theorem harmonic_bulkModulus_tendsto {d : ℕ} (hd : 0 < d) (z₀ K ρN0 φ₀ φ : ℝ)
    (hφ₀ : 0 < φ₀) (hφ : 0 < φ) :
    Tendsto (fun ε : ℝ ↦ -((harmonicStrainedPressure d z₀ K ρN0 φ₀ φ ε -
        harmonicStrainedPressure d z₀ K ρN0 φ₀ φ 0) / ((1 + ε) ^ d - 1)))
      (𝓝[≠] 0) (𝓝 (harmonicBulkModulus d z₀ K ρN0 φ₀ φ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hp := hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_harmonic_strained_pressure hd z₀ K ρN0 φ₀ φ hφ₀ hφ)
  have hv0 : HasDerivAt (fun ε : ℝ ↦ (1 + ε) ^ d) (d : ℝ) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_add 1).pow d).congr_deriv ?_; simp
  have hdiv := (hp.div (hasDerivAt_iff_tendsto_slope.mp hv0) hd_ne).neg
  rw [show -(-(d : ℝ) * harmonicBulkModulus d z₀ K ρN0 φ₀ φ / (d : ℝ)) =
      harmonicBulkModulus d z₀ K ρN0 φ₀ φ by field_simp [hd_ne]] at hdiv
  refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  dsimp only [Pi.neg_apply, Pi.div_apply]; rw [slope_def_field, slope_def_field]
  simp only [sub_zero, add_zero, one_pow]; field_simp [hε]

/-- Errata counterexample for Eq. (241): the `2 * ε` denominator yields `(d / 2) * |B|` instead
of `B`; in `d = 3` (`z₀ = 12`, `K > 0`, `ρN0 > 0`, `0 < φ₀ < φ`), `(3 / 2) * B ≠ B` and Eq.
(241)'s unsigned RHS is strictly negative. -/
theorem errata_bulkModulus_dim3_counterexample {d : ℕ} (hd : 0 < d) (z₀ K ρN0 φ₀ φ : ℝ)
    (hφ₀ : 0 < φ₀) (hφ : 0 < φ) :
    Tendsto (fun ε : ℝ ↦ |(harmonicStrainedPressure d z₀ K ρN0 φ₀ φ ε -
        harmonicStrainedPressure d z₀ K ρN0 φ₀ φ 0) / (2 * ε)|)
      (𝓝[≠] 0) (𝓝 ((d : ℝ) / 2 * |harmonicBulkModulus d z₀ K ρN0 φ₀ φ|)) ∧
      (∀ {K' ρN0' φ₀' φ' : ℝ}, 0 < K' → 0 < ρN0' → 0 < φ₀' → φ₀' < φ' →
        0 < harmonicBulkModulus 3 12 K' ρN0' φ₀' φ' ∧
        (3 / 2 : ℝ) * harmonicBulkModulus 3 12 K' ρN0' φ₀' φ' ≠
          harmonicBulkModulus 3 12 K' ρN0' φ₀' φ' ∧
        ((12 * K' * ρN0' / (2 * 3)) * (φ₀' / φ') ^ (-1 + 1 / (3 : ℝ)) *
          ((3 - 2) * (φ₀' / φ') ^ (1 / (3 : ℝ)) - (3 - 1))) < 0) := by
  refine ⟨?_, ?_⟩
  · have hp := ((hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_harmonic_strained_pressure hd z₀ K ρN0 φ₀ φ hφ₀ hφ)).div_const (2 : ℝ)).abs
    rw [show |-(d : ℝ) * harmonicBulkModulus d z₀ K ρN0 φ₀ φ / 2| =
        (d : ℝ) / 2 * |harmonicBulkModulus d z₀ K ρN0 φ₀ φ| by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg d), abs_two]; ring] at hp
    refine hp.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [slope_def_field, sub_zero]; ring_nf
  · intro K' ρN0' φ₀' φ' hK' hρ' hφ₀' hlt; have hφ' : 0 < φ' := hφ₀'.trans hlt
    have hrpow_lt : (φ₀' / φ') ^ (1 / (3 : ℝ)) < 1 :=
      Real.rpow_lt_one (div_pos hφ₀' hφ').le ((div_lt_one hφ').mpr hlt) (by norm_num)
    have hB_pos : 0 < harmonicBulkModulus 3 12 K' ρN0' φ₀' φ' := by
      rw [harmonicBulkModulus_def]; exact mul_pos (by positivity) (by linarith)
    exact ⟨hB_pos, by linarith, mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩

/-- Concrete non-vacuity witness for the `d = 3` bulk-modulus erratum hypotheses. -/
theorem errata_bulkModulus_dim3_nonvacuous :
    ∃ K' ρN0' φ₀' φ' : ℝ, 0 < K' ∧ 0 < ρN0' ∧ 0 < φ₀' ∧ φ₀' < φ' :=
  ⟨1 / 2, 1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact 2D harmonic bulk modulus formula (line 244) from `z₀ = 6` and `ρN0 = (2 √3 a₀²)⁻¹`. -/
theorem harmonic_bulkModulus_2d {K a₀ φ₀ φ : ℝ} (ha₀ : 0 < a₀) (hφ₀ : 0 < φ₀) (hφ : 0 < φ) :
    harmonicBulkModulus 2 6 K (2 * Real.sqrt 3 * a₀ ^ 2)⁻¹ φ₀ φ =
      harmonicBulkModulus2D K a₀ φ₀ φ := by
  rw [harmonicBulkModulus_def, harmonicBulkModulus2D_def, Nat.cast_ofNat,
    show (-1 + 1 / (2 : ℝ)) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hφ₀ hφ).le,
    ← Real.inv_rpow (div_pos hφ₀ hφ).le, inv_div]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp [ha₀.ne', hs3]; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Affine simple shear `(x, y) ↦ (x + γ y, y)` applied to `triangularNeighbors R₀ j`. -/
noncomputable def shearedTriangularNeighbor (R₀ γ : ℝ) (j : Fin 6) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[triangularNeighbors R₀ j 0 + γ * triangularNeighbors R₀ j 1, triangularNeighbors R₀ j 1]

/-- Definitional expansion of `shearedTriangularNeighbor`. -/
theorem shearedTriangularNeighbor_def (R₀ γ : ℝ) (j : Fin 6) :
    shearedTriangularNeighbor R₀ γ j =
      !₂[triangularNeighbors R₀ j 0 + γ * triangularNeighbors R₀ j 1,
        triangularNeighbors R₀ j 1] := by rfl

private lemma norm_shearedTriangularNeighbor {R₀ : ℝ} (hR₀ : 0 < R₀) (γ : ℝ) {j : Fin 6}
    (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) :
    ‖shearedTriangularNeighbor R₀ γ j‖ = (Real.sqrt 3 / 2 * R₀) *
      Real.sqrt (1 + (γ + (if j = 1 ∨ j = 4 then 1 else -1) / Real.sqrt 3) ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
    Real.sq_sqrt (by positivity), shearedTriangularNeighbor_def]
  rcases hj with rfl | rfl | rfl | rfl <;>
    simp [triangularNeighbors_one, triangularNeighbors_two, triangularNeighbors_four,
      triangularNeighbors_five] <;> field_simp [hs3] <;> nlinarith [hsq3]

/-- Exact 2D triangular affine shear stress `Σ_{xy}(γ)` (Eq. 261) from `virialStress`. -/
theorem triangular_affine_shear_stress_eq (N : ℕ) {V K a₀ R₀ : ℝ} (γ : ℝ)
    (hV : V ≠ 0) (ha₀ : 0 < a₀) (hR₀ : 0 < R₀) :
    let r : Fin N → Fin 6 → Fin 2 → ℝ := fun _ j μ ↦ shearedTriangularNeighbor R₀ γ j μ
    let f : Fin N → Fin 6 → Fin 2 → ℝ := fun _ j μ ↦
      ((K / a₀) * (1 - ‖shearedTriangularNeighbor R₀ γ j‖ / (2 * a₀)) /
        ‖shearedTriangularNeighbor R₀ γ j‖) * shearedTriangularNeighbor R₀ γ j μ
    virialStress V r f 0 1 = triangularAffineShearStress N V K a₀ R₀ γ := by
  intro r f; rw [virialStress_apply, triangularAffineShearStress_def]
  simp only [r, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_six, Fin.isValue]
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  set sP : ℝ := Real.sqrt (1 + (γ + 1 / Real.sqrt 3) ^ 2)
  set sM : ℝ := Real.sqrt (1 + (γ - 1 / Real.sqrt 3) ^ 2)
  have h1 : ‖shearedTriangularNeighbor R₀ γ 1‖ = (Real.sqrt 3 / 2 * R₀) * sP := by
    simpa [sP] using norm_shearedTriangularNeighbor (j := 1) hR₀ γ (by decide)
  have h4 : ‖shearedTriangularNeighbor R₀ γ 4‖ = (Real.sqrt 3 / 2 * R₀) * sP := by
    simpa [sP] using norm_shearedTriangularNeighbor (j := 4) hR₀ γ (by decide)
  have h2 : ‖shearedTriangularNeighbor R₀ γ 2‖ = (Real.sqrt 3 / 2 * R₀) * sM := by
    simpa [sM, sub_eq_add_neg, neg_div] using
      norm_shearedTriangularNeighbor (j := 2) hR₀ γ (by decide)
  have h5 : ‖shearedTriangularNeighbor R₀ γ 5‖ = (Real.sqrt 3 / 2 * R₀) * sM := by
    simpa [sM, sub_eq_add_neg, neg_div] using
      norm_shearedTriangularNeighbor (j := 5) hR₀ γ (by decide)
  rw [h1, h4, h2, h5]
  simp only [shearedTriangularNeighbor_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    triangularNeighbors_zero, triangularNeighbors_one, triangularNeighbors_two,
    triangularNeighbors_three, triangularNeighbors_four, triangularNeighbors_five,
    mul_zero, add_zero, zero_add]
  have hp : 0 < sP := by positivity
  have hm : 0 < sM := by positivity
  field_simp [hV, ha₀.ne', hR₀.ne', hs3_ne, hp.ne', hm.ne']
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have hquad3 : Real.sqrt 3 ^ 4 = 9 := by rw [pow_succ, hcube3]; nlinarith [hsq3]
  ring_nf; simp only [hsq3, hcube3, hquad3]; ring

/-- Derivative of `triangularAffineShearStress` at `γ = 0`, giving the exact 2D shear modulus
`G = -d⟨Σ_{xy}⟩/dγ|_0 = (√3 K / (2 a₀²)) (1 - 3/4 (φ / φ₀)^(1/2))` (Eq. 267). -/
theorem hasDerivAt_triangular_affine_shear_stress (N : ℕ) {V K a₀ R₀ : ℝ}
    (ha₀ : 0 < a₀) (hR₀ : 0 < R₀) (hV : V ≠ 0) :
    HasDerivAt (triangularAffineShearStress N V K a₀ R₀)
      ((3 * (N : ℝ) * K * R₀ / (2 * V * a₀)) * (3 / 4 - R₀ / (2 * a₀))) 0 ∧
      (∀ {φ₀ φ : ℝ}, 0 < φ₀ → 0 < φ →
        (N : ℝ) / V = (2 * Real.sqrt 3 * a₀ ^ 2)⁻¹ * (φ / φ₀) →
        R₀ = crystallineSpacing 2 a₀ φ₀ φ →
        -((3 * (N : ℝ) * K * R₀ / (2 * V * a₀)) * (3 / 4 - R₀ / (2 * a₀))) =
          harmonicShearModulus2D K a₀ φ₀ φ) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hunit (c : ℝ) (hc : c ^ 2 = 1 / 3) :
      HasDerivAt (fun t : ℝ ↦ (t + c) / Real.sqrt (1 + (t + c) ^ 2)) (3 * Real.sqrt 3 / 8) 0 := by
    have h43 : 1 + c ^ 2 = 4 / 3 := by linarith
    have hlin : HasDerivAt (fun t : ℝ ↦ t + c) 1 0 := (hasDerivAt_id 0).add_const c
    have hsq := ((hlin.pow 2).const_add 1).sqrt (by simp [h43])
    refine (hlin.div hsq (Real.sqrt_pos.mpr (by simp [h43])).ne').congr_deriv ?_
    have hsq43 : Real.sqrt (4 / 3 : ℝ) = 2 / Real.sqrt 3 := (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (by positivity)).mp (by rw [Real.sq_sqrt (by norm_num), div_pow, hsq3]; norm_num)
    simp only [Pi.pow_apply, zero_add, Nat.cast_ofNat, mul_one, h43, hsq43]
    field_simp [hs3_ne]; norm_num; nlinarith [hc, hsq3]
  have hinv3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsq3]
  have hm := hunit (-(1 / Real.sqrt 3)) (by rw [neg_sq, hinv3])
  have hp := hunit (1 / Real.sqrt 3) hinv3
  have hsum := (((hasDerivAt_id (0 : ℝ)).const_mul (-(R₀ / (2 * a₀)))).add
    ((hm.add hp).const_mul (1 / Real.sqrt 3))).const_mul (3 * (N : ℝ) * K * R₀ / (2 * V * a₀))
  refine ⟨?_, ?_⟩
  · rw [show triangularAffineShearStress N V K a₀ R₀ = fun t ↦
        (3 * (N : ℝ) * K * R₀ / (2 * V * a₀)) * (-(R₀ / (2 * a₀)) * t + (1 / Real.sqrt 3) *
          ((t + -(1 / Real.sqrt 3)) / Real.sqrt (1 + (t + -(1 / Real.sqrt 3)) ^ 2) +
           (t + 1 / Real.sqrt 3) / Real.sqrt (1 + (t + 1 / Real.sqrt 3) ^ 2))) from
      funext fun t ↦ by rw [triangularAffineShearStress_def]; simp only [sub_eq_add_neg]]
    refine hsum.congr_deriv ?_; simp only [mul_one]; field_simp [hs3_ne]; ring
  · intro φ₀ φ hφ₀ hφ hNV hR; rw [harmonicShearModulus2D_def]
    have hq_pos : 0 < φ / φ₀ := div_pos hφ hφ₀
    have hR' : R₀ = 2 * a₀ * ((φ / φ₀) ^ (1 / (2 : ℝ)))⁻¹ := by
      rw [← Real.inv_rpow hq_pos.le, inv_div]; simpa [crystallineSpacing_def] using hR
    have hN' : (N : ℝ) = V * ((2 * Real.sqrt 3 * a₀ ^ 2)⁻¹ * (φ / φ₀)) := by
      have := congr_arg (· * V) hNV; rw [div_mul_cancel₀ _ hV] at this; linarith
    have hsq_half : ((φ / φ₀) ^ (1 / (2 : ℝ))) ^ 2 = φ / φ₀ := by
      rw [sq, ← Real.rpow_add hq_pos]; norm_num
    have hrpow_ne : (φ / φ₀) ^ (1 / (2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    rw [hN', hR']; field_simp [ha₀.ne', hV, hs3_ne, hrpow_ne, hφ₀.ne', hφ.ne']
    rw [hsq3, hsq_half]; field_simp [hφ₀.ne']; ring

private lemma harmonic2D_B_add_G (K a₀ φ₀ φ : ℝ) :
    harmonicBulkModulus2D K a₀ φ₀ φ + harmonicShearModulus2D K a₀ φ₀ φ =
      (Real.sqrt 3 * K / (8 * a₀ ^ 2)) * (4 - (φ / φ₀) ^ (1 / 2 : ℝ)) := by
  rw [harmonicBulkModulus2D_def, harmonicShearModulus2D_def]; ring

/-- Planar Young's modulus identity (Eq. 273) for 2D harmonic crystals. -/
theorem planar_youngs_modulus_eq {K a₀ φ₀ φ : ℝ} (ha₀ : 0 < a₀) (hφ₀ : 0 < φ₀) (hφ : 0 < φ)
    (hden : 4 - (φ / φ₀) ^ (1 / 2 : ℝ) ≠ 0) (hK : K ≠ 0) :
    let B := harmonicBulkModulus2D K a₀ φ₀ φ
    let G := harmonicShearModulus2D K a₀ φ₀ φ
    planarYoungsModulus B G = (Real.sqrt 3 * K / a₀ ^ 2) * (φ / φ₀) ^ (1 / 2 : ℝ) *
      ((4 - 3 * (φ / φ₀) ^ (1 / 2 : ℝ)) / (4 - (φ / φ₀) ^ (1 / 2 : ℝ))) := by
  intro B G; dsimp [B, G]
  rw [planarYoungsModulus_def, harmonic2D_B_add_G, harmonicBulkModulus2D_def,
    harmonicShearModulus2D_def]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hq : (φ / φ₀) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hφ hφ₀) _).ne'
  field_simp [ha₀.ne', hK, hs3, hden, hq]; ring

/-- Planar Poisson's ratio identity (Eq. 274) for 2D harmonic crystals. -/
theorem planar_poissons_ratio_eq {K a₀ φ₀ φ : ℝ} (ha₀ : 0 < a₀) (hφ₀ : 0 < φ₀) (hφ : 0 < φ)
    (hK : K ≠ 0) (hden : 4 - (φ / φ₀) ^ (1 / 2 : ℝ) ≠ 0) :
    let B := harmonicBulkModulus2D K a₀ φ₀ φ
    let G := harmonicShearModulus2D K a₀ φ₀ φ
    planarPoissonsRatio B G =
      (5 * (φ / φ₀) ^ (1 / 2 : ℝ) - 4) / (4 - (φ / φ₀) ^ (1 / 2 : ℝ)) := by
  intro B G; dsimp [B, G]
  rw [planarPoissonsRatio_def, harmonic2D_B_add_G, harmonicBulkModulus2D_def,
    harmonicShearModulus2D_def]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hq : (φ / φ₀) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hφ hφ₀) _).ne'
  field_simp [ha₀.ne', hK, hs3, hden, hq]; ring

/-! ### 4. 2D Lennard-Jones Lattice Sums, Bulk and Shear Moduli (Section 4, Eqs. 281–291) -/

/-- Dimensionless 2D triangular lattice sum `a = ∑_{q ≠ 0} |q|^{-6}` (Eq. 287). -/
noncomputable def ljTriangularSumA : ℝ :=
  (2 / Real.sqrt 3) ^ 3 * ZLattice.epsteinZeta ZLattice.unitTriangularLattice 6

/-- Dimensionless 2D triangular lattice sum `b = ∑_{q ≠ 0} |q|^{-12}` (Eq. 287). -/
noncomputable def ljTriangularSumB : ℝ :=
  (2 / Real.sqrt 3) ^ 6 * ZLattice.epsteinZeta ZLattice.unitTriangularLattice 12

/-- Definitional expansion of `ljTriangularSumA`. -/
theorem ljTriangularSumA_def : ljTriangularSumA =
    (2 / Real.sqrt 3) ^ 3 * ZLattice.epsteinZeta ZLattice.unitTriangularLattice 6 := by rfl

/-- Definitional expansion of `ljTriangularSumB`. -/
theorem ljTriangularSumB_def : ljTriangularSumB =
    (2 / Real.sqrt 3) ^ 6 * ZLattice.epsteinZeta ZLattice.unitTriangularLattice 12 := by rfl

private noncomputable def triUnitVec (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  let y : ℝ := Real.sqrt 3 / 2
  p.1 • !₂[(Real.sqrt y)⁻¹, 0] + p.2 • !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]

private lemma norm_sq_triUnitVec (p : ℤ × ℤ) :
    ‖triUnitVec p‖ ^ 2 = (2 / Real.sqrt 3) * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  let y : ℝ := Real.sqrt 3 / 2; have hy : 0 < y := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hysq : y ^ 2 = 3 / 4 := by dsimp [y]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [triUnitVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zsmul_eq_mul, mul_zero, zero_add]
  rw [show 2 / Real.sqrt 3 = y⁻¹ by dsimp [y]; field_simp [hs3]]; push_cast
  have h1 : ((p.1 : ℝ) * (Real.sqrt y)⁻¹ + (p.2 : ℝ) * (1 / 2 * (Real.sqrt y)⁻¹)) ^ 2 +
      ((p.2 : ℝ) * Real.sqrt y) ^ 2 = ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ +
        (p.2 : ℝ) ^ 2 * Real.sqrt y ^ 2 := by ring
  rw [h1, Real.sq_sqrt hy.le]; field_simp [hy.ne']; nlinarith [hysq]

private lemma quadForm_pos_of_ne_zero {p : ℤ × ℤ} (hp : p ≠ 0) :
    (1 : ℤ) ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
  have h4 : 0 < 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) := by
    rcases hne with hm | hn
    · linarith [show 0 < 3 * p.1 ^ 2 by positivity, sq_nonneg (p.1 + 2 * p.2)]
    · linarith [show 0 < 3 * p.2 ^ 2 by positivity, sq_nonneg (2 * p.1 + p.2)]
  omega

private lemma triUnitVec_mem (p : ℤ × ℤ) : triUnitVec p ∈ ZLattice.unitTriangularLattice := by
  rw [ZLattice.unitTriangularLattice_def, ZLattice.planarParamLattice_def]
  exact add_mem (Submodule.smul_mem _ p.1 (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ p.2 (Submodule.subset_span ⟨1, rfl⟩))

private lemma triUnitVec_injective : Function.Injective triUnitVec := by
  intro p₁ p₂ h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [triUnitVec, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zsmul_eq_mul, mul_zero, zero_add] at h0 h1
  have hsy : Real.sqrt (Real.sqrt 3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hp2 : p₁.2 = p₂.2 := Int.cast_injective (mul_right_cancel₀ hsy h1)
  rw [hp2] at h0
  exact Prod.ext (Int.cast_injective (mul_right_cancel₀ (inv_ne_zero hsy) (by linarith))) hp2

private lemma exists_triUnitVec_eq (q : ZLattice.unitTriangularLattice) :
    ∃ p : ℤ × ℤ, triUnitVec p = (q : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨qv, hqv⟩ := q
  rw [ZLattice.unitTriangularLattice_def, ZLattice.planarParamLattice_def] at hqv
  set y : ℝ := Real.sqrt 3 / 2
  have hr : Set.range ![!₂[(Real.sqrt y)⁻¹, 0],
      !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]] =
      {!₂[(Real.sqrt y)⁻¹, 0], !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]} := by
    ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hr, Submodule.mem_span_pair] at hqv; obtain ⟨m, n, hmn⟩ := hqv; exact ⟨(m, n), hmn⟩

private noncomputable def triUnitLatticeEquiv :
    {p : ℤ × ℤ // p ≠ 0} ≃ {q : ZLattice.unitTriangularLattice // q ≠ 0} where
  toFun p := ⟨⟨triUnitVec p.1, triUnitVec_mem p.1⟩, fun h0 ↦ p.2 <|
    triUnitVec_injective (by simpa [triUnitVec] using congr_arg Subtype.val h0)⟩
  invFun q := ⟨(exists_triUnitVec_eq q.1).choose, fun h0 ↦ q.2 <| Subtype.ext (by
    rw [← (exists_triUnitVec_eq q.1).choose_spec, h0]; simp [triUnitVec])⟩
  left_inv p := by ext1; exact triUnitVec_injective (exists_triUnitVec_eq _).choose_spec
  right_inv q := by ext1; ext1; exact (exists_triUnitVec_eq q.1).choose_spec

private lemma triUnitLatticeEquiv_norm_rpow (k : ℕ) (p : {p : ℤ × ℤ // p ≠ 0}) :
    (2 / Real.sqrt 3) ^ k *
        ‖((triUnitLatticeEquiv p).1 : EuclideanSpace ℝ (Fin 2))‖ ^ (-(2 * (k : ℝ))) =
      ((p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) := by
  have hc : 0 < 2 / Real.sqrt 3 := by positivity
  have hq : (0 : ℝ) < ((p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast Int.lt_of_lt_of_le (by norm_num) (quadForm_pos_of_ne_zero p.2)
  rw [show ‖((triUnitLatticeEquiv p).1 : EuclideanSpace ℝ (Fin 2))‖ ^ (-(2 * (k : ℝ))) =
      (‖triUnitVec p.1‖ ^ 2) ^ (-(k : ℝ)) by
    change ‖triUnitVec p.1‖ ^ (-(2 * (k : ℝ))) = _
    rw [← Real.rpow_natCast ‖triUnitVec p.1‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring,
    norm_sq_triUnitVec p.1, Real.mul_rpow hc.le hq.le, Real.rpow_neg hc.le,
    Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hc.ne'), one_mul]

private lemma ljTriangularSum_eq_tsum (k : ℕ) :
    (2 / Real.sqrt 3) ^ k * ZLattice.epsteinZeta ZLattice.unitTriangularLattice (2 * (k : ℝ)) =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        ((p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) := by
  rw [ZLattice.epsteinZeta_eq_tsum, ← tsum_mul_left, ← triUnitLatticeEquiv.tsum_eq]
  exact tsum_congr (triUnitLatticeEquiv_norm_rpow k)

/-- Exact series representation `ljTriangularSumA = ∑_{(m,n)≠0} (m² + mn + n²)⁻³` (Eq. 287). -/
theorem ljTriangularSumA_eq_tsum : ljTriangularSumA = ∑' q : {q : ℤ × ℤ // q ≠ 0},
    ((q.1.1 ^ 2 + q.1.1 * q.1.2 + q.1.2 ^ 2 : ℤ) : ℝ) ^ (-3 : ℝ) := by
  rw [ljTriangularSumA_def, show (6 : ℝ) = 2 * ((3 : ℕ) : ℝ) by norm_num]
  simpa using ljTriangularSum_eq_tsum 3

/-- Exact series representation `ljTriangularSumB = ∑_{(m,n)≠0} (m² + mn + n²)⁻⁶` (Eq. 287). -/
theorem ljTriangularSumB_eq_tsum : ljTriangularSumB = ∑' q : {q : ℤ × ℤ // q ≠ 0},
    ((q.1.1 ^ 2 + q.1.1 * q.1.2 + q.1.2 ^ 2 : ℤ) : ℝ) ^ (-6 : ℝ) := by
  rw [ljTriangularSumB_def, show (12 : ℝ) = 2 * ((6 : ℕ) : ℝ) by norm_num]
  simpa using ljTriangularSum_eq_tsum 6

private lemma summable_quadForm_rpow {k : ℕ} (hk : 1 < k) :
    Summable fun q : {q : ℤ × ℤ // q ≠ 0} ↦
      ((q.1.1 ^ 2 + q.1.1 * q.1.2 + q.1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) := by
  have hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < 2 * (k : ℝ) := by
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; exact_mod_cast (by omega : 2 < 2 * k)
  exact (((ZLattice.summable_epsteinZeta ZLattice.unitTriangularLattice hs).comp_injective
    triUnitLatticeEquiv.injective).mul_left ((2 / Real.sqrt 3) ^ k)).congr
    (triUnitLatticeEquiv_norm_rpow k)

private def hexWedgeMap : Fin 6 → ℕ × ℕ → ℤ × ℤ
  | 0, (a, b) => (a, b)
  | 1, (a, b) => (-(b : ℤ), (a : ℤ) + b)
  | 2, (a, b) => (-((a : ℤ) + b), a)
  | 3, (a, b) => (-(a : ℤ), -(b : ℤ))
  | 4, (a, b) => (b, -((a : ℤ) + b))
  | 5, (a, b) => ((a : ℤ) + b, -(a : ℤ))

private def hexWedgeInv (q : ℤ × ℤ) : Fin 6 × (ℕ × ℕ) :=
  if 0 < q.1 then
    if 0 ≤ q.2 then (0, q.1.toNat, q.2.toNat)
    else if 0 ≤ q.1 + q.2 then (5, (-q.2).toNat, (q.1 + q.2).toNat)
    else (4, (-(q.1 + q.2)).toNat, q.1.toNat)
  else if q.1 = 0 then if 0 < q.2 then (1, q.2.toNat, 0) else (4, (-q.2).toNat, 0)
  else if q.2 ≤ 0 then (3, (-q.1).toNat, (-q.2).toNat)
  else if 0 < q.1 + q.2 then (1, (q.1 + q.2).toNat, (-q.1).toNat)
  else (2, q.2.toNat, (-(q.1 + q.2)).toNat)

private lemma hexWedgeInv_map (r : Fin 6) (a b : ℕ) (ha : 1 ≤ a) :
    hexWedgeInv (hexWedgeMap r (a, b)) = (r, a, b) := by
  fin_cases r <;> dsimp [hexWedgeMap, hexWedgeInv] <;> split_ifs <;>
    first | (exfalso; omega) | (ext <;> dsimp <;> omega)

private lemma hexWedgeMap_inv (q : ℤ × ℤ) (hq : q ≠ 0) :
    hexWedgeMap (hexWedgeInv q).1 (hexWedgeInv q).2 = q ∧ 1 ≤ (hexWedgeInv q).2.1 := by
  have hq0 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by by_contra h; push Not at h; exact hq (Prod.ext h.1 h.2)
  dsimp [hexWedgeInv]; split_ifs <;> dsimp [hexWedgeMap] <;>
    exact ⟨Prod.ext (by omega) (by omega), by omega⟩

private def hexWedgeEquiv : Fin 6 × {p : ℕ × ℕ // 1 ≤ p.1} ≃ {q : ℤ × ℤ // q ≠ 0} where
  toFun rp := ⟨hexWedgeMap rp.1 rp.2.1, fun h0 ↦ by
    rcases rp with ⟨r, ⟨⟨a, b⟩, ha⟩⟩
    fin_cases r <;> simp [hexWedgeMap, Prod.ext_iff] at h0 <;> omega⟩
  invFun q := ⟨(hexWedgeInv q.1).1, ⟨(hexWedgeInv q.1).2, (hexWedgeMap_inv q.1 q.2).2⟩⟩
  left_inv := fun ⟨r, ⟨⟨a, b⟩, ha⟩⟩ ↦ by
    have h := hexWedgeInv_map r a b ha; exact Prod.ext (by simp [h]) (Subtype.ext (by simp [h]))
  right_inv q := Subtype.ext (hexWedgeMap_inv q.1 q.2).1

private def triQ (a b : ℕ) : ℕ := a ^ 2 + a * b + b ^ 2

private lemma tsum_quadForm_eq_six_mul_wedge {k : ℕ} (hk : 1 < k) :
    Summable (fun p : {p : ℕ × ℕ // 1 ≤ p.1} ↦ (triQ p.1.1 p.1.2 : ℝ) ^ (-(k : ℝ))) ∧
      ∑' q : {q : ℤ × ℤ // q ≠ 0},
          ((q.1.1 ^ 2 + q.1.1 * q.1.2 + q.1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) =
        6 * ∑' p : {p : ℕ × ℕ // 1 ≤ p.1}, (triQ p.1.1 p.1.2 : ℝ) ^ (-(k : ℝ)) := by
  let f : {p : ℕ × ℕ // 1 ≤ p.1} → ℝ := fun p ↦ (triQ p.1.1 p.1.2 : ℝ) ^ (-(k : ℝ))
  have hQ_eq (x : Fin 6 × {p : ℕ × ℕ // 1 ≤ p.1}) :
      (((hexWedgeEquiv x).1.1 ^ 2 + (hexWedgeEquiv x).1.1 * (hexWedgeEquiv x).1.2 +
          (hexWedgeEquiv x).1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) = f x.2 := by
    have hq : (hexWedgeMap x.1 x.2.1).1 ^ 2 + (hexWedgeMap x.1 x.2.1).1 *
        (hexWedgeMap x.1 x.2.1).2 + (hexWedgeMap x.1 x.2.1).2 ^ 2 =
        (triQ x.2.1.1 x.2.1.2 : ℤ) := by
      rcases x with ⟨r, p⟩; fin_cases r <;> dsimp [hexWedgeMap, triQ] <;> ring
    rw [show (hexWedgeEquiv x).1 = hexWedgeMap x.1 x.2.1 from rfl, hq, Int.cast_natCast]
  have hsummProd : Summable (fun x : Fin 6 × {p : ℕ × ℕ // 1 ≤ p.1} ↦ f x.2) :=
    ((summable_quadForm_rpow hk).comp_injective hexWedgeEquiv.injective).congr hQ_eq
  refine ⟨hsummProd.prod_factor 0, ?_⟩
  rw [← hexWedgeEquiv.tsum_eq, tsum_congr hQ_eq, hsummProd.tsum_prod]
  simp only [tsum_const, Nat.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; rfl

private def ljWedgePairs : Finset (ℕ × ℕ) := Finset.Icc 1 5 ×ˢ Finset.range 6
private def ljWedgeBox : Finset {p : ℕ × ℕ // 1 ≤ p.1} := ljWedgePairs.subtype (fun p ↦ 1 ≤ p.1)

private lemma tsum_inv_pow_five_tail_le :
    Summable (fun k : ℕ ↦ ((k + 6 : ℕ) : ℝ) ^ (-5 : ℝ)) ∧
      ∑' k : ℕ, ((k + 6 : ℕ) : ℝ) ^ (-5 : ℝ) ≤ (1 / 2500 : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ ((k + 6 : ℕ) : ℝ) ^ (-5 : ℝ)
  let g : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (((k + 5 : ℕ) : ℝ) ^ 4)⁻¹
  have hstep (k : ℕ) : a k ≤ g k - g (k + 1) := by
    let x : ℝ := ((k + 5 : ℕ) : ℝ); have hxp : 0 < x := by dsimp [x]; positivity
    have hx1 : ((k + 6 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    dsimp [a, g]; rw [hx1, show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_sub,
      inv_sub_inv (by positivity) (by positivity), div_mul_div_comm, one_mul,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 4 * x ^ 4 ≤ ((x + 1) ^ 4 - x ^ 4) * (x + 1) := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x, pow_pos hxp 4, pow_pos (by linarith : 0 < x + 1) 4]
  have hpart (N : ℕ) : ∑ k ∈ Finset.range N, a k ≤ g 0 :=
    (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (Finset.sum_range_sub' g N) |>.trans
      (sub_le_self _ (by dsimp [g]; positivity))
  have hsum : Summable a := summable_of_sum_range_le (fun k ↦ by dsimp [a]; positivity) hpart
  exact ⟨hsum, (hsum.tsum_le_of_sum_range_le hpart).trans_eq (by dsimp [g]; norm_num)⟩

private lemma lj_wedge_tail_bound {p : ℕ} (hp : 3 ≤ p) :
    ∑' q : {q : {p : ℕ × ℕ // 1 ≤ p.1} // q ∉ ljWedgeBox},
      (triQ q.1.1.1 q.1.1.2 : ℝ) ^ (-(p : ℝ)) ≤ (1 / 1250 : ℝ) := by
  classical
  have hsumm := (tsum_quadForm_eq_six_mul_wedge (by omega : 1 < p)).1.subtype (· ∉ ljWedgeBox)
  let φ : {q : {p : ℕ × ℕ // 1 ≤ p.1} // q ∉ ljWedgeBox} → ℕ := fun q ↦ q.1.1.1 ⊔ q.1.1.2 - 6
  have hφ_ge (q : {q : {p : ℕ × ℕ // 1 ≤ p.1} // q ∉ ljWedgeBox}) : 6 ≤ q.1.1.1 ⊔ q.1.1.2 := by
    by_contra! hlt; apply q.2; have h5 : q.1.1.1 ⊔ q.1.1.2 ≤ 5 := by omega
    simp only [ljWedgeBox, ljWedgePairs, Finset.mem_subtype, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range]
    exact ⟨⟨q.1.2, (le_max_left _ _).trans h5⟩, Nat.lt_succ_of_le ((le_max_right _ _).trans h5)⟩
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  let M := s.sup φ + 1
  rw [← Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := φ) hq))) _]
  have hfib : ∀ k ∈ Finset.range M, ∑ q ∈ s.filter (fun q ↦ φ q = k),
      (triQ q.1.1.1 q.1.1.2 : ℝ) ^ (-(p : ℝ)) ≤ 2 * ((k + 6 : ℕ) : ℝ) ^ (-5 : ℝ) := fun k _ ↦ by
    have hmax (q) (hq : q ∈ s.filter (fun q ↦ φ q = k)) : q.1.1.1 ⊔ q.1.1.2 = k + 6 := by
      have hqk := (Finset.mem_filter.mp hq).2; have := hφ_ge q; dsimp [φ] at hqk; omega
    have hcard : (s.filter (fun q ↦ φ q = k)).card ≤ 2 * (k + 6) := by
      refine (Finset.card_le_card_of_injOn (t := ({k + 6} ×ˢ Finset.range (k + 7)) ∪
          (Finset.Ico 1 (k + 6) ×ˢ {k + 6})) (fun q ↦ q.1.1) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))).trans
        ((Finset.card_union_le _ _).trans_eq (by simp [Nat.card_Ico]; omega))
      have := hmax q hq; have := q.1.2
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_range, Finset.mem_Ico]
      by_cases h1 : q.1.1.1 = k + 6
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨⟨this, by omega⟩, by omega⟩
    have hterm : ∀ q ∈ s.filter (fun q ↦ φ q = k),
        (triQ q.1.1.1 q.1.1.2 : ℝ) ^ (-(p : ℝ)) ≤ ((k + 6 : ℕ) : ℝ) ^ (-6 : ℝ) := fun q hq ↦ by
      have hle : (k + 6) ^ 2 ≤ triQ q.1.1.1 q.1.1.2 := by
        dsimp [triQ]
        rcases max_choice q.1.1.1 q.1.1.2 with h | h <;> rw [← hmax q hq, h] <;> nlinarith
      have hq1 : 1 ≤ triQ q.1.1.1 q.1.1.2 := (Nat.one_le_pow 2 (k + 6) (by omega)).trans hle
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
      refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1 : (1 : ℝ) ≤ _)
        (by linarith : -(p : ℝ) ≤ -3)).trans ((Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast hle : ((k + 6 : ℕ) : ℝ) ^ 2 ≤ _) (by norm_num)).trans_eq ?_)
      rw [← Real.rpow_natCast ((k + 6 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard)
      (by positivity)).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, show ((k + 6 : ℕ) : ℝ) *
        ((k + 6 : ℕ) : ℝ) ^ (-6 : ℝ) = ((k + 6 : ℕ) : ℝ) ^ (1 : ℝ) *
        ((k + 6 : ℕ) : ℝ) ^ (-6 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add (by positivity)]
    norm_num
  refine ((Finset.sum_le_sum hfib).trans ((Finset.mul_sum _ _ _).symm.trans_le ?_)).trans_eq
    (by norm_num : (2 : ℝ) * (1 / 2500) = 1 / 1250)
  gcongr; exact (tsum_inv_pow_five_tail_le.1.sum_le_tsum (Finset.range M)
    fun _ _ ↦ by positivity).trans tsum_inv_pow_five_tail_le.2

private lemma lj_wedge_core_bounds (p : ℕ) :
    ((∑ v ∈ ljWedgePairs, 1000000 / triQ v.1 v.2 ^ p : ℕ) : ℝ) / 1000000 ≤
      ∑ q ∈ ljWedgeBox, (triQ q.1.1 q.1.2 : ℝ) ^ (-(p : ℝ)) ∧
      ∑ q ∈ ljWedgeBox, (triQ q.1.1 q.1.2 : ℝ) ^ (-(p : ℝ)) ≤
        ((∑ v ∈ ljWedgePairs, (1000000 + triQ v.1 v.2 ^ p - 1) /
          triQ v.1 v.2 ^ p : ℕ) : ℝ) / 1000000 := by
  have heq : ∑ q ∈ ljWedgeBox, (triQ q.1.1 q.1.2 : ℝ) ^ (-(p : ℝ)) =
      ∑ v ∈ ljWedgePairs, (triQ v.1 v.2 : ℝ) ^ (-(p : ℝ)) :=
    Finset.sum_bij (fun q _ ↦ q.1) (fun _ hq ↦ Finset.mem_subtype.mp hq)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_Icc.mp
        (Finset.mem_product.mp hv).1).1⟩, Finset.mem_subtype.mpr hv, rfl⟩) (fun _ _ ↦ rfl)
  rw [heq]
  have hterm : ∀ v ∈ ljWedgePairs,
      ((1000000 / triQ v.1 v.2 ^ p : ℕ) : ℝ) / 1000000 ≤ (triQ v.1 v.2 : ℝ) ^ (-(p : ℝ)) ∧
      (triQ v.1 v.2 : ℝ) ^ (-(p : ℝ)) ≤
        (((1000000 + triQ v.1 v.2 ^ p - 1) / triQ v.1 v.2 ^ p : ℕ) : ℝ) / 1000000 := by
    intro v hv; have hv1 : 1 ≤ v.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hv).1).1
    set D : ℕ := triQ v.1 v.2 ^ p
    have hDp : 0 < D := pow_pos (by dsimp [triQ]; nlinarith) p
    have hDR : (0 : ℝ) < D := by exact_mod_cast hDp
    rw [show (triQ v.1 v.2 : ℝ) ^ (-(p : ℝ)) = (D : ℝ)⁻¹ by
      simp only [D, Nat.cast_pow]; rw [← Real.rpow_natCast _ p, Real.rpow_neg (by positivity)]]
    refine ⟨(div_le_iff₀ (by norm_num)).mpr ((le_inv_mul_iff₀ hDR).mpr ?_),
      (le_div_iff₀ (by norm_num)).mpr ((inv_mul_le_iff₀ hDR).mpr ?_)⟩
    · rw [mul_comm]; exact_mod_cast Nat.div_mul_le_self 1000000 D
    · exact_mod_cast (by have := Nat.div_add_mod (1000000 + D - 1) D
                         have := Nat.mod_lt (1000000 + D - 1) hDp; omega :
        1000000 ≤ D * ((1000000 + D - 1) / D))
  refine ⟨?_, ?_⟩ <;> rw [Nat.cast_sum, Finset.sum_div]
  · exact Finset.sum_le_sum fun v hv ↦ (hterm v hv).1
  · exact Finset.sum_le_sum fun v hv ↦ (hterm v hv).2

private lemma lj_wedge_total_bounds (k lo hi : ℕ) (hk : 3 ≤ k)
    (hlo : lo ≤ ∑ v ∈ ljWedgePairs, 1000000 / triQ v.1 v.2 ^ k)
    (hhi : ∑ v ∈ ljWedgePairs, (1000000 + triQ v.1 v.2 ^ k - 1) / triQ v.1 v.2 ^ k ≤ hi) :
    6 * ((lo : ℝ) / 1000000) ≤
        ∑' q : {q : ℤ × ℤ // q ≠ 0},
          ((q.1.1 ^ 2 + q.1.1 * q.1.2 + q.1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) ∧
      ∑' q : {q : ℤ × ℤ // q ≠ 0},
          ((q.1.1 ^ 2 + q.1.1 * q.1.2 + q.1.2 ^ 2 : ℤ) : ℝ) ^ (-(k : ℝ)) ≤
        6 * ((hi : ℝ) / 1000000 + 1 / 1250) := by
  obtain ⟨hsum, h6⟩ := tsum_quadForm_eq_six_mul_wedge (k := k) (by omega)
  have hcore := lj_wedge_core_bounds k
  rw [h6, (hsum.sum_add_tsum_subtype_compl ljWedgeBox).symm]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by norm_num), mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
  · simpa only [add_zero] using add_le_add
      ((div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hlo) (by norm_num)).trans hcore.1)
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact add_le_add (hcore.2.trans (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hhi)
      (by norm_num))) (lj_wedge_tail_bound hk)

/-- Certified bounds `6.37 < ljTriangularSumA < 6.38` (Eq. 291: `a = 6.37588`). -/
theorem ljTriangularSumA_bounds :
    (6.37 : ℝ) < ljTriangularSumA ∧ ljTriangularSumA < (6.38 : ℝ) := by
  rw [ljTriangularSumA_eq_tsum, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num]
  have hb := lj_wedge_total_bounds 3 1062474 1062501 (by omega) (by decide) (by decide)
  exact ⟨lt_of_lt_of_le (by norm_num) hb.1, lt_of_le_of_lt hb.2 (by norm_num)⟩

/-- Certified bounds `6.00 < ljTriangularSumB < 6.02` (Eq. 291: `b = 6.00981`). -/
theorem ljTriangularSumB_bounds :
    (6.00 : ℝ) < ljTriangularSumB ∧ ljTriangularSumB < (6.02 : ℝ) := by
  rw [ljTriangularSumB_eq_tsum, show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num]
  have hb := lj_wedge_total_bounds 6 1001632 1001661 (by omega) (by decide) (by decide)
  exact ⟨lt_of_lt_of_le (by norm_num) hb.1, lt_of_le_of_lt hb.2 (by norm_num)⟩

/-- Paper Eq. (281) expression for 2D LJ bulk modulus (erroneous sign and prefactor). -/
noncomputable def ljBulkModulusEq281 (K R₀ a b : ℝ) : ℝ :=
  (24 * Real.sqrt 3 * K / R₀ ^ 8) * (a - 4 * b / R₀ ^ 6)

/-- Paper Eq. (282) expression for 2D LJ shear modulus (erroneous sign). -/
noncomputable def ljShearModulusEq282 (K R₀ a b : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * K / R₀ ^ 8) * (a - 5 * b / R₀ ^ 6)

/-- Repaired 2D LJ shear modulus `(4 √3 K / R₀⁸) (5 b / R₀⁶ - a)`. -/
noncomputable def ljShearModulusRepaired (K R₀ a b : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * K / R₀ ^ 8) * (5 * b / R₀ ^ 6 - a)

/-- Repaired 2D LJ virial/hydrostatic bulk modulus
`-V dP/dV = (4 √3 K / R₀⁸) (14 b / R₀⁶ - 4 a)`. -/
noncomputable def ljBulkModulusVirial (K R₀ a b : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * K / R₀ ^ 8) * (14 * b / R₀ ^ 6 - 4 * a)

/-- Repaired 2D LJ Lagrangian energy bulk modulus `(2 √3 K / R₀⁸) (26 b / R₀⁶ - 7 a)`. -/
noncomputable def ljBulkModulusEnergy (K R₀ a b : ℝ) : ℝ :=
  (2 * Real.sqrt 3 * K / R₀ ^ 8) * (26 * b / R₀ ^ 6 - 7 * a)

/-- Exact 2D LJ pressure `P = (4 √3 K / R₀⁸) (2 b / R₀⁶ - a)`. -/
noncomputable def ljTriangularPressure (K R₀ a b : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * K / R₀ ^ 8) * (2 * b / R₀ ^ 6 - a)

/-- Definitional expansion of `ljBulkModulusEq281`. -/
theorem ljBulkModulusEq281_def (K R₀ a b : ℝ) :
    ljBulkModulusEq281 K R₀ a b = (24 * Real.sqrt 3 * K / R₀ ^ 8) * (a - 4 * b / R₀ ^ 6) := by rfl

/-- Definitional expansion of `ljShearModulusEq282`. -/
theorem ljShearModulusEq282_def (K R₀ a b : ℝ) :
    ljShearModulusEq282 K R₀ a b = (4 * Real.sqrt 3 * K / R₀ ^ 8) * (a - 5 * b / R₀ ^ 6) := by rfl

/-- Definitional expansion of `ljShearModulusRepaired`. -/
theorem ljShearModulusRepaired_def (K R₀ a b : ℝ) : ljShearModulusRepaired K R₀ a b =
    (4 * Real.sqrt 3 * K / R₀ ^ 8) * (5 * b / R₀ ^ 6 - a) := by rfl

/-- Definitional expansion of `ljBulkModulusVirial`. -/
theorem ljBulkModulusVirial_def (K R₀ a b : ℝ) : ljBulkModulusVirial K R₀ a b =
    (4 * Real.sqrt 3 * K / R₀ ^ 8) * (14 * b / R₀ ^ 6 - 4 * a) := by rfl

/-- Definitional expansion of `ljBulkModulusEnergy`. -/
theorem ljBulkModulusEnergy_def (K R₀ a b : ℝ) : ljBulkModulusEnergy K R₀ a b =
    (2 * Real.sqrt 3 * K / R₀ ^ 8) * (26 * b / R₀ ^ 6 - 7 * a) := by rfl

/-- Definitional expansion of `ljTriangularPressure`. -/
theorem ljTriangularPressure_def (K R₀ a b : ℝ) : ljTriangularPressure K R₀ a b =
    (4 * Real.sqrt 3 * K / R₀ ^ 8) * (2 * b / R₀ ^ 6 - a) := by rfl

/-- Errata disproof for Eqs. (281)–(282): at zero-pressure equilibrium `2 * b = a * R₀⁶`,
both `ljBulkModulusEq281` and `ljShearModulusEq282` are strictly negative. -/
theorem errata_lj_moduli_eq281_282_negative_at_zero_pressure {K R₀ : ℝ}
    (hK : 0 < K) (hR₀ : 0 < R₀)
    (heq : 2 * ljTriangularSumB = ljTriangularSumA * R₀ ^ 6) :
    ljBulkModulusEq281 K R₀ ljTriangularSumA ljTriangularSumB < 0 ∧
      ljShearModulusEq282 K R₀ ljTriangularSumA ljTriangularSumB < 0 := by
  have ha : 0 < ljTriangularSumA := by linarith [ljTriangularSumA_bounds.1]
  have hR6 : R₀ ^ 6 ≠ 0 := (pow_pos hR₀ 6).ne'
  rw [ljBulkModulusEq281_def, ljShearModulusEq282_def,
    show 4 * ljTriangularSumB / R₀ ^ 6 = 2 * ljTriangularSumA by field_simp [hR6]; linarith,
    show 5 * ljTriangularSumB / R₀ ^ 6 = (5 / 2 : ℝ) * ljTriangularSumA by
      field_simp [hR6]; linarith]
  exact ⟨mul_neg_of_pos_of_neg (by positivity) (by linarith),
    mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩

/-- Non-vacuity witness showing the zero-pressure equilibrium condition `2 * b = a * R₀⁶` is
inhabited for `K > 0, R₀ > 0`. -/
theorem errata_lj_zero_pressure_exists :
    ∃ K R₀ : ℝ, 0 < K ∧ 0 < R₀ ∧ 2 * ljTriangularSumB = ljTriangularSumA * R₀ ^ 6 := by
  have ha : 0 < ljTriangularSumA := by linarith [ljTriangularSumA_bounds.1]
  have hb : 0 < ljTriangularSumB := by linarith [ljTriangularSumB_bounds.1]
  refine ⟨1 / 2, (2 * ljTriangularSumB / ljTriangularSumA) ^ (1 / 6 : ℝ), by norm_num,
    Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num; field_simp [ha.ne']

/-- Six-fold hexagonal angular moment identities for the unit neighbor vectors of the 2D
triangular lattice (`∑ u_y² = 3`, `∑ u_x u_y = 0`, `∑ u_x² u_y² = 3 / 4`). -/
theorem triangularNeighbors_shear_moments {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    let u : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun j ↦ (1 / R₀) • triangularNeighbors R₀ j
    ∑ j : Fin 6, u j 1 ^ 2 = 3 ∧
      ∑ j : Fin 6, u j 0 * u j 1 = 0 ∧
      ∑ j : Fin 6, u j 0 ^ 2 * u j 1 ^ 2 = 3 / 4 := by
  intro u; have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [u, Fin.sum_univ_six, PiLp.smul_apply, smul_eq_mul, triangularNeighbors_zero,
    triangularNeighbors_one, triangularNeighbors_two, triangularNeighbors_three,
    triangularNeighbors_four, triangularNeighbors_five, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by field_simp [hR₀]; rw [hsq3]; ring, by field_simp [hR₀]; ring,
    by field_simp [hR₀]; rw [hsq3]; ring⟩

private noncomputable def hexX (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) / 2
private noncomputable def hexY (p : ℤ × ℤ) : ℝ := (p.2 : ℝ) * Real.sqrt 3 / 2
private noncomputable def quadFormR (p : ℤ × ℤ) : ℝ := ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ)

private lemma quadFormR_pos {p : {p : ℤ × ℤ // p ≠ 0}} : 0 < quadFormR p.1 := by
  dsimp [quadFormR]; exact_mod_cast Int.lt_of_lt_of_le (by norm_num) (quadForm_pos_of_ne_zero p.2)

private lemma hexX_sq_add_hexY_sq (p : ℤ × ℤ) : hexX p ^ 2 + hexY p ^ 2 = quadFormR p := by
  dsimp [hexX, hexY, quadFormR]; push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private def hexReflEquiv : {p : ℤ × ℤ // p ≠ 0} ≃ {p : ℤ × ℤ // p ≠ 0} where
  toFun p := ⟨(p.1.1 + p.1.2, -p.1.2), fun h0 ↦ p.2 (by simp [Prod.ext_iff] at h0 ⊢; omega)⟩
  invFun p := ⟨(p.1.1 + p.1.2, -p.1.2), fun h0 ↦ p.2 (by simp [Prod.ext_iff] at h0 ⊢; omega)⟩
  left_inv _ := Subtype.ext (Prod.ext (by dsimp; ring) (by dsimp; ring))
  right_inv _ := Subtype.ext (Prod.ext (by dsimp; ring) (by dsimp; ring))

private def hexRot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)

private def hexRotEquiv : Equiv.Perm {p : ℤ × ℤ // p ≠ 0} where
  toFun p := ⟨hexRot p.1, fun h0 ↦ p.2 (by
    dsimp [hexRot] at h0; simp [Prod.ext_iff] at h0 ⊢; omega)⟩
  invFun p := ⟨(p.1.1 + p.1.2, -p.1.1), fun h0 ↦ p.2 (by simp [Prod.ext_iff] at h0 ⊢; omega)⟩
  left_inv _ := Subtype.ext (Prod.ext (by dsimp [hexRot]; ring) (by dsimp [hexRot]; ring))
  right_inv _ := Subtype.ext (Prod.ext (by dsimp [hexRot]; ring) (by dsimp [hexRot]; ring))

private lemma quadFormR_hexRot (p : ℤ × ℤ) : quadFormR (hexRot p) = quadFormR p := by
  dsimp [quadFormR, hexRot]; push_cast; ring

private lemma hexRot_six_moments (p : ℤ × ℤ) :
    (∑ k ∈ Finset.range 6, hexY ((hexRot^[k]) p) ^ 2 = 3 * quadFormR p) ∧
    (∑ k ∈ Finset.range 6, hexX ((hexRot^[k]) p) ^ 2 * hexY ((hexRot^[k]) p) ^ 2 =
      (3 / 4 : ℝ) * quadFormR p ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  dsimp [hexX, hexY, hexRot, quadFormR]; push_cast; refine ⟨by nlinarith [hsq3], ?_⟩
  calc _ = ((p.1 : ℝ) ^ 2 + p.1 * p.2 + p.2 ^ 2) ^ 2 * (Real.sqrt 3 ^ 2 / 4) := by ring
    _ = _ := by rw [hsq3]; ring

/-- Dimensionless sheared inverse-power lattice sum `∑_{q ≠ 0} ((x_q + γ y_q)² + y_q²)⁻ᵐ`. -/
noncomputable def ljShearSum (m : ℕ) (γ : ℝ) : ℝ :=
  ∑' p : {p : ℤ × ℤ // p ≠ 0},
    (((p.1.1 : ℝ) + (p.1.2 : ℝ) / 2 + γ * ((p.1.2 : ℝ) * Real.sqrt 3 / 2)) ^ 2 +
      ((p.1.2 : ℝ) * Real.sqrt 3 / 2) ^ 2) ^ (-(m : ℝ))

/-- Definitional expansion of `ljShearSum`. -/
theorem ljShearSum_def (m : ℕ) (γ : ℝ) :
    ljShearSum m γ = ∑' p : {p : ℤ × ℤ // p ≠ 0},
      (((p.1.1 : ℝ) + (p.1.2 : ℝ) / 2 + γ * ((p.1.2 : ℝ) * Real.sqrt 3 / 2)) ^ 2 +
        ((p.1.2 : ℝ) * Real.sqrt 3 / 2) ^ 2) ^ (-(m : ℝ)) := by rfl

/-- Area-normalized sheared 2D LJ potential energy density under shear
`(x, y) ↦ (x + γ y, y)`. -/
noncomputable def ljTriangularShearedEnergyDensity (R₀ K γ : ℝ) : ℝ :=
  (4 * K / (Real.sqrt 3 * R₀ ^ 2)) * (ljShearSum 6 γ / R₀ ^ 12 - ljShearSum 3 γ / R₀ ^ 6)

/-- Definitional expansion of `ljTriangularShearedEnergyDensity`. -/
theorem ljTriangularShearedEnergyDensity_def (R₀ K γ : ℝ) :
    ljTriangularShearedEnergyDensity R₀ K γ = (4 * K / (Real.sqrt 3 * R₀ ^ 2)) *
      (ljShearSum 6 γ / R₀ ^ 12 - ljShearSum 3 γ / R₀ ^ 6) := by rfl

private lemma q_pow_mul_rpow_neg {q : ℝ} (hq : 0 < q) (k m : ℕ) :
    q ^ k * q ^ (-(m : ℝ) - (k : ℕ)) = q ^ (-(m : ℝ)) := by
  rw [← Real.rpow_natCast q k, ← Real.rpow_add hq]; congr 1; ring

private lemma sFun_rpow_le (p : {p : ℤ × ℤ // p ≠ 0}) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (k m : ℕ) :
    ((hexX p.1 + γ * hexY p.1) ^ 2 + hexY p.1 ^ 2) ^ (-(m : ℝ) - (k : ℕ)) ≤
      (2 : ℝ) ^ (m + k) * quadFormR p.1 ^ (-(m : ℝ) - (k : ℕ)) := by
  have h1 : (1 / 2 : ℝ) * quadFormR p.1 ≤ (hexX p.1 + γ * hexY p.1) ^ 2 + hexY p.1 ^ 2 := by
    have hγ2 : 2 * γ ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
    rw [← hexX_sq_add_hexY_sq]
    linarith [add_nonneg (sq_nonneg (hexX p.1 + 2 * γ * hexY p.1))
      (mul_nonneg (by linarith : 0 ≤ 1 - 2 * γ ^ 2) (sq_nonneg (hexY p.1)))]
  refine (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) quadFormR_pos) h1
    (by linarith : -(m : ℝ) - (k : ℕ) ≤ 0)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) quadFormR_pos.le]; congr 1
  rw [show -(m : ℝ) - (k : ℕ) = -(((m + k : ℕ) : ℝ)) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]

private lemma hex_rot_tsum_avg (w : ℤ × ℤ → ℝ) (m k : ℕ) (c : ℝ)
    (hw : ∀ p : {p : ℤ × ℤ // p ≠ 0},
      ∑ j ∈ Finset.range 6, w ((hexRot^[j]) p.1) = c * quadFormR p.1 ^ k)
    (hf_sum : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      w p.1 * quadFormR p.1 ^ (-(m : ℝ) - (k : ℕ))) :
    ∑' p : {p : ℤ × ℤ // p ≠ 0}, w p.1 * quadFormR p.1 ^ (-(m : ℝ) - (k : ℕ)) =
      (c / 6) * ∑' p : {p : ℤ × ℤ // p ≠ 0}, quadFormR p.1 ^ (-(m : ℝ)) := by
  have hcoe (j : ℕ) (p : {p : ℤ × ℤ // p ≠ 0}) : ((hexRotEquiv ^ j) p).1 = (hexRot^[j]) p.1 :=
    Nat.rec rfl (fun _ ih ↦ by
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      exact congr_arg hexRot ih) j
  have hrot_q (j : ℕ) (p : ℤ × ℤ) : quadFormR ((hexRot^[j]) p) = quadFormR p :=
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', quadFormR_hexRot, ih]) j
  let f : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦ w p.1 * quadFormR p.1 ^ (-(m : ℝ) - (k : ℕ))
  have havg (p) :
      ∑ j ∈ Finset.range 6, f ((hexRotEquiv ^ j) p) = c * quadFormR p.1 ^ (-(m : ℝ)) := by
    rw [show ∑ j ∈ Finset.range 6, f ((hexRotEquiv ^ j) p) =
        (∑ j ∈ Finset.range 6, w ((hexRot^[j]) p.1)) * quadFormR p.1 ^ (-(m : ℝ) - (k : ℕ)) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; rw [hcoe j p, hrot_q j p.1]]
    rw [hw p, mul_assoc, q_pow_mul_rpow_neg quadFormR_pos k m]
  have hs6 : 6 * ∑' p, f p = ∑ j ∈ Finset.range 6, ∑' p, f ((hexRotEquiv ^ j) p) := by
    simp only [(hexRotEquiv ^ _).tsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum_j (j : ℕ) : Summable (fun p ↦ f ((hexRotEquiv ^ j) p)) :=
    hf_sum.comp_injective (hexRotEquiv ^ j).injective
  have htsum_eq : ∑ j ∈ Finset.range 6, ∑' p, f ((hexRotEquiv ^ j) p) =
      c * ∑' p : {p : ℤ × ℤ // p ≠ 0}, quadFormR p.1 ^ (-(m : ℝ)) := by
    rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_j j), tsum_congr havg, tsum_mul_left]
  dsimp [f] at hs6; linarith [hs6.trans htsum_eq]

private lemma ljShearSum_derivs (m : ℕ) (hm : 2 ≤ m) :
    let d1 : ℝ → ℝ := fun γ ↦ ∑' p : {p : ℤ × ℤ // p ≠ 0},
      (-2 * (m : ℝ)) * (hexX p.1 * hexY p.1 + γ * hexY p.1 ^ 2) *
        ((hexX p.1 + γ * hexY p.1) ^ 2 + hexY p.1 ^ 2) ^ (-(m : ℝ) - 1)
    (∀ γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (ljShearSum m) (d1 γ) γ) ∧
      d1 0 = 0 ∧
      HasDerivAt d1 (((m : ℝ) * ((m : ℝ) - 1) / 2) * ∑' p : {p : ℤ × ℤ // p ≠ 0},
        ((p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℝ) ^ (-(m : ℝ))) 0 := by
  intro d1
  let L (p : {p : ℤ × ℤ // p ≠ 0}) (γ : ℝ) : ℝ := hexX p.1 * hexY p.1 + γ * hexY p.1 ^ 2
  let S (p : {p : ℤ × ℤ // p ≠ 0}) (γ : ℝ) : ℝ := (hexX p.1 + γ * hexY p.1) ^ 2 + hexY p.1 ^ 2
  have hsum_q : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦ quadFormR p.1 ^ (-(m : ℝ)) :=
    summable_quadForm_rpow (by omega : 1 < m)
  have hs_pos (p : {p : ℤ × ℤ // p ≠ 0}) (γ : ℝ) : 0 < S p γ := by
    have hq : 0 < hexX p.1 ^ 2 + hexY p.1 ^ 2 := hexX_sq_add_hexY_sq p.1 ▸ quadFormR_pos
    by_cases hy : hexY p.1 = 0
    · simpa [S, hy] using hq
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hS_d (p : {p : ℤ × ℤ // p ≠ 0}) (γ : ℝ) : HasDerivAt (S p) (2 * L p γ) γ :=
    (((((hasDerivAt_id' γ).mul_const (hexY p.1)).const_add (hexX p.1)).pow 2).add_const
      (hexY p.1 ^ 2)).congr_deriv (by dsimp [L]; norm_num; ring)
  have hL_d (p) (γ : ℝ) : HasDerivAt (L p) (hexY p.1 ^ 2) γ :=
    (((hasDerivAt_id' γ).mul_const (hexY p.1 ^ 2)).const_add
      (hexX p.1 * hexY p.1)).congr_deriv (by simp)
  have hterm2 (p) (γ : ℝ) :
      HasDerivAt (fun t ↦ (-2 * (m : ℝ)) * L p t * S p t ^ (-(m : ℝ) - 1))
        ((-2 * (m : ℝ)) * hexY p.1 ^ 2 * S p γ ^ (-(m : ℝ) - 1) +
          4 * (m : ℝ) * ((m : ℝ) + 1) * L p γ ^ 2 * S p γ ^ (-(m : ℝ) - 2)) γ :=
    (((hL_d p γ).const_mul (-2 * (m : ℝ))).mul
      ((hS_d p γ).rpow_const (p := -(m : ℝ) - 1) (Or.inl (hs_pos p γ).ne'))).congr_deriv
      (by rw [show -(m : ℝ) - 1 - 1 = -(m : ℝ) - 2 by ring]; ring)
  have hxy_bd (p : {p : ℤ × ℤ // p ≠ 0}) :
      |hexX p.1 * hexY p.1| ≤ quadFormR p.1 ∧ hexY p.1 ^ 2 ≤ quadFormR p.1 := by
    rw [← hexX_sq_add_hexY_sq]
    exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (hexX p.1 + hexY p.1)],
      by nlinarith [sq_nonneg (hexX p.1 - hexY p.1)]⟩, le_add_of_nonneg_left (sq_nonneg _)⟩
  have hlin_bd (p) {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      |L p γ| ≤ (3 / 2 : ℝ) * quadFormR p.1 := by
    have hγa : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
    have htri := (abs_add_le (hexX p.1 * hexY p.1) (γ * hexY p.1 ^ 2)).trans_eq
      (congrArg _ (by rw [abs_mul, abs_of_nonneg (sq_nonneg (hexY p.1))]))
    nlinarith [(hxy_bd p).1, (hxy_bd p).2, sq_nonneg (hexY p.1)]
  have hpow_bd (p) {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
      (k : ℕ) {w c : ℝ} (hc : 0 ≤ c) (hw : |w| ≤ c * quadFormR p.1 ^ k) :
      ‖w * S p γ ^ (-(m : ℝ) - (k : ℕ))‖ ≤
        c * (2 : ℝ) ^ (m + k) * quadFormR p.1 ^ (-(m : ℝ)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hs_pos p γ) _)]
    refine (mul_le_mul hw (sFun_rpow_le p hγ k m) (Real.rpow_nonneg (hs_pos p γ).le _)
      (mul_nonneg hc (pow_nonneg quadFormR_pos.le _))).trans_eq ?_
    rw [mul_mul_mul_comm, q_pow_mul_rpow_neg quadFormR_pos k m]
  let C1 : ℝ := 3 * (m : ℝ) * (2 : ℝ) ^ (m + 1)
  have hbd1 (p) (γ : ℝ) (hγ : γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      ‖(-2 * (m : ℝ)) * L p γ * S p γ ^ (-(m : ℝ) - 1)‖ ≤
        C1 * quadFormR p.1 ^ (-(m : ℝ)) := by
    have hw : |(-2 * (m : ℝ)) * L p γ| ≤ (3 * (m : ℝ)) * quadFormR p.1 ^ 1 := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, Nat.abs_cast, pow_one]
      exact (mul_le_mul_of_nonneg_left (hlin_bd p hγ) (by positivity)).trans_eq (by ring)
    simpa [C1, mul_assoc] using hpow_bd p hγ 1 (by positivity) hw
  let C2 : ℝ := 2 * (m : ℝ) * (2 : ℝ) ^ (m + 1) + 9 * (m : ℝ) * ((m : ℝ) + 1) * (2 : ℝ) ^ (m + 2)
  have hbd2 (p) (γ : ℝ) (hγ : γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      ‖(-2 * (m : ℝ)) * hexY p.1 ^ 2 * S p γ ^ (-(m : ℝ) - 1) +
        4 * (m : ℝ) * ((m : ℝ) + 1) * L p γ ^ 2 * S p γ ^ (-(m : ℝ) - 2)‖ ≤
        C2 * quadFormR p.1 ^ (-(m : ℝ)) := by
    have hwA : |(-2 * (m : ℝ)) * hexY p.1 ^ 2| ≤ (2 * (m : ℝ)) * quadFormR p.1 ^ 1 := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, Nat.abs_cast, abs_of_nonneg (sq_nonneg _), pow_one]
      exact mul_le_mul_of_nonneg_left (hxy_bd p).2 (by positivity)
    have hwB : |4 * (m : ℝ) * ((m : ℝ) + 1) * L p γ ^ 2| ≤
        (9 * (m : ℝ) * ((m : ℝ) + 1)) * quadFormR p.1 ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (m : ℝ) * ((m : ℝ) + 1)),
        abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hsq : |L p γ| ^ 2 ≤ (9 / 4 : ℝ) * quadFormR p.1 ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hlin_bd p hγ) 2).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    have hA := hpow_bd p hγ 1 (by positivity) hwA; have hB := hpow_bd p hγ 2 (by positivity) hwB
    simp only [Nat.cast_one, Nat.cast_ofNat] at hA hB
    exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by dsimp [C2]; ring))
  have hd_Ioo : ∀ γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (ljShearSum m) (d1 γ) γ :=
    fun γ hγ ↦ (show ljShearSum m = fun t ↦ ∑' p : {p : ℤ × ℤ // p ≠ 0}, S p t ^ (-(m : ℝ)) from
      rfl) ▸ hasDerivAt_tsum_of_isPreconnected (hsum_q.mul_left C1) isOpen_Ioo isPreconnected_Ioo
        (fun p t _ ↦ ((hS_d p t).rpow_const (p := -(m : ℝ))
          (Or.inl (hs_pos p t).ne')).congr_deriv (by ring)) hbd1
        (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2))
        (hsum_q.congr fun p ↦ by simp [S, hexX_sq_add_hexY_sq]) hγ
  have hd1_zero : d1 0 = 0 := by
    have heq : d1 0 = -d1 0 := by
      dsimp [d1]; conv_lhs => rw [← hexReflEquiv.tsum_eq]
      rw [← tsum_neg]; refine tsum_congr fun p ↦ ?_
      rw [show hexX (hexReflEquiv p).1 = hexX p.1 by dsimp [hexReflEquiv, hexX]; push_cast; ring,
        show hexY (hexReflEquiv p).1 = -hexY p.1 by dsimp [hexReflEquiv, hexY]; push_cast; ring]
      simp only [zero_mul, add_zero, neg_sq]; ring
    linarith
  have hd2_at_zero : HasDerivAt d1 (∑' p : {p : ℤ × ℤ // p ≠ 0},
      ((-2 * (m : ℝ)) * hexY p.1 ^ 2 * quadFormR p.1 ^ (-(m : ℝ) - 1) +
        4 * (m : ℝ) * ((m : ℝ) + 1) * (hexX p.1 * hexY p.1) ^ 2 *
          quadFormR p.1 ^ (-(m : ℝ) - 2))) 0 :=
    (hasDerivAt_tsum_of_isPreconnected (hsum_q.mul_left C2) isOpen_Ioo isPreconnected_Ioo
      (fun p t _ ↦ hterm2 p t) hbd2 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2))
      (Summable.of_norm_bounded (hsum_q.mul_left C1) fun p ↦ hbd1 p 0 ⟨by norm_num, by norm_num⟩)
      (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2))).congr_deriv
      (tsum_congr fun p ↦ by simp [S, L, hexX_sq_add_hexY_sq])
  refine ⟨hd_Ioo, hd1_zero, hd2_at_zero.congr_deriv ?_⟩
  let f1 : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦ hexY p.1 ^ 2 * quadFormR p.1 ^ (-(m : ℝ) - 1)
  let f2 : {p : ℤ × ℤ // p ≠ 0} → ℝ :=
    fun p ↦ hexX p.1 ^ 2 * hexY p.1 ^ 2 * quadFormR p.1 ^ (-(m : ℝ) - 2)
  have hf1_sum : Summable f1 := Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg quadFormR_pos.le _))
    (fun p ↦ (mul_le_mul_of_nonneg_right (hxy_bd p).2
      (Real.rpow_nonneg quadFormR_pos.le _)).trans_eq
      (by simpa using q_pow_mul_rpow_neg quadFormR_pos 1 m)) hsum_q
  have hxy2 (p : {p : ℤ × ℤ // p ≠ 0}) : hexX p.1 ^ 2 * hexY p.1 ^ 2 ≤ quadFormR p.1 ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxy_bd p).1 2
  have hf2_sum : Summable f2 := Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg quadFormR_pos.le _))
    (fun p ↦ (mul_le_mul_of_nonneg_right (hxy2 p)
      (Real.rpow_nonneg quadFormR_pos.le _)).trans_eq
      (by simpa using q_pow_mul_rpow_neg quadFormR_pos 2 m)) hsum_q
  have hf1_eq := hex_rot_tsum_avg (fun p ↦ hexY p ^ 2) m 1 3
    (fun p ↦ by rw [pow_one]; exact (hexRot_six_moments p.1).1) (by simpa [f1] using hf1_sum)
  rw [Nat.cast_one] at hf1_eq
  have hf2_eq := hex_rot_tsum_avg (fun p ↦ hexX p ^ 2 * hexY p ^ 2) m 2 (3 / 4)
    (fun p ↦ (hexRot_six_moments p.1).2) (by simpa [f2] using hf2_sum)
  rw [tsum_congr fun p ↦ (show (-2 * (m : ℝ)) * hexY p.1 ^ 2 * quadFormR p.1 ^ (-(m : ℝ) - 1) +
        4 * (m : ℝ) * ((m : ℝ) + 1) * (hexX p.1 * hexY p.1) ^ 2 *
          quadFormR p.1 ^ (-(m : ℝ) - 2) =
        (-2 * (m : ℝ)) * f1 p + 4 * (m : ℝ) * ((m : ℝ) + 1) * f2 p by dsimp [f1, f2]; ring),
    (hf1_sum.mul_left _).tsum_add (hf2_sum.mul_left _), tsum_mul_left, tsum_mul_left]
  dsimp [f1, f2] at hf1_eq hf2_eq ⊢; rw [hf1_eq, hf2_eq]; dsimp [quadFormR]; ring

/-- Repaired 2D LJ shear modulus via the second derivative of `ljTriangularShearedEnergyDensity`
at zero shear: `G = d²(E/V)/dγ²|_0 = (4 √3 K / R₀⁸) (5 b / R₀⁶ - a)`. -/
theorem lj_shear_modulus_repaired {R₀ K : ℝ} (hR₀ : 0 < R₀) :
    HasDerivAt (ljTriangularShearedEnergyDensity R₀ K) 0 0 ∧
      HasDerivAt (deriv (ljTriangularShearedEnergyDensity R₀ K))
        (ljShearModulusRepaired K R₀ ljTriangularSumA ljTriangularSumB) 0 := by
  obtain ⟨h6_d, h6_0, h6_d2⟩ := ljShearSum_derivs 6 (by omega)
  obtain ⟨h3_d, h3_0, h3_d2⟩ := ljShearSum_derivs 3 (by omega)
  simp only [Nat.cast_ofNat] at h6_d h6_0 h6_d2 h3_d h3_0 h3_d2
  set c : ℝ := 4 * K / (Real.sqrt 3 * R₀ ^ 2)
  let f' : ℝ → ℝ := fun γ ↦ c *
    ((∑' p : {p : ℤ × ℤ // p ≠ 0}, (-2 * 6 * (hexX p.1 * hexY p.1 + γ * hexY p.1 ^ 2) *
        ((hexX p.1 + γ * hexY p.1) ^ 2 + hexY p.1 ^ 2) ^ (-6 - 1 : ℝ))) / R₀ ^ 12 -
      (∑' p : {p : ℤ × ℤ // p ≠ 0}, (-2 * 3 * (hexX p.1 * hexY p.1 + γ * hexY p.1 ^ 2) *
        ((hexX p.1 + γ * hexY p.1) ^ 2 + hexY p.1 ^ 2) ^ (-3 - 1 : ℝ))) / R₀ ^ 6)
  have hd_all (γ : ℝ) (hγ : γ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt (ljTriangularShearedEnergyDensity R₀ K) (f' γ) γ :=
    (funext (ljTriangularShearedEnergyDensity_def R₀ K)) ▸
      (((h6_d γ hγ).div_const (R₀ ^ 12)).sub ((h3_d γ hγ).div_const (R₀ ^ 6))).const_mul c
  have hd2_eq : deriv (ljTriangularShearedEnergyDensity R₀ K) =ᶠ[𝓝 0] f' :=
    Filter.Eventually.mono
      (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2)))
      fun γ hγ ↦ (hd_all γ hγ).deriv
  refine ⟨(hd_all 0 (by norm_num)).congr_deriv (by dsimp [f']; rw [h6_0, h3_0]; ring),
    ((((h6_d2.div_const (R₀ ^ 12)).sub (h3_d2.div_const (R₀ ^ 6))).const_mul
      c).congr_of_eventuallyEq hd2_eq).congr_deriv ?_⟩
  rw [← ljTriangularSumB_eq_tsum, ← ljTriangularSumA_eq_tsum, ljShearModulusRepaired_def]
  dsimp [c]; have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp [hs3, hR₀.ne']; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Repaired 2D LJ hydrostatic/virial bulk modulus `-V dP/dV = -(R₀ / 2) dP/dR₀`. -/
theorem lj_bulk_modulus_virial {K R₀ a b : ℝ} (hR₀ : 0 < R₀) :
    let u : ℝ → ℝ := fun r ↦ 2 * K * (b / r ^ 12 - a / r ^ 6)
    HasDerivAt u (-(Real.sqrt 3 * R₀) * ljTriangularPressure K R₀ a b) R₀ ∧
      HasDerivAt (fun r ↦ ljTriangularPressure K r a b)
        (-(2 / R₀) * ljBulkModulusVirial K R₀ a b) R₀ := by
  intro u
  have hpow_inv (n : ℕ) (c : ℝ) :
      HasDerivAt (fun r : ℝ ↦ c / r ^ n) (-(n : ℝ) * c / R₀ ^ (n + 1)) R₀ := by
    rw [show (fun r : ℝ ↦ c / r ^ n) = fun r ↦ c * (1 / r) ^ n from
      funext fun r ↦ by rw [one_div, inv_pow, div_eq_mul_inv]]
    exact ((hasDerivAt_const_div_pow hR₀.ne' n).const_mul c).congr_deriv (by simp; ring)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  refine ⟨(((hpow_inv 12 b).sub (hpow_inv 6 a)).const_mul (2 * K)).congr_deriv ?_, ?_⟩
  · rw [ljTriangularPressure_def]; field_simp [hs3, hR₀.ne']
    rw [Real.sq_sqrt (by norm_num)]; ring
  · rw [show (fun r ↦ ljTriangularPressure K r a b) =
        fun r ↦ (4 * Real.sqrt 3 * K) * (2 * b / r ^ 14 - a / r ^ 8) from
      funext fun r ↦ by rw [ljTriangularPressure_def]; ring]
    refine (((hpow_inv 14 (2 * b)).sub (hpow_inv 8 a)).const_mul
      (4 * Real.sqrt 3 * K)).congr_deriv ?_
    rw [ljBulkModulusVirial_def]; field_simp [hR₀.ne']; ring

/-- Repaired 2D LJ Lagrangian energy bulk modulus `(4 v₀)⁻¹ d²u((1 + ε) R₀)/dε²|_0`. -/
theorem lj_bulk_modulus_energy {K R₀ a b : ℝ} (hR₀ : 0 < R₀) :
    let uStrained : ℝ → ℝ := fun ε ↦ 2 * K * (b / ((1 + ε) * R₀) ^ 12 - a / ((1 + ε) * R₀) ^ 6)
    HasDerivAt (deriv uStrained) (2 * Real.sqrt 3 * R₀ ^ 2 * ljBulkModulusEnergy K R₀ a b) 0 := by
  intro uStrained
  have hinv_lin (n : ℕ) {t : ℝ} (ht : 1 + t ≠ 0) : HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ n)⁻¹)
      (-(n : ℝ) * (1 + t) ^ (n - 1) / ((1 + t) ^ n) ^ 2) t :=
    ((((hasDerivAt_id t).const_add 1).pow n).inv (pow_ne_zero n ht)).congr_deriv (by simp)
  have hd_on (ε : ℝ) (hε : ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt uStrained (2 * K * (-12 * b / ((1 + ε) ^ 13 * R₀ ^ 12) +
        6 * a / ((1 + ε) ^ 7 * R₀ ^ 6))) ε := by
    have h1ε : 1 + ε ≠ 0 := by linarith [hε.1]
    rw [show uStrained = fun t ↦ 2 * K * ((b / R₀ ^ 12) * ((1 + t) ^ 12)⁻¹ -
        (a / R₀ ^ 6) * ((1 + t) ^ 6)⁻¹) from
      funext fun t ↦ by dsimp [uStrained]; simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring]
    refine ((((hinv_lin 12 h1ε).const_mul (b / R₀ ^ 12)).sub
      ((hinv_lin 6 h1ε).const_mul (a / R₀ ^ 6))).const_mul (2 * K)).congr_deriv ?_
    field_simp [h1ε, hR₀.ne']; ring
  have hd2 := (((hinv_lin 13 (t := 0) (by norm_num)).const_mul (-12 * b / R₀ ^ 12)).add
    ((hinv_lin 7 (t := 0) (by norm_num)).const_mul (6 * a / R₀ ^ 6))).const_mul (2 * K)
  refine (hd2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.mono
    (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2))) fun ε hε ↦ by
      rw [(hd_on ε hε).deriv]; simp only [Pi.add_apply, div_eq_mul_inv, mul_inv]; ring)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [ljBulkModulusEnergy_def]; simp only [add_zero, one_pow, div_one]
  field_simp [hs3, hR₀.ne']; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Exact 2D Cauchy relation at zero-pressure equilibrium `2 * b = a * R₀⁶`: `P = 0`,
`B_virial = B_energy = 12 √3 K a / R₀⁸`, `G = 6 √3 K a / R₀⁸`, `B = 2 * G`, and `ν = 1 / 3`. -/
theorem lj_zero_pressure_cauchy_relation {K R₀ a b : ℝ} (hK : K ≠ 0) (hR₀ : 0 < R₀) (ha : a ≠ 0)
    (heq : 2 * b = a * R₀ ^ 6) :
    let Bv := ljBulkModulusVirial K R₀ a b
    let Be := ljBulkModulusEnergy K R₀ a b
    let G := ljShearModulusRepaired K R₀ a b
    ljTriangularPressure K R₀ a b = 0 ∧
      Bv = 12 * Real.sqrt 3 * K * a / R₀ ^ 8 ∧
      Be = 12 * Real.sqrt 3 * K * a / R₀ ^ 8 ∧
      G = 6 * Real.sqrt 3 * K * a / R₀ ^ 8 ∧
      Bv = 2 * G ∧ Be = 2 * G ∧ planarPoissonsRatio Bv G = 1 / 3 := by
  intro Bv Be G; have hb : b = a * R₀ ^ 6 / 2 := by linarith
  have hBv : Bv = 12 * Real.sqrt 3 * K * a / R₀ ^ 8 := by
    dsimp [Bv]; rw [ljBulkModulusVirial_def, hb]; field_simp [hR₀.ne']; ring
  have hBe : Be = 12 * Real.sqrt 3 * K * a / R₀ ^ 8 := by
    dsimp [Be]; rw [ljBulkModulusEnergy_def, hb]; field_simp [hR₀.ne']; ring
  have hG : G = 6 * Real.sqrt 3 * K * a / R₀ ^ 8 := by
    dsimp [G]; rw [ljShearModulusRepaired_def, hb]; field_simp [hR₀.ne']; ring
  refine ⟨by rw [ljTriangularPressure_def, hb]; field_simp [hR₀.ne']; ring, hBv, hBe, hG,
    by rw [hBv, hG]; ring, by rw [hBe, hG]; ring, ?_⟩
  rw [planarPoissonsRatio_def, hBv, hG]
  field_simp [hK, ha, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', hR₀.ne']; ring

end Papers.arxiv_2312_09555

end
