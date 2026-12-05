module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform Mesh, Triple-Average Conservative Splitting, and Exponential Polynomial Spaces

Uniform grid geometry, conservative triple-sliding-average splitting of third-order dispersive
derivatives, scaling and local bound properties of `tripleAvg`, and exponential polynomial
approximation spaces `gamma5` and `gamma7` for the fifth-order WENO-E scheme (`arXiv:2309.09926`).

## Main declarations

- Mesh & splitting: `Papers.arxiv_2309_09926.gridNode`,
  `Papers.arxiv_2309_09926.gridInterface`, `Papers.arxiv_2309_09926.gridCell`,
  `Papers.arxiv_2309_09926.gridInterface_eq_midpoint`, `Papers.arxiv_2309_09926.tripleAvg`,
  `Papers.arxiv_2309_09926.secondCentralDiff`,
  `Papers.arxiv_2309_09926.contDiff_tripleAvg`,
  `Papers.arxiv_2309_09926.iteratedDeriv_three_tripleAvg`,
  `Papers.arxiv_2309_09926.iteratedDeriv_three_tripleAvg_eq_secondCentralDiff`,
  `Papers.arxiv_2309_09926.iteratedDeriv_three_tripleAvg_node`,
  `Papers.arxiv_2309_09926.tripleAvg_const`, `Papers.arxiv_2309_09926.tripleAvg_add`,
  `Papers.arxiv_2309_09926.tripleAvg_smul`, `Papers.arxiv_2309_09926.tripleAvg_sub`,
  `Papers.arxiv_2309_09926.tripleAvg_sum`, `Papers.arxiv_2309_09926.tripleAvg_neg_step`,
  `Papers.arxiv_2309_09926.abs_tripleAvg_le_of_le`, `Papers.arxiv_2309_09926.tripleAvg_scale`,
  `Papers.arxiv_2309_09926.tripleAvg_pow`, `Papers.arxiv_2309_09926.secondCentralDiff_const`,
  `Papers.arxiv_2309_09926.secondCentralDiff_add`,
  `Papers.arxiv_2309_09926.secondCentralDiff_smul`,
  `Papers.arxiv_2309_09926.secondCentralDiff_sub`.
- Exponential spaces: `Papers.arxiv_2309_09926.expPoly`,
  `Papers.arxiv_2309_09926.expBasis5`, `Papers.arxiv_2309_09926.expBasis7`,
  `Papers.arxiv_2309_09926.continuous_expBasis5`,
  `Papers.arxiv_2309_09926.continuous_expBasis7`,
  `Papers.arxiv_2309_09926.cexpBasis5`, `Papers.arxiv_2309_09926.cexpBasis7`,
  `Papers.arxiv_2309_09926.gamma5`, `Papers.arxiv_2309_09926.gamma7`,
  `Papers.arxiv_2309_09926.one_mem_gamma5`, `Papers.arxiv_2309_09926.one_mem_gamma7`,
  `Papers.arxiv_2309_09926.gamma5_le_gamma7`, `Papers.arxiv_2309_09926.shift_mem_gamma5`,
  `Papers.arxiv_2309_09926.shift_mem_gamma7`, `Papers.arxiv_2309_09926.neg_comp_mem_gamma5`,
  `Papers.arxiv_2309_09926.neg_comp_mem_gamma7`.

## Source correspondence

`Dispersive_LR.tex`:
`\label{eqn:2}` (lines 163–171), `\label{eqn:(3)}`/`\label{eqn:3int}`/line 191/`\label{eqn:(6)}`–
`\label{eqn:(8)}` (lines 179–210), `\label{eqn:phi}`/`\label{eqn:det}`/`\label{S}`/`\label{Sm}`
(lines 222–252).

## Formalization Notes

None (see `TripleIntegralsHaar.lean` for Erratum 1 on Haar non-singularity).
-/

public section

namespace Papers.arxiv_2309_09926

open Set

/-! ### 1. Uniform Mesh and Conservative Triple-Average Splitting -/

section MeshAndSplitting

/-- Uniform grid node $x_i = x_0 + i\,\Delta x$ indexed by `i : ℤ`. -/
def gridNode (x₀ Δx : ℝ) (i : ℤ) : ℝ := x₀ + (i : ℝ) * Δx

/-- Uniform cell interface $x_{i + 1/2} = x_0 + (i + 1/2)\,\Delta x$ indexed by `i : ℤ`. -/
noncomputable def gridInterface (x₀ Δx : ℝ) (i : ℤ) : ℝ := x₀ + ((i : ℝ) + 1 / 2) * Δx

/-- Closed cell interval $I_i = [x_{i - 1/2}, x_{i + 1/2}]$ around `gridNode x₀ Δx i`. -/
noncomputable def gridCell (x₀ Δx : ℝ) (i : ℤ) : Set ℝ :=
  Set.Icc (gridInterface x₀ Δx (i - 1)) (gridInterface x₀ Δx i)

theorem gridNode_def (x₀ Δx : ℝ) (i : ℤ) : gridNode x₀ Δx i = x₀ + (i : ℝ) * Δx := by rfl

theorem gridInterface_def (x₀ Δx : ℝ) (i : ℤ) :
    gridInterface x₀ Δx i = x₀ + ((i : ℝ) + 1 / 2) * Δx := by rfl

theorem gridCell_def (x₀ Δx : ℝ) (i : ℤ) :
    gridCell x₀ Δx i = Set.Icc (gridInterface x₀ Δx (i - 1)) (gridInterface x₀ Δx i) := by rfl

@[simp, grind =] theorem gridNode_zero (x₀ Δx : ℝ) : gridNode x₀ Δx 0 = x₀ := by
  simp [gridNode_def]

@[simp, grind =] theorem gridInterface_sub_pred (x₀ Δx : ℝ) (i : ℤ) :
    gridInterface x₀ Δx i - gridInterface x₀ Δx (i - 1) = Δx := by
  rw [gridInterface_def, gridInterface_def, Int.cast_sub, Int.cast_one]; ring

@[simp, grind =] theorem mem_gridCell (x₀ Δx : ℝ) (i : ℤ) (x : ℝ) :
    x ∈ gridCell x₀ Δx i ↔ gridInterface x₀ Δx (i - 1) ≤ x ∧ x ≤ gridInterface x₀ Δx i := by
  rw [gridCell_def]; rfl

/-- Every cell interface `gridInterface x₀ Δx i` is the midpoint of `gridNode x₀ Δx i` and
`gridNode x₀ Δx (i + 1)`. -/
theorem gridInterface_eq_midpoint (x₀ Δx : ℝ) (i : ℤ) :
    gridInterface x₀ Δx i = (gridNode x₀ Δx i + gridNode x₀ Δx (i + 1)) / 2 := by
  rw [gridInterface_def, gridNode_def, gridNode_def, Int.cast_add, Int.cast_one]; ring

private noncomputable def symmInt (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (x - δ)..(x + δ), f t

private lemma hasDerivAt_comp_shift {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u) (c x : ℝ) :
    HasDerivAt (fun z ↦ f (z + c)) (f' (x + c)) x :=
  ((hf (x + c)).comp x ((hasDerivAt_id x).add_const c)).congr_deriv (mul_one _)

private lemma hasDerivAt_symmInt {f : ℝ → ℝ} (hf : Continuous f) (δ x : ℝ) :
    HasDerivAt (symmInt δ f) (f (x + δ) - f (x - δ)) x := by
  have heq : symmInt δ f = fun y ↦ (∫ t in 0..(y + δ), f t) - ∫ t in 0..(y - δ), f t := by
    ext y; exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 (y + δ)) (hf.intervalIntegrable 0 (y - δ))).symm
  have hright : ∀ u, HasDerivAt (fun t ↦ ∫ s in 0..t, f s) (f u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  rw [heq]; exact (hasDerivAt_comp_shift hright δ x).sub (hasDerivAt_comp_shift hright (-δ) x)

private lemma continuous_symmInt {f : ℝ → ℝ} (hf : Continuous f) (δ : ℝ) :
    Continuous (symmInt δ f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_symmInt hf δ x).continuousAt

private lemma contDiff_symmInt {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (δ : ℝ) :
    ContDiff ℝ (n + 1 : ℕ) (symmInt δ f) := by
  have hcont : Continuous f := hf.continuous
  have hdiff : Differentiable ℝ (symmInt δ f) :=
    fun x ↦ (hasDerivAt_symmInt hcont δ x).differentiableAt
  have hderiv_eq : deriv (symmInt δ f) = fun x ↦ f (x + δ) - f (x - δ) :=
    funext fun x ↦ (hasDerivAt_symmInt hcont δ x).deriv
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩; rw [hderiv_eq]
  exact (hf.comp (contDiff_id.add contDiff_const)).sub (hf.comp (contDiff_id.sub contDiff_const))

private lemma symmInt_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (δ x : ℝ) :
    symmInt δ (fun t ↦ f t + g t) x = symmInt δ f x + symmInt δ g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma symmInt_smul (c δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmInt δ (fun t ↦ c * f t) x = c * symmInt δ f x :=
  intervalIntegral.integral_const_mul c f

private lemma symmInt_neg_step (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmInt (-δ) f x = -symmInt δ f x := by
  simp only [symmInt, sub_neg_eq_add, show x + -δ = x - δ by ring]
  exact intervalIntegral.integral_symm _ _

private lemma symmInt_scale (Δx δ : ℝ) (f : ℝ → ℝ) (x₀ y : ℝ) :
    symmInt (δ * Δx) f (x₀ + y * Δx) =
      Δx * symmInt δ (fun u ↦ f (x₀ + u * Δx)) y := by
  simp only [symmInt]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul (f := f) (a := y - δ) (b := y + δ)
    Δx x₀
  rw [smul_eq_mul, show x₀ + Δx * (y - δ) = x₀ + y * Δx - δ * Δx by ring,
    show x₀ + Δx * (y + δ) = x₀ + y * Δx + δ * Δx by ring,
    show (fun u ↦ f (x₀ + Δx * u)) = fun u ↦ f (x₀ + u * Δx) by ext u; ring_nf] at hcomp
  exact hcomp.symm

/-- Conservative triple sliding average operator defining `g(u)` implicitly from `h`. -/
noncomputable def tripleAvg (Δx : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Δx ^ 3)⁻¹ *
    ∫ η in (x - Δx / 2)..(x + Δx / 2),
      ∫ ζ in (η - Δx / 2)..(η + Δx / 2), ∫ θ in (ζ - Δx / 2)..(ζ + Δx / 2), h θ

theorem tripleAvg_def (Δx : ℝ) (h : ℝ → ℝ) :
    tripleAvg Δx h = fun x ↦ (Δx ^ 3)⁻¹ *
      ∫ η in (x - Δx / 2)..(x + Δx / 2),
        ∫ ζ in (η - Δx / 2)..(η + Δx / 2), ∫ θ in (ζ - Δx / 2)..(ζ + Δx / 2), h θ := by rfl

private lemma tripleAvg_eq_symmInt (Δx : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    tripleAvg Δx h x = (Δx ^ 3)⁻¹ *
      symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) h)) x := rfl

/-- Second-order central difference operator $G(x) = h(x + \Delta x) - 2h(x) + h(x - \Delta x)$. -/
def secondCentralDiff (Δx : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := h (x + Δx) - 2 * h x + h (x - Δx)

theorem secondCentralDiff_def (Δx : ℝ) (h : ℝ → ℝ) :
    secondCentralDiff Δx h = fun x ↦ h (x + Δx) - 2 * h x + h (x - Δx) := by rfl

@[simp, grind =] theorem secondCentralDiff_apply (Δx : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    secondCentralDiff Δx h x = h (x + Δx) - 2 * h x + h (x - Δx) := by rfl

@[simp, grind =] theorem tripleAvg_zero (Δx x : ℝ) : tripleAvg Δx (fun _ ↦ 0) x = 0 := by
  simp [tripleAvg_def]

@[simp] theorem tripleAvg_const {Δx : ℝ} (hΔx : Δx ≠ 0) (c x : ℝ) :
    tripleAvg Δx (fun _ ↦ c) x = c := by
  rw [tripleAvg_def]
  simp only [intervalIntegral.integral_const, add_sub_sub_cancel, smul_eq_mul,
    show Δx / 2 + Δx / 2 = Δx by ring]
  field_simp [pow_ne_zero 3 hΔx]

theorem tripleAvg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Δx x : ℝ) :
    tripleAvg Δx (fun t ↦ f t + g t) x = tripleAvg Δx f x + tripleAvg Δx g x := by
  simp only [tripleAvg_eq_symmInt]
  have h1 : symmInt (Δx / 2) (fun t ↦ f t + g t) =
      fun ζ ↦ symmInt (Δx / 2) f ζ + symmInt (Δx / 2) g ζ :=
    funext fun ζ ↦ symmInt_add hf hg (Δx / 2) ζ
  have h2 : symmInt (Δx / 2) (symmInt (Δx / 2) (fun t ↦ f t + g t)) =
      fun η ↦ symmInt (Δx / 2) (symmInt (Δx / 2) f) η +
        symmInt (Δx / 2) (symmInt (Δx / 2) g) η := by
    rw [h1]; exact funext fun η ↦
      symmInt_add (continuous_symmInt hf _) (continuous_symmInt hg _) (Δx / 2) η
  rw [h2, symmInt_add (continuous_symmInt (continuous_symmInt hf _) _)
    (continuous_symmInt (continuous_symmInt hg _) _)]; ring

theorem tripleAvg_smul (c Δx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    tripleAvg Δx (fun t ↦ c * f t) x = c * tripleAvg Δx f x := by
  simp only [tripleAvg_eq_symmInt]
  have h1 : symmInt (Δx / 2) (fun t ↦ c * f t) = fun ζ ↦ c * symmInt (Δx / 2) f ζ :=
    funext fun ζ ↦ symmInt_smul c (Δx / 2) f ζ
  have h2 : symmInt (Δx / 2) (symmInt (Δx / 2) (fun t ↦ c * f t)) =
      fun η ↦ c * symmInt (Δx / 2) (symmInt (Δx / 2) f) η := by
    rw [h1]; exact funext fun η ↦ symmInt_smul c (Δx / 2) (symmInt (Δx / 2) f) η
  rw [h2, symmInt_smul]; ring

theorem tripleAvg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Δx x : ℝ) :
    tripleAvg Δx (fun t ↦ f t - g t) x = tripleAvg Δx f x - tripleAvg Δx g x := by
  rw [show (fun t ↦ f t - g t) = fun t ↦ f t + (-1 : ℝ) * g t from by ext t; ring,
    tripleAvg_add (f := f) (g := fun t ↦ (-1 : ℝ) * g t) hf (continuous_const.mul hg),
    tripleAvg_smul]; ring

theorem tripleAvg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (Δx x : ℝ) :
    tripleAvg Δx (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, tripleAvg Δx (f i) x := by
  classical
  have hmain : ∀ s : Finset ι, (∀ i ∈ s, Continuous (f i)) →
      Continuous (fun t ↦ ∑ i ∈ s, f i t) ∧
        tripleAvg Δx (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, tripleAvg Δx (f i) x := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s has ih =>
      have ha : Continuous (f a) := hs a (Finset.mem_insert_self a s)
      obtain ⟨hcs, hsum⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert has]; exact ⟨ha.add hcs, by rw [tripleAvg_add ha hcs, hsum]⟩
  exact (hmain s hf).2

/-- Step-sign symmetry `tripleAvg (-Δx) f x = tripleAvg Δx f x`. -/
theorem tripleAvg_neg_step (Δx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    tripleAvg (-Δx) f x = tripleAvg Δx f x := by
  simp only [tripleAvg_eq_symmInt, neg_div]
  have h1 : symmInt (-(Δx / 2)) f = fun ζ ↦ (-1 : ℝ) * symmInt (Δx / 2) f ζ := by
    ext ζ; rw [symmInt_neg_step]; ring
  have h2 : symmInt (-(Δx / 2)) (symmInt (-(Δx / 2)) f) =
      fun η ↦ (1 : ℝ) * symmInt (Δx / 2) (symmInt (Δx / 2) f) η := by
    ext η; rw [h1, symmInt_neg_step, symmInt_smul]; ring
  rw [h2]
  simp only [one_mul, symmInt_neg_step, show (-Δx) ^ 3 = -(Δx ^ 3) by ring, inv_neg, neg_mul,
    mul_neg, neg_neg]

private lemma abs_symmInt_le_of_le {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ} {a b M : ℝ}
    (hM : ∀ y ∈ Icc (a - δ) (b + δ), |f y| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) : |symmInt δ f x| ≤ 2 * δ * M := by
  have hsub : ∀ t ∈ Set.uIoc (x - δ) (x + δ), ‖f t‖ ≤ M := fun t ht ↦ by
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [Real.norm_eq_abs]
    exact hM t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hsub
  rw [Real.norm_eq_abs, show |(x + δ) - (x - δ)| = 2 * δ by
    rw [show (x + δ) - (x - δ) = 2 * δ by ring, abs_of_nonneg (by linarith)]] at hbound
  exact hbound.trans_eq (mul_comm M (2 * δ))

/-- Uniform local bound for `tripleAvg`: if `|f t| ≤ M` on `[x - 3/2 * |Δx|, x + 3/2 * |Δx|]`
with `Δx ≠ 0`, then `|tripleAvg Δx f x| ≤ M`. -/
theorem abs_tripleAvg_le_of_le {Δx : ℝ} (hΔx : Δx ≠ 0) {f : ℝ → ℝ}
    {x M : ℝ} (hM : ∀ t ∈ Icc (x - 3 / 2 * |Δx|) (x + 3 / 2 * |Δx|), |f t| ≤ M) :
    |tripleAvg Δx f x| ≤ M := by
  wlog hpos : 0 < Δx generalizing Δx
  · have hneg : 0 < -Δx := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hΔx)
    rw [← tripleAvg_neg_step]
    exact this (neg_ne_zero.mpr hΔx) (fun t ht ↦ hM t (by simpa [abs_neg] using ht)) hneg
  have habs : |Δx| = Δx := abs_of_pos hpos
  rw [habs] at hM
  have hδ : 0 ≤ Δx / 2 := (half_pos hpos).le
  have h1 : ∀ ζ ∈ Icc (x - Δx) (x + Δx), |symmInt (Δx / 2) f ζ| ≤ Δx * M := fun ζ hζ ↦ by
    have := abs_symmInt_le_of_le hδ (a := x - Δx) (b := x + Δx) (fun y hy ↦
      hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩) hζ
    linarith
  have h2 : ∀ η ∈ Icc (x - Δx / 2) (x + Δx / 2),
      |symmInt (Δx / 2) (symmInt (Δx / 2) f) η| ≤ Δx ^ 2 * M := fun η hη ↦ by
    have := abs_symmInt_le_of_le hδ (a := x - Δx / 2) (b := x + Δx / 2)
      (fun y hy ↦ h1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩) hη
    linarith
  have h3 : |symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) f)) x| ≤ Δx ^ 3 * M := by
    have := abs_symmInt_le_of_le hδ (a := x) (b := x)
      (fun y hy ↦ h2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩) ⟨le_rfl, le_rfl⟩
    linarith
  rw [tripleAvg_eq_symmInt, abs_mul, abs_inv, abs_of_pos (pow_pos hpos 3)]
  calc (Δx ^ 3)⁻¹ * |symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) f)) x|
      ≤ (Δx ^ 3)⁻¹ * (Δx ^ 3 * M) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (pow_pos hpos 3).le)
    _ = M := by field_simp [pow_ne_zero 3 hpos.ne']

/-- Exact spatial scaling identity for `tripleAvg` (`Δx ≠ 0`). -/
theorem tripleAvg_scale {Δx : ℝ} (hΔx : Δx ≠ 0) (f : ℝ → ℝ) (x₀ y : ℝ) :
    tripleAvg Δx f (x₀ + y * Δx) = tripleAvg 1 (fun u ↦ f (x₀ + u * Δx)) y := by
  simp only [tripleAvg_eq_symmInt, one_pow, inv_one, one_mul]
  have h1s : ∀ z, symmInt (Δx / 2) f (x₀ + z * Δx) =
      Δx * symmInt (1 / 2) (fun u ↦ f (x₀ + u * Δx)) z := fun z ↦ by
    rw [show Δx / 2 = (1 / 2) * Δx by ring]
    exact symmInt_scale Δx (1 / 2) f x₀ z
  have h2s : ∀ z, symmInt (Δx / 2) (symmInt (Δx / 2) f) (x₀ + z * Δx) =
      Δx ^ 2 * symmInt (1 / 2) (symmInt (1 / 2) (fun u ↦ f (x₀ + u * Δx))) z := fun z ↦ by
    have hs := symmInt_scale Δx (1 / 2) (symmInt (Δx / 2) f) x₀ z
    rw [show (1 / 2) * Δx = Δx / 2 by ring] at hs
    rw [hs, show (fun u ↦ symmInt (Δx / 2) f (x₀ + u * Δx)) =
      fun u ↦ Δx * symmInt (1 / 2) (fun v ↦ f (x₀ + v * Δx)) u from funext h1s,
      symmInt_smul]; ring
  have h3s : symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) f)) (x₀ + y * Δx) =
      Δx ^ 3 * symmInt (1 / 2) (symmInt (1 / 2)
        (symmInt (1 / 2) (fun u ↦ f (x₀ + u * Δx)))) y := by
    have hs := symmInt_scale Δx (1 / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) f)) x₀ y
    rw [show (1 / 2) * Δx = Δx / 2 by ring] at hs
    rw [hs, show (fun u ↦ symmInt (Δx / 2) (symmInt (Δx / 2) f) (x₀ + u * Δx)) =
      fun u ↦ Δx ^ 2 * symmInt (1 / 2) (symmInt (1 / 2)
        (fun v ↦ f (x₀ + v * Δx))) u from funext h2s, symmInt_smul]; ring
  rw [h3s]; field_simp [pow_ne_zero 3 hΔx]

/-- Exact closed-form triple sliding average of `t ↦ t ^ n` for any `n : ℕ` and `Δx ≠ 0`. -/
theorem tripleAvg_pow {Δx : ℝ} (hΔx : Δx ≠ 0) (n : ℕ) (x : ℝ) :
    tripleAvg Δx (· ^ n) x =
      ((x + 3 / 2 * Δx) ^ (n + 3) - 3 * (x + Δx / 2) ^ (n + 3) +
        3 * (x - Δx / 2) ^ (n + 3) - (x - 3 / 2 * Δx) ^ (n + 3)) /
        (((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ)) * Δx ^ 3) := by
  let D : ℝ := (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ)
  have hD : D ≠ 0 := by positivity
  let F₃ : ℝ → ℝ := fun t ↦ t ^ (n + 3) / D
  let F₂ : ℝ → ℝ := fun t ↦ t ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))
  let F₁ : ℝ → ℝ := fun t ↦ t ^ (n + 1) / (n + 1 : ℝ)
  have hd₃ : ∀ t, HasDerivAt F₃ (F₂ t) t := fun t ↦ by
    refine ((hasDerivAt_pow (n + 3) t).div_const D).congr_deriv ?_
    dsimp [F₂, D]; push_cast; field_simp
  have hd₂ : ∀ t, HasDerivAt F₂ (F₁ t) t := fun t ↦ by
    refine ((hasDerivAt_pow (n + 2) t).div_const ((n + 1 : ℝ) * (n + 2 : ℝ))).congr_deriv ?_
    dsimp [F₁]; push_cast; field_simp
  have hd₁ : ∀ t, HasDerivAt F₁ (t ^ n) t := fun t ↦ by
    refine ((hasDerivAt_pow (n + 1) t).div_const (n + 1 : ℝ)).congr_deriv ?_
    push_cast; field_simp
  have hs1 : symmInt (Δx / 2) (fun t ↦ t ^ n) = fun ζ ↦ F₁ (ζ + Δx / 2) - F₁ (ζ - Δx / 2) := by
    ext ζ; rw [symmInt]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd₁ t)
      ((continuous_pow n).intervalIntegrable _ _)
  have hs2 : symmInt (Δx / 2) (symmInt (Δx / 2) (fun t ↦ t ^ n)) =
      fun η ↦ F₂ (η + Δx) - 2 * F₂ η + F₂ (η - Δx) := by
    ext η; rw [hs1, symmInt]
    have hdiff : ∀ t, HasDerivAt (fun u ↦ F₂ (u + Δx / 2) - F₂ (u - Δx / 2))
        (F₁ (t + Δx / 2) - F₁ (t - Δx / 2)) t := fun t ↦
      (hasDerivAt_comp_shift hd₂ (Δx / 2) t).sub (hasDerivAt_comp_shift hd₂ (-(Δx / 2)) t)
    have hcont : Continuous (fun t ↦ F₁ (t + Δx / 2) - F₁ (t - Δx / 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdiff t)
      (hcont.intervalIntegrable _ _)]
    rw [show η + Δx / 2 + Δx / 2 = η + Δx by ring,
      show η + Δx / 2 - Δx / 2 = η by ring,
      show η - Δx / 2 + Δx / 2 = η by ring,
      show η - Δx / 2 - Δx / 2 = η - Δx by ring]; ring
  have hs3 : symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) (fun t ↦ t ^ n))) x =
      F₃ (x + 3 / 2 * Δx) - 3 * F₃ (x + Δx / 2) +
        3 * F₃ (x - Δx / 2) - F₃ (x - 3 / 2 * Δx) := by
    rw [hs2, symmInt]
    have hdiff : ∀ t, HasDerivAt (fun u ↦ F₃ (u + Δx) - 2 * F₃ u + F₃ (u - Δx))
        (F₂ (t + Δx) - 2 * F₂ t + F₂ (t - Δx)) t := fun t ↦
      ((hasDerivAt_comp_shift hd₃ Δx t).sub ((hd₃ t).const_mul 2)).add
        (hasDerivAt_comp_shift hd₃ (-Δx) t)
    have hcont : Continuous (fun t ↦ F₂ (t + Δx) - 2 * F₂ t + F₂ (t - Δx)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdiff t)
      (hcont.intervalIntegrable _ _)]
    rw [show x + Δx / 2 + Δx = x + 3 / 2 * Δx by ring,
      show x + Δx / 2 - Δx = x - Δx / 2 by ring,
      show x - Δx / 2 + Δx = x + Δx / 2 by ring,
      show x - Δx / 2 - Δx = x - 3 / 2 * Δx by ring]; ring
  rw [tripleAvg_eq_symmInt, hs3]
  simp only [F₃, D]
  field_simp [hD, pow_ne_zero 3 hΔx]

theorem secondCentralDiff_const (Δx c x : ℝ) :
    secondCentralDiff Δx (fun _ ↦ c) x = 0 := by rw [secondCentralDiff_def]; ring

theorem secondCentralDiff_add (Δx : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    secondCentralDiff Δx (fun t ↦ f t + g t) x =
      secondCentralDiff Δx f x + secondCentralDiff Δx g x := by
  simp only [secondCentralDiff_def]; ring

theorem secondCentralDiff_smul (c Δx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    secondCentralDiff Δx (fun t ↦ c * f t) x = c * secondCentralDiff Δx f x := by
  simp only [secondCentralDiff_def]; ring

theorem secondCentralDiff_sub (Δx : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    secondCentralDiff Δx (fun t ↦ f t - g t) x =
      secondCentralDiff Δx f x - secondCentralDiff Δx g x := by
  simp only [secondCentralDiff_def]; ring

/-- For any continuous `h` and step `Δx`, `tripleAvg Δx h` is `C^3` on `ℝ`. -/
theorem contDiff_tripleAvg {h : ℝ → ℝ} (hh : Continuous h) (Δx : ℝ) :
    ContDiff ℝ 3 (tripleAvg Δx h) :=
  contDiff_const.mul <| contDiff_symmInt
    (contDiff_symmInt (contDiff_symmInt (contDiff_zero.mpr hh) (Δx / 2)) (Δx / 2)) (Δx / 2)

private lemma hasDerivAt_three_symmInt {h : ℝ → ℝ} (hh : Continuous h) (δ x : ℝ) :
    iteratedDeriv 3 (symmInt δ (symmInt δ (symmInt δ h))) x =
      h (x + 3 * δ) - 3 * h (x + δ) + 3 * h (x - δ) - h (x - 3 * δ) := by
  let I₁ := symmInt δ h; let I₂ := symmInt δ I₁; let I₃ := symmInt δ I₂
  have hI₁ : Continuous I₁ := continuous_symmInt hh δ
  have hI₂ : Continuous I₂ := continuous_symmInt hI₁ δ
  have hd3 : deriv I₃ = fun y ↦ I₂ (y + δ) - I₂ (y - δ) :=
    funext fun y ↦ (hasDerivAt_symmInt hI₂ δ y).deriv
  have hd2 : ∀ y, HasDerivAt (deriv I₃) (I₁ (y + 2 * δ) - 2 * I₁ y + I₁ (y - 2 * δ)) y := fun y ↦ by
    rw [hd3]
    exact ((hasDerivAt_comp_shift (hasDerivAt_symmInt hI₁ δ) δ y).sub
      (hasDerivAt_comp_shift (hasDerivAt_symmInt hI₁ δ) (-δ) y)).congr_deriv (by
        rw [show y + δ + δ = y + 2 * δ by ring, show y + δ - δ = y by ring,
          show y + -δ + δ = y by ring, show y + -δ - δ = y - 2 * δ by ring]; ring)
  have hd2_eq : iteratedDeriv 2 I₃ = fun y ↦ I₁ (y + 2 * δ) - 2 * I₁ y + I₁ (y - 2 * δ) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2 y).deriv
  change iteratedDeriv 3 I₃ x = _
  rw [iteratedDeriv_succ, hd2_eq]
  have ha := hasDerivAt_comp_shift (hasDerivAt_symmInt hh δ) (2 * δ) x
  have hm := (hasDerivAt_symmInt hh δ x).const_mul 2
  have hb := hasDerivAt_comp_shift (hasDerivAt_symmInt hh δ) (-(2 * δ)) x
  exact ((ha.sub hm).add hb).congr_deriv (by
    rw [show x + 2 * δ + δ = x + 3 * δ by ring, show x + 2 * δ - δ = x + δ by ring,
      show x + -(2 * δ) + δ = x - δ by ring,
      show x + -(2 * δ) - δ = x - 3 * δ by ring]; ring) |>.deriv

/-- Exact third derivative of the triple sliding average for continuous `h` and `Δx ≠ 0`. -/
theorem iteratedDeriv_three_tripleAvg {h : ℝ → ℝ} (hh : Continuous h) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (x : ℝ) :
    iteratedDeriv 3 (tripleAvg Δx h) x =
      (h (x + 3 / 2 * Δx) - 3 * h (x + Δx / 2) + 3 * h (x - Δx / 2) - h (x - 3 / 2 * Δx)) /
        Δx ^ 3 := by
  have hfun : tripleAvg Δx h = fun y ↦ (Δx ^ 3)⁻¹ *
      symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) h)) y := rfl
  rw [hfun, iteratedDeriv_const_mul_field, hasDerivAt_three_symmInt hh (Δx / 2) x,
    show x + 3 * (Δx / 2) = x + 3 / 2 * Δx by ring,
    show x - 3 * (Δx / 2) = x - 3 / 2 * Δx by ring, eq_div_iff (pow_ne_zero 3 hΔx)]
  field_simp [pow_ne_zero 3 hΔx]

/-- Conservative difference identity: the third derivative of `tripleAvg Δx h` at `x` equals the
divided difference `(G(x + Δx / 2) - G(x - Δx / 2)) / Δx ^ 3` of `secondCentralDiff`. -/
theorem iteratedDeriv_three_tripleAvg_eq_secondCentralDiff {h : ℝ → ℝ} (hh : Continuous h)
    {Δx : ℝ} (hΔx : Δx ≠ 0) (x : ℝ) :
    iteratedDeriv 3 (tripleAvg Δx h) x =
      (secondCentralDiff Δx h (x + Δx / 2) - secondCentralDiff Δx h (x - Δx / 2)) / Δx ^ 3 := by
  rw [iteratedDeriv_three_tripleAvg hh hΔx x]; simp only [secondCentralDiff_def]
  rw [show x + Δx / 2 + Δx = x + 3 / 2 * Δx by ring, show x + Δx / 2 - Δx = x - Δx / 2 by ring,
    show x - Δx / 2 + Δx = x + Δx / 2 by ring, show x - Δx / 2 - Δx = x - 3 / 2 * Δx by ring]; ring

/-- Nodal form of the conservative dispersion flux identity at `gridNode x₀ Δx i`. -/
theorem iteratedDeriv_three_tripleAvg_node {h : ℝ → ℝ} (hh : Continuous h) {Δx : ℝ}
    (hΔx : Δx ≠ 0) (x₀ : ℝ) (i : ℤ) :
    iteratedDeriv 3 (tripleAvg Δx h) (gridNode x₀ Δx i) =
      (secondCentralDiff Δx h (gridInterface x₀ Δx i) -
        secondCentralDiff Δx h (gridInterface x₀ Δx (i - 1))) / Δx ^ 3 := by
  rw [iteratedDeriv_three_tripleAvg_eq_secondCentralDiff hh hΔx,
    show gridNode x₀ Δx i + Δx / 2 = gridInterface x₀ Δx i by
      rw [gridNode_def, gridInterface_def]; ring,
    show gridNode x₀ Δx i - Δx / 2 = gridInterface x₀ Δx (i - 1) by
      rw [gridNode_def, gridInterface_def, Int.cast_sub, Int.cast_one]; ring]

end MeshAndSplitting

/-! ### 2. Exponential Polynomial Approximation Spaces -/

section ExponentialSpaces

/-- General exponential polynomial monomial $\Phi(x) = x^n e^{\lambda x}$. -/
noncomputable def expPoly (n : ℕ) (lam x : ℝ) : ℝ := x ^ n * Real.exp (lam * x)

theorem expPoly_def (n : ℕ) (lam x : ℝ) : expPoly n lam x = x ^ n * Real.exp (lam * x) := by rfl

@[simp, grind =] theorem expPoly_zero_deg (lam x : ℝ) :
    expPoly 0 lam x = Real.exp (lam * x) := by simp [expPoly_def]

@[simp, grind =] theorem expPoly_zero_lam (n : ℕ) (x : ℝ) :
    expPoly n 0 x = x ^ n := by simp [expPoly_def]

/-- Five-function exponential basis $\{1, x, x^2, e^{\lambda x}, e^{-\lambda x}\}$
for $\Gamma_5$. -/
noncomputable def expBasis5 (lam : ℝ) : Fin 5 → (ℝ → ℝ)
  | 0 => fun _ ↦ 1 | 1 => fun x ↦ x | 2 => fun x ↦ x ^ 2
  | 3 => fun x ↦ Real.exp (lam * x) | 4 => fun x ↦ Real.exp (-lam * x)

theorem expBasis5_def (lam : ℝ) :
    expBasis5 lam = fun
      | 0 => fun _ ↦ 1
      | 1 => fun x ↦ x
      | 2 => fun x ↦ x ^ 2
      | 3 => fun x ↦ Real.exp (lam * x)
      | 4 => fun x ↦ Real.exp (-lam * x) := by rfl

@[simp, grind =] theorem expBasis5_zero (lam x : ℝ) : expBasis5 lam 0 x = 1 := by rfl
@[simp, grind =] theorem expBasis5_one (lam x : ℝ) : expBasis5 lam 1 x = x := by rfl
@[simp, grind =] theorem expBasis5_two (lam x : ℝ) : expBasis5 lam 2 x = x ^ 2 := by rfl
@[simp, grind =] theorem expBasis5_three (lam x : ℝ) :
    expBasis5 lam 3 x = Real.exp (lam * x) := by rfl
@[simp, grind =] theorem expBasis5_four (lam x : ℝ) :
    expBasis5 lam 4 x = Real.exp (-lam * x) := by rfl

/-- Seven-function exponential basis
$\{1, x, x^2, e^{\lambda x}, e^{-\lambda x}, \cos(\lambda x), \sin(\lambda x)\}$ for $\Gamma_7$. -/
noncomputable def expBasis7 (lam : ℝ) : Fin 7 → (ℝ → ℝ)
  | 0 => fun _ ↦ 1 | 1 => fun x ↦ x | 2 => fun x ↦ x ^ 2
  | 3 => fun x ↦ Real.exp (lam * x) | 4 => fun x ↦ Real.exp (-lam * x)
  | 5 => fun x ↦ Real.cos (lam * x) | 6 => fun x ↦ Real.sin (lam * x)

theorem expBasis7_def (lam : ℝ) :
    expBasis7 lam = fun
      | 0 => fun _ ↦ 1
      | 1 => fun x ↦ x
      | 2 => fun x ↦ x ^ 2
      | 3 => fun x ↦ Real.exp (lam * x)
      | 4 => fun x ↦ Real.exp (-lam * x)
      | 5 => fun x ↦ Real.cos (lam * x)
      | 6 => fun x ↦ Real.sin (lam * x) := by rfl

@[simp, grind =] theorem expBasis7_zero (lam x : ℝ) : expBasis7 lam 0 x = 1 := by rfl
@[simp, grind =] theorem expBasis7_one (lam x : ℝ) : expBasis7 lam 1 x = x := by rfl
@[simp, grind =] theorem expBasis7_two (lam x : ℝ) : expBasis7 lam 2 x = x ^ 2 := by rfl
@[simp, grind =] theorem expBasis7_three (lam x : ℝ) :
    expBasis7 lam 3 x = Real.exp (lam * x) := by rfl
@[simp, grind =] theorem expBasis7_four (lam x : ℝ) :
    expBasis7 lam 4 x = Real.exp (-lam * x) := by rfl
@[simp, grind =] theorem expBasis7_five (lam x : ℝ) :
    expBasis7 lam 5 x = Real.cos (lam * x) := by rfl
@[simp, grind =] theorem expBasis7_six (lam x : ℝ) :
    expBasis7 lam 6 x = Real.sin (lam * x) := by rfl

theorem expBasis7_castAdd (lam : ℝ) (j : Fin 5) :
    expBasis7 lam (j.castAdd 2) = expBasis5 lam j := by fin_cases j <;> rfl

/-- Complex five-function exponential basis $\{1, x, x^2, e^{\lambda x}, e^{-\lambda x}\}$. -/
noncomputable def cexpBasis5 (lam : ℂ) : Fin 5 → (ℝ → ℂ)
  | 0 => fun _ ↦ 1 | 1 => fun x ↦ (x : ℂ) | 2 => fun x ↦ (x : ℂ) ^ 2
  | 3 => fun x ↦ Complex.exp (lam * (x : ℂ)) | 4 => fun x ↦ Complex.exp (-lam * (x : ℂ))

theorem cexpBasis5_def (lam : ℂ) :
    cexpBasis5 lam = fun
      | 0 => fun _ ↦ 1
      | 1 => fun x ↦ (x : ℂ)
      | 2 => fun x ↦ (x : ℂ) ^ 2
      | 3 => fun x ↦ Complex.exp (lam * (x : ℂ))
      | 4 => fun x ↦ Complex.exp (-lam * (x : ℂ)) := by rfl

@[simp, grind =] theorem cexpBasis5_zero (lam : ℂ) (x : ℝ) : cexpBasis5 lam 0 x = 1 := by rfl
@[simp, grind =] theorem cexpBasis5_one (lam : ℂ) (x : ℝ) : cexpBasis5 lam 1 x = (x : ℂ) := by rfl
@[simp, grind =] theorem cexpBasis5_two (lam : ℂ) (x : ℝ) :
    cexpBasis5 lam 2 x = (x : ℂ) ^ 2 := by rfl
@[simp, grind =] theorem cexpBasis5_three (lam : ℂ) (x : ℝ) :
    cexpBasis5 lam 3 x = Complex.exp (lam * (x : ℂ)) := by rfl
@[simp, grind =] theorem cexpBasis5_four (lam : ℂ) (x : ℝ) :
    cexpBasis5 lam 4 x = Complex.exp (-lam * (x : ℂ)) := by rfl

/-- Complex seven-function exponential basis
$\{1, x, x^2, e^{\lambda x}, e^{-\lambda x}, \cos(\lambda x), \sin(\lambda x)\}$. -/
noncomputable def cexpBasis7 (lam : ℂ) : Fin 7 → (ℝ → ℂ)
  | 0 => fun _ ↦ 1 | 1 => fun x ↦ (x : ℂ) | 2 => fun x ↦ (x : ℂ) ^ 2
  | 3 => fun x ↦ Complex.exp (lam * (x : ℂ)) | 4 => fun x ↦ Complex.exp (-lam * (x : ℂ))
  | 5 => fun x ↦ Complex.cos (lam * (x : ℂ)) | 6 => fun x ↦ Complex.sin (lam * (x : ℂ))

theorem cexpBasis7_def (lam : ℂ) :
    cexpBasis7 lam = fun
      | 0 => fun _ ↦ 1
      | 1 => fun x ↦ (x : ℂ)
      | 2 => fun x ↦ (x : ℂ) ^ 2
      | 3 => fun x ↦ Complex.exp (lam * (x : ℂ))
      | 4 => fun x ↦ Complex.exp (-lam * (x : ℂ))
      | 5 => fun x ↦ Complex.cos (lam * (x : ℂ))
      | 6 => fun x ↦ Complex.sin (lam * (x : ℂ)) := by rfl

@[simp, grind =] theorem cexpBasis7_zero (lam : ℂ) (x : ℝ) : cexpBasis7 lam 0 x = 1 := by rfl
@[simp, grind =] theorem cexpBasis7_one (lam : ℂ) (x : ℝ) : cexpBasis7 lam 1 x = (x : ℂ) := by rfl
@[simp, grind =] theorem cexpBasis7_two (lam : ℂ) (x : ℝ) :
    cexpBasis7 lam 2 x = (x : ℂ) ^ 2 := by rfl
@[simp, grind =] theorem cexpBasis7_three (lam : ℂ) (x : ℝ) :
    cexpBasis7 lam 3 x = Complex.exp (lam * (x : ℂ)) := by rfl
@[simp, grind =] theorem cexpBasis7_four (lam : ℂ) (x : ℝ) :
    cexpBasis7 lam 4 x = Complex.exp (-lam * (x : ℂ)) := by rfl
@[simp, grind =] theorem cexpBasis7_five (lam : ℂ) (x : ℝ) :
    cexpBasis7 lam 5 x = Complex.cos (lam * (x : ℂ)) := by rfl
@[simp, grind =] theorem cexpBasis7_six (lam : ℂ) (x : ℝ) :
    cexpBasis7 lam 6 x = Complex.sin (lam * (x : ℂ)) := by rfl

/-- Five-dimensional exponential approximation space $\Gamma_5(\lambda) \le (\mathbb{R} \to
\mathbb{R})$ for the five-point substencils. -/
noncomputable def gamma5 (lam : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (expBasis5 lam))

/-- Seven-dimensional exponential approximation space $\Gamma_7(\lambda) \le (\mathbb{R} \to
\mathbb{R})$ for the seven-point global stencil. -/
noncomputable def gamma7 (lam : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (expBasis7 lam))

theorem gamma5_def (lam : ℝ) : gamma5 lam = Submodule.span ℝ (Set.range (expBasis5 lam)) := by rfl
theorem gamma7_def (lam : ℝ) : gamma7 lam = Submodule.span ℝ (Set.range (expBasis7 lam)) := by rfl

@[simp] theorem expBasis5_mem_gamma5 (lam : ℝ) (j : Fin 5) : expBasis5 lam j ∈ gamma5 lam :=
  Submodule.subset_span ⟨j, rfl⟩

@[simp] theorem expBasis7_mem_gamma7 (lam : ℝ) (j : Fin 7) : expBasis7 lam j ∈ gamma7 lam :=
  Submodule.subset_span ⟨j, rfl⟩

/-- The constant function `1` belongs to `gamma5 lam`. -/
theorem one_mem_gamma5 (lam : ℝ) : (fun _ ↦ (1 : ℝ)) ∈ gamma5 lam := expBasis5_mem_gamma5 lam 0

/-- The constant function `1` belongs to `gamma7 lam`. -/
theorem one_mem_gamma7 (lam : ℝ) : (fun _ ↦ (1 : ℝ)) ∈ gamma7 lam := expBasis7_mem_gamma7 lam 0

/-- Subspace inclusion $\Gamma_5(\lambda) \le \Gamma_7(\lambda)$. -/
theorem gamma5_le_gamma7 (lam : ℝ) : gamma5 lam ≤ gamma7 lam := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
  rw [← expBasis7_castAdd lam j]; exact expBasis7_mem_gamma7 lam (j.castAdd 2)

private lemma span_map_comp_mem {ι : Type*} {V : Submodule ℝ (ℝ → ℝ)} {b : ι → ℝ → ℝ}
    (hV : V = Submodule.span ℝ (Set.range b)) (φ : ℝ → ℝ)
    (hb : ∀ j, (fun x ↦ b j (φ x)) ∈ V) {f : ℝ → ℝ} (hf : f ∈ V) : (fun x ↦ f (φ x)) ∈ V := by
  let L : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun g x ↦ g (φ x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change L f ∈ V; rw [hV] at hf ⊢
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ ?_)
    (fun a u _ hu ↦ ?_) hf
  · rintro _ ⟨j, rfl⟩; exact hV ▸ hb j
  · rw [map_add]; exact Submodule.add_mem _ hu hv
  · rw [map_smul]; exact Submodule.smul_mem _ a hu

private lemma shift_expBasis5_mem (lam α : ℝ) : ∀ j : Fin 5,
    (fun x ↦ expBasis5 lam j (x - α)) ∈ gamma5 lam
  | 0 => one_mem_gamma5 lam
  | 1 => by
    rw [show (fun x ↦ expBasis5 lam 1 (x - α)) = expBasis5 lam 1 - α • expBasis5 lam 0 by
      ext x; simp [sub_eq_add_neg]]
    exact (gamma5 lam).sub_mem (expBasis5_mem_gamma5 lam 1)
      ((gamma5 lam).smul_mem α (one_mem_gamma5 lam))
  | 2 => by
    rw [show (fun x ↦ expBasis5 lam 2 (x - α)) =
        expBasis5 lam 2 - (2 * α) • expBasis5 lam 1 + (α ^ 2) • expBasis5 lam 0 by
      ext x; simp; ring]
    exact (gamma5 lam).add_mem ((gamma5 lam).sub_mem (expBasis5_mem_gamma5 lam 2)
      ((gamma5 lam).smul_mem (2 * α) (expBasis5_mem_gamma5 lam 1)))
      ((gamma5 lam).smul_mem (α ^ 2) (one_mem_gamma5 lam))
  | 3 => by
    rw [show (fun x ↦ expBasis5 lam 3 (x - α)) = Real.exp (-lam * α) • expBasis5 lam 3 by
      ext x; simp [← Real.exp_add]; ring_nf]
    exact (gamma5 lam).smul_mem _ (expBasis5_mem_gamma5 lam 3)
  | 4 => by
    rw [show (fun x ↦ expBasis5 lam 4 (x - α)) = Real.exp (lam * α) • expBasis5 lam 4 by
      ext x; simp [← Real.exp_add]; ring_nf]
    exact (gamma5 lam).smul_mem _ (expBasis5_mem_gamma5 lam 4)

/-- Shift invariance of `gamma5 lam`: `f ∈ gamma5 lam` implies `(fun x ↦ f (x - α)) ∈ gamma5 lam`.
-/
theorem shift_mem_gamma5 {lam : ℝ} {f : ℝ → ℝ} (hf : f ∈ gamma5 lam) (α : ℝ) :
    (fun x ↦ f (x - α)) ∈ gamma5 lam :=
  span_map_comp_mem (gamma5_def lam) (· - α) (shift_expBasis5_mem lam α) hf

/-- Shift invariance of `gamma7 lam`: `f ∈ gamma7 lam` implies `(fun x ↦ f (x - α)) ∈ gamma7 lam`.
-/
theorem shift_mem_gamma7 {lam : ℝ} {f : ℝ → ℝ} (hf : f ∈ gamma7 lam) (α : ℝ) :
    (fun x ↦ f (x - α)) ∈ gamma7 lam := by
  refine span_map_comp_mem (gamma7_def lam) (· - α) (fun j ↦ match j with
    | 0 => gamma5_le_gamma7 lam (shift_expBasis5_mem lam α 0)
    | 1 => gamma5_le_gamma7 lam (shift_expBasis5_mem lam α 1)
    | 2 => gamma5_le_gamma7 lam (shift_expBasis5_mem lam α 2)
    | 3 => gamma5_le_gamma7 lam (shift_expBasis5_mem lam α 3)
    | 4 => gamma5_le_gamma7 lam (shift_expBasis5_mem lam α 4)
    | 5 => by
      rw [show (fun x ↦ expBasis7 lam 5 (x - α)) =
          Real.cos (lam * α) • expBasis7 lam 5 + Real.sin (lam * α) • expBasis7 lam 6 by
        ext x; simp [mul_sub, Real.cos_sub]; ring]
      exact (gamma7 lam).add_mem ((gamma7 lam).smul_mem _ (expBasis7_mem_gamma7 lam 5))
        ((gamma7 lam).smul_mem _ (expBasis7_mem_gamma7 lam 6))
    | 6 => by
      rw [show (fun x ↦ expBasis7 lam 6 (x - α)) =
          Real.cos (lam * α) • expBasis7 lam 6 - Real.sin (lam * α) • expBasis7 lam 5 by
        ext x; simp [mul_sub, Real.sin_sub]; ring]
      exact (gamma7 lam).sub_mem ((gamma7 lam).smul_mem _ (expBasis7_mem_gamma7 lam 6))
        ((gamma7 lam).smul_mem _ (expBasis7_mem_gamma7 lam 5))) hf

private lemma neg_expBasis5_mem (lam : ℝ) :
    ∀ j : Fin 5, (fun x ↦ expBasis5 lam j (-x)) ∈ gamma5 lam
  | 0 => expBasis5_mem_gamma5 lam 0
  | 1 => by
    rw [show (fun x ↦ expBasis5 lam 1 (-x)) = -expBasis5 lam 1 from by ext x; simp]
    exact (gamma5 lam).neg_mem (expBasis5_mem_gamma5 lam 1)
  | 2 => by
    rw [show (fun x ↦ expBasis5 lam 2 (-x)) = expBasis5 lam 2 from by ext x; simp]
    exact expBasis5_mem_gamma5 lam 2
  | 3 => by
    rw [show (fun x ↦ expBasis5 lam 3 (-x)) = expBasis5 lam 4 from by ext x; simp [mul_neg]]
    exact expBasis5_mem_gamma5 lam 4
  | 4 => by
    rw [show (fun x ↦ expBasis5 lam 4 (-x)) = expBasis5 lam 3 from by ext x; simp]
    exact expBasis5_mem_gamma5 lam 3

/-- Reflection symmetry of `gamma5 lam`: `f ∈ gamma5 lam` implies `(fun x ↦ f (-x)) ∈ gamma5 lam`.
-/
theorem neg_comp_mem_gamma5 {lam : ℝ} {f : ℝ → ℝ} (hf : f ∈ gamma5 lam) :
    (fun x ↦ f (-x)) ∈ gamma5 lam :=
  span_map_comp_mem (gamma5_def lam) (-·) (neg_expBasis5_mem lam) hf

/-- Reflection symmetry of `gamma7 lam`: `f ∈ gamma7 lam` implies `(fun x ↦ f (-x)) ∈ gamma7 lam`.
-/
theorem neg_comp_mem_gamma7 {lam : ℝ} {f : ℝ → ℝ} (hf : f ∈ gamma7 lam) :
    (fun x ↦ f (-x)) ∈ gamma7 lam := by
  refine span_map_comp_mem (gamma7_def lam) (-·) (fun j ↦ match j with
    | 0 => gamma5_le_gamma7 lam (neg_expBasis5_mem lam 0)
    | 1 => gamma5_le_gamma7 lam (neg_expBasis5_mem lam 1)
    | 2 => gamma5_le_gamma7 lam (neg_expBasis5_mem lam 2)
    | 3 => gamma5_le_gamma7 lam (neg_expBasis5_mem lam 3)
    | 4 => gamma5_le_gamma7 lam (neg_expBasis5_mem lam 4)
    | 5 => by
      rw [show (fun x ↦ expBasis7 lam 5 (-x)) = expBasis7 lam 5 from by ext x; simp [Real.cos_neg]]
      exact expBasis7_mem_gamma7 lam 5
    | 6 => by
      rw [show (fun x ↦ expBasis7 lam 6 (-x)) = -expBasis7 lam 6 from by ext x; simp [Real.sin_neg]]
      exact (gamma7 lam).neg_mem (expBasis7_mem_gamma7 lam 6)) hf

/-- Every five-point basis function `expBasis5 lam j` is globally continuous on `ℝ`. -/
theorem continuous_expBasis5 (lam : ℝ) : ∀ j : Fin 5, Continuous (expBasis5 lam j)
  | 0 => by rw [show expBasis5 lam 0 = fun _ ↦ (1 : ℝ) from funext (expBasis5_zero lam)]; fun_prop
  | 1 => by rw [show expBasis5 lam 1 = id from funext (expBasis5_one lam)]; fun_prop
  | 2 => by rw [show expBasis5 lam 2 = (· ^ 2) from funext (expBasis5_two lam)]; fun_prop
  | 3 => by
    rw [show expBasis5 lam 3 = fun x ↦ Real.exp (lam * x) from funext (expBasis5_three lam)]
    fun_prop
  | 4 => by
    rw [show expBasis5 lam 4 = fun x ↦ Real.exp (-lam * x) from funext (expBasis5_four lam)]
    fun_prop

/-- Every seven-point basis function `expBasis7 lam j` is globally continuous on `ℝ`. -/
theorem continuous_expBasis7 (lam : ℝ) : ∀ j : Fin 7, Continuous (expBasis7 lam j)
  | 0 => by rw [show expBasis7 lam 0 = fun _ ↦ (1 : ℝ) from funext (expBasis7_zero lam)]; fun_prop
  | 1 => by rw [show expBasis7 lam 1 = id from funext (expBasis7_one lam)]; fun_prop
  | 2 => by rw [show expBasis7 lam 2 = (· ^ 2) from funext (expBasis7_two lam)]; fun_prop
  | 3 => by
    rw [show expBasis7 lam 3 = fun x ↦ Real.exp (lam * x) from funext (expBasis7_three lam)]
    fun_prop
  | 4 => by
    rw [show expBasis7 lam 4 = fun x ↦ Real.exp (-lam * x) from funext (expBasis7_four lam)]
    fun_prop
  | 5 => by
    rw [show expBasis7 lam 5 = fun x ↦ Real.cos (lam * x) from funext (expBasis7_five lam)]
    fun_prop
  | 6 => by
    rw [show expBasis7 lam 6 = fun x ↦ Real.sin (lam * x) from funext (expBasis7_six lam)]
    fun_prop

end ExponentialSpaces

end Papers.arxiv_2309_09926
