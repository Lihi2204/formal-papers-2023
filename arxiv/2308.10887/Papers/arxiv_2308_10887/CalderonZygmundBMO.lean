module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.NormedBMO
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund

/-!
# Calderón–Zygmund Operators on $\mathrm{BMO}(\mathbb{R}^d)$ and Lemma 2.1

This module formalizes Vasin's Calderón–Zygmund kernels and operators on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), bridges them to `MeasureTheory.IsStandardCZKernel` and
`MeasureTheory.IsCalderonZygmundOperator`, defines the localized operator $T_Q$ on $L^\infty$ and
$\mathrm{BMO}(\mathbb{R}^d)$, and proves Lemma 2.1 in Lean with standard axioms.
The cocycle gluing construction of $\widetilde{T}$, its unit-cube average bound, and the rank-one
perturbation identity and counterexample are formalized in
`Papers.arxiv_2308_10887.CalderonZygmundTilde`.

## Main declarations

* `Papers.arxiv_2308_10887.IsVasinCZKernel`, `Papers.arxiv_2308_10887.IsVasinCZOperator`,
  `Papers.arxiv_2308_10887.isVasinCZKernel_of_isStandardCZKernel`,
  `Papers.arxiv_2308_10887.isVasinCZOperator_of_isCalderonZygmundOperator`.
* `Papers.arxiv_2308_10887.localCZTail`, `Papers.arxiv_2308_10887.localCZBounded`,
  `Papers.arxiv_2308_10887.exists_cubeOsc_localCZBounded_le_eLpNorm_top`,
  `Papers.arxiv_2308_10887.ae_localCZBounded_eq_sub_integral`,
  `Papers.arxiv_2308_10887.cubeOsc_localCZBounded_eq_cubeOsc_coeFn`.
* `Papers.arxiv_2308_10887.localCZBoundedSubAvg`, `Papers.arxiv_2308_10887.localCZBMO`,
  `Papers.arxiv_2308_10887.exists_cubeOsc_localCZBoundedSubAvg_le` (Lemma 2.1),
  and auxiliary scaling/bounds (`ofReal_two_rpow_half_eq_nnreal`).

## Source correspondence

* `main.tex`: §1.3
  and §2.1–2.2 (`\label{e_tq}`, Lemma 2.1 `\label{l_23}`).
-/

@[expose] public section

namespace Papers.arxiv_2308_10887

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)
local notation "L2Space" d:arg => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Calderón–Zygmund kernels and operators on $\mathbb{R}^d$ -/

/-- A scalar kernel `K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` is a
Calderón–Zygmund kernel in the sense of Vasin. -/
def IsVasinCZKernel {d : ℕ} (K : RSpace d → RSpace d → ℝ) (C₀ C : ℝ≥0) (δ : ℝ) : Prop :=
  StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧ δ ≤ 1 ∧
    (∀ x y, x ≠ y → |K x y| ≤ C₀ * dist x y ^ (-(d : ℝ))) ∧
    (∀ x₁ x₂ y, 2 * dist x₁ x₂ ≤ dist x₁ y →
      |K x₁ y - K x₂ y| ≤ C * (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ))))

/-- Definitional unfolding of `IsVasinCZKernel`. -/
theorem isVasinCZKernel_def {d : ℕ} (K : RSpace d → RSpace d → ℝ) (C₀ C : ℝ≥0) (δ : ℝ) :
    IsVasinCZKernel K C₀ C δ =
      (StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ x y, x ≠ y → |K x y| ≤ C₀ * dist x y ^ (-(d : ℝ))) ∧
        (∀ x₁ x₂ y, 2 * dist x₁ x₂ ≤ dist x₁ y →
          |K x₁ y - K x₂ y| ≤ C * (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ))))) :=
  rfl

@[simp, grind =]
theorem isVasinCZKernel_iff {d : ℕ} {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} :
    IsVasinCZKernel K C₀ C δ ↔
      StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ x y, x ≠ y → |K x y| ≤ C₀ * dist x y ^ (-(d : ℝ))) ∧
        (∀ x₁ x₂ y, 2 * dist x₁ x₂ ≤ dist x₁ y →
          |K x₁ y - K x₂ y| ≤ C * (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ)))) :=
  Iff.rfl

section KernelAPI
variable {d : ℕ} {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ}

theorem IsVasinCZKernel.stronglyMeasurable (hK : IsVasinCZKernel K C₀ C δ) :
    StronglyMeasurable (Function.uncurry K) := hK.1

theorem IsVasinCZKernel.delta_pos (hK : IsVasinCZKernel K C₀ C δ) : 0 < δ := hK.2.1

theorem IsVasinCZKernel.delta_le_one (hK : IsVasinCZKernel K C₀ C δ) : δ ≤ 1 := hK.2.2.1

theorem IsVasinCZKernel.abs_le (hK : IsVasinCZKernel K C₀ C δ) {x y : RSpace d} (hxy : x ≠ y) :
    |K x y| ≤ C₀ * dist x y ^ (-(d : ℝ)) := hK.2.2.2.1 x y hxy

theorem IsVasinCZKernel.abs_sub_le (hK : IsVasinCZKernel K C₀ C δ)
    {x₁ x₂ y : RSpace d} (h : 2 * dist x₁ x₂ ≤ dist x₁ y) :
    |K x₁ y - K x₂ y| ≤ C * (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ))) :=
  hK.2.2.2.2 x₁ x₂ y h

/-- Fixing the first argument of a Vasin Calderón–Zygmund kernel yields a strongly measurable
function in the second argument. -/
theorem IsVasinCZKernel.stronglyMeasurable_left
    (hK : IsVasinCZKernel K C₀ C δ) (x : RSpace d) : StronglyMeasurable (K x) :=
  hK.stronglyMeasurable.comp_measurable (measurable_const.prodMk measurable_id)

/-- The zero kernel is a Vasin Calderón–Zygmund kernel for any constants and `0 < δ ≤ 1`. -/
theorem isVasinCZKernel_zero (C₀ C : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsVasinCZKernel (0 : RSpace d → RSpace d → ℝ) C₀ C δ :=
  ⟨stronglyMeasurable_const, hδ0, hδ1,
    fun _ _ _ ↦ by simp only [Pi.zero_apply, abs_zero]; positivity,
    fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, abs_zero]; positivity⟩

/-- Monotonicity of `IsVasinCZKernel` in the size and smoothness constants. -/
theorem IsVasinCZKernel.mono (hK : IsVasinCZKernel K C₀ C δ)
    {C₀' C' : ℝ≥0} (hC₀ : C₀ ≤ C₀') (hC : C ≤ C') : IsVasinCZKernel K C₀' C' δ :=
  ⟨hK.stronglyMeasurable, hK.delta_pos, hK.delta_le_one,
    fun _ _ hxy ↦ (hK.abs_le hxy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hC₀) (Real.rpow_nonneg dist_nonneg _)),
    fun _ _ _ h ↦ (hK.abs_sub_le h).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hC)
        (mul_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))⟩
end KernelAPI

/-- Bridge from canonical `MeasureTheory.IsStandardCZKernel` on `EuclideanSpace ℝ (Fin d)` to
`IsVasinCZKernel`. -/
theorem isVasinCZKernel_of_isStandardCZKernel {d : ℕ}
    {K : RSpace d → RSpace d → ℝ →L[ℝ] ℝ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : MeasureTheory.IsStandardCZKernel K C₀ C δ) (hδ1 : δ ≤ 1) :
    IsVasinCZKernel (fun x y ↦ K x y 1) C₀ (max C (C₀ * (1 + 2 ^ d) * 2)) δ := by
  rw [MeasureTheory.isStandardCZKernel_iff] at hK
  rcases hK with ⟨_, hm, hδ0, hsize, _, hs₁⟩
  have hfinrank : (Module.finrank ℝ (RSpace d) : ℝ) = d := by simp
  have hm' : StronglyMeasurable (Function.uncurry fun x y ↦ K x y 1) :=
    (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_stronglyMeasurable hm
  have hsize' : ∀ x y, x ≠ y → |K x y 1| ≤ C₀ * dist x y ^ (-(d : ℝ)) := fun x y hxy ↦ by
    have h1 : |K x y 1| ≤ ‖K x y‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (K x y) (1 : ℝ)
    simpa [hfinrank] using h1.trans (hsize x y hxy)
  refine ⟨hm', hδ0, hδ1, hsize', fun x₁ x₂ y h ↦ ?_⟩
  rcases lt_or_eq_of_le h with hlt | heq
  · have h1 : |K x₁ y 1 - K x₂ y 1| ≤ ‖K x₂ y - K x₁ y‖ := by
      rw [abs_sub_comm, ← sub_apply]
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (K x₂ y - K x₁ y) (1 : ℝ)
    have h2 := hs₁ x₂ x₁ y (by rwa [dist_comm])
    rw [dist_comm x₂ x₁, hfinrank] at h2
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))
    exact_mod_cast le_max_left C (C₀ * (1 + 2 ^ d) * 2)
  · rcases eq_or_lt_of_le (dist_nonneg (x := x₁) (y := x₂)) with hd0 | hdpos
    · obtain rfl := dist_eq_zero.1 hd0.symm; simp [Real.zero_rpow hδ0.ne']
    · have hd1 : 0 < dist x₁ y := by linarith
      have hd2 : 0 < dist x₂ y := hdpos.trans_le (by linarith [dist_triangle x₁ x₂ y])
      have hpow2 : dist x₂ y ^ (-(d : ℝ)) ≤ 2 ^ d * dist x₁ y ^ (-(d : ℝ)) := by
        have h1 : dist x₂ y ^ (-(d : ℝ)) ≤ ((1 / 2 : ℝ) * dist x₁ y) ^ (-(d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [dist_triangle x₁ x₂ y])
            (neg_nonpos.2 (Nat.cast_nonneg d))
        rwa [Real.mul_rpow (by positivity) hd1.le, one_div, Real.inv_rpow zero_le_two,
          Real.rpow_neg zero_le_two, inv_inv, Real.rpow_natCast] at h1
      have hsum : |K x₁ y 1 - K x₂ y 1| ≤ (C₀ : ℝ) * (1 + 2 ^ d) * dist x₁ y ^ (-(d : ℝ)) := by
        calc |K x₁ y 1 - K x₂ y 1| ≤ |K x₁ y 1| + |K x₂ y 1| := abs_sub _ _
          _ ≤ C₀ * dist x₁ y ^ (-(d : ℝ)) + C₀ * (2 ^ d * dist x₁ y ^ (-(d : ℝ))) :=
              add_le_add (hsize' x₁ y (dist_pos.1 hd1))
                ((hsize' x₂ y (dist_pos.1 hd2)).trans (by gcongr))
          _ = (C₀ : ℝ) * (1 + 2 ^ d) * dist x₁ y ^ (-(d : ℝ)) := by ring
      have hscale : dist x₁ y ^ (-(d : ℝ)) ≤
          2 * (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ))) := by
        rw [show dist x₁ x₂ = (1 / 2 : ℝ) * dist x₁ y by linarith,
          Real.mul_rpow (by positivity) hd1.le, one_div, Real.inv_rpow zero_le_two, mul_assoc,
          ← Real.rpow_add hd1, show δ + -((d : ℝ) + δ) = -(d : ℝ) by ring]
        have h2d : (1 : ℝ) ≤ 2 * (2 ^ δ)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hδ1
        calc dist x₁ y ^ (-(d : ℝ)) = 1 * dist x₁ y ^ (-(d : ℝ)) := (one_mul _).symm
          _ ≤ (2 * (2 ^ δ)⁻¹) * dist x₁ y ^ (-(d : ℝ)) :=
              mul_le_mul_of_nonneg_right h2d (Real.rpow_nonneg hd1.le _)
          _ = 2 * ((2 ^ δ)⁻¹ * dist x₁ y ^ (-(d : ℝ))) := by ring
      have hle : ((C₀ * (1 + 2 ^ d) * 2 : ℝ≥0) : ℝ) ≤ max C (C₀ * (1 + 2 ^ d) * 2) := by
        exact_mod_cast le_max_right C _
      calc |K x₁ y 1 - K x₂ y 1|
          ≤ (C₀ : ℝ) * (1 + 2 ^ d) * (2 * (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ)))) :=
            hsum.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
        _ = ((C₀ * (1 + 2 ^ d) * 2 : ℝ≥0) : ℝ) *
              (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ))) := by push_cast; ring
        _ ≤ ((max C (C₀ * (1 + 2 ^ d) * 2) : ℝ≥0) : ℝ) *
              (dist x₁ x₂ ^ δ * dist x₁ y ^ (-((d : ℝ) + δ))) := by gcongr

/-- A bounded real-linear operator `T : L²(ℝ^d) → L²(ℝ^d)` is a Calderón–Zygmund operator
associated to a scalar kernel `K` in the sense of Vasin. -/
def IsVasinCZOperator {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) : Prop :=
  (∃ C₀ C δ, IsVasinCZKernel K C₀ C δ) ∧
    (∀ (f : L2Space d) (s : Set (RSpace d)), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, K x y * f y)

/-- Definitional unfolding of `IsVasinCZOperator`. -/
theorem isVasinCZOperator_def {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) :
    IsVasinCZOperator T K =
      ((∃ C₀ C δ, IsVasinCZKernel K C₀ C δ) ∧
        (∀ (f : L2Space d) (s : Set (RSpace d)), IsCompact s →
          (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, K x y * f y)) := rfl

@[simp, grind =]
theorem isVasinCZOperator_iff {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ} :
    IsVasinCZOperator T K ↔
      (∃ C₀ C δ, IsVasinCZKernel K C₀ C δ) ∧
        (∀ (f : L2Space d) (s : Set (RSpace d)), IsCompact s →
          (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, K x y * f y) := Iff.rfl

/-- The zero operator with the zero kernel is a Vasin Calderón–Zygmund operator. -/
theorem isVasinCZOperator_zero {d : ℕ} :
    IsVasinCZOperator (0 : L2Space d →L[ℝ] L2Space d) (0 : RSpace d → RSpace d → ℝ) := by
  refine ⟨⟨0, 0, 1, isVasinCZKernel_zero 0 0 zero_lt_one le_rfl⟩, fun _ _ _ _ ↦ ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (RSpace d))] with x hx _
  rw [zero_apply, hx]; simp

/-- Bridge from canonical `MeasureTheory.IsCalderonZygmundOperator` to `IsVasinCZOperator`. -/
theorem isVasinCZOperator_of_isCalderonZygmundOperator {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ →L[ℝ] ℝ}
    (hT : MeasureTheory.IsCalderonZygmundOperator T K)
    (hδ1 : ∀ C₀ C δ, MeasureTheory.IsStandardCZKernel K C₀ C δ → δ ≤ 1) :
    IsVasinCZOperator T (fun x y ↦ K x y 1) := by
  rw [MeasureTheory.isCalderonZygmundOperator_iff] at hT
  rcases hT with ⟨⟨C₀, C, δ, hK⟩, hrep, _⟩
  refine ⟨⟨C₀, _, δ, isVasinCZKernel_of_isStandardCZKernel hK (hδ1 C₀ C δ hK)⟩, fun f s hs hf ↦ ?_⟩
  rw [MeasureTheory.hasCZKernelRep_iff] at hrep
  filter_upwards [hrep f s hs hf] with x hx hxs
  rw [hx hxs]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hlin : K x y (f y) = f y • K x y 1 := by simpa using map_smul (K x y) (f y) (1 : ℝ)
  dsimp only; rw [hlin, smul_eq_mul, mul_comm]

/-! ### 2. Tail kernel integrability and localized operator $T_Q$ (`main.tex` §2.1) -/

section TailKernelEstimates

/-- Geometric dyadic-annulus kernel difference constant depending on dimension and Vasin kernel
parameters. -/
noncomputable def annulusKernelBoundConst (d : ℕ) (C₀ C : ℝ≥0) (δ : ℝ) : ℝ≥0 :=
  max ((C : ℝ) * Real.sqrt d ^ δ * (2 : ℝ) ^ d * (4 : ℝ) ^ d).toNNReal
    ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d *
      ((2 : ℝ) ^ δ) ^ ⌈2 * Real.sqrt d⌉₊).toNNReal

private lemma abs_sub_center_le_annulusKernelBoundConst {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {x y : RSpace d} (hx : x ∈ Q.toSet)
    {k : ℕ} (hy_not : y ∉ (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet) :
    |K x y - K Q.c y| ≤ annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k *
      (volume.real (Q.dilate (2 ^ (k + 2)) (by positivity)).toSet)⁻¹ := by
  set Rk := Q.dilate (2 ^ (k + 1)) (by positivity)
  set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
  have hδ0 : 0 < δ := hK.delta_pos; have hq : 0 < Q.ℓ := Q.ℓ_pos
  have hvol : volume.real Rk1.toSet = 2 ^ ((k + 2) * d) * Q.ℓ ^ d := by
    simp only [Rk1, Cube.volumeReal_toSet, Cube.dilate_ℓ, mul_pow, ← pow_mul]
  have hvol_pos : 0 < volume.real Rk1.toSet := by rw [hvol]; positivity
  have hdist_xy : (2 : ℝ) ^ k * (Q.ℓ / 2) ≤ dist x y := by
    have h1 := Cube.sub_one_mul_half_ℓ_le_dist_of_notMem_dilate (one_le_pow₀ one_le_two) hx hy_not
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two; rw [pow_succ']; linarith
    exact (mul_le_mul_of_nonneg_right hpow Q.half_ℓ_nonneg).trans (by simpa [Rk] using h1)
  have hdist_xy_pos : 0 < dist x y := lt_of_lt_of_le (by have := Q.half_ℓ_pos; positivity) hdist_xy
  have hdist_cy : (2 : ℝ) ^ (k + 1) * (Q.ℓ / 2) ≤ dist Q.c y := by
    simpa [Rk] using Cube.mul_half_ℓ_le_dist_center_of_notMem_dilate hy_not
  have hdist_cy_pos : 0 < dist Q.c y :=
    lt_of_lt_of_le (by have := Q.half_ℓ_pos; positivity) hdist_cy
  have hpow_split : (2 : ℝ) ^ ((k + 2) * d) = (2 : ℝ) ^ (k * d) * (4 : ℝ) ^ d := by
    calc (2 : ℝ) ^ ((k + 2) * d) = ((2 : ℝ) ^ (k + 2)) ^ d := by rw [pow_mul]
      _ = ((2 : ℝ) ^ k * 4) ^ d := by norm_num [pow_add]
      _ = (2 : ℝ) ^ (k * d) * (4 : ℝ) ^ d := by rw [mul_pow, pow_mul]
  have hbase_geom : ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) =
      (2 : ℝ) ^ d * (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, ← pow_mul, div_pow,
      hvol, hpow_split]; field_simp
  set k₀ : ℕ := ⌈2 * Real.sqrt d⌉₊
  by_cases hk : k₀ ≤ k
  · have h2dist : 2 * dist x Q.c ≤ dist x y := by
      have hxc := Cube.dist_center_le_of_mem hx
      have hk₀ : 2 * Real.sqrt d ≤ (k₀ : ℝ) := Nat.le_ceil _
      have hk_cast : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk
      have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      calc 2 * dist x Q.c ≤ (2 * Real.sqrt d) * (Q.ℓ / 2) := by linarith
        _ ≤ (2 : ℝ) ^ k * (Q.ℓ / 2) :=
            mul_le_mul_of_nonneg_right (hk₀.trans (hk_cast.trans hpow)) Q.half_ℓ_nonneg
        _ ≤ dist x y := hdist_xy
    have hxc_rpow : dist x Q.c ^ δ ≤ (Real.sqrt d) ^ δ * (Q.ℓ / 2) ^ δ := by
      rw [← Real.mul_rpow (Real.sqrt_nonneg d) Q.half_ℓ_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (Cube.dist_center_le_of_mem hx) hδ0.le
    have hxy_rpow : dist x y ^ (-((d : ℝ) + δ)) ≤
        ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-((d : ℝ) + δ)) :=
      Real.rpow_le_rpow_of_nonpos (by have := Q.half_ℓ_pos; positivity) hdist_xy
        (by linarith [hK.delta_pos, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have hgeom : (Real.sqrt d) ^ δ * (Q.ℓ / 2) ^ δ *
        ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-((d : ℝ) + δ)) =
        Real.sqrt d ^ δ * (2 : ℝ) ^ d * (4 : ℝ) ^ d *
          ((2 : ℝ) ^ (-δ)) ^ k * (volume.real Rk1.toSet)⁻¹ := by
      have hq2 : 0 < Q.ℓ / 2 := Q.half_ℓ_pos
      rw [show -((d : ℝ) + δ) = -δ + -(d : ℝ) by ring, Real.rpow_add (by positivity),
        Real.mul_rpow (by positivity) hq2.le, hbase_geom, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ) (-δ), Real.rpow_mul two_pos.le,
        Real.rpow_natCast]
      have hcancel : (Q.ℓ / 2) ^ δ * ((Q.ℓ / 2) ^ (-δ) * (2 : ℝ) ^ d) = (2 : ℝ) ^ d := by
        rw [← mul_assoc, ← Real.rpow_add hq2, add_neg_cancel, Real.rpow_zero, one_mul]
      calc Real.sqrt d ^ δ * (Q.ℓ / 2) ^ δ * (((2 : ℝ) ^ (-δ)) ^ k * (Q.ℓ / 2) ^ (-δ) *
              ((2 : ℝ) ^ d * (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹))
          = Real.sqrt d ^ δ * ((2 : ℝ) ^ (-δ)) ^ k *
              ((Q.ℓ / 2) ^ δ * ((Q.ℓ / 2) ^ (-δ) * (2 : ℝ) ^ d)) *
              (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹ := by ring
        _ = _ := by rw [hcancel]; ring
    refine (hK.abs_sub_le h2dist).trans ?_
    calc (C : ℝ) * (dist x Q.c ^ δ * dist x y ^ (-((d : ℝ) + δ)))
        ≤ (C : ℝ) * ((Real.sqrt d) ^ δ * (Q.ℓ / 2) ^ δ *
            ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-((d : ℝ) + δ))) := by gcongr
      _ = ((C : ℝ) * Real.sqrt d ^ δ * (2 : ℝ) ^ d * (4 : ℝ) ^ d) *
            ((2 : ℝ) ^ (-δ)) ^ k * (volume.real Rk1.toSet)⁻¹ := by rw [hgeom]; ring
      _ ≤ annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k *
            (volume.real Rk1.toSet)⁻¹ := by
          gcongr; exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  · push Not at hk; have hq2 : 0 < Q.ℓ / 2 := Q.half_ℓ_pos
    have h1 : |K x y| ≤ C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) :=
      (hK.abs_le (dist_pos.1 hdist_xy_pos)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hdist_xy (neg_nonpos.2 (Nat.cast_nonneg d)))
        C₀.coe_nonneg)
    have h2 : |K Q.c y| ≤ C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) :=
      (hK.abs_le (dist_pos.1 hdist_cy_pos)).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos (by positivity) hdist_cy
            (neg_nonpos.2 (Nat.cast_nonneg d))).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) hq2.le)
            (neg_nonpos.2 (Nat.cast_nonneg d)))) C₀.coe_nonneg)
    have hk_pow : (1 : ℝ) ≤ ((2 : ℝ) ^ δ) ^ k₀ * ((2 : ℝ) ^ (-δ)) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) k₀, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      refine Real.one_le_rpow one_le_two ?_
      have : (k : ℝ) ≤ k₀ := Nat.cast_le.2 hk.le; nlinarith
    calc |K x y - K Q.c y| ≤ |K x y| + |K Q.c y| := abs_sub _ _
      _ ≤ C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) +
            C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) := add_le_add h1 h2
      _ ≤ ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d) * 1 *
            (volume.real Rk1.toSet)⁻¹ := by
          rw [mul_one, hbase_geom]
          have : 0 ≤ (C₀ : ℝ) * (2 : ℝ) ^ d * (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹ := by
            positivity
          have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two; nlinarith
      _ ≤ ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d) *
            (((2 : ℝ) ^ δ) ^ k₀ * ((2 : ℝ) ^ (-δ)) ^ k) * (volume.real Rk1.toSet)⁻¹ := by gcongr
      _ = ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d * ((2 : ℝ) ^ δ) ^ k₀) *
            ((2 : ℝ) ^ (-δ)) ^ k * (volume.real Rk1.toSet)⁻¹ := by ring
      _ ≤ annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k *
            (volume.real Rk1.toSet)⁻¹ := by
          gcongr; exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_right _ _))

private lemma compl_dilate_two_subset_iUnion_annulus {d : ℕ} (Q : Cube d) :
    (Q.dilate 2 two_pos).toSetᶜ ⊆
      ⋃ k : ℕ, ((Q.dilate (2 ^ (k + 2)) (by positivity)).toSet \
        (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet) := by
  classical
  intro y hy
  have hex : ∃ m : ℕ, y ∈ (Q.dilate (2 ^ m) (by positivity)).toSet :=
    mem_iUnion.1 (eq_univ_iff_forall.1 Q.iUnion_dilate_two_pow_toSet y)
  let m := Nat.find hex
  have hm_mem : y ∈ (Q.dilate (2 ^ m) (by positivity)).toSet := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := fun h0 ↦ hy <| Q.toSet_subset_dilate_of_one_le two_pos one_le_two <| by
    have : Q.dilate ((2 : ℝ) ^ 0) (by positivity) = Q := by simp
    rwa [h0, this] at hm_mem
  have hm_ne1 : m ≠ 1 := fun h1 ↦ hy <| by
    have : Q.dilate ((2 : ℝ) ^ 1) (by positivity) = Q.dilate 2 two_pos := by ext <;> simp
    rwa [h1, this] at hm_mem
  refine mem_iUnion.2 ⟨m - 2, ?_, Nat.find_min hex (by omega : m - 2 + 1 < m)⟩
  rwa [show m - 2 + 2 = m by omega]

private lemma enorm_sub_center_le_annulus_volume {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {x y : RSpace d} (hx : x ∈ Q.toSet)
    {k : ℕ} (hy_not : y ∉ (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet) :
    ‖K x y - K Q.c y‖ₑ ≤
      ENNReal.ofReal (annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k) *
        (volume (Q.dilate (2 ^ (k + 2)) (by positivity)).toSet)⁻¹ := by
  set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
  rw [← ofReal_norm, Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal
    (abs_sub_center_le_annulusKernelBoundConst hK Q hx hy_not)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos, measureReal_def,
    ENNReal.ofReal_toReal Rk1.volume_toSet_ne_top]
  rw [measureReal_def]; exact ENNReal.toReal_pos Rk1.volume_toSet_ne_zero Rk1.volume_toSet_ne_top

/-- Uniform $L^1(\mathbb{R}^d \setminus 2Q)$ tail bound for `K x y - K Q.c y` when `x ∈ Q`. -/
theorem exists_setLIntegral_enorm_sub_center_compl_le {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ (Q : Cube d) {x : RSpace d}, x ∈ Q.toSet →
      ∫⁻ y in (Q.dilate 2 two_pos).toSetᶜ, ‖K x y - K Q.c y‖ₑ ∂volume ≤ M := by
  set B := annulusKernelBoundConst d C₀ C δ; set r : ℝ := (2 : ℝ) ^ (-δ)
  have hsum : Summable (fun k : ℕ ↦ (B : ℝ) * r ^ k) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hK.delta_pos))).mul_left (B : ℝ)
  set S : ℝ := ∑' k : ℕ, (B : ℝ) * r ^ k
  refine ⟨S.toNNReal + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one, fun Q {x} hx ↦ ?_⟩
  calc ∫⁻ y in (Q.dilate 2 two_pos).toSetᶜ, ‖K x y - K Q.c y‖ₑ ∂volume
      ≤ ∑' k : ℕ, ∫⁻ y in ((Q.dilate (2 ^ (k + 2)) (by positivity)).toSet \
          (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet), ‖K x y - K Q.c y‖ₑ ∂volume :=
        (lintegral_mono_set (compl_dilate_two_subset_iUnion_annulus Q)).trans
          (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((B : ℝ) * r ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        set Rk := Q.dilate (2 ^ (k + 1)) (by positivity)
        set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
        calc ∫⁻ y in Rk1.toSet \ Rk.toSet, ‖K x y - K Q.c y‖ₑ ∂volume
            ≤ ∫⁻ _ in Rk1.toSet,
                ENNReal.ofReal ((B : ℝ) * r ^ k) * (volume Rk1.toSet)⁻¹ ∂volume :=
              (setLIntegral_mono' (Rk1.measurableSet_toSet.diff Rk.measurableSet_toSet)
                fun _ hy ↦ enorm_sub_center_le_annulus_volume hK Q hx hy.2).trans
                (lintegral_mono_set sdiff_subset)
          _ = ENNReal.ofReal ((B : ℝ) * r ^ k) := by
              rw [setLIntegral_const, mul_assoc,
                ENNReal.inv_mul_cancel Rk1.volume_toSet_ne_zero Rk1.volume_toSet_ne_top, mul_one]
    _ = ENNReal.ofReal S := (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm
    _ ≤ ((S.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
        have h1 : S ≤ (S.toNNReal : ℝ) := Real.le_coe_toNNReal S; push_cast; linarith

private lemma exists_setLIntegral_enorm_sub_center_mul_sub_cubeAvg_le {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      ∀ (Q : Cube d) {x : RSpace d}, x ∈ Q.toSet →
        ∫⁻ y in (Q.dilate 2 two_pos).toSetᶜ,
          ‖K x y - K Q.c y‖ₑ * ‖f y - cubeAvg f (Q.dilate 2 two_pos)‖ₑ ∂volume ≤
          M * cubeBMOSeminorm f := by
  set B := annulusKernelBoundConst d C₀ C δ; set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hK.delta_pos)
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr_nonneg] using hr_lt
  have hsum : Summable (fun k : ℕ ↦ (B : ℝ) * (2 + 2 * 2 ^ d * ((k : ℝ) + 1)) * r ^ k) := by
    convert ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left
      ((B : ℝ) * (2 + 2 * 2 ^ d))).add ((hasSum_coe_mul_geometric_of_norm_lt_one
      hr_norm).summable.mul_left ((B : ℝ) * (2 * 2 ^ d))) using 1; ext k; ring
  set S : ℝ := ∑' k : ℕ, (B : ℝ) * (2 + 2 * 2 ^ d * ((k : ℝ) + 1)) * r ^ k
  refine ⟨S.toNNReal + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one, fun {f} hf Q {x} hx ↦ ?_⟩
  set Q₂ := Q.dilate 2 two_pos
  calc ∫⁻ y in Q₂.toSetᶜ, ‖K x y - K Q.c y‖ₑ * ‖f y - cubeAvg f Q₂‖ₑ ∂volume
      ≤ ∑' k : ℕ, ∫⁻ y in ((Q.dilate (2 ^ (k + 2)) (by positivity)).toSet \
          (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet),
          ‖K x y - K Q.c y‖ₑ * ‖f y - cubeAvg f Q₂‖ₑ ∂volume :=
        (lintegral_mono_set (compl_dilate_two_subset_iUnion_annulus Q)).trans
          (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((B : ℝ) * (2 + 2 * 2 ^ d * ((k : ℝ) + 1)) * r ^ k) *
          cubeBMOSeminorm f := by
        refine tsum_le_tsum fun k ↦ ?_
        set Rk := Q.dilate (2 ^ (k + 1)) (by positivity)
        set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
        have hRk1_eq : Rk1 = Q₂.dilate (2 ^ (k + 1)) (by positivity) := by
          ext <;> simp [Rk1, Q₂, Cube.dilate_c, Cube.dilate_ℓ]; ring
        have havg_Rk1 : ⨍⁻ y in Rk1.toSet, ‖f y - cubeAvg f Q₂‖ₑ ∂volume ≤
            (2 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ)) * cubeBMOSeminorm f := by
          calc ⨍⁻ y in Rk1.toSet, ‖f y - cubeAvg f Q₂‖ₑ ∂volume
              ≤ ⨍⁻ y in Rk1.toSet, (‖f y - cubeAvg f Rk1‖ₑ + ‖cubeAvg f Rk1 - cubeAvg f Q₂‖ₑ)
                  ∂volume := setLAverage_mono_ae Rk1.toSet (.of_forall fun y ↦ by
                    simpa using eNorm_add_le (f y - cubeAvg f Rk1) (cubeAvg f Rk1 - cubeAvg f Q₂))
            _ = (⨍⁻ y in Rk1.toSet, ‖f y - cubeAvg f Rk1‖ₑ ∂volume) +
                  ‖cubeAvg f Rk1 - cubeAvg f Q₂‖ₑ := by
                rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
                  ENNReal.add_div, ENNReal.mul_div_cancel_right Rk1.volume_toSet_ne_zero
                    Rk1.volume_toSet_ne_top, ← setLAverage_eq]
            _ ≤ 2 * cubeOsc f Rk1 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ) * cubeBMOSeminorm f := by
                refine add_le_add
                  (setLAverage_sub_cubeAvg_le_two_mul_cubeOsc (hf.integrableOn_cube Rk1)) ?_
                rw [eNorm_sub_rev, hRk1_eq]
                exact enorm_cubeAvg_sub_dilate_two_pow_le hf.1 Q₂ (k + 1)
            _ ≤ (2 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ)) * cubeBMOSeminorm f := by
                have := cubeOsc_le_cubeBMOSeminorm f Rk1
                calc 2 * cubeOsc f Rk1 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ) * cubeBMOSeminorm f
                    ≤ 2 * cubeBMOSeminorm f +
                        (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ) * cubeBMOSeminorm f := by gcongr
                  _ = (2 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ)) * cubeBMOSeminorm f := by ring
        calc ∫⁻ y in Rk1.toSet \ Rk.toSet, ‖K x y - K Q.c y‖ₑ * ‖f y - cubeAvg f Q₂‖ₑ ∂volume
            ≤ ∫⁻ y in Rk1.toSet, (ENNReal.ofReal ((B : ℝ) * r ^ k) * (volume Rk1.toSet)⁻¹) *
                ‖f y - cubeAvg f Q₂‖ₑ ∂volume :=
              (setLIntegral_mono' (Rk1.measurableSet_toSet.diff Rk.measurableSet_toSet) fun _ hy ↦
                mul_le_mul_left (enorm_sub_center_le_annulus_volume hK Q hx hy.2) _).trans
                (lintegral_mono_set sdiff_subset)
          _ = ENNReal.ofReal ((B : ℝ) * r ^ k) *
                ⨍⁻ y in Rk1.toSet, ‖f y - cubeAvg f Q₂‖ₑ ∂volume := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (ENNReal.inv_ne_top.2 Rk1.volume_toSet_ne_zero)), mul_assoc, setLAverage_eq,
                div_eq_mul_inv, mul_comm (volume Rk1.toSet)⁻¹]
          _ ≤ ENNReal.ofReal ((B : ℝ) * r ^ k) *
                ((2 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ)) * cubeBMOSeminorm f) := by gcongr
          _ = ENNReal.ofReal ((B : ℝ) * (2 + 2 * 2 ^ d * ((k : ℝ) + 1)) * r ^ k) *
                cubeBMOSeminorm f := by
              rw [← mul_assoc]; congr 1
              have hcast : ((2 + (2 * 2 ^ d : ℝ≥0) * (k + 1 : ℕ) : ℝ≥0∞)) =
                  ENNReal.ofReal (2 + 2 * 2 ^ d * ((k : ℝ) + 1)) := by norm_cast
              rw [hcast, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal S * cubeBMOSeminorm f := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    _ ≤ ((S.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * cubeBMOSeminorm f := by
        refine mul_le_mul_left ?_ _; rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : S ≤ (S.toNNReal : ℝ) := Real.le_coe_toNNReal S; push_cast; linarith

/-- Tail integrability of `(K x y - K Q.c y) * g y` outside `2Q` for `g ∈ BMO` and `x ∈ Q`. -/
theorem integrableOn_sub_center_mul_of_memCubeBMO {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    {g : RSpace d → ℝ} (hg : MemCubeBMO g) (Q : Cube d) {x : RSpace d} (hx : x ∈ Q.toSet) :
    IntegrableOn (fun y ↦ (K x y - K Q.c y) * g y) (Q.dilate 2 two_pos).toSetᶜ volume := by
  set Q₂ := Q.dilate 2 two_pos
  obtain ⟨M_tail, _, htail⟩ := exists_setLIntegral_enorm_sub_center_compl_le hK
  obtain ⟨M_bmo, _, hbmo⟩ := exists_setLIntegral_enorm_sub_center_mul_sub_cubeAvg_le hK
  have hsub_m := (hK.stronglyMeasurable_left x).sub (hK.stronglyMeasurable_left Q.c)
  refine ⟨(hsub_m.aestronglyMeasurable.mul hg.1.aestronglyMeasurable).restrict, ?_⟩
  have hlint : ∫⁻ y in Q₂.toSetᶜ, ‖(K x y - K Q.c y) * g y‖ₑ ∂volume ≤
      M_bmo * cubeBMOSeminorm g + M_tail * ‖cubeAvg g Q₂‖ₑ := by
    calc ∫⁻ y in Q₂.toSetᶜ, ‖(K x y - K Q.c y) * g y‖ₑ ∂volume
        ≤ ∫⁻ y in Q₂.toSetᶜ, (‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g Q₂‖ₑ +
            ‖K x y - K Q.c y‖ₑ * ‖cubeAvg g Q₂‖ₑ) ∂volume :=
          lintegral_mono fun y ↦ by
            rw [eNorm_mul, ← mul_add]; exact mul_le_mul_right
              (by simpa using eNorm_add_le (g y - cubeAvg g Q₂) (cubeAvg g Q₂)) _
      _ = (∫⁻ y in Q₂.toSetᶜ, ‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g Q₂‖ₑ ∂volume) +
            (∫⁻ y in Q₂.toSetᶜ, ‖K x y - K Q.c y‖ₑ * ‖cubeAvg g Q₂‖ₑ ∂volume) :=
          lintegral_add_left' ((hsub_m.aestronglyMeasurable.eNorm.mul
            (hg.1.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm).restrict) _
      _ ≤ M_bmo * cubeBMOSeminorm g + M_tail * ‖cubeAvg g Q₂‖ₑ := by
          refine add_le_add (hbmo hg Q hx) ?_
          rw [lintegral_mul_const' _ _ eNorm_ne_top]; exact mul_le_mul_left (htail Q hx) _
  exact hlint.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hg.2,
    ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top⟩)

private lemma memLp_two_indicator_compl_dilate_two_kernel {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {x : RSpace d} (hx : x ∈ Q.toSet) :
    MemLp ((Q.dilate 2 two_pos).toSetᶜ.indicator (fun y ↦ K x y))
      2 (volume : Measure (RSpace d)) := by
  set Q₂ := Q.dilate 2 two_pos
  have hmeas : AEStronglyMeasurable (Q₂.toSetᶜ.indicator (fun y ↦ K x y)) volume :=
    (hK.stronglyMeasurable_left x).aestronglyMeasurable.indicator Q₂.measurableSet_toSet.compl
  have hlt : eLpNorm (Q₂.toSetᶜ.indicator (fun y ↦ K x y)) 2 volume < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (ne_of_lt ?_)
    rcases eq_or_ne d 0 with rfl | hd
    · have hcompl_empty : Q₂.toSetᶜ = ∅ := by ext y; simp [Cube.mem_toSet]
      simp [hcompl_empty]
    · have : NeZero d := ⟨hd⟩
      set r₀ : ℝ := Q.ℓ / 4; have hr₀ : 0 < r₀ := div_pos Q.ℓ_pos (by norm_num)
      have hsub : Q₂.toSetᶜ ⊆ {y | r₀ < dist y x} := fun y hy ↦ by
        simp only [mem_compl_iff] at hy
        have hsep := Cube.half_ℓ_le_dist_of_notMem_dilate_two hx hy
        rw [dist_comm] at hsep; simp only [mem_ofPred_eq, r₀]; linarith [Q.ℓ_pos]
      have hgrowth : ∀ r : ℝ, r₀ < r →
          (volume : Measure (RSpace d)) (ball x r) ≤
            volume (ball (0 : RSpace d) 1) * ENNReal.ofReal (r ^ (d : ℝ)) := fun r hr ↦ by
        rw [Measure.addHaar_ball volume x (hr₀.trans hr).le, Real.rpow_natCast, mul_comm,
          finrank_euclideanSpace_fin]
      have hn : (d : ℝ) < ((2 * d : ℕ) : ℝ) := by
        have : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d); push_cast; linarith
      have htail_lt : ∫⁻ y in {y | r₀ < dist y x},
          ENNReal.ofReal (dist y x ^ (-((2 * d : ℕ) : ℝ))) ∂volume < ∞ :=
        (TauCeti.setLIntegral_ofReal_dist_rpow_neg_le hgrowth hn hr₀).trans_lt
          (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
      have hS_m : MeasurableSet {y : RSpace d | r₀ < dist y x} :=
        measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
      refine (?_ : _ ≤ ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∫⁻ y in {y | r₀ < dist y x},
          ENNReal.ofReal (dist y x ^ (-((2 * d : ℕ) : ℝ))) ∂volume).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail_lt)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS_m]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ Q₂.toSetᶜ
      · have hyd : r₀ < dist y x := hsub hy
        rw [indicator_of_mem hy, indicator_of_mem hyd, ← ofReal_norm, ENNReal.toReal_ofNat,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ← ENNReal.ofReal_mul (sq_nonneg _), Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxy : x ≠ y := fun hxy ↦ by rw [hxy, dist_self] at hyd; linarith
        have hsz := hK.abs_le hxy; rw [dist_comm] at hsz
        have hsq := mul_le_mul hsz hsz (abs_nonneg _) (by positivity)
        rw [← sq, mul_mul_mul_comm, ← sq, ← Real.rpow_add (hr₀.trans hyd),
          show -(d : ℝ) + -(d : ℝ) = -((2 * d : ℕ) : ℝ) by push_cast; ring] at hsq
        simpa using hsq
      · simp [hy]
  rw [memLp_iff]; exact hlt

/-- Tail integrability of `K x y * f y` outside `2Q` for `f ∈ L²(ℝ^d)` and `x ∈ Q`. -/
theorem integrableOn_kernel_mul_coeFn_compl {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {x : RSpace d} (hx : x ∈ Q.toSet) (f : L2Space d) :
    IntegrableOn (fun y ↦ K x y * f y) (Q.dilate 2 two_pos).toSetᶜ volume := by
  set Q₂ := Q.dilate 2 two_pos
  have hcongr : (fun y ↦ Q₂.toSetᶜ.indicator (fun z ↦ K x z) y * f y) =ᵐ[volume]
      Q₂.toSetᶜ.indicator (fun y ↦ K x y * f y) :=
    .of_forall fun y ↦ by by_cases hy : y ∈ Q₂.toSetᶜ <;> simp [hy]
  have hint := ((memLp_two_indicator_compl_dilate_two_kernel hK Q hx).integrable_mul
    (Lp.memLp f)).congr hcongr
  rwa [integrable_indicator_iff Q₂.measurableSet_toSet.compl] at hint

end TailKernelEstimates

/-- Auxiliary $L^2(\mathbb{R}^d)$ element representing $f \mathbf{1}_{2Q}$ when $f \in L^2(2Q)$,
and $0$ otherwise. -/
noncomputable def indicatorTwoCubeLp {d : ℕ} (Q : Cube d) (f : RSpace d → ℝ) : L2Space d := by
  classical
  exact if hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet) then
    ((memLp_indicator_iff_restrict (Q.dilate 2 two_pos).measurableSet_toSet.nullMeasurableSet).2
      hf).toLp ((Q.dilate 2 two_pos).toSet.indicator f)
  else 0

section IndicatorTwoCubeLp
variable {d : ℕ}

/-- Unfolding of `indicatorTwoCubeLp Q f` when `f` lies in `L²(2Q)`. -/
theorem indicatorTwoCubeLp_of_memLp {Q : Cube d} {f : RSpace d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    indicatorTwoCubeLp Q f =
      ((memLp_indicator_iff_restrict (Q.dilate 2 two_pos).measurableSet_toSet.nullMeasurableSet).2
        hf).toLp ((Q.dilate 2 two_pos).toSet.indicator f) := by
  classical
  unfold indicatorTwoCubeLp
  split_ifs with h
  · rfl
  · exact absurd hf h

/-- Almost-everywhere representative of `indicatorTwoCubeLp Q f` when `f ∈ L²(2Q)`. -/
theorem coeFn_indicatorTwoCubeLp {Q : Cube d} {f : RSpace d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    (indicatorTwoCubeLp Q f : RSpace d → ℝ) =ᵐ[volume] (Q.dilate 2 two_pos).toSet.indicator f := by
  rw [indicatorTwoCubeLp_of_memLp hf]; exact MemLp.coeFn_toLp _

private lemma eLpNorm_indicatorTwoCubeLp {Q : Cube d} {f : RSpace d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    eLpNorm (indicatorTwoCubeLp Q f) 2 volume =
      eLpNorm f 2 (volume.restrict (Q.dilate 2 two_pos).toSet) := by
  rw [indicatorTwoCubeLp_of_memLp hf, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
    eLpNorm_indicator_eq_eLpNorm_restrict
      (Q.dilate 2 two_pos).measurableSet_toSet.nullMeasurableSet]

/-- Additivity of `indicatorTwoCubeLp Q` on `L²(2Q)` functions. -/
theorem indicatorTwoCubeLp_add {Q : Cube d} {f g : RSpace d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet))
    (hg : MemLp g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    indicatorTwoCubeLp Q (f + g) = indicatorTwoCubeLp Q f + indicatorTwoCubeLp Q g := by
  apply Lp.ext
  filter_upwards [coeFn_indicatorTwoCubeLp (hf.add hg),
    Lp.coeFn_add (indicatorTwoCubeLp Q f) (indicatorTwoCubeLp Q g),
    coeFn_indicatorTwoCubeLp hf, coeFn_indicatorTwoCubeLp hg] with x hfg hadd hf' hg'
  rw [hfg, hadd, Pi.add_apply, hf', hg']
  by_cases hx : x ∈ (Q.dilate 2 two_pos).toSet <;> simp [hx]

/-- Subtraction law for `indicatorTwoCubeLp Q` on `L²(2Q)` functions. -/
theorem indicatorTwoCubeLp_sub {Q : Cube d} {f g : RSpace d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet))
    (hg : MemLp g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    indicatorTwoCubeLp Q (f - g) = indicatorTwoCubeLp Q f - indicatorTwoCubeLp Q g := by
  apply Lp.ext
  filter_upwards [coeFn_indicatorTwoCubeLp (hf.sub hg),
    Lp.coeFn_sub (indicatorTwoCubeLp Q f) (indicatorTwoCubeLp Q g),
    coeFn_indicatorTwoCubeLp hf, coeFn_indicatorTwoCubeLp hg] with x hfg hsub hf' hg'
  rw [hfg, hsub, Pi.sub_apply, hf', hg']
  by_cases hx : x ∈ (Q.dilate 2 two_pos).toSet <;> simp [hx]

/-- Scalar multiplication law for `indicatorTwoCubeLp Q` on `L²(2Q)` functions. -/
theorem indicatorTwoCubeLp_const_smul {Q : Cube d} (c : ℝ) {f : RSpace d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    indicatorTwoCubeLp Q (c • f) = c • indicatorTwoCubeLp Q f := by
  apply Lp.ext
  filter_upwards [coeFn_indicatorTwoCubeLp (hf.const_smul c),
    Lp.coeFn_smul c (indicatorTwoCubeLp Q f), coeFn_indicatorTwoCubeLp hf] with x hcf hsmul hf'
  rw [hcf, hsmul, Pi.smul_apply, hf']
  by_cases hx : x ∈ (Q.dilate 2 two_pos).toSet <;> simp [hx]
end IndicatorTwoCubeLp

/-- The off-double tail integral $\int_{\mathbb{R}^d \setminus 2Q} (K(x, y) - K(c, y)) g(y)\,dy$
appearing in the localized Calderón–Zygmund operator $T_Q$. -/
noncomputable def localCZTail {d : ℕ}
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (g : RSpace d → ℝ) (x : RSpace d) : ℝ :=
  ∫ y in (Q.dilate 2 two_pos).toSetᶜ, (K x y - K Q.c y) * g y

/-- Definitional unfolding of `localCZTail`. -/
theorem localCZTail_def {d : ℕ}
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (g : RSpace d → ℝ) (x : RSpace d) :
    localCZTail K Q g x = ∫ y in (Q.dilate 2 two_pos).toSetᶜ, (K x y - K Q.c y) * g y := rfl

/-- The localized Calderón–Zygmund operator
$T_Q f(x) = T(f \mathbf{1}_{2Q})(x) + \int_{\mathbb{R}^d \setminus 2Q} (K(x, y) - K(c, y)) f(y)\,dy$
defined on $L^2_{\mathrm{loc}}(\mathbb{R}^d)$ functions with suitable tail decay. -/
noncomputable def localCZBounded {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (f : RSpace d → ℝ) (x : RSpace d) : ℝ :=
  (T (indicatorTwoCubeLp Q f)) x + localCZTail K Q f x

/-- Definitional unfolding of `localCZBounded`. -/
theorem localCZBounded_def {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (f : RSpace d → ℝ) (x : RSpace d) :
    localCZBounded T K Q f x = (T (indicatorTwoCubeLp Q f)) x + localCZTail K Q f x := rfl

section LocalCZBoundedBounds

/-- Scaling relation `(volume (2Q))^(1/2) = 2^(d/2) * (volume Q)^(1/2)`. -/
theorem enorm_volume_dilate_two_rpow_half {d : ℕ} (Q : Cube d) :
    (volume (Q.dilate 2 two_pos).toSet) ^ ((1 : ℝ) / 2) =
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) * (volume Q.toSet) ^ ((1 : ℝ) / 2) := by
  rw [Q.volume_dilate_toSet two_pos, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_pow zero_le_two, ← ENNReal.rpow_natCast (ENNReal.ofReal 2) d,
    ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity), mul_one_div]

/-- Coercion of `(2 : ℝ) ^ (d / 2)` from `ENNReal.ofReal` to `ℝ≥0`. -/
theorem ofReal_two_rpow_half_eq_nnreal {d : ℕ} :
    ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) = (((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ((2 : ℝ) ^ ((d : ℝ) / 2)) (by positivity)]

private lemma setLAverage_coeFn_T_indicator_le {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (Q : Cube d) {g : RSpace d → ℝ}
    (hg2 : MemLp g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    ⨍⁻ x in Q.toSet, ‖(T (indicatorTwoCubeLp Q g)) x‖ₑ ∂volume ≤
      (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
        (‖T‖ₑ * eLpNorm g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) := by
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := (T (indicatorTwoCubeLp Q g) : RSpace d → ℝ))
    (μ := volume.restrict Q.toSet) (p := 1) (q := 2) one_le_two zero_lt_one
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one, Measure.restrict_apply_univ] at h12
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h12
  rw [setLAverage_eq, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _).restrict,
    ENNReal.div_le_iff Q.volume_toSet_ne_zero Q.volume_toSet_ne_top]
  have hvol_pow : (volume Q.toSet) ^ (-(1 : ℝ) / 2) * volume Q.toSet =
      (volume Q.toSet) ^ ((1 : ℝ) / 2) := by
    calc (volume Q.toSet) ^ (-(1 : ℝ) / 2) * volume Q.toSet
        = (volume Q.toSet) ^ (-(1 : ℝ) / 2) * (volume Q.toSet) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ = (volume Q.toSet) ^ ((1 : ℝ) / 2) := by
          rw [← ENNReal.rpow_add _ _ Q.volume_toSet_ne_zero Q.volume_toSet_ne_top]
          congr 1; norm_num
  calc eLpNorm (T (indicatorTwoCubeLp Q g) : RSpace d → ℝ) 1 (volume.restrict Q.toSet)
      ≤ eLpNorm (T (indicatorTwoCubeLp Q g)) 2 volume * (volume Q.toSet) ^ ((1 : ℝ) / 2) :=
        h12.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    _ ≤ (‖T‖ₑ * eLpNorm (indicatorTwoCubeLp Q g) 2 volume) *
          (volume Q.toSet) ^ ((1 : ℝ) / 2) := by
        gcongr; simpa [Lp.eNorm_def] using T.le_opENorm (indicatorTwoCubeLp Q g)
    _ = (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
          (‖T‖ₑ * eLpNorm g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) *
          volume Q.toSet := by rw [eLpNorm_indicatorTwoCubeLp hg2, ← hvol_pow]; ring

/-- Cube $L^1$ average bound for `localCZBounded T K Q g` on `Q` for `g ∈ L²(2Q)`. -/
theorem setLAverage_localCZBounded_le {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) {g : RSpace d → ℝ}
    (hg2 : MemLp g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) :
    ⨍⁻ x in Q.toSet, ‖localCZBounded T K Q g x‖ₑ ∂volume ≤
      (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
        (‖T‖ₑ * eLpNorm g 2 (volume.restrict (Q.dilate 2 two_pos).toSet)) +
      (⨍⁻ x in Q.toSet, ‖localCZTail K Q g x‖ₑ ∂volume) := by
  calc ⨍⁻ x in Q.toSet, ‖localCZBounded T K Q g x‖ₑ ∂volume
      ≤ (⨍⁻ x in Q.toSet, ‖(T (indicatorTwoCubeLp Q g)) x‖ₑ ∂volume) +
          (⨍⁻ x in Q.toSet, ‖localCZTail K Q g x‖ₑ ∂volume) := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div]
        refine ENNReal.div_le_div_right ?_ _
        rw [← lintegral_add_left' (Lp.aestronglyMeasurable _).restrict.eNorm]
        exact setLIntegral_mono' Q.measurableSet_toSet fun x _ ↦ eNorm_add_le _ _
    _ ≤ _ := by gcongr; exact setLAverage_coeFn_T_indicator_le T Q hg2

/-- **Uniform $L^\infty \to \mathrm{BMO}$ bound for $T_Q$ (`main.tex` §2.1)**. -/
theorem exists_cubeOsc_localCZBounded_le_eLpNorm_top {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Q : Cube d) (f : RSpace d → ℝ),
      MemLp f ∞ volume → cubeOsc (localCZBounded T K Q f) Q ≤ C * eLpNorm f ∞ volume := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, _⟩
  obtain ⟨M_tail, _, htail_bound⟩ := exists_setLIntegral_enorm_sub_center_compl_le hK
  let C_op : ℝ≥0 := ‖T‖₊ * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal + M_tail
  refine ⟨C_op + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one, fun Q f hf ↦ ?_⟩
  set Q₂ := Q.dilate 2 two_pos
  have hf2 : MemLp f 2 (volume.restrict Q₂.toSet) := by
    have : IsFiniteMeasure (volume.restrict Q₂.toSet) :=
      isFiniteMeasure_restrict.2 Q₂.volume_toSet_ne_top
    exact (hf.restrict Q₂.toSet).mono_exponent le_top
  have htail_pt : ∀ x ∈ Q.toSet, ‖localCZTail K Q f x‖ₑ ≤ M_tail * eLpNorm f ∞ volume :=
    fun x hx ↦ by
      calc ‖localCZTail K Q f x‖ₑ
          ≤ ∫⁻ y in Q₂.toSetᶜ, ‖K x y - K Q.c y‖ₑ * eLpNorm f ∞ volume ∂volume := by
            refine ((eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun y ↦ eNorm_mul _ _)).trans (lintegral_mono_ae ?_)
            filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f))] with y hy
            exact mul_le_mul_right (hy.trans eLpNormEssSup_le_eLpNorm_top) _
        _ ≤ M_tail * eLpNorm f ∞ volume := by
            rw [lintegral_mul_const' _ _ hf.eLpNorm_ne_top]; gcongr; exact htail_bound Q hx
  have havg_tail :
      ⨍⁻ x in Q.toSet, ‖localCZTail K Q f x‖ₑ ∂volume ≤ M_tail * eLpNorm f ∞ volume := by
    rw [setLAverage_eq, ENNReal.div_le_iff Q.volume_toSet_ne_zero Q.volume_toSet_ne_top]
    exact (setLIntegral_mono' Q.measurableSet_toSet htail_pt).trans_eq (setLIntegral_const _ _)
  have h2_top : eLpNorm f 2 (volume.restrict Q₂.toSet) ≤
      eLpNorm f ∞ volume * (volume Q₂.toSet) ^ ((1 : ℝ) / 2) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict Q₂.toSet)
      (f := f) (p := 2) (q := ∞) le_top (by norm_num)
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero,
      Measure.restrict_apply_univ] at h1
    exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  refine (cubeOsc_le _ Q 0).trans ?_; simp only [sub_zero]
  calc ⨍⁻ x in Q.toSet, ‖localCZBounded T K Q f x‖ₑ ∂volume
      ≤ (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
          (‖T‖ₑ * (eLpNorm f ∞ volume * (volume Q₂.toSet) ^ ((1 : ℝ) / 2))) +
          M_tail * eLpNorm f ∞ volume :=
        (setLAverage_localCZBounded_le T K Q hf2).trans (by gcongr)
    _ = ((‖T‖₊ * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal : ℝ≥0) : ℝ≥0∞) * eLpNorm f ∞ volume +
          M_tail * eLpNorm f ∞ volume := by
        congr 1
        calc (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
              (‖T‖ₑ * (eLpNorm f ∞ volume * (volume Q₂.toSet) ^ ((1 : ℝ) / 2)))
            = ‖T‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) * eLpNorm f ∞ volume *
                ((volume Q.toSet) ^ (-(1 : ℝ) / 2) * (volume Q.toSet) ^ ((1 : ℝ) / 2)) := by
              rw [enorm_volume_dilate_two_rpow_half Q]; ring
          _ = _ := by
              rw [← ENNReal.rpow_add _ _ Q.volume_toSet_ne_zero Q.volume_toSet_ne_top,
                show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, ENNReal.rpow_zero, mul_one,
                eNorm_eq_nnNorm, ofReal_two_rpow_half_eq_nnreal, ENNReal.coe_mul]
    _ ≤ ((C_op + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f ∞ volume := by
        rw [← add_mul, ← ENNReal.coe_add]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_self_add : C_op ≤ C_op + 1)) _

private lemma eventually_mem_sdiff_interior_dilate_two {d : ℕ} (Q : Cube d)
    {y : RSpace d} (hy2 : y ∈ (Q.dilate 2 two_pos).toSetᶜ) :
    ∀ᶠ k : ℕ in atTop,
      y ∈ (Q.dilate ((k : ℝ) + 3) (by positivity)).toSet \
        interior (Q.dilate 2 two_pos).toSet := by
  have hy_not_int : y ∉ interior (Q.dilate 2 two_pos).toSet := fun h ↦ hy2 (interior_subset h)
  obtain ⟨m, hm⟩ := mem_iUnion.1 (eq_univ_iff_forall.1 Q.iUnion_dilate_two_pow_toSet y)
  have h2m : (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) + 3 := by
    have : (2 : ℝ) ^ m ≤ (2 ^ m : ℕ) := by norm_cast
    linarith
  have hN : y ∈ (Q.dilate (((2 ^ m : ℕ) : ℝ) + 3) (by positivity)).toSet :=
    Q.dilate_mono (by positivity) (by positivity) h2m hm
  refine eventually_atTop.2 ⟨2 ^ m, fun k hk ↦ ⟨Q.dilate_mono (by positivity) (by positivity)
    (by have : ((2 ^ m : ℕ) : ℝ) ≤ k := Nat.cast_le.2 hk; linarith) hN, hy_not_int⟩⟩

/-- Almost-everywhere representation of `localCZBounded T K Q f` on `Q` for `f ∈ L²(ℝ^d)`. -/
theorem ae_localCZBounded_eq_sub_integral {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) (f : L2Space d) :
    ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded T K Q f x =
        (T f : RSpace d → ℝ) x - ∫ y in (Q.dilate 2 two_pos).toSetᶜ, K Q.c y * f y := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  set Q₂ := Q.dilate 2 two_pos
  have hf2 : MemLp (f : RSpace d → ℝ) 2 (volume.restrict Q₂.toSet) := (Lp.memLp f).restrict Q₂.toSet
  have hg2 : MemLp (Q₂.toSetᶜ.indicator (f : RSpace d → ℝ)) 2 volume :=
    (Lp.memLp f).indicator Q₂.measurableSet_toSet.compl.nullMeasurableSet
  let gLp : L2Space d := hg2.toLp (Q₂.toSetᶜ.indicator f)
  have hgLp_ae : (gLp : RSpace d → ℝ) =ᵐ[volume] Q₂.toSetᶜ.indicator f := hg2.coeFn_toLp
  have hf_split : f = indicatorTwoCubeLp Q f + gLp := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (indicatorTwoCubeLp Q f) gLp,
      coeFn_indicatorTwoCubeLp hf2, hgLp_ae] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]; dsimp only [Q₂]
    by_cases hx : x ∈ (Q.dilate 2 two_pos).toSet <;> simp [hx]
  let s : ℕ → Set (RSpace d) := fun k ↦
    (Q.dilate ((k : ℝ) + 3) (by positivity)).toSet \ interior Q₂.toSet
  have hs_comp : ∀ k, IsCompact (s k) := fun k ↦
    (Q.dilate ((k : ℝ) + 3) (by positivity)).isCompact_toSet.diff isOpen_interior
  have hs_meas : ∀ k, MeasurableSet (s k) := fun k ↦ (hs_comp k).measurableSet
  have hQ_not_s : ∀ k, ∀ x ∈ Q.toSet, x ∉ s k := fun k x hx hxs ↦
    hxs.2 (Q.toSet_subset_interior_dilate_of_one_lt two_pos one_lt_two hx)
  let gSeq : ℕ → L2Space d := fun k ↦
    ((Lp.memLp f).indicator ((hs_meas k).inter Q₂.measurableSet_toSet.compl).nullMeasurableSet).toLp
      ((s k ∩ Q₂.toSetᶜ).indicator f)
  have hgSeq_ae : ∀ k, (gSeq k : RSpace d → ℝ) =ᵐ[volume] (s k ∩ Q₂.toSetᶜ).indicator f :=
    fun _ ↦ MemLp.coeFn_toLp _
  have hgSeq_tendsto : Tendsto gSeq atTop (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ∫ y, ‖((gSeq k - gLp : L2Space d) : RSpace d → ℝ) y‖ ^ 2)
        atTop (𝓝 0) := by
      have heq : ∀ k, ∫ y, ‖((gSeq k - gLp : L2Space d) : RSpace d → ℝ) y‖ ^ 2 =
          ∫ y, ‖(s k ∩ Q₂.toSetᶜ).indicator (f : RSpace d → ℝ) y -
            Q₂.toSetᶜ.indicator f y‖ ^ 2 := fun k ↦ integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (gSeq k) gLp, hgSeq_ae k, hgLp_ae] with y hsub h2 h3
        simp only [hsub, Pi.sub_apply, h2, h3]
      simp_rw [heq]; rw [show (0 : ℝ) = ∫ _ : RSpace d, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖(f : RSpace d → ℝ) y‖ ^ 2)
        (fun k ↦ (((Lp.aestronglyMeasurable f).indicator
          ((hs_meas k).inter Q₂.measurableSet_toSet.compl)).sub
          ((Lp.aestronglyMeasurable f).indicator Q₂.measurableSet_toSet.compl)).norm.pow 2)
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))
        (fun k ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hy1 : y ∈ s k ∩ Q₂.toSetᶜ
        · rw [indicator_of_mem hy1, indicator_of_mem hy1.2, sub_self, norm_zero]
          gcongr; exact norm_nonneg _
        · rw [indicator_of_notMem hy1, zero_sub, norm_neg]
          by_cases hy2 : y ∈ Q₂.toSetᶜ
          · rw [indicator_of_mem hy2]
          · rw [indicator_of_notMem hy2, norm_zero]; gcongr; exact norm_nonneg _
      · by_cases hy2 : y ∈ Q₂.toSetᶜ
        · refine tendsto_nhds_of_eventually_eq
            ((eventually_mem_sdiff_interior_dilate_two Q hy2).mono fun k hk ↦ ?_)
          have hy1 : y ∈ s k ∩ Q₂.toSetᶜ := ⟨hk, hy2⟩
          rw [indicator_of_mem hy1, indicator_of_mem hy2, sub_self, norm_zero]; norm_num
        · have hnot : ∀ k, y ∉ s k ∩ Q₂.toSetᶜ := fun k h ↦ hy2 h.2
          simp [hy2, hnot]
    have hnorm_sq : ∀ k, ‖gSeq k - gLp‖ ^ 2 =
        ∫ y, ‖((gSeq k - gLp : L2Space d) : RSpace d → ℝ) y‖ ^ 2 := fun k ↦ by
      rw [Lp.norm_def, ← ENNReal.toReal_pow,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable (gSeq k - gLp)), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, Nat.cast_ofNat, one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm
            (Lp.aestronglyMeasurable (gSeq k - gLp))).1 (Lp.memLp _)).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    exact hsqrt.congr fun k ↦ by rw [← hnorm_sq k, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨ns, hns, hT_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      ((T.continuous.tendsto gLp).comp hgSeq_tendsto)).exists_seq_tendsto_ae
  have hrep_k : ∀ k, ∀ᵐ x, x ∉ s k →
      T (gSeq k) x = ∫ y in s k ∩ Q₂.toSetᶜ, K x y * f y := fun k ↦ by
    have hvan : ∀ᵐ y, y ∉ s k → gSeq k y = 0 := by
      filter_upwards [hgSeq_ae k] with y hy hyk
      have hnot : y ∉ s k ∩ Q₂.toSetᶜ := fun h ↦ hyk h.1
      rw [hy, indicator_of_notMem hnot]
    filter_upwards [hrep (gSeq k) (s k) (hs_comp k) hvan] with x hx hxk
    rw [hx hxk, ← integral_indicator ((hs_meas k).inter Q₂.measurableSet_toSet.compl)]
    refine integral_congr_ae ?_
    filter_upwards [hgSeq_ae k] with y hy
    rw [hy]; by_cases hym : y ∈ s k ∩ Q₂.toSetᶜ <;> simp [hym]
  have hint_conv : ∀ x ∈ Q.toSet,
      Tendsto (fun m ↦ ∫ y in s (ns m) ∩ Q₂.toSetᶜ, K x y * f y) atTop
        (𝓝 (∫ y in Q₂.toSetᶜ, K x y * f y)) := fun x hx ↦ by
    have hrewrite : ∀ m, ∫ y in s (ns m) ∩ Q₂.toSetᶜ, K x y * f y =
        ∫ y in Q₂.toSetᶜ, (s (ns m)).indicator (fun z ↦ K x z * f z) y := fun m ↦ by
      rw [← integral_indicator ((hs_meas (ns m)).inter Q₂.measurableSet_toSet.compl),
        ← integral_indicator Q₂.measurableSet_toSet.compl]
      congr 1; ext y
      by_cases hy1 : y ∈ s (ns m) <;> by_cases hy2 : y ∈ Q₂.toSetᶜ <;> simp [hy1, hy2]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖K x y * f y‖)
      (fun m ↦ (((hK.stronglyMeasurable_left x).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)).indicator (hs_meas (ns m))).restrict)
      (integrableOn_kernel_mul_coeFn_compl hK Q hx f).norm
      (fun m ↦ .of_forall fun y ↦ by
        by_cases hy : y ∈ s (ns m)
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _) ?_
    filter_upwards [ae_restrict_mem Q₂.measurableSet_toSet.compl] with y hy2
    exact tendsto_nhds_of_eventually_eq
      ((hns.tendsto_atTop.eventually (eventually_mem_sdiff_interior_dilate_two Q hy2)).mono
        fun i hi ↦ indicator_of_mem hi _)
  have hT_split : T f = T (indicatorTwoCubeLp Q f) + T gLp := by conv_lhs => rw [hf_split, map_add]
  filter_upwards [ae_restrict_mem Q.measurableSet_toSet, ae_restrict_of_ae hT_ae,
    ae_restrict_of_ae (ae_all_iff.2 hrep_k),
    ae_restrict_of_ae (Lp.coeFn_add (T (indicatorTwoCubeLp Q f)) (T gLp))]
    with x hxQ hxT hxrep hadd
  have hseq_eq : ∀ m, T (gSeq (ns m)) x = ∫ y in s (ns m) ∩ Q₂.toSetᶜ, K x y * f y := fun m ↦
    hxrep (ns m) (hQ_not_s (ns m) x hxQ)
  simp only [Function.comp_apply, hseq_eq] at hxT
  have hTg : (T gLp : RSpace d → ℝ) x = ∫ y in Q₂.toSetᶜ, K x y * f y :=
    tendsto_nhds_unique hxT (hint_conv x hxQ)
  have hTf : (T f : RSpace d → ℝ) x =
      (T (indicatorTwoCubeLp Q f) : RSpace d → ℝ) x + ∫ y in Q₂.toSetᶜ, K x y * f y := by
    rw [hT_split, hadd, Pi.add_apply, hTg]
  have htail_sub : localCZTail K Q f x =
      (∫ y in Q₂.toSetᶜ, K x y * f y) - (∫ y in Q₂.toSetᶜ, K Q.c y * f y) := by
    rw [localCZTail_def,
      show (fun y ↦ (K x y - K Q.c y) * f y) = (fun y ↦ K x y * f y - K Q.c y * f y) by ext y; ring,
      integral_sub (integrableOn_kernel_mul_coeFn_compl hK Q hxQ f)
        (integrableOn_kernel_mul_coeFn_compl hK Q Q.center_mem_toSet f)]
  rw [localCZBounded_def, hTf, htail_sub]; ring

/-- **Compatibility of $T_Q$ with $T$ on $L^2(\mathbb{R}^d)$**. -/
theorem cubeOsc_localCZBounded_eq_cubeOsc_coeFn {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) (f : L2Space d) :
    cubeOsc (localCZBounded T K Q f) Q = cubeOsc (T f) Q := by
  refine cubeOsc_congr_add_const_ae (c := -(∫ y in (Q.dilate 2 two_pos).toSetᶜ, K Q.c y * f y)) ?_
  filter_upwards [ae_localCZBounded_eq_sub_integral hT Q f] with x hx; linarith

end LocalCZBoundedBounds

/-! ### 3. Extension of $T_Q$ to $\mathrm{BMO}(\mathbb{R}^d)$ and Lemma 2.1 (`main.tex` §2.2) -/

/-- The localized Calderón–Zygmund operator applied to $f - f_{2Q}$ (`main.tex` §2.2). -/
noncomputable def localCZBoundedSubAvg {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (f : RSpace d → ℝ) (x : RSpace d) : ℝ :=
  localCZBounded T K Q (fun y ↦ f y - cubeAvg f (Q.dilate 2 two_pos)) x

/-- Definitional unfolding of `localCZBoundedSubAvg`. -/
theorem localCZBoundedSubAvg_def {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (f : RSpace d → ℝ) (x : RSpace d) :
    localCZBoundedSubAvg T K Q f x =
      localCZBounded T K Q (fun y ↦ f y - cubeAvg f (Q.dilate 2 two_pos)) x := rfl

/-- The localized Calderón–Zygmund operator $T_Q f$ extended to $\mathrm{BMO}(\mathbb{R}^d)$
via $f = f_{2Q} + (f - f_{2Q})$ (`main.tex` §2.2). -/
noncomputable def localCZBMO {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (f : RSpace d → ℝ) (x : RSpace d) : ℝ :=
  cubeAvg f (Q.dilate 2 two_pos) * localCZBounded T K Q (fun _ ↦ 1) x +
    localCZBoundedSubAvg T K Q f x

/-- Definitional unfolding of `localCZBMO`. -/
theorem localCZBMO_def {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) (f : RSpace d → ℝ) (x : RSpace d) :
    localCZBMO T K Q f x =
      cubeAvg f (Q.dilate 2 two_pos) * localCZBounded T K Q (fun _ ↦ 1) x +
        localCZBoundedSubAvg T K Q f x := rfl

section Lemma21

/-- Cube $L^1$ average bound for `localCZBoundedSubAvg T K Q f` on `Q` for `f ∈ BMO`. -/
theorem exists_setLAverage_localCZBoundedSubAvg_le {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      ∀ Q : Cube d,
        ⨍⁻ x in Q.toSet, ‖localCZBoundedSubAvg T K Q f x‖ₑ ∂volume ≤ C * cubeBMOSeminorm f := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, _⟩
  obtain ⟨M_bmo, _, hbmo_tail⟩ := exists_setLIntegral_enorm_sub_center_mul_sub_cubeAvg_le hK
  let C_op : ℝ≥0 := ‖T‖₊ * cubeJohnNirenbergL2Const d * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal + M_bmo
  refine ⟨C_op + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one, fun {f} hf Q ↦ ?_⟩
  set Q₂ := Q.dilate 2 two_pos
  let g : RSpace d → ℝ := fun y ↦ f y - cubeAvg f Q₂
  have hg2 : MemLp g 2 (volume.restrict Q₂.toSet) :=
    (hf.sub (memCubeBMO_const _)).memLp_two_restrict Q₂
  have htail_pt : ∀ x ∈ Q.toSet, ‖localCZTail K Q g x‖ₑ ≤ M_bmo * cubeBMOSeminorm f := fun x hx ↦
    ((eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun y ↦ eNorm_mul _ _)).trans (hbmo_tail hf Q hx)
  have havg_tail : ⨍⁻ x in Q.toSet, ‖localCZTail K Q g x‖ₑ ∂volume ≤ M_bmo * cubeBMOSeminorm f := by
    rw [setLAverage_eq, ENNReal.div_le_iff Q.volume_toSet_ne_zero Q.volume_toSet_ne_top]
    exact (setLIntegral_mono' Q.measurableSet_toSet htail_pt).trans_eq (setLIntegral_const _ _)
  have hjn : eLpNorm g 2 (volume.restrict Q₂.toSet) ≤
      cubeJohnNirenbergL2Const d * cubeBMOSeminorm f *
        (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) * (volume Q.toSet) ^ ((1 : ℝ) / 2)) := by
    rw [← enorm_volume_dilate_two_rpow_half Q]; exact eLpNorm_sub_cubeAvg_two_restrict_le hf.1 Q₂
  calc ⨍⁻ x in Q.toSet, ‖localCZBoundedSubAvg T K Q f x‖ₑ ∂volume
      ≤ (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
          (‖T‖ₑ * (cubeJohnNirenbergL2Const d * cubeBMOSeminorm f *
            (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) * (volume Q.toSet) ^ ((1 : ℝ) / 2)))) +
          M_bmo * cubeBMOSeminorm f :=
        (setLAverage_localCZBounded_le T K Q hg2).trans (by gcongr)
    _ = ((‖T‖₊ * cubeJohnNirenbergL2Const d * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal : ℝ≥0) :
          ℝ≥0∞) * cubeBMOSeminorm f + M_bmo * cubeBMOSeminorm f := by
        congr 1
        calc (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
              (‖T‖ₑ * (cubeJohnNirenbergL2Const d * cubeBMOSeminorm f *
                (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) * (volume Q.toSet) ^ ((1 : ℝ) / 2))))
            = ‖T‖ₑ * cubeJohnNirenbergL2Const d * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) *
                cubeBMOSeminorm f *
                ((volume Q.toSet) ^ (-(1 : ℝ) / 2) * (volume Q.toSet) ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by
              rw [← ENNReal.rpow_add _ _ Q.volume_toSet_ne_zero Q.volume_toSet_ne_top,
                show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, ENNReal.rpow_zero, mul_one,
                eNorm_eq_nnNorm, ofReal_two_rpow_half_eq_nnreal, ENNReal.coe_mul, ENNReal.coe_mul]
    _ ≤ ((C_op + 1 : ℝ≥0) : ℝ≥0∞) * cubeBMOSeminorm f := by
        rw [← add_mul, ← ENNReal.coe_add]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_self_add : C_op ≤ C_op + 1)) _

/-- **Lemma 2.1 (`\label{l_23}`, `main.tex` lines 283–354)**: there exists `C : ℝ≥0` (`0 < C`)
independent of `f` and `Q` such that `‖T_Q(f - f_{2Q})‖_Q ≤ C ‖f‖_{BMO}`. -/
theorem exists_cubeOsc_localCZBoundedSubAvg_le {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      ∀ Q : Cube d, cubeOsc (localCZBoundedSubAvg T K Q f) Q ≤ C * cubeBMOSeminorm f := by
  obtain ⟨C, hC, havg⟩ := exists_setLAverage_localCZBoundedSubAvg_le hT
  exact ⟨C, hC, fun {f} hf Q ↦ (cubeOsc_le _ Q 0).trans (by simpa only [sub_zero] using havg hf Q)⟩

end Lemma21

end Papers.arxiv_2308_10887

end
