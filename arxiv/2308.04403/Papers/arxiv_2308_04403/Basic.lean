module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L-E. Persson, V. Tsagareishvili, G.
   Tutberidze, "Properties of sequence of linear functionals on $BV$ with applications",
   arXiv:2308.04403 (v1), https://arxiv.org/abs/2308.04403v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Preliminaries, Banach Space $A$, and Decomposition Lemma

Canonical carriers, definitions, decomposition identity, and $L^2$/variation estimates for
investigating sequences of linear functionals on functions of bounded variation on $[0, 1]$,
formalizing Section 2 (`PRELIMINARIES`) of `main.tex`
(`arXiv:2308.04403v1`), covering `eq. (*)`, `(equation2)`, `(equation3)`, `(A1)`, Lemma 1.1
(`lemma1.1`, `eq. (1.2)`), `eq. (1.4)`, boundedness on $BV$, and `eq. (fourier)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04403

open MeasureTheory
open scoped Interval

/-! ### Unit interval measure and orthonormal systems -/

/-- Lebesgue measure restricted to `(0, 1]`, as a probability measure on `ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure, Real.volume_Ioc]⟩

/-- `unitIntervalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  instIsProbabilityMeasureUnitIntervalMeasure

/-- `unitIntervalMeasure` is a finite measure. -/
theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  inferInstance

/-- Integration against `unitIntervalMeasure` coincides with the interval integral over `0..1`. -/
theorem integral_unitIntervalMeasure (g : ℝ → ℝ) :
    ∫ x, g x ∂unitIntervalMeasure = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitIntervalMeasure]

/-- A `1`-indexed sequence `{φ_k}_{k ≥ 1}` is an orthonormal system on `[0, 1]` in `L^2(0, 1)`. -/
def IsOrthonormalSystemOnUnit (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ k ≥ 1, MemLp (φ k) 2 unitIntervalMeasure) ∧
    (∀ j ≥ 1, ∀ k ≥ 1, ∫ x in (0 : ℝ)..1, φ j x * φ k x = if j = k then 1 else 0)

/-- Each `φ_k` (`k ≥ 1`) in an orthonormal system on `[0, 1]` belongs to `L^2(0, 1)`. -/
theorem IsOrthonormalSystemOnUnit.memLp {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {k : ℕ} (hk : 1 ≤ k) : MemLp (φ k) 2 unitIntervalMeasure := hφ.1 k hk

/-- Pairwise inner products of an orthonormal system on `[0, 1]` equal the Kronecker delta. -/
theorem IsOrthonormalSystemOnUnit.integral_mul {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, φ j x * φ k x = if j = k then 1 else 0 := hφ.2 j hj k hk

/-- Bridges `IsOrthonormalSystemOnUnit` to Bochner integrals against `unitIntervalMeasure`. -/
theorem IsOrthonormalSystemOnUnit.toMeasureTheory {φ : ℕ → ℝ → ℝ}
    (hφ : IsOrthonormalSystemOnUnit φ) :
    (∀ k ≥ 1, MemLp (φ k) 2 unitIntervalMeasure) ∧
      (∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂unitIntervalMeasure = if j = k then 1 else 0) :=
  ⟨hφ.1, fun j hj k hk => by rw [integral_unitIntervalMeasure]; exact hφ.2 j hj k hk⟩

/-- Constructs `IsOrthonormalSystemOnUnit` from an `Orthonormal ℝ` family in `Lp ℝ 2`. -/
theorem IsOrthonormalSystemOnUnit.ofOrthonormalLp {φ : ℕ → ℝ → ℝ}
    (hmem : ∀ k ≥ 1, MemLp (φ k) 2 unitIntervalMeasure)
    (horth : Orthonormal ℝ (fun k : {k : ℕ // 1 ≤ k} => (hmem k.1 k.2).toLp (φ k.1))) :
    IsOrthonormalSystemOnUnit φ := by
  refine ⟨hmem, fun j hj k hk => ?_⟩
  rw [← integral_unitIntervalMeasure]
  have hae : (fun x => ((hmem j hj).toLp (φ j)) x * ((hmem k hk).toLp (φ k)) x) =ᵐ[
      unitIntervalMeasure] fun x => φ j x * φ k x := by
    filter_upwards [(hmem j hj).coeFn_toLp, (hmem k hk).coeFn_toLp] with x hxj hxk; rw [hxj, hxk]
  have hinner : ∫ x, ((hmem j hj).toLp (φ j)) x * ((hmem k hk).toLp (φ k)) x
      ∂unitIntervalMeasure = inner ℝ ((hmem k hk).toLp (φ k)) ((hmem j hj).toLp (φ j)) := by
    rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun _ => by simp)
  rw [← integral_congr_ae hae, hinner]
  split_ifs with hjk
  · subst hjk; rw [real_inner_self_eq_norm_sq, horth.1 ⟨j, hj⟩, one_pow]
  · exact horth.2 (i := ⟨k, hk⟩) (j := ⟨j, hj⟩) (fun h => hjk (congrArg Subtype.val h).symm)

/-! ### Total variation on `[0, 1]` and bounded variation estimates -/

/-- Total variation `V(f)` of `f : ℝ → ℝ` on `[0, 1]`. -/
noncomputable def totalVariationOnUnit (f : ℝ → ℝ) : ℝ :=
  (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal

/-- Total variation on `[0, 1]` is nonnegative. -/
theorem totalVariationOnUnit_nonneg (f : ℝ → ℝ) : 0 ≤ totalVariationOnUnit f :=
  ENNReal.toReal_nonneg

private noncomputable def clampUnit (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

/-- Any function of bounded variation on `[0, 1]` lies in `L^2(0, 1)`. -/
theorem boundedVariationOn_unit_memLp {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) : MemLp f 2 unitIntervalMeasure := by
  have hbv : BoundedVariationOn (clampUnit f) Set.univ := ne_top_of_le_ne_top hf
    (eVariationOn.comp_le_of_monotoneOn f _ (fun _ _ _ _ h => Set.monotone_projIcc zero_le_one h)
      (fun x _ => (Set.projIcc (0 : ℝ) 1 zero_le_one x).2))
  refine (hbv.memLp (p := 2) (μ := unitIntervalMeasure)).ae_eq ?_
  rw [Filter.EventuallyEq, unitIntervalMeasure, ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun x hx => by
    simp [clampUnit, Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self hx)]

/-- Any function of bounded variation on `[0, 1]` is interval-integrable on `0..1`. -/
theorem boundedVariationOn_unit_intervalIntegrable {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable (by simp)

/-- Sum of consecutive grid increments `|f(i/n) - f((i+1)/n)|` (`1 ≤ i < n`) is at most `V(f)`. -/
theorem sum_abs_diff_le_totalVariationOnUnit {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, |f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)| ≤
      totalVariationOnUnit f := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℕ → ℝ := fun i => (i : ℝ) / n
  have hu_mono : MonotoneOn u (Set.Icc 1 n) := fun _ _ _ _ hab =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hn_pos.le
  have hu_mem : ∀ i ∈ Set.Icc 1 n, u i ∈ Set.Icc (0 : ℝ) 1 := fun i hi =>
    ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi.2)⟩
  have hsum := ENNReal.toReal_mono hf
    (eVariationOn.sum_le_of_monotoneOn_Icc (f := f) hu_mono hu_mem)
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hsum
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
  rw [edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- On each grid cell `[(i-1)/n, i/n]`, `|f(x) - f(i/n)|` is bounded by the cell variation. -/
theorem abs_sub_grid_le_subinterval_variation {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n)) :
    |f x - f ((i : ℝ) / n)| ≤
      (eVariationOn f (Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n))).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hi1.trans hin)
  have hsub : Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n) ⊆ Set.Icc (0 : ℝ) 1 := fun _ hy =>
    ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hy.1,
      hy.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hin))⟩
  have hy_mem : ((i : ℝ) / n) ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n) :=
    ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hn_pos.le, le_rfl⟩
  simpa [Real.dist_eq] using (hf.mono hsub).dist_le hx hy_mem

private lemma sum_Icc_eq_sum_range (n : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, F i = ∑ j ∈ Finset.range n, F (j + 1) :=
  Finset.sum_bij (fun i _ => i - 1)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega))
    (fun i₁ hi₁ i₂ hi₂ h => by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj => by
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi => by rw [Finset.mem_Icc] at hi; congr 1; omega)

/-- The sum of the subinterval variations of `f` over `[(i-1)/n, i/n]` (`1 ≤ i ≤ n`) is at most
`totalVariationOnUnit f`. -/
theorem sum_subinterval_variation_le_totalVariationOnUnit {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
      (eVariationOn f (Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n))).toReal ≤
      totalVariationOnUnit f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [totalVariationOnUnit_nonneg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℕ → ℝ := fun j => (j : ℝ) / n
  have hu : Monotone u := fun _ _ hab => div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hn_pos.le
  have hsum_e := eVariationOn.sum' f hu (n := n)
  rw [show u 0 = 0 by simp [u], show u n = 1 by exact div_self hn_pos.ne'] at hsum_e
  have hne_top : ∀ j ∈ Finset.range n, eVariationOn f (Set.Icc (u j) (u (j + 1))) ≠ ⊤ := by
    intro j hj; rw [Finset.mem_range] at hj
    exact ne_top_of_le_ne_top hf (eVariationOn.mono f fun _ hy =>
      ⟨le_trans (div_nonneg (Nat.cast_nonneg j) hn_pos.le) hy.1,
        hy.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hj))⟩)
  simp only [sum_Icc_eq_sum_range, Nat.add_sub_cancel]
  rw [← ENNReal.toReal_sum hne_top, hsum_e, totalVariationOnUnit]

/-! ### Banach space `A` (`AbsContUnitSpace`, `eq. (*)`) -/

private noncomputable def intervalIntegralTo (x : Set.Icc (0 : ℝ) 1)
    (g : Lp ℝ 1 unitIntervalMeasure) : ℝ :=
  ∫ t in (0 : ℝ)..(x : ℝ), g t

private lemma intervalIntegralTo_eq_indicator (x : Set.Icc (0 : ℝ) 1)
    (g : Lp ℝ 1 unitIntervalMeasure) :
    intervalIntegralTo x g =
      ∫ t, (Set.Ioc (0 : ℝ) (x : ℝ)).indicator (g : ℝ → ℝ) t ∂unitIntervalMeasure := by
  rw [intervalIntegralTo, intervalIntegral.integral_of_le x.2.1]; dsimp only [unitIntervalMeasure]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1 with t
  rw [Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right x.2.2)]

private lemma norm_intervalIntegralTo_sub_le (x : Set.Icc (0 : ℝ) 1)
    (g₁ g₂ : Lp ℝ 1 unitIntervalMeasure) :
    ‖intervalIntegralTo x g₁ - intervalIntegralTo x g₂‖ ≤ ‖g₁ - g₂‖ := by
  let s := Set.Ioc (0 : ℝ) (x : ℝ)
  have hint₁ : Integrable (s.indicator (g₁ : ℝ → ℝ)) unitIntervalMeasure :=
    ((Lp.memLp g₁).integrable le_rfl).indicator measurableSet_Ioc
  have hint₂ : Integrable (s.indicator (g₂ : ℝ → ℝ)) unitIntervalMeasure :=
    ((Lp.memLp g₂).integrable le_rfl).indicator measurableSet_Ioc
  rw [intervalIntegralTo_eq_indicator, intervalIntegralTo_eq_indicator, ← integral_sub hint₁ hint₂]
  refine (norm_integral_le_integral_norm _).trans ?_; rw [L1.norm_eq_integral_norm]
  refine integral_mono_ae (hint₁.sub hint₂).norm ((Lp.memLp (g₁ - g₂)).integrable le_rfl).norm ?_
  filter_upwards [Lp.coeFn_sub g₁ g₂] with t ht
  simp only [Pi.sub_apply, ht]; by_cases hts : t ∈ s <;> simp [hts]

end Papers.arxiv_2308_04403

end

public section

namespace Papers.arxiv_2308_04403

open MeasureTheory
open scoped Interval

/-- Subspace of `WithLp 1 (C([0, 1], ℝ) × Lp ℝ 1 unitIntervalMeasure)` where
`f(x) - f(0) = ∫_0^x g(t) dt` for all `x ∈ [0, 1]`. -/
noncomputable def absContUnitSubmodule :
    Submodule ℝ (WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure)) where
  carrier := {p | ∀ x : Set.Icc (0 : ℝ) 1,
    p.ofLp.1 x - p.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = ∫ t in (0 : ℝ)..(x : ℝ), p.ofLp.2 t}
  zero_mem' x := by
    simp only [WithLp.ofLp_zero, Prod.fst_zero, ContinuousMap.zero_apply, sub_self, Prod.snd_zero]
    change 0 = intervalIntegralTo x (0 : Lp ℝ 1 unitIntervalMeasure)
    symm; rw [intervalIntegralTo_eq_indicator]
    exact integral_eq_zero_of_ae (ae_of_all _ fun t => by
      by_cases hx : t ∈ Set.Ioc (0 : ℝ) x <;> simp [hx])
  add_mem' {p q} hp hq x := by
    have hsub : Set.Ioc (0 : ℝ) (x : ℝ) ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right x.2.2
    have hi : ∀ r : Lp ℝ 1 unitIntervalMeasure, IntervalIntegrable (r : ℝ → ℝ) volume 0 (x : ℝ) :=
      fun r => (intervalIntegrable_iff_integrableOn_Ioc_of_le x.2.1).mpr
        (IntegrableOn.mono_set ((Lp.memLp r).integrable le_rfl) hsub)
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (x : ℝ) →
        ((p + q).ofLp.2 : ℝ → ℝ) t = (p.ofLp.2 : ℝ → ℝ) t + (q.ofLp.2 : ℝ → ℝ) t := by
      rw [Set.uIoc_of_le x.2.1, ← ae_restrict_iff' measurableSet_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add p.ofLp.2 q.ofLp.2)
    have hint : intervalIntegralTo x (p + q).ofLp.2 =
        intervalIntegralTo x p.ofLp.2 + intervalIntegralTo x q.ofLp.2 := by
      rw [intervalIntegralTo, intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_add (hi p.ofLp.2) (hi q.ofLp.2)]; rfl
    have h1 : p.ofLp.1 x - p.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = intervalIntegralTo x p.ofLp.2 :=
      hp x
    have h2 : q.ofLp.1 x - q.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = intervalIntegralTo x q.ofLp.2 :=
      hq x
    change (p + q).ofLp.1 x - (p + q).ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ =
      intervalIntegralTo x (p + q).ofLp.2
    simp only [WithLp.ofLp_add, Prod.fst_add, ContinuousMap.add_apply] at *; linarith
  smul_mem' c {p} hp x := by
    have hsub : Set.Ioc (0 : ℝ) (x : ℝ) ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right x.2.2
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (x : ℝ) →
        ((c • p).ofLp.2 : ℝ → ℝ) t = c • (p.ofLp.2 : ℝ → ℝ) t := by
      rw [Set.uIoc_of_le x.2.1, ← ae_restrict_iff' measurableSet_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c p.ofLp.2)
    have hint : intervalIntegralTo x (c • p).ofLp.2 = c * intervalIntegralTo x p.ofLp.2 := by
      rw [intervalIntegralTo, intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_smul]; rfl
    have h1 : p.ofLp.1 x - p.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = intervalIntegralTo x p.ofLp.2 :=
      hp x
    change (c • p).ofLp.1 x - (c • p).ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ =
      intervalIntegralTo x (c • p).ofLp.2
    simp only [WithLp.ofLp_smul, Prod.smul_fst, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul] at *; rw [hint, ← h1]; ring

/-- Membership characterization for `absContUnitSubmodule`. -/
@[simp]
theorem mem_absContUnitSubmodule_iff
    (p : WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure)) :
    p ∈ absContUnitSubmodule ↔
      ∀ x : Set.Icc (0 : ℝ) 1,
        p.ofLp.1 x - p.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ =
          ∫ t in (0 : ℝ)..(x : ℝ), p.ofLp.2 t := Iff.rfl

end Papers.arxiv_2308_04403

end

@[expose] public section

namespace Papers.arxiv_2308_04403

open MeasureTheory
open scoped Interval

/-- The subspace `absContUnitSubmodule` is closed in `WithLp 1 (C([0, 1], ℝ) × Lp ℝ 1)`. -/
theorem isClosed_absContUnitSubmodule :
    IsClosed (absContUnitSubmodule :
      Set (WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure))) := by
  have heq : (absContUnitSubmodule :
      Set (WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure))) =
      ⋂ x : Set.Icc (0 : ℝ) 1,
        {p | p.ofLp.1 x - p.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ =
          ∫ t in (0 : ℝ)..(x : ℝ), p.ofLp.2 t} := by ext p; simp [mem_absContUnitSubmodule_iff]
  rw [heq]
  have hcont_ofLp : Continuous (WithLp.ofLp :
      WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure) → _) :=
    WithLp.prod_continuous_ofLp 1 _ _
  refine isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact ((continuous_eval_const x).comp (continuous_fst.comp hcont_ofLp)).sub
      ((continuous_eval_const (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1)).comp
        (continuous_fst.comp hcont_ofLp))
  · have hcont_int : Continuous (intervalIntegralTo x) :=
      continuous_iff_continuousAt.mpr fun g => Metric.continuousAt_iff.mpr fun ε hε =>
        ⟨ε, hε, fun {g'} hg' => lt_of_le_of_lt (norm_intervalIntegralTo_sub_le x g' g)
          (dist_eq_norm g' g ▸ hg')⟩
    exact hcont_int.comp (continuous_snd.comp hcont_ofLp)

/-- Banach space `A` (`eq. (*)`) of absolutely continuous functions on `[0, 1]` with `L^1(0, 1)`
derivative, equipped with the norm `‖f‖_A = ‖f‖_C + ∫_0^1 |f'(x)| dx`. -/
noncomputable abbrev AbsContUnitSpace := absContUnitSubmodule

/-- `AbsContUnitSpace` is complete (a Banach space over `ℝ`). -/
instance instCompleteSpaceAbsContUnitSpace : CompleteSpace AbsContUnitSpace := by
  have hcl : IsClosed (absContUnitSubmodule :
      Set (WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure))) :=
    isClosed_absContUnitSubmodule
  exact hcl.completeSpace_coe

/-- Canonical extension of `u : AbsContUnitSpace` to `ℝ` via projection onto `[0, 1]`. -/
noncomputable def AbsContUnitSpace.toFun (u : AbsContUnitSpace) (x : ℝ) : ℝ :=
  u.1.ofLp.1 (Set.projIcc (0 : ℝ) 1 zero_le_one x)

/-- Inside `[0, 1]`, `u.toFun x` evaluates the continuous representative `u.1.ofLp.1` at `x`. -/
@[simp]
theorem AbsContUnitSpace.toFun_of_mem_Icc (u : AbsContUnitSpace) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : AbsContUnitSpace.toFun u x = u.1.ofLp.1 ⟨x, hx⟩ := by
  simp [AbsContUnitSpace.toFun, Set.projIcc_of_mem zero_le_one hx]

/-- For `x ≤ 0`, `u.toFun x` equals the left endpoint value at `0`. -/
theorem AbsContUnitSpace.toFun_of_le_zero (u : AbsContUnitSpace) {x : ℝ} (hx : x ≤ 0) :
    AbsContUnitSpace.toFun u x = u.1.ofLp.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  simp only [AbsContUnitSpace.toFun, Set.projIcc_of_le_left zero_le_one hx]

/-- For `1 ≤ x`, `u.toFun x` equals the right endpoint value at `1`. -/
theorem AbsContUnitSpace.toFun_of_one_le (u : AbsContUnitSpace) {x : ℝ} (hx : 1 ≤ x) :
    AbsContUnitSpace.toFun u x = u.1.ofLp.1 ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
  simp only [AbsContUnitSpace.toFun, Set.projIcc_of_right_le zero_le_one hx]

/-- Explicit norm formula `‖u‖ = ‖u.1.ofLp.1‖ + ∫_0^1 |u.1.ofLp.2 x| dx` (`eq. (*)`). -/
theorem AbsContUnitSpace.norm_eq (u : AbsContUnitSpace) :
    ‖u‖ = ‖u.1.ofLp.1‖ + ∫ x in (0 : ℝ)..1, |u.1.ofLp.2 x| := by
  change ‖u.1‖ = _; rw [WithLp.prod_norm_eq_add (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, WithLp.fst, WithLp.snd]
  rw [L1.norm_eq_integral_norm, integral_unitIntervalMeasure]; simp only [Real.norm_eq_abs]

/-- `u.toFun` is continuous on `[0, 1]`. -/
theorem AbsContUnitSpace.continuousOn_toFun (u : AbsContUnitSpace) :
    ContinuousOn (AbsContUnitSpace.toFun u) (Set.Icc (0 : ℝ) 1) :=
  (u.1.ofLp.1.continuous.comp
    (continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one))).continuousOn

private lemma ofReal_integral_abs_eq_lintegral {g : ℝ → ℝ} {s : Set ℝ}
    (hg : IntegrableOn g s volume) :
    ENNReal.ofReal (∫ t in s, |g t|) = ∫⁻ t in s, ‖g t‖ₑ := by
  simp_rw [← Real.norm_eq_abs]
  rw [ofReal_integral_eq_lintegral_ofReal hg.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simp only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]

private lemma AbsContUnitSpace.eVariationOn_le_lintegral (u : AbsContUnitSpace) :
    eVariationOn (AbsContUnitSpace.toFun u) (Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (∫ x in (0 : ℝ)..1, |u.1.ofLp.2 x|) := by
  refine iSup_le fun ⟨n, v, hv_mono, hv_mem⟩ => ?_
  have hint_u : Integrable (u.1.ofLp.2 : ℝ → ℝ) unitIntervalMeasure :=
    (Lp.memLp u.1.ofLp.2).integrable le_rfl
  have hint_all : IntervalIntegrable (u.1.ofLp.2 : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_u
  have hterm : ∀ i ∈ Finset.range n,
      edist (AbsContUnitSpace.toFun u (v (i + 1))) (AbsContUnitSpace.toFun u (v i)) ≤
        ∫⁻ t in Set.Ioc (v i) (v (i + 1)), ‖u.1.ofLp.2 t‖ₑ := by
    intro i _
    have ha := hv_mem i; have hb := hv_mem (i + 1); have hab : v i ≤ v (i + 1) := hv_mono i.le_succ
    have hdiff : AbsContUnitSpace.toFun u (v (i + 1)) - AbsContUnitSpace.toFun u (v i) =
        ∫ t in (v i)..(v (i + 1)), u.1.ofLp.2 t := by
      rw [AbsContUnitSpace.toFun_of_mem_Icc u hb, AbsContUnitSpace.toFun_of_mem_Icc u ha]
      have h1 := u.2 ⟨v (i + 1), hb⟩; have h2 := u.2 ⟨v i, ha⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (by rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
                               exact Set.Icc_subset_Icc le_rfl ha.2))
        (hint_all.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
                               exact Set.Icc_subset_Icc ha.1 hb.2))
      linarith
    rw [edist_dist, Real.dist_eq, hdiff,
      ← (ofReal_integral_abs_eq_lintegral (IntegrableOn.mono_set hint_u
        (Set.Ioc_subset_Ioc ha.1 hb.2))), ← intervalIntegral.integral_of_le hab]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs hab)
  refine (Finset.sum_le_sum hterm).trans ?_
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
      (fun i => Set.Ioc (v i) (v (i + 1))) := by
    intro i _ j _ hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hxi hxj =>
        not_lt_of_ge (hv_mono (Nat.succ_le_of_lt hlt)) (lt_of_lt_of_le hxj.1 hxi.2)
    · exact Set.disjoint_left.mpr fun _ hxi hxj =>
        not_lt_of_ge (hv_mono (Nat.succ_le_of_lt hgt)) (lt_of_lt_of_le hxi.1 hxj.2)
  rw [← lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)]
  have hunion_sub : (⋃ i ∈ Finset.range n, Set.Ioc (v i) (v (i + 1))) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx; simp only [Finset.mem_range, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨i, _, hxi⟩
    exact ⟨lt_of_le_of_lt (hv_mem i).1 hxi.1, hxi.2.trans (hv_mem (i + 1)).2⟩
  refine (lintegral_mono_set hunion_sub).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← unitIntervalMeasure]
  exact (ofReal_integral_abs_eq_lintegral hint_u).symm.le

/-- Every element of `AbsContUnitSpace` has bounded variation on `[0, 1]`. -/
theorem AbsContUnitSpace.boundedVariationOn_toFun (u : AbsContUnitSpace) :
    BoundedVariationOn (AbsContUnitSpace.toFun u) (Set.Icc (0 : ℝ) 1) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (AbsContUnitSpace.eVariationOn_le_lintegral u)

/-- Total variation on `[0, 1]` of `u : AbsContUnitSpace` is bounded by its `A`-norm `‖u‖`. -/
theorem AbsContUnitSpace.totalVariationOnUnit_le_norm (u : AbsContUnitSpace) :
    totalVariationOnUnit (AbsContUnitSpace.toFun u) ≤ ‖u‖ := by
  rw [totalVariationOnUnit, AbsContUnitSpace.norm_eq]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (AbsContUnitSpace.eVariationOn_le_lintegral u)
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => abs_nonneg _))] at h1
  exact h1.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Existence of the constant function `1` in `AbsContUnitSpace` with `A`-norm `1`. -/
theorem AbsContUnitSpace.exists_one :
    ∃ u : AbsContUnitSpace, (∀ x, AbsContUnitSpace.toFun u x = 1) ∧ ‖u‖ = 1 := by
  let f₁ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let p : WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure) :=
    WithLp.toLp 1 (f₁, 0)
  have hp : p ∈ absContUnitSubmodule := by
    intro x
    have hzx : (0 : ℝ) - 0 = intervalIntegralTo x (0 : Lp ℝ 1 unitIntervalMeasure) :=
      (absContUnitSubmodule.zero_mem :
        (0 : WithLp 1 (C(Set.Icc (0 : ℝ) 1, ℝ) × Lp ℝ 1 unitIntervalMeasure)) ∈
          absContUnitSubmodule) x
    change f₁ x - f₁ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ =
      intervalIntegralTo x (0 : Lp ℝ 1 unitIntervalMeasure)
    simpa [f₁] using hzx
  refine ⟨⟨p, hp⟩, fun _ => rfl, ?_⟩
  rw [AbsContUnitSpace.norm_eq]
  have h0 : ∫ x in (0 : ℝ)..1, |((⟨p, hp⟩ : AbsContUnitSpace).1.ofLp.2) x| = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 1 unitIntervalMeasure] with t _
    change |(0 : Lp ℝ 1 unitIntervalMeasure) t| = 0; simp
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩
  rw [h0, add_zero, ContinuousMap.norm_eq_iSup_norm]
  change (⨆ x : Set.Icc (0 : ℝ) 1, ‖f₁ x‖) = 1; simp [f₁]

/-- The constant function `1` in `AbsContUnitSpace`. -/
noncomputable def AbsContUnitSpace.one : AbsContUnitSpace :=
  Classical.choose AbsContUnitSpace.exists_one

/-- `AbsContUnitSpace.one` evaluates to `1` everywhere on `ℝ`. -/
@[simp]
theorem AbsContUnitSpace.toFun_one (x : ℝ) : AbsContUnitSpace.toFun AbsContUnitSpace.one x = 1 :=
  (Classical.choose_spec AbsContUnitSpace.exists_one).1 x

/-- The `A`-norm of the constant function `1` equals `1`. -/
theorem AbsContUnitSpace.norm_one : ‖AbsContUnitSpace.one‖ = 1 :=
  (Classical.choose_spec AbsContUnitSpace.exists_one).2

/-! ### Sequence spaces, kernels, functionals, and Lemma 1.1 -/

/-- Membership of a real sequence `a` in `ℓ^2`, i.e. `∑_{k=0}^∞ a_k^2 < ∞`. -/
def IsInLittleL2 (a : ℕ → ℝ) : Prop := Summable (fun k : ℕ => a k ^ 2)

/-- Asymptotic growth condition `d_n = O(√n / log^2(n + 1))` (`eq. (A1)`). -/
def HasWeightGrowth (d : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∀ n ≥ 1, |d n| ≤ C * (Real.sqrt n / (Real.log (n + 1)) ^ 2)

/-- The constant weight sequence `d_n = 1` satisfies `HasWeightGrowth`. -/
theorem hasWeightGrowth_one : HasWeightGrowth (fun _ => 1) := by
  refine ⟨16 * Real.sqrt 2, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hy_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_q : Real.log ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((1 : ℝ) / 4))
    rw [Real.log_rpow hy_pos] at h1; linarith
  have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ 16 * Real.sqrt ((n : ℝ) + 1) := by
    calc (Real.log ((n : ℝ) + 1)) ^ 2
        ≤ (4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_q 2
      _ = 16 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul hy_pos.le]; norm_num
      _ = 16 * Real.sqrt ((n : ℝ) + 1) := by rw [Real.sqrt_eq_rpow]
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have hlog_pos : 0 < (Real.log ((n : ℝ) + 1)) ^ 2 := sq_pos_of_pos (Real.log_pos (by linarith))
  rw [abs_one, ← mul_div_assoc, one_le_div hlog_pos]; linarith

/-- Fourier coefficient `C_k(f) = ∫_0^1 f(x) φ_k(x) dx` (`eq. (fourier)`). -/
noncomputable def fourierCoeff (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * φ k x

/-- Weighted partial-sum kernel `Q_n(d, a, x) = ∑_{k=1}^n d_k a_k log k φ_k(x)`
(`eq. (equation3)`). -/
noncomputable def kernelQ (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, d k * a k * Real.log k * φ k x

/-- Linear functional `U_n(f) = ∫_0^1 f(x) Q_n(d, a, x) dx` (`eq. (equation2)`). -/
noncomputable def functionalU (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * kernelQ φ d a n x

/-- Maximal partial kernel integral `B_n(d, a) = max_{1 ≤ i < n} |∫_0^{i/n} Q_n(d, a, x) dx|`
(`eq. (1.4)`), defined to be `0` when `n < 2`. -/
noncomputable def supPartialKernelIntegral (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : 2 ≤ n then
    (Finset.Ico 1 n).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩
      (fun i => |∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x|)
  else 0

/-- Boundedness of the sequence of functionals `{U_n(f)}` for every `a ∈ ℓ^2`. -/
def IsBoundedFunctionalSeq (φ : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, IsInLittleL2 a → BddAbove (Set.range (fun n => |functionalU φ d a n f|))

/-- Equivalence between `IsBoundedFunctionalSeq` and `limsup_{n → ∞} |U_n(f)| < +∞` in `EReal`. -/
theorem isBoundedFunctionalSeq_iff_limsup_lt_top (φ : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (f : ℝ → ℝ) :
    IsBoundedFunctionalSeq φ d f ↔
      ∀ a : ℕ → ℝ, IsInLittleL2 a →
        Filter.limsup (fun n => ((|functionalU φ d a n f| : ℝ) : EReal)) Filter.atTop < ⊤ := by
  constructor
  · rintro hbdd a ha; rcases hbdd a ha with ⟨M, hM⟩
    exact lt_of_le_of_lt
      (sInf_le (Filter.Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hM ⟨n, rfl⟩)))
      (EReal.coe_lt_top M)
  · rintro hlim a ha; rcases EReal.exists_between_coe_real (hlim a ha) with ⟨B, hB_lt, _⟩
    rcases Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hB_lt
      ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩) with ⟨N, hN⟩
    refine ⟨max B ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n => |functionalU φ d a n f|)), ?_⟩
    rintro _ ⟨n, rfl⟩; by_cases hn : N ≤ n
    · exact le_trans (EReal.coe_le_coe_iff.mp (hN n hn).le) (le_max_left _ _)
    · push Not at hn
      exact le_trans (Finset.le_sup' (fun k => |functionalU φ d a k f|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))) (le_max_right _ _)

private lemma sum_Icc_two_eq_sum_Ico (n : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 2 n, F i = ∑ i ∈ Finset.Ico 1 n, F (i + 1) :=
  Finset.sum_bij (fun i _ => i - 1)
    (fun i hi => by rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega)
    (fun i₁ hi₁ i₂ hi₂ h => by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj => by
      rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi => by rw [Finset.mem_Icc] at hi; congr 1; omega)

/-- **Lemma 1.1 (`lemma1.1`, `eq. (1.2)`)**: For `f, h ∈ L^2(0, 1)` and `n ≥ 1`, decomposing
`[0, 1]` into `n` subintervals `[(i-1)/n, i/n]` and summing by parts yields
`∫_0^1 f(x) h(x) dx = ∑_{i=1}^{n-1} (f(i/n) - f((i+1)/n)) ∫_0^{i/n} h(x) dx +
∑_{i=1}^n ∫_{(i-1)/n}^{i/n} (f(x) - f(i/n)) h(x) dx + f(1) ∫_0^1 h(x) dx`. -/
theorem lemma_1_1 {f h : ℝ → ℝ} (hf : MemLp f 2 unitIntervalMeasure)
    (hh : MemLp h 2 unitIntervalMeasure) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, f x * h x =
      (∑ i ∈ Finset.Ico 1 n,
        (f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) *
          ∫ x in (0 : ℝ)..((i : ℝ) / n), h x) +
      (∑ i ∈ Finset.Icc 1 n,
        ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (f x - f ((i : ℝ) / n)) * h x) +
      f 1 * ∫ x in (0 : ℝ)..1, h x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfh_int : Integrable (fun x => f x * h x) unitIntervalMeasure := hf.integrable_mul hh
  have hh_int : Integrable h unitIntervalMeasure := (hh.mono_exponent one_le_two).integrable le_rfl
  let g : ℕ → ℝ := fun k => (k : ℝ) / n
  have hg_mem : ∀ k ≤ n, g k ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hfh_sub : ∀ k < n, IntervalIntegrable (fun x => f x * h x) volume (g k) (g (k + 1)) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hn_pos.le)).mpr
      (IntegrableOn.mono_set hfh_int (Set.Ioc_subset_Ioc (hg_mem k hk.le).1 (hg_mem (k + 1) hk).2))
  have hh_sub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable h volume a b :=
    fun _ _ ha hab hb => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (IntegrableOn.mono_set hh_int (Set.Ioc_subset_Ioc ha hb))
  have hpart : ∫ x in (0 : ℝ)..1, f x * h x =
      ∑ i ∈ Finset.Icc 1 n, ∫ x in (g (i - 1))..(g i), f x * h x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hfh_sub
    rw [show g 0 = 0 by simp [g], show g n = 1 by exact div_self hn_pos.ne'] at hsum
    rw [← hsum, sum_Icc_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ => by simp
  have hsplit : ∀ i ∈ Finset.Icc 1 n,
      ∫ x in (g (i - 1))..(g i), f x * h x =
        (∫ x in (g (i - 1))..(g i), (f x - f (g i)) * h x) +
          f (g i) * ∫ x in (g (i - 1))..(g i), h x := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have h2 : IntervalIntegrable (fun x => f (g i) * h x) volume (g (i - 1)) (g i) :=
      (hh_sub _ _ (hg_mem _ (by omega)).1
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hn_pos.le)
        (hg_mem i hi.2).2).const_mul _
    have h1 : IntervalIntegrable (fun x => (f x - f (g i)) * h x) volume (g (i - 1)) (g i) := by
      have heq : (fun x => (f x - f (g i)) * h x) = fun x => f x * h x - f (g i) * h x := by
        ext x; ring
      have hfh_i := hfh_sub (i - 1) (by omega); have hsucc : i - 1 + 1 = i := by omega
      rw [heq]; rw [hsucc] at hfh_i; exact hfh_i.sub h2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  let H : ℕ → ℝ := fun k => ∫ x in (0 : ℝ)..(g k), h x
  have hH_diff : ∀ i ∈ Finset.Icc 1 n, ∫ x in (g (i - 1))..(g i), h x = H i - H (i - 1) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have ha := hg_mem (i - 1) (by omega); have hb := hg_mem i hi.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hh_sub 0 (g (i - 1)) le_rfl ha.1 ha.2)
      (hh_sub (g (i - 1)) (g i) ha.1
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hn_pos.le) hb.2)
    dsimp only [H]; linarith
  have habel : ∑ i ∈ Finset.Icc 1 n, f (g i) * ∫ x in (g (i - 1))..(g i), h x =
      (∑ i ∈ Finset.Ico 1 n, (f (g i) - f (g (i + 1))) * H i) + f 1 * ∫ x in (0 : ℝ)..1, h x := by
    have hrew : ∑ i ∈ Finset.Icc 1 n, f (g i) * ∫ x in (g (i - 1))..(g i), h x =
        (∑ i ∈ Finset.Icc 1 n, f (g i) * H i) - ∑ i ∈ Finset.Icc 1 n, f (g i) * H (i - 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [hH_diff i hi]; ring
    have hsum1 : ∑ i ∈ Finset.Icc 1 n, f (g i) * H i =
        (∑ i ∈ Finset.Ico 1 n, f (g i) * H i) + f (g n) * H n := by
      rw [← Finset.insert_right_Ico hn, Finset.sum_insert Finset.right_notMem_Ico]; ring
    have hsum2 : ∑ i ∈ Finset.Icc 1 n, f (g i) * H (i - 1) =
        ∑ i ∈ Finset.Ico 1 n, f (g (i + 1)) * H i := by
      have hsplit1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), Nat.sub_self,
        show H 0 = 0 by simp [H, g], mul_zero, zero_add, sum_Icc_two_eq_sum_Ico]
      exact Finset.sum_congr rfl fun _ _ => by simp
    have hgn : g n = 1 := div_self hn_pos.ne'
    have hHn : H n = ∫ x in (0 : ℝ)..1, h x := by simp [H, hgn]
    have hsub_term : ∑ i ∈ Finset.Ico 1 n, (f (g i) - f (g (i + 1))) * H i =
        (∑ i ∈ Finset.Ico 1 n, f (g i) * H i) - ∑ i ∈ Finset.Ico 1 n, f (g (i + 1)) * H i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, hsum1, hsum2, hgn, hHn]; linarith
  rw [hpart, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, habel]
  dsimp only [g, H]; ring

/-! ### $L^2$ orthogonality and Cauchy–Schwarz bounds for `kernelQ` -/

/-- For an orthonormal system `φ` on `[0, 1]`, `kernelQ φ d a n` belongs to `L^2(0, 1)`. -/
theorem memLp_kernelQ {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (d a : ℕ → ℝ) (n : ℕ) : MemLp (kernelQ φ d a n) 2 unitIntervalMeasure := by
  have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k) →
      MemLp (fun x => ∑ k ∈ s, d k * a k * Real.log k * φ k x) 2 unitIntervalMeasure := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert k s hk ih =>
      intro hs; simp only [Finset.sum_insert hk]
      exact ((hφ.memLp (hs k (Finset.mem_insert_self k s))).const_smul
        (d k * a k * Real.log k)).add (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  exact hgen (Finset.Icc 1 n) fun _ hk => (Finset.mem_Icc.mp hk).1

private lemma integrable_finset_sum_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitIntervalMeasure) :
    Integrable (fun x => ∑ i ∈ s, f i x) unitIntervalMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitIntervalMeasure) :
    ∫ x, (∑ i ∈ s, f i x) ∂unitIntervalMeasure = ∑ i ∈ s, ∫ x, f i x ∂unitIntervalMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_unit s _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- $L^2$ orthogonality of `kernelQ`: `∫_0^1 Q_n(d, a, x)^2 dx = ∑_{k=1}^n (d_k a_k log k)^2`. -/
theorem integral_sq_kernelQ {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (d a : ℕ → ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, (d k * a k * Real.log k) ^ 2 := by
  let c : ℕ → ℝ := fun k => d k * a k * Real.log k
  have hpair_int : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun x => c j * c k * (φ j x * φ k x)) unitIntervalMeasure := fun j hj k hk =>
    ((hφ.memLp (Finset.mem_Icc.mp hj).1).integrable_mul
      (hφ.memLp (Finset.mem_Icc.mp hk).1)).const_mul _
  have hsq : ∀ x, kernelQ φ d a n x ^ 2 =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, c j * c k * (φ j x * φ k x) := by
    intro x; simp only [kernelQ, c, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← integral_unitIntervalMeasure]; simp_rw [hsq]
  rw [integral_finset_sum_unit _ _ (fun j hj => integrable_finset_sum_unit _ _ (hpair_int j hj))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finset_sum_unit _ _ (hpair_int j hj)]
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      ∫ x, c j * c k * (φ j x * φ k x) ∂unitIntervalMeasure = if j = k then c j ^ 2 else 0 := by
    intro k hk; rw [integral_const_mul, integral_unitIntervalMeasure,
      hφ.integral_mul (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1]
    split_ifs with hjk <;> simp [hjk, sq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq (Finset.Icc 1 n) j (fun _ => c j ^ 2)]
  simp [hj, c]

/-- Cauchy–Schwarz bound on subintervals `[u, v] ⊆ [0, 1]`:
`∫_u^v |Q_n(d, a, x)| dx ≤ √(v - u) * (∫_0^1 Q_n(d, a, x)^2 dx)^{1/2}`. -/
theorem integral_abs_kernelQ_subinterval_le {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (d a : ℕ → ℝ) (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ x in u..v, |kernelQ φ d a n x| ≤
      Real.sqrt (v - u) * Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2) := by
  let χ : ℝ → ℝ := (Set.Ioc u v).indicator 1
  have hsub : Set.Ioc u v ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc hu hv
  have hχ_memLp : MemLp χ (ENNReal.ofReal 2) unitIntervalMeasure := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  have hQ_memLp : MemLp (fun x => |kernelQ φ d a n x|) (ENNReal.ofReal 2) unitIntervalMeasure := by
    rw [ENNReal.ofReal_ofNat]; exact (memLp_kernelQ hφ d a n).norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (ae_of_all _ fun _ => abs_nonneg _) hχ_memLp hQ_memLp
  have hleft : ∫ x in u..v, |kernelQ φ d a n x| =
      ∫ x, χ x * |kernelQ φ d a n x| ∂unitIntervalMeasure := by
    rw [intervalIntegral.integral_of_le huv, unitIntervalMeasure]
    have heq : (fun x => χ x * |kernelQ φ d a n x|) =
        (Set.Ioc u v).indicator (fun x => |kernelQ φ d a n x|) := by
      ext x; by_cases hx : x ∈ Set.Ioc u v <;> simp [χ, hx]
    rw [heq, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  rw [hleft]; refine hholder.trans_eq ?_; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; congr 1
  · congr 1
    have hsq : ∀ x, (Set.Ioc u v).indicator (fun _ => (1 : ℝ)) x ^ (2 : ℝ) =
        (Set.Ioc u v).indicator (fun _ => (1 : ℝ)) x := by
      intro x; by_cases hx : x ∈ Set.Ioc u v <;> simp [hx]
    simp_rw [hsq]
    rw [unitIntervalMeasure, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul, mul_one]
  · congr 1; rw [integral_unitIntervalMeasure]
    exact intervalIntegral.integral_congr fun _ _ => by rw [Real.rpow_two, sq_abs]

/-- Under `HasWeightGrowth d` and `IsInLittleL2 a`, the normalized $L^2$ norm
`n^{-1/2} (∫_0^1 Q_n(d, a, x)^2 dx)^{1/2}` is uniformly bounded for all `n ≥ 1`. -/
theorem one_div_sqrt_mul_sqrt_integral_sq_kernelQ_bdd {φ : ℕ → ℝ → ℝ}
    (hφ : IsOrthonormalSystemOnUnit φ) {d a : ℕ → ℝ}
    (hd : HasWeightGrowth d) (ha : IsInLittleL2 a) :
    ∃ M > 0, ∀ n : ℕ, 1 ≤ n →
      (1 / Real.sqrt (n : ℝ)) * Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2) ≤ M := by
  rcases hd with ⟨C, hC_pos, hC⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := C / Real.log 2
  refine ⟨max 1 (K * Real.sqrt (∑' k : ℕ, a k ^ 2)), by positivity, fun n hn => ?_⟩
  rw [integral_sq_kernelQ hφ]
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (d k * a k * Real.log k) ^ 2 ≤ (K * Real.sqrt (n : ℝ)) ^ 2 * a k ^ 2 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · simp only [Nat.cast_one, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; positivity
    · have hk2' : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
      have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
      have hlog_ratio : Real.log k / (Real.log ((k : ℝ) + 1)) ^ 2 ≤ 1 / Real.log 2 := by
        calc Real.log k / (Real.log ((k : ℝ) + 1)) ^ 2
            ≤ Real.log ((k : ℝ) + 1) / (Real.log ((k : ℝ) + 1)) ^ 2 :=
              div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) (sq_nonneg _)
          _ = 1 / Real.log ((k : ℝ) + 1) := by rw [sq, div_mul_cancel_left₀ hlogk1_pos.ne', one_div]
          _ ≤ 1 / Real.log 2 :=
              one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) (by linarith))
      have habs : |d k * a k * Real.log k| ≤ K * Real.sqrt (n : ℝ) * |a k| := by
        calc |d k * a k * Real.log k|
            = |d k| * Real.log k * |a k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith))]; ring
          _ ≤ C * (Real.sqrt k / (Real.log ((k : ℝ) + 1)) ^ 2) * Real.log k * |a k| := by
              gcongr; exact hC k hk.1
          _ = C * (Real.log k / (Real.log ((k : ℝ) + 1)) ^ 2) * Real.sqrt k * |a k| := by ring
          _ ≤ C * (1 / Real.log 2) * Real.sqrt (n : ℝ) * |a k| := by
              gcongr; exact Nat.cast_le.mpr hk.2
          _ = K * Real.sqrt (n : ℝ) * |a k| := by simp only [K]; ring
      calc (d k * a k * Real.log k) ^ 2
          = |d k * a k * Real.log k| ^ 2 := (sq_abs _).symm
        _ ≤ (K * Real.sqrt (n : ℝ) * |a k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (K * Real.sqrt (n : ℝ)) ^ 2 * a k ^ 2 := by rw [mul_pow, sq_abs]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, (d k * a k * Real.log k) ^ 2 ≤
      (K * Real.sqrt (n : ℝ)) ^ 2 * ∑' k : ℕ, a k ^ 2 := by
    calc ∑ k ∈ Finset.Icc 1 n, (d k * a k * Real.log k) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 n, (K * Real.sqrt (n : ℝ)) ^ 2 * a k ^ 2 := Finset.sum_le_sum hterm
      _ = (K * Real.sqrt (n : ℝ)) ^ 2 * ∑ k ∈ Finset.Icc 1 n, a k ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (K * Real.sqrt (n : ℝ)) ^ 2 * ∑' k : ℕ, a k ^ 2 := by
          gcongr; exact ha.sum_le_tsum (Finset.Icc 1 n) (fun _ _ => sq_nonneg _)
  have hsqrt_le : Real.sqrt (∑ k ∈ Finset.Icc 1 n, (d k * a k * Real.log k) ^ 2) ≤
      K * Real.sqrt (n : ℝ) * Real.sqrt (∑' k : ℕ, a k ^ 2) :=
    (Real.sqrt_le_sqrt hsum_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  calc (1 / Real.sqrt (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.Icc 1 n, (d k * a k * Real.log k) ^ 2)
      ≤ (1 / Real.sqrt (n : ℝ)) * (K * Real.sqrt (n : ℝ) * Real.sqrt (∑' k : ℕ, a k ^ 2)) := by
        gcongr
    _ = K * Real.sqrt (∑' k : ℕ, a k ^ 2) := by field_simp [hsqrt_n_pos.ne']
    _ ≤ max 1 (K * Real.sqrt (∑' k : ℕ, a k ^ 2)) := le_max_right _ _

end Papers.arxiv_2308_04403
