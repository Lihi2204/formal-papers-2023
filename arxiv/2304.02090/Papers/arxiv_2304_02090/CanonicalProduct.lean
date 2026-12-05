module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.CharFunDefs

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Data.PNat.Interval

/-!
# Canonical Spectral Products

Canonical Hadamard infinite products and Euler product identities in Lean with standard Lean
axioms for Maria Kuznetsova, *Uniform stability of recovering the Sturm-Liouville operators with
frozen argument* (`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Canonical product**: `Papers.arxiv_2304_02090.canonicalSpecConst`,
  `Papers.arxiv_2304_02090.canonicalSpecFactor`, `Papers.arxiv_2304_02090.canonicalSpecProd`.
* **Euler products and unperturbed identity**: `Papers.arxiv_2304_02090.tendsto_euler_cos_prod`,
  `Papers.arxiv_2304_02090.canonicalSpecProd_asympNodes`.
* **Analyticity and zero multiplicities**:
  `Papers.arxiv_2304_02090.multipliable_canonicalSpecFactor`,
  `Papers.arxiv_2304_02090.hasProdLocallyUniformly_canonicalSpecFactor`,
  `Papers.arxiv_2304_02090.differentiable_canonicalSpecProd`,
  `Papers.arxiv_2304_02090.analyticAt_canonicalSpecProd`,
  `Papers.arxiv_2304_02090.finite_setOf_eq_of_memℓp`,
  `Papers.arxiv_2304_02090.analyticOrderNatAt_canonicalSpecProd`,
  `Papers.arxiv_2304_02090.canonicalSpecProd_ne_zero_fun`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, `\eqref{main asymp}` (`lines 78–87`): `canonicalSpecFactor`, `canonicalSpecProd`.
  - Section 2, characteristic function $\Delta(\lambda)$ (`lines 135–151`):
    `canonicalSpecProd_asympNodes`, `analyticOrderNatAt_canonicalSpecProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter Metric Set
open scoped ENNReal Topology

/-! ### 1. Canonical Hadamard product definitions and node bounds -/

/-- Leading normalizing constant in the canonical spectral Hadamard product for `(α, β)`. -/
noncomputable def canonicalSpecConst (α β : Fin 2) : ℂ :=
  match α, β with
  | 0, 0 => (Real.pi : ℂ)
  | 0, 1 => 1
  | 1, 0 => -1
  | 1, 1 => -(Real.pi : ℂ)

theorem canonicalSpecConst_def (α β : Fin 2) :
    canonicalSpecConst α β =
      match α, β with
      | 0, 0 => (Real.pi : ℂ)
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => -(Real.pi : ℂ) := by rfl

@[simp, grind =] theorem canonicalSpecConst_zero_zero :
    canonicalSpecConst 0 0 = (Real.pi : ℂ) := by rfl
@[simp, grind =] theorem canonicalSpecConst_zero_one : canonicalSpecConst 0 1 = 1 := by rfl
@[simp, grind =] theorem canonicalSpecConst_one_zero : canonicalSpecConst 1 0 = -1 := by rfl
@[simp, grind =] theorem canonicalSpecConst_one_one :
    canonicalSpecConst 1 1 = -(Real.pi : ℂ) := by rfl

/-- The normalizing constant `canonicalSpecConst α β` is nonzero for every `(α, β)`. -/
theorem canonicalSpecConst_ne_zero (α β : Fin 2) : canonicalSpecConst α β ≠ 0 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;> simp [Real.pi_ne_zero]

/-- Elementary canonical product factor at index `n : ℕ+` for eigenvalue sequence `Λ`. -/
noncomputable def canonicalSpecFactor (α β : Fin 2) (Λ : ℕ+ → ℂ) (n : ℕ+) (μ : ℂ) : ℂ :=
  if α = 1 ∧ β = 1 ∧ n = 1 then Λ 1 - μ
  else (Λ n - μ) / ((asympNode α β n : ℝ) : ℂ) ^ 2

theorem canonicalSpecFactor_def (α β : Fin 2) (Λ : ℕ+ → ℂ) (n : ℕ+) :
    canonicalSpecFactor α β Λ n =
      fun μ ↦ if α = 1 ∧ β = 1 ∧ n = 1 then Λ 1 - μ
        else (Λ n - μ) / ((asympNode α β n : ℝ) : ℂ) ^ 2 := by rfl

@[simp, grind =] theorem canonicalSpecFactor_apply (α β : Fin 2) (Λ : ℕ+ → ℂ) (n : ℕ+)
    (μ : ℂ) :
    canonicalSpecFactor α β Λ n μ =
      if α = 1 ∧ β = 1 ∧ n = 1 then Λ 1 - μ
      else (Λ n - μ) / ((asympNode α β n : ℝ) : ℂ) ^ 2 := by rfl

/-- Value of `canonicalSpecFactor 1 1 Λ 1 μ`, equal to `Λ 1 - μ`. -/
theorem canonicalSpecFactor_one_one_one (Λ : ℕ+ → ℂ) (μ : ℂ) :
    canonicalSpecFactor 1 1 Λ 1 μ = Λ 1 - μ := by
  rw [canonicalSpecFactor_apply]; simp

/-- Value of `canonicalSpecFactor α β Λ n μ` away from `(α, β, n) = (1, 1, 1)`. -/
theorem canonicalSpecFactor_of_ne {α β : Fin 2} (Λ : ℕ+ → ℂ) {n : ℕ+}
    (hn : ¬ (α = 1 ∧ β = 1 ∧ n = 1)) (μ : ℂ) :
    canonicalSpecFactor α β Λ n μ = (Λ n - μ) / ((asympNode α β n : ℝ) : ℂ) ^ 2 := by
  rw [canonicalSpecFactor_apply, ite_eq_right (fun h ↦ (hn h).elim)]

/-- Canonical Hadamard product `canonicalSpecConst α β * ∏' n : ℕ+, canonicalSpecFactor α β Λ n μ`.
-/
noncomputable def canonicalSpecProd (α β : Fin 2) (Λ : ℕ+ → ℂ) (μ : ℂ) : ℂ :=
  canonicalSpecConst α β * ∏' n : ℕ+, canonicalSpecFactor α β Λ n μ

theorem canonicalSpecProd_def (α β : Fin 2) (Λ : ℕ+ → ℂ) :
    canonicalSpecProd α β Λ =
      fun μ ↦ canonicalSpecConst α β * ∏' n : ℕ+, canonicalSpecFactor α β Λ n μ := by rfl

@[simp, grind =] theorem canonicalSpecProd_apply (α β : Fin 2) (Λ : ℕ+ → ℂ) (μ : ℂ) :
    canonicalSpecProd α β Λ μ =
      canonicalSpecConst α β * ∏' n : ℕ+, canonicalSpecFactor α β Λ n μ := by rfl

private lemma asympNode_ge_half_coe {α β : Fin 2} {n : ℕ+}
    (hn : ¬ (α = 1 ∧ β = 1 ∧ n = 1)) : ((n : ℕ) : ℝ) / 2 ≤ asympNode α β n := by
  have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [asympNode_zero_zero]; linarith
  · rw [asympNode_zero_one]; linarith
  · rw [asympNode_one_zero]; linarith
  · have hn_ne : (n : ℕ) ≠ 1 := fun h ↦ hn ⟨rfl, rfl, PNat.eq h⟩
    have hn2 : (2 : ℝ) ≤ ((n : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne n.pos hn_ne.symm)
    rw [asympNode_one_one]; linarith

private lemma asympNode_coe_ne_zero {α β : Fin 2} {n : ℕ+}
    (hn : ¬ (α = 1 ∧ β = 1 ∧ n = 1)) : ((asympNode α β n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (asympNode_pos_iff.mpr hn).ne'

private lemma canonicalSpecFactor_eq_one_add {α β : Fin 2} {Λ : ℕ+ → ℂ} {n : ℕ+}
    (hn : ¬ (α = 1 ∧ β = 1 ∧ n = 1)) (μ : ℂ) :
    canonicalSpecFactor α β Λ n μ =
      1 + (Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2 - μ) /
        ((asympNode α β n : ℝ) : ℂ) ^ 2 := by
  rw [canonicalSpecFactor_of_ne Λ hn]
  have hne := asympNode_coe_ne_zero hn
  field_simp [hne]; ring

private lemma summable_inv_pnat_sq : Summable (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact h.comp_injective PNat.coe_injective

private lemma tendsto_pnat_coe_atTop : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨b + 1, Nat.succ_pos b⟩, fun _ hn ↦ (Nat.le_succ b).trans hn⟩

private lemma tendsto_asympNode_atTop (α β : Fin 2) : Tendsto (asympNode α β) atTop atTop := by
  have hcoe : Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_pnat_coe_atTop
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_)
    (hcoe.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  rw [asympNode_def]
  have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
  have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
  linarith

private lemma norm_factor_sub_one_le {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2)
    {n : ℕ+} (hn : ¬ (α = 1 ∧ β = 1 ∧ n = 1)) {R : ℝ} {μ : ℂ} (hμ : ‖μ‖ ≤ R) :
    ‖canonicalSpecFactor α β Λ n μ - 1‖ ≤
      4 * (ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) + R) *
        (((n : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [canonicalSpecFactor_eq_one_add hn, add_sub_cancel_left, norm_div, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (asympNode_nonneg α β n)]
  have hnum : ‖Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2 - μ‖ ≤
      ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) + R :=
    (norm_sub_le _ _).trans (add_le_add (norm_apply_le_ell2SeqNorm hΛ n) hμ)
  have hhalf := asympNode_ge_half_coe hn
  have hsq : (((n : ℕ) : ℝ) ^ 2) / 4 ≤ asympNode α β n ^ 2 := by
    have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) / 2 := by positivity
    nlinarith
  calc ‖Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2 - μ‖ / asympNode α β n ^ 2
      ≤ (ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) + R) /
          (((n : ℕ) : ℝ) ^ 2 / 4) :=
        div_le_div₀ (add_nonneg (ell2SeqNorm_nonneg _) ((norm_nonneg μ).trans hμ)) hnum
          (by positivity) hsq
    _ = 4 * (ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) + R) *
          (((n : ℕ) : ℝ) ^ 2)⁻¹ := by ring

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun μ ↦ ∏ i ∈ s, f i μ) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s ha ih =>
    have heq : (fun μ ↦ ∏ i ∈ insert a s, f i μ) = fun μ ↦ f a μ * ∏ i ∈ s, f i μ := by
      ext μ; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun μ ↦ ∏ i ∈ s, f i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun μ ↦ ∏ i ∈ insert a s, f i μ) = fun μ ↦ f a μ * ∏ i ∈ s, f i μ := by
      ext μ; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_norm_le_on_compact {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ μ ∈ K, ‖μ‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨μ, _, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖μ‖, norm_nonneg _, fun z hz ↦ hmax hz⟩

private lemma hasProdLocallyUniformly_of_one_add_bound {ι : Type*} (f : ι → ℂ → ℂ)
    (hcts : ∀ i, Continuous (f i))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ u : ι → ℝ, Summable u ∧
      ∀ᶠ i in cofinite, ∀ μ ∈ K, ‖f i μ - 1‖ ≤ u i) :
    HasProdLocallyUniformly f (fun μ ↦ ∏' i : ι, f i μ) := by
  have hm_loc : MultipliableLocallyUniformly f := by
    refine ⟨fun μ ↦ ∏' i : ι, f i μ, hasProdLocallyUniformly_of_forall_compact fun K hK ↦ ?_⟩
    obtain ⟨u, hu, hcof⟩ := hb K hK
    have h1 := Summable.hasProdUniformlyOn_one_add hK hu hcof fun i ↦
      ((hcts i).sub continuous_const).continuousOn
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    refine h1.tendstoUniformlyOn.congr_right (fun μ _ ↦ ?_) |>.congr
      (Eventually.of_forall fun s μ _ ↦ ?_)
    · simp_rw [add_sub_cancel]
    · simp_rw [add_sub_cancel]
  exact hm_loc.hasProdLocallyUniformly

private lemma hasProd_ite_mem {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ) : HasProd (fun n : ι ↦ if n ∈ s then f n else 1) (∏ n ∈ s, f n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmul : (fun n : ι ↦ if n ∈ insert a s then f n else 1) =
        fun n ↦ (if n = a then f a else 1) * (if n ∈ s then f n else 1) := by
      ext n; by_cases hna : n = a
      · subst hna; simp [ha]
      · simp [Finset.mem_insert, hna]
    rw [hmul, Finset.prod_insert ha]
    exact (hasProd_ite_eq a (f a)).mul ih

/-! ### 2. Locally uniform convergence, entireness, and zero multiplicities -/

/-- For every `μ : ℂ`, the infinite product of `canonicalSpecFactor α β Λ n μ` is multipliable
whenever `Λ n - z_n^2 ∈ ℓ_2`. -/
theorem multipliable_canonicalSpecFactor {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) (μ : ℂ) :
    Multipliable (fun n : ℕ+ ↦ canonicalSpecFactor α β Λ n μ) := by
  let tail : ℕ+ → ℂ := fun n ↦ if n = 1 then 0 else canonicalSpecFactor α β Λ n μ - 1
  have htail : Summable (fun n : ℕ+ ↦ ‖tail n‖) := by
    let C : ℝ := 4 * (ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) + ‖μ‖)
    have hC : 0 ≤ C := mul_nonneg (by norm_num)
      (add_nonneg (ell2SeqNorm_nonneg _) (norm_nonneg _))
    refine (summable_inv_pnat_sq.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn1 : n = 1
    · simp only [tail, hn1, ↓reduceIte, norm_zero]; exact mul_nonneg hC (by positivity)
    · simp only [tail, hn1, ↓reduceIte]
      exact norm_factor_sub_one_le hΛ (fun h ↦ hn1 h.2.2) le_rfl
  have hm : Multipliable (fun n : ℕ+ ↦ 1 + tail n) := multipliable_one_add_of_summable htail
  have h1 : Multipliable (fun n : ℕ+ ↦ if n = 1 then canonicalSpecFactor α β Λ 1 μ else 1) :=
    ⟨canonicalSpecFactor α β Λ 1 μ, hasProd_single 1 fun _ hb ↦ ite_eq_right hb⟩
  have hmul : (fun n : ℕ+ ↦ (if n = 1 then canonicalSpecFactor α β Λ 1 μ else 1) * (1 + tail n)) =
      fun n : ℕ+ ↦ canonicalSpecFactor α β Λ n μ := by
    ext n; by_cases hn1 : n = 1
    · subst hn1; simp [tail]
    · simp [tail, hn1]
  rw [← hmul]; exact h1.mul hm

/-- Locally uniform convergence of `∏' n : ℕ+, canonicalSpecFactor α β Λ n μ` on `ℂ`. -/
theorem hasProdLocallyUniformly_canonicalSpecFactor {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) :
    HasProdLocallyUniformly (canonicalSpecFactor α β Λ)
      (fun μ ↦ ∏' n : ℕ+, canonicalSpecFactor α β Λ n μ) := by
  refine hasProdLocallyUniformly_of_one_add_bound (canonicalSpecFactor α β Λ) (fun n ↦ ?_)
    (fun K hK ↦ ?_)
  · by_cases hn : α = 1 ∧ β = 1 ∧ n = 1
    · rcases hn with ⟨rfl, rfl, rfl⟩
      rw [funext (canonicalSpecFactor_one_one_one Λ)]; exact continuous_const.sub continuous_id
    · rw [funext (canonicalSpecFactor_of_ne Λ hn)]
      exact (continuous_const.sub continuous_id).div_const _
  · obtain ⟨R, _, hR⟩ := exists_norm_le_on_compact hK
    refine ⟨fun n ↦ 4 * (ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) + R) *
      (((n : ℕ) : ℝ) ^ 2)⁻¹, summable_inv_pnat_sq.mul_left _, ?_⟩
    refine Filter.eventually_cofinite.mpr ((Set.finite_singleton (1 : ℕ+)).subset fun n hn ↦ ?_)
    by_contra hn1
    exact hn fun μ hμ ↦ norm_factor_sub_one_le hΛ (fun h ↦ hn1 h.2.2) (hR μ hμ)

/-- Under `Λ n - z_n^2 ∈ ℓ_2`, the canonical spectral product `canonicalSpecProd α β Λ` is entire.
-/
@[fun_prop]
theorem differentiable_canonicalSpecProd {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) :
    Differentiable ℂ (canonicalSpecProd α β Λ) := by
  have hloc := (hasProdLocallyUniformly_canonicalSpecFactor hΛ).hasProdLocallyUniformlyOn
    (s := Set.univ)
  have hdiff : ∀ s : Finset ℕ+,
      DifferentiableOn ℂ (fun μ ↦ ∏ n ∈ s, canonicalSpecFactor α β Λ n μ) Set.univ :=
    fun s ↦ differentiableOn_finset_prod s fun n _ ↦ by
      by_cases hn : α = 1 ∧ β = 1 ∧ n = 1
      · rcases hn with ⟨rfl, rfl, rfl⟩
        rw [funext (canonicalSpecFactor_one_one_one Λ)]
        exact (differentiable_const _ |>.sub differentiable_id).differentiableOn
      · rw [funext (canonicalSpecFactor_of_ne Λ hn)]
        exact ((differentiable_const _ |>.sub differentiable_id).div_const _).differentiableOn
  have htprod : Differentiable ℂ (fun μ ↦ ∏' n : ℕ+, canonicalSpecFactor α β Λ n μ) :=
    differentiableOn_univ.mp <|
      hloc.differentiableOn (Eventually.of_forall hdiff) isOpen_univ
  simpa [canonicalSpecProd_def] using htprod.const_mul (canonicalSpecConst α β)

/-- `canonicalSpecProd α β Λ` is complex analytic everywhere on `ℂ`. -/
@[fun_prop]
theorem analyticAt_canonicalSpecProd {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) (μ : ℂ) :
    AnalyticAt ℂ (canonicalSpecProd α β Λ) μ :=
  (differentiable_canonicalSpecProd hΛ).analyticAt μ

private lemma exists_tail_bound_ball {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) (μ₀ : ℂ) :
    ∃ (N : ℕ+) (u : ℕ+ → ℝ),
      Summable u ∧ (∀ n : ℕ+, 0 ≤ u n) ∧ (∀ n : ℕ+, N < n → u n ≤ 1 / 2) ∧
      (∀ n : ℕ+, N < n → ∀ μ ∈ Metric.ball μ₀ 1,
        ‖canonicalSpecFactor α β Λ n μ - 1‖ ≤ u n) := by
  let R : ℝ := ‖μ₀‖ + 1
  let C : ℝ := ell2SeqNorm (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2)
  let v : ℕ+ → ℝ := fun n ↦ 4 * (C + R) * (((n : ℕ) : ℝ) ^ 2)⁻¹
  have hv_sum : Summable v := summable_inv_pnat_sq.mul_left _
  have hv_nn : ∀ n : ℕ+, 0 ≤ v n := fun n ↦ by
    have hCR : 0 ≤ C + R := add_nonneg (ell2SeqNorm_nonneg _) (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num) hCR) (by positivity)
  have hv_tend : Tendsto v atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)
    simpa [v] using (hnat.comp tendsto_pnat_coe_atTop).const_mul (4 * (C + R))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hv_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max N₀ 1, v, hv_sum, hv_nn,
    fun n hn ↦ hN₀ n (le_trans (le_max_left N₀ 1) hn.le), fun n hn μ hμ ↦ ?_⟩
  have hn1 : ¬ (α = 1 ∧ β = 1 ∧ n = 1) := fun h ↦ by
    have hlt : (1 : ℕ+) < n := lt_of_le_of_lt (le_max_right N₀ 1) hn
    rw [h.2.2] at hlt; exact lt_irrefl _ hlt
  have hμR : ‖μ‖ ≤ R := by
    have hdist : ‖μ - μ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
    calc ‖μ‖ = ‖(μ - μ₀) + μ₀‖ := by ring_nf
      _ ≤ ‖μ - μ₀‖ + ‖μ₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖μ₀‖ := by linarith
      _ = R := by ring
  exact norm_factor_sub_one_le hΛ hn1 hμR

/-- Whenever `Λ n - z_n^2 ∈ ℓ_2`, every fiber `{n : ℕ+ | Λ n = μ}` is finite. -/
theorem finite_setOf_eq_of_memℓp {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) (μ : ℂ) :
    {n : ℕ+ | Λ n = μ}.Finite := by
  obtain ⟨N, u, _, _, hu_half, ha_le⟩ := exists_tail_bound_ball hΛ μ
  refine (Finset.Icc (1 : ℕ+) N).finite_toSet.subset fun n hn ↦ ?_
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_Icc, one_le, true_and, not_le] at hnot
  have hn1 : ¬ (α = 1 ∧ β = 1 ∧ n = 1) := fun h ↦ by
    have hlt : (1 : ℕ+) < n := lt_of_le_of_lt (one_le : (1 : ℕ+) ≤ N) hnot
    rw [h.2.2] at hlt; exact lt_irrefl _ hlt
  have hbd := (ha_le n hnot μ (Metric.mem_ball_self zero_lt_one)).trans (hu_half n hnot)
  have hfac : canonicalSpecFactor α β Λ n μ = 0 := by
    rw [canonicalSpecFactor_of_ne Λ hn1, Set.mem_ofPred_eq.mp hn, sub_self, zero_div]
  rw [hfac, zero_sub, norm_neg, norm_one] at hbd; linarith

private lemma analyticOrderAt_finset_prod {s : Finset ℕ+} {g : ℕ+ → ℂ → ℂ} {μ : ℂ}
    (hg : ∀ n ∈ s, AnalyticAt ℂ (g n) μ) :
    analyticOrderAt (fun z ↦ ∏ n ∈ s, g n z) μ = ∑ n ∈ s, analyticOrderAt (g n) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha' : AnalyticAt ℂ (g a) μ := hg a (Finset.mem_insert_self a s)
    have hs' : AnalyticAt ℂ (fun z ↦ ∏ n ∈ s, g n z) μ :=
      Finset.analyticAt_fun_prod s fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)
    have heq : (fun z ↦ ∏ n ∈ insert a s, g n z) = g a * fun z ↦ ∏ n ∈ s, g n z := by
      ext z; exact Finset.prod_insert ha
    rw [heq, analyticOrderAt_mul ha' hs', ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn),
      Finset.sum_insert ha]

private lemma analyticOrderAt_canonicalSpecFactor {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (n : ℕ+) (μ : ℂ) :
    analyticOrderAt (canonicalSpecFactor α β Λ n) μ = if Λ n = μ then (1 : ℕ∞) else 0 := by
  let c : ℂ := if α = 1 ∧ β = 1 ∧ n = 1 then -1 else -(((asympNode α β n : ℝ) : ℂ) ^ 2)⁻¹
  have hc0 : c ≠ 0 := by
    by_cases hn : α = 1 ∧ β = 1 ∧ n = 1
    · simp [c, hn]
    · simp only [c, ite_eq_right (fun h ↦ (hn h).elim), neg_ne_zero]
      exact inv_ne_zero (pow_ne_zero 2 (asympNode_coe_ne_zero hn))
  have heq : canonicalSpecFactor α β Λ n = (fun _ ↦ c) * (· - Λ n) := by
    ext z
    by_cases hn : α = 1 ∧ β = 1 ∧ n = 1
    · rcases hn with ⟨rfl, rfl, rfl⟩
      have hc1 : c = -1 := by simp [c]
      rw [hc1, Pi.mul_apply, canonicalSpecFactor_one_one_one]; ring
    · simp only [c, ite_eq_right (fun h ↦ (hn h).elim), Pi.mul_apply,
        canonicalSpecFactor_of_ne Λ hn]
      ring
  rw [heq, analyticOrderAt_mul analyticAt_const (by fun_prop),
    (analyticAt_const : AnalyticAt ℂ (fun _ ↦ c) μ).analyticOrderAt_eq_zero.mpr hc0, zero_add]
  by_cases h : Λ n = μ
  · subst h; simp
  · rw [ite_eq_right (fun h' ↦ (h h').elim), analyticOrderAt_id_sub_const_of_ne (Ne.symm h)]

private noncomputable def tailFactor (α β : Fin 2) (Λ : ℕ+ → ℂ) (N n : ℕ+) (z : ℂ) : ℂ :=
  if n ≤ N then 1 else canonicalSpecFactor α β Λ n z

private lemma tailFactor_props {α β : Fin 2} {Λ : ℕ+ → ℂ} {μ₀ : ℂ} {N : ℕ+} {u : ℕ+ → ℝ}
    (hu_sum : Summable u) (hu_nn : ∀ n : ℕ+, 0 ≤ u n)
    (hu_half : ∀ n : ℕ+, N < n → u n ≤ 1 / 2)
    (ha_le : ∀ n : ℕ+, N < n → ∀ μ ∈ Metric.ball μ₀ 1,
      ‖canonicalSpecFactor α β Λ n μ - 1‖ ≤ u n) :
    DifferentiableOn ℂ (fun z ↦ ∏' n : ℕ+, tailFactor α β Λ N n z) (Metric.ball μ₀ 1) ∧
    (∀ z ∈ Metric.ball μ₀ 1, (∏' n : ℕ+, tailFactor α β Λ N n z) ≠ 0) ∧
    (∀ z ∈ Metric.ball μ₀ 1, (∏' n : ℕ+, canonicalSpecFactor α β Λ n z) =
      (∏ n ∈ Finset.Icc (1 : ℕ+) N, canonicalSpecFactor α β Λ n z) *
        ∏' n : ℕ+, tailFactor α β Λ N n z) := by
  let a : ℕ+ → ℂ → ℂ := fun n z ↦ tailFactor α β Λ N n z - 1
  have ha_bd : ∀ n : ℕ+, ∀ z ∈ Metric.ball μ₀ 1, ‖a n z‖ ≤ u n := fun n z hz ↦ by
    by_cases hn : n ≤ N
    · simp only [a, tailFactor, hn, ↓reduceIte, sub_self, norm_zero]; exact hu_nn n
    · have hgt : N < n := lt_of_not_ge hn
      simp only [a, tailFactor, hn, ↓reduceIte]; exact ha_le n hgt z hz
  have hlog := hu_sum.hasSumUniformlyOn_log_one_add (Eventually.of_forall ha_bd)
  have hcts : ∀ n : ℕ+, ContinuousOn (a n) (Metric.ball μ₀ 1) := fun n ↦ by
    by_cases hn : n ≤ N
    · simp only [a, tailFactor, hn, ↓reduceIte, sub_self]; exact continuousOn_const
    · have hn1 : ¬ (α = 1 ∧ β = 1 ∧ n = 1) := fun h ↦ by
        have hlt : (1 : ℕ+) < n := lt_of_le_of_lt (one_le : (1 : ℕ+) ≤ N) (lt_of_not_ge hn)
        rw [h.2.2] at hlt; exact lt_irrefl _ hlt
      have heq_a : a n = fun z ↦ canonicalSpecFactor α β Λ n z - 1 :=
        funext fun z ↦ by simp [a, tailFactor, hn]
      rw [heq_a, funext (canonicalSpecFactor_of_ne Λ hn1)]
      exact (((continuous_const.sub continuous_id).div_const _).continuousOn).sub
        continuousOn_const
  have hprod_unif : HasProdLocallyUniformlyOn (tailFactor α β Λ N)
      (fun z ↦ ∏' n : ℕ+, tailFactor α β Λ N n z) (Metric.ball μ₀ 1) := by
    have h1 := Summable.hasProdLocallyUniformlyOn_one_add Metric.isOpen_ball hu_sum
      (Eventually.of_forall ha_bd) hcts
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h1 ⊢
    have hfn : ∀ n z, (1 : ℂ) + a n z = tailFactor α β Λ N n z := fun n z ↦ by simp [a]
    refine (h1.congr_right fun z _ ↦ tprod_congr fun n ↦ hfn n z).congr fun s z _ ↦
      Finset.prod_congr rfl fun n _ ↦ hfn n z
  have hdiff : DifferentiableOn ℂ (fun z ↦ ∏' n : ℕ+, tailFactor α β Λ N n z)
      (Metric.ball μ₀ 1) := by
    refine hprod_unif.differentiableOn (Eventually.of_forall fun s ↦ ?_) Metric.isOpen_ball
    exact differentiableOn_finset_prod s fun n _ ↦ by
      by_cases hn : n ≤ N
      · have heq_t : tailFactor α β Λ N n = fun _ ↦ (1 : ℂ) :=
          funext fun z ↦ by simp [tailFactor, hn]
        rw [heq_t]; exact differentiableOn_const _
      · have hn1 : ¬ (α = 1 ∧ β = 1 ∧ n = 1) := fun h ↦ by
          have hlt : (1 : ℕ+) < n := lt_of_le_of_lt (one_le : (1 : ℕ+) ≤ N) (lt_of_not_ge hn)
          rw [h.2.2] at hlt; exact lt_irrefl _ hlt
        have heq_t : tailFactor α β Λ N n = canonicalSpecFactor α β Λ n :=
          funext fun z ↦ by simp [tailFactor, hn]
        rw [heq_t, funext (canonicalSpecFactor_of_ne Λ hn1)]
        exact ((differentiable_const _ |>.sub differentiable_id).div_const _).differentiableOn
  refine ⟨hdiff, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hne : ∀ n : ℕ+, 1 + a n z ≠ 0 := fun n h0 ↦ by
      by_cases hn : n ≤ N
      · simp [a, tailFactor, hn] at h0
      · have hgt : N < n := lt_of_not_ge hn
        have hbd := (ha_bd n z hz).trans (hu_half n hgt)
        have h1 : a n z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [h1, norm_neg, norm_one] at hbd; linarith
    have hsum_log : Summable (fun n : ℕ+ ↦ Complex.log (1 + a n z)) :=
      (hlog.hasSum hz).summable
    have hcexp := Complex.cexp_tsum_eq_tprod hne hsum_log
    have hfn : (fun n : ℕ+ ↦ 1 + a n z) = fun n ↦ tailFactor α β Λ N n z :=
      funext fun n ↦ by simp [a]
    rw [hfn] at hcexp
    rw [← hcexp]
    exact Complex.exp_ne_zero _
  · have htail_mult : Multipliable (fun n : ℕ+ ↦ tailFactor α β Λ N n z) := by
      have hfn : (fun n : ℕ+ ↦ 1 + a n z) = fun n ↦ tailFactor α β Λ N n z :=
        funext fun n ↦ by simp [a]
      rw [← hfn]
      exact multipliable_one_add_of_summable (hu_sum.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ha_bd n z hz)
    have hpref : HasProd (fun n : ℕ+ ↦ if n ∈ Finset.Icc (1 : ℕ+) N then
        canonicalSpecFactor α β Λ n z else 1)
        (∏ n ∈ Finset.Icc (1 : ℕ+) N, canonicalSpecFactor α β Λ n z) :=
      hasProd_ite_mem _ _
    have hp := hpref.mul htail_mult.hasProd
    have hfn : (fun n : ℕ+ ↦ (if n ∈ Finset.Icc (1 : ℕ+) N then
        canonicalSpecFactor α β Λ n z else 1) * tailFactor α β Λ N n z) =
        fun n ↦ canonicalSpecFactor α β Λ n z := funext fun n ↦ by
      by_cases hn : n ≤ N
      · have hmem : n ∈ Finset.Icc (1 : ℕ+) N := Finset.mem_Icc.mpr ⟨one_le, hn⟩
        simp [tailFactor, hn, hmem]
      · have hmem : n ∉ Finset.Icc (1 : ℕ+) N := fun h ↦ hn (Finset.mem_Icc.mp h).2
        simp [tailFactor, hn, hmem]
    rw [hfn] at hp
    exact hp.tprod_eq

/-- Exact vanishing order of `canonicalSpecProd α β Λ` at any point `μ : ℂ`: it equals the finite
cardinality `{n : ℕ+ | Λ n = μ}.ncard`. -/
theorem analyticOrderNatAt_canonicalSpecProd {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) (μ : ℂ) :
    analyticOrderNatAt (canonicalSpecProd α β Λ) μ = {n : ℕ+ | Λ n = μ}.ncard := by
  obtain ⟨N, u, hu_sum, hu_nn, hu_half, ha_le⟩ := exists_tail_bound_ball hΛ μ
  obtain ⟨htail_diff, htail_ne, hsplit⟩ := tailFactor_props hu_sum hu_nn hu_half ha_le
  let S : Finset ℕ+ := Finset.Icc (1 : ℕ+) N
  let tail : ℂ → ℂ := fun z ↦ ∏' n : ℕ+, tailFactor α β Λ N n z
  have htail_ana : AnalyticAt ℂ tail μ :=
    htail_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hev : canonicalSpecProd α β Λ =ᶠ[𝓝 μ]
      fun z ↦ (canonicalSpecConst α β * tail z) * ∏ n ∈ S, canonicalSpecFactor α β Λ n z := by
    refine eventually_of_mem (Metric.ball_mem_nhds μ zero_lt_one) fun z hz ↦ ?_
    rw [canonicalSpecProd_apply, hsplit z hz]; ring
  have hpre_ana : AnalyticAt ℂ (fun z ↦ canonicalSpecConst α β * tail z) μ :=
    analyticAt_const.mul htail_ana
  have hpre_ne : canonicalSpecConst α β * tail μ ≠ 0 :=
    mul_ne_zero (canonicalSpecConst_ne_zero α β) (htail_ne μ (Metric.mem_ball_self zero_lt_one))
  have hS_ana : ∀ n ∈ S, AnalyticAt ℂ (canonicalSpecFactor α β Λ n) μ := fun n _ ↦ by
    by_cases hn : α = 1 ∧ β = 1 ∧ n = 1
    · rcases hn with ⟨rfl, rfl, rfl⟩
      rw [funext (canonicalSpecFactor_one_one_one Λ)]; fun_prop
    · rw [funext (canonicalSpecFactor_of_ne Λ hn)]; fun_prop
  have hS_prod_ana : AnalyticAt ℂ (fun z ↦ ∏ n ∈ S, canonicalSpecFactor α β Λ n z) μ :=
    Finset.analyticAt_fun_prod S hS_ana
  have hord : analyticOrderAt (canonicalSpecProd α β Λ) μ =
      ∑ n ∈ S, (if Λ n = μ then (1 : ℕ∞) else 0) := by
    rw [analyticOrderAt_congr hev,
      show (fun z ↦ (canonicalSpecConst α β * tail z) * ∏ n ∈ S, canonicalSpecFactor α β Λ n z) =
        (fun z ↦ canonicalSpecConst α β * tail z) *
          (fun z ↦ ∏ n ∈ S, canonicalSpecFactor α β Λ n z) from rfl,
      analyticOrderAt_mul hpre_ana hS_prod_ana,
      hpre_ana.analyticOrderAt_eq_zero.mpr hpre_ne, zero_add,
      analyticOrderAt_finset_prod hS_ana]
    exact Finset.sum_congr rfl fun n _ ↦ analyticOrderAt_canonicalSpecFactor n μ
  have hord_nat : analyticOrderNatAt (canonicalSpecProd α β Λ) μ =
      ∑ n ∈ S, (if Λ n = μ then 1 else 0) := by
    have hcast : (∑ n ∈ S, (if Λ n = μ then (1 : ℕ∞) else 0)) =
        ((∑ n ∈ S, (if Λ n = μ then 1 else 0) : ℕ) : ℕ∞) := by
      push_cast; refine Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
    rw [analyticOrderNatAt, hord, hcast, ENat.toNat_natCast]
  rw [hord_nat]
  have hsub : {n : ℕ+ | Λ n = μ} ⊆ (S : Set ℕ+) := by
    intro n hn
    by_contra hnot
    simp only [S, Finset.mem_coe, Finset.mem_Icc, one_le, true_and, not_le] at hnot
    have hbd := (ha_le n hnot μ (Metric.mem_ball_self zero_lt_one)).trans (hu_half n hnot)
    have hn1 : ¬ (α = 1 ∧ β = 1 ∧ n = 1) := fun h ↦ by
      have hlt : (1 : ℕ+) < n := lt_of_le_of_lt (one_le : (1 : ℕ+) ≤ N) hnot
      rw [h.2.2] at hlt; exact lt_irrefl _ hlt
    have hfac : canonicalSpecFactor α β Λ n μ = 0 := by
      rw [canonicalSpecFactor_of_ne Λ hn1, Set.mem_ofPred_eq.mp hn, sub_self, zero_div]
    rw [hfac, zero_sub, norm_neg, norm_one] at hbd; linarith
  have hset : {n : ℕ+ | Λ n = μ} = ((S.filter (fun n ↦ Λ n = μ) : Finset ℕ+) : Set ℕ+) := by
    ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun hn ↦ ⟨hsub hn, hn⟩, fun hn ↦ hn.2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]

/-- `canonicalSpecProd α β Λ` is not the zero function whenever `Λ n - z_n^2 ∈ ℓ_2`. -/
theorem canonicalSpecProd_ne_zero_fun {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) :
    canonicalSpecProd α β Λ ≠ 0 := by
  intro hzero
  obtain ⟨N, u, hu_sum, hu_nn, hu_half, ha_le⟩ := exists_tail_bound_ball hΛ 0
  obtain ⟨_, htail_ne, hsplit⟩ := tailFactor_props hu_sum hu_nn hu_half ha_le
  let S : Finset ℕ+ := Finset.Icc (1 : ℕ+) N
  have hinf : (Metric.ball (0 : ℂ) 1).Infinite := by
    refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ ((((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
      fun a b hab ↦ ?_).mono ?_
    · have hre := Complex.ofReal_injective hab
      have hnat : ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) := inv_injective hre
      exact Nat.add_right_cancel (Nat.cast_injective hnat)
    · rintro _ ⟨k, rfl⟩
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨μ, hμ_ball, hμ_not⟩ := (hinf.sdiff (Finset.finite_toSet (Finset.image Λ S))).nonempty
  have hμ_avoid : ∀ n ∈ S, Λ n ≠ μ := fun n hn hEq ↦ hμ_not <| by
    simp only [Finset.mem_coe, Finset.mem_image]; exact ⟨n, hn, hEq⟩
  have hval : canonicalSpecProd α β Λ μ ≠ 0 := by
    rw [canonicalSpecProd_apply, hsplit μ hμ_ball]
    refine mul_ne_zero (canonicalSpecConst_ne_zero α β) (mul_ne_zero ?_ (htail_ne μ hμ_ball))
    refine Finset.prod_ne_zero_iff.mpr fun n hn ↦ ?_
    have hne : Λ n - μ ≠ 0 := sub_ne_zero.mpr (hμ_avoid n hn)
    by_cases hn1 : α = 1 ∧ β = 1 ∧ n = 1
    · rcases hn1 with ⟨rfl, rfl, rfl⟩; rw [canonicalSpecFactor_one_one_one]; exact hne
    · rw [canonicalSpecFactor_of_ne Λ hn1]
      exact div_ne_zero hne (pow_ne_zero 2 (asympNode_coe_ne_zero hn1))
  exact hval (congrFun hzero μ)

/-! ### 3. Euler's cosine product and evaluation on asymptotic nodes -/

private lemma multipliable_euler_cos (z : ℂ) :
    Multipliable (fun k : ℕ ↦ (1 : ℂ) - z ^ 2 / ((k : ℂ) + 1 / 2) ^ 2) := by
  have h : Summable (fun k : ℕ ↦ ‖-(z ^ 2 / ((k : ℂ) + 1 / 2) ^ 2)‖) := by
    have hs : Summable (fun k : ℕ ↦ 4 * ‖z‖ ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹) := by
      have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact ((h1.comp_injective Nat.succ_injective).mul_left (4 * ‖z‖ ^ 2)).congr fun k ↦ by
        dsimp; push_cast; ring
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_neg, norm_div, norm_pow, norm_pow]
    have hhk : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + 1 / 2‖ := by
      have hr : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
      have hcast : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]; linarith
    have hsq : (((k : ℝ) + 1) ^ 2) / 4 ≤ ‖(k : ℂ) + 1 / 2‖ ^ 2 := by
      have hk0 : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
      nlinarith
    calc ‖z‖ ^ 2 / ‖(k : ℂ) + 1 / 2‖ ^ 2
        ≤ ‖z‖ ^ 2 / (((k : ℝ) + 1) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq
      _ = 4 * ‖z‖ ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable h

/-- Euler's infinite product formula for `Complex.cos (π * z)`. -/
theorem tendsto_euler_cos_prod (z : ℂ) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1 / 2) ^ 2))
      atTop (𝓝 (Complex.cos (Real.pi * z))) := by
  let f : ℕ → ℂ → ℂ := fun k w ↦ (1 : ℂ) - w ^ 2 / ((k : ℂ) + 1 / 2) ^ 2
  let G : ℂ → ℂ := fun w ↦ ∏' k : ℕ, f k w
  have hloc : HasProdLocallyUniformly f G := by
    refine hasProdLocallyUniformly_of_one_add_bound f
      (fun k ↦ continuous_const.sub ((continuous_pow 2).div_const _)) (fun K hK ↦ ?_)
    obtain ⟨R, hR0, hR⟩ := exists_norm_le_on_compact hK
    let u : ℕ → ℝ := fun k ↦ 4 * R ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹
    have hu : Summable u := by
      have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact ((h1.comp_injective Nat.succ_injective).mul_left (4 * R ^ 2)).congr fun k ↦ by
        dsimp [u]; push_cast; ring
    refine ⟨u, hu, Eventually.of_forall fun k w hw ↦ ?_⟩
    rw [show f k w - 1 = -(w ^ 2 / ((k : ℂ) + 1 / 2) ^ 2) by simp [f], norm_neg, norm_div,
      norm_pow, norm_pow]
    have hhk : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + 1 / 2‖ := by
      have hr : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
      have hcast : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]; linarith
    have hsq : (((k : ℝ) + 1) ^ 2) / 4 ≤ ‖(k : ℂ) + 1 / 2‖ ^ 2 := by
      have hk0 : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
      nlinarith
    have hwR : ‖w‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR0]; exact hR w hw)
    calc ‖w‖ ^ 2 / ‖(k : ℂ) + 1 / 2‖ ^ 2
        ≤ R ^ 2 / (((k : ℝ) + 1) ^ 2 / 4) :=
          div_le_div₀ (sq_nonneg R) hwR (by positivity) hsq
      _ = u k := by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          simp only [u]; field_simp [hk1]
  have hG_cont : Continuous G :=
    hloc.continuous (Eventually.of_forall fun s ↦ continuous_finset_prod' s fun k _ ↦
      continuous_const.sub ((continuous_pow 2).div_const _)).frequently
  have hsplit (w : ℂ) (N : ℕ) :
      (∏ j ∈ Finset.range (2 * N), ((1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2)) =
        (∏ k ∈ Finset.range N, f k w) *
          (∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, Finset.prod_range_succ]
      have hne1 : ((2 * N : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (2 * N)
      have hne2 : ((2 * N + 1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (2 * N + 1)
      have hneN : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
      have hnh : (N : ℂ) + 1 / 2 ≠ 0 := by
        have hcast : (N : ℂ) + 1 / 2 = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]; exact Complex.ofReal_ne_zero.mpr (by positivity)
      have h1 : (1 : ℂ) - (2 * w) ^ 2 / (((2 * N : ℕ) : ℂ) + 1) ^ 2 = f N w := by
        dsimp only [f]
        have hcast1 : (((2 * N : ℕ) : ℂ) + 1) = 2 * ((N : ℂ) + 1 / 2) := by push_cast; ring
        rw [hcast1, mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 two_ne_zero)]
      have h2 : (1 : ℂ) - (2 * w) ^ 2 / (((2 * N + 1 : ℕ) : ℂ) + 1) ^ 2 =
          (1 : ℂ) - w ^ 2 / ((N : ℂ) + 1) ^ 2 := by
        have hcast2 : (((2 * N + 1 : ℕ) : ℂ) + 1) = 2 * ((N : ℂ) + 1) := by push_cast; ring
        rw [hcast2, mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 two_ne_zero)]
      rw [h1, h2]; ring
  have hG_ne : ∀ w : ℂ, Complex.sin (Real.pi * w) ≠ 0 →
      G w = Complex.cos (Real.pi * w) := fun w hsin ↦ by
    have h2 : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ) * (2 * w) *
        ∏ j ∈ Finset.range (2 * N), ((1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2))
        atTop (𝓝 (Complex.sin (Real.pi * (2 * w)))) :=
      (Complex.tendsto_euler_sin_prod (2 * w)).comp (tendsto_id.const_mul_atTop' zero_lt_two)
    have h1 : Tendsto (fun N : ℕ ↦ 2 * ((Real.pi : ℂ) * w *
        ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)))
        atTop (𝓝 (2 * Complex.sin (Real.pi * w))) :=
      (Complex.tendsto_euler_sin_prod w).const_mul 2
    have hratio := h2.div h1 (mul_ne_zero two_ne_zero hsin)
    have hA : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, f k w) atTop (𝓝 (G w)) :=
      (multipliable_euler_cos w).tendsto_prod_tprod_nat
    have hev : ∀ᶠ N : ℕ in atTop,
        ((Real.pi : ℂ) * (2 * w) *
          ∏ j ∈ Finset.range (2 * N), ((1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2)) /
        (2 * ((Real.pi : ℂ) * w *
          ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2))) =
        ∏ k ∈ Finset.range N, f k w := by
      filter_upwards [h1.eventually_ne (mul_ne_zero two_ne_zero hsin)] with N hN
      rw [hsplit w N]
      calc ((Real.pi : ℂ) * (2 * w) * ((∏ k ∈ Finset.range N, f k w) *
              ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2))) /
            (2 * ((Real.pi : ℂ) * w *
              ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)))
          = ((∏ k ∈ Finset.range N, f k w) * (2 * ((Real.pi : ℂ) * w *
              ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)))) /
            (2 * ((Real.pi : ℂ) * w *
              ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2))) := by ring
        _ = ∏ k ∈ Finset.range N, f k w := mul_div_cancel_right₀ _ hN
    have hlim := tendsto_nhds_unique (hratio.congr' hev) hA
    have htrig : Complex.sin (Real.pi * (2 * w)) / (2 * Complex.sin (Real.pi * w)) =
        Complex.cos (Real.pi * w) := by
      rw [show (Real.pi : ℂ) * (2 * w) = 2 * ((Real.pi : ℂ) * w) by ring,
        Complex.sin_two_mul, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hsin)]
    exact hlim.symm.trans htrig
  have hGz : G z = Complex.cos (Real.pi * z) := by
    by_cases hsin : Complex.sin (Real.pi * z) ≠ 0
    · exact hG_ne z hsin
    · push Not at hsin
      have hcos_ne : Complex.cos (Real.pi * z) ≠ 0 := fun hcos ↦ by
        have h1 := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * z)
        rw [hsin, hcos] at h1; norm_num at h1
      have hG_t : ∀ t ∈ Ioo (0 : ℝ) 1,
          G (z + (t : ℂ)) = Complex.cos (Real.pi * (z + (t : ℂ))) := fun t ht ↦ by
        refine hG_ne (z + (t : ℂ)) ?_
        rw [mul_add, Complex.sin_add, hsin, zero_mul, zero_add]
        refine mul_ne_zero hcos_ne ?_
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
          (mul_lt_of_lt_one_right Real.pi_pos ht.2)).ne'
      have ht_add : Tendsto (fun t : ℝ ↦ z + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).add
          ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds)
      have h1 := hG_cont.continuousAt.tendsto.comp ht_add
      have h2 := ((by fun_prop : Continuous fun w : ℂ ↦
        Complex.cos ((Real.pi : ℂ) * w)).continuousAt (x := z)).tendsto.comp ht_add
      exact tendsto_nhds_unique
        (h1.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hG_t)) h2
  rw [← hGz]
  exact (multipliable_euler_cos z).tendsto_prod_tprod_nat

private lemma exists_complex_sq_eq (μ : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = μ := by
  by_cases hμ : μ = 0
  · exact ⟨0, by simp [hμ]⟩
  · refine ⟨Complex.exp (Complex.log μ / 2), ?_⟩
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log μ / 2) = Complex.log μ by ring,
      Complex.exp_log hμ]

private lemma tprod_euler_sin_div (ρ : ℂ) (hρ : ρ ≠ 0) :
    (Real.pi : ℂ) * (∏' k : ℕ, ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1) ^ 2)) =
      Complex.sin (Real.pi * ρ) / ρ := by
  have hm : Multipliable (fun k : ℕ ↦ (1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1) ^ 2) := by
    have hsum : Summable (fun k : ℕ ↦ ‖-(ρ ^ 2 / ((k : ℂ) + 1) ^ 2)‖) := by
      have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
      refine ((h1.comp_injective Nat.succ_injective).mul_left (‖ρ‖ ^ 2)).congr fun k ↦ ?_
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [Function.comp_apply, norm_neg, norm_div, norm_pow, norm_pow, hcast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0, Nat.cast_succ, div_eq_mul_inv]
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hsum
  have h1 : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ) * ρ *
      ∏ k ∈ Finset.range N, ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1) ^ 2))
      atTop (𝓝 ((Real.pi : ℂ) * ρ * ∏' k : ℕ, ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1) ^ 2))) :=
    (hm.tendsto_prod_tprod_nat).const_mul ((Real.pi : ℂ) * ρ)
  have heq := tendsto_nhds_unique h1 (Complex.tendsto_euler_sin_prod ρ)
  rw [← heq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, hρ]

private lemma tprod_halfInt_eq_cos (ρ : ℂ) :
    (∏' k : ℕ, ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1 / 2) ^ 2)) = Complex.cos (Real.pi * ρ) :=
  tendsto_nhds_unique (multipliable_euler_cos ρ).tendsto_prod_tprod_nat (tendsto_euler_cos_prod ρ)

private lemma tprod_canonicalSpecFactor_zero_zero (ρ : ℂ) :
    (Real.pi : ℂ) * (∏' n : ℕ+, canonicalSpecFactor 0 0
      (fun m ↦ ((asympNode 0 0 m : ℝ) : ℂ) ^ 2) n (ρ ^ 2)) = sincSqrt Real.pi (ρ ^ 2) := by
  by_cases hρ : ρ = 0
  · subst hρ
    have hfn : (fun n : ℕ+ ↦ canonicalSpecFactor 0 0
        (fun k ↦ ((asympNode 0 0 k : ℝ) : ℂ) ^ 2) n 0) = fun _ ↦ 1 := funext fun n ↦ by
      rw [canonicalSpecFactor_of_ne _ (by simp), asympNode_zero_zero]
      have hn0 : (((n : ℕ) : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr n.ne_zero)
      simp [hn0]
    have hs0 : sincSqrt Real.pi 0 = (Real.pi : ℂ) := by simpa using sincSqrt_sq Real.pi 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hfn, tprod_one, mul_one, hs0]
  · have ht := tprod_euler_sin_div ρ hρ
    rw [← sincSqrt_sq_of_ne_zero hρ] at ht
    rw [← ht]; congr 1
    have hfn : (fun k : ℕ ↦ canonicalSpecFactor 0 0
        (fun m ↦ ((asympNode 0 0 m : ℝ) : ℂ) ^ 2) (Equiv.pnatEquivNat.symm k) (ρ ^ 2)) =
        fun k : ℕ ↦ ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1) ^ 2) := funext fun k ↦ by
      rw [canonicalSpecFactor_of_ne _ (by simp), asympNode_zero_zero]
      have hk_coe : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
      rw [hk_coe]
      have hk0 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      push_cast; rw [sub_div, div_self (pow_ne_zero 2 hk0)]
    rw [← Equiv.pnatEquivNat.symm.tprod_eq, hfn]

/-- Exact evaluation of `canonicalSpecProd` at the squared asymptotic nodes `Λ n = z_n^2`: it
coincides identically with `unperturbedCharFun α β μ`. -/
theorem canonicalSpecProd_asympNodes (α β : Fin 2) (μ : ℂ) :
    canonicalSpecProd α β (fun n ↦ ((asympNode α β n : ℝ) : ℂ) ^ 2) μ =
      unperturbedCharFun α β μ := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sq_eq μ
  rw [canonicalSpecProd_apply]
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp only [canonicalSpecConst_zero_zero, unperturbedCharFun_zero_zero]
    exact tprod_canonicalSpecFactor_zero_zero ρ
  · simp only [canonicalSpecConst_zero_one, one_mul, unperturbedCharFun_zero_one, cosSqrt_sq]
    have hfn : (fun k : ℕ ↦ canonicalSpecFactor 0 1
        (fun m ↦ ((asympNode 0 1 m : ℝ) : ℂ) ^ 2) (Equiv.pnatEquivNat.symm k) (ρ ^ 2)) =
        fun k : ℕ ↦ ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1 / 2) ^ 2) := funext fun k ↦ by
      rw [canonicalSpecFactor_of_ne _ (by simp), asympNode_zero_one]
      have hk_coe : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
      rw [hk_coe]
      have hk0 : ((k : ℂ) + 1 / 2) ≠ 0 := by
        have h' : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h']; exact Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      have hsub : ((k + 1 : ℕ) : ℂ) - 1 / 2 = (k : ℂ) + 1 / 2 := by push_cast; ring
      rw [hsub, sub_div, div_self (pow_ne_zero 2 hk0)]
    rw [← Equiv.pnatEquivNat.symm.tprod_eq, hfn, tprod_halfInt_eq_cos]
  · simp only [canonicalSpecConst_one_zero, unperturbedCharFun_one_zero, cosSqrt_sq, neg_mul,
      one_mul, neg_inj]
    have hfn : (fun k : ℕ ↦ canonicalSpecFactor 1 0
        (fun m ↦ ((asympNode 1 0 m : ℝ) : ℂ) ^ 2) (Equiv.pnatEquivNat.symm k) (ρ ^ 2)) =
        fun k : ℕ ↦ ((1 : ℂ) - ρ ^ 2 / ((k : ℂ) + 1 / 2) ^ 2) := funext fun k ↦ by
      rw [canonicalSpecFactor_of_ne _ (by simp), asympNode_one_zero]
      have hk_coe : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
      rw [hk_coe]
      have hk0 : ((k : ℂ) + 1 / 2) ≠ 0 := by
        have h' : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h']; exact Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      have hsub : ((k + 1 : ℕ) : ℂ) - 1 / 2 = (k : ℂ) + 1 / 2 := by push_cast; ring
      rw [hsub, sub_div, div_self (pow_ne_zero 2 hk0)]
    rw [← Equiv.pnatEquivNat.symm.tprod_eq, hfn, tprod_halfInt_eq_cos]
  · simp only [canonicalSpecConst_one_one, unperturbedCharFun_one_one]
    let g₀₀ : ℕ+ → ℂ := fun m ↦ canonicalSpecFactor 0 0
      (fun k ↦ ((asympNode 0 0 k : ℝ) : ℂ) ^ 2) m (ρ ^ 2)
    let g₁₁ : ℕ+ → ℂ := fun n ↦ canonicalSpecFactor 1 1
      (fun m ↦ ((asympNode 1 1 m : ℝ) : ℂ) ^ 2) n (ρ ^ 2)
    let g_head : ℕ+ → ℂ := fun n ↦ if n ∈ ({1} : Finset ℕ+) then g₁₁ n else 1
    let g_tail : ℕ+ → ℂ := fun n ↦ if n = 1 then 1 else g₁₁ n
    have hhead : HasProd g_head (g₁₁ 1) := by
      simpa [g_head] using hasProd_ite_mem ({1} : Finset ℕ+) g₁₁
    have hΛ₀₀ : Memℓp (fun n : ℕ+ ↦
        ((asympNode 0 0 n : ℝ) : ℂ) ^ 2 - ((asympNode 0 0 n : ℝ) : ℂ) ^ 2) 2 := by
      simp only [sub_self]; exact zero_memℓp
    let shift : ℕ+ → ℕ+ := fun m ↦ m + 1
    have hshift : Function.Injective shift := fun a b h ↦
      PNat.eq (Nat.add_right_cancel (congrArg PNat.val h))
    have hnot : ∀ n : ℕ+, n ∉ Set.range shift → g_tail n = 1 := fun n hn ↦ by
      by_cases hn1 : n = 1
      · simp [g_tail, hn1]
      · exfalso; apply hn
        have hgt : 1 < (n : ℕ) := lt_of_le_of_ne n.pos (fun h ↦ hn1 (PNat.eq h.symm))
        refine ⟨⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hgt⟩, PNat.eq ?_⟩
        change ((n : ℕ) - 1) + 1 = (n : ℕ); omega
    have hcomp : g_tail ∘ shift = g₀₀ := funext fun m ↦ by
      have hm1 : shift m ≠ 1 := fun h ↦ by
        have hv := congrArg PNat.val h; change (m : ℕ) + 1 = 1 at hv; exact m.ne_zero (by omega)
      simp only [Function.comp_apply, g_tail, hm1, ↓reduceIte, g₁₁, g₀₀]
      rw [canonicalSpecFactor_of_ne _ (fun h ↦ hm1 h.2.2),
        canonicalSpecFactor_of_ne _ (by simp)]
      have hnode : asympNode 1 1 (shift m) = asympNode 0 0 m := by
        rw [asympNode_one_one, asympNode_zero_zero]
        change (((m : ℕ) + 1 : ℕ) : ℝ) - 1 = ((m : ℕ) : ℝ); push_cast; ring
      rw [hnode]
    have hcomp_prod : HasProd (g_tail ∘ shift) (∏' m : ℕ+, g₀₀ m) := by
      rw [hcomp]; exact (multipliable_canonicalSpecFactor hΛ₀₀ (ρ ^ 2)).hasProd
    have htail : HasProd g_tail (∏' m : ℕ+, g₀₀ m) := (hshift.hasProd_iff hnot).mp hcomp_prod
    have hmul_eq : (fun n : ℕ+ ↦ g_head n * g_tail n) = g₁₁ := funext fun n ↦ by
      by_cases hn1 : n = 1 <;> simp [g_head, g_tail, hn1]
    have hg₁₁_prod : HasProd g₁₁ (g₁₁ 1 * ∏' m : ℕ+, g₀₀ m) := by
      have hp := hhead.mul htail; rwa [hmul_eq] at hp
    change -(Real.pi : ℂ) * (∏' n : ℕ+, g₁₁ n) = ρ ^ 2 * sincSqrt Real.pi (ρ ^ 2)
    rw [hg₁₁_prod.tprod_eq]
    have hg1 : g₁₁ 1 = -(ρ ^ 2) := by
      dsimp only [g₁₁]; rw [canonicalSpecFactor_one_one_one, asympNode_one_one]; simp
    rw [hg1, ← tprod_canonicalSpecFactor_zero_zero ρ]; ring

end Papers.arxiv_2304_02090
end
