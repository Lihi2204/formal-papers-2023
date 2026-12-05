module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kalarickal, David Rotunno, Salil
   Singh, and Tomasz Tkocz, "Convexity properties of sections of 1-symmetric bodies and
   Rademacher sums", arXiv:2312.13922 (v1), https://arxiv.org/abs/2312.13922 (published in
   Proc. Amer. Math. Soc. Ser. B 12 (2025), 187-196). Original paper copyright (c) 2023-2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.IdentDistribIndep

/-!
# Log-Convexity of `L^p` Norms of Rademacher and Symmetric Sums

Formalization of Section 2.2 (Theorem 3, Remark on integral superposition, Corollary 5, and the
nonnegative random variable remark) of Joseph Kalarickal, David Rotunno, Salil Singh, and
Tomasz Tkocz, *"Convexity properties of sections of 1-symmetric bodies and Rademacher sums"*
(`arXiv:2312.13922v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_13922.IsMultLogConvex`: multiplicative log-convexity on a real vector space,
  with `isMultLogConvex_def`, `isMultLogConvex_iff`, `IsMultLogConvex.convexOn_log`,
  `IsMultLogConvex.convexOn_log_of_pos_or_zero`, `IsMultLogConvex.integral`,
  `IsMultLogConvex.sum`, `IsMultLogConvex.expect`, and
  `Papers.arxiv_2312_13922.isMultLogConvex_sSup`.
* `Papers.arxiv_2312_13922.rademacherPosCorrBall`,
  `Papers.arxiv_2312_13922.rademacherDualOptimizer`:
  the nonnegative-correlation `L^q` dual ball and optimizer for Rademacher sums, with
  `rademacherDualOptimizer_mem_posCorrBall` and `rademacher_duality`.
* `Papers.arxiv_2312_13922.convexOn_log_expect_abs_sum_exp_mul_units`,
  `Papers.arxiv_2312_13922.convexOn_log_integral_abs_sum_exp_mul_rademacher`: convexity of
  `t ↦ log E |∑ j, e^{t_j} ε_j|^p` for `n ≥ 1`, `p ≥ 1`, in both the finite sign-cube form
  and on an arbitrary probability space.
* `Papers.arxiv_2312_13922.isMultLogConvex_expect_abs_sum_exp_mul_weights`: weighted sign-cube
  helper for arbitrary real weights `w : Fin n → ℝ`.
* `Papers.arxiv_2312_13922.convexOn_log_integral_abs_sum_exp_mul_sym`: extension to independent
  symmetric random variables in `L^p`.
* `Papers.arxiv_2312_13922.convexOn_log_integral_abs_sum_exp_mul_nonneg`: extension to arbitrary
  nonnegative random variables in `L^p` without independence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.13922v1`):
* Section 1 & Section 2.2 (`thm:radem-log-convex-p`, lines 178–184 and 218–256):
  `Papers.arxiv_2312_13922.rademacherPosCorrBall`,
  `Papers.arxiv_2312_13922.rademacherDualOptimizer`,
  `Papers.arxiv_2312_13922.rademacherDualOptimizer_mem_posCorrBall`,
  `Papers.arxiv_2312_13922.rademacher_duality`,
  `Papers.arxiv_2312_13922.convexOn_log_expect_abs_sum_exp_mul_units`,
  `Papers.arxiv_2312_13922.convexOn_log_integral_abs_sum_exp_mul_rademacher`.
* Section 2.2 (`eq:sum-log-convex`, Remark lines 258–264):
  `Papers.arxiv_2312_13922.IsMultLogConvex.integral`,
  `Papers.arxiv_2312_13922.IsMultLogConvex.sum`.
* Section 2.2 (`cor:all-sym`, lines 266–275):
  `Papers.arxiv_2312_13922.integral_abs_sum_exp_mul_sym_eq_integral_expect`,
  `Papers.arxiv_2312_13922.convexOn_log_integral_abs_sum_exp_mul_sym`.
* Section 2.2 (Nonnegative random variables remark, line 276):
  `Papers.arxiv_2312_13922.convexOn_log_integral_abs_sum_exp_mul_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2312_13922

/-! ### Multiplicative log-convexity and integral superposition -/

section IsMultLogConvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A nonnegative real-valued function `f : E → ℝ` is *multiplicatively log-convex* if
`f (a • x + b • y) ≤ f x ^ a * f y ^ b` for all `x, y : E` and `a, b ≥ 0` with `a + b = 1`. -/
def IsMultLogConvex (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
    ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) ≤ f x ^ a * f y ^ b

/-- Definitional unfolding for `IsMultLogConvex`. -/
theorem isMultLogConvex_def (f : E → ℝ) :
    IsMultLogConvex f =
      ((∀ x, 0 ≤ f x) ∧
        ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ f x ^ a * f y ^ b) :=
  rfl

/-- Characterization of `IsMultLogConvex`. -/
theorem isMultLogConvex_iff {f : E → ℝ} :
    IsMultLogConvex f ↔
      (∀ x, 0 ≤ f x) ∧
        ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ f x ^ a * f y ^ b :=
  Iff.rfl

/-- A multiplicatively log-convex function is pointwise nonnegative. -/
theorem IsMultLogConvex.nonneg {f : E → ℝ} (hf : IsMultLogConvex f) (x : E) : 0 ≤ f x :=
  hf.1 x

/-- Defining multiplicative convexity inequality for `IsMultLogConvex`. -/
theorem IsMultLogConvex.apply_le {f : E → ℝ} (hf : IsMultLogConvex f) (x y : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ f x ^ a * f y ^ b :=
  hf.2 x y a b ha hb hab

/-- If `f` is multiplicatively log-convex and strictly positive everywhere, then `Real.log ∘ f`
is convex on `Set.univ`. -/
theorem IsMultLogConvex.convexOn_log {f : E → ℝ} (hf : IsMultLogConvex f)
    (hpos : ∀ x, 0 < f x) : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := Real.log_le_log (hpos (a • x + b • y)) (hf.apply_le x y ha hb hab)
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) _).ne'
    (Real.rpow_pos_of_pos (hpos y) _).ne',
    Real.log_rpow (hpos x), Real.log_rpow (hpos y)] at h1
  simpa only [smul_eq_mul] using h1

/-- If `f` is multiplicatively log-convex and is either identically zero or strictly positive
everywhere, then `Real.log ∘ f` is convex on `Set.univ`. -/
theorem IsMultLogConvex.convexOn_log_of_pos_or_zero {f : E → ℝ} (hf : IsMultLogConvex f)
    (h : (∀ x, f x = 0) ∨ (∀ x, 0 < f x)) :
    ConvexOn ℝ Set.univ (fun x ↦ Real.log (f x)) := by
  rcases h with hz | hp
  · simpa [hz] using convexOn_const (𝕜 := ℝ) (0 : ℝ) (convex_univ (E := E))
  · exact hf.convexOn_log hp

/-- Every nonnegative constant function is multiplicatively log-convex. -/
theorem IsMultLogConvex.const {c : ℝ} (hc : 0 ≤ c) :
    IsMultLogConvex (fun _ : E ↦ c) := by
  refine ⟨fun _ ↦ hc, fun _ _ a b ha hb hab ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hcp
  · rcases ha.eq_or_lt with rfl | hap
    · rw [zero_add] at hab; simp [hab]
    · simp [Real.zero_rpow hap.ne']
  · rw [← Real.rpow_add hcp, hab, Real.rpow_one]

/-- Multiplying a multiplicatively log-convex function by a nonnegative constant preserves
multiplicative log-convexity. -/
theorem IsMultLogConvex.const_mul {f : E → ℝ} (hf : IsMultLogConvex f) {c : ℝ} (hc : 0 ≤ c) :
    IsMultLogConvex (fun x ↦ c * f x) := by
  refine ⟨fun x ↦ mul_nonneg hc (hf.nonneg x), fun x y a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [Real.mul_rpow hc (hf.nonneg x), Real.mul_rpow hc (hf.nonneg y), mul_mul_mul_comm]
  have h1 : c ≤ c ^ a * c ^ b := (IsMultLogConvex.const (E := E) hc).apply_le 0 0 ha hb hab
  exact (mul_le_mul_of_nonneg_left (hf.apply_le x y ha hb hab) hc).trans
    (mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg (hf.nonneg x) _)
      (Real.rpow_nonneg (hf.nonneg y) _)))

/-- The pointwise product of two multiplicatively log-convex functions is multiplicatively
log-convex. -/
theorem IsMultLogConvex.mul {f g : E → ℝ} (hf : IsMultLogConvex f) (hg : IsMultLogConvex g) :
    IsMultLogConvex (fun x ↦ f x * g x) := by
  refine ⟨fun x ↦ mul_nonneg (hf.nonneg x) (hg.nonneg x), fun x y a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [Real.mul_rpow (hf.nonneg x) (hg.nonneg x), Real.mul_rpow (hf.nonneg y) (hg.nonneg y),
    mul_mul_mul_comm]
  exact mul_le_mul (hf.apply_le x y ha hb hab) (hg.apply_le x y ha hb hab)
    (hg.nonneg (a • x + b • y))
    (mul_nonneg (Real.rpow_nonneg (hf.nonneg x) _) (Real.rpow_nonneg (hf.nonneg y) _))

/-- Raising a multiplicatively log-convex function to a nonnegative real power preserves
multiplicative log-convexity. -/
theorem IsMultLogConvex.rpow {f : E → ℝ} (hf : IsMultLogConvex f) {p : ℝ} (hp : 0 ≤ p) :
    IsMultLogConvex (fun x ↦ f x ^ p) := by
  refine ⟨fun x ↦ Real.rpow_nonneg (hf.nonneg x) p, fun x y a b ha hb hab ↦ ?_⟩
  dsimp only
  calc f (a • x + b • y) ^ p
      ≤ (f x ^ a * f y ^ b) ^ p :=
        Real.rpow_le_rpow (hf.nonneg _) (hf.apply_le x y ha hb hab) hp
    _ = (f x ^ a) ^ p * (f y ^ b) ^ p :=
        Real.mul_rpow (Real.rpow_nonneg (hf.nonneg x) _) (Real.rpow_nonneg (hf.nonneg y) _)
    _ = (f x ^ p) ^ a * (f y ^ p) ^ b := by
        rw [← Real.rpow_mul (hf.nonneg x), mul_comm a p, Real.rpow_mul (hf.nonneg x),
          ← Real.rpow_mul (hf.nonneg y), mul_comm b p, Real.rpow_mul (hf.nonneg y)]

/-- Precomposing a multiplicatively log-convex function with an affine map preserves
multiplicative log-convexity. -/
theorem IsMultLogConvex.comp_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {f : E' → ℝ} (hf : IsMultLogConvex f)
    (L : F →ᵃ[ℝ] E') : IsMultLogConvex (f ∘ L) := by
  refine ⟨fun x ↦ hf.nonneg (L x), fun x y a b ha hb hab ↦ ?_⟩
  change f (L (a • x + b • y)) ≤ f (L x) ^ a * f (L y) ^ b
  rw [Convex.combo_affine_apply hab]
  exact hf.apply_le (L x) (L y) ha hb hab

/-- Exponential of a linear functional is multiplicatively log-convex. -/
theorem isMultLogConvex_exp_linear (l : E →ₗ[ℝ] ℝ) :
    IsMultLogConvex (fun x ↦ Real.exp (l x)) := by
  refine ⟨fun x ↦ (Real.exp_pos (l x)).le, fun x y a b _ _ _ ↦ ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.exp_add,
    ← Real.exp_mul, ← Real.exp_mul, mul_comm a, mul_comm b,
    Real.exp_mul, Real.exp_mul]

/-- The integral of a family of multiplicatively log-convex functions against any nonnegative
measure is multiplicatively log-convex. -/
theorem IsMultLogConvex.integral {𝒜 : Type*} [MeasurableSpace 𝒜] {μ : Measure 𝒜}
    {f : 𝒜 → E → ℝ} (hf : ∀ α, IsMultLogConvex (f α))
    (hint : ∀ x, Integrable (fun α ↦ f α x) μ) :
    IsMultLogConvex (fun x ↦ ∫ α, f α x ∂μ) := by
  refine ⟨fun x ↦ integral_nonneg fun α ↦ (hf α).nonneg x, fun x y a b ha hb hab ↦ ?_⟩
  dsimp only
  have heq : ∀ z, ∫ α, f α z ∂μ = (∫⁻ α, ENNReal.ofReal (f α z) ∂μ).toReal := fun z ↦
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun α ↦ (hf α).nonneg z)
      (hint z).aestronglyMeasurable
  have htop : ∀ z, ∫⁻ α, ENNReal.ofReal (f α z) ∂μ ≠ ⊤ := fun z ↦ by
    have hfin := (hint z).2
    have hcongr : (fun α ↦ ENNReal.ofReal (f α z)) = fun α ↦ ‖f α z‖ₑ := by
      ext α; rw [Real.eNorm_eq_ofReal ((hf α).nonneg z)]
    rw [hcongr]
    exact hfin.ne
  have hae : ∀ z, AEMeasurable (fun α ↦ ENNReal.ofReal (f α z)) μ := fun z ↦
    (hint z).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hle_pt : ∀ α,
      ENNReal.ofReal (f α (a • x + b • y)) ≤
        ENNReal.ofReal (f α x) ^ a * ENNReal.ofReal (f α y) ^ b := fun α ↦ by
    calc ENNReal.ofReal (f α (a • x + b • y))
        ≤ ENNReal.ofReal (f α x ^ a * f α y ^ b) :=
          ENNReal.ofReal_le_ofReal ((hf α).apply_le x y ha hb hab)
      _ = ENNReal.ofReal (f α x) ^ a * ENNReal.ofReal (f α y) ^ b := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg ((hf α).nonneg x) _),
            ENNReal.ofReal_rpow_of_nonneg ((hf α).nonneg x) ha,
            ENNReal.ofReal_rpow_of_nonneg ((hf α).nonneg y) hb]
  have hlin :
      ∫⁻ α, ENNReal.ofReal (f α (a • x + b • y)) ∂μ ≤
        (∫⁻ α, ENNReal.ofReal (f α x) ∂μ) ^ a * (∫⁻ α, ENNReal.ofReal (f α y) ∂μ) ^ b :=
    (lintegral_mono hle_pt).trans
      (ENNReal.lintegral_mul_norm_pow_le (hae x) (hae y) ha hb hab)
  have hmul_top :
      (∫⁻ α, ENNReal.ofReal (f α x) ∂μ) ^ a * (∫⁻ α, ENNReal.ofReal (f α y) ∂μ) ^ b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha (htop x))
      (ENNReal.rpow_ne_top_of_nonneg hb (htop y))
  rw [heq (a • x + b • y), heq x, heq y, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hmul_top hlin

/-- A finite sum of multiplicatively log-convex functions is multiplicatively log-convex. -/
theorem IsMultLogConvex.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsMultLogConvex (f i)) :
    IsMultLogConvex (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨fun x ↦ Finset.sum_nonneg fun i hi ↦ (hf i hi).nonneg x,
    fun x y a b ha hb hab ↦ ?_⟩
  dsimp only
  rcases ha.eq_or_lt with rfl | hap
  · rw [zero_add] at hab; subst b; simp
  rcases hb.eq_or_lt with rfl | hbp
  · rw [add_zero] at hab; subst a; simp
  have hp1 : 1 < a⁻¹ := one_lt_inv₀ hap |>.2 (by linarith)
  have hpq : Real.HolderConjugate a⁻¹ b⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp1, by simp [hab]⟩
  have hsum :
      ∑ i ∈ s, f i (a • x + b • y) ≤ ∑ i ∈ s, f i x ^ a * f i y ^ b :=
    Finset.sum_le_sum fun i hi ↦ (hf i hi).apply_le x y ha hb hab
  have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (fun i hi ↦ Real.rpow_nonneg ((hf i hi).nonneg x) a)
    (fun i hi ↦ Real.rpow_nonneg ((hf i hi).nonneg y) b)
  refine hsum.trans (hhol.trans_eq ?_)
  have hxpow : ∀ i ∈ s, (f i x ^ a) ^ a⁻¹ = f i x := fun i hi ↦ by
    rw [← Real.rpow_mul ((hf i hi).nonneg x), mul_inv_cancel₀ hap.ne', Real.rpow_one]
  have hypow : ∀ i ∈ s, (f i y ^ b) ^ b⁻¹ = f i y := fun i hi ↦ by
    rw [← Real.rpow_mul ((hf i hi).nonneg y), mul_inv_cancel₀ hbp.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hxpow, Finset.sum_congr rfl hypow, one_div, inv_inv, one_div, inv_inv]

/-- A finite uniform expectation of multiplicatively log-convex functions is multiplicatively
log-convex. -/
theorem IsMultLogConvex.expect {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsMultLogConvex (f i)) :
    IsMultLogConvex (fun x ↦ 𝔼 i ∈ s, f i x) := by
  by_cases hs : s.Nonempty
  · simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (IsMultLogConvex.sum s hf).const_mul (inv_nonneg.2 (Nat.cast_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
    simpa using IsMultLogConvex.const (E := E) le_rfl

/-- A bounded-above pointwise supremum of a nonempty family of multiplicatively log-convex
functions is multiplicatively log-convex. -/
theorem isMultLogConvex_sSup {ℱ : Set (E → ℝ)} (hℱ : ℱ.Nonempty)
    (hf : ∀ g ∈ ℱ, IsMultLogConvex g)
    (hbdd : ∀ x, BddAbove ((fun g : E → ℝ ↦ g x) '' ℱ)) :
    IsMultLogConvex (fun x ↦ sSup ((fun g : E → ℝ ↦ g x) '' ℱ)) := by
  refine ⟨fun x ↦ ?_, fun x y a b ha hb hab ↦ ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hℱ
    exact ((hf g₀ hg₀).nonneg x).trans (le_csSup (hbdd x) ⟨g₀, hg₀, rfl⟩)
  · dsimp only
    refine csSup_le (hℱ.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hgx : g x ≤ sSup ((fun g : E → ℝ ↦ g x) '' ℱ) :=
      le_csSup (hbdd x) ⟨g, hg, rfl⟩
    have hgy : g y ≤ sSup ((fun g : E → ℝ ↦ g y) '' ℱ) :=
      le_csSup (hbdd y) ⟨g, hg, rfl⟩
    calc g (a • x + b • y)
        ≤ g x ^ a * g y ^ b := (hf g hg).apply_le x y ha hb hab
      _ ≤ sSup ((fun g : E → ℝ ↦ g x) '' ℱ) ^ a *
            sSup ((fun g : E → ℝ ↦ g y) '' ℱ) ^ b :=
          mul_le_mul
            (Real.rpow_le_rpow ((hf g hg).nonneg x) hgx ha)
            (Real.rpow_le_rpow ((hf g hg).nonneg y) hgy hb)
            (Real.rpow_nonneg ((hf g hg).nonneg y) b)
            (Real.rpow_nonneg (((hf g hg).nonneg x).trans hgx) a)

end IsMultLogConvex

section ExpLinearCombo

/-- Any finite nonnegative linear combination of coordinate exponentials
`t ↦ ∑ j, c j * Real.exp (t j)` is multiplicatively log-convex. -/
theorem isMultLogConvex_sum_mul_exp {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦ ∑ j, c j * Real.exp (t j)) := by
  refine IsMultLogConvex.sum Finset.univ fun j _ ↦ ?_
  exact (isMultLogConvex_exp_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)).const_mul
    (hc j)

/-- For any nonnegative weights `c : Fin n → ℝ`, `t ↦ Real.log (∑ j, c j * Real.exp (t j))` is
convex on `Set.univ`. -/
theorem convexOn_log_sum_mul_exp {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦ Real.log (∑ j, c j * Real.exp (t j))) := by
  refine (isMultLogConvex_sum_mul_exp hc).convexOn_log_of_pos_or_zero ?_
  by_cases hpos : ∃ j, 0 < c j
  · refine Or.inr fun t ↦ ?_
    obtain ⟨j₀, hj₀⟩ := hpos
    have hterm : 0 < c j₀ * Real.exp (t j₀) := mul_pos hj₀ (Real.exp_pos _)
    exact hterm.trans_le (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hc j) (Real.exp_pos _).le) (Finset.mem_univ j₀))
  · push Not at hpos
    refine Or.inl fun t ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [le_antisymm (hpos j) (hc j), zero_mul]

end ExpLinearCombo

/-! ### Duality and Theorem 3 (`thm:radem-log-convex-p`) on the sign cube -/

section SignCubeDuality

private lemma abs_units_cast (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma sum_sub_flip_eq {n : ℕ} (a : Fin n → ℝ) (j₀ : Fin n) (σ : Fin n → ℤˣ) :
    (∑ j, a j * ((σ j : ℤ) : ℝ)) -
      (∑ j, a j * (((Equiv.mulLeft (Pi.mulSingle j₀ (-1)) σ j : ℤ) : ℝ))) =
      2 * a j₀ * ((σ j₀ : ℤ) : ℝ) := by
  rw [← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hrest :
      ∑ j ∈ Finset.univ.erase j₀,
        (a j * ((σ j : ℤ) : ℝ) -
          a j * (((Equiv.mulLeft (Pi.mulSingle j₀ (-1)) σ j : ℤ) : ℝ))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [hne]
  rw [hrest, add_zero]
  simp only [Equiv.coe_mulLeft, Pi.mul_apply, Pi.mulSingle_eq_same, Units.val_mul, Units.val_neg,
    Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
  ring

private lemma monotone_sign_mul_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    Monotone (fun x : ℝ ↦ Real.sign x * |x| ^ (p - 1)) := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.2 hp
  have hnonneg : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ Real.sign u * |u| ^ (p - 1) := fun hu ↦ by
    rcases hu.eq_or_lt with rfl | hup
    · simp
    · rw [Real.sign_of_pos hup, one_mul]
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hmono_nn : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      Real.sign u * |u| ^ (p - 1) ≤ Real.sign v * |v| ^ (p - 1) := fun hu huv ↦ by
    rcases hu.eq_or_lt with rfl | hup
    · simpa using hnonneg huv
    · rw [Real.sign_of_pos hup, Real.sign_of_pos (hup.trans_le huv), one_mul, one_mul,
        abs_of_pos hup, abs_of_pos (hup.trans_le huv)]
      exact Real.rpow_le_rpow hu huv hp1
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact hmono_nn hx hxy
  · rcases le_total 0 y with hy | hy
    · have hnegx : Real.sign (-x) * |-x| ^ (p - 1) = -(Real.sign x * |x| ^ (p - 1)) := by
        simp [Real.sign_neg]
      have h1 : 0 ≤ Real.sign (-x) * |-x| ^ (p - 1) := hnonneg (neg_nonneg.2 hx)
      rw [hnegx] at h1
      exact (neg_nonneg.1 h1).trans (hnonneg hy)
    · have h1 := hmono_nn (neg_nonneg.2 hy) (neg_le_neg hxy)
      simp only [Real.sign_neg, abs_neg, neg_mul] at h1
      linarith

/-- Closed `L^q` unit ball (with `q = p / (p - 1)` for `p > 1` and `L^∞` for `p = 1`) restricted
to functions on the sign cube `Fin n → ℤˣ` having nonnegative correlation with every sign
coordinate. -/
def rademacherPosCorrBall (n : ℕ) (p : ℝ) : Set ((Fin n → ℤˣ) → ℝ) :=
  {Y | (if p = 1 then ∀ ε, |Y ε| ≤ 1
        else 𝔼 ε : Fin n → ℤˣ, |Y ε| ^ (p / (p - 1)) ≤ 1) ∧
    ∀ j : Fin n, 0 ≤ 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ)}

/-- Definitional unfolding for `rademacherPosCorrBall`. -/
theorem rademacherPosCorrBall_def (n : ℕ) (p : ℝ) :
    rademacherPosCorrBall n p =
      {Y | (if p = 1 then ∀ ε, |Y ε| ≤ 1
            else 𝔼 ε : Fin n → ℤˣ, |Y ε| ^ (p / (p - 1)) ≤ 1) ∧
        ∀ j : Fin n, 0 ≤ 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ)} :=
  rfl

/-- Membership characterization for `rademacherPosCorrBall`. -/
@[simp]
theorem mem_rademacherPosCorrBall_iff {n : ℕ} {p : ℝ} {Y : (Fin n → ℤˣ) → ℝ} :
    Y ∈ rademacherPosCorrBall n p ↔
      (if p = 1 then ∀ ε, |Y ε| ≤ 1
       else 𝔼 ε : Fin n → ℤˣ, |Y ε| ^ (p / (p - 1)) ≤ 1) ∧
        ∀ j : Fin n, 0 ≤ 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ) :=
  Iff.rfl

/-- Dual maximizer `Y_*(t)` in Hölder duality for the `L^p` norm of `X_t = ∑ j, e^{t_j} ε_j`. -/
def rademacherDualOptimizer {n : ℕ} (t : Fin n → ℝ) (p : ℝ) : (Fin n → ℤˣ) → ℝ :=
  fun ε ↦
    ((𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((σ j : ℤ) : ℝ)| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
      Real.sign (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) *
      |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ (p - 1)

/-- Definitional evaluation for `rademacherDualOptimizer`. -/
theorem rademacherDualOptimizer_def {n : ℕ} (t : Fin n → ℝ) (p : ℝ) :
    rademacherDualOptimizer t p = fun ε ↦
      ((𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((σ j : ℤ) : ℝ)| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
        Real.sign (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) *
        |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ (p - 1) :=
  rfl

/-- Pointwise evaluation for `rademacherDualOptimizer`. -/
@[simp]
theorem rademacherDualOptimizer_apply {n : ℕ} (t : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℤˣ) :
    rademacherDualOptimizer t p ε =
      ((𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((σ j : ℤ) : ℝ)| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
        Real.sign (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) *
        |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ (p - 1) :=
  rfl

/-- For `n ≥ 1` and `p ≥ 1`, the `p`-th moment `𝔼 |∑ j, e^{t_j} ε_j|^p` is strictly positive for
every `t : Fin n → ℝ`. -/
theorem expect_abs_sum_exp_mul_units_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (t : Fin n → ℝ) :
    0 < 𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p := by
  let j₀ : Fin n := ⟨0, hn⟩
  let σ₀ : Fin n → ℤˣ := fun _ ↦ 1
  let τ : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) := Equiv.mulLeft (Pi.mulSingle j₀ (-1))
  let σ₁ : Fin n → ℤˣ := τ σ₀
  have hdiff := sum_sub_flip_eq (fun j ↦ Real.exp (t j)) j₀ σ₀
  have hσ₀1 : ((σ₀ j₀ : ℤ) : ℝ) = 1 := by simp [σ₀]
  rw [hσ₀1, mul_one] at hdiff
  have hne :
      |∑ j, Real.exp (t j) * ((σ₀ j : ℤ) : ℝ)| ≠ 0 ∨
        |∑ j, Real.exp (t j) * ((σ₁ j : ℤ) : ℝ)| ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : ∑ j, Real.exp (t j) * ((σ₀ j : ℤ) : ℝ) = 0 := abs_eq_zero.1 hboth.1
    have h1 : ∑ j, Real.exp (t j) * ((σ₁ j : ℤ) : ℝ) = 0 := abs_eq_zero.1 hboth.2
    change (∑ j, Real.exp (t j) * ((σ₀ j : ℤ) : ℝ)) -
        (∑ j, Real.exp (t j) * ((σ₁ j : ℤ) : ℝ)) = 2 * Real.exp (t j₀) at hdiff
    linarith [Real.exp_pos (t j₀)]
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : Fin n → ℤˣ, 0 < |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p := by
    rcases hne with h0 | h1
    · exact ⟨σ₀, Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) p⟩
    · exact ⟨σ₁, Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h1)) p⟩
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  exact div_pos (lt_of_lt_of_le hε₀ (Finset.single_le_sum
    (f := fun ε : Fin n → ℤˣ ↦ |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p)
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ ε₀))) hcard

/-- **Claim (Section 2.2)**: for `n ≥ 1`, `p ≥ 1`, and any `t : Fin n → ℝ`, the dual optimizer
`rademacherDualOptimizer t p` lies in `rademacherPosCorrBall n p`. -/
theorem rademacherDualOptimizer_mem_posCorrBall {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (t : Fin n → ℝ) : rademacherDualOptimizer t p ∈ rademacherPosCorrBall n p := by
  let X : (Fin n → ℤˣ) → ℝ := fun ε ↦ ∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)
  have hpos_mom : 0 < 𝔼 σ : Fin n → ℤˣ, |X σ| ^ p := expect_abs_sum_exp_mul_units_pos hn t
  have hnorm_pos : 0 < (𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹ := Real.rpow_pos_of_pos hpos_mom _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨?_, ?_⟩
  · split_ifs with hp1
    · subst hp1
      intro ε
      simp only [rademacherDualOptimizer_apply, sub_self, neg_zero, Real.rpow_zero, one_mul,
        mul_one]
      rcases Real.sign_apply_eq (X ε) with h | h | h <;> simp [X, h]
    · have hlt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      have hpq : Real.HolderConjugate p (p / (p - 1)) := Real.HolderConjugate.conjExponent hlt
      have hsub_pos : 0 < p - 1 := sub_pos.2 hlt
      have hmul_q : (p - 1) * (p / (p - 1)) = p := by field_simp [hsub_pos.ne']
      have hpt : ∀ ε,
          |rademacherDualOptimizer t p ε| ^ (p / (p - 1)) =
            ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-p) * |X ε| ^ p := fun ε ↦ by
        simp only [rademacherDualOptimizer_apply]
        change |((𝔼 σ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) * Real.sign (X ε) *
            |X ε| ^ (p - 1)| ^ (p / (p - 1)) = _
        by_cases hX0 : X ε = 0
        · simp [hX0, Real.zero_rpow hp0.ne', Real.zero_rpow hpq.symm.pos.ne']
        · have hsgn : |Real.sign (X ε)| = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (X ε) hX0 with h | h <;> simp [h]
          have hnorm_nn : 0 ≤ ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) :=
            Real.rpow_nonneg hnorm_pos.le _
          rw [abs_mul, abs_mul, hsgn, mul_one, abs_of_nonneg hnorm_nn,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            Real.mul_rpow hnorm_nn (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_mul (abs_nonneg _),
            neg_mul, hmul_q]
      simp_rw [hpt, ← Finset.mul_expect]
      rw [← Real.rpow_mul hpos_mom.le, mul_neg, inv_mul_cancel₀ hp0.ne', Real.rpow_neg_one,
        inv_mul_cancel₀ hpos_mom.ne']
  · intro j
    let τ : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) := Equiv.mulLeft (Pi.mulSingle j (-1))
    let f : ℝ → ℝ := fun x ↦ Real.sign x * |x| ^ (p - 1)
    have hf_mono : Monotone f := monotone_sign_mul_abs_rpow hp
    have hswap :
        𝔼 ε : Fin n → ℤˣ, f (X ε) * ((ε j : ℤ) : ℝ) =
          -𝔼 ε : Fin n → ℤˣ, f (X (τ ε)) * ((ε j : ℤ) : ℝ) := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv τ _ _ fun ε ↦ ?_
      have hττ : τ (τ ε) = ε := by
        ext i
        simp [τ, ← mul_assoc]
      rw [hττ]
      simp [τ]
    have hdouble :
        2 * 𝔼 ε : Fin n → ℤˣ, f (X ε) * ((ε j : ℤ) : ℝ) =
          𝔼 ε : Fin n → ℤˣ, (f (X ε) - f (X (τ ε))) * ((ε j : ℤ) : ℝ) := by
      calc 2 * 𝔼 ε, f (X ε) * ((ε j : ℤ) : ℝ)
          = (𝔼 ε, f (X ε) * ((ε j : ℤ) : ℝ)) + (𝔼 ε, f (X ε) * ((ε j : ℤ) : ℝ)) := two_mul _
        _ = (𝔼 ε, f (X ε) * ((ε j : ℤ) : ℝ)) +
              (-𝔼 ε, f (X (τ ε)) * ((ε j : ℤ) : ℝ)) := by conv_lhs => rhs; rw [hswap]
        _ = (𝔼 ε, f (X ε) * ((ε j : ℤ) : ℝ)) -
              (𝔼 ε, f (X (τ ε)) * ((ε j : ℤ) : ℝ)) := (sub_eq_add_neg _ _).symm
        _ = 𝔼 ε, (f (X ε) - f (X (τ ε))) * ((ε j : ℤ) : ℝ) := by
              rw [← Finset.expect_sub_distrib]
              refine Finset.expect_congr rfl fun ε _ ↦ ?_; ring
    have hpt_nn : ∀ ε : Fin n → ℤˣ, 0 ≤ (f (X ε) - f (X (τ ε))) * ((ε j : ℤ) : ℝ) := fun ε ↦ by
      have hdiff : X ε - X (τ ε) = (2 * Real.exp (t j)) * ((ε j : ℤ) : ℝ) := by
        simpa [X, τ, mul_assoc] using sum_sub_flip_eq (fun i ↦ Real.exp (t i)) j ε
      have hprod : 0 ≤ (f (X ε) - f (X (τ ε))) * (X ε - X (τ ε)) := by
        rcases le_total (X (τ ε)) (X ε) with h | h
        · exact mul_nonneg (sub_nonneg.2 (hf_mono h)) (sub_nonneg.2 h)
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf_mono h)) (sub_nonpos.2 h)
      rw [hdiff, ← mul_assoc] at hprod
      have he : 0 < 2 * Real.exp (t j) := mul_pos two_pos (Real.exp_pos _)
      rcases Int.units_eq_one_or (ε j) with hj | hj
      · have h' : 0 ≤ (f (X ε) - f (X (τ ε))) * (2 * Real.exp (t j)) := by
          simpa [hj] using hprod
        have h'' : 0 ≤ f (X ε) - f (X (τ ε)) := nonneg_of_mul_nonneg_left h' he
        simpa [hj] using h''
      · have h' : 0 ≤ (-(f (X ε) - f (X (τ ε)))) * (2 * Real.exp (t j)) := by
          rw [hj, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hprod
          linarith
        have h'' : 0 ≤ -(f (X ε) - f (X (τ ε))) := nonneg_of_mul_nonneg_left h' he
        simpa [hj] using h''
    have hf_nn : 0 ≤ 𝔼 ε : Fin n → ℤˣ, f (X ε) * ((ε j : ℤ) : ℝ) := by
      have h2 := Finset.expect_nonneg (s := Finset.univ) fun ε _ ↦ hpt_nn ε
      linarith
    have hc_nn : 0 ≤ ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) :=
      Real.rpow_nonneg hnorm_pos.le _
    have hrew :
        (fun ε : Fin n → ℤˣ ↦ rademacherDualOptimizer t p ε * ((ε j : ℤ) : ℝ)) =
          fun ε ↦ ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
            (f (X ε) * ((ε j : ℤ) : ℝ)) := by
      ext ε; simp only [rademacherDualOptimizer_apply, f]; ring
    rw [hrew, ← Finset.mul_expect]
    exact mul_nonneg hc_nn hf_nn

/-- Hölder upper bound over `rademacherPosCorrBall n p`: for `p ≥ 1` and any
`Y ∈ rademacherPosCorrBall n p`,
`𝔼 ε, (∑ j, e^{t_j} ε_j) * Y ε ≤ (𝔼 ε, |∑ j, e^{t_j} ε_j|^p)^(1/p)`. -/
theorem rademacher_expect_mul_le_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (t : Fin n → ℝ)
    {Y : (Fin n → ℤˣ) → ℝ} (hY : Y ∈ rademacherPosCorrBall n p) :
    𝔼 ε : Fin n → ℤˣ, (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) * Y ε ≤
      (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹ := by
  let X : (Fin n → ℤˣ) → ℝ := fun ε ↦ ∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)
  have hYball := hY.1
  by_cases hp1 : p = 1
  · subst hp1
    rw [ite_eq_left rfl] at hYball
    simp only [inv_one, Real.rpow_one]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    calc X ε * Y ε ≤ |X ε * Y ε| := le_abs_self _
      _ = |X ε| * |Y ε| := abs_mul _ _
      _ ≤ |X ε| * 1 := mul_le_mul_of_nonneg_left (hYball ε) (abs_nonneg _)
      _ = |X ε| := mul_one _
  · rw [ite_eq_right hp1] at hYball
    have hlt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hpq : Real.HolderConjugate p (p / (p - 1)) := Real.HolderConjugate.conjExponent hlt
    have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
    have hhol := Real.inner_le_Lp_mul_Lq Finset.univ X Y hpq
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    have hscale :
        (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ((∑ ε, |X ε| ^ p) ^ (1 / p) * (∑ ε, |Y ε| ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) =
          (𝔼 ε, |X ε| ^ p) ^ p⁻¹ * (𝔼 ε, |Y ε| ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
      have hcard_inv :
          (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ =
            ((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹) ^ p⁻¹ *
              ((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹) ^ (p / (p - 1))⁻¹ := by
        rw [← Real.rpow_add (inv_pos.2 hcard), hpq.inv_add_inv_eq_one, Real.rpow_one]
      rw [one_div p, one_div (p / (p - 1)), Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card,
        div_eq_inv_mul (∑ ε, |X ε| ^ p), div_eq_inv_mul (∑ ε, |Y ε| ^ (p / (p - 1))),
        Real.mul_rpow (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.mul_rpow (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      conv_lhs => rw [hcard_inv]
      ring
    calc (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ ε, X ε * Y ε
        ≤ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ((∑ ε, |X ε| ^ p) ^ (1 / p) *
              (∑ ε, |Y ε| ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) :=
          mul_le_mul_of_nonneg_left hhol (inv_nonneg.2 hcard.le)
      _ = (𝔼 ε, |X ε| ^ p) ^ p⁻¹ * (𝔼 ε, |Y ε| ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := hscale
      _ ≤ (𝔼 ε, |X ε| ^ p) ^ p⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦
            by positivity) _)
          exact Real.rpow_le_one (Finset.expect_nonneg fun _ _ ↦ by positivity) hYball
            hpq.symm.one_div_pos.le
      _ = (𝔼 ε, |X ε| ^ p) ^ p⁻¹ := mul_one _

/-- **Duality identity (Section 2.2, line 242)**: for `n ≥ 1`, `p ≥ 1`, and `t : Fin n → ℝ`,
`(𝔼 ε, |∑ j, e^{t_j} ε_j|^p)^(1/p) = sSup_{Y ∈ A_q} 𝔼 ε, (∑ j, e^{t_j} ε_j) * Y ε`, attained at
`rademacherDualOptimizer t p`. -/
theorem rademacher_duality {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) (t : Fin n → ℝ) :
    IsGreatest
      ((fun Y ↦ 𝔼 ε : Fin n → ℤˣ, (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) * Y ε) ''
        rademacherPosCorrBall n p)
      ((𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹) ∧
      (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹ =
        sSup ((fun Y ↦ 𝔼 ε : Fin n → ℤˣ, (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) * Y ε) ''
          rademacherPosCorrBall n p) := by
  let X : (Fin n → ℤˣ) → ℝ := fun ε ↦ ∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)
  have hpos_mom : 0 < 𝔼 ε : Fin n → ℤˣ, |X ε| ^ p := expect_abs_sum_exp_mul_units_pos hn t
  have hnorm_pos : 0 < (𝔼 ε : Fin n → ℤˣ, |X ε| ^ p) ^ p⁻¹ := Real.rpow_pos_of_pos hpos_mom _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hattain :
      𝔼 ε : Fin n → ℤˣ, X ε * rademacherDualOptimizer t p ε =
        (𝔼 ε : Fin n → ℤˣ, |X ε| ^ p) ^ p⁻¹ := by
    have hpt : ∀ ε : Fin n → ℤˣ,
        X ε * rademacherDualOptimizer t p ε =
          ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) * |X ε| ^ p := fun ε ↦ by
      simp only [rademacherDualOptimizer_apply]
      change X ε * (((𝔼 σ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) * Real.sign (X ε) *
          |X ε| ^ (p - 1)) = _
      by_cases hX0 : X ε = 0
      · simp [hX0, Real.zero_rpow hp0.ne']
      · have hsgn : X ε * Real.sign (X ε) = |X ε| := by
          rcases Real.sign_apply_eq_of_ne_zero (X ε) hX0 with h | h
          · have hxlt : X ε < 0 := by
              by_contra hge
              push Not at hge
              have := Real.sign_of_pos (lt_of_le_of_ne hge (Ne.symm hX0))
              linarith
            rw [h, abs_of_neg hxlt]; ring
          · have hxgt : 0 < X ε := by
              by_contra hle
              push Not at hle
              have := Real.sign_of_neg (lt_of_le_of_ne hle hX0)
              linarith
            rw [h, abs_of_pos hxgt]; ring
        calc X ε * (((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
                Real.sign (X ε) * |X ε| ^ (p - 1))
            = ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
                ((X ε * Real.sign (X ε)) * |X ε| ^ (p - 1)) := by ring
          _ = ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) *
                (|X ε| ^ (1 : ℝ) * |X ε| ^ (p - 1)) := by rw [hsgn, Real.rpow_one]
          _ = ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ (-(p - 1)) * |X ε| ^ p := by
                rw [← Real.rpow_add (abs_pos.2 hX0), add_sub_cancel]
    simp_rw [hpt, ← Finset.mul_expect]
    have hpow_mom : 𝔼 ε : Fin n → ℤˣ, |X ε| ^ p =
        ((𝔼 σ : Fin n → ℤˣ, |X σ| ^ p) ^ p⁻¹) ^ p := by
      rw [← Real.rpow_mul hpos_mom.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    conv_lhs => rhs; rw [hpow_mom]
    rw [← Real.rpow_add hnorm_pos, neg_sub, sub_add_cancel, Real.rpow_one]
  have hgreatest :
      IsGreatest
        ((fun Y ↦ 𝔼 ε : Fin n → ℤˣ, X ε * Y ε) '' rademacherPosCorrBall n p)
        ((𝔼 ε : Fin n → ℤˣ, |X ε| ^ p) ^ p⁻¹) := by
    refine ⟨⟨rademacherDualOptimizer t p, rademacherDualOptimizer_mem_posCorrBall hn hp t, hattain⟩,
      ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    exact rademacher_expect_mul_le_rpow hp t hY
  exact ⟨hgreatest, hgreatest.csSup_eq.symm⟩

/-- **Theorem 3 (multiplicative sign-cube form)**: for `n ≥ 1` and `p ≥ 1`, the function
`t ↦ 𝔼 ε : Fin n → ℤˣ, |∑ j, e^{t_j} ε_j|^p` is multiplicatively log-convex on `Fin n → ℝ`. -/
theorem isMultLogConvex_expect_abs_sum_exp_mul_units {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦
      𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrew_sum : ∀ (t : Fin n → ℝ) (Y : (Fin n → ℤˣ) → ℝ),
      𝔼 ε : Fin n → ℤˣ, (∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)) * Y ε =
        ∑ j, Real.exp (t j) * 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ) := fun t Y ↦ by
    simp_rw [Finset.sum_mul]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_expect, mul_comm ((_ : ℝ)) (Y _)]
  have hnorm_mlc :
      IsMultLogConvex (fun t : Fin n → ℝ ↦
        (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹) := by
    have hsup :
        (fun t : Fin n → ℝ ↦
          (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹) =
          fun t ↦ sSup ((fun Y ↦ ∑ j, Real.exp (t j) *
            𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ)) '' rademacherPosCorrBall n p) := by
      ext t
      rw [(rademacher_duality hn hp t).2]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, (hrew_sum t Y).symm⟩
      · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, hrew_sum t Y⟩
    have hnonempty : (rademacherPosCorrBall n p).Nonempty :=
      ⟨rademacherDualOptimizer 0 p, rademacherDualOptimizer_mem_posCorrBall hn hp 0⟩
    have hmlc_mem : ∀ Y ∈ rademacherPosCorrBall n p,
        IsMultLogConvex (fun t : Fin n → ℝ ↦
          ∑ j, Real.exp (t j) * 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ)) := fun Y hY ↦ by
      simpa only [mul_comm] using isMultLogConvex_sum_mul_exp (n := n) hY.2
    let ℱ : Set ((Fin n → ℝ) → ℝ) :=
      (fun Y (t : Fin n → ℝ) ↦
        ∑ j, Real.exp (t j) * 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ)) ''
        rademacherPosCorrBall n p
    have hℱ_eq : ∀ t : Fin n → ℝ,
        ((fun g : (Fin n → ℝ) → ℝ ↦ g t) '' ℱ) =
          (fun Y ↦ ∑ j, Real.exp (t j) * 𝔼 ε : Fin n → ℤˣ, Y ε * ((ε j : ℤ) : ℝ)) ''
            rademacherPosCorrBall n p := fun t ↦ by
      ext z; simp [ℱ]
    have hbdd : ∀ t : Fin n → ℝ,
        BddAbove ((fun g : (Fin n → ℝ) → ℝ ↦ g t) '' ℱ) := fun t ↦ by
      rw [hℱ_eq t]
      refine ⟨(𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹, ?_⟩
      rintro _ ⟨Y, hY, rfl⟩
      dsimp only
      rw [← hrew_sum t Y]
      exact rademacher_expect_mul_le_rpow hp t hY
    have hsSup := isMultLogConvex_sSup (hnonempty.image _) (by
      rintro _ ⟨Y, hY, rfl⟩; exact hmlc_mem Y hY) hbdd
    have heq_fn :
        (fun t : Fin n → ℝ ↦
          (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p) ^ p⁻¹) =
          fun t ↦ sSup ((fun g : (Fin n → ℝ) → ℝ ↦ g t) '' ℱ) := by
      ext t; rw [hℱ_eq t, congrFun hsup t]
    rw [heq_fn]
    exact hsSup
  have hrpow := hnorm_mlc.rpow hp0.le
  simpa only [← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    inv_mul_cancel₀ hp0.ne', Real.rpow_one] using hrpow

/-- **Theorem 3 (finite sign-cube form)**: for `n ≥ 1` and `p ≥ 1`, the function
`t ↦ Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, e^{t_j} ε_j|^p)` is convex on `Set.univ`. -/
theorem convexOn_log_expect_abs_sum_exp_mul_units {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)| ^ p)) :=
  (isMultLogConvex_expect_abs_sum_exp_mul_units hn hp).convexOn_log
    (fun t ↦ expect_abs_sum_exp_mul_units_pos hn t)

end SignCubeDuality

/-! ### Probability-space bridge and Theorem 3 (`thm:radem-log-convex-p`) -/

section ProbabilitySpaceBridge

private lemma sum_units_int {M : Type*} [AddCommMonoid M] (g : ℤˣ → M) :
    (∑ u : ℤˣ, g u) = g (-1) + g 1 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {-1, 1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Int.units_eq_one_or u).symm
  rw [huniv, Finset.sum_pair (by decide : (-1 : ℤˣ) ≠ 1)]

private lemma pi_rademacherMeasure_eq_sum_dirac (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      ∑ ε : Fin n → ℤˣ,
        ((1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac (fun i : Fin n ↦ ((ε i : ℤ) : ℝ)) := by
  let signVec : (Fin n → ℤˣ) → (Fin n → ℝ) := fun ε i ↦ ((ε i : ℤ) : ℝ)
  let w : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ n
  refine Measure.pi_eq fun s hs ↦ ?_
  have hind : ∀ ε : Fin n → ℤˣ, (Set.univ.pi s).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (signVec ε) =
      ∏ i : Fin n, (s i).indicator (1 : ℝ → ℝ≥0∞) (((ε i : ℤ) : ℝ)) := fun ε ↦ by
    by_cases hmem : signVec ε ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (hmem i (Set.mem_univ i)), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hmem]
      have hnot : ∃ i : Fin n, signVec ε i ∉ s i := by
        by_contra! hall
        exact hmem fun i _ ↦ hall i
      obtain ⟨i₀, hi₀⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem hi₀ (1 : ℝ → ℝ≥0∞))).symm
  have h1 : ∀ i : Fin n, TauCeti.Probability.rademacherMeasure (s i) =
      (1 / 2 : ℝ≥0∞) * ∑ u : ℤˣ, (s i).indicator (1 : ℝ → ℝ≥0∞) ((u : ℤ) : ℝ) := fun i ↦ by
    rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (hs i), Measure.dirac_apply' _ (hs i),
      sum_units_int, mul_add]
    simp [ENNReal.smul_def]
  calc (∑ ε : Fin n → ℤˣ, w • Measure.dirac (signVec ε)) (Set.univ.pi s)
      = w * ∑ ε : Fin n → ℤˣ, ∏ i : Fin n, (s i).indicator 1 (((ε i : ℤ) : ℝ)) := by
        rw [sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), hind]
    _ = (∏ _i : Fin n, (1 / 2 : ℝ≥0∞)) *
          ∏ i : Fin n, ∑ u : ℤˣ, (s i).indicator 1 ((u : ℤ) : ℝ) := by
        rw [← Fintype.prod_sum (fun (i : Fin n) (u : ℤˣ) ↦
          (s i).indicator (1 : ℝ → ℝ≥0∞) ((u : ℤ) : ℝ)), Finset.prod_const, Finset.card_fin]
    _ = ∏ i : Fin n, TauCeti.Probability.rademacherMeasure (s i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (h1 i).symm

/-- Integration against the product Rademacher measure `Measure.pi (fun _ ↦ rademacherMeasure)` on
`Fin n → ℝ` equals uniform expectation over the finite sign cube `Fin n → ℤˣ`. -/
theorem integral_pi_rademacherMeasure_eq_expect {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) :
    ∫ x, Φ x ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      𝔼 σ : Fin n → ℤˣ, Φ (fun j ↦ ((σ j : ℤ) : ℝ)) := by
  have hpi := pi_rademacherMeasure_eq_sum_dirac n
  rw [hpi, integral_finsetSum_measure fun σ _ ↦
    (integrable_dirac (a := fun j : Fin n ↦ ((σ j : ℤ) : ℝ))
      (by simp [eNorm_lt_top])).smul_measure (ENNReal.pow_ne_top (by norm_num))]
  have hdirac : ∀ σ : Fin n → ℤˣ,
      ∫ x, Φ x ∂(((1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac (fun j : Fin n ↦ ((σ j : ℤ) : ℝ))) =
        (2 : ℝ)⁻¹ ^ n * Φ (fun j ↦ ((σ j : ℤ) : ℝ)) := fun σ ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    congr 1
    simp only [one_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp_rw [hdirac, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 from rfl,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, inv_pow]

/-- Integration of any measurable function of `n` independent Rademacher random variables equals
the uniform expectation over the finite sign cube `Fin n → ℤˣ`. -/
theorem integral_comp_rademacher_eq_expect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun j ↦ ε j ω) ∂P = 𝔼 σ : Fin n → ℤˣ, Φ (fun j ↦ ((σ j : ℤ) : ℝ)) := by
  have hlaw :
      HasLaw (fun ω j ↦ ε j ω)
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) P :=
    hIndep.hasLaw_pi hRad
  calc ∫ ω, Φ (fun j ↦ ε j ω) ∂P
      = ∫ x, Φ x ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
        hlaw.integral_comp hΦ.aestronglyMeasurable
    _ = 𝔼 σ : Fin n → ℤˣ, Φ (fun j ↦ ((σ j : ℤ) : ℝ)) :=
        integral_pi_rademacherMeasure_eq_expect Φ

/-- Identification of the `p`-th moment of an exponential-weighted sum of `n` independent
Rademacher variables with its finite sign-cube expectation. -/
theorem integral_abs_sum_exp_mul_rademacher_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (p : ℝ) (t : Fin n → ℝ) :
    ∫ ω, |∑ j, Real.exp (t j) * ε j ω| ^ p ∂P =
      𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((σ j : ℤ) : ℝ)| ^ p := by
  have hΦ : Measurable (fun x : Fin n → ℝ ↦ |∑ j, Real.exp (t j) * x j| ^ p) := by
    fun_prop
  exact integral_comp_rademacher_eq_expect hIndep hRad hΦ

/-- Strict positivity of `∫ ω, |∑ j, e^{t_j} ε_j(ω)|^p ∂P` for `n ≥ 1`. -/
theorem integral_abs_sum_exp_mul_rademacher_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Ω → ℝ}
    (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (p : ℝ) (t : Fin n → ℝ) :
    0 < ∫ ω, |∑ j, Real.exp (t j) * ε j ω| ^ p ∂P := by
  rw [integral_abs_sum_exp_mul_rademacher_eq hIndep hRad p t]
  exact expect_abs_sum_exp_mul_units_pos hn t

/-- **Theorem 3 (`thm:radem-log-convex-p`)**: for independent Rademacher random variables
`ε : Fin n → Ω → ℝ`, `n ≥ 1`, and `p ≥ 1`, the function
`t ↦ Real.log (∫ ω, |∑ j, Real.exp (t j) * ε j ω| ^ p ∂P)` is convex on `Set.univ`. -/
theorem convexOn_log_integral_abs_sum_exp_mul_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {ε : Fin n → Ω → ℝ} (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (∫ ω, |∑ j, Real.exp (t j) * ε j ω| ^ p ∂P)) := by
  have heq :
      (fun t : Fin n → ℝ ↦ Real.log (∫ ω, |∑ j, Real.exp (t j) * ε j ω| ^ p ∂P)) =
        fun t ↦ Real.log (𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((σ j : ℤ) : ℝ)| ^ p) := by
    ext t
    rw [integral_abs_sum_exp_mul_rademacher_eq hIndep hRad p t]
  rw [heq]
  exact convexOn_log_expect_abs_sum_exp_mul_units hn hp

end ProbabilitySpaceBridge

/-! ### Weighted sign-cube helper, Corollary 5 (`cor:all-sym`), and nonnegative remark -/

section WeightedAndSymmetric

/-- Weighted sign-cube helper: for any `n : ℕ`, any fixed real weights `w : Fin n → ℝ` (including
`n = 0` or `w = 0`), and `p ≥ 1`, the function
`t ↦ 𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * w j * (σ j : ℝ)| ^ p`
is multiplicatively log-convex on `Fin n → ℝ`. -/
theorem isMultLogConvex_expect_abs_sum_exp_mul_weights {n : ℕ} (w : Fin n → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦
      𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * w j * ((σ j : ℤ) : ℝ)| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let η : Fin n → ℤˣ := fun j ↦ if w j < 0 then -1 else 1
  have habs_w : ∀ j, w j * ((η j : ℤ) : ℝ) = |w j| := fun j ↦ by
    by_cases hj : w j < 0
    · simp [η, hj, abs_of_neg hj]
    · simp [η, hj, abs_of_nonneg (not_lt.1 hj)]
  have hflip : ∀ t : Fin n → ℝ,
      𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * w j * ((σ j : ℤ) : ℝ)| ^ p =
        𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ)| ^ p := fun t ↦ by
    refine (Fintype.expect_equiv (Equiv.mulLeft η)
      (fun σ ↦ |∑ j, Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ)| ^ p)
      (fun σ ↦ |∑ j, Real.exp (t j) * w j * ((σ j : ℤ) : ℝ)| ^ p) fun σ ↦ ?_).symm
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : Real.exp (t j) * w j * (((Equiv.mulLeft η σ) j : ℤ) : ℝ) =
        Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ) := by
      simp only [Equiv.coe_mulLeft, Pi.mul_apply, Units.val_mul, Int.cast_mul]
      rw [mul_assoc (Real.exp (t j)) (w j), ← mul_assoc (w j), habs_w j, ← mul_assoc]
    exact hterm.symm
  simp_rw [hflip]
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ w j ≠ 0)
  by_cases hS : S.Nonempty
  · have hk : 1 ≤ S.card := hS.card_pos
    let e : S ≃ Fin S.card := S.equivFin
    have hsplit : ∀ t : Fin n → ℝ,
        𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ)| ^ p =
          𝔼 τ : Fin S.card → ℤˣ,
            |∑ i : Fin S.card,
              Real.exp (t (e.symm i).1 + Real.log |w (e.symm i).1|) * ((τ i : ℤ) : ℝ)| ^ p := by
      intro t
      let φ : (Fin S.card → ℤˣ) → ℝ := fun τ ↦
        |∑ i : Fin S.card,
          Real.exp (t (e.symm i).1 + Real.log |w (e.symm i).1|) * ((τ i : ℤ) : ℝ)| ^ p
      have hconst :
          𝔼 z : (Fin S.card → ℤˣ) × ({j : Fin n // j ∉ S} → ℤˣ), φ z.1 = 𝔼 τ, φ τ := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [Finset.expect_const, Finset.univ_nonempty]
      rw [← hconst]
      let eProd : (Fin n → ℤˣ) ≃ (Fin S.card → ℤˣ) × ({j : Fin n // j ∉ S} → ℤˣ) :=
        { toFun := fun σ ↦ (fun i ↦ σ (e.symm i).1, fun j ↦ σ j.1)
          invFun := fun z j ↦ if hj : j ∈ S then z.1 (e ⟨j, hj⟩) else z.2 ⟨j, hj⟩
          left_inv := fun σ ↦ by
            ext j
            by_cases hj : j ∈ S <;> simp [hj]
          right_inv := fun z ↦ by
            ext
            · simp
            · rename_i j
              simp [j.2] }
      refine Fintype.expect_equiv eProd _ _ fun σ ↦ ?_
      congr 2
      have hsumS :
          ∑ j : Fin n, Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ) =
            ∑ j ∈ S, Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ w j ≠ 0)]
        have hzero :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ w j ≠ 0),
              Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hzj : w j = 0 := not_not.1 (Finset.mem_filter.1 hj).2
            simp [hzj]
        rw [hzero, add_zero]
      rw [hsumS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : w (e.symm i).1 ≠ 0 := (Finset.mem_filter.1 (e.symm i).2).2
      rw [Real.exp_add, Real.exp_log (abs_pos.2 hne)]
      simp [eProd]
    simp_rw [hsplit]
    let L : (Fin n → ℝ) →ᵃ[ℝ] (Fin S.card → ℝ) :=
      { toFun := fun t i ↦ t (e.symm i).1 + Real.log |w (e.symm i).1|
        linear := LinearMap.pi fun i ↦
          LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (e.symm i).1
        map_vadd' := fun p v ↦ by ext i; simp [add_assoc] }
    exact (isMultLogConvex_expect_abs_sum_exp_mul_units hk hp).comp_affineMap L
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : ∀ j : Fin n, w j = 0 := fun j ↦ by
      by_contra hne
      have hj : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩
      rw [hS] at hj
      exact Finset.notMem_empty j hj
    have heq0 :
        (fun t : Fin n → ℝ ↦
          𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * |w j| * ((σ j : ℤ) : ℝ)| ^ p) =
          fun _ ↦ 0 := by
      ext t
      simp [hzero, Real.zero_rpow hp0.ne']
    rw [heq0]
    exact IsMultLogConvex.const le_rfl

private lemma rpow_sum_abs_le_const_mul {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (a x : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    |∑ j, a j * x j| ^ p ≤ (n : ℝ) ^ (p - 1) * ∑ j, a j ^ p * |x j| ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h1 : |∑ j, a j * x j| ≤ ∑ j, a j * |x j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (ha j)])
  calc |∑ j, a j * x j| ^ p
      ≤ (∑ j, a j * |x j|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0
    _ ≤ (Finset.univ.card : ℝ) ^ (p - 1) * ∑ j, (a j * |x j|) ^ p :=
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp
          fun j _ ↦ mul_nonneg (ha j) (abs_nonneg _)
    _ = (n : ℝ) ^ (p - 1) * ∑ j, a j ^ p * |x j| ^ p := by
        simp_rw [Finset.card_fin, Real.mul_rpow (ha _) (abs_nonneg _)]

private lemma integrable_abs_sum_exp_mul_units {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P)
    (t : Fin n → ℝ) (σ : Fin n → ℤˣ) :
    Integrable (fun ω ↦ |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) P := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (aemeasurable_const.mul (hX_meas j)).mul aemeasurable_const
  have haes : AEStronglyMeasurable
      (fun ω ↦ |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) P :=
    ((continuous_abs.measurable.comp_aemeasurable hsum_meas).pow_const p).aestronglyMeasurable
  have hdom_int :
      Integrable (fun ω ↦ (n : ℝ) ^ (p - 1) * ∑ j, Real.exp (t j) ^ p * |X j ω| ^ p) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hInt j).const_mul _).const_mul _
  refine hdom_int.mono' haes (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hpt :
      |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p =
        |∑ j, Real.exp (t j) * (X j ω * ((σ j : ℤ) : ℝ))| ^ p := by
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  refine (rpow_sum_abs_le_const_mul hp (fun j ↦ Real.exp (t j))
    (fun j ↦ X j ω * ((σ j : ℤ) : ℝ)) fun j ↦ (Real.exp_pos _).le).trans_eq ?_
  simp_rw [abs_mul, abs_units_cast, mul_one]

/-- Representation of the `p`-th moment of an exponential-weighted sum of independent symmetric
random variables as the integral of the sign-averaged `p`-th moment. -/
theorem integral_abs_sum_exp_mul_sym_eq_integral_expect {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X P)
    (hSym : ∀ j, IdentDistrib (-X j) (X j) P P)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P) (t : Fin n → ℝ) :
    ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P =
      ∫ ω, (𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) ∂P := by
  have hX_meas : ∀ j, AEMeasurable (X j) P := fun j ↦ (hSym j).aemeasurable_snd
  have hint_signed : ∀ σ : Fin n → ℤˣ,
      Integrable (fun ω ↦ |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) P :=
    integrable_abs_sum_exp_mul_units hp hX_meas hInt t
  have hid_prod : ∀ σ : Fin n → ℤˣ,
      IdentDistrib (fun ω j ↦ ((σ j : ℤ) : ℝ) * X j ω) (fun ω j ↦ X j ω) P P := fun σ ↦ by
    have hmarg : ∀ j, IdentDistrib (fun ω ↦ ((σ j : ℤ) : ℝ) * X j ω) (X j) P P := fun j ↦ by
      rcases Int.units_eq_one_or (σ j) with h | h
      · simpa [h] using IdentDistrib.refl (hX_meas j)
      · simpa [h, Pi.neg_def] using hSym j
    have hind' : iIndepFun (fun j ω ↦ ((σ j : ℤ) : ℝ) * X j ω) P :=
      hIndep.comp (fun j x ↦ ((σ j : ℤ) : ℝ) * x) fun _ ↦ measurable_const_mul _
    exact IdentDistrib.pi hmarg hind' hIndep
  have heq_each : ∀ σ : Fin n → ℤˣ,
      ∫ ω, |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p ∂P =
        ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P := fun σ ↦ by
    let F : (Fin n → ℝ) → ℝ := fun x ↦ |∑ j, Real.exp (t j) * x j| ^ p
    have hF_meas : Measurable F := by fun_prop
    have hF_eq1 :
        (fun ω ↦ |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) =
          F ∘ (fun ω j ↦ ((σ j : ℤ) : ℝ) * X j ω) := by
      ext ω; simp only [Function.comp_apply, F]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hF_eq2 :
        (fun ω ↦ |∑ j, Real.exp (t j) * X j ω| ^ p) = F ∘ (fun ω j ↦ X j ω) := rfl
    rw [hF_eq1, hF_eq2]
    exact ((hid_prod σ).comp hF_meas).integral_eq
  calc ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P
      = 𝔼 σ : Fin n → ℤˣ, ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P :=
        (Finset.expect_const Finset.univ_nonempty _).symm
    _ = 𝔼 σ : Fin n → ℤˣ, ∫ ω, |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p ∂P :=
        Finset.expect_congr rfl fun σ _ ↦ (heq_each σ).symm
    _ = ∫ ω, (𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) ∂P := by
        simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_signed σ]

/-- **Corollary 5 (multiplicative form)**: for independent symmetric random variables `X` in `L^p`
(`p ≥ 1`), the function `t ↦ ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P` is multiplicatively
log-convex on `Fin n → ℝ`. -/
theorem isMultLogConvex_integral_abs_sum_exp_mul_sym {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X P)
    (hSym : ∀ j, IdentDistrib (-X j) (X j) P P)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦ ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P) := by
  have heq :
      (fun t : Fin n → ℝ ↦ ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P) =
        fun t ↦ ∫ ω, (𝔼 σ : Fin n → ℤˣ,
          |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p) ∂P := by
    ext t; exact integral_abs_sum_exp_mul_sym_eq_integral_expect hp hIndep hSym hInt t
  rw [heq]
  refine IsMultLogConvex.integral
    (fun ω ↦ isMultLogConvex_expect_abs_sum_exp_mul_weights (fun j ↦ X j ω) hp) fun t ↦ ?_
  have hX_meas : ∀ j, AEMeasurable (X j) P := fun j ↦ (hSym j).aemeasurable_snd
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (integrable_finsetSum Finset.univ fun σ _ ↦
    integrable_abs_sum_exp_mul_units hp hX_meas hInt t σ).const_mul _

/-- Strict positivity of `∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P` for independent symmetric
random variables in `L^p` whenever at least one `X j` is not almost surely zero. -/
theorem integral_abs_sum_exp_mul_sym_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X P)
    (hSym : ∀ j, IdentDistrib (-X j) (X j) P P)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P)
    (hNz : ∃ j, ¬ (X j =ᵐ[P] 0)) (t : Fin n → ℝ) :
    0 < ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P := by
  have heq := integral_abs_sum_exp_mul_sym_eq_integral_expect hp hIndep hSym hInt t
  rw [heq]
  let F : Ω → ℝ := fun ω ↦ 𝔼 σ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦
    Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hF_int : Integrable F P := by
    have hX_meas : ∀ j, AEMeasurable (X j) P := fun j ↦ (hSym j).aemeasurable_snd
    simp_rw [F, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (integrable_finsetSum Finset.univ fun σ _ ↦
      integrable_abs_sum_exp_mul_units hp hX_meas hInt t σ).const_mul _
  refine lt_of_le_of_ne (integral_nonneg hF_nn) (Ne.symm fun hint0 ↦ ?_)
  have hF_ae : F =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hF_nn hF_int).1 hint0
  obtain ⟨j₀, hj₀⟩ := hNz
  apply hj₀
  filter_upwards [hF_ae] with ω hω
  by_contra hX0
  let σ₀ : Fin n → ℤˣ := fun _ ↦ 1
  let τ : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) := Equiv.mulLeft (Pi.mulSingle j₀ (-1))
  let σ₁ : Fin n → ℤˣ := τ σ₀
  have hdiff := sum_sub_flip_eq (fun j ↦ Real.exp (t j) * X j ω) j₀ σ₀
  have hσ₀1 : ((σ₀ j₀ : ℤ) : ℝ) = 1 := by simp [σ₀]
  rw [hσ₀1, mul_one] at hdiff
  have hterm : 0 < F ω := by
    have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
    have hne :
        |∑ j, Real.exp (t j) * X j ω * ((σ₀ j : ℤ) : ℝ)| ≠ 0 ∨
          |∑ j, Real.exp (t j) * X j ω * ((σ₁ j : ℤ) : ℝ)| ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h0 : ∑ j, Real.exp (t j) * X j ω * ((σ₀ j : ℤ) : ℝ) = 0 := abs_eq_zero.1 hboth.1
      have h1 : ∑ j, Real.exp (t j) * X j ω * ((σ₁ j : ℤ) : ℝ) = 0 := abs_eq_zero.1 hboth.2
      change (∑ j, Real.exp (t j) * X j ω * ((σ₀ j : ℤ) : ℝ)) -
          (∑ j, Real.exp (t j) * X j ω * ((σ₁ j : ℤ) : ℝ)) =
          2 * (Real.exp (t j₀) * X j₀ ω) at hdiff
      rw [h0, h1, sub_zero] at hdiff
      have hne0 := (mul_eq_zero.1 hdiff.symm).resolve_left two_ne_zero
      exact hX0 ((mul_eq_zero.1 hne0).resolve_left (Real.exp_pos _).ne')
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin n → ℤˣ,
        0 < |∑ j, Real.exp (t j) * X j ω * ((σ j : ℤ) : ℝ)| ^ p := by
      rcases hne with h0 | h1
      · exact ⟨σ₀, Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) p⟩
      · exact ⟨σ₁, Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h1)) p⟩
    change 0 < 𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * X j ω * ((ε j : ℤ) : ℝ)| ^ p
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (lt_of_lt_of_le hσ (Finset.single_le_sum
      (f := fun ε : Fin n → ℤˣ ↦ |∑ j, Real.exp (t j) * X j ω * ((ε j : ℤ) : ℝ)| ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ σ))) hcard
  exact hterm.ne' hω

/-- **Corollary 5 (`cor:all-sym`)**: for `p ≥ 1` and independent symmetric random variables
`X : Fin n → Ω → ℝ` in `L^p`, the function
`t ↦ Real.log (∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P)` is convex on `Set.univ`. -/
theorem convexOn_log_integral_abs_sum_exp_mul_sym {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X P)
    (hSym : ∀ j, IdentDistrib (-X j) (X j) P P)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmlc := isMultLogConvex_integral_abs_sum_exp_mul_sym hp hIndep hSym hInt
  refine hmlc.convexOn_log_of_pos_or_zero ?_
  by_cases hNz : ∃ j, ¬ (X j =ᵐ[P] 0)
  · exact Or.inr (integral_abs_sum_exp_mul_sym_pos hp hIndep hSym hInt hNz)
  · push Not at hNz
    refine Or.inl fun t ↦ ?_
    have hae : (fun ω ↦ |∑ j, Real.exp (t j) * X j ω| ^ p) =ᵐ[P] fun _ ↦ 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ j, X j ω = 0 := ae_all_iff.2 hNz
      filter_upwards [hall] with ω hω
      simp [hω, Real.zero_rpow hp0.ne']
    rw [integral_congr_ae hae, integral_zero]

private lemma aemeasurable_of_nonneg_ae_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → ℝ} (hnn : 0 ≤ᵐ[P] X)
    (hint : Integrable (fun ω ↦ |X ω| ^ p) P) : AEMeasurable X P := by
  have hpow : AEMeasurable (fun ω ↦ (|X ω| ^ p) ^ p⁻¹) P :=
    hint.aestronglyMeasurable.aemeasurable.pow_const p⁻¹
  refine hpow.congr ?_
  filter_upwards [hnn] with ω hω
  rw [abs_of_nonneg hω, ← Real.rpow_mul hω, mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- **Nonnegative random variables remark (Section 2.2, line 276, multiplicative form)**: for
almost surely nonnegative random variables `X` in `L^p` (`p ≥ 1`, without assuming independence),
the function `t ↦ ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P` is multiplicatively log-convex. -/
theorem isMultLogConvex_integral_abs_sum_exp_mul_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hNonneg : ∀ j, 0 ≤ᵐ[P] X j)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦ ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Y : Fin n → Ω → ℝ := fun j ω ↦ max 0 (X j ω)
  have hY_ae : ∀ j, X j =ᵐ[P] Y j := fun j ↦
    (hNonneg j).mono fun ω hω ↦ (max_eq_right hω).symm
  have heq :
      (fun t : Fin n → ℝ ↦ ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P) =
        fun t ↦ ∫ ω, |∑ j, Real.exp (t j) * Y j ω| ^ p ∂P := by
    ext t
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hY_ae] with ω hω
    simp [hω]
  rw [heq]
  have hmlc_pt : ∀ ω, IsMultLogConvex (fun t : Fin n → ℝ ↦ |∑ j, Real.exp (t j) * Y j ω| ^ p) :=
    fun ω ↦ by
      have hsum_eq :
          (fun t : Fin n → ℝ ↦ |∑ j, Real.exp (t j) * Y j ω| ^ p) =
            fun t ↦ (∑ j, Y j ω * Real.exp (t j)) ^ p := by
        ext t
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (Real.exp_pos _).le (le_max_left _ _))]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsum_eq]
      exact (isMultLogConvex_sum_mul_exp fun j ↦ le_max_left 0 (X j ω)).rpow hp0.le
  refine IsMultLogConvex.integral hmlc_pt fun t ↦ ?_
  have hY_meas : ∀ j, AEMeasurable (Y j) P := fun j ↦
    (aemeasurable_of_nonneg_ae_of_integrable_abs_rpow hp0 (hNonneg j) (hInt j)).congr (hY_ae j)
  have hY_int : ∀ j, Integrable (fun ω ↦ |Y j ω| ^ p) P := fun j ↦
    (hInt j).congr (by filter_upwards [hY_ae j] with ω hω; simp [hω])
  simpa using integrable_abs_sum_exp_mul_units hp hY_meas hY_int t (fun _ ↦ 1)

/-- Strict positivity of `∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P` for nonnegative random
variables in `L^p` whenever at least one `X j` is not almost surely zero. -/
theorem integral_abs_sum_exp_mul_nonneg_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hNonneg : ∀ j, 0 ≤ᵐ[P] X j)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P)
    (hNz : ∃ j, ¬ (X j =ᵐ[P] 0)) (t : Fin n → ℝ) :
    0 < ∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hX_meas : ∀ j, AEMeasurable (X j) P := fun j ↦
    aemeasurable_of_nonneg_ae_of_integrable_abs_rpow hp0 (hNonneg j) (hInt j)
  have hint : Integrable (fun ω ↦ |∑ j, Real.exp (t j) * X j ω| ^ p) P := by
    simpa using integrable_abs_sum_exp_mul_units hp hX_meas hInt t (fun _ ↦ 1)
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (Ne.symm fun hint0 ↦ ?_)
  have hae0 : (fun ω ↦ |∑ j, Real.exp (t j) * X j ω| ^ p) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint).1 hint0
  obtain ⟨j₀, hj₀⟩ := hNz
  apply hj₀
  filter_upwards [hae0, ae_all_iff.2 hNonneg] with ω hω hnn
  have hsum0 : ∑ j, Real.exp (t j) * X j ω = 0 := by
    have h1 : |∑ j, Real.exp (t j) * X j ω| ^ p = 0 := hω
    rwa [Real.rpow_eq_zero (abs_nonneg _) hp0.ne', abs_eq_zero] at h1
  have hle : Real.exp (t j₀) * X j₀ ω ≤ ∑ j, Real.exp (t j) * X j ω :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hnn j)) (Finset.mem_univ j₀)
  have hge : 0 ≤ Real.exp (t j₀) * X j₀ ω := mul_nonneg (Real.exp_pos _).le (hnn j₀)
  have hprod0 : Real.exp (t j₀) * X j₀ ω = 0 := le_antisymm (hle.trans_eq hsum0) hge
  exact (mul_eq_zero.1 hprod0).resolve_left (Real.exp_pos _).ne'

/-- **Nonnegative random variables remark (Section 2.2, line 276)**: for `p ≥ 1` and almost
surely nonnegative random variables `X : Fin n → Ω → ℝ` in `L^p` (without assuming independence),
`t ↦ Real.log (∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P)` is convex on `Set.univ`. -/
theorem convexOn_log_integral_abs_sum_exp_mul_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {X : Fin n → Ω → ℝ} (hNonneg : ∀ j, 0 ≤ᵐ[P] X j)
    (hInt : ∀ j, Integrable (fun ω ↦ |X j ω| ^ p) P) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (∫ ω, |∑ j, Real.exp (t j) * X j ω| ^ p ∂P)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmlc := isMultLogConvex_integral_abs_sum_exp_mul_nonneg hp hNonneg hInt
  refine hmlc.convexOn_log_of_pos_or_zero ?_
  by_cases hNz : ∃ j, ¬ (X j =ᵐ[P] 0)
  · exact Or.inr (integral_abs_sum_exp_mul_nonneg_pos hp hNonneg hInt hNz)
  · push Not at hNz
    refine Or.inl fun t ↦ ?_
    have hae : (fun ω ↦ |∑ j, Real.exp (t j) * X j ω| ^ p) =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [ae_all_iff.2 hNz] with ω hω
      simp [hω, Real.zero_rpow hp0.ne']
    rw [integral_congr_ae hae, integral_zero]

end WeightedAndSymmetric

end Papers.arxiv_2312_13922

end
