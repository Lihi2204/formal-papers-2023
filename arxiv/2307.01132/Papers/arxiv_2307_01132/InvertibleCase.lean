module

public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.FiniteDifferences
public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import PaperLib.Probability.Distributions.CramerDecomposition
public import PaperLib.Probability.Moments.LukacsCharFun
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Heyde's Characterization Theorem for Invertible `I + α` (Theorems A and B)

This module proves G.M. Feldman's characterization of Gaussian laws when `I + α` is invertible
(`arXiv:2307.01132`, `main.tex`, Section 1):

1. **Symmetrized generalized `1`-eigenspace vanishing**: for symmetrized laws
   `νⱼ = μⱼ ∗ μⱼ.map (-id)` solving Heyde's equation, `charFun νⱼ y = 1` on the generalized
   `1`-eigenspace of `LinearMap.adjoint α`.
2. **Invertible `I + α` Gaussian characterization**: combining third-order finite differences on
   `Range(I + α.adjoint)`, Marcinkiewicz–Lukacs local-to-global Gaussian rigidity, and Cramér's
   decomposition theorem proves `IsGaussian (P.map ξ₁) ∧ IsGaussian (P.map ξ₂)` whenever both `α`
   and `I + α` are invertible.
3. **Theorems A and B**: specializes to `heyde_theorem_B_dual`, `heyde_theorem_B`
   (`\label{A}`, `main.tex:107-111`), and the one-dimensional `heyde_theorem_A` (`main.tex:96-102`).

## Main declarations

* `Papers.arxiv_2307_01132.isGaussian_of_satisfiesHeydeEq_of_bijective_one_add`: Gaussianity of
  solutions to Heyde's functional equation when `I + α` is bijective.
* `Papers.arxiv_2307_01132.heyde_theorem_B_dual`: Theorem B (conditional symmetry of
  `ξ₁ + α ξ₂` given `ξ₁ + ξ₂`).
* `Papers.arxiv_2307_01132.heyde_theorem_B`: Theorem B (`\label{A}`, conditional symmetry of
  `ξ₁ + ξ₂` given `ξ₁ + α ξ₂`).
* `Papers.arxiv_2307_01132.heyde_theorem_A`: Theorem A (one-dimensional Heyde theorem for
  `a ≠ 0` and `a ≠ -1`).

## Source correspondence

Corresponds to `main.tex`:
* Theorem A (`main.tex:96-102`): `heyde_theorem_A`.
* Theorem B (`\label{A}`, `main.tex:107-111` & `148-149`): `heyde_theorem_B_dual`,
  `heyde_theorem_B` (using convolution-identity helper `conv_dirac_zero_eq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section InvertibleHelpers

private lemma injective_iff_bijective_of_fd {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    Function.Injective f ↔ Function.Bijective f :=
  ⟨fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h ↦ h.1⟩

private lemma injective_adjoint_of_surjective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : E →ₗ[ℝ] F}
    (hf : Function.Surjective f) : Function.Injective (LinearMap.adjoint f) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker] at hy
  rw [Submodule.mem_bot]; apply ext_inner_left ℝ; intro x; obtain ⟨z, rfl⟩ := hf x
  simp [← LinearMap.adjoint_inner_right, hy]

/-- Bijectivity of `I + α.adjoint` when `I + α` is bijective on a finite-dimensional real
inner-product space. -/
theorem bijective_one_add_adjoint_of_bijective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E →ₗ[ℝ] E}
    (hf : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + f)) :
    Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + LinearMap.adjoint f) := by
  rw [show (LinearMap.id : E →ₗ[ℝ] E) + LinearMap.adjoint f =
    LinearMap.adjoint ((LinearMap.id : E →ₗ[ℝ] E) + f) by rw [map_add, LinearMap.adjoint_id]]
  exact (injective_iff_bijective_of_fd _).mp (injective_adjoint_of_surjective hf.2)

private lemma mapsTo_sub_smul_maxGenEigenspace {E : Type*} [AddCommGroup E]
    [Module ℝ E] (f : Module.End ℝ E) (μ : ℝ) :
    Set.MapsTo (f - μ • (1 : Module.End ℝ E))
      (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) := by
  intro x hx
  rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]

private lemma isNilpotent_restrict_sub_smul_maxGenEigenspace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (f : Module.End ℝ E) (μ : ℝ) :
    IsNilpotent ((f - μ • (1 : Module.End ℝ E)).restrict
      (mapsTo_sub_smul_maxGenEigenspace f μ)) := by
  obtain ⟨N, _, _, hmax, _⟩ := f.exists_stable_genEigenspace_genEigenrange μ
  refine ⟨N, LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  have hxN : x ∈ f.genEigenspace μ N := by rwa [← hmax]
  rw [Module.End.mem_genEigenspace_nat] at hxN
  have hpow : ∀ m : ℕ, (((f - μ • (1 : Module.End ℝ E)).restrict
      (mapsTo_sub_smul_maxGenEigenspace f μ) ^ m) ⟨x, hx⟩ : E) =
      ((f - μ • (1 : Module.End ℝ E)) ^ m) x := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  rw [hpow N]; exact hxN

/-- Characteristic function of a linear pushforward `μ.map T` in terms of `LinearMap.adjoint T`. -/
theorem charFun_map_linear {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (T : E →ₗ[ℝ] F) (w : F) :
    charFun (μ.map T) w = charFun μ (LinearMap.adjoint T w) := by
  rw [charFun_apply, integral_map (T.continuous_of_finiteDimensional.measurable).aemeasurable
    (by fun_prop), charFun_apply]
  congr with x; simp [LinearMap.adjoint_inner_right]

/-- Characteristic function of a translation `μ.map (fun x ↦ x + c)`. -/
theorem charFun_map_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (c y : E) :
    charFun (μ.map (fun x ↦ x + c)) y = charFun μ y * Complex.exp ((⟪c, y⟫ : ℂ) * I) := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply, ← integral_mul_const]
  congr with x; simp [inner_add_left, add_mul, Complex.exp_add]

/-- Associativity of convolution with two Dirac measures `(μ ∗ dirac t) ∗ dirac s`. -/
theorem conv_dirac_add_dirac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (t s : E) :
    (μ ∗ Measure.dirac t) ∗ Measure.dirac s = μ ∗ Measure.dirac (t + s) := by
  apply Measure.ext_of_charFun; ext y
  rw [charFun_conv, charFun_conv, charFun_conv, charFun_dirac, charFun_dirac, charFun_dirac,
    mul_assoc, ← Complex.exp_add]; congr 2; simp only [inner_add_left, Complex.ofReal_add]; ring

/-- Convolution with `Measure.dirac 0` is the identity on finite Borel measures on `E`. -/
theorem conv_dirac_zero_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] : μ ∗ Measure.dirac (0 : E) = μ := by
  apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp

private lemma charFun_neg_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (y : E) :
    charFun (μ.map (-id)) y = charFun μ (-y) := by
  rw [show (-id : E → E) = Neg.neg from rfl, charFun_apply,
    integral_map (by fun_prop) (by fun_prop), charFun_apply]; congr with x; simp

/-- Centering a Gaussian measure by its mean produces a symmetric (`-id`-invariant) measure. -/
theorem isGaussian_sub_mean_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] :
    let m : E := ∫ x, x ∂μ
    (μ.map (fun x ↦ x - m)).map (-id) = μ.map (fun x ↦ x - m) := by
  intro m; let ν := μ.map (fun x ↦ x - m); have _ : IsGaussian ν := inferInstance
  have hm0 : (∫ x, x ∂Measure.map (fun x ↦ x - m) μ) = 0 := by
    let b := stdOrthonormalBasis ℝ E
    have hint : Integrable (fun x : E ↦ x) μ := by
      have hrepr : (fun x : E ↦ x) = fun x ↦ ∑ i, ⟪b i, x⟫ • b i := by
        ext x; simp_rw [← b.repr_apply_apply x]; exact (b.sum_repr x).symm
      rw [hrepr]
      refine Finset.univ.induction_on (integrable_zero E E μ) fun i s hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]
      exact ((IsGaussian.integrable_dual μ
        (InnerProductSpace.toDual ℝ E (b i))).smul_const _).add ih
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_sub hint (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  apply Measure.ext_of_charFun; ext y; rw [charFun_neg_id, IsGaussian.charFun_eq',
    IsGaussian.charFun_eq']; simp [hm0]

/-- If `exp(i * 2 * t * r) = 1` for all `0 < t < δ`, then `r = 0`. -/
theorem eq_zero_of_cexp_two_mul_eq_one {r δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → Complex.exp (((2 * t * r : ℝ) : ℂ) * I) = 1) : r = 0 := by
  let C : ℝ := |r| + 1; have hC : 0 < C := by positivity
  let t : ℝ := min (δ / 2) (1 / C); have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk⟩ :=
    Complex.exp_eq_one_iff.mp (h t ht_pos ((min_le_left _ _).trans_lt (by linarith)))
  have hk_re : 2 * t * r = (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  have hk0 : k = 0 := by
    by_contra hkne
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have habs_lt : |2 * t * r| < 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht_pos]
      have htr : t * |r| < 1 := by
        calc t * |r| ≤ (1 / C) * |r| := by gcongr; exact min_le_right _ _
          _ < (1 / C) * C := by gcongr; dsimp [C]; linarith
          _ = 1 := one_div_mul_cancel hC.ne'
      linarith
    have habs_eq : |2 * t * r| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk_re, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  rw [hk0, Int.cast_zero, zero_mul] at hk_re
  exact (mul_eq_zero.mp hk_re).resolve_left (by positivity)

/-- Intertwining property of `SatisfiesHeydeEq` under a linear map `T` satisfying
`T ∘ₗ α = β ∘ₗ T`. -/
theorem satisfiesHeydeEq_map_of_comm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {α : E →ₗ[ℝ] E} {β : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] F}
    (hcomm : T ∘ₗ α = β ∘ₗ T) {μ₁ μ₂ : Measure E}
    (h : SatisfiesHeydeEq α μ₁ μ₂) :
    SatisfiesHeydeEq β (μ₁.map T) (μ₂.map T) := by
  rw [satisfiesHeydeEq_iff] at h ⊢; intro u v
  have hadj_v : LinearMap.adjoint T (LinearMap.adjoint β v) =
      LinearMap.adjoint α (LinearMap.adjoint T v) := by
    apply ext_inner_left ℝ; intro x
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    simpa [LinearMap.comp_apply] using
      congrArg (fun z : F ↦ ⟪z, v⟫) (LinearMap.congr_fun hcomm x).symm
  rw [charFun_map_linear, charFun_map_linear, charFun_map_linear, charFun_map_linear,
    map_add, map_add, map_sub, map_sub, hadj_v]; exact h _ _

private lemma charFun_symmetrize_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (y : E) :
    charFun (μ ∗ μ.map (-id)) y = ((Complex.normSq (charFun μ y) : ℝ) : ℂ) := by
  rw [charFun_conv, charFun_neg_id, charFun_neg, Complex.mul_conj]

private lemma charFun_symmetrize_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (y : E) :
    (charFun (μ ∗ μ.map (-id)) y).im = 0 ∧ 0 ≤ (charFun (μ ∗ μ.map (-id)) y).re ∧
      (charFun (μ ∗ μ.map (-id)) y).re ≤ 1 := by
  rw [charFun_symmetrize_apply]; refine ⟨Complex.ofReal_im _, Complex.normSq_nonneg _, ?_⟩
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  nlinarith [norm_charFun_le_one (μ := μ) y, norm_nonneg (charFun μ y)]

private lemma charFun_eq_one_of_mul_eq_one_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {y : E}
    (hmul : charFun (μ₁ ∗ μ₁.map (-id)) y * charFun (μ₂ ∗ μ₂.map (-id)) y = 1) :
    charFun (μ₁ ∗ μ₁.map (-id)) y = 1 ∧ charFun (μ₂ ∗ μ₂.map (-id)) y = 1 := by
  obtain ⟨him1, _, _⟩ := charFun_symmetrize_bounds μ₁ y
  obtain ⟨him2, _, _⟩ := charFun_symmetrize_bounds μ₂ y
  have hre : (charFun (μ₁ ∗ μ₁.map (-id)) y).re * (charFun (μ₂ ∗ μ₂.map (-id)) y).re = 1 := by
    have h1 := congrArg Complex.re hmul
    rwa [Complex.mul_re, him1, him2, mul_zero, sub_zero, Complex.one_re] at h1
  exact ⟨Complex.ext (by simp only [Complex.one_re]; nlinarith) him1,
    Complex.ext (by simp only [Complex.one_re]; nlinarith) him2⟩

private lemma charFun_add_of_charFun_smul_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {w : E}
    (hw : ∀ t : ℝ, charFun ν (t • w) = 1) (y : E) : charFun ν (y + w) = charFun ν y := by
  have hsupp : ν ((ℝ ∙ w)ᗮ : Set E)ᶜ = 0 := by
    rw [MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one]; intro z hz
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hz
    obtain ⟨t, rfl⟩ := hz; exact hw t
  rw [charFun_apply, charFun_apply]; refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hsupp] with x hx
  have hxw : ⟪x, w⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (ℝ ∙ w) x).mp hx w (Submodule.mem_span_singleton_self w)
  simp [inner_add_right, hxw]

private lemma charFun_eq_one_on_maxGenEigenspace_one_of_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : E →ₗ[ℝ] E) {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : SatisfiesHeydeEq α (μ₁ ∗ μ₁.map (-id)) (μ₂ ∗ μ₂.map (-id)))
    {y : E} (hy : y ∈ Module.End.maxGenEigenspace (LinearMap.adjoint α) 1) :
    charFun (μ₁ ∗ μ₁.map (-id)) y = 1 ∧ charFun (μ₂ ∗ μ₂.map (-id)) y = 1 := by
  let ν₁ : Measure E := μ₁ ∗ μ₁.map (-id); let ν₂ : Measure E := μ₂ ∗ μ₂.map (-id)
  let α_adj : Module.End ℝ E := LinearMap.adjoint α
  let F₁ : Submodule ℝ E := α_adj.maxGenEigenspace 1
  obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis
    (isNilpotent_restrict_sub_smul_maxGenEigenspace α_adj 1)
  have hchain_vanish : ∀ (i : ι) (d : ℕ) (j : Fin (c.len i)), c.len i - 1 - (j : ℕ) = d →
      ∀ t : ℝ, charFun ν₁ (t • (c.basis ⟨i, j⟩ : E)) = 1 ∧
        charFun ν₂ (t • (c.basis ⟨i, j⟩ : E)) = 1 := by
    intro i d; induction d using Nat.strongRecOn with
    | ind d ih =>
        intro j hd t; let ej : E := (c.basis ⟨i, j⟩ : E)
        have heq_uv := h ((t / 2 : ℝ) • ej) ((t / 2 : ℝ) • ej)
        have h1 : (t / 2 : ℝ) • ej + (t / 2 : ℝ) • ej = t • ej := by rw [← add_smul]; ring_nf
        have hstep := congrArg Subtype.val (c.apply_basis i j)
        simp only [LinearMap.restrict_apply, LinearMap.sub_apply, one_smul,
          one_apply_eq_self] at hstep
        rw [h1, sub_self, charFun_zero, probReal_univ, Complex.ofReal_one, one_mul] at heq_uv
        split_ifs at hstep with hj
        · let j' : Fin (c.len i) := ⟨(j : ℕ) + 1, hj⟩; let ej' : E := (c.basis ⟨i, j'⟩ : E)
          have hadj_ej : α_adj ej = ej + ej' := (sub_eq_iff_eq_add.mp hstep).trans (add_comm _ _)
          have hj'_vanish := ih (c.len i - 1 - (j' : ℕ)) (by dsimp [j'] at hd ⊢; omega) j' rfl
          have h2 : (t / 2 : ℝ) • ej + α_adj ((t / 2 : ℝ) • ej) = t • ej + (t / 2 : ℝ) • ej' := by
            rw [map_smul, hadj_ej, smul_add, ← add_assoc, ← add_smul]; ring_nf
          have h4 : (t / 2 : ℝ) • ej - α_adj ((t / 2 : ℝ) • ej) = (-(t / 2 : ℝ)) • ej' := by
            rw [map_smul, hadj_ej, smul_add, neg_smul]; abel
          change charFun ν₁ (t • ej) * charFun ν₂ ((t / 2 : ℝ) • ej + α_adj ((t / 2 : ℝ) • ej)) =
            charFun ν₂ ((t / 2 : ℝ) • ej - α_adj ((t / 2 : ℝ) • ej)) at heq_uv
          rw [h2, h4, charFun_add_of_charFun_smul_eq_one ν₂ (w := (t / 2 : ℝ) • ej')
            (fun s ↦ by rw [smul_smul]; exact (hj'_vanish (s * (t / 2))).2),
            (hj'_vanish (-(t / 2 : ℝ))).2] at heq_uv
          exact charFun_eq_one_of_mul_eq_one_symm heq_uv
        · have hadj_ej : α_adj ej = ej := sub_eq_zero.mp hstep
          have h2 : (t / 2 : ℝ) • ej + α_adj ((t / 2 : ℝ) • ej) = t • ej := by
            rw [map_smul, hadj_ej, ← add_smul]; ring_nf
          have h4 : (t / 2 : ℝ) • ej - α_adj ((t / 2 : ℝ) • ej) = 0 := by
            rw [map_smul, hadj_ej, sub_self]
          change charFun ν₁ (t • ej) * charFun ν₂ ((t / 2 : ℝ) • ej + α_adj ((t / 2 : ℝ) • ej)) =
            charFun ν₂ ((t / 2 : ℝ) • ej - α_adj ((t / 2 : ℝ) • ej)) at heq_uv
          rw [h2, h4, charFun_zero, probReal_univ, Complex.ofReal_one] at heq_uv
          exact charFun_eq_one_of_mul_eq_one_symm heq_uv
  let S : Submodule ℝ F₁ :=
    { carrier := {x : F₁ | ∀ t : ℝ, charFun ν₁ (t • (x : E)) = 1 ∧ charFun ν₂ (t • (x : E)) = 1}
      zero_mem' := fun t ↦ by simp [ν₁, ν₂]
      add_mem' := fun {a b} ha hb t ↦ by
        rw [Submodule.coe_add, smul_add]
        exact ⟨(charFun_add_of_charFun_smul_eq_one ν₁ (w := t • (b : E))
          (fun s ↦ by rw [smul_smul]; exact (hb (s * t)).1) (t • (a : E))).trans (ha t).1,
          (charFun_add_of_charFun_smul_eq_one ν₂ (w := t • (b : E))
          (fun s ↦ by rw [smul_smul]; exact (hb (s * t)).2) (t • (a : E))).trans (ha t).2⟩
      smul_mem' := fun r {a} ha t ↦ by rw [SetLike.val_smul, smul_smul]; exact ha (t * r) }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← c.basis.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩ t; exact hchain_vanish i (c.len i - 1 - (j : ℕ)) j rfl t
  simpa [ν₁, ν₂] using (show (⟨y, hy⟩ : F₁) ∈ S by rw [hS_top]; trivial) 1

/-- If `α` is an invertible linear operator on `E` such that `I + α` is bijective and `μ₁, μ₂`
satisfy `SatisfiesHeydeEq α μ₁ μ₂`, then both `μ₁` and `μ₂` are Gaussian measures. -/
theorem isGaussian_of_satisfiesHeydeEq_of_bijective_one_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    (hinv : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap))
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hheyde : SatisfiesHeydeEq α.toLinearMap μ₁ μ₂) : IsGaussian μ₁ ∧ IsGaussian μ₂ := by
  let μ : Fin 2 → Measure E := fun j ↦ if j = 0 then μ₁ else μ₂
  have hμ_prob : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun j ↦ by fin_cases j <;> assumption
  let ν : Fin 2 → Measure E := fun j ↦ μ j ∗ (μ j).map (-id)
  have hν_heyde := satisfiesHeydeEq_symmetrize α.toLinearMap μ₁ μ₂ hheyde
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp
    (continuous_charFun (μ := ν 0).continuousAt (x := 0)) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.continuousAt_iff.mp
    (continuous_charFun (μ := ν 1).continuousAt (x := 0)) (1 / 2 : ℝ) (by norm_num)
  let ε : ℝ := min ε₁ ε₂; have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  have hpos_re : ∀ (j : Fin 2) (y : E), ‖y‖ < ε → 1 / 2 < (charFun (ν j) y).re := fun j y hy ↦ by
    have hd : ‖charFun (ν j) y - 1‖ < 1 / 2 := by
      fin_cases j
      · simpa [charFun_zero, Complex.dist_eq] using
          hε₁ (by rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      · simpa [charFun_zero, Complex.dist_eq] using
          hε₂ (by rw [dist_zero_right]; exact hy.trans_le (min_le_right _ _))
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hd)).1
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith
  let P_fn : Fin 2 → E → ℝ := fun j y ↦ Real.log (charFun (ν j) y).re
  have hchar_exp : ∀ (j : Fin 2) (y : E), ‖y‖ < ε → charFun (ν j) y = Complex.exp (P_fn j y) :=
    fun j y hy ↦ Complex.ext
      (by dsimp [P_fn]; rw [← Complex.ofReal_exp, Complex.ofReal_re,
        Real.exp_log (by linarith [hpos_re j y hy])])
      (by
        change (charFun (μ j ∗ (μ j).map (-id)) y).im = (Complex.exp (P_fn j y)).im
        rw [(charFun_symmetrize_bounds (μ j) y).1, ← Complex.ofReal_exp, Complex.ofReal_im])
  let M : ℝ := ‖(LinearMap.adjoint α.toLinearMap).toContinuousLinearMap‖ + 2
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / M; have hδ_pos : 0 < δ := by positivity
  have hlog_eq : ∀ u v : E, ‖u‖ < δ → ‖v‖ < δ → P_fn 0 (u + v) +
      P_fn 1 (u + LinearMap.adjoint α.toLinearMap v) -
      P_fn 0 (u - v) - P_fn 1 (u - LinearMap.adjoint α.toLinearMap v) = 0 := by
    intro u v hu hv
    have hM2 : (2 : ℝ) ≤ M := by
      dsimp [M]; linarith [norm_nonneg (LinearMap.adjoint α.toLinearMap).toContinuousLinearMap]
    have hδ_le : δ ≤ ε / 2 := div_le_div_of_nonneg_left hε_pos.le (by norm_num) hM2
    have hadj_u_v : ‖u‖ + ‖LinearMap.adjoint α.toLinearMap v‖ < ε := by
      have hop :=
        ContinuousLinearMap.le_opNorm (LinearMap.adjoint α.toLinearMap).toContinuousLinearMap v
      rw [LinearMap.coe_toContinuousLinearMap'] at hop
      have h1 : ‖(LinearMap.adjoint α.toLinearMap).toContinuousLinearMap‖ * ‖v‖ ≤
          ‖(LinearMap.adjoint α.toLinearMap).toContinuousLinearMap‖ * δ :=
        mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
      have h2 : ‖(LinearMap.adjoint α.toLinearMap).toContinuousLinearMap‖ * δ + δ < M * δ := by
        have h2a := mul_lt_mul_of_pos_right
          (by linarith : ‖(LinearMap.adjoint α.toLinearMap).toContinuousLinearMap‖ + 1 < M) hδ_pos
        linarith [add_mul ‖(LinearMap.adjoint α.toLinearMap).toContinuousLinearMap‖ 1 δ, one_mul δ]
      have h3 : M * δ = ε := mul_div_cancel₀ ε hM_pos.ne'
      linarith
    have heq : charFun (ν 0) (u + v) * charFun (ν 1) (u + LinearMap.adjoint α.toLinearMap v) =
        charFun (ν 0) (u - v) * charFun (ν 1) (u - LinearMap.adjoint α.toLinearMap v) :=
      hν_heyde u v
    rw [hchar_exp 0 _ ((norm_add_le u v).trans_lt (by linarith)),
      hchar_exp 1 _ ((norm_add_le _ _).trans_lt hadj_u_v),
      hchar_exp 0 _ ((norm_sub_le u v).trans_lt (by linarith)),
      hchar_exp 1 _ ((norm_sub_le _ _).trans_lt hadj_u_v),
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_add, ← Complex.ofReal_add] at heq
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
    rw [Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_re,
      Real.exp_eq_exp] at hnorm; linarith
  let α_adj : Module.End ℝ E := LinearMap.adjoint α.toLinearMap
  let F₁ : Submodule ℝ E := α_adj.maxGenEigenspace 1
  let R₁ : Submodule ℝ E := α_adj.genEigenrange 1 ⊤
  have hFR := α_adj.isCompl_maxGenEigenspace_genEigenrange_top 1
  let β_adj : R₁ →ₗ[ℝ] R₁ :=
    α_adj.restrict (α_adj.mapsTo_genEigenrange_of_comm (Commute.refl α_adj) 1 ⊤)
  let β : R₁ →ₗ[ℝ] R₁ := LinearMap.adjoint β_adj
  have hβ_adj_bij : Function.Bijective β_adj := (injective_iff_bijective_of_fd _).mp fun _ _ h ↦
    Subtype.ext ((injective_adjoint_of_surjective α.surjective) (congrArg Subtype.val h))
  have hβ_bij : Function.Bijective β :=
    (injective_iff_bijective_of_fd _).mp (injective_adjoint_of_surjective hβ_adj_bij.2)
  have hsub_β_bij : Function.Bijective ((LinearMap.id : R₁ →ₗ[ℝ] R₁) - LinearMap.adjoint β) := by
    rw [LinearMap.adjoint_adjoint, show ((LinearMap.id : R₁ →ₗ[ℝ] R₁) - β_adj) =
      -(α_adj - (1 : ℝ) • (1 : Module.End ℝ E)).restrict
        (α_adj.mapsTo_sub_smul_genEigenrange_top 1) by
      ext ⟨x, hx⟩; simp [β_adj]; abel]
    exact neg_bijective.comp (α_adj.bijective_restrict_sub_smul_genEigenrange_top 1)
  obtain ⟨η, hη_pos, hfinDiff⟩ :=
    finDiff_three_eq_zero_on_range_one_add_adjoint β hβ_bij hsub_β_bij hδ_pos
      (P₁ := fun u : R₁ ↦ P_fn 0 u.1) (P₂ := fun u : R₁ ↦ P_fn 1 u.1)
      (fun u v hu hv ↦ by rw [LinearMap.adjoint_adjoint]; exact hlog_eq u.1 v.1 hu hv)
  have hrange_top : LinearMap.range ((LinearMap.id : R₁ →ₗ[ℝ] R₁) + LinearMap.adjoint β) = ⊤ := by
    rw [LinearMap.adjoint_adjoint, LinearMap.range_eq_top]
    exact ((injective_iff_bijective_of_fd _).mp fun x y hxy ↦ Subtype.ext
      ((bijective_one_add_adjoint_of_bijective hinv).1 (congrArg Subtype.val hxy))).2
  have hproj_gauss : ∀ (j : Fin 2) (y₀ : E), IsGaussian ((μ j).map (fun x ↦ ⟪y₀, x⟫)) := by
    intro j y₀; obtain ⟨f₀, hf₀, r₀, hr₀, hy₀_eq⟩ := Submodule.mem_sup.mp
      (hFR.sup_eq_top ▸ Submodule.mem_top : y₀ ∈ F₁ ⊔ R₁)
    have hshift_r₀ : ∀ t : ℝ, charFun (ν j) (t • y₀) = charFun (ν j) (t • r₀) := fun t ↦ by
      rw [← hy₀_eq, smul_add, add_comm]
      refine charFun_add_of_charFun_smul_eq_one (ν j) (fun s ↦ ?_) _
      rw [smul_smul]; have h1 := charFun_eq_one_on_maxGenEigenspace_one_of_symm α.toLinearMap
        hν_heyde (F₁.smul_mem (s * t) hf₀)
      fin_cases j <;> [exact h1.1; exact h1.2]
    let C₀ : ℝ := ‖r₀‖ + 1; have hC₀_pos : 0 < C₀ := by positivity
    let η₀ : ℝ := min (ε / C₀) (η / C₀)
    have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
    let g : ℝ → ℝ := fun t ↦ Real.log (max ((charFun (ν j) (t • r₀)).re) (1 / 2))
    have hnorm_bound : ∀ {B t : ℝ}, 0 < B → |t| < B / C₀ → ‖t • r₀‖ < B := fun {B t} hB ht ↦ by
      rw [norm_smul, Real.norm_eq_abs]; dsimp [C₀] at ht ⊢
      nlinarith [abs_nonneg t, norm_nonneg r₀, div_mul_cancel₀ B hC₀_pos.ne']
    have hg_eq_P : ∀ t : ℝ, |t| < η₀ → g t = P_fn j (t • r₀) := fun t ht ↦ by
      have hr := hpos_re j _ (hnorm_bound hε_pos (ht.trans_le (min_le_left _ _)))
      dsimp [g, P_fn]; rw [max_eq_left hr.le]
    have hg_cont : Continuous g :=
      ((Complex.continuous_re.comp ((MeasureTheory.continuous_charFun (μ := ν j)).comp
        (continuous_id.smul continuous_const))).max continuous_const).log
        (fun t ↦ by dsimp; linarith [le_max_right ((charFun (ν j) (t • r₀)).re) (1 / 2)])
    let δ₀ : ℝ := η₀ / 4; have hδ₀_pos : 0 < δ₀ := by positivity
    have hg_diff : ∀ t s : ℝ, |t| < δ₀ → |s| < δ₀ → (finDiff s)^[3] g t = 0 := by
      intro t s ht hs
      have hts : ∀ k : ℕ, k ≤ 3 → |t + (k : ℝ) * s| < η₀ := fun k hk ↦ by
        have hk_le : (k : ℝ) ≤ 3 := Nat.cast_le.mpr hk
        have habs : |t + (k : ℝ) * s| ≤ |t| + (k : ℝ) * |s| := by
          simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
            abs_add_le t ((k : ℝ) * s)
        dsimp [δ₀] at ht hs ⊢; nlinarith [abs_nonneg s]
      have ht_η₀ : |t| < η₀ := by dsimp [δ₀] at ht ⊢; linarith
      have hs_η₀ : |s| < η₀ := by dsimp [δ₀] at hs ⊢; linarith
      obtain ⟨hd1, hd2⟩ := hfinDiff (t • ⟨r₀, hr₀⟩) (by rw [hrange_top]; trivial)
        (s • ⟨r₀, hr₀⟩) (by rw [hrange_top]; trivial)
        (hnorm_bound hη_pos (ht_η₀.trans_le (min_le_right _ _)))
        (hnorm_bound hη_pos (hs_η₀.trans_le (min_le_right _ _)))
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        finDiff_apply, ← add_smul] at hd1 hd2 ⊢
      rw [hg_eq_P t (by simpa using hts 0 (by omega)),
        hg_eq_P (t + s) (by simpa using hts 1 (by omega)),
        hg_eq_P (t + s + s) (by simpa [add_assoc, two_mul] using hts 2 (by omega)),
        hg_eq_P (t + s + s + s) (by
          rw [show t + s + s + s = t + (3 : ℝ) * s by ring]; exact hts 3 (by omega))]
      fin_cases j <;> dsimp only at hg_eq_P ⊢ <;> [exact hd1; exact hd2]
    obtain ⟨c, hc⟩ := eq_const_mul_sq_of_finDiff_three_eq_zero hg_cont
      (fun t ↦ by dsimp [g]; rw [neg_smul, charFun_neg, Complex.conj_re])
      (by simp [g]; norm_num)
      hδ₀_pos hg_diff
    have hc_nonpos : c ≤ 0 := by
      let t₁ : ℝ := δ₀ / 2; have ht₁_pos : 0 < t₁ := by positivity
      have hg_le : P_fn j (t₁ • r₀) ≤ 0 :=
        Real.log_nonpos (charFun_symmetrize_bounds (μ j) (t₁ • r₀)).2.1
          (charFun_symmetrize_bounds (μ j) (t₁ • r₀)).2.2
      dsimp only [P_fn] at hg_eq_P hg_le
      rw [← hg_eq_P t₁ (by rw [abs_of_pos ht₁_pos]; dsimp [t₁, δ₀]; linarith),
        hc t₁ (le_of_eq (abs_of_pos ht₁_pos))] at hg_le
      exact nonpos_of_mul_nonpos_left hg_le (sq_pos_of_pos ht₁_pos)
    let L₀ : E →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ E y₀).toLinearMap
    have hcf_L₀ : ∀ (μ₀ : Measure E) [IsFiniteMeasure μ₀] (s : ℝ),
        charFun (μ₀.map L₀) s = charFun μ₀ (s • y₀) := fun μ₀ _ s ↦ by
      rw [charFun_apply, integral_map (L₀.continuous_of_finiteDimensional.measurable).aemeasurable
        (by fun_prop), charFun_apply]
      congr with x; simp [L₀, real_inner_smul_right, real_inner_comm]
    have hν_eq : (ν j).map L₀ = gaussianReal 0 ⟨-2 * c, by linarith⟩ := by
      apply ProbabilityTheory.eq_gaussianReal_of_charFun_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ₀ / 2)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have ht_η₀ : |t| < η₀ := by dsimp [δ₀] at ht ⊢; linarith
      rw [hcf_L₀ (ν j) t, hshift_r₀ t,
        hchar_exp j _ (hnorm_bound hε_pos (ht_η₀.trans_le (min_le_left _ _))),
        ← hg_eq_P t ht_η₀, hc t ht.le]
      refine congrArg Complex.exp ?_
      change ((c * t ^ 2 : ℝ) : ℂ) =
        (0 : ℝ) * (t : ℂ) * I - ((-2 * c : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2
      push_cast
      ring
    have hconv_proj : ((μ j).map L₀) ∗ (((μ j).map L₀).map (-id)) = (ν j).map L₀ := by
      apply Measure.ext_of_charFun; ext t
      rw [charFun_conv, charFun_neg_id, charFun_neg, hcf_L₀ (μ j) t, hcf_L₀ (ν j) t,
        charFun_conv, charFun_neg_id, charFun_neg]
    have _ : IsProbabilityMeasure ((μ j).map L₀) := inferInstance
    have _ : IsProbabilityMeasure (((μ j).map L₀).map (-id)) := inferInstance
    exact (ProbabilityTheory.isGaussian_of_conv_eq_gaussianReal (hconv_proj.trans hν_eq)).1
  have hdual_g : ∀ j : Fin 2, IsGaussian (μ j) := fun j ↦
    ProbabilityTheory.isGaussian_of_isGaussian_map fun L ↦ by
      have hL : (L : E → ℝ) = fun x ↦ ⟪(InnerProductSpace.toDual ℝ E).symm L, x⟫ :=
        funext fun x ↦ by simp [InnerProductSpace.toDual_symm_apply]
      rw [hL]; exact hproj_gauss j _
  exact ⟨hdual_g 0, hdual_g 1⟩

end InvertibleHelpers

section TheoremsAB

/-- **Theorem B (`\label{A}`, dual form).** Let `α` be an invertible linear operator on a
finite-dimensional real inner-product space `E` such that `I + α` is also invertible, and let
`ξ₁, ξ₂` be independent `E`-valued random vectors. If the regular conditional distribution of
`L₂ = ξ₁ + α ξ₂` given `L₁ = ξ₁ + ξ₂` is symmetric, then `P.map ξ₁` and `P.map ξ₂` are Gaussian
distributions. -/
theorem heyde_theorem_B_dual
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    (hinv : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap))
    {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    IsGaussian (P.map ξ₁) ∧ IsGaussian (P.map ξ₂) :=
  isGaussian_of_satisfiesHeydeEq_of_bijective_one_add α hinv
    ((isCondDistribSymmetric_iff_satisfiesHeydeEq α hξ₁ hξ₂ hind).mp hsymm)

/-- **Theorem B (`\label{A}`, `main.tex:107-111`).** Let `α` be an invertible linear operator on a
finite-dimensional real inner-product space `E` such that `I + α` is also invertible, and let
`ξ₁, ξ₂` be independent `E`-valued random vectors. If the regular conditional distribution of
`L₁ = ξ₁ + ξ₂` given `L₂ = ξ₁ + α ξ₂` is symmetric, then `P.map ξ₁` and `P.map ξ₂` are Gaussian
distributions. -/
theorem heyde_theorem_B
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    (hinv : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap))
    {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + ξ₂ ω) (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) P) :
    IsGaussian (P.map ξ₁) ∧ IsGaussian (P.map ξ₂) := by
  let η₂ : Ω → E := fun ω ↦ α (ξ₂ ω)
  have hα_meas : Measurable (α : E → E) := α.toLinearMap.continuous_of_finiteDimensional.measurable
  have hη₂ : Measurable η₂ := hα_meas.comp hξ₂
  have hsymm' :
      IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α.symm (η₂ ω)) (fun ω ↦ ξ₁ ω + η₂ ω) P := by
    rwa [show (fun ω ↦ ξ₁ ω + α.symm (η₂ ω)) = (fun ω ↦ ξ₁ ω + ξ₂ ω) by funext ω; simp [η₂]]
  have hinv_symm : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + α.symm.toLinearMap) := by
    refine (injective_iff_bijective_of_fd _).mp fun x y hxy ↦ ?_
    obtain ⟨u, rfl⟩ := α.surjective x; obtain ⟨v, rfl⟩ := α.surjective y
    rw [hinv.1 (by simpa [add_comm] using hxy :
      ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) u =
        ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) v)]
  obtain ⟨hg1, hgη₂⟩ :=
    heyde_theorem_B_dual α.symm hinv_symm hξ₁ hη₂ (hind.comp measurable_id hα_meas) hsymm'
  have hmap_back : P.map ξ₂ = (P.map η₂).map α.symm.toContinuousLinearMap := by
    rw [Measure.map_map (by fun_prop) hη₂]; congr 1; funext ω; simp [η₂]
  exact ⟨hg1, hmap_back ▸ isGaussian_map α.symm.toContinuousLinearMap⟩

/-- **Theorem A (`main.tex:96-102`).** Let `ξ₁` and `ξ₂` be independent real-valued random
variables, and let `a ≠ 0` and `a ≠ -1`. If the conditional distribution of `L₂ = ξ₁ + a ξ₂`
given `L₁ = ξ₁ + ξ₂` is symmetric, then `P.map ξ₁` and `P.map ξ₂` are Gaussian distributions. -/
theorem heyde_theorem_A {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → ℝ} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ -1)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + a * ξ₂ ω) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    IsGaussian (P.map ξ₁) ∧ IsGaussian (P.map ξ₂) := by
  let α : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfNeZero ℝ ℝ a ha0
  have hinv : Function.Bijective ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) + α.toLinearMap) := by
    have h1a : 1 + a ≠ 0 := fun h ↦ ha1 (by linarith)
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y / (1 + a), ?_⟩⟩
    · simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, α,
        LinearEquiv.smulOfNeZero_apply, smul_eq_mul] at hxy
      exact mul_left_cancel₀ h1a (by linarith : (1 + a) * x = (1 + a) * y)
    · simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, α,
        LinearEquiv.smulOfNeZero_apply, smul_eq_mul]; field_simp [h1a]
  exact heyde_theorem_B_dual α hinv hξ₁ hξ₂ hind (by simpa [α, smul_eq_mul] using hsymm)

end TheoremsAB

end Papers.arxiv_2307_01132
