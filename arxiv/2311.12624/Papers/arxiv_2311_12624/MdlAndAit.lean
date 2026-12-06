module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Occam's Razor, Algorithmic Information Theory, and Minimum Description Length

This module formalizes Section 3 and Appendix B
of Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *"Bridging Algorithmic Information Theory
and Machine Learning: A New Approach to Kernel Learning"* (`arXiv:2311.12624v1`):

1. **Kolmogorov complexity and conditional compression**:
   - Existence of conditionally and unconditionally incompressible binary strings of every length
     $n \in \mathbb{N}$ (`exists_incompressible_string`, `exists_incompressible_string_uncond`).
   - Logarithmic prefix-free compression $K(w^m) \le 2 \lfloor \log_2 m \rfloor + c$ of repeated
     patterns such as `1010101010101010` (`prefixComplexity_replicate_le`,
     `prefixComplexity_alternating_le`).
   - Appendix B conditional compression inequalities: unrelated side information cannot hurt
     compression beyond an additive constant (`prefixComplexityCond_le_prefixComplexity_add`),
     identical objects compress to $O(1)$ bits (`prefixComplexityCond_self_le`), and shared-prefix
     strings compress to the suffix complexity (`prefixComplexityCond_append_le`).
2. **Two-part MDL and universal Bayesian mixtures**:
   - Two-part MDL code lengths `twoPartMdlLength` (natural logarithm) and `twoPartMdlLengthBits`
     (base-2 logarithm), and equivalence between minimizing two-part MDL length and maximizing
     penalized likelihood `isMinOn_twoPartMdlLength_iff`.
   - Solomonoff–MDL universal Bayesian mixture `bayesMixture` with prefix-complexity prior weights
     $w_q = 2^{-K(q)}$, summability (`summable_bayesMixture`), sub-probability bounds
     (`bayesMixture_nonneg`, `bayesMixture_le_one`), and dominance bound
     $-\log_2 \mathrm{Bayes}(x) \le -\log_2 M_q(x) + K(q)$ (`neg_logb_bayesMixture_le`).
3. **Parametric MDL and refined Fisher-information complexity**:
   - Parametric MDL objective `parametricMdlLength` with $\frac{d}{2}\log n$ penalty.
   - Grid quantization code-length derivation at precision $\delta = c/\sqrt{n}$
     (`gridQuantizationCodeLength_le`, `mul_gridQuantizationCodeLength_le`).
   - Refined MDL curvature term `refinedMdlComplexity` and its decompositions
     `refinedMdlComplexity_eq_sub` and `refinedMdlComplexity_add_half_dim`.
4. **Bayesian Laplace approximation and Jeffreys prior**:
   - MAP parameter objective `mapParameterObjective` and marginal likelihood `marginalLikelihood`.
   - Exact $d$-dimensional multivariate Gaussian Laplace integral `integral_laplaceQuadratic` and
     its negative logarithm `neg_log_integral_laplaceQuadratic`.
   - Cancellation of $\frac{1}{2} \log \det H$ against the Jeffreys prior
     $p_d(\hat{\theta}) = \sqrt{\det I(\hat{\theta})} / Z$
     (`neg_log_laplace_jeffreys_eq_refinedMdl`, `neg_log_marginalLikelihood_laplace_jeffreys_eq`,
     `neg_log_marginalLikelihood_laplace_jeffreys_eq_nml`).
5. **Regularization in Machine Learning (RML) versus MDL**:
   - Empirical risk plus regularization objective `rmlObjective`.
   - Exact correspondence between log-loss RML and two-part MDL
     (`rmlObjective_logLoss_eq_twoPartMdl`) and between squared-error RML and i.i.d. Gaussian
     negative log-likelihood MDL (`rmlObjective_sqLoss_gaussian_eq`).

## Source correspondence

- `main_accepted_29032024_arxiv.tex`:
  - Section 3 (lines 209–366):
    - Lines 213–220, 241–252: `exists_incompressible_string`, `exists_incompressible_string_uncond`,
      `prefixComplexity_replicate_le`, `prefixComplexity_alternating_le`.
    - Lines 254–309: `twoPartMdlLength`, `twoPartMdlLengthBits`,
      `isMinOn_twoPartMdlLength_iff`.
    - Lines 310–327: `parametricMdlLength`, `gridQuantizationCodeLength_le`,
      `mul_gridQuantizationCodeLength_le`, `refinedMdlComplexity`, `refinedMdlComplexity_eq_sub`,
      `refinedMdlComplexity_add_half_dim`.
    - Lines 330–342: `mapParameterObjective`, `marginalLikelihood`,
      `integral_laplaceQuadratic`, `neg_log_integral_laplaceQuadratic`,
      `neg_log_laplace_jeffreys_eq_refinedMdl`, `neg_log_marginalLikelihood_laplace_jeffreys_eq`,
      `neg_log_marginalLikelihood_laplace_jeffreys_eq_nml`.
    - Lines 343–345: `bayesMixture`, `summable_bayesMixture`, `bayesMixture_nonneg`,
      `bayesMixture_le_one`, `neg_logb_bayesMixture_le`.
    - Lines 348–366: `rmlObjective`, `rmlObjective_logLoss_eq_twoPartMdl`,
      `rmlObjective_sqLoss_gaussian_eq`.
  - Appendix B (lines 559–566):
    - `prefixComplexityCond_le_prefixComplexity_add`, `prefixComplexityCond_self_le`,
      `prefixComplexityCond_append_le`.

## Formalization Notes

* **Section 3 (lines 322 & 340) — Refined MDL $2\pi e$ curvature constant vs. Jeffreys-prior
  Laplace integral**: Line 322 writes the curvature integral as
  $\log \int \sqrt{\det[I(\theta)/(2\pi e)]}\,\mathrm{d}^d\theta$ (`refinedMdlComplexity`),
  whereas the Gaussian Laplace integral around $\hat{\theta}$ with Hessian $n I(\hat{\theta})$
  and normalized Jeffreys prior $p_d(\theta) = \sqrt{\det I(\theta)} / Z$ evaluates to
  $-\log \rho_{\hat{\theta}}(x) + \frac{d}{2}\log n + \log Z - \frac{d}{2}\log(2\pi)$
  $= -\log \rho_{\hat{\theta}}(x) + \frac{d}{2}\log n + \mathrm{refinedMdlComplexity}(d, I)$
  $+ \frac{d}{2}$
  (`neg_log_laplace_jeffreys_eq_refinedMdl`, `neg_log_marginalLikelihood_laplace_jeffreys_eq`).
  The explicit `+(d : ℝ) / 2` offset arises directly from the $1/e$ factor inside $2\pi e$ at
  line 322; without $e$, the NML integral
  $\log \int \sqrt{\det[I(\theta)/(2\pi)]}\,\mathrm{d}^d\theta$
  $= \mathrm{refinedMdlComplexity}(d, I) + d/2$ (`refinedMdlComplexity_add_half_dim`) coincides
  identically with the Jeffreys-prior Laplace integral under the exact second-order Gaussian
  Laplace hypothesis `hlaplace` (`neg_log_marginalLikelihood_laplace_jeffreys_eq_nml`).
* **Section 3 (line 244) — Prefix-free Kolmogorov complexity**: Uniformly uses prefix-free
  Kolmogorov complexity (`Computability.prefixComplexity`, `Computability.prefixComplexityCond`)
  rather than monotone complexity parenthetically mentioned at line 244, matching Kraft's
  inequality at line 344 and the halting/prefix-free formulation in Appendix B (line 563).
-/

public section

namespace Papers.arxiv_2311_12624

section KolmogorovAndConditionalCompression

open Computability InformationTheory

/-- For every length `n : ℕ` and auxiliary string `y : List Bool`, there exists a binary string
`x` of length `n` that is conditionally incompressible: `n ≤ prefixComplexityCond x y`. -/
theorem exists_incompressible_string (n : ℕ) (y : List Bool) :
    ∃ x : List Bool, x.length = n ∧ n ≤ Computability.prefixComplexityCond x y := by
  cases n with
  | zero => exact ⟨[], rfl, Nat.zero_le _⟩
  | succ m =>
    by_contra h
    have hle : ∀ x : List Bool, x.length = m + 1 →
        Computability.prefixComplexityCond x y ≤ m :=
      fun x hx ↦ Nat.lt_succ_iff.mp (Nat.lt_of_not_ge fun hge ↦ h ⟨x, hx, hge⟩)
    have : Finite {x : List Bool | Computability.prefixComplexityCond x y ≤ m} :=
      (Computability.finite_prefixComplexityCond_le y m).to_subtype
    let f : {x : List Bool // x ∈ Computability.stringsOfLength (m + 1)} →
        {x : List Bool | Computability.prefixComplexityCond x y ≤ m} :=
      fun x ↦ ⟨x.1, hle x.1 (Computability.mem_stringsOfLength.mp x.2)⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ hxy
      have hval : (f x₁).1 = (f x₂).1 := congr_arg Subtype.val hxy
      exact Subtype.ext hval
    have hcard : Nat.card {x : List Bool // x ∈ Computability.stringsOfLength (m + 1)} ≤ 2 ^ m :=
      (Nat.card_le_card_of_injective f hinj).trans
        (Computability.card_prefixComplexityCond_le y m)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Computability.card_stringsOfLength] at hcard
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ'] at hcard
    omega

/-- For every length `n : ℕ`, there exists an unconditionally incompressible binary string `x` of
length `n` satisfying `n ≤ prefixComplexity x`. -/
theorem exists_incompressible_string_uncond (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ n ≤ Computability.prefixComplexity x :=
  exists_incompressible_string n []

private lemma primrec_replicate_flatten (pat : List Bool) :
    Primrec (fun m : ℕ ↦ (List.replicate m pat).flatten) := by
  refine (Primrec.nat_rec₁ ([] : List Bool)
    (Primrec.list_append.comp (Primrec.const pat) Primrec.snd).to₂).of_eq fun m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private lemma nat_log2_eq_log_two (m : ℕ) : Nat.log2 m = Nat.log 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [Nat.log2_def]
    split_ifs with hm
    · have hdiv : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hpos : 1 ≤ Nat.log 2 m := Nat.log_pos (by decide) hm
      rw [ih (m / 2) hdiv, Nat.log_div_base 2 m]
      omega
    · have hm' : m < 2 := Nat.lt_of_not_ge hm
      rw [Nat.log_eq_zero_iff.mpr (Or.inl hm')]

/-- Repeating any fixed binary pattern `pat : List Bool` `m` times yields a string whose
prefix-free Kolmogorov complexity is bounded above by `2 * Nat.log 2 m + c` for a uniform
constant `c : ℕ`. -/
theorem prefixComplexity_replicate_le (pat : List Bool) :
    ∃ c : ℕ, ∀ m : ℕ,
      Computability.prefixComplexity (List.replicate m pat).flatten ≤ 2 * Nat.log 2 m + c := by
  let M : List Bool → List Bool →. List Bool :=
    fun p y ↦ (Computability.univPrefixMachine p y).map
      (fun s ↦ (List.replicate s.length pat).flatten)
  have hM_plain : Computability.IsPlainMachine M :=
    Computability.isPlainMachine_iff.mpr <|
      Partrec.map
        (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
        (((primrec_replicate_flatten pat).comp Primrec.list_length).comp Primrec.snd).to_comp.to₂
  have hM_pf : Computability.IsPrefixFreeMachine M := by
    refine Computability.isPrefixFreeMachine_iff.mpr ⟨hM_plain, fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    exact Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y p₁ hp₁ p₂ hp₂ hpref
  obtain ⟨c₁, hc₁⟩ := Computability.prefixComplexityCond_le_of_isPrefixFreeMachine hM_pf
  obtain ⟨c₂, hc₂⟩ := Computability.prefixComplexityNat_le_two_log
  refine ⟨c₁ + c₂, fun m ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ :=
    Computability.exists_prog_prefixComplexity (Computability.natAsString m)
  have hmem : (List.replicate m pat).flatten ∈ M p [] := by
    simpa [M, Computability.length_natAsString] using
      Part.mem_map (fun s : List Bool ↦ (List.replicate s.length pat).flatten) hp
  have hle₁ : Computability.prefixComplexity (List.replicate m pat).flatten ≤
      Computability.prefixComplexityNat m + c₁ := by
    have h := hc₁ p (List.replicate m pat).flatten [] hmem
    rw [hplen, ← Computability.prefixComplexityNat_def] at h
    exact h
  have hle₂ := hc₂ m
  rw [nat_log2_eq_log_two] at hle₂
  omega

/-- Repeating the two-bit alternating pattern `[true, false]` `m` times compresses to at most
`2 * Nat.log 2 m + c` bits for a uniform constant `c : ℕ`. -/
theorem prefixComplexity_alternating_le :
    ∃ c : ℕ, ∀ m : ℕ,
      Computability.prefixComplexity (List.replicate m [true, false]).flatten ≤
        2 * Nat.log 2 m + c :=
  prefixComplexity_replicate_le [true, false]

/-- Unrelated side information `y` cannot hurt prefix-free compression beyond an additive
constant: `prefixComplexityCond x y ≤ prefixComplexity x + c`. -/
theorem prefixComplexityCond_le_prefixComplexity_add :
    ∃ c : ℕ, ∀ x y : List Bool,
      Computability.prefixComplexityCond x y ≤ Computability.prefixComplexity x + c :=
  Computability.prefixComplexityCond_le_prefixComplexity

/-- Identical binary objects compress to `O(1)` bits under conditional prefix-free Kolmogorov
complexity: there exists `c : ℕ` such that `prefixComplexityCond x x ≤ c` for all `x`. -/
theorem prefixComplexityCond_self_le :
    ∃ c : ℕ, ∀ x : List Bool, Computability.prefixComplexityCond x x ≤ c := by
  let M : List Bool → List Bool →. List Bool :=
    fun p y ↦ Part.ofOption (if p = [] then some y else none)
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some py.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hM : Computability.IsPrefixFreeMachine M := by
    refine Computability.isPrefixFreeMachine_iff.mpr
      ⟨Computability.isPlainMachine_iff.mpr hprim.to_comp.ofOption, fun y ↦ ?_⟩
    have hsub : {p : List Bool | (M p y).Dom} ⊆ {[]} := by
      intro p hp
      simp only [M, Set.mem_ofPred_eq, Part.ofOption_dom] at hp
      split_ifs at hp with hp_nil
      · exact Set.mem_singleton_iff.mpr hp_nil
      · simp at hp
    exact (InformationTheory.isPrefixFree_singleton []).anti hsub
  obtain ⟨c, hc⟩ := Computability.prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x ↦ ?_⟩
  have hmem : x ∈ M [] x := by simp [M]
  simpa using hc [] x x hmem

/-- Conditioning on a shared prefix `x` compresses `x ++ z` to `prefixComplexity z + c` bits
for a uniform constant `c : ℕ`. -/
theorem prefixComplexityCond_append_le :
    ∃ c : ℕ, ∀ x z : List Bool,
      Computability.prefixComplexityCond (x ++ z) x ≤ Computability.prefixComplexity z + c := by
  let M : List Bool → List Bool →. List Bool :=
    fun p x ↦ (Computability.univPrefixMachine p []).map (fun z ↦ x ++ z)
  have hu : Partrec (fun a : List Bool × List Bool ↦ Computability.univPrefixMachine a.1 []) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const [])
  have happ : Computable₂ (fun (a : List Bool × List Bool) (z : List Bool) ↦ a.2 ++ z) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp.to₂
  have hM : Computability.IsPrefixFreeMachine M := by
    refine Computability.isPrefixFreeMachine_iff.mpr
      ⟨Computability.isPlainMachine_iff.mpr (Partrec.map hu happ),
        fun _ p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    exact Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
      [] p₁ hp₁ p₂ hp₂ hpref
  obtain ⟨c, hc⟩ := Computability.prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x z ↦ ?_⟩
  obtain ⟨p, hplen, hz⟩ := Computability.exists_prog_prefixComplexity z
  have hmem : x ++ z ∈ M p x := Part.mem_map (fun w ↦ x ++ w) hz
  have hle := hc p (x ++ z) x hmem
  rwa [hplen] at hle

end KolmogorovAndConditionalCompression

section TwoPartMdlAndBayesMixture

/-- Two-part Minimum Description Length (natural-logarithm scale): negative log-likelihood
`- Real.log (q a)` plus model description length `codeLen a`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoPartMdlLength {α : Type*}
    (q : α → ℝ) (codeLen : α → ℝ)
    (a : α) : ℝ :=
  - Real.log (q a) + codeLen a

/-- Definitional characterization of `twoPartMdlLength`. -/
lemma twoPartMdlLength_def {α : Type*} (q : α → ℝ) (codeLen : α → ℝ) (a : α) :
    twoPartMdlLength q codeLen a = - Real.log (q a) + codeLen a := rfl

/-- Two-part Minimum Description Length measured in bits (base-2 logarithm):
`- Real.logb 2 (q a) + (k a : ℝ)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoPartMdlLengthBits
    {α : Type*} (q : α → ℝ) (k : α → ℕ)
    (a : α) : ℝ :=
  - Real.logb 2 (q a) + (k a : ℝ)

/-- Definitional characterization of `twoPartMdlLengthBits`. -/
lemma twoPartMdlLengthBits_def {α : Type*} (q : α → ℝ) (k : α → ℕ) (a : α) :
    twoPartMdlLengthBits q k a = - Real.logb 2 (q a) + (k a : ℝ) := rfl

private lemma exp_neg_twoPartMdlLength {α : Type*} {q codeLen : α → ℝ} {x : α}
    (hx : 0 < q x) :
    Real.exp (- twoPartMdlLength q codeLen x) = q x * Real.exp (- codeLen x) := by
  rw [twoPartMdlLength_def, neg_add, neg_neg, Real.exp_add, Real.exp_log hx]

/-- Minimizing the two-part MDL code length `- Real.log (q a) + codeLen a` on `S` is equivalent
to maximizing the penalized likelihood `q a * Real.exp (- codeLen a)` on `S` whenever `q` is
strictly positive on `S`. -/
theorem isMinOn_twoPartMdlLength_iff {α : Type*} {q codeLen : α → ℝ} {S : Set α}
    (hS : ∀ x ∈ S, 0 < q x) {a : α} (ha : a ∈ S) :
    IsMinOn (twoPartMdlLength q codeLen) S a ↔
      IsMaxOn (fun x ↦ q x * Real.exp (- codeLen x)) S a := by
  refine ⟨fun hmin b hb ↦ ?_, fun hmax b hb ↦ ?_⟩
  · change q b * Real.exp (- codeLen b) ≤ q a * Real.exp (- codeLen a)
    rw [← exp_neg_twoPartMdlLength (hS b hb), ← exp_neg_twoPartMdlLength (hS a ha),
      Real.exp_le_exp, neg_le_neg_iff]
    exact hmin hb
  · change twoPartMdlLength q codeLen a ≤ twoPartMdlLength q codeLen b
    have hle : q b * Real.exp (- codeLen b) ≤ q a * Real.exp (- codeLen a) := hmax hb
    rw [← exp_neg_twoPartMdlLength (hS b hb), ← exp_neg_twoPartMdlLength (hS a ha),
      Real.exp_le_exp, neg_le_neg_iff] at hle
    exact hle

/-- Solomonoff–MDL universal Bayesian mixture `∑' q, M q x * 2 ^ (- K(q))` over binary model
descriptions `q : List Bool`. -/
@[expose, nolint defsWithUnderscore] noncomputable def bayesMixture
    (M : List Bool → List Bool → ℝ) (x : List Bool) : ℝ :=
  ∑' q : List Bool, M q x * (2 : ℝ) ^ (-(Computability.prefixComplexity q : ℤ))

/-- Definitional characterization of `bayesMixture`. -/
lemma bayesMixture_def (M : List Bool → List Bool → ℝ) (x : List Bool) :
    bayesMixture M x =
      ∑' q : List Bool, M q x * (2 : ℝ) ^ (-(Computability.prefixComplexity q : ℤ)) := rfl

private lemma two_zpow_neg_nat_eq_inv_pow (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- The series defining `bayesMixture M x` is summable in `ℝ` whenever `q ↦ M q x` is
nonnegative and bounded above. -/
theorem summable_bayesMixture {M : List Bool → List Bool → ℝ} {x : List Bool}
    (hnonneg : ∀ q : List Bool, 0 ≤ M q x) (hbound : ∃ C : ℝ, ∀ q : List Bool, M q x ≤ C) :
    Summable (fun q : List Bool ↦
      M q x * (2 : ℝ) ^ (-(Computability.prefixComplexity q : ℤ))) := by
  obtain ⟨C, hC⟩ := hbound
  refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_)
    (Computability.summable_two_inv_pow_prefixComplexity.mul_left C)
  · exact mul_nonneg (hnonneg q) (zpow_nonneg zero_le_two _)
  · rw [two_zpow_neg_nat_eq_inv_pow]
    exact mul_le_mul_of_nonneg_right (hC q)
      (pow_nonneg (inv_nonneg.mpr zero_le_two) (Computability.prefixComplexity q))

/-- The Bayesian mixture `bayesMixture M x` is nonnegative whenever every model assigns
nonnegative weight `0 ≤ M q x`. -/
theorem bayesMixture_nonneg {M : List Bool → List Bool → ℝ} {x : List Bool}
    (hnonneg : ∀ q : List Bool, 0 ≤ M q x) :
    0 ≤ bayesMixture M x :=
  tsum_nonneg fun q ↦ mul_nonneg (hnonneg q) (zpow_nonneg zero_le_two _)

/-- By Kraft's inequality for prefix-free Kolmogorov complexity, `bayesMixture M x ≤ 1` whenever
`0 ≤ M q x ≤ 1` for all `q`. -/
theorem bayesMixture_le_one {M : List Bool → List Bool → ℝ} {x : List Bool}
    (hM : ∀ q : List Bool, 0 ≤ M q x ∧ M q x ≤ 1) :
    bayesMixture M x ≤ 1 := by
  have hsum := summable_bayesMixture (fun q ↦ (hM q).1) ⟨1, fun q ↦ (hM q).2⟩
  refine (hsum.tsum_le_tsum (fun q ↦ ?_)
    Computability.summable_two_inv_pow_prefixComplexity).trans
    Computability.tsum_real_two_inv_pow_prefixComplexity_le_one
  rw [two_zpow_neg_nat_eq_inv_pow]
  exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr zero_le_two) _) (hM q).2

/-- Universal code-length dominance of the Bayesian mixture: for every model `q` with `0 < M q x`
(and nonnegative bounded-above `M · x`),
`- Real.logb 2 (bayesMixture M x) ≤ - Real.logb 2 (M q x) + K(q)`. -/
theorem neg_logb_bayesMixture_le {M : List Bool → List Bool → ℝ} {x q : List Bool}
    (hq : 0 < M q x) (hnonneg : ∀ r : List Bool, 0 ≤ M r x)
    (hbound : ∃ C : ℝ, ∀ r : List Bool, M r x ≤ C) :
    - Real.logb 2 (bayesMixture M x) ≤
      - Real.logb 2 (M q x) + (Computability.prefixComplexity q : ℝ) := by
  have hsum := summable_bayesMixture hnonneg hbound
  have hterm : M q x * (2 : ℝ) ^ (-(Computability.prefixComplexity q : ℤ)) ≤
      bayesMixture M x :=
    hsum.le_tsum q fun r _ ↦ mul_nonneg (hnonneg r) (zpow_nonneg zero_le_two _)
  have hpos_term : 0 < M q x * (2 : ℝ) ^ (-(Computability.prefixComplexity q : ℤ)) :=
    mul_pos hq (zpow_pos zero_lt_two _)
  have hpos_mix : 0 < bayesMixture M x := lt_of_lt_of_le hpos_term hterm
  have hlog : Real.logb 2 (M q x * (2 : ℝ) ^ (-(Computability.prefixComplexity q : ℤ))) ≤
      Real.logb 2 (bayesMixture M x) :=
    (Real.logb_le_logb one_lt_two hpos_term hpos_mix).mpr hterm
  rw [Real.logb_mul hq.ne' (zpow_ne_zero _ two_ne_zero),
    ← Real.rpow_intCast (2 : ℝ) (-(Computability.prefixComplexity q : ℤ)),
    Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  push_cast at hlog
  linarith

end TwoPartMdlAndBayesMixture

section ParametricAndRefinedMdl

/-- Parametric Minimum Description Length objective for dimension `m.1` and parameter vector
`m.2 : Fin m.1 → ℝ` at sample size `n`, combining negative log-likelihood, `(d / 2) * Real.log n`,
and curvature term `curv d`. -/
@[expose, nolint defsWithUnderscore] noncomputable def parametricMdlLength
    (negLogLik : ℕ → (Σ d : ℕ, Fin d → ℝ) → ℝ)
    (curv : ℕ → ℝ) (n : ℕ) (m : Σ d : ℕ, Fin d → ℝ) : ℝ :=
  negLogLik n m + (m.1 : ℝ) / 2 * Real.log n + curv m.1

/-- Definitional characterization of `parametricMdlLength`. -/
lemma parametricMdlLength_def (negLogLik : ℕ → (Σ d : ℕ, Fin d → ℝ) → ℝ)
    (curv : ℕ → ℝ) (n : ℕ) (m : Σ d : ℕ, Fin d → ℝ) :
    parametricMdlLength negLogLik curv n m =
      negLogLik n m + (m.1 : ℝ) / 2 * Real.log n + curv m.1 := rfl

/-- Quantizing a bounded parameter interval `[-R, R]` at statistical precision `δ = c / √n`
requires `G = Nat.ceil (2 * R / δ) + 1` grid points, whose logarithmic code length is bounded by
`(1 / 2) * Real.log n + Real.log (2 * R / c + 2)`. -/
theorem gridQuantizationCodeLength_le (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (n : ℕ) (hn : 1 ≤ n) :
    let δ : ℝ := c / Real.sqrt n
    let G : ℕ := Nat.ceil (2 * R / δ) + 1
    Real.log G ≤ (1 / 2 : ℝ) * Real.log n + Real.log (2 * R / c + 2) := by
  intro δ G
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_ge
  have hδ_pos : 0 < δ := div_pos hc hsqrt_pos
  have hceil : (Nat.ceil (2 * R / δ) : ℝ) < 2 * R / δ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hG_pos : (0 : ℝ) < G := by positivity
  have hdiv_eq : 2 * R / δ = (2 * R / c) * Real.sqrt n := by
    simp only [δ]
    field_simp
  have hG_le : (G : ℝ) ≤ (2 * R / c + 2) * Real.sqrt n := by
    have h1 : (G : ℝ) = (Nat.ceil (2 * R / δ) : ℝ) + 1 := by
      simp [G, Nat.cast_add]
    linarith
  have hrhs_pos : 0 < (2 * R / c + 2) * Real.sqrt n := by positivity
  calc Real.log G
      ≤ Real.log ((2 * R / c + 2) * Real.sqrt n) :=
        Real.log_le_log hG_pos hG_le
    _ = Real.log (2 * R / c + 2) + Real.log (Real.sqrt n) :=
        Real.log_mul (by positivity) hsqrt_pos.ne'
    _ = (1 / 2 : ℝ) * Real.log n + Real.log (2 * R / c + 2) := by
        rw [Real.log_sqrt hn_pos.le]
        ring

/-- Quantizing `d` parameters independently on `[-R, R]^d` at precision `δ = c / √n` yields
logarithmic description length at most `(d / 2) * Real.log n + d * Real.log (2 * R / c + 2)`. -/
theorem mul_gridQuantizationCodeLength_le (d : ℕ) (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (n : ℕ) (hn : 1 ≤ n) :
    let δ : ℝ := c / Real.sqrt n
    let G : ℕ := Nat.ceil (2 * R / δ) + 1
    (d : ℝ) * Real.log G ≤ (d : ℝ) / 2 * Real.log n + (d : ℝ) * Real.log (2 * R / c + 2) := by
  intro δ G
  dsimp only [δ, G]
  have h1 := mul_le_mul_of_nonneg_left
    (gridQuantizationCodeLength_le R c hR hc n hn) (Nat.cast_nonneg d)
  calc (d : ℝ) * Real.log (Nat.ceil (2 * R / (c / Real.sqrt n)) + 1 : ℕ)
      ≤ (d : ℝ) * ((1 / 2 : ℝ) * Real.log n + Real.log (2 * R / c + 2)) := h1
    _ = (d : ℝ) / 2 * Real.log n + (d : ℝ) * Real.log (2 * R / c + 2) := by ring

/-- Refined MDL Fisher-information curvature complexity
`Real.log (∫ θ, Real.sqrt ((2 * Real.pi * Real.exp 1)⁻¹ • I θ).det)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def refinedMdlComplexity (d : ℕ)
    (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.log (∫ θ : Fin d → ℝ, Real.sqrt ((2 * Real.pi * Real.exp 1)⁻¹ • I θ).det)

/-- Definitional characterization of `refinedMdlComplexity`. -/
lemma refinedMdlComplexity_def (d : ℕ)
    (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    refinedMdlComplexity d I =
      Real.log (∫ θ : Fin d → ℝ, Real.sqrt ((2 * Real.pi * Real.exp 1)⁻¹ • I θ).det) := rfl

/-- Decomposition of `refinedMdlComplexity` separating the Fisher-information integral
`Real.log (∫ θ, Real.sqrt (I θ).det)` from the dimensional constant
`-(d / 2) * Real.log (2 * Real.pi * Real.exp 1)`. -/
theorem refinedMdlComplexity_eq_sub (d : ℕ)
    (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hdet : ∀ θ : Fin d → ℝ, 0 ≤ (I θ).det)
    (hpos : 0 < ∫ θ : Fin d → ℝ, Real.sqrt (I θ).det) :
    refinedMdlComplexity d I =
      Real.log (∫ θ : Fin d → ℝ, Real.sqrt (I θ).det) -
        (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) := by
  set r : ℝ := (2 * Real.pi * Real.exp 1)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos 1))
  have hintegrand :
      (fun θ : Fin d → ℝ ↦ Real.sqrt (r • I θ).det) =
        fun θ : Fin d → ℝ ↦ Real.sqrt (r ^ d) * Real.sqrt (I θ).det := by
    ext θ
    rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul' _ (hdet θ)]
  rw [refinedMdlComplexity_def, hintegrand, MeasureTheory.integral_const_mul,
    Real.log_mul (Real.sqrt_pos.mpr (pow_pos hr_pos d)).ne' hpos.ne',
    Real.log_sqrt (pow_nonneg hr_pos.le d), Real.log_pow, Real.log_inv]
  ring

/-- Relation between `refinedMdlComplexity` (with `2 * π * e` as in TeX line 322) and the
`2 * π`-normalized NML Fisher integral `Real.log (∫ θ, Real.sqrt ((2 * Real.pi)⁻¹ • I θ).det)`:
the `1 / e` factor shifts the curvature term by `-(d / 2)`, so adding `(d / 2)` recovers the
`2 * π` Fisher integral. -/
theorem refinedMdlComplexity_add_half_dim (d : ℕ)
    (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hdet : ∀ θ : Fin d → ℝ, 0 ≤ (I θ).det)
    (hpos : 0 < ∫ θ : Fin d → ℝ, Real.sqrt (I θ).det) :
    refinedMdlComplexity d I + (d : ℝ) / 2 =
      Real.log (∫ θ : Fin d → ℝ, Real.sqrt ((2 * Real.pi)⁻¹ • I θ).det) := by
  set r : ℝ := (2 * Real.pi)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hintegrand :
      (fun θ : Fin d → ℝ ↦ Real.sqrt (r • I θ).det) =
        fun θ : Fin d → ℝ ↦ Real.sqrt (r ^ d) * Real.sqrt (I θ).det := by
    ext θ
    rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul' _ (hdet θ)]
  rw [hintegrand, MeasureTheory.integral_const_mul,
    Real.log_mul (Real.sqrt_pos.mpr (pow_pos hr_pos d)).ne' hpos.ne',
    Real.log_sqrt (pow_nonneg hr_pos.le d), Real.log_pow, Real.log_inv,
    refinedMdlComplexity_eq_sub d I hdet hpos,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

end ParametricAndRefinedMdl

section LaplaceAndJeffreys

open scoped Matrix

/-- MAP parameter objective `ρ θ * p θ` for fixed dimension `d`. -/
@[expose, nolint defsWithUnderscore] def mapParameterObjective
    (d : ℕ) (ρ p : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ρ θ * p θ

/-- Definitional characterization of `mapParameterObjective`. -/
lemma mapParameterObjective_def (d : ℕ) (ρ p : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    mapParameterObjective d ρ p θ = ρ θ * p θ := rfl

/-- Marginal likelihood `∫ θ, ρ d θ * p d θ` used for Bayesian model selection across dimensions
`d : ℕ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def marginalLikelihood
    (ρ p : ∀ d : ℕ, (Fin d → ℝ) → ℝ) (d : ℕ) : ℝ :=
  ∫ θ : Fin d → ℝ, ρ d θ * p d θ

/-- Definitional characterization of `marginalLikelihood`. -/
lemma marginalLikelihood_def
    (ρ p : ∀ d : ℕ, (Fin d → ℝ) → ℝ) (d : ℕ) :
    marginalLikelihood ρ p d = ∫ θ : Fin d → ℝ, ρ d θ * p d θ := rfl

/-- Marginal likelihood expressed as the integral of `mapParameterObjective`. -/
theorem marginalLikelihood_eq_integral_mapParameterObjective
    (ρ p : ∀ d : ℕ, (Fin d → ℝ) → ℝ) (d : ℕ) :
    marginalLikelihood ρ p d = ∫ θ : Fin d → ℝ, mapParameterObjective d (ρ d) (p d) θ :=
  rfl

/-- Maximizing `mapParameterObjective d ρ p` over `S` is equivalent to minimizing the two-part
MDL negative log-posterior `- Real.log (ρ θ) - Real.log (p θ)` when `ρ` and `p` are positive on
`S`. -/
theorem isMaxOn_mapParameterObjective_iff_isMinOn_twoPartMdl
    {d : ℕ} {ρ p : (Fin d → ℝ) → ℝ} {S : Set (Fin d → ℝ)}
    (hρ : ∀ θ ∈ S, 0 < ρ θ) (hp : ∀ θ ∈ S, 0 < p θ) {θ_hat : Fin d → ℝ} (hθ : θ_hat ∈ S) :
    IsMaxOn (mapParameterObjective d ρ p) S θ_hat ↔
      IsMinOn (twoPartMdlLength ρ (fun θ ↦ - Real.log (p θ))) S θ_hat := by
  have hS : ∀ θ ∈ S, 0 < ρ θ := hρ
  have hmin := (isMinOn_twoPartMdlLength_iff (codeLen := fun θ ↦ - Real.log (p θ)) hS hθ).symm
  refine Iff.trans ?_ hmin
  refine ⟨fun hmax θ hθ' ↦ ?_, fun hmax θ hθ' ↦ ?_⟩
  · have hle : ρ θ * p θ ≤ ρ θ_hat * p θ_hat := hmax hθ'
    simpa [Real.exp_neg, Real.exp_log (hp θ hθ'), Real.exp_log (hp θ_hat hθ)] using hle
  · have hle := hmax hθ'
    simpa [mapParameterObjective_def, Real.exp_neg, Real.exp_log (hp θ hθ'),
      Real.exp_log (hp θ_hat hθ)] using hle

private lemma sqrt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Exact $d$-dimensional multivariate Gaussian Laplace integral around `θ_hat` with positive
definite Hessian `H`:
`∫ θ, exp (L_hat - (n / 2) * star (θ - θ_hat) ⬝ᵥ (H *ᵥ (θ - θ_hat)))` equals
`exp L_hat * (2 * π) ^ (d / 2) * n ^ (-d / 2) * (√(det H))⁻¹`. -/
theorem integral_laplaceQuadratic (d : ℕ) (n : ℕ) (hn : 0 < n) (L_hat : ℝ)
    (θ_hat : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef) :
    (∫ θ : Fin d → ℝ,
      Real.exp (L_hat - (n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (H *ᵥ (θ - θ_hat)))) =
      Real.exp L_hat * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (n : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt H.det)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hHerm : H.IsHermitian := hH.isHermitian
  let b := hHerm.eigenvectorBasis
  let lam := hHerm.eigenvalues
  let U : Matrix (Fin d) (Fin d) ℝ := hHerm.eigenvectorUnitary
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans
      (b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
  have he_mp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (PiLp.volume_preserving_toLp (Fin d)).trans
      (b.measurePreserving_measurableEquiv.trans
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)))
  have he_apply : ∀ θ : Fin d → ℝ, e θ = star U *ᵥ θ := by
    intro θ
    ext i
    change (b.repr (WithLp.toLp 2 θ)) i = (star U *ᵥ θ) i
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [U, dotProduct, Matrix.mulVec, mul_comm]
    rfl
  have hquad : ∀ θ : Fin d → ℝ,
      star θ ⬝ᵥ (H *ᵥ θ) = ∑ i : Fin d, lam i * (e θ i) ^ 2 := by
    intro θ
    have hspec : H = U * Matrix.diagonal lam * star U := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
    have hvec : star θ ᵥ* U = e θ := by
      rw [he_apply]
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hvec, ← he_apply θ]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hshift :
      (∫ θ : Fin d → ℝ,
        Real.exp (L_hat - (n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (H *ᵥ (θ - θ_hat)))) =
        Real.exp L_hat *
          ∫ θ : Fin d → ℝ, Real.exp (- ((n : ℝ) / 2 * star θ ⬝ᵥ (H *ᵥ θ))) := by
    have hsub :
        (∫ θ : Fin d → ℝ,
          Real.exp (L_hat - (n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (H *ᵥ (θ - θ_hat)))) =
          ∫ θ : Fin d → ℝ,
            Real.exp (L_hat - (n : ℝ) / 2 * star θ ⬝ᵥ (H *ᵥ θ)) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun θ ↦ Real.exp (L_hat - (n : ℝ) / 2 * star θ ⬝ᵥ (H *ᵥ θ))) θ_hat
    rw [hsub, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [sub_eq_add_neg, Real.exp_add]
  have hdiag :
      (∫ θ : Fin d → ℝ, Real.exp (- ((n : ℝ) / 2 * star θ ⬝ᵥ (H *ᵥ θ)))) =
        ∏ i : Fin d, Real.sqrt (2 * Real.pi / ((n : ℝ) * lam i)) := by
    have hexp :
        (fun θ : Fin d → ℝ ↦ Real.exp (- ((n : ℝ) / 2 * star θ ⬝ᵥ (H *ᵥ θ)))) =
          fun θ : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (- ((n : ℝ) * lam i / 2) * (e θ i) ^ 2) := by
      ext θ
      rw [hquad θ, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring_nf
    rw [hexp, he_mp.integral_comp' (fun y : Fin d → ℝ ↦
      ∏ i : Fin d, Real.exp (- ((n : ℝ) * lam i / 2) * (y i) ^ 2)),
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (fun (i : Fin d) (t : ℝ) ↦ Real.exp (- ((n : ℝ) * lam i / 2) * t ^ 2))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_gaussian ((n : ℝ) * lam i / 2)]
    congr 1
    ring
  have hprod :
      (∏ i : Fin d, Real.sqrt (2 * Real.pi / ((n : ℝ) * lam i))) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * (n : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt H.det)⁻¹ := by
    have hlam_pos : ∀ i : Fin d, 0 < lam i := hH.eigenvalues_pos
    have hfac :
        (∏ i : Fin d, Real.sqrt (2 * Real.pi / ((n : ℝ) * lam i))) =
          ∏ i : Fin d,
            ((Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ)⁻¹)) * (Real.sqrt (lam i))⁻¹) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hdiv : 2 * Real.pi / ((n : ℝ) * lam i) = (2 * Real.pi * (n : ℝ)⁻¹) * (lam i)⁻¹ := by
        ring
      rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_inv (lam i)]
    rw [hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib,
      ← sqrt_finset_prod Finset.univ lam (fun i _ ↦ (hlam_pos i).le)]
    have hdet : (∏ i : Fin d, lam i) = H.det := by
      simpa [lam] using hHerm.det_eq_prod_eigenvalues.symm
    have hp1 : Real.sqrt (2 * Real.pi) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_eq_div]
    have hp2 : Real.sqrt ((n : ℝ)⁻¹) ^ d = (n : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
      congr 1
      ring
    rw [hdet, hp1, hp2]
  rw [hshift, hdiag, hprod]
  ring

/-- Negative logarithm of the $d$-dimensional Gaussian Laplace integral around `θ_hat` with
positive definite Hessian `H`:
`- log (∫ θ, exp (L_hat - (n / 2) * star (θ - θ_hat) ⬝ᵥ (H *ᵥ (θ - θ_hat))))` equals
`- L_hat + (d / 2) * log n - (d / 2) * log (2 * π) + (1 / 2) * log (det H)`. -/
theorem neg_log_integral_laplaceQuadratic (d : ℕ) (n : ℕ) (hn : 0 < n) (L_hat : ℝ)
    (θ_hat : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef) :
    - Real.log (∫ θ : Fin d → ℝ,
      Real.exp (L_hat - (n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (H *ᵥ (θ - θ_hat)))) =
      - L_hat + (d : ℝ) / 2 * Real.log n -
        (d : ℝ) / 2 * Real.log (2 * Real.pi) + 1 / 2 * Real.log H.det := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdet_pos : 0 < H.det := hH.det_pos
  rw [integral_laplaceQuadratic d n hn L_hat θ_hat H hH]
  have hp1 : Real.exp L_hat ≠ 0 := (Real.exp_pos L_hat).ne'
  have hp2 : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have hp3 : (n : ℝ) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  have hp4 : (Real.sqrt H.det)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hdet_pos).ne'
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hp1 hp2) hp3) hp4,
    Real.log_mul (mul_ne_zero hp1 hp2) hp3,
    Real.log_mul hp1 hp2,
    Real.log_exp,
    Real.log_rpow (by positivity),
    Real.log_rpow hn_pos,
    Real.log_inv,
    Real.log_sqrt hdet_pos.le]
  ring

/-- Cancellation of the Hessian determinant term under Jeffreys' prior
`p_d θ_hat = √(det I(θ_hat)) / Z`: the negative log-Laplace marginal likelihood equals
`- Real.log (ρ θ_hat) + (d / 2) * Real.log n + refinedMdlComplexity d I + d / 2`.

The explicit `+(d : ℝ) / 2` offset arises because TeX line 322 defines `refinedMdlComplexity`
with `2 * π * e` inside the Fisher determinant, shifting the curvature integral by `-(d / 2)`
relative to the standard `2 * π`-normalized NML Fisher integral (see
`refinedMdlComplexity_add_half_dim`). -/
theorem neg_log_laplace_jeffreys_eq_refinedMdl (d : ℕ) (n : ℕ) (hn : 0 < n)
    (ρ p_d : (Fin d → ℝ) → ℝ) (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (θ_hat : Fin d → ℝ) (hρ : 0 < ρ θ_hat)
    (hp : p_d θ_hat =
      Real.sqrt (I θ_hat).det / ∫ ϑ : Fin d → ℝ, Real.sqrt (I ϑ).det)
    (hI_det : ∀ ϑ : Fin d → ℝ, 0 ≤ (I ϑ).det)
    (hI_pos : (I θ_hat).PosDef)
    (hZ : 0 < ∫ ϑ : Fin d → ℝ, Real.sqrt (I ϑ).det) :
    - Real.log (∫ θ : Fin d → ℝ,
        ρ θ_hat * p_d θ_hat *
          Real.exp (- ((n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (I θ_hat *ᵥ (θ - θ_hat))))) =
      - Real.log (ρ θ_hat) + (d : ℝ) / 2 * Real.log n +
        refinedMdlComplexity d I + (d : ℝ) / 2 := by
  have hdet_pos : 0 < (I θ_hat).det := hI_pos.det_pos
  have hp_pos : 0 < p_d θ_hat := by
    rw [hp]
    exact div_pos (Real.sqrt_pos.mpr hdet_pos) hZ
  have hprod_pos : 0 < ρ θ_hat * p_d θ_hat := mul_pos hρ hp_pos
  have hint :
      (∫ θ : Fin d → ℝ,
        ρ θ_hat * p_d θ_hat *
          Real.exp (- ((n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (I θ_hat *ᵥ (θ - θ_hat))))) =
        ∫ θ : Fin d → ℝ,
          Real.exp (Real.log (ρ θ_hat * p_d θ_hat) -
            (n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (I θ_hat *ᵥ (θ - θ_hat))) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    conv_lhs => rw [← Real.exp_log hprod_pos, ← Real.exp_add, ← sub_eq_add_neg]
  rw [hint, neg_log_integral_laplaceQuadratic d n hn
    (Real.log (ρ θ_hat * p_d θ_hat)) θ_hat (I θ_hat) hI_pos,
    Real.log_mul hρ.ne' hp_pos.ne', hp,
    Real.log_div (Real.sqrt_pos.mpr hdet_pos).ne' hZ.ne',
    Real.log_sqrt hdet_pos.le,
    refinedMdlComplexity_eq_sub d I hI_det hZ,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- `marginalLikelihood` specialization of the Laplace--Jeffreys identity: under the explicit
assumption `hlaplace` that the `d`-dimensional posterior integrand equals its exact second-order
Gaussian Laplace integral around `θ_hat` under the normalized Jeffreys prior
`p d θ_hat = √(det I(θ_hat)) / Z`, `- log (marginalLikelihood ρ p d)` equals
`- log (ρ d θ_hat) + (d / 2) log n + refinedMdlComplexity d I + d / 2`.

See `neg_log_marginalLikelihood_laplace_jeffreys_eq_nml` for the equivalent identity with the
standard `2 * π`-normalized Fisher integral, where the `+(d / 2)` offset disappears. -/
theorem neg_log_marginalLikelihood_laplace_jeffreys_eq (d : ℕ) (n : ℕ) (hn : 0 < n)
    (ρ p : ∀ k : ℕ, (Fin k → ℝ) → ℝ) (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (θ_hat : Fin d → ℝ) (hρ : 0 < ρ d θ_hat)
    (hp : p d θ_hat =
      Real.sqrt (I θ_hat).det / ∫ ϑ : Fin d → ℝ, Real.sqrt (I ϑ).det)
    (hI_det : ∀ ϑ : Fin d → ℝ, 0 ≤ (I ϑ).det)
    (hI_pos : (I θ_hat).PosDef)
    (hZ : 0 < ∫ ϑ : Fin d → ℝ, Real.sqrt (I ϑ).det)
    (hlaplace : marginalLikelihood ρ p d =
      ∫ θ : Fin d → ℝ, ρ d θ_hat * p d θ_hat *
        Real.exp (- ((n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (I θ_hat *ᵥ (θ - θ_hat))))) :
    - Real.log (marginalLikelihood ρ p d) =
      - Real.log (ρ d θ_hat) + (d : ℝ) / 2 * Real.log n +
        refinedMdlComplexity d I + (d : ℝ) / 2 := by
  rw [hlaplace]
  exact neg_log_laplace_jeffreys_eq_refinedMdl d n hn (ρ d) (p d) I θ_hat hρ hp hI_det hI_pos hZ

/-- Exact `2 * π`-normalized NML specialization of the Laplace--Jeffreys identity: under the
exact second-order Laplace assumption `hlaplace` and normalized Jeffreys prior `hp`,
`- Real.log (marginalLikelihood ρ p d)` equals
`- Real.log (ρ d θ_hat) + (d / 2) * Real.log n + Real.log (∫ θ, √(det ((2 * π)⁻¹ • I θ)))`
with zero `+(d / 2)` offset. -/
theorem neg_log_marginalLikelihood_laplace_jeffreys_eq_nml (d : ℕ) (n : ℕ) (hn : 0 < n)
    (ρ p : ∀ k : ℕ, (Fin k → ℝ) → ℝ) (I : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (θ_hat : Fin d → ℝ) (hρ : 0 < ρ d θ_hat)
    (hp : p d θ_hat =
      Real.sqrt (I θ_hat).det / ∫ ϑ : Fin d → ℝ, Real.sqrt (I ϑ).det)
    (hI_det : ∀ ϑ : Fin d → ℝ, 0 ≤ (I ϑ).det)
    (hI_pos : (I θ_hat).PosDef)
    (hZ : 0 < ∫ ϑ : Fin d → ℝ, Real.sqrt (I ϑ).det)
    (hlaplace : marginalLikelihood ρ p d =
      ∫ θ : Fin d → ℝ, ρ d θ_hat * p d θ_hat *
        Real.exp (- ((n : ℝ) / 2 * star (θ - θ_hat) ⬝ᵥ (I θ_hat *ᵥ (θ - θ_hat))))) :
    - Real.log (marginalLikelihood ρ p d) =
      - Real.log (ρ d θ_hat) + (d : ℝ) / 2 * Real.log n +
        Real.log (∫ θ : Fin d → ℝ, Real.sqrt ((2 * Real.pi)⁻¹ • I θ).det) := by
  rw [neg_log_marginalLikelihood_laplace_jeffreys_eq d n hn ρ p I θ_hat hρ hp hI_det hI_pos hZ
    hlaplace, add_assoc, refinedMdlComplexity_add_half_dim d I hI_det hZ]

end LaplaceAndJeffreys

section RegularizationVsMdl

/-- Regularized Machine Learning (RML) objective combining empirical loss over `n` samples
`(xs t, ys t)` with regularization penalty `lam * reg f`. -/
@[expose, nolint defsWithUnderscore] def rmlObjective
    {α X : Type*} {n : ℕ} (loss : ℝ → ℝ → ℝ) (reg : α → ℝ) (lam : ℝ)
    (xs : Fin n → X) (ys : Fin n → ℝ) (eval : α → X → ℝ) (f : α) : ℝ :=
  (∑ t : Fin n, loss (eval f (xs t)) (ys t)) + lam * reg f

/-- Definitional characterization of `rmlObjective`. -/
lemma rmlObjective_def {α X : Type*} {n : ℕ} (loss : ℝ → ℝ → ℝ) (reg : α → ℝ) (lam : ℝ)
    (xs : Fin n → X) (ys : Fin n → ℝ) (eval : α → X → ℝ) (f : α) :
    rmlObjective loss reg lam xs ys eval f =
      (∑ t : Fin n, loss (eval f (xs t)) (ys t)) + lam * reg f := rfl

/-- Under log-loss `loss y_hat y = - Real.log (pdf y_hat y)`, the RML objective coincides
with the two-part MDL length of the i.i.d. product model `g ↦ ∏ t, pdf (eval g (xs t)) (ys t)`
and penalty `g ↦ lam * reg g`. -/
theorem rmlObjective_logLoss_eq_twoPartMdl {α X : Type*} {n : ℕ}
    (pdf : ℝ → ℝ → ℝ) (reg : α → ℝ) (lam : ℝ) (xs : Fin n → X) (ys : Fin n → ℝ)
    (eval : α → X → ℝ) (f : α)
    (hpdf : ∀ t : Fin n, 0 < pdf (eval f (xs t)) (ys t)) :
    rmlObjective (fun y_hat y ↦ - Real.log (pdf y_hat y)) reg lam xs ys eval f =
      twoPartMdlLength (fun g ↦ ∏ t : Fin n, pdf (eval g (xs t)) (ys t))
        (fun g ↦ lam * reg g) f := by
  rw [rmlObjective_def, twoPartMdlLength_def,
    Real.log_prod (fun t _ ↦ (hpdf t).ne'), Finset.sum_neg_distrib]

/-- Under a Gaussian noise model with standard deviation `σ > 0`, squared-error RML agrees with
the two-part MDL length of the i.i.d. Gaussian likelihood up to the `f`-independent additive
constant `(n / 2) * Real.log (2 * Real.pi * σ ^ 2)`. -/
theorem rmlObjective_sqLoss_gaussian_eq {α X : Type*} {n : ℕ}
    (reg : α → ℝ) (lam σ : ℝ) (hσ : 0 < σ) (xs : Fin n → X) (ys : Fin n → ℝ)
    (eval : α → X → ℝ) (f : α) :
    rmlObjective (fun y_hat y ↦ (y - y_hat) ^ 2 / (2 * σ ^ 2)) reg lam xs ys eval f +
      (n : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) =
      twoPartMdlLength
        (fun g ↦ ∏ t : Fin n,
          (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
            Real.exp (- (ys t - eval g (xs t)) ^ 2 / (2 * σ ^ 2)))
        (fun g ↦ lam * reg g) f := by
  let pdf : ℝ → ℝ → ℝ := fun y_hat y ↦
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (- (y - y_hat) ^ 2 / (2 * σ ^ 2))
  have hvar_pos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hpdf_pos : ∀ y_hat y : ℝ, 0 < pdf y_hat y :=
    fun y_hat y ↦ mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hvar_pos)) (Real.exp_pos _)
  have hlog : ∀ y_hat y : ℝ,
      - Real.log (pdf y_hat y) =
        1 / 2 * Real.log (2 * Real.pi * σ ^ 2) + (y - y_hat) ^ 2 / (2 * σ ^ 2) := by
    intro y_hat y
    simp only [pdf]
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hvar_pos).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt hvar_pos.le, Real.log_exp]
    ring
  have heq := rmlObjective_logLoss_eq_twoPartMdl pdf reg lam xs ys eval f
    (fun t ↦ hpdf_pos (eval f (xs t)) (ys t))
  rw [← heq, rmlObjective_def, rmlObjective_def]
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

end RegularizationVsMdl

end Papers.arxiv_2311_12624

end
