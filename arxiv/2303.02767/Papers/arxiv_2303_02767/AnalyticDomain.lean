module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiongyan Wang, Xiao Yao, "Difference
   independence of the Euler gamma function", arXiv:2303.02767v1,
   https://arxiv.org/abs/2303.02767. Original paper copyright (c) 2023 Qiongyan Wang, Xiao Yao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Analytic Domain and Difference-Tuple Preliminaries for the Euler Gamma Function

This module establishes the analytic and algebraic preliminaries for difference independence of
the Euler gamma function `Γ` over `ℂ`:

1. **Non-integer-difference tuples** (`nonIntDiffSet`): the set `ℋ ⊆ ℂⁿ` of tuples
   `(a₀, …, aₙ₋₁)` with `aᵢ - aⱼ ∉ ℤ` for all `i < j`, together with basic non-vanishing
   consequences `aᵢ - aⱼ + m ≠ 0` for `i ≠ j` and `m : ℕ`.
2. **Pole-free locus** (`poleFreeSet`): the open, connected domain `Ω(a) ⊆ ℂ` avoiding all
   non-positive integer shifts `-m - aᵢ`, its invariance under `s ↦ s + 1`, the functional
   equation `Γ((s + 1) + aᵢ) = (s + aᵢ) * Γ(s + aᵢ)` on `Ω(a)`, openness, infinitude, and
   path-connectedness (via avoiding a countable set of two-segment paths).
3. **Evaluation and analytic continuation** (`evalGamma`): evaluation of polynomials
   `P ∈ ℂ[X, Y₀, …, Yₙ₋₁]` along `(s, Γ(s + a₀), …, Γ(s + aₙ₋₁))`, continuity and holomorphy on
   `Ω(a)`, and the identity principle extending vanishing from any nonempty open subset `U ⊆ ℂ`
   (intersected with `Ω(a)`) to all of `Ω(a)`.

## Main declarations

* `nonIntDiffSet`, `mem_nonIntDiffSet_iff`, `sub_ne_int_of_ne`, `sub_add_nat_ne_zero_of_ne`:
  tuples with pairwise non-integer differences and shifted non-vanishing lemmas.
* `poleFreeSet`, `mem_poleFreeSet_iff`, `add_one_mem_poleFreeSet`,
  `gamma_add_one_of_mem_poleFreeSet`, `mem_poleFreeSet_of_re_gt`, `infinite_poleFreeSet`,
  `isOpen_poleFreeSet`, `isPreconnected_poleFreeSet`: topological and functional properties of
  the pole-free domain `Ω(a)`.
* `evalGamma`, `evalGamma_def`, `@[simp]` evaluation lemmas, `continuousAt_evalGamma`,
  `analyticOnNhd_evalGamma`, `eqOn_zero_poleFreeSet_of_isOpen`: polynomial evaluation along
  shifted `Γ` values and identity principle on `Ω(a)`.

## Source correspondence

* `arXiv:2303.02767` (`main.tex`), Section 1, eq. (4): definition of `ℋ` (`nonIntDiffSet`).
* `arXiv:2303.02767` (`main.tex`), Section 1, eq. (3), and Section 2: pole-free domain of
  `s ↦ P(s, Γ(s + a₀), …, Γ(s + aₙ₋₁))`, shift invariance under `s ↦ s + 1`, analytic
  continuation, and non-vanishing of `aⱼ - a₀ + m` for `j ≠ 0` and `m : ℕ`.
-/

public section

namespace Papers.arxiv_2303_02767

open scoped Topology

/-! ### Non-integer-difference tuples -/

/-- The set of `n`-tuples of complex numbers whose pairwise differences `a i - a j` for `i < j`
are never integers. -/
def nonIntDiffSet (n : ℕ) : Set (Fin n → ℂ) :=
  {a | ∀ i j : Fin n, i < j → ∀ m : ℤ, a i - a j ≠ (m : ℂ)}

/-- Membership characterization for `nonIntDiffSet`. -/
lemma mem_nonIntDiffSet_iff {n : ℕ} (a : Fin n → ℂ) :
    a ∈ nonIntDiffSet n ↔ ∀ i j : Fin n, i < j → ∀ m : ℤ, a i - a j ≠ (m : ℂ) :=
  Iff.rfl

/-- Distinct coordinates of a tuple in `nonIntDiffSet n` never differ by an integer. -/
lemma sub_ne_int_of_ne {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ nonIntDiffSet n)
    {i j : Fin n} (hij : i ≠ j) (m : ℤ) : a i - a j ≠ (m : ℂ) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ha i j h m
  · intro heq
    apply ha j i h (-m)
    rw [Int.cast_neg, ← heq, neg_sub]

/-- For a tuple in `nonIntDiffSet n` and distinct indices `i ≠ j`, `a i - a j + m ≠ 0` for all
natural numbers `m`. -/
lemma sub_add_nat_ne_zero_of_ne {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ nonIntDiffSet n)
    {i j : Fin n} (hij : i ≠ j) (m : ℕ) : a i - a j + (m : ℂ) ≠ 0 := by
  intro heq
  apply sub_ne_int_of_ne ha hij (-(m : ℤ))
  rw [Int.cast_neg, Int.cast_natCast]
  exact eq_neg_iff_add_eq_zero.mpr heq

/-! ### Pole-free locus -/

/-- The domain in `ℂ` on which `s ↦ Γ(s + a i)` has no non-positive integer poles for any
`i : Fin n`. -/
def poleFreeSet {n : ℕ} (a : Fin n → ℂ) : Set ℂ :=
  {s | ∀ i : Fin n, ∀ m : ℕ, s + a i ≠ -(m : ℂ)}

/-- Membership characterization for `poleFreeSet`. -/
lemma mem_poleFreeSet_iff {n : ℕ} (a : Fin n → ℂ) (s : ℂ) :
    s ∈ poleFreeSet a ↔ ∀ i : Fin n, ∀ m : ℕ, s + a i ≠ -(m : ℂ) :=
  Iff.rfl

/-- The pole-free locus `poleFreeSet a` is invariant under unit forward translation `s ↦ s + 1`. -/
lemma add_one_mem_poleFreeSet {n : ℕ} {a : Fin n → ℂ} {s : ℂ} (hs : s ∈ poleFreeSet a) :
    s + 1 ∈ poleFreeSet a := by
  intro i m heq
  apply hs i (m + 1)
  have h1 : s + a i + 1 = -(m : ℂ) := by
    simpa [add_assoc, add_comm 1 (a i)] using heq
  rw [Nat.cast_add, Nat.cast_one, neg_add']
  exact eq_sub_iff_add_eq.mpr h1

/-- Functional equation for shifted `Γ` on `poleFreeSet a`. -/
lemma gamma_add_one_of_mem_poleFreeSet {n : ℕ} {a : Fin n → ℂ} {s : ℂ}
    (hs : s ∈ poleFreeSet a) (i : Fin n) :
    Complex.Gamma ((s + 1) + a i) = (s + a i) * Complex.Gamma (s + a i) := by
  have hne : s + a i ≠ 0 := by simpa using hs i 0
  rw [show (s + 1) + a i = (s + a i) + 1 by ring, Complex.Gamma_add_one _ hne]

/-- Any complex number whose real part strictly exceeds `-(a i).re` for every `i` lies in
`poleFreeSet a`. -/
lemma mem_poleFreeSet_of_re_gt {n : ℕ} (a : Fin n → ℂ) {s : ℂ}
    (hs : ∀ i : Fin n, -(a i).re < s.re) : s ∈ poleFreeSet a := by
  intro i m heq
  have hre : (s + a i).re = (-(m : ℂ)).re := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hre
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [hs i]

/-- The pole-free locus `poleFreeSet a` is infinite for every tuple `a`. -/
lemma infinite_poleFreeSet {n : ℕ} (a : Fin n → ℂ) : (poleFreeSet a).Infinite := by
  let f : ℕ → ℂ := fun k => (((∑ i : Fin n, ‖a i‖) + (k : ℝ) + 1 : ℝ) : ℂ)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hre : (∑ i : Fin n, ‖a i‖) + (k₁ : ℝ) + 1 = (∑ i : Fin n, ‖a i‖) + (k₂ : ℝ) + 1 :=
      Complex.ofReal_inj.mp h
    exact Nat.cast_injective (add_left_cancel (add_right_cancel hre))
  have hf_mem : ∀ k : ℕ, f k ∈ poleFreeSet a := by
    intro k
    refine mem_poleFreeSet_of_re_gt a fun i => ?_
    have h1 : -(a i).re ≤ ‖a i‖ := (neg_le_abs (a i).re).trans (Complex.abs_re_le_norm (a i))
    have h2 : ‖a i‖ ≤ ∑ j : Fin n, ‖a j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [f, Complex.ofReal_re]
    linarith
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

private lemma isOpen_negNatCompl : IsOpen {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro z hz
  by_cases h : ∃ m : ℕ, dist z (-(m : ℂ)) < 1 / 2
  · obtain ⟨m, hm⟩ := h
    refine ⟨min (1 / 2) (dist z (-(m : ℂ))), lt_min (by norm_num) (dist_pos.mpr (hz m)), ?_⟩
    intro w hw m' hw'
    rw [Metric.mem_ball, lt_min_iff, dist_comm w z] at hw
    rcases eq_or_ne m' m with rfl | hm'
    · rw [← hw'] at hw
      exact hw.2.false
    · have hne : (m : ℤ) - (m' : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℝ) ≤ |((m : ℤ) - (m' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hdist : (1 : ℝ) ≤ dist (-(m : ℂ)) (-(m' : ℂ)) := by
        rw [Complex.dist_eq, show -(m : ℂ) - -(m' : ℂ) = (((m' : ℤ) - (m : ℤ) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, ← abs_neg]
        simpa [neg_sub] using h1
      have hw1 : dist z (-(m' : ℂ)) < 1 / 2 := hw' ▸ hw.1
      have htri : dist (-(m : ℂ)) (-(m' : ℂ)) ≤ dist z (-(m : ℂ)) + dist z (-(m' : ℂ)) := by
        simpa only [dist_comm z (-(m : ℂ))] using dist_triangle (-(m : ℂ)) z (-(m' : ℂ))
      linarith
  · refine ⟨1 / 2, by norm_num, fun w hw m' hw' => h ⟨m', ?_⟩⟩
    rw [Metric.mem_ball, dist_comm, hw'] at hw
    exact hw

/-- The pole-free locus `poleFreeSet a` is an open subset of `ℂ`. -/
lemma isOpen_poleFreeSet {n : ℕ} (a : Fin n → ℂ) : IsOpen (poleFreeSet a) := by
  have heq : poleFreeSet a =
      ⋂ i : Fin n, (fun s : ℂ => s + a i) ⁻¹' {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := by
    ext s
    simp [poleFreeSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_negNatCompl.preimage (by fun_prop)

private lemma countable_compl_poleFreeSet {n : ℕ} (a : Fin n → ℂ) :
    (poleFreeSet a)ᶜ.Countable := by
  have heq : (poleFreeSet a)ᶜ = ⋃ i : Fin n, Set.range (fun m : ℕ => -(m : ℂ) - a i) := by
    ext s
    simp only [Set.mem_compl_iff, mem_poleFreeSet_iff, not_forall, not_not, Set.mem_iUnion,
      Set.mem_range]
    exact exists_congr fun i => exists_congr fun m =>
      ((sub_eq_iff_eq_add (a := -(m : ℂ)) (b := a i) (c := s)).trans eq_comm).symm
  rw [heq]
  exact Set.countable_iUnion fun i => Set.countable_range _

private lemma exists_notMem_of_countable {s : Set ℝ} (hs : s.Countable) : ∃ r : ℝ, r ∉ s := by
  by_contra! h
  exact Set.not_countable_univ (hs.mono fun r _ => h r)

private noncomputable def segMid (s₁ s₂ : ℂ) (r : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (s₁ + s₂) + (r : ℂ) * Complex.I * (s₂ - s₁)

private lemma eq_of_mem_segment_left {s₁ s₂ p : ℂ} {r : ℝ} (hne : s₁ ≠ s₂)
    (hp : p ∈ segment ℝ s₁ (segMid s₁ s₂ r)) (hps : p ≠ s₁) :
    r = ((p - s₁) / (s₂ - s₁)).im / (2 * ((p - s₁) / (s₂ - s₁)).re) := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have ht : t ≠ 0 := by
    rintro rfl
    exact hps (by simp)
  have h21 : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiv : (s₁ + t • (segMid s₁ s₂ r - s₁) - s₁) / (s₂ - s₁) =
      ((t / 2 : ℝ) : ℂ) + ((t * r : ℝ) : ℂ) * Complex.I := by
    rw [add_sub_cancel_left, Complex.real_smul]
    have hmid : segMid s₁ s₂ r - s₁ = ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) * (s₂ - s₁) := by
      simp only [segMid]
      ring
    rw [hmid, ← mul_assoc, mul_div_cancel_right₀ _ h21]
    push_cast
    ring
  rw [hdiv]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    Complex.add_re, Complex.mul_re, sub_zero]
  field_simp

private lemma eq_of_mem_segment_right {s₁ s₂ p : ℂ} {r : ℝ} (hne : s₁ ≠ s₂)
    (hp : p ∈ segment ℝ (segMid s₁ s₂ r) s₂) (hps : p ≠ s₂) :
    r = -(((p - s₂) / (s₁ - s₂)).im / (2 * ((p - s₂) / (s₁ - s₂)).re)) := by
  rw [segment_symm, segment_eq_image'] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have ht : t ≠ 0 := by
    rintro rfl
    exact hps (by simp)
  have h12 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiv : (s₂ + t • (segMid s₁ s₂ r - s₂) - s₂) / (s₁ - s₂) =
      ((t / 2 : ℝ) : ℂ) + ((-(t * r) : ℝ) : ℂ) * Complex.I := by
    rw [add_sub_cancel_left, Complex.real_smul]
    have hmid : segMid s₁ s₂ r - s₂ = ((1 / 2 : ℂ) - (r : ℂ) * Complex.I) * (s₁ - s₂) := by
      simp only [segMid]
      ring
    rw [hmid, ← mul_assoc, mul_div_cancel_right₀ _ h12]
    push_cast
    ring
  rw [hdiv]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    Complex.add_re, Complex.mul_re, sub_zero]
  field_simp

/-- The pole-free locus `poleFreeSet a` is preconnected. -/
lemma isPreconnected_poleFreeSet {n : ℕ} (a : Fin n → ℂ) : IsPreconnected (poleFreeSet a) := by
  have hpath : IsPathConnected (poleFreeSet a) := by
    obtain ⟨s₀, hs₀⟩ := (infinite_poleFreeSet a).nonempty
    refine ⟨s₀, hs₀, fun {s₂} hs₂ => ?_⟩
    rcases eq_or_ne s₀ s₂ with rfl | hne
    · exact JoinedIn.refl hs₀
    · let bad₁ : ℂ → ℝ := fun p =>
        ((p - s₀) / (s₂ - s₀)).im / (2 * ((p - s₀) / (s₂ - s₀)).re)
      let bad₂ : ℂ → ℝ := fun p =>
        -(((p - s₂) / (s₀ - s₂)).im / (2 * ((p - s₂) / (s₀ - s₂)).re))
      have hcnt : ((bad₁ '' (poleFreeSet a)ᶜ) ∪ (bad₂ '' (poleFreeSet a)ᶜ)).Countable :=
        ((countable_compl_poleFreeSet a).image bad₁).union
          ((countable_compl_poleFreeSet a).image bad₂)
      obtain ⟨r, hr⟩ := exists_notMem_of_countable hcnt
      have hseg₁ : segment ℝ s₀ (segMid s₀ s₂ r) ⊆ poleFreeSet a := by
        intro p hp
        by_contra hp_not
        have hps : p ≠ s₀ := fun h => hp_not (h ▸ hs₀)
        exact hr (Or.inl ⟨p, hp_not, (eq_of_mem_segment_left hne hp hps).symm⟩)
      have hseg₂ : segment ℝ (segMid s₀ s₂ r) s₂ ⊆ poleFreeSet a := by
        intro p hp
        by_contra hp_not
        have hps : p ≠ s₂ := fun h => hp_not (h ▸ hs₂)
        exact hr (Or.inr ⟨p, hp_not, (eq_of_mem_segment_right hne hp hps).symm⟩)
      exact (JoinedIn.of_segment_subset hseg₁).trans (JoinedIn.of_segment_subset hseg₂)
  exact hpath.isConnected.isPreconnected

/-! ### Evaluation along `Γ`, holomorphy, and identity principle -/

/-- Evaluation of a polynomial `P ∈ ℂ[X, Y₀, …, Yₙ₋₁]` at `(s, Γ(s + a₀), …, Γ(s + aₙ₋₁))`. -/
noncomputable def evalGamma {n : ℕ} (a : Fin n → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (s : ℂ) : ℂ :=
  MvPolynomial.eval (Fin.cons s (fun i => Complex.Gamma (s + a i))) P

/-- Definitional unfolding lemma for `evalGamma`. -/
lemma evalGamma_def {n : ℕ} (a : Fin n → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ) (s : ℂ) :
    evalGamma a P s = MvPolynomial.eval (Fin.cons s (fun i => Complex.Gamma (s + a i))) P := by
  rfl

/-- Evaluating the zero polynomial along `Γ` yields `0`. -/
@[simp]
lemma evalGamma_zero {n : ℕ} (a : Fin n → ℂ) (s : ℂ) :
    evalGamma a 0 s = 0 := by
  simp [evalGamma]

/-- Evaluating the constant polynomial `1` along `Γ` yields `1`. -/
@[simp]
lemma evalGamma_one {n : ℕ} (a : Fin n → ℂ) (s : ℂ) :
    evalGamma a 1 s = 1 := by
  simp [evalGamma]

/-- Evaluating a sum of polynomials along `Γ` distributes over addition. -/
@[simp]
lemma evalGamma_add {n : ℕ} (a : Fin n → ℂ) (P Q : MvPolynomial (Fin (n + 1)) ℂ) (s : ℂ) :
    evalGamma a (P + Q) s = evalGamma a P s + evalGamma a Q s := by
  simp [evalGamma]

/-- Evaluating a difference of polynomials along `Γ` distributes over subtraction. -/
@[simp]
lemma evalGamma_sub {n : ℕ} (a : Fin n → ℂ) (P Q : MvPolynomial (Fin (n + 1)) ℂ) (s : ℂ) :
    evalGamma a (P - Q) s = evalGamma a P s - evalGamma a Q s := by
  simp [evalGamma]

/-- Evaluating a product of polynomials along `Γ` distributes over multiplication. -/
@[simp]
lemma evalGamma_mul {n : ℕ} (a : Fin n → ℂ) (P Q : MvPolynomial (Fin (n + 1)) ℂ) (s : ℂ) :
    evalGamma a (P * Q) s = evalGamma a P s * evalGamma a Q s := by
  simp [evalGamma]

/-- Evaluating a constant polynomial along `Γ` yields that constant. -/
@[simp]
lemma evalGamma_C {n : ℕ} (a : Fin n → ℂ) (c s : ℂ) :
    evalGamma a (MvPolynomial.C c) s = c := by
  simp [evalGamma]

/-- Evaluating the zeroth variable `X 0` along `Γ` yields `s`. -/
@[simp]
lemma evalGamma_X_zero {n : ℕ} (a : Fin n → ℂ) (s : ℂ) :
    evalGamma a (MvPolynomial.X 0) s = s := by
  simp [evalGamma]

/-- Evaluating the shifted variable `X i.succ` along `Γ` yields `Γ(s + a i)`. -/
@[simp]
lemma evalGamma_X_succ {n : ℕ} (a : Fin n → ℂ) (i : Fin n) (s : ℂ) :
    evalGamma a (MvPolynomial.X i.succ) s = Complex.Gamma (s + a i) := by
  simp [evalGamma]

private lemma differentiableAt_evalGamma {n : ℕ} (a : Fin n → ℂ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) {s : ℂ} (hs : s ∈ poleFreeSet a) :
    DifferentiableAt ℂ (evalGamma a P) s := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have heq : evalGamma a (MvPolynomial.C c) = fun _ => c := funext (evalGamma_C a c)
    rw [heq]
    exact differentiableAt_const c
  | add P Q hP hQ =>
    have heq : evalGamma a (P + Q) = evalGamma a P + evalGamma a Q := funext (evalGamma_add a P Q)
    rw [heq]
    exact hP.add hQ
  | mul_X P k hP =>
    have heq : evalGamma a (P * MvPolynomial.X k) =
        evalGamma a P * evalGamma a (MvPolynomial.X k) :=
      funext (evalGamma_mul a P (MvPolynomial.X k))
    rw [heq]
    refine hP.mul ?_
    cases k using Fin.cases with
    | zero =>
      have heq0 : evalGamma a (MvPolynomial.X 0) = id := funext (evalGamma_X_zero a)
      rw [heq0]
      exact differentiableAt_id
    | succ i =>
      have heqi : evalGamma a (MvPolynomial.X i.succ) = Complex.Gamma ∘ fun x => x + a i :=
        funext (evalGamma_X_succ a i)
      rw [heqi]
      exact (Complex.differentiableAt_Gamma (s + a i) (hs i)).comp s
        (differentiableAt_id.add (differentiableAt_const (a i)))

/-- For any `s ∈ poleFreeSet a`, `evalGamma a P` is continuous at `s`. -/
lemma continuousAt_evalGamma {n : ℕ} (a : Fin n → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    {s : ℂ} (hs : s ∈ poleFreeSet a) : ContinuousAt (evalGamma a P) s :=
  (differentiableAt_evalGamma a P hs).continuousAt

/-- For any tuple `a` and polynomial `P`, `evalGamma a P` is analytic on `poleFreeSet a`. -/
lemma analyticOnNhd_evalGamma {n : ℕ} (a : Fin n → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ) :
    AnalyticOnNhd ℂ (evalGamma a P) (poleFreeSet a) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_evalGamma a P hs).differentiableWithinAt)
    (isOpen_poleFreeSet a)

private lemma exists_mem_inter_poleFreeSet_of_isOpen {n : ℕ} (a : Fin n → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s₀ ∈ U, s₀ ∈ poleFreeSet a := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let f : ℝ → ℂ := fun t => z₀ + ((r * (1 + Real.exp t)⁻¹ : ℝ) : ℂ)
  have hf_mem : ∀ t : ℝ, f t ∈ U := by
    intro t
    apply hball
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs]
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hinv_pos : 0 < (1 + Real.exp t)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : (1 + Real.exp t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [abs_of_pos (mul_pos hr hinv_pos)]
    nlinarith
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have h1 : r * (1 + Real.exp t₁)⁻¹ = r * (1 + Real.exp t₂)⁻¹ :=
      Complex.ofReal_inj.mp (add_left_cancel h)
    have h2 : (1 + Real.exp t₁)⁻¹ = (1 + Real.exp t₂)⁻¹ := mul_left_cancel₀ hr.ne' h1
    exact Real.exp_injective (add_left_cancel (inv_inj.mp h2))
  have hcnt : (f ⁻¹' (poleFreeSet a)ᶜ).Countable :=
    (countable_compl_poleFreeSet a).preimage hf_inj
  obtain ⟨t, ht⟩ := exists_notMem_of_countable hcnt
  exact ⟨f t, hf_mem t, by simpa using ht⟩

/-- Identity principle on `poleFreeSet a`: if `evalGamma a P` vanishes on `U ∩ poleFreeSet a` for
some nonempty open set `U ⊆ ℂ`, then `evalGamma a P` vanishes identically on `poleFreeSet a`. -/
theorem eqOn_zero_poleFreeSet_of_isOpen {n : ℕ} (a : Fin n → ℂ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hvan : ∀ s ∈ U, s ∈ poleFreeSet a → evalGamma a P s = 0) :
    ∀ s ∈ poleFreeSet a, evalGamma a P s = 0 := by
  obtain ⟨s₀, hs₀U, hs₀P⟩ := exists_mem_inter_poleFreeSet_of_isOpen a hU hne
  have hev : ∀ᶠ s in 𝓝 s₀, evalGamma a P s = 0 := by
    filter_upwards [Filter.inter_mem (hU.mem_nhds hs₀U)
      ((isOpen_poleFreeSet a).mem_nhds hs₀P)] with s hs
    exact hvan s hs.1 hs.2
  exact (analyticOnNhd_evalGamma a P).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_poleFreeSet a) hs₀P hev

end Papers.arxiv_2303_02767

end
