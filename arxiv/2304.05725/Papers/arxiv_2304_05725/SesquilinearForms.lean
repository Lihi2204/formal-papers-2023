module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05725.Defs

/-!
# Sesquilinear Forms, Order Structure, and Foundational Predicates

This module formalizes the sesquilinear form definitions from Sections 2–6 and proves the order
structure results of Section 3 (`Sect_Order`) of Bellomonte and Trapani (`arXiv:2304.05725`):
- Positive invariant sesquilinear forms `𝒬_{A₀}(A)`, `ℐ_{A₀}(A)`, `𝒫_{A₀}^τ(A)` (Definition 2.3),
  null spaces `N_φ`, conjugate symmetry, Cauchy-Schwarz inequality, and `formSeminorm`;
- Shifted forms `φ^x`, balanced and sufficient families `ℳ ⊂ ℐ_{A₀}(A)` (Definition 3.1);
- Remark 3.2 (`lemma: vpx`): for a locally convex quasi \*-algebra `(A[τ], A₀)`,
  (a) `𝒫_{A₀}^τ(A) ⊂ ℐ_{A₀}(A)` and (b) `𝒫_{A₀}^τ(A)` is balanced;
- Proposition 3.3 (`prop_2.4`): equivalence of
  (i) `∀ φ ∈ ℳ, ∀ x ∈ A₀, φ(a x, x) = 0`,
  (ii) `∀ φ ∈ ℳ, ∀ x, y ∈ A₀, φ(a x, y) = 0`,
  (iii) `∀ φ ∈ ℳ, ∀ x ∈ A₀, φ(a x, a x) = 0`,
  and (iv) `∀ φ ∈ ℳ, φ(a, a) = 0` when `(A, A₀)` is unital and `ℳ` is balanced;
- Remark 2.6 (`main.tex:440-441`): uniqueness of the weak product `c = a ◇ b` when `ℳ` is
  sufficient;
- Definition 3.4 & Lemma 3.5 (`main.tex:482-496`): `ℳ`-positive elements `𝒦_ℳ` are symmetric
  (`a = a*`) when `ℳ` is sufficient;
- `qm`-admissible wedge properties of `𝒦_ℳ` (`main.tex:510-514`);
- Proposition 3.6 (`prop: 4.4.3`, `main.tex:518-527`): for unital `(A, A₀)` and balanced `ℳ`,
  `ℳ` is sufficient if and only if `𝒦_ℳ ∩ (-𝒦_ℳ) = {0}`.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder InnerProductSpace

universe u v

/-- A sesquilinear form on `A × A` (`main.tex:357`), linear in the first argument and
conjugate-linear in the second argument. -/
abbrev SesquilinearForm (A : Type u) [AddCommGroup A] [Module ℂ A] :=
  A →ₗ[ℂ] A →ₛₗ[starRingEnd ℂ] ℂ

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

omit [StarAddMonoid A] [StarModule ℂ A] in
theorem sesquilinear_smul_right (φ : SesquilinearForm A) (a : A) (c : ℂ) (b : A) :
    φ a (c • b) = (starRingEnd ℂ) c * φ a b := by
  rw [(φ a).map_smulₛₗ c b, smul_eq_mul]

/-- The set `𝒬_{A₀}(A)` (`main.tex:357-361`) of sesquilinear forms `φ` on `A × A` such that:
(i) `φ` is positive: `φ(a, a) ≥ 0` for all `a ∈ A`;
(ii) `φ(a x, y) = φ(x, a* y)` for all `a ∈ A` and `x, y ∈ A₀`. -/
@[expose]
def QA [QuasiStarAlgebra A A₀] : Set (SesquilinearForm A) :=
  {φ : SesquilinearForm A |
    (∀ a : A, 0 ≤ φ a a) ∧
    (∀ (a : A) (x y : A₀), φ (qrmul a x) (y : A) = φ (x : A) (qrmul (star a) y))}

theorem mem_QA_iff [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A} :
    φ ∈ QA (A₀ := A₀) ↔
      (∀ a : A, 0 ≤ φ a a) ∧
      (∀ (a : A) (x y : A₀), φ (qrmul a x) (y : A) = φ (x : A) (qrmul (star a) y)) :=
  Iff.rfl

/-- For `φ ∈ 𝒬_{A₀}(A)`, `(φ a a).im = 0`. -/
theorem QA_apply_self_im [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    (φ a a).im = 0 :=
  (Complex.nonneg_iff.mp (hφ.1 a)).2.symm

/-- For `φ ∈ 𝒬_{A₀}(A)`, `0 ≤ (φ a a).re`. -/
theorem QA_apply_self_re_nonneg [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    0 ≤ (φ a a).re :=
  (Complex.nonneg_iff.mp (hφ.1 a)).1

/-- For `φ ∈ 𝒬_{A₀}(A)`, `φ a a = ((φ a a).re : ℂ)`. -/
theorem QA_apply_self_eq_re [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    φ a a = ((φ a a).re : ℂ) := by
  apply Complex.ext
  · rfl
  · exact QA_apply_self_im hφ a

/-- Conjugate symmetry `φ(b, a) = star (φ(a, b))` for any positive sesquilinear form `φ ∈ 𝒬_{A₀}(A)`
via complex polarization. -/
theorem QA_conj_symm [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a b : A) :
    φ b a = star (φ a b) := by
  have h1 : (φ (a + b) (a + b)).im = 0 := QA_apply_self_im hφ (a + b)
  have h2 : (φ (a + Complex.I • b) (a + Complex.I • b)).im = 0 :=
    QA_apply_self_im hφ (a + Complex.I • b)
  have hexp1 : φ (a + b) (a + b) = φ a a + φ a b + φ b a + φ b b := by
    simp [add_assoc]
  have hexp2 : φ (a + Complex.I • b) (a + Complex.I • b) =
      φ a a - Complex.I * φ a b + Complex.I * φ b a + φ b b := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      sesquilinear_smul_right, smul_eq_mul, Complex.conj_I, neg_mul]
    have hI : Complex.I * -(Complex.I * φ b b) = φ b b := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    rw [hI]
    ring
  rw [hexp1] at h1
  rw [hexp2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    QA_apply_self_im hφ a, QA_apply_self_im hφ b] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

/-- Norm of `φ(b, a)` equals norm of `φ(a, b)` for `φ ∈ 𝒬_{A₀}(A)`. -/
theorem QA_norm_comm [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a b : A) :
    ‖φ b a‖ = ‖φ a b‖ := by
  rw [QA_conj_symm hφ a b, norm_star]

/-- Cauchy-Schwarz inequality `‖φ(a, b)‖² ≤ (φ a a).re * (φ b b).re` for `φ ∈ 𝒬_{A₀}(A)`. -/
theorem QA_cauchy_schwarz_sq [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a b : A) :
    ‖φ a b‖ ^ 2 ≤ (φ a a).re * (φ b b).re := by
  have hstar_mul : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hmul_star : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.mul_conj', Complex.ofReal_pow]
  by_cases hbb : (φ b b).re = 0
  · by_cases hab : φ a b = 0
    · simp [hab, hbb]
    · exfalso
      let t : ℝ := -((φ a a).re + 1) / ‖φ a b‖
      let c : ℂ := (t : ℂ) * (φ a b / (‖φ a b‖ : ℂ))
      have hnorm : ‖φ a b‖ ≠ 0 := norm_ne_zero_iff.mpr hab
      have hstar_c : (starRingEnd ℂ) c * φ a b = ((t * ‖φ a b‖ : ℝ) : ℂ) := by
        dsimp [c]
        rw [map_mul, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal, mul_assoc]
        have hmul : (starRingEnd ℂ) (φ a b) / (‖φ a b‖ : ℂ) * φ a b = (‖φ a b‖ : ℂ) := by
          rw [div_mul_eq_mul_div, hstar_mul, Complex.ofReal_pow, sq]
          exact mul_div_cancel_left₀ (‖φ a b‖ : ℂ) (by exact_mod_cast hnorm)
        rw [hmul, Complex.ofReal_mul]
      have hpos : 0 ≤ (φ (a + c • b) (a + c • b)).re := QA_apply_self_re_nonneg hφ (a + c • b)
      have hbb_zero : φ b b = 0 := by
        rw [QA_apply_self_eq_re hφ b, hbb, Complex.ofReal_zero]
      have hexp : φ (a + c • b) (a + c • b) =
          φ a a + (starRingEnd ℂ) c * φ a b + c * (starRingEnd ℂ) (φ a b) := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          sesquilinear_smul_right, smul_eq_mul, hbb_zero, mul_zero, add_zero]
        rw [QA_conj_symm hφ a b, Complex.star_def]
        ring
      have hstar_c2 : c * (starRingEnd ℂ) (φ a b) = ((t * ‖φ a b‖ : ℝ) : ℂ) := by
        have := congrArg (starRingEnd ℂ) hstar_c
        simpa [Complex.conj_ofReal, mul_comm] using this
      rw [hexp, hstar_c, hstar_c2] at hpos
      simp only [Complex.add_re, Complex.ofReal_re] at hpos
      have ht : t * ‖φ a b‖ = -((φ a a).re + 1) := div_mul_cancel₀ _ hnorm
      have haa : 0 ≤ (φ a a).re := QA_apply_self_re_nonneg hφ a
      rw [ht] at hpos
      linarith
  · have hbb_pos : 0 < (φ b b).re :=
      lt_of_le_of_ne (QA_apply_self_re_nonneg hφ b) (Ne.symm hbb)
    let c : ℂ := -(φ a b) / ((φ b b).re : ℂ)
    have hpos : 0 ≤ (φ (a + c • b) (a + c • b)).re := QA_apply_self_re_nonneg hφ (a + c • b)
    have hbb_eq : φ b b = ((φ b b).re : ℂ) := QA_apply_self_eq_re hφ b
    have hexp : φ (a + c • b) (a + c • b) =
        φ a a - ((‖φ a b‖ ^ 2 / (φ b b).re : ℝ) : ℂ) := by
      have hc : (starRingEnd ℂ) c = -(starRingEnd ℂ) (φ a b) / ((φ b b).re : ℂ) := by
        dsimp [c]
        rw [map_div₀, map_neg, Complex.conj_ofReal]
      have h1 : (starRingEnd ℂ) c * φ a b = -((‖φ a b‖ ^ 2 : ℝ) : ℂ) / ((φ b b).re : ℂ) := by
        rw [hc, div_mul_eq_mul_div, neg_mul, hstar_mul]
      have h2 : c * φ b a = -((‖φ a b‖ ^ 2 : ℝ) : ℂ) / ((φ b b).re : ℂ) := by
        rw [QA_conj_symm hφ a b, Complex.star_def]
        dsimp [c]
        rw [div_mul_eq_mul_div, neg_mul, hmul_star]
      have h3 : c * ((starRingEnd ℂ) c * φ b b) =
          ((‖φ a b‖ ^ 2 : ℝ) : ℂ) / ((φ b b).re : ℂ) := by
        rw [hbb_eq, hc]
        dsimp [c]
        have hne : ((φ b b).re : ℂ) ≠ 0 := by exact_mod_cast hbb
        calc
          -φ a b / ((φ b b).re : ℂ) *
              (-(starRingEnd ℂ) (φ a b) / ((φ b b).re : ℂ) * ((φ b b).re : ℂ))
              = -φ a b / ((φ b b).re : ℂ) * (-(starRingEnd ℂ) (φ a b)) := by
                rw [div_mul_cancel₀ _ hne]
          _ = (φ a b * (starRingEnd ℂ) (φ a b)) / ((φ b b).re : ℂ) := by ring
          _ = ((‖φ a b‖ ^ 2 : ℝ) : ℂ) / ((φ b b).re : ℂ) := by rw [hmul_star]
      calc
        φ (a + c • b) (a + c • b)
            = φ a a + (starRingEnd ℂ) c * φ a b + c * φ b a +
                c * ((starRingEnd ℂ) c * φ b b) := by
              simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                sesquilinear_smul_right, smul_eq_mul]
              ring
        _ = φ a a - ((‖φ a b‖ ^ 2 : ℝ) : ℂ) / ((φ b b).re : ℂ) := by
              rw [h1, h2, h3]
              ring
        _ = φ a a - ((‖φ a b‖ ^ 2 / (φ b b).re : ℝ) : ℂ) := by
              push_cast
              rfl
    rw [hexp, Complex.sub_re, Complex.ofReal_re] at hpos
    have hle : ‖φ a b‖ ^ 2 / (φ b b).re ≤ (φ a a).re := by linarith
    exact (div_le_iff₀ hbb_pos).mp hle

/-- Cauchy-Schwarz inequality `‖φ(a, b)‖ ≤ √(φ(a, a)) √(φ(b, b))` for `φ ∈ 𝒬_{A₀}(A)`. -/
theorem QA_cauchy_schwarz [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a b : A) :
    ‖φ a b‖ ≤ Real.sqrt (φ a a).re * Real.sqrt (φ b b).re := by
  rw [← Real.sqrt_mul (QA_apply_self_re_nonneg hφ a)]
  simpa [Real.sqrt_sq (norm_nonneg (φ a b))] using
    Real.sqrt_le_sqrt (QA_cauchy_schwarz_sq hφ a b)

/-- The seminorm `a ↦ φ(a, a)^{1/2}` associated to `φ ∈ 𝒬_{A₀}(A)`. -/
noncomputable def formSeminorm [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) : Seminorm ℂ A where
  toFun a := Real.sqrt (φ a a).re
  map_zero' := by simp
  add_le' a b := by
    have hnonneg : 0 ≤ Real.sqrt (φ a a).re + Real.sqrt (φ b b).re :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have hexp : (φ (a + b) (a + b)).re =
        (φ a a).re + 2 * (φ a b).re + (φ b b).re := by
      have h : φ (a + b) (a + b) = φ a a + (φ a b + star (φ a b)) + φ b b := by
        simp [QA_conj_symm hφ a b, add_assoc]
      rw [h]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hre : (φ a b).re ≤ ‖φ a b‖ := Complex.re_le_norm (φ a b)
    have hcs : (φ a b).re ≤ Real.sqrt (φ a a).re * Real.sqrt (φ b b).re :=
      hre.trans (QA_cauchy_schwarz hφ a b)
    have hsq_a : Real.sqrt (φ a a).re ^ 2 = (φ a a).re :=
      Real.sq_sqrt (QA_apply_self_re_nonneg hφ a)
    have hsq_b : Real.sqrt (φ b b).re ^ 2 = (φ b b).re :=
      Real.sq_sqrt (QA_apply_self_re_nonneg hφ b)
    linarith
  neg' a := by simp
  smul' c a := by
    have h : (φ (c • a) (c • a)).re = ‖c‖ ^ 2 * (φ a a).re := by
      have h1 : φ (c • a) (c • a) = ((‖c‖ ^ 2 : ℝ) : ℂ) * φ a a := by
        simp only [map_smul, LinearMap.smul_apply, sesquilinear_smul_right, smul_eq_mul,
          ← mul_assoc]
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

@[simp]
theorem formSeminorm_apply [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    formSeminorm φ hφ a = Real.sqrt (φ a a).re := by rfl

/-- The null subspace `N_φ = {a ∈ A : φ(a, a) = 0} = {a ∈ A : ∀ b ∈ A, φ(a, b) = 0}`
(`main.tex:365-369`) for `φ ∈ 𝒬_{A₀}(A)`. -/
def nullSpace (φ : SesquilinearForm A) : Submodule ℂ A where
  carrier := {a : A | ∀ b : A, φ a b = 0}
  add_mem' {_ _} h₁ h₂ b := by simp [h₁ b, h₂ b]
  zero_mem' b := by simp
  smul_mem' c {_} ha b := by simp [ha b]

omit [StarAddMonoid A] [StarModule ℂ A] in
@[simp]
theorem mem_nullSpace_forall_iff (φ : SesquilinearForm A) (a : A) :
    a ∈ nullSpace φ ↔ ∀ b : A, φ a b = 0 := by rfl

/-- Equivalence of the two descriptions of `N_φ` (`main.tex:365-368`):
`a ∈ N_φ ↔ φ(a, a) = 0 ↔ ∀ b ∈ A, φ(a, b) = 0`. -/
theorem mem_nullSpace_iff [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    a ∈ nullSpace φ ↔ φ a a = 0 := by
  constructor
  · intro h
    exact h a
  · intro ha b
    have hre : (φ a a).re = 0 := by simp [ha]
    have hcs := QA_cauchy_schwarz hφ a b
    rw [hre, Real.sqrt_zero, zero_mul, norm_le_zero_iff] at hcs
    exact hcs

/-- Definition 2.3 (`main.tex:387-388`): The set `ℐ_{A₀}(A)` of *invariant positive sesquilinear
forms* (ips-forms) `φ ∈ 𝒬_{A₀}(A)` for which `λ_φ(A₀)` is dense in `H_φ` (equivalently, for every
`a ∈ A` and `ε > 0`, there exists `x ∈ A₀` such that `φ(a - x, a - x)^{1/2} < ε`). -/
@[expose]
def IA [QuasiStarAlgebra A A₀] : Set (SesquilinearForm A) :=
  {φ : SesquilinearForm A |
    φ ∈ QA (A₀ := A₀) ∧
    ∀ (a : A) {ε : ℝ}, 0 < ε → ∃ x : A₀, Real.sqrt (φ (a - (x : A)) (a - (x : A))).re < ε}

theorem mem_IA_iff [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A} :
    φ ∈ IA (A₀ := A₀) ↔
      φ ∈ QA (A₀ := A₀) ∧
      ∀ (a : A) {ε : ℝ}, 0 < ε → ∃ x : A₀, Real.sqrt (φ (a - (x : A)) (a - (x : A))).re < ε :=
  Iff.rfl

theorem IA_subset_QA [QuasiStarAlgebra A A₀] :
    IA (A₀ := A₀) ⊆ QA (A₀ := A₀) :=
  fun _ h ↦ h.1

/-- Definition 2.3 (`main.tex:389-390`): The family `𝒫_{A₀}^τ(A)` of elements `φ ∈ 𝒬_{A₀}(A)`
that are jointly `τ`-continuous, i.e., there exists a `τ`-continuous seminorm `p` on `A` such that
`|φ(a, b)| ≤ p(a) p(b)` for all `a, b ∈ A`. -/
@[expose]
def PA [QuasiStarAlgebra A A₀] [TopologicalSpace A] : Set (SesquilinearForm A) :=
  {φ : SesquilinearForm A |
    φ ∈ QA (A₀ := A₀) ∧
    ∃ p : Seminorm ℂ A, Continuous p ∧ ∀ a b : A, ‖φ a b‖ ≤ p a * p b}

theorem mem_PA_iff [QuasiStarAlgebra A A₀] [TopologicalSpace A] {φ : SesquilinearForm A} :
    φ ∈ PA (A₀ := A₀) ↔
      φ ∈ QA (A₀ := A₀) ∧
      ∃ p : Seminorm ℂ A, Continuous p ∧ ∀ a b : A, ‖φ a b‖ ≤ p a * p b :=
  Iff.rfl

/-! ## Section 2 & 3: Shifted Forms, Balanced/Sufficient Families, Weak Multiplication, Order -/

/-- Shifted sesquilinear form `φ^x(a, b) := φ(a x, b x)` (`main.tex:452`) for `x ∈ A₀`. -/
def shiftForm [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A) (x : A₀) :
    SesquilinearForm A where
  toFun a :=
    { toFun := fun b ↦ φ (qrmul a x) (qrmul b x)
      map_add' := fun b₁ b₂ ↦ by simp
      map_smul' := fun c b ↦ by simp }
  map_add' a₁ a₂ := by ext b; simp
  map_smul' c a := by ext b; simp

@[simp]
theorem shiftForm_apply [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A) (x : A₀) (a b : A) :
    shiftForm φ x a b = φ (qrmul a x) (qrmul b x) := by rfl

/-- If `φ ∈ 𝒬_{A₀}(A)` and `x ∈ A₀`, then `φ^x ∈ 𝒬_{A₀}(A)`. -/
theorem shiftForm_mem_QA [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (x : A₀) :
    shiftForm φ x ∈ QA (A₀ := A₀) := by
  refine ⟨fun a ↦ hφ.1 (qrmul a x), fun a y z ↦ ?_⟩
  simp only [shiftForm_apply, ← qrmul_subMul, ← coe_subMul]
  exact hφ.2 a (subMul y x) (subMul z x)

/-- Definition 3.1 (`main.tex:449-452`): A subset `ℳ ⊆ ℐ_{A₀}(A)` is *balanced* if `φ ∈ ℳ`
implies `φ^x ∈ ℳ` for every `x ∈ A₀`. -/
@[expose]
def IsBalanced [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Prop :=
  M ⊆ IA (A₀ := A₀) ∧ ∀ φ ∈ M, ∀ x : A₀, shiftForm φ x ∈ M

theorem isBalanced_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} :
    IsBalanced (A₀ := A₀) M ↔ M ⊆ IA (A₀ := A₀) ∧ ∀ φ ∈ M, ∀ x : A₀, shiftForm φ x ∈ M :=
  Iff.rfl

/-- Definition 3.1 (`main.tex:453-455`): A subset `ℳ ⊆ ℐ_{A₀}(A)` is *sufficient* if it is
balanced and for every `a ∈ A \ {0}` there exists `φ ∈ ℳ` such that `φ(a, a) > 0`. -/
@[expose]
def IsSufficient [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Prop :=
  IsBalanced (A₀ := A₀) M ∧ ∀ a : A, a ≠ 0 → ∃ φ ∈ M, 0 < (φ a a).re

theorem isSufficient_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} :
    IsSufficient (A₀ := A₀) M ↔
      IsBalanced (A₀ := A₀) M ∧ ∀ a : A, a ≠ 0 → ∃ φ ∈ M, 0 < (φ a a).re :=
  Iff.rfl

/-- Equation (2.2) (`def-3.1.30`, `main.tex:430-434`): The weak multiplication `c = a ◇ b` with
respect to a family `ℳ ⊆ ℐ_{A₀}(A)` holds when `φ(b x, a* y) = φ(c x, y)` for all `x, y ∈ A₀`
and `φ ∈ ℳ`. -/
@[expose]
def IsWeakMul [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a b c : A) : Prop :=
  ∀ φ ∈ M, ∀ x y : A₀, φ (qrmul b x) (qrmul (star a) y) = φ (qrmul c x) (y : A)

theorem isWeakMul_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b c : A} :
    IsWeakMul (A₀ := A₀) M a b c ↔
      ∀ φ ∈ M, ∀ x y : A₀, φ (qrmul b x) (qrmul (star a) y) = φ (qrmul c x) (y : A) :=
  Iff.rfl

/-- Two elements `a, b ∈ A` have a well-defined weak product `a ◇ b` with respect to `ℳ` if
there exists `c ∈ A` satisfying `IsWeakMul M a b c`. -/
@[expose]
def WeakMulDefined [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a b : A) : Prop :=
  ∃ c : A, IsWeakMul (A₀ := A₀) M a b c

theorem weakMulDefined_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b : A} :
    WeakMulDefined (A₀ := A₀) M a b ↔ ∃ c : A, IsWeakMul (A₀ := A₀) M a b c :=
  Iff.rfl

/-- Definition 3.4 (`main.tex:482-486`): The wedge `𝒦_ℳ` of `ℳ`-positive elements `a ∈ A` such
that `φ(a x, x) ≥ 0` for all `φ ∈ ℳ` and `x ∈ A₀`. -/
@[expose]
def KI [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Set A :=
  {a : A | ∀ φ ∈ M, ∀ x : A₀, 0 ≤ φ (qrmul a x) (x : A)}

theorem mem_KI_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    a ∈ KI (A₀ := A₀) M ↔ ∀ φ ∈ M, ∀ x : A₀, 0 ≤ φ (qrmul a x) (x : A) :=
  Iff.rfl

/-- Definition 3.4 (`main.tex:487`): The wedge `𝒦_ℐ` of `ℐ_{A₀}(A)`-positive elements. -/
@[expose]
def KII [QuasiStarAlgebra A A₀] : Set A :=
  KI (A₀ := A₀) (IA (A₀ := A₀))

theorem mem_KII_iff [QuasiStarAlgebra A A₀] {a : A} :
    a ∈ KII (A₀ := A₀) ↔ a ∈ KI (A₀ := A₀) (IA (A₀ := A₀)) :=
  Iff.rfl

/-- The real subspace `A_h = {a ∈ A : a = a*}` of symmetric elements (`main.tex:512`). -/
@[expose]
def symmetricElements (A : Type u) [Star A] : Set A :=
  {a : A | a = star a}

omit [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A] in
@[simp]
theorem mem_symmetricElements_iff [Star A] {a : A} :
    a ∈ symmetricElements A ↔ a = star a :=
  Iff.rfl

/-- The order `a ≤_ℳ b ⇔ b - a ∈ 𝒦_ℳ` (`main.tex:513`). -/
@[expose]
def leM [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a b : A) : Prop :=
  b - a ∈ KI (A₀ := A₀) M

theorem leM_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b : A} :
    leM (A₀ := A₀) M a b ↔ b - a ∈ KI (A₀ := A₀) M :=
  Iff.rfl

/-! ## Section 4: `ℳ`-Bounded and `𝒦_ℳ`-Bounded Elements -/

/-- Definition 4.1 (`defn_mbounded`, `main.tex:533-535`): An element `a ∈ A` is `ℳ`-bounded if
there exists `γ_a > 0` such that `|φ(a x, y)| ≤ γ_a φ(x, x)^{1/2} φ(y, y)^{1/2}` for all
`φ ∈ ℳ` and `x, y ∈ A₀`. -/
@[expose]
def IsMBounded [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ φ ∈ M, ∀ x y : A₀,
    ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
      Real.sqrt (φ (y : A) (y : A)).re

theorem isMBounded_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    IsMBounded (A₀ := A₀) M a ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ φ ∈ M, ∀ x y : A₀,
        ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
          Real.sqrt (φ (y : A) (y : A)).re :=
  Iff.rfl

/-- Definition 4.1 (`defn_mbounded`, `main.tex:536-537`) & Remark 4.2 (`equalities`,
`main.tex:545-547`): The `ℳ`-bound norm `‖a‖^ℳ_b = Λ_a`. -/
noncomputable def mBoundNorm [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧ ∀ φ ∈ M, ∀ x y : A₀,
    ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
      Real.sqrt (φ (y : A) (y : A)).re}

theorem mBoundNorm_def [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) :
    mBoundNorm (A₀ := A₀) M a =
      sInf {γ : ℝ | 0 ≤ γ ∧ ∀ φ ∈ M, ∀ x y : A₀,
        ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
          Real.sqrt (φ (y : A) (y : A)).re} := by rfl

/-- Real part `Re(a) = (1/2)(a + a*)` of `a ∈ A` (`main.tex:582`). -/
noncomputable def rePart (a : A) : A :=
  ((2⁻¹ : ℝ) : ℂ) • (a + star a)

omit [StarModule ℂ A] in
theorem rePart_def (a : A) : rePart a = ((2⁻¹ : ℝ) : ℂ) • (a + star a) := by rfl

/-- Imaginary part `Im(a) = (1/(2i))(a - a*)` of `a ∈ A` (`main.tex:582-583`). -/
noncomputable def imPart (a : A) : A :=
  (-(2⁻¹ : ℝ) * Complex.I) • (a - star a)

omit [StarModule ℂ A] in
theorem imPart_def (a : A) : imPart a = (-(2⁻¹ : ℝ) * Complex.I) • (a - star a) := by rfl

/-- Definition 4.6 (`eqn_ordbdd`, `main.tex:584-590`): An element `a ∈ A` is `𝒦_ℳ`-bounded
(`a ∈ A_b(𝒦_ℳ)`) if there exists `γ ≥ 0` such that `± φ(Re(a) x, x) ≤ γ φ(x, x)` and
`± φ(Im(a) x, x) ≤ γ φ(x, x)` for all `φ ∈ ℳ` and `x ∈ A₀`. -/
@[expose]
def IsKBounded [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ φ ∈ M, ∀ x : A₀,
    |(φ (qrmul (rePart a) x) (x : A)).re| ≤ γ * (φ (x : A) (x : A)).re ∧
    |(φ (qrmul (imPart a) x) (x : A)).re| ≤ γ * (φ (x : A) (x : A)).re

theorem isKBounded_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    IsKBounded (A₀ := A₀) M a ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ∀ φ ∈ M, ∀ x : A₀,
        |(φ (qrmul (rePart a) x) (x : A)).re| ≤ γ * (φ (x : A) (x : A)).re ∧
        |(φ (qrmul (imPart a) x) (x : A)).re| ≤ γ * (φ (x : A) (x : A)).re :=
  Iff.rfl

/-- The set `A_b(𝒦_ℳ)` of all `𝒦_ℳ`-bounded elements of `A` (`main.tex:590`). -/
@[expose]
def bdd [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Set A :=
  {a : A | IsKBounded (A₀ := A₀) M a}

@[simp]
theorem mem_bdd_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    a ∈ bdd (A₀ := A₀) M ↔ IsKBounded (A₀ := A₀) M a :=
  Iff.rfl

/-- The set `A^ℳ_b` of all `ℳ`-bounded elements of `A` (`main.tex:645`). -/
@[expose]
def bdds [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Set A :=
  {a : A | IsMBounded (A₀ := A₀) M a}

@[simp]
theorem mem_bdds_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    a ∈ bdds (A₀ := A₀) M ↔ IsMBounded (A₀ := A₀) M a :=
  Iff.rfl

/-- Equation (4.2) (`eqn_vpxi`, `main.tex:652`): The vector sesquilinear form
`φ_ξ(a, b) := ⟪π(a) ξ | π(b) ξ⟫` associated to a \*-representation `π` and vector `ξ ∈ D_π`. -/
def vectorForm [QuasiStarAlgebra A A₀] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (π : StarRepresentation A A₀ D) (ξ : D) :
    SesquilinearForm A where
  toFun a :=
    { toFun := fun b ↦ ⟪(π b) ξ, (π a) ξ⟫_ℂ
      map_add' := fun b₁ b₂ ↦ by simp [inner_add_left]
      map_smul' := fun c b ↦ by simp [inner_smul_left] }
  map_add' a₁ a₂ := by ext b; simp [inner_add_right]
  map_smul' c a := by ext b; simp [inner_smul_right]

@[simp]
theorem vectorForm_apply [QuasiStarAlgebra A A₀] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (π : StarRepresentation A A₀ D) (ξ : D)
    (a b : A) :
    vectorForm π ξ a b = ⟪(π b) ξ, (π a) ξ⟫_ℂ := by rfl

/-- Definition 4.10 (`main.tex:650-656`): A \*-representation `π` of `(A, A₀)` is `ℳ`-*regular*
(`π ∈ Rep^{r, ℳ}(A, A₀)`) if for every `ξ ∈ D_π`, the vector form `φ_ξ` belongs to `ℳ`. -/
@[expose]
def IsMRegular [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A))
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    (π : StarRepresentation A A₀ D) : Prop :=
  ∀ ξ : D, vectorForm π ξ ∈ M

theorem isMRegular_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {π : StarRepresentation A A₀ D} :
    IsMRegular (A₀ := A₀) M π ↔ ∀ ξ : D, vectorForm π ξ ∈ M :=
  Iff.rfl

/-- Condition `(C)` (`main.tex:706-707`): For every `a, b ∈ A^ℳ_b`, there exists a unique `c ∈ A`
such that `c = a ◇ b` (equivalently, `π_φ(a) □ π_φ(b) = π_φ(c)` for every `φ ∈ ℳ`). -/
@[expose]
def ConditionC [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Prop :=
  ∀ a ∈ bdds (A₀ := A₀) M, ∀ b ∈ bdds (A₀ := A₀) M,
    ∃! c : A, IsWeakMul (A₀ := A₀) M a b c

theorem conditionC_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} :
    ConditionC (A₀ := A₀) M ↔
      ∀ a ∈ bdds (A₀ := A₀) M, ∀ b ∈ bdds (A₀ := A₀) M,
        ∃! c : A, IsWeakMul (A₀ := A₀) M a b c :=
  Iff.rfl

/-- The algebraic \*-radical `R^ℳ(A)` (`main.tex:727-728`): the set of elements `a ∈ A` such that
`π(a) = 0` for every unital `ℳ`-regular \*-representation `π` of `(A, A₀)`. -/
@[expose]
def radicalM [UnitalQuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Set A :=
  {a : A | ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
    π.IsUnital → IsMRegular (A₀ := A₀) M π → π a = 0}

theorem mem_radicalM_iff [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    a ∈ radicalM (A₀ := A₀) M ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
        π.IsUnital → IsMRegular (A₀ := A₀) M π → π a = 0 :=
  Iff.rfl

/-! ## Section 5: Topologies Defined by Families of Sesquilinear Forms -/

/-- Definition 5.1 (`main.tex:758`): A subset `ℱ ⊆ ℳ` is *bounded* (`ℱ ∈ 𝔉`) if
`sup_{φ ∈ ℱ} φ(a, a) < ∞` for every `a ∈ A`. -/
@[expose]
def IsBoundedFormSet (M F : Set (SesquilinearForm A)) : Prop :=
  F ⊆ M ∧ ∀ a : A, BddAbove (Set.image (fun φ : SesquilinearForm A ↦ (φ a a).re) F)

omit [StarAddMonoid A] [StarModule ℂ A] in
theorem isBoundedFormSet_iff {M F : Set (SesquilinearForm A)} :
    IsBoundedFormSet M F ↔
      F ⊆ M ∧ ∀ a : A, BddAbove (Set.image (fun φ : SesquilinearForm A ↦ (φ a a).re) F) :=
  Iff.rfl

/-- The family `𝔉` of all bounded subsets of `ℳ` (`main.tex:759`). -/
@[expose]
def BoundedFormSets (M : Set (SesquilinearForm A)) :
    Set (Set (SesquilinearForm A)) :=
  {F : Set (SesquilinearForm A) | IsBoundedFormSet M F}

omit [StarAddMonoid A] [StarModule ℂ A] in
@[simp]
theorem mem_boundedFormSets_iff {M F : Set (SesquilinearForm A)} :
    F ∈ BoundedFormSets M ↔ IsBoundedFormSet M F :=
  Iff.rfl

/-- The shifted form set `ℱ^x = {φ^x : φ ∈ ℱ}` (`main.tex:774`) for `x ∈ A₀`. -/
@[expose]
def shiftFormSet [QuasiStarAlgebra A A₀] (F : Set (SesquilinearForm A)) (x : A₀) :
    Set (SesquilinearForm A) :=
  Set.image (fun φ ↦ shiftForm φ x) F

theorem shiftFormSet_def [QuasiStarAlgebra A A₀] (F : Set (SesquilinearForm A)) (x : A₀) :
    shiftFormSet F x = Set.image (fun φ ↦ shiftForm φ x) F := by rfl

/-- The function `p^ℱ(a) := sup_{φ ∈ ℱ} φ(a, a)^{1/2}` (`main.tex:765`). -/
noncomputable def pUpperVal (F : Set (SesquilinearForm A)) (a : A) : ℝ :=
  sSup (Set.image (fun φ : SesquilinearForm A ↦ Real.sqrt (φ a a).re) F)

omit [StarAddMonoid A] [StarModule ℂ A] in
theorem pUpperVal_def (F : Set (SesquilinearForm A)) (a : A) :
    pUpperVal F a = sSup (Set.image (fun φ : SesquilinearForm A ↦ Real.sqrt (φ a a).re) F) := by
  rfl

/-- The function `p_ℱ(a) := sup_{φ ∈ ℱ} |φ(a, e)|` (`main.tex:796`). -/
noncomputable def pLowerVal [UnitalQuasiStarAlgebra A A₀]
    (F : Set (SesquilinearForm A)) (a : A) : ℝ :=
  sSup (Set.image (fun φ : SesquilinearForm A ↦ ‖φ a (qunit A A₀ : A)‖) F)

theorem pLowerVal_def [UnitalQuasiStarAlgebra A A₀] (F : Set (SesquilinearForm A)) (a : A) :
    pLowerVal (A₀ := A₀) F a =
      sSup (Set.image (fun φ : SesquilinearForm A ↦ ‖φ a (qunit A A₀ : A)‖) F) := by rfl

/-- The function `p^ℱ_*(a) := max {p^ℱ(a), p^ℱ(a*)}` (`main.tex:823`). -/
noncomputable def pStarVal (F : Set (SesquilinearForm A)) (a : A) : ℝ :=
  max (pUpperVal F a) (pUpperVal F (star a))

omit [StarModule ℂ A] in
theorem pStarVal_def (F : Set (SesquilinearForm A)) (a : A) :
    pStarVal F a = max (pUpperVal F a) (pUpperVal F (star a)) := by rfl

/-- The order `φ ≤ ψ ⇔ ∀ a ∈ A, φ(a, a) ≤ ψ(a, a)` on sesquilinear forms (`main.tex:855`). -/
@[expose]
def formLe (φ ψ : SesquilinearForm A) : Prop :=
  ∀ a : A, (φ a a).re ≤ (ψ a a).re

omit [StarAddMonoid A] [StarModule ℂ A] in
theorem formLe_iff {φ ψ : SesquilinearForm A} :
    formLe φ ψ ↔ ∀ a : A, (φ a a).re ≤ (ψ a a).re :=
  Iff.rfl

/-! ## Section 3 Proofs: Remark 3.2, Proposition 3.3, Remark 2.6, Lemma 3.5, Proposition 3.6 -/

/-- Remark 3.2(a) (`lemma: vpx`, `main.tex:458-459`): If `(A[τ], A₀)` is a locally convex quasi
\*-algebra, then `𝒫_{A₀}^τ(A) ⊆ ℐ_{A₀}(A)`. -/
theorem PA_subset_IA [QuasiStarAlgebra A A₀] [TopologicalSpace A]
    (hlc : IsLocallyConvexQuasiStarAlgebra A A₀) :
    PA (A₀ := A₀) ⊆ IA (A₀ := A₀) := by
  intro φ ⟨hφQA, p, hp_cont, hp_bound⟩
  refine ⟨hφQA, fun a {ε} hε ↦ ?_⟩
  have : IsTopologicalAddGroup A := hlc.isTopologicalAddGroup
  have hopen : IsOpen {b : A | p (a - b) < ε} := by
    have hc : Continuous (fun b : A ↦ p (a - b)) :=
      hp_cont.comp (continuous_const.sub continuous_id)
    exact isOpen_lt hc continuous_const
  have ha_mem : a ∈ closure (A₀ : Set A) := hlc.dense_subalgebra a
  have hmem_nhds : {b : A | p (a - b) < ε} ∈ nhds a :=
    hopen.mem_nhds (by simp [hε])
  rcases mem_closure_iff_nhds.mp ha_mem _ hmem_nhds with ⟨b, hbU, hbA₀⟩
  refine ⟨⟨b, hbA₀⟩, ?_⟩
  have hle : Real.sqrt (φ (a - b) (a - b)).re ≤ p (a - b) := by
    have h1 : (φ (a - b) (a - b)).re ≤ ‖φ (a - b) (a - b)‖ :=
      Complex.re_le_norm _
    have h2 : ‖φ (a - b) (a - b)‖ ≤ p (a - b) ^ 2 := by
      simpa [sq] using hp_bound (a - b) (a - b)
    have h3 := Real.sqrt_le_sqrt (h1.trans h2)
    rwa [Real.sqrt_sq (apply_nonneg p (a - b))] at h3
  exact lt_of_le_of_lt hle hbU

/-- Remark 3.2(b) (`lemma: vpx`, `main.tex:460`): If `(A[τ], A₀)` is a locally convex quasi
\*-algebra, then `𝒫_{A₀}^τ(A)` is balanced. -/
theorem isBalanced_PA [QuasiStarAlgebra A A₀] [TopologicalSpace A]
    (hlc : IsLocallyConvexQuasiStarAlgebra A A₀) :
    IsBalanced (A₀ := A₀) (PA (A₀ := A₀)) := by
  refine ⟨PA_subset_IA hlc, fun φ ⟨hφQA, p, hp_cont, hp_bound⟩ x ↦ ?_⟩
  refine ⟨shiftForm_mem_QA hφQA x, ?_⟩
  let rMap : A →ₗ[ℂ] A :=
    { toFun := fun a ↦ qrmul a x
      map_add' := fun a b ↦ qrmul_add_left a b x
      map_smul' := fun c a ↦ qrmul_smul_left c a x }
  refine ⟨p.comp rMap, hp_cont.comp (hlc.continuous_qrmul_left x), fun a b ↦ ?_⟩
  simpa [shiftForm_apply, Seminorm.comp_apply, rMap] using hp_bound (qrmul a x) (qrmul b x)

/-- Proposition 3.3 (`prop_2.4`, `main.tex:467-471`): Equivalence of conditions (i), (ii), (iii)
for `a ∈ A` and any subset `ℳ ⊆ ℐ_{A₀}(A)`. -/
theorem prop_2_4_tfae [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    ((∀ φ ∈ M, ∀ x : A₀, φ (qrmul a x) (x : A) = 0) ↔
      (∀ φ ∈ M, ∀ x y : A₀, φ (qrmul a x) (y : A) = 0)) ∧
    ((∀ φ ∈ M, ∀ x y : A₀, φ (qrmul a x) (y : A) = 0) ↔
      (∀ φ ∈ M, ∀ x : A₀, φ (qrmul a x) (qrmul a x) = 0)) := by
  refine ⟨⟨?_, fun h φ hφ x ↦ h φ hφ x x⟩, ⟨?_, ?_⟩⟩
  · intro h φ hφ x y
    have h1 := h φ hφ (x + y)
    have h2 := h φ hφ (x - y)
    have h3 := h φ hφ (x + Complex.I • y)
    have h4 := h φ hφ (x - Complex.I • y)
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      qrmul_add_right, qrmul_sub_right, qrmul_smul_right, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      sesquilinear_smul_right, smul_eq_mul, Complex.conj_I, h φ hφ x, h φ hφ y,
      mul_zero, zero_add, add_zero, zero_sub, sub_zero] at h1 h2 h3 h4
    have hsum : φ (qrmul a x) (y : A) + φ (qrmul a y) (x : A) = 0 := by
      linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
    have hdiffI : Complex.I * (φ (qrmul a y) (x : A) - φ (qrmul a x) (y : A)) = 0 := by
      linear_combination (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h4
    have hdiff : φ (qrmul a y) (x : A) - φ (qrmul a x) (y : A) = 0 :=
      (mul_eq_zero.mp hdiffI).resolve_left Complex.I_ne_zero
    linear_combination (1 / 2 : ℂ) * hsum - (1 / 2 : ℂ) * hdiff
  · intro h φ hφ x
    have hφIA := hM hφ
    have hφQA := hφIA.1
    by_contra hne
    have hpos : 0 < (φ (qrmul a x) (qrmul a x)).re :=
      lt_of_le_of_ne (QA_apply_self_re_nonneg hφQA _) (fun h0 ↦
        hne (by rw [QA_apply_self_eq_re hφQA, ← h0, Complex.ofReal_zero]))
    have hsqrt_pos : 0 < Real.sqrt (φ (qrmul a x) (qrmul a x)).re :=
      Real.sqrt_pos.mpr hpos
    rcases hφIA.2 (qrmul a x) hsqrt_pos with ⟨y, hy⟩
    have hexp : φ (qrmul a x - (y : A)) (qrmul a x - (y : A)) =
        φ (qrmul a x) (qrmul a x) + φ (y : A) (y : A) := by
      have hy0 : φ (qrmul a x) (y : A) = 0 := h φ hφ x y
      have hy0' : φ (y : A) (qrmul a x) = 0 := by
        rw [QA_conj_symm hφQA, hy0, star_zero]
      simp [hy0, hy0', sub_eq_add_neg]
    have hre_le : (φ (qrmul a x) (qrmul a x)).re ≤
        (φ (qrmul a x - (y : A)) (qrmul a x - (y : A))).re := by
      rw [hexp, Complex.add_re]
      linarith [QA_apply_self_re_nonneg hφQA (y : A)]
    exact not_le_of_gt hy (Real.sqrt_le_sqrt hre_le)
  · intro h φ hφ x y
    have hφQA := (hM hφ).1
    have hre : (φ (qrmul a x) (qrmul a x)).re = 0 := by simp [h φ hφ x]
    have hcs := QA_cauchy_schwarz hφQA (qrmul a x) (y : A)
    rw [hre, Real.sqrt_zero, zero_mul, norm_le_zero_iff] at hcs
    exact hcs

/-- Proposition 3.3(iv) (`prop_2.4`, `main.tex:472-475`): In a unital quasi \*-algebra with
balanced `ℳ ⊆ ℐ_{A₀}(A)`, condition (iii) is equivalent to (iv) `∀ φ ∈ ℳ, φ(a, a) = 0`. -/
theorem prop_2_4_unital_iff [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsBalanced (A₀ := A₀) M) (a : A) :
    (∀ φ ∈ M, ∀ x : A₀, φ (qrmul a x) (qrmul a x) = 0) ↔
      (∀ φ ∈ M, φ a a = 0) := by
  constructor
  · intro h φ hφ
    simpa using h φ hφ (qunit A A₀)
  · intro h φ hφ x
    simpa using h (shiftForm φ x) (hM.2 φ hφ x)

/-- Corollary of Proposition 3.3 (`prop_2.4`): If `ℳ` is sufficient and `φ(a x, y) = 0` for all
`φ ∈ ℳ` and `x, y ∈ A₀`, then `a = 0`. -/
theorem eq_zero_of_forall_form_qrmul_eq_zero [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M) {a : A}
    (ha : ∀ φ ∈ M, ∀ x y : A₀, φ (qrmul a x) (y : A) = 0) :
    a = 0 := by
  have h3 := (prop_2_4_tfae hM.1.1 a).2.mp ha
  apply eq_zero_of_qrmul_eq_zero (A₀ := A₀)
  intro x
  by_contra hne
  rcases hM.2 (qrmul a x) hne with ⟨φ, hφM, hpos⟩
  have h0 := h3 φ hφM x
  simp [h0] at hpos

/-- Remark 2.6 (`main.tex:440-441`): Uniqueness of the weak product `c = a ◇ b` when `ℳ` is
sufficient. -/
theorem isWeakMul_unique [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) {a b c₁ c₂ : A}
    (h₁ : IsWeakMul (A₀ := A₀) M a b c₁) (h₂ : IsWeakMul (A₀ := A₀) M a b c₂) :
    c₁ = c₂ := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_form_qrmul_eq_zero hM
  intro φ hφ x y
  rw [qrmul_sub_left, map_sub, LinearMap.sub_apply, ← h₁ φ hφ x y, ← h₂ φ hφ x y, sub_self]

/-- Lemma 3.5 (`main.tex:492-496`): In a quasi \*-algebra `(A, A₀)` with sufficient `ℳ ⊆ ℐ_{A₀}(A)`,
if `a` is `ℳ`-positive (`a ∈ 𝒦_ℳ`), then `a = a*`. -/
theorem star_eq_self_of_mem_KI [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) {a : A} (ha : a ∈ KI (A₀ := A₀) M) :
    a = star a := by
  rw [← sub_eq_zero]
  have h1 : ∀ φ ∈ M, ∀ x : A₀, φ (qrmul (a - star a) x) (x : A) = 0 := by
    intro φ hφ x
    have hφQA := (hM.1.1 hφ).1
    have hpos : 0 ≤ φ (qrmul a x) (x : A) := ha φ hφ x
    have him : (φ (qrmul a x) (x : A)).im = 0 := (Complex.nonneg_iff.mp hpos).2.symm
    have hconj : star (φ (qrmul a x) (x : A)) = φ (qrmul a x) (x : A) := by
      apply Complex.ext
      · simp
      · simp [him]
    have hstar : φ (qrmul (star a) x) (x : A) = φ (qrmul a x) (x : A) := by
      rw [hφQA.2 (star a) x x, star_star, QA_conj_symm hφQA, hconj]
    simp [qrmul_sub_left, hstar]
  have h2 := (prop_2_4_tfae hM.1.1 (a - star a)).1.mp h1
  exact eq_zero_of_forall_form_qrmul_eq_zero hM h2

/-! ## Wedge Properties of `𝒦_ℳ` and Proposition 3.6 (`prop: 4.4.3`) -/

/-- `0 ∈ 𝒦_ℳ`. -/
theorem zero_mem_KI [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    (0 : A) ∈ KI (A₀ := A₀) M := by
  intro φ _ x
  simp

/-- `𝒦_ℳ` is closed under addition (`main.tex:510`). -/
theorem add_mem_KI [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b : A}
    (ha : a ∈ KI (A₀ := A₀) M) (hb : b ∈ KI (A₀ := A₀) M) :
    a + b ∈ KI (A₀ := A₀) M := by
  intro φ hφ x
  rw [qrmul_add_left, map_add, LinearMap.add_apply]
  exact add_nonneg (ha φ hφ x) (hb φ hφ x)

/-- `𝒦_ℳ` is closed under non-negative real scalar multiplication (`main.tex:510`). -/
theorem smul_mem_KI [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A}
    (ha : a ∈ KI (A₀ := A₀) M) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) • a ∈ KI (A₀ := A₀) M := by
  intro φ hφ x
  rw [qrmul_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hr, rfl⟩) (ha φ hφ x)

/-- `𝒦_ℳ` is a `qm`-admissible wedge: `x* a x ∈ 𝒦_ℳ` for `a ∈ 𝒦_ℳ` and `x ∈ A₀`
(`main.tex:510`). -/
theorem conj_mem_KI [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : a ∈ KI (A₀ := A₀) M) (x : A₀) :
    qrmul (qlmul (subStar x) a) x ∈ KI (A₀ := A₀) M := by
  intro φ hφ y
  have hφQA := (hM hφ).1
  have h4 : φ (qrmul (qlmul (subStar x) a) (subMul x y)) (y : A) =
      φ (qrmul a (subMul x y)) (subMul x y : A) := by
    have h5 := hφQA.2 (qlmul (subStar x) a) (subMul x y) y
    rw [star_qlmul, subStar_subStar, ← qrmul_subMul] at h5
    exact h5.trans (hφQA.2 a (subMul x y) (subMul x y)).symm
  rw [← qrmul_subMul, h4]
  exact ha φ hφ (subMul x y)

/-- In a unital quasi \*-algebra, the unit `e` belongs to `𝒦_ℳ` (`main.tex:510`). -/
theorem qunit_mem_KI [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    (qunit A A₀ : A) ∈ KI (A₀ := A₀) M := by
  intro φ hφ x
  have hφQA := (hM hφ).1
  rw [← qlmul_coe_eq_qrmul, qlmul_qunit]
  exact hφQA.1 (x : A)

/-- Proposition 3.6 (`prop: 4.4.3`, `main.tex:518-527`): Let `(A, A₀)` be a unital quasi
\*-algebra and `ℳ ⊆ ℐ_{A₀}(A)` a balanced subset. Then `ℳ` is sufficient if and only if
`𝒦_ℳ ∩ (-𝒦_ℳ) = {0}`. -/
theorem prop_4_4_3 [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsBalanced (A₀ := A₀) M) :
    IsSufficient (A₀ := A₀) M ↔
      ∀ a : A, a ∈ KI (A₀ := A₀) M ∧ -a ∈ KI (A₀ := A₀) M ↔ a = 0 := by
  constructor
  · intro hS a
    constructor
    · rintro ⟨ha1, ha2⟩
      have hzero : ∀ φ ∈ M, ∀ x : A₀, φ (qrmul a x) (x : A) = 0 := by
        intro φ hφ x
        have hpos1 := ha1 φ hφ x
        have hpos2 := ha2 φ hφ x
        rw [qrmul_neg_left, map_neg, LinearMap.neg_apply] at hpos2
        exact le_antisymm (neg_nonneg.mp hpos2) hpos1
      have h2 := (prop_2_4_tfae hM.1 a).1.mp hzero
      exact eq_zero_of_forall_form_qrmul_eq_zero hS h2
    · rintro rfl
      simp [zero_mem_KI]
  · intro hcone
    refine ⟨hM, fun a ha_ne ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have h4 : ∀ φ ∈ M, φ a a = 0 := by
      intro φ hφ
      have hφQA := (hM.1 hφ).1
      have hre : (φ a a).re = 0 :=
        le_antisymm (hnot φ hφ) (QA_apply_self_re_nonneg hφQA a)
      rw [QA_apply_self_eq_re hφQA a, hre, Complex.ofReal_zero]
    have h3 := (prop_2_4_unital_iff hM a).mpr h4
    have h1 := (prop_2_4_tfae hM.1 a).1.mpr ((prop_2_4_tfae hM.1 a).2.mpr h3)
    have ha_mem : a ∈ KI (A₀ := A₀) M ∧ -a ∈ KI (A₀ := A₀) M := by
      refine ⟨fun φ hφ x ↦ by simp [h1 φ hφ x], fun φ hφ x ↦ by simp [h1 φ hφ x]⟩
    exact ha_ne ((hcone a).mp ha_mem)

end Papers.arxiv_2304_05725
