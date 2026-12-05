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

import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2304_05725.SesquilinearForms

/-!
# Section 4: `ℳ`-Bounded and `𝒦_ℳ`-Bounded Elements

This module formalizes the theory of `ℳ`-bounded and `𝒦_ℳ`-bounded elements in Section 4
(`Sect_Bdd`, `main.tex:532-645`) of Bellomonte and Trapani (`arXiv:2304.05725`):
- Remark 4.2 (`equalities`, `main.tex:542-556`): properties of the `ℳ`-bound norm `‖a‖^ℳ_b`,
  the fundamental `L²` inequality (`eq:ineq 2`, `main.tex:627-628`), the unit-vector supremum
  characterization, and the symmetric-element supremum characterization via polarization
  (see `BoundedLambda` for the unconditional extended-real `mBoundLambda` formulation);
- Lemma 4.3 (`prop_ equal norms`, `main.tex:558-566`) & Remark 4.5 (`rem_cstar`,
  `main.tex:575-576`): closure of `A^ℳ_b` under involution, addition, scalar multiplication, and
  weak multiplication `◇`, together with the C\*-norm identity `‖a* ◇ a‖^ℳ_b = (‖a‖^ℳ_b)²`;
- Definition 4.6 (`eqn_ordbdd`, `main.tex:582-591`): real and imaginary parts `Re(a), Im(a)` and
  the unital order characterization of `𝒦_ℳ`-bounded elements `A_b(𝒦_ℳ)`;
- Theorem 4.8 (`thm: simil 6.4.5`, `main.tex:606-633`), Proposition 4.7 (`prop: simil 6.4.2`,
  `main.tex:595-602`), and Remark 4.9 (`main.tex:635-645`): equivalence of `𝒦_ℳ`-boundedness and
  `ℳ`-boundedness (`A_b(𝒦_ℳ) = A^ℳ_b`), the submodules `bddSubmodule` (`A_b(𝒦_ℳ)`) and
  `bddInterSubmodule` (`A_b(𝒦_ℳ) ∩ A₀`), the quasi \*-algebra bimodule/involution/associativity
  laws (`main.tex:213-220`) and unital quasi \*-algebra structure `unitalQuasiStarAlgebra_bdd` on
  `(A_b(𝒦_ℳ), A_b(𝒦_ℳ) ∩ A₀)`, and equivalent `L²` infimum/supremum expressions for `‖a‖^ℳ_b`.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-! ## Section 4.1: Remark 4.2 (`equalities`) and `mBoundNorm` API -/

/-- The `ℳ`-bound norm `‖a‖^ℳ_b` is non-negative (`main.tex:537`). -/
theorem mBoundNorm_nonneg [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) :
    0 ≤ mBoundNorm (A₀ := A₀) M a := by
  rw [mBoundNorm_def]
  apply Real.sInf_nonneg
  rintro γ ⟨hγ, _⟩
  exact hγ

/-- Any non-negative uniform bound `γ` for `|φ(a x, y)|` is an upper bound for `‖a‖^ℳ_b`
(`main.tex:537`). -/
theorem mBoundNorm_le_of_bound [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A}
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ φ ∈ M, ∀ x y : A₀,
      ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
        Real.sqrt (φ (y : A) (y : A)).re) :
    mBoundNorm (A₀ := A₀) M a ≤ γ := by
  rw [mBoundNorm_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hγ0, hγ⟩

/-- Fundamental bound for an `ℳ`-bounded element `a ∈ A` (`main.tex:535-537`):
`|φ(a x, y)| ≤ ‖a‖^ℳ_b φ(x, x)^{1/2} φ(y, y)^{1/2}` for all `φ ∈ ℳ` and `x, y ∈ A₀`. -/
theorem norm_form_qrmul_le_mBoundNorm [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {a : A} (ha : IsMBounded (A₀ := A₀) M a) {φ : SesquilinearForm A} (hφ : φ ∈ M) (x y : A₀) :
    ‖φ (qrmul a x) (y : A)‖ ≤ mBoundNorm (A₀ := A₀) M a * Real.sqrt (φ (x : A) (x : A)).re *
      Real.sqrt (φ (y : A) (y : A)).re := by
  let C : ℝ := Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (y : A) (y : A)).re
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  change ‖φ (qrmul a x) (y : A)‖ ≤ mBoundNorm (A₀ := A₀) M a * C
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
  · rcases ha with ⟨γ, _, hγ⟩
    have h1 := hγ φ hφ x y
    rw [mul_assoc] at h1
    change ‖φ (qrmul a x) (y : A)‖ ≤ γ * C at h1
    rw [← hC0, mul_zero] at h1 ⊢
    exact h1
  · rw [← div_le_iff₀ hCpos]
    rcases ha with ⟨γ₀, hγ₀, h₀⟩
    rw [mBoundNorm_def]
    refine le_csInf ⟨γ₀, le_of_lt hγ₀, h₀⟩ ?_
    rintro γ ⟨_, hγ⟩
    rw [div_le_iff₀ hCpos, ← mul_assoc]
    exact hγ φ hφ x y

/-- Helper for Equation (4.1) (`eq:ineq 2`, `main.tex:627-628`): if `ℳ ⊆ ℐ_{A₀}(A)` and
`|φ(a x, y)| ≤ γ φ(x, x)^{1/2} φ(y, y)^{1/2}` on `A₀`, then density of `A₀` with respect to every
`φ ∈ ℳ` yields `φ(a x, a x)^{1/2} ≤ γ φ(x, x)^{1/2}`. -/
theorem sqrt_form_qrmul_self_le_of_bound [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ φ ∈ M, ∀ x y : A₀,
      ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
        Real.sqrt (φ (y : A) (y : A)).re)
    {φ : SesquilinearForm A} (hφ : φ ∈ M) (x : A₀) :
    Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤ γ * Real.sqrt (φ (x : A) (x : A)).re := by
  have hφIA := hM hφ
  have hφQA := hφIA.1
  let u : A := qrmul a x
  let s : ℝ := Real.sqrt (φ u u).re
  let px : ℝ := Real.sqrt (φ (x : A) (x : A)).re
  change s ≤ γ * px
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hpx_nonneg : 0 ≤ px := Real.sqrt_nonneg _
  have hγpx_nonneg : 0 ≤ γ * px := mul_nonneg hγ0 hpx_nonneg
  by_contra hlt
  push Not at hlt
  have hs_pos : 0 < s := lt_of_le_of_lt hγpx_nonneg hlt
  have hdenom_pos : 0 < s + γ * px := add_pos_of_pos_of_nonneg hs_pos hγpx_nonneg
  let ε : ℝ := s * (s - γ * px) / (s + γ * px)
  have hε_pos : 0 < ε := div_pos (mul_pos hs_pos (sub_pos.mpr hlt)) hdenom_pos
  rcases hφIA.2 u hε_pos with ⟨y, hy⟩
  let p := formSeminorm φ hφQA
  have hpu : p u = s := formSeminorm_apply φ hφQA u
  have hpuy : p (u - (y : A)) < ε := by simpa [p] using hy
  have hpy : p (y : A) ≤ s + ε := by
    have htri : p (y : A) ≤ p u + p (u - (y : A)) := by
      simpa [sub_sub_cancel] using map_sub_le_add p u (u - (y : A))
    linarith
  have huu_re : s ^ 2 = (φ u u).re := Real.sq_sqrt (QA_apply_self_re_nonneg hφQA u)
  have huu_split : φ u u = φ u (u - (y : A)) + φ u (y : A) := by
    rw [← map_add (φ u), sub_add_cancel]
  have huu_le : (φ u u).re ≤ ‖φ u (u - (y : A))‖ + ‖φ u (y : A)‖ := by
    calc
      (φ u u).re ≤ ‖φ u u‖ := Complex.re_le_norm _
      _ ≤ ‖φ u (u - (y : A))‖ + ‖φ u (y : A)‖ := by
        rw [huu_split]
        exact norm_add_le _ _
  have hcs1 : ‖φ u (u - (y : A))‖ ≤ s * p (u - (y : A)) := by
    simpa [p, s] using QA_cauchy_schwarz hφQA u (u - (y : A))
  have hcs2 : ‖φ u (y : A)‖ ≤ γ * px * p (y : A) := by
    simpa [p, u, px] using hγ φ hφ x y
  have hstrict1 : s * p (u - (y : A)) < s * ε :=
    mul_lt_mul_of_pos_left hpuy hs_pos
  have hle2 : γ * px * p (y : A) ≤ γ * px * (s + ε) :=
    mul_le_mul_of_nonneg_left hpy hγpx_nonneg
  have hcomb : (φ u u).re < s * ε + γ * px * (s + ε) := by
    linarith
  have halg : s * ε + γ * px * (s + ε) = s ^ 2 := by
    calc
      s * ε + γ * px * (s + ε) = γ * px * s + (s + γ * px) * ε := by ring
      _ = γ * px * s + s * (s - γ * px) := by
        rw [mul_div_cancel₀ _ (ne_of_gt hdenom_pos)]
      _ = s ^ 2 := by ring
  linarith

/-- Equation (4.1) (`eq:ineq 2`, `main.tex:627-628`): For `ℳ ⊆ ℐ_{A₀}(A)` and an `ℳ`-bounded
element `a ∈ A`, `φ(a x, a x)^{1/2} ≤ ‖a‖^ℳ_b φ(x, x)^{1/2}` for all `φ ∈ ℳ` and `x ∈ A₀`. -/
theorem sqrt_form_qrmul_self_le_mBoundNorm [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (ha : IsMBounded (A₀ := A₀) M a) {φ : SesquilinearForm A} (hφ : φ ∈ M) (x : A₀) :
    Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
      mBoundNorm (A₀ := A₀) M a * Real.sqrt (φ (x : A) (x : A)).re :=
  sqrt_form_qrmul_self_le_of_bound hM (mBoundNorm_nonneg M a)
    (fun _ hψ x' y' ↦ norm_form_qrmul_le_mBoundNorm ha hψ x' y') hφ x

/-- Squared form of Equation (4.1) (`eq:ineq 2`, `main.tex:627-628`): For `ℳ ⊆ ℐ_{A₀}(A)` and an
`ℳ`-bounded element `a ∈ A`, `φ(a x, a x) ≤ (‖a‖^ℳ_b)² φ(x, x)` for all `φ ∈ ℳ` and `x ∈ A₀`. -/
theorem form_qrmul_self_le_mBoundNorm_sq [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (ha : IsMBounded (A₀ := A₀) M a) {φ : SesquilinearForm A} (hφ : φ ∈ M) (x : A₀) :
    (φ (qrmul a x) (qrmul a x)).re ≤
      (mBoundNorm (A₀ := A₀) M a) ^ 2 * (φ (x : A) (x : A)).re := by
  have hφQA := (hM hφ).1
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _)
    (sqrt_form_qrmul_self_le_mBoundNorm hM ha hφ x)
  rwa [← sq, ← sq, mul_pow, Real.sq_sqrt (QA_apply_self_re_nonneg hφQA _),
    Real.sq_sqrt (QA_apply_self_re_nonneg hφQA _)] at hsq

omit [StarAddMonoid A] [StarModule ℂ A] in
private theorem form_smul_self_re (φ : SesquilinearForm A) (t : ℝ) (a : A) :
    (φ ((t : ℂ) • a) ((t : ℂ) • a)).re = t ^ 2 * (φ a a).re := by
  rw [sesquilinear_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]

/-- Remark 4.2 (`equalities`, `main.tex:545-546`): For `ℳ ⊆ ℐ_{A₀}(A)` and an `ℳ`-bounded element
`a ∈ A`, `‖a‖^ℳ_b = sup {|φ(a x, y)| : φ ∈ ℳ, x, y ∈ A₀, φ(x, x) = φ(y, y) = 1}`. -/
theorem mBoundNorm_eq_sSup_unit [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundNorm (A₀ := A₀) M a =
      sSup {r : ℝ | ∃ φ ∈ M, ∃ x y : A₀,
        (φ (x : A) (x : A)).re = 1 ∧ (φ (y : A) (y : A)).re = 1 ∧
          r = ‖φ (qrmul a x) (y : A)‖} := by
  let U : Set ℝ := {r : ℝ | ∃ φ ∈ M, ∃ x y : A₀,
    (φ (x : A) (x : A)).re = 1 ∧ (φ (y : A) (y : A)).re = 1 ∧ r = ‖φ (qrmul a x) (y : A)‖}
  change mBoundNorm (A₀ := A₀) M a = sSup U
  have hU_bdd : BddAbove U := ⟨mBoundNorm (A₀ := A₀) M a, by
    rintro r ⟨φ, hφ, x, y, hx1, hy1, rfl⟩
    simpa [hx1, hy1] using norm_form_qrmul_le_mBoundNorm ha hφ x y⟩
  have hU_nonneg : 0 ≤ sSup U :=
    Real.sSup_nonneg fun r ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _
  refine le_antisymm (mBoundNorm_le_of_bound hU_nonneg fun φ hφ x y ↦ ?_) ?_
  · have hφQA := (hM hφ).1
    let sx : ℝ := Real.sqrt (φ (x : A) (x : A)).re
    let sy : ℝ := Real.sqrt (φ (y : A) (y : A)).re
    change ‖φ (qrmul a x) (y : A)‖ ≤ sSup U * sx * sy
    by_cases hsx : sx = 0
    · have h := norm_form_qrmul_le_mBoundNorm ha hφ x y
      change ‖φ (qrmul a x) (y : A)‖ ≤ mBoundNorm (A₀ := A₀) M a * sx * sy at h
      simpa [hsx] using h
    · by_cases hsy : sy = 0
      · have h := norm_form_qrmul_le_mBoundNorm ha hφ x y
        change ‖φ (qrmul a x) (y : A)‖ ≤ mBoundNorm (A₀ := A₀) M a * sx * sy at h
        simpa [hsy] using h
      · have hsx_pos : 0 < sx := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsx)
        have hsy_pos : 0 < sy := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsy)
        let x' : A₀ := ((sx⁻¹ : ℝ) : ℂ) • x
        let y' : A₀ := ((sy⁻¹ : ℝ) : ℂ) • y
        have hx'1 : (φ (x' : A) (x' : A)).re = 1 := by
          change (φ (((sx⁻¹ : ℝ) : ℂ) • (x : A)) (((sx⁻¹ : ℝ) : ℂ) • (x : A))).re = 1
          rw [form_smul_self_re φ sx⁻¹ (x : A),
            ← Real.sq_sqrt (QA_apply_self_re_nonneg hφQA (x : A)), inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hsx)]
        have hy'1 : (φ (y' : A) (y' : A)).re = 1 := by
          change (φ (((sy⁻¹ : ℝ) : ℂ) • (y : A)) (((sy⁻¹ : ℝ) : ℂ) • (y : A))).re = 1
          rw [form_smul_self_re φ sy⁻¹ (y : A),
            ← Real.sq_sqrt (QA_apply_self_re_nonneg hφQA (y : A)), inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hsy)]
        have hle_sup : ‖φ (qrmul a x') (y' : A)‖ ≤ sSup U :=
          le_csSup hU_bdd ⟨φ, hφ, x', y', hx'1, hy'1, rfl⟩
        have hnorm_eq : ‖φ (qrmul a x') (y' : A)‖ = sx⁻¹ * (sy⁻¹ * ‖φ (qrmul a x) (y : A)‖) := by
          change ‖φ (qrmul a (((sx⁻¹ : ℝ) : ℂ) • x)) (((sy⁻¹ : ℝ) : ℂ) • (y : A))‖ = _
          rw [qrmul_smul_right, sesquilinear_smul_right, map_smul, LinearMap.smul_apply,
            smul_eq_mul, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hsx_pos), abs_of_pos (inv_pos.mpr hsy_pos), mul_left_comm]
        rw [hnorm_eq] at hle_sup
        have h1 := (inv_mul_le_iff₀ hsx_pos).mp hle_sup
        have h2 := (inv_mul_le_iff₀ hsy_pos).mp h1
        linarith
  · by_cases hU_emp : U = ∅
    · rw [hU_emp, Real.sSup_empty]; exact mBoundNorm_nonneg M a
    · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hU_emp) ?_
      rintro r ⟨φ, hφ, x, y, hx1, hy1, rfl⟩
      simpa [hx1, hy1] using norm_form_qrmul_le_mBoundNorm ha hφ x y

/-- For `φ ∈ 𝒬_{A₀}(A)` and a symmetric element `a = a*`, `φ(a y, x) = star (φ(a x, y))` for all
`x, y ∈ A₀`. -/
theorem QA_form_qrmul_conj_symm_of_star_eq_self [QuasiStarAlgebra A A₀]
    {φ : SesquilinearForm A} (hφ : φ ∈ QA (A₀ := A₀)) {a : A} (ha : a = star a) (x y : A₀) :
    φ (qrmul a y) (x : A) = star (φ (qrmul a x) (y : A)) := by
  rw [hφ.2 a y x, ← ha, QA_conj_symm hφ (qrmul a x) (y : A)]

/-- For `φ ∈ 𝒬_{A₀}(A)` and a symmetric element `a = a*`, `φ(a z, z)` is real for all `z ∈ A₀`. -/
theorem QA_form_qrmul_self_im_of_star_eq_self [QuasiStarAlgebra A A₀]
    {φ : SesquilinearForm A} (hφ : φ ∈ QA (A₀ := A₀)) {a : A} (ha : a = star a) (z : A₀) :
    (φ (qrmul a z) (z : A)).im = 0 := by
  have h := QA_form_qrmul_conj_symm_of_star_eq_self hφ ha z z
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For `φ ∈ 𝒬_{A₀}(A)` and a symmetric element `a = a*`, `‖φ(a z, z)‖ = |(φ(a z, z)).re|`. -/
theorem QA_norm_form_qrmul_self_of_star_eq_self [QuasiStarAlgebra A A₀]
    {φ : SesquilinearForm A} (hφ : φ ∈ QA (A₀ := A₀)) {a : A} (ha : a = star a) (z : A₀) :
    ‖φ (qrmul a z) (z : A)‖ = |(φ (qrmul a z) (z : A)).re| := by
  have h : φ (qrmul a z) (z : A) = ((φ (qrmul a z) (z : A)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact QA_form_qrmul_self_im_of_star_eq_self hφ ha z
  conv_lhs => rw [h]
  exact Complex.norm_real _

/-- Hermitian polarization bound for a symmetric element `a = a*` (`main.tex:549-550, 617-619`):
if `ℳ ⊆ 𝒬_{A₀}(A)`, `0 ≤ γ`, and `|φ(a z, z)| ≤ γ φ(z, z)` for all `φ ∈ ℳ` and `z ∈ A₀`, then
`|φ(a x, y)| ≤ γ φ(x, x)^{1/2} φ(y, y)^{1/2}` for all `φ ∈ ℳ` and `x, y ∈ A₀`. -/
theorem norm_form_qrmul_le_of_star_eq_self [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) {a : A} (ha : a = star a)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ φ ∈ M, ∀ z : A₀, ‖φ (qrmul a z) (z : A)‖ ≤ γ * (φ (z : A) (z : A)).re)
    {φ : SesquilinearForm A} (hφ : φ ∈ M) (x y : A₀) :
    ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
      Real.sqrt (φ (y : A) (y : A)).re := by
  have hφQA := hM hφ
  have hre_bound : ∀ x' y' : A₀,
      (φ (qrmul a x') (y' : A)).re ≤
        (γ / 2) * ((φ (x' : A) (x' : A)).re + (φ (y' : A) (y' : A)).re) := by
    intro x' y'
    have hpol_a : (φ (qrmul a (x' + y')) ((x' + y' : A₀) : A)).re -
        (φ (qrmul a (x' - y')) ((x' - y' : A₀) : A)).re =
        4 * (φ (qrmul a x') (y' : A)).re := by
      simp only [Submodule.coe_add, Submodule.coe_sub, qrmul_add_right, qrmul_sub_right, map_add,
        map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        QA_form_qrmul_conj_symm_of_star_eq_self hφQA ha x' y',
        Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
      ring
    have hpara : (φ ((x' + y' : A₀) : A) ((x' + y' : A₀) : A)).re +
        (φ ((x' - y' : A₀) : A) ((x' - y' : A₀) : A)).re =
        2 * ((φ (x' : A) (x' : A)).re + (φ (y' : A) (y' : A)).re) := by
      simp only [Submodule.coe_add, Submodule.coe_sub, map_add, map_sub, LinearMap.add_apply,
        LinearMap.sub_apply, QA_conj_symm hφQA (x' : A) (y' : A),
        Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
      ring
    have hb1 : (φ (qrmul a (x' + y')) ((x' + y' : A₀) : A)).re ≤
        γ * (φ ((x' + y' : A₀) : A) ((x' + y' : A₀) : A)).re :=
      (Complex.re_le_norm _).trans (hγ φ hφ (x' + y'))
    have hb2 : -(φ (qrmul a (x' - y')) ((x' - y' : A₀) : A)).re ≤
        γ * (φ ((x' - y' : A₀) : A) ((x' - y' : A₀) : A)).re := by
      have h := (neg_le_abs _).trans
        ((QA_norm_form_qrmul_self_of_star_eq_self hφQA ha (x' - y')).symm.le.trans
          (hγ φ hφ (x' - y')))
      exact h
    have hpara_γ := congrArg (γ * ·) hpara
    linarith
  have hnorm_sum : ∀ x₁ y₁ : A₀,
      ‖φ (qrmul a x₁) (y₁ : A)‖ ≤
        (γ / 2) * ((φ (x₁ : A) (x₁ : A)).re + (φ (y₁ : A) (y₁ : A)).re) := by
    intro x₁ y₁
    let w : ℂ := φ (qrmul a x₁) (y₁ : A)
    by_cases hw : w = 0
    · change ‖w‖ ≤ _
      rw [hw, norm_zero]
      exact mul_nonneg (div_nonneg hγ0 (by norm_num))
        (add_nonneg (QA_apply_self_re_nonneg hφQA _) (QA_apply_self_re_nonneg hφQA _))
    · have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      let c : ℂ := (starRingEnd ℂ) w / (‖w‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        dsimp [c]
        rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg w), div_self hwnorm]
      have hcw : c * w = (‖w‖ : ℂ) := by
        dsimp [c]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
        exact mul_div_cancel_left₀ (‖w‖ : ℂ) (by exact_mod_cast hwnorm)
      have hstep := hre_bound (c • x₁) y₁
      have hlhs : (φ (qrmul a (c • x₁)) (y₁ : A)).re = ‖w‖ := by
        rw [qrmul_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul]
        change (c * w).re = ‖w‖
        rw [hcw, Complex.ofReal_re]
      have hrhs : (φ ((c • x₁ : A₀) : A) ((c • x₁ : A₀) : A)).re =
          (φ (x₁ : A) (x₁ : A)).re := by
        change (φ (c • (x₁ : A)) (c • (x₁ : A))).re = _
        rw [sesquilinear_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul,
          ← mul_assoc, Complex.conj_mul', hc_norm, Complex.ofReal_one, one_pow, one_mul]
      rwa [hlhs, hrhs] at hstep
  have hscale : ∀ {t : ℝ}, t ≠ 0 →
      ‖φ (qrmul a x) (y : A)‖ ≤
        (γ / 2) * (t ^ 2 * (φ (x : A) (x : A)).re + (t⁻¹) ^ 2 * (φ (y : A) (y : A)).re) := by
    intro t ht
    have hstep := hnorm_sum ((t : ℂ) • x) (((t⁻¹ : ℝ) : ℂ) • y)
    have hlhs : ‖φ (qrmul a ((t : ℂ) • x)) ((((t⁻¹ : ℝ) : ℂ) • y : A₀) : A)‖ =
        ‖φ (qrmul a x) (y : A)‖ := by
      change ‖φ (qrmul a ((t : ℂ) • x)) (((t⁻¹ : ℝ) : ℂ) • (y : A))‖ = _
      rw [qrmul_smul_right, sesquilinear_smul_right, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ ht, Complex.ofReal_one, one_mul]
    rw [hlhs, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      form_smul_self_re φ t (x : A), form_smul_self_re φ t⁻¹ (y : A)] at hstep
    exact hstep
  let sx : ℝ := Real.sqrt (φ (x : A) (x : A)).re
  let sy : ℝ := Real.sqrt (φ (y : A) (y : A)).re
  have hsx_sq : sx ^ 2 = (φ (x : A) (x : A)).re :=
    Real.sq_sqrt (QA_apply_self_re_nonneg hφQA (x : A))
  have hsy_sq : sy ^ 2 = (φ (y : A) (y : A)).re :=
    Real.sq_sqrt (QA_apply_self_re_nonneg hφQA (y : A))
  change ‖φ (qrmul a x) (y : A)‖ ≤ γ * sx * sy
  by_cases hsx : sx = 0
  · rw [hsx, mul_zero, zero_mul]
    have hcs := QA_cauchy_schwarz hφQA (x : A) (qrmul a y)
    change ‖φ (x : A) (qrmul a y)‖ ≤ sx * Real.sqrt (φ (qrmul a y) (qrmul a y)).re at hcs
    rw [hsx, zero_mul] at hcs
    rw [hφQA.2 a x y, ← ha]
    exact hcs
  · by_cases hsy : sy = 0
    · rw [hsy, mul_zero]
      have hcs := QA_cauchy_schwarz hφQA (qrmul a x) (y : A)
      change ‖φ (qrmul a x) (y : A)‖ ≤ Real.sqrt (φ (qrmul a x) (qrmul a x)).re * sy at hcs
      rwa [hsy, mul_zero] at hcs
    · have hsx_pos : 0 < sx := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsx)
      have hsy_pos : 0 < sy := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsy)
      let t : ℝ := Real.sqrt (sy / sx)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hsy_pos hsx_pos)
      have hstep := hscale (ne_of_gt ht_pos)
      have ht_sq : t ^ 2 = sy / sx := Real.sq_sqrt (le_of_lt (div_pos hsy_pos hsx_pos))
      have ht_inv_sq : (t⁻¹) ^ 2 = sx / sy := by
        rw [inv_pow, ht_sq, inv_div]
      rw [ht_sq, ht_inv_sq, ← hsx_sq, ← hsy_sq] at hstep
      have halg : (γ / 2) * (sy / sx * sx ^ 2 + sx / sy * sy ^ 2) = γ * sx * sy := by
        have h1 : sy / sx * sx ^ 2 = sx * sy := by
          rw [sq, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hsx, mul_comm]
        have h2 : sx / sy * sy ^ 2 = sx * sy := by
          rw [sq, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hsy]
        rw [h1, h2]
        ring
      rwa [halg] at hstep

/-- Remark 4.2 (`equalities`, `main.tex:549-550`): For `ℳ ⊆ ℐ_{A₀}(A)` and a symmetric `ℳ`-bounded
element `a = a*`, `‖a‖^ℳ_b = sup {|φ(a z, z)| : φ ∈ ℳ, z ∈ A₀, φ(z, z) = 1}`. -/
theorem mBoundNorm_eq_sSup_unit_of_star_eq_self [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (ha_bdd : IsMBounded (A₀ := A₀) M a) (ha : a = star a) :
    mBoundNorm (A₀ := A₀) M a =
      sSup {r : ℝ | ∃ φ ∈ M, ∃ z : A₀,
        (φ (z : A) (z : A)).re = 1 ∧ r = ‖φ (qrmul a z) (z : A)‖} := by
  let U₁ : Set ℝ := {r : ℝ | ∃ φ ∈ M, ∃ z : A₀,
    (φ (z : A) (z : A)).re = 1 ∧ r = ‖φ (qrmul a z) (z : A)‖}
  change mBoundNorm (A₀ := A₀) M a = sSup U₁
  have hU₁_bdd : BddAbove U₁ := by
    refine ⟨mBoundNorm (A₀ := A₀) M a, ?_⟩
    rintro r ⟨φ, hφ, z, hz1, rfl⟩
    have h := norm_form_qrmul_le_mBoundNorm ha_bdd hφ z z
    simpa [hz1] using h
  have hU₁_nonneg : 0 ≤ sSup U₁ := by
    apply Real.sSup_nonneg
    rintro r ⟨φ, _, z, _, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · apply mBoundNorm_le_of_bound hU₁_nonneg
    intro φ hφ x y
    refine norm_form_qrmul_le_of_star_eq_self (hM.trans IA_subset_QA) ha hU₁_nonneg ?_ hφ x y
    intro ψ hψ z
    have hψQA := (hM hψ).1
    let sz : ℝ := Real.sqrt (ψ (z : A) (z : A)).re
    have hsz_sq : sz ^ 2 = (ψ (z : A) (z : A)).re :=
      Real.sq_sqrt (QA_apply_self_re_nonneg hψQA (z : A))
    by_cases hsz : sz = 0
    · have h := norm_form_qrmul_le_mBoundNorm ha_bdd hψ z z
      change ‖ψ (qrmul a z) (z : A)‖ ≤ mBoundNorm (A₀ := A₀) M a * sz * sz at h
      rw [hsz, mul_zero] at h
      rw [← hsz_sq, hsz, zero_pow two_ne_zero, mul_zero]
      exact h
    · have hsz_pos : 0 < sz := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsz)
      let z' : A₀ := ((sz⁻¹ : ℝ) : ℂ) • z
      have hz'1 : (ψ (z' : A) (z' : A)).re = 1 := by
        change (ψ (((sz⁻¹ : ℝ) : ℂ) • (z : A)) (((sz⁻¹ : ℝ) : ℂ) • (z : A))).re = 1
        rw [form_smul_self_re ψ sz⁻¹ (z : A), ← hsz_sq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hsz)]
      have hmem : ‖ψ (qrmul a z') (z' : A)‖ ∈ U₁ := ⟨ψ, hψ, z', hz'1, rfl⟩
      have hle_sup : ‖ψ (qrmul a z') (z' : A)‖ ≤ sSup U₁ := le_csSup hU₁_bdd hmem
      have hnorm_eq : ‖ψ (qrmul a z') (z' : A)‖ =
          (sz ^ 2)⁻¹ * ‖ψ (qrmul a z) (z : A)‖ := by
        change ‖ψ (qrmul a (((sz⁻¹ : ℝ) : ℂ) • z)) (((sz⁻¹ : ℝ) : ℂ) • (z : A))‖ = _
        rw [qrmul_smul_right, sesquilinear_smul_right, map_smul, LinearMap.smul_apply,
          smul_eq_mul, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsz_pos), ← mul_assoc, ← sq, inv_pow]
      rw [hnorm_eq, hsz_sq] at hle_sup
      have hre_pos : 0 < (ψ (z : A) (z : A)).re := by
        rw [← hsz_sq]
        exact sq_pos_of_pos hsz_pos
      rwa [← div_eq_inv_mul, div_le_iff₀ hre_pos] at hle_sup
  · by_cases hU₁_emp : U₁ = ∅
    · rw [hU₁_emp, Real.sSup_empty]
      exact mBoundNorm_nonneg M a
    · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hU₁_emp) ?_
      rintro r ⟨φ, hφ, z, hz1, rfl⟩
      have h := norm_form_qrmul_le_mBoundNorm ha_bdd hφ z z
      simpa [hz1] using h

/-! ## Section 4.2: Lemma 4.3 (`prop_ equal norms`) and Remark 4.5 (`rem_cstar`) -/

/-- Lemma 4.3(i) (`prop_ equal norms`, `main.tex:560`): If `ℳ ⊆ 𝒬_{A₀}(A)` and `a ∈ A` is
`ℳ`-bounded, then `a*` is `ℳ`-bounded. -/
theorem isMBounded_star [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    IsMBounded (A₀ := A₀) M (star a) := by
  rcases ha with ⟨γ, hγ_pos, hγ⟩
  refine ⟨γ, hγ_pos, fun φ hφ x y ↦ ?_⟩
  have hφQA := hM hφ
  rw [hφQA.2 (star a) x y, star_star, QA_norm_comm hφQA, mul_right_comm]
  exact hγ φ hφ y x

/-- Equivalence of `ℳ`-boundedness of `a*` and `a` when `ℳ ⊆ 𝒬_{A₀}(A)`. -/
theorem isMBounded_star_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) {a : A} :
    IsMBounded (A₀ := A₀) M (star a) ↔ IsMBounded (A₀ := A₀) M a :=
  ⟨fun h ↦ by simpa using isMBounded_star hM h, isMBounded_star hM⟩

/-- Lemma 4.3(i) (`prop_ equal norms`, `main.tex:560`): For `ℳ ⊆ 𝒬_{A₀}(A)` and any `a ∈ A`,
`‖a*‖^ℳ_b = ‖a‖^ℳ_b`. -/
theorem mBoundNorm_star [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (a : A) :
    mBoundNorm (A₀ := A₀) M (star a) = mBoundNorm (A₀ := A₀) M a := by
  rw [mBoundNorm_def, mBoundNorm_def]
  congr 1
  ext γ
  refine and_congr_right fun _ ↦ ⟨fun h φ hφ x y ↦ ?_, fun h φ hφ x y ↦ ?_⟩
  · have hφQA := hM hφ
    have h1 := h φ hφ y x
    rw [hφQA.2 (star a) y x, star_star, QA_norm_comm hφQA, mul_right_comm] at h1
    exact h1
  · have hφQA := hM hφ
    rw [hφQA.2 (star a) x y, star_star, QA_norm_comm hφQA, mul_right_comm]
    exact h φ hφ y x

/-- Lemma 4.3(ii) (`prop_ equal norms`, `main.tex:561`): If `a, b ∈ A` are `ℳ`-bounded, then
`a + b` is `ℳ`-bounded. -/
theorem isMBounded_add [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b : A}
    (ha : IsMBounded (A₀ := A₀) M a) (hb : IsMBounded (A₀ := A₀) M b) :
    IsMBounded (A₀ := A₀) M (a + b) := by
  rcases ha with ⟨γ₁, hγ₁_pos, hγ₁⟩
  rcases hb with ⟨γ₂, hγ₂_pos, hγ₂⟩
  refine ⟨γ₁ + γ₂, add_pos hγ₁_pos hγ₂_pos, fun φ hφ x y ↦ ?_⟩
  rw [qrmul_add_left, map_add, LinearMap.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (hγ₁ φ hφ x y) (hγ₂ φ hφ x y)).trans_eq (by ring))

/-- Lemma 4.3(ii) (`prop_ equal norms`, `main.tex:561`): Triangle inequality
`‖a + b‖^ℳ_b ≤ ‖a‖^ℳ_b + ‖b‖^ℳ_b` for `ℳ`-bounded elements `a, b ∈ A`. -/
theorem mBoundNorm_add_le [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b : A}
    (ha : IsMBounded (A₀ := A₀) M a) (hb : IsMBounded (A₀ := A₀) M b) :
    mBoundNorm (A₀ := A₀) M (a + b) ≤
      mBoundNorm (A₀ := A₀) M a + mBoundNorm (A₀ := A₀) M b := by
  refine mBoundNorm_le_of_bound
    (add_nonneg (mBoundNorm_nonneg M a) (mBoundNorm_nonneg M b)) fun φ hφ x y ↦ ?_
  rw [qrmul_add_left, map_add, LinearMap.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (norm_form_qrmul_le_mBoundNorm ha hφ x y)
    (norm_form_qrmul_le_mBoundNorm hb hφ x y)).trans_eq (by ring))

/-- `0 ∈ A` is `ℳ`-bounded. -/
theorem isMBounded_zero [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    IsMBounded (A₀ := A₀) M (0 : A) := by
  refine ⟨1, one_pos, fun φ _ x y ↦ ?_⟩
  simp only [qrmul_zero_left, map_zero, LinearMap.zero_apply, norm_zero, one_mul]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `‖0‖^ℳ_b = 0`. -/
@[simp]
theorem mBoundNorm_zero [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    mBoundNorm (A₀ := A₀) M (0 : A) = 0 := by
  apply le_antisymm
  · apply mBoundNorm_le_of_bound le_rfl
    intro φ _ x y
    simp
  · exact mBoundNorm_nonneg M 0

/-- Lemma 4.3(iii) (`prop_ equal norms`, `main.tex:562`): If `a ∈ A` is `ℳ`-bounded and `c ∈ ℂ`,
then `c • a` is `ℳ`-bounded. -/
theorem isMBounded_smul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A}
    (ha : IsMBounded (A₀ := A₀) M a) (c : ℂ) :
    IsMBounded (A₀ := A₀) M (c • a) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact isMBounded_zero M
  · rcases ha with ⟨γ, hγ_pos, hγ⟩
    refine ⟨‖c‖ * γ, mul_pos (norm_pos_iff.mpr hc) hγ_pos, fun φ hφ x y ↦ ?_⟩
    rw [qrmul_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul,
      mul_assoc, mul_assoc]
    have h := mul_le_mul_of_nonneg_left (hγ φ hφ x y) (norm_nonneg c)
    simpa [mul_assoc] using h

/-- Homogeneous scaling `‖c • a‖^ℳ_b = ‖c‖ ‖a‖^ℳ_b` for an `ℳ`-bounded element `a ∈ A`. -/
theorem mBoundNorm_smul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A}
    (ha : IsMBounded (A₀ := A₀) M a) (c : ℂ) :
    mBoundNorm (A₀ := A₀) M (c • a) = ‖c‖ * mBoundNorm (A₀ := A₀) M a := by
  have hle : ∀ {d : ℂ} {b : A}, IsMBounded (A₀ := A₀) M b →
      mBoundNorm (A₀ := A₀) M (d • b) ≤ ‖d‖ * mBoundNorm (A₀ := A₀) M b := by
    intro d b hb
    apply mBoundNorm_le_of_bound (mul_nonneg (norm_nonneg d) (mBoundNorm_nonneg M b))
    intro φ hφ x y
    rw [qrmul_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul]
    have h := mul_le_mul_of_nonneg_left (norm_form_qrmul_le_mBoundNorm hb hφ x y) (norm_nonneg d)
    simpa [mul_assoc] using h
  by_cases hc : c = 0
  · simp [hc]
  · apply le_antisymm (hle ha)
    have hinv := hle (d := c⁻¹) (isMBounded_smul ha c)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc
      ‖c‖ * mBoundNorm (A₀ := A₀) M a
          ≤ ‖c‖ * (‖c‖⁻¹ * mBoundNorm (A₀ := A₀) M (c • a)) :=
            mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
      _ = mBoundNorm (A₀ := A₀) M (c • a) := mul_inv_cancel_left₀ (ne_of_gt hpos) _

/-- If `a ∈ A` is `ℳ`-bounded, then `-a` is `ℳ`-bounded. -/
theorem isMBounded_neg [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A}
    (ha : IsMBounded (A₀ := A₀) M a) :
    IsMBounded (A₀ := A₀) M (-a) := by
  simpa using isMBounded_smul ha (-1 : ℂ)

/-- `‖-a‖^ℳ_b = ‖a‖^ℳ_b`. -/
@[simp]
theorem mBoundNorm_neg [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) :
    mBoundNorm (A₀ := A₀) M (-a) = mBoundNorm (A₀ := A₀) M a := by
  rw [mBoundNorm_def, mBoundNorm_def]
  congr 1
  ext γ
  simp only [qrmul_neg_left, map_neg, LinearMap.neg_apply, norm_neg]

/-- If `a, b ∈ A` are `ℳ`-bounded, then `a - b` is `ℳ`-bounded. -/
theorem isMBounded_sub [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a b : A}
    (ha : IsMBounded (A₀ := A₀) M a) (hb : IsMBounded (A₀ := A₀) M b) :
    IsMBounded (A₀ := A₀) M (a - b) := by
  rw [sub_eq_add_neg]
  exact isMBounded_add ha (isMBounded_neg hb)

/-- When `ℳ` is sufficient, `‖a‖^ℳ_b = 0 ↔ a = 0` for any `ℳ`-bounded element `a ∈ A`. -/
theorem mBoundNorm_eq_zero_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundNorm (A₀ := A₀) M a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    apply eq_zero_of_forall_form_qrmul_eq_zero hM
    intro φ hφ x y
    have h := norm_form_qrmul_le_mBoundNorm ha hφ x y
    rw [h0, zero_mul, zero_mul, norm_le_zero_iff] at h
    exact h
  · rintro rfl
    exact mBoundNorm_zero M

/-- Lemma 4.3(iv) (`prop_ equal norms`, `main.tex:563-564`): For `ℳ ⊆ ℐ_{A₀}(A)`, if `a, b ∈ A` are
`ℳ`-bounded and `c = a ◇ b` is their weak product, then `c` is `ℳ`-bounded and
`‖c‖^ℳ_b ≤ ‖a‖^ℳ_b ‖b‖^ℳ_b`. -/
theorem mBoundNorm_le_mul_of_isWeakMul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a b c : A} (ha : IsMBounded (A₀ := A₀) M a)
    (hb : IsMBounded (A₀ := A₀) M b) (hc : IsWeakMul (A₀ := A₀) M a b c) :
    IsMBounded (A₀ := A₀) M c ∧
      mBoundNorm (A₀ := A₀) M c ≤
        mBoundNorm (A₀ := A₀) M a * mBoundNorm (A₀ := A₀) M b := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.trans IA_subset_QA
  have hstar_a : IsMBounded (A₀ := A₀) M (star a) := isMBounded_star hM_QA ha
  have hbound : ∀ φ ∈ M, ∀ x y : A₀,
      ‖φ (qrmul c x) (y : A)‖ ≤
        (mBoundNorm (A₀ := A₀) M a * mBoundNorm (A₀ := A₀) M b) *
          Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (y : A) (y : A)).re := by
    intro φ hφ x y
    rw [← hc φ hφ x y]
    have hb_le := sqrt_form_qrmul_self_le_mBoundNorm hM hb hφ x
    have ha_le := sqrt_form_qrmul_self_le_mBoundNorm hM hstar_a hφ y
    rw [mBoundNorm_star hM_QA a] at ha_le
    refine (QA_cauchy_schwarz (hM hφ).1 (qrmul b x) (qrmul (star a) y)).trans ?_
    exact (mul_le_mul hb_le ha_le (Real.sqrt_nonneg _)
      (mul_nonneg (mBoundNorm_nonneg M b) (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hprod_nonneg : 0 ≤ mBoundNorm (A₀ := A₀) M a * mBoundNorm (A₀ := A₀) M b :=
    mul_nonneg (mBoundNorm_nonneg M a) (mBoundNorm_nonneg M b)
  refine ⟨⟨mBoundNorm (A₀ := A₀) M a * mBoundNorm (A₀ := A₀) M b + 1, by linarith,
    fun φ hφ x y ↦ (hbound φ hφ x y).trans ?_⟩, mBoundNorm_le_of_bound hprod_nonneg hbound⟩
  have h1 : 0 ≤ Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (y : A) (y : A)).re :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Lemma 4.3(iv) (`prop_ equal norms`, `main.tex:563`): Weak product of two `ℳ`-bounded elements
is `ℳ`-bounded. -/
theorem isMBounded_of_isWeakMul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a b c : A} (ha : IsMBounded (A₀ := A₀) M a)
    (hb : IsMBounded (A₀ := A₀) M b) (hc : IsWeakMul (A₀ := A₀) M a b c) :
    IsMBounded (A₀ := A₀) M c :=
  (mBoundNorm_le_mul_of_isWeakMul hM ha hb hc).1

/-- Remark 4.5 (`rem_cstar`, `main.tex:575-576`): For `ℳ ⊆ ℐ_{A₀}(A)`, if `a ∈ A` is `ℳ`-bounded
and `c = a* ◇ a` is well-defined, then `‖a* ◇ a‖^ℳ_b = (‖a‖^ℳ_b)²`. -/
theorem mBoundNorm_star_weakMul_self [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a c : A} (ha : IsMBounded (A₀ := A₀) M a)
    (hc : IsWeakMul (A₀ := A₀) M (star a) a c) :
    mBoundNorm (A₀ := A₀) M c = (mBoundNorm (A₀ := A₀) M a) ^ 2 := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.trans IA_subset_QA
  rcases mBoundNorm_le_mul_of_isWeakMul hM (isMBounded_star hM_QA ha) ha hc with ⟨hc_bdd, hle⟩
  rw [mBoundNorm_star hM_QA a, ← sq] at hle
  apply le_antisymm hle
  have ha_le_sqrt : mBoundNorm (A₀ := A₀) M a ≤ Real.sqrt (mBoundNorm (A₀ := A₀) M c) := by
    refine mBoundNorm_le_of_bound (Real.sqrt_nonneg _) fun φ hφ x y ↦ ?_
    have hφQA := (hM hφ).1
    have hax : (φ (qrmul a x) (qrmul a x)).re ≤
        mBoundNorm (A₀ := A₀) M c * (φ (x : A) (x : A)).re := by
      have heq := hc φ hφ x x
      rw [star_star] at heq
      have hc_le := norm_form_qrmul_le_mBoundNorm hc_bdd hφ x x
      rw [mul_assoc, Real.mul_self_sqrt (QA_apply_self_re_nonneg hφQA _)] at hc_le
      rw [heq]; exact (Complex.re_le_norm _).trans hc_le
    have hsqrt_ax : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
        Real.sqrt (mBoundNorm (A₀ := A₀) M c) * Real.sqrt (φ (x : A) (x : A)).re := by
      rw [← Real.sqrt_mul (mBoundNorm_nonneg M c)]
      exact Real.sqrt_le_sqrt hax
    exact (QA_cauchy_schwarz hφQA (qrmul a x) (y : A)).trans
      (mul_le_mul_of_nonneg_right hsqrt_ax (Real.sqrt_nonneg _))
  have hsq := mul_self_le_mul_self (mBoundNorm_nonneg M a) ha_le_sqrt
  rwa [← sq, Real.mul_self_sqrt (mBoundNorm_nonneg M c)] at hsq

/-! ## Section 4.3: Real/Imaginary Parts, Definition 4.6, Theorem 4.8, Prop. 4.7, Remark 4.9 -/

/-- `Re(a)` is symmetric: `(Re(a))* = Re(a)` (`main.tex:583`). -/
@[simp]
theorem star_rePart (a : A) : star (rePart a) = rePart a := by
  rw [rePart_def, star_smul, star_add, star_star, add_comm,
    Complex.star_def, Complex.conj_ofReal]

/-- `Im(a)` is symmetric: `(Im(a))* = Im(a)` (`main.tex:583`). -/
@[simp]
theorem star_imPart (a : A) : star (imPart a) = imPart a := by
  rw [imPart_def, star_smul, star_sub, star_star]
  have hscalar : star (-(2⁻¹ : ℝ) * Complex.I) = -((-(2⁻¹ : ℝ) * Complex.I)) := by
    simp
  rw [hscalar, neg_smul, ← smul_neg, neg_sub]

omit [StarModule ℂ A] in
/-- Cartesian decomposition `Re(a) + i Im(a) = a` (`main.tex:583`). -/
@[simp]
theorem rePart_add_I_smul_imPart (a : A) : rePart a + Complex.I • imPart a = a := by
  rw [rePart_def, imPart_def, smul_smul]
  have hI : Complex.I * (-(2⁻¹ : ℝ) * Complex.I) = ((2⁻¹ : ℝ) : ℂ) := by
    calc
      Complex.I * (-(2⁻¹ : ℝ) * Complex.I)
          = -(((2⁻¹ : ℝ) : ℂ) * (Complex.I * Complex.I)) := by ring
      _ = ((2⁻¹ : ℝ) : ℂ) := by simp
  rw [hI, smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
  norm_num

omit [StarModule ℂ A] in
/-- If `a = a*`, then `Re(a) = a`. -/
theorem rePart_of_star_eq_self {a : A} (ha : a = star a) : rePart a = a := by
  rw [rePart_def, ← ha, ← two_smul ℂ a, smul_smul]
  norm_num

omit [StarModule ℂ A] in
/-- If `a = a*`, then `Im(a) = 0`. -/
theorem imPart_of_star_eq_self {a : A} (ha : a = star a) : imPart a = 0 := by
  rw [imPart_def, ← ha, sub_self, smul_zero]

/-- For `φ ∈ 𝒬_{A₀}(A)`, `φ(Re(a) x, x)` has real part `(φ(a x, x)).re` and imaginary part `0`. -/
theorem QA_form_qrmul_rePart [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) (x : A₀) :
    (φ (qrmul (rePart a) x) (x : A)).re = (φ (qrmul a x) (x : A)).re := by
  have hstar : φ (qrmul (star a) x) (x : A) = star (φ (qrmul a x) (x : A)) := by
    rw [hφ.2 (star a) x x, star_star, QA_conj_symm hφ]
  rw [rePart_def, qrmul_smul_left, qrmul_add_left, map_smul, map_add, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul, hstar]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.star_def, Complex.conj_re]
  ring

/-- For `φ ∈ 𝒬_{A₀}(A)`, `φ(Im(a) x, x)` has real part `(φ(a x, x)).im` and imaginary part `0`. -/
theorem QA_form_qrmul_imPart [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) (x : A₀) :
    (φ (qrmul (imPart a) x) (x : A)).re = (φ (qrmul a x) (x : A)).im := by
  have hstar : φ (qrmul (star a) x) (x : A) = star (φ (qrmul a x) (x : A)) := by
    rw [hφ.2 (star a) x x, star_star, QA_conj_symm hφ]
  rw [imPart_def, qrmul_smul_left, qrmul_sub_left, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, hstar]
  have hcoeff_re : (-(2⁻¹ : ℝ) * Complex.I).re = 0 := by simp
  have hcoeff_im : (-(2⁻¹ : ℝ) * Complex.I).im = -(2⁻¹ : ℝ) := by simp
  rw [Complex.mul_re, hcoeff_re, hcoeff_im]
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im]
  ring

/-- Definition 4.6 (`eqn_ordbdd`, `main.tex:589`): In a unital quasi \*-algebra with
`ℳ ⊆ ℐ_{A₀}(A)`, `a ∈ A_b(𝒦_ℳ)` if and only if there exists `γ ≥ 0` such that
`-γ e ≤_ℳ Re(a) ≤_ℳ γ e` and `-γ e ≤_ℳ Im(a) ≤_ℳ γ e`. -/
theorem mem_bdd_unital_iff [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    a ∈ bdd (A₀ := A₀) M ↔
      ∃ γ : ℝ, 0 ≤ γ ∧
        leM (A₀ := A₀) M (-((γ : ℂ) • (qunit A A₀ : A))) (rePart a) ∧
        leM (A₀ := A₀) M (rePart a) ((γ : ℂ) • (qunit A A₀ : A)) ∧
        leM (A₀ := A₀) M (-((γ : ℂ) • (qunit A A₀ : A))) (imPart a) ∧
        leM (A₀ := A₀) M (imPart a) ((γ : ℂ) • (qunit A A₀ : A)) := by
  have hsymm_iff : ∀ (b : A), b = star b → ∀ (γ : ℝ),
      (∀ φ ∈ M, ∀ x : A₀, |(φ (qrmul b x) (x : A)).re| ≤ γ * (φ (x : A) (x : A)).re) ↔
        (leM (A₀ := A₀) M (-((γ : ℂ) • (qunit A A₀ : A))) b ∧
          leM (A₀ := A₀) M b ((γ : ℂ) • (qunit A A₀ : A))) := by
    intro b hb γ
    have hqunit_x : ∀ x : A₀, qrmul (qunit A A₀ : A) x = (x : A) := by
      intro x
      rw [← qlmul_coe_eq_qrmul, qlmul_qunit]
    constructor
    · intro h
      refine ⟨fun φ hφ x ↦ ?_, fun φ hφ x ↦ ?_⟩
      · have hφQA := (hM hφ).1
        have h1 := (abs_le.mp (h φ hφ x)).1
        rw [sub_neg_eq_add, qrmul_add_left, qrmul_smul_left, hqunit_x, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.nonneg_iff]
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            QA_form_qrmul_self_im_of_star_eq_self hφQA hb x, QA_apply_self_im hφQA (x : A),
            mul_zero, zero_mul, add_zero]
      · have hφQA := (hM hφ).1
        have h2 := (abs_le.mp (h φ hφ x)).2
        rw [qrmul_sub_left, qrmul_smul_left, hqunit_x, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Complex.nonneg_iff]
        refine ⟨?_, ?_⟩
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          linarith
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            QA_form_qrmul_self_im_of_star_eq_self hφQA hb x, QA_apply_self_im hφQA (x : A),
            mul_zero, zero_mul, add_zero, sub_self]
    · rintro ⟨hlow, hhigh⟩ φ hφ x
      have h1 := (Complex.nonneg_iff.mp (hlow φ hφ x)).1
      have h2 := (Complex.nonneg_iff.mp (hhigh φ hφ x)).1
      rw [sub_neg_eq_add, qrmul_add_left, qrmul_smul_left, hqunit_x, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [qrmul_sub_left, qrmul_smul_left, hqunit_x, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [mem_bdd_iff, isKBounded_iff]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
  have hre := hsymm_iff (rePart a) (star_rePart a).symm γ
  have him := hsymm_iff (imPart a) (star_imPart a).symm γ
  constructor
  · intro h
    rcases hre.mp (fun φ hφ x ↦ (h φ hφ x).1) with ⟨hre1, hre2⟩
    rcases him.mp (fun φ hφ x ↦ (h φ hφ x).2) with ⟨him1, him2⟩
    exact ⟨hre1, hre2, him1, him2⟩
  · rintro ⟨hre1, hre2, him1, him2⟩ φ hφ x
    exact ⟨hre.mpr ⟨hre1, hre2⟩ φ hφ x, him.mpr ⟨him1, him2⟩ φ hφ x⟩

/-- Theorem 4.8 (`thm: simil 6.4.5`, `main.tex:606-633`): For `(A, A₀)` and `ℳ ⊆ ℐ_{A₀}(A)`,
the following four conditions on `a ∈ A` are equivalent:
- `(i)` `a ∈ A_b(𝒦_ℳ)` (`IsKBounded M a`);
- `(ii)` `a` is `ℳ`-bounded (`IsMBounded M a`);
- `(iii)` `∃ γ' > 0, ∀ φ ∈ ℳ, ∀ x ∈ A₀, φ(a x, a x) ≤ γ' φ(x, x)`;
- `(iv)` `∃ γ'' > 0, ∀ φ ∈ ℳ, ∀ x ∈ A₀, |φ(a x, x)| ≤ γ'' φ(x, x)`. -/
theorem thm_simil_6_4_5 [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    (a ∈ bdd (A₀ := A₀) M ↔ IsMBounded (A₀ := A₀) M a) ∧
    (IsMBounded (A₀ := A₀) M a ↔
      ∃ γ' : ℝ, 0 < γ' ∧ ∀ φ ∈ M, ∀ x : A₀,
        (φ (qrmul a x) (qrmul a x)).re ≤ γ' * (φ (x : A) (x : A)).re) ∧
    ((∃ γ' : ℝ, 0 < γ' ∧ ∀ φ ∈ M, ∀ x : A₀,
        (φ (qrmul a x) (qrmul a x)).re ≤ γ' * (φ (x : A) (x : A)).re) ↔
      (∃ γ'' : ℝ, 0 < γ'' ∧ ∀ φ ∈ M, ∀ x : A₀,
        ‖φ (qrmul a x) (x : A)‖ ≤ γ'' * (φ (x : A) (x : A)).re)) ∧
    ((∃ γ'' : ℝ, 0 < γ'' ∧ ∀ φ ∈ M, ∀ x : A₀,
        ‖φ (qrmul a x) (x : A)‖ ≤ γ'' * (φ (x : A) (x : A)).re) ↔
      a ∈ bdd (A₀ := A₀) M) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.trans IA_subset_QA
  have h12 : a ∈ bdd (A₀ := A₀) M → IsMBounded (A₀ := A₀) M a := by
    rintro ⟨γ, hγ0, hγ⟩
    have hre_bdd : IsMBounded (A₀ := A₀) M (rePart a) := by
      refine ⟨γ + 1, by linarith, fun φ hφ x y ↦ ?_⟩
      have h1 := norm_form_qrmul_le_of_star_eq_self hM_QA (star_rePart a).symm hγ0
        (fun ψ hψ z ↦ by
          rw [QA_norm_form_qrmul_self_of_star_eq_self (hM_QA hψ) (star_rePart a).symm z]
          exact (hγ ψ hψ z).1) hφ x y
      have h2 : 0 ≤ Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (y : A) (y : A)).re :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have him_bdd : IsMBounded (A₀ := A₀) M (imPart a) := by
      refine ⟨γ + 1, by linarith, fun φ hφ x y ↦ ?_⟩
      have h1 := norm_form_qrmul_le_of_star_eq_self hM_QA (star_imPart a).symm hγ0
        (fun ψ hψ z ↦ by
          rw [QA_norm_form_qrmul_self_of_star_eq_self (hM_QA hψ) (star_imPart a).symm z]
          exact (hγ ψ hψ z).2) hφ x y
      have h2 : 0 ≤ Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (y : A) (y : A)).re :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    rw [← rePart_add_I_smul_imPart a]
    exact isMBounded_add hre_bdd (isMBounded_smul him_bdd Complex.I)
  have h23 : IsMBounded (A₀ := A₀) M a →
      ∃ γ' : ℝ, 0 < γ' ∧ ∀ φ ∈ M, ∀ x : A₀,
        (φ (qrmul a x) (qrmul a x)).re ≤ γ' * (φ (x : A) (x : A)).re := by
    intro ha
    refine ⟨(mBoundNorm (A₀ := A₀) M a) ^ 2 + 1,
      add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos, fun φ hφ x ↦ ?_⟩
    have h1 := form_qrmul_self_le_mBoundNorm_sq hM ha hφ x
    have h2 : 0 ≤ (φ (x : A) (x : A)).re := QA_apply_self_re_nonneg (hM_QA hφ) (x : A)
    linarith
  have h34 : (∃ γ' : ℝ, 0 < γ' ∧ ∀ φ ∈ M, ∀ x : A₀,
        (φ (qrmul a x) (qrmul a x)).re ≤ γ' * (φ (x : A) (x : A)).re) →
      (∃ γ'' : ℝ, 0 < γ'' ∧ ∀ φ ∈ M, ∀ x : A₀,
        ‖φ (qrmul a x) (x : A)‖ ≤ γ'' * (φ (x : A) (x : A)).re) := by
    rintro ⟨γ', hγ'_pos, hγ'⟩
    refine ⟨Real.sqrt γ', Real.sqrt_pos.mpr hγ'_pos, fun φ hφ x ↦ ?_⟩
    have hφQA := hM_QA hφ
    have hcs := QA_cauchy_schwarz hφQA (qrmul a x) (x : A)
    have hsqrt : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
        Real.sqrt γ' * Real.sqrt (φ (x : A) (x : A)).re := by
      rw [← Real.sqrt_mul (le_of_lt hγ'_pos)]
      exact Real.sqrt_le_sqrt (hγ' φ hφ x)
    calc
      ‖φ (qrmul a x) (x : A)‖
          ≤ Real.sqrt (φ (qrmul a x) (qrmul a x)).re * Real.sqrt (φ (x : A) (x : A)).re := hcs
      _ ≤ (Real.sqrt γ' * Real.sqrt (φ (x : A) (x : A)).re) *
            Real.sqrt (φ (x : A) (x : A)).re :=
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt γ' * (φ (x : A) (x : A)).re := by
          rw [mul_assoc, Real.mul_self_sqrt (QA_apply_self_re_nonneg hφQA (x : A))]
  have h41 : (∃ γ'' : ℝ, 0 < γ'' ∧ ∀ φ ∈ M, ∀ x : A₀,
        ‖φ (qrmul a x) (x : A)‖ ≤ γ'' * (φ (x : A) (x : A)).re) →
      a ∈ bdd (A₀ := A₀) M := by
    rintro ⟨γ'', hγ''_pos, hγ''⟩
    refine ⟨γ'', le_of_lt hγ''_pos, fun φ hφ x ↦ ?_⟩
    have hφQA := hM_QA hφ
    rw [QA_form_qrmul_rePart hφQA a x, QA_form_qrmul_imPart hφQA a x]
    exact ⟨(Complex.abs_re_le_norm _).trans (hγ'' φ hφ x),
      (Complex.abs_im_le_norm _).trans (hγ'' φ hφ x)⟩
  refine ⟨⟨h12, fun h ↦ h41 (h34 (h23 h))⟩,
    ⟨h23, fun h ↦ h12 (h41 (h34 h))⟩,
    ⟨h34, fun h ↦ h23 (h12 (h41 h))⟩,
    ⟨h41, fun h ↦ h34 (h23 (h12 h))⟩⟩

/-- Equivalence of `𝒦_ℳ`-boundedness and `ℳ`-boundedness when `ℳ ⊆ ℐ_{A₀}(A)`
(Theorem 4.8, `main.tex:606-615`). -/
theorem isKBounded_iff_isMBounded [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    IsKBounded (A₀ := A₀) M a ↔ IsMBounded (A₀ := A₀) M a :=
  (thm_simil_6_4_5 hM a).1

/-- Equality `A_b(𝒦_ℳ) = A^ℳ_b` when `ℳ ⊆ ℐ_{A₀}(A)` (`main.tex:645`). -/
theorem bdd_eq_bdds [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    bdd (A₀ := A₀) M = bdds (A₀ := A₀) M := by
  ext a
  exact isKBounded_iff_isMBounded hM a

/-- Proposition 4.7(1) (`prop: simil 6.4.2`, `main.tex:597`): `A_b(𝒦_ℳ)` is closed under linear
combinations `α • a + β • b`. -/
theorem smul_add_mem_bdd [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (α β : ℂ) {a b : A}
    (ha : a ∈ bdd (A₀ := A₀) M) (hb : b ∈ bdd (A₀ := A₀) M) :
    α • a + β • b ∈ bdd (A₀ := A₀) M := by
  rw [bdd_eq_bdds hM] at ha hb ⊢
  exact isMBounded_add (isMBounded_smul ha α) (isMBounded_smul hb β)

/-- Proposition 4.7(2) (`prop: simil 6.4.2`, `main.tex:598`): `a ∈ A_b(𝒦_ℳ) ↔ a* ∈ A_b(𝒦_ℳ)`. -/
theorem star_mem_bdd_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    a ∈ bdd (A₀ := A₀) M ↔ star a ∈ bdd (A₀ := A₀) M := by
  rw [bdd_eq_bdds hM]
  exact (isMBounded_star_iff (hM.trans IA_subset_QA)).symm

/-- For `ℳ ⊆ 𝒬_{A₀}(A)`, `a ∈ A`, and `x ∈ A₀`, the module product `a x` is the weak product
`a ◇ x`. -/
theorem isWeakMul_qrmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (a : A) (x : A₀) :
    IsWeakMul (A₀ := A₀) M a (x : A) (qrmul a x) := by
  intro φ hφ y z
  have hφQA := hM hφ
  rw [← coe_subMul, ← hφQA.2 a (subMul x y) z, qrmul_subMul]

/-- Proposition 4.7(3) (right version, `prop: simil 6.4.2`, `main.tex:599`): If `a ∈ A_b(𝒦_ℳ)` and
`x ∈ A_b(𝒦_ℳ) ∩ A₀`, then `a x ∈ A_b(𝒦_ℳ)`. -/
theorem qrmul_mem_bdd [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : a ∈ bdd (A₀ := A₀) M) {x : A₀}
    (hx : (x : A) ∈ bdd (A₀ := A₀) M) :
    qrmul a x ∈ bdd (A₀ := A₀) M := by
  rw [bdd_eq_bdds hM] at ha hx ⊢
  exact isMBounded_of_isWeakMul hM ha hx (isWeakMul_qrmul (hM.trans IA_subset_QA) a x)

/-- Proposition 4.7(3) (`prop: simil 6.4.2`, `main.tex:599`): If `a ∈ A_b(𝒦_ℳ)` and
`x ∈ A_b(𝒦_ℳ) ∩ A₀`, then `x a ∈ A_b(𝒦_ℳ)`. -/
theorem qlmul_mem_bdd [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : a ∈ bdd (A₀ := A₀) M) {x : A₀}
    (hx : (x : A) ∈ bdd (A₀ := A₀) M) :
    qlmul x a ∈ bdd (A₀ := A₀) M := by
  rw [star_mem_bdd_iff hM (qlmul x a), star_qlmul]
  apply qrmul_mem_bdd hM ((star_mem_bdd_iff hM a).mp ha)
  rw [coe_subStar]
  exact (star_mem_bdd_iff hM (x : A)).mp hx

/-- Proposition 4.7(4) (`prop: simil 6.4.2`, `main.tex:600`): For `x ∈ A₀`,
`x ∈ A_b(𝒦_ℳ) ↔ x x* ∈ A_b(𝒦_ℳ)`. -/
theorem subMul_subStar_mem_bdd_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x : A₀) :
    (x : A) ∈ bdd (A₀ := A₀) M ↔ (subMul x (subStar x) : A) ∈ bdd (A₀ := A₀) M := by
  constructor
  · intro hx
    rw [coe_subMul]
    exact qrmul_mem_bdd hM hx (coe_subStar x ▸ (star_mem_bdd_iff hM (x : A)).mp hx)
  · intro hxxs
    rcases (thm_simil_6_4_5 hM (subMul x (subStar x) : A)).2.2.2.mpr hxxs with ⟨γ, hγ, h⟩
    have hxs_bdd : (subStar x : A) ∈ bdd (A₀ := A₀) M := by
      have h5 := thm_simil_6_4_5 hM (subStar x : A)
      refine h5.1.mpr (h5.2.1.mpr ⟨γ, hγ, fun φ hφ y ↦ ?_⟩)
      have hid : φ (qrmul (subStar x : A) y) (qrmul (subStar x : A) y) =
          φ (qrmul (subMul x (subStar x) : A) y) (y : A) := by
        rw [coe_subMul, ← qrmul_subMul, (hM hφ).1.2 (x : A) (subMul (subStar x) y) y,
          coe_subMul, coe_subStar]
      rw [hid]; exact (Complex.re_le_norm _).trans (h φ hφ y)
    exact (star_mem_bdd_iff hM (x : A)).mpr (coe_subStar x ▸ hxs_bdd)

/-- Proposition 4.7(5) (`prop: simil 6.4.2`, `main.tex:601`): In a unital quasi \*-algebra `(A, A₀)`
with `ℳ ⊆ ℐ_{A₀}(A)`, the identity element `e` is `ℳ`-bounded and `𝒦_ℳ`-bounded. -/
theorem isMBounded_qunit [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    IsMBounded (A₀ := A₀) M (qunit A A₀ : A) := by
  refine ⟨1, one_pos, fun φ hφ x y ↦ ?_⟩
  have hφQA := (hM hφ).1
  rw [← qlmul_coe_eq_qrmul, qlmul_qunit, one_mul]
  exact QA_cauchy_schwarz hφQA (x : A) (y : A)

/-- In a unital quasi \*-algebra `(A, A₀)` with `ℳ ⊆ ℐ_{A₀}(A)`, `e ∈ A_b(𝒦_ℳ)`. -/
theorem qunit_mem_bdd [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    (qunit A A₀ : A) ∈ bdd (A₀ := A₀) M := by
  rw [bdd_eq_bdds hM]
  exact isMBounded_qunit hM

private theorem rePart_imPart_smul (c : ℂ) (a : A) :
    rePart (c • a) = (c.re : ℂ) • rePart a - (c.im : ℂ) • imPart a ∧
    imPart (c • a) = (c.im : ℂ) • rePart a + (c.re : ℂ) • imPart a := by
  let x := (c.re : ℂ) • rePart a - (c.im : ℂ) • imPart a
  let y := (c.im : ℂ) • rePart a + (c.re : ℂ) • imPart a
  have hc1 : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by apply Complex.ext <;> simp
  have hc2 : Complex.I * (c.re : ℂ) - (c.im : ℂ) = c * Complex.I := by apply Complex.ext <;> simp
  have hca : c • a = x + Complex.I • y := by
    have h : x + Complex.I • y = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • rePart a +
        (Complex.I * (c.re : ℂ) - (c.im : ℂ)) • imPart a := by
      dsimp [x, y]; simp only [add_smul, sub_smul, smul_add]; module
    rw [h, hc1, hc2, ← smul_smul, ← smul_add, rePart_add_I_smul_imPart]
  have hstar : star (c • a) = x - Complex.I • y := by
    rw [hca, star_add, star_smul, show star x = x by simp [x], show star y = y by simp [y]]
    simp [sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [rePart_def, hstar, hca, add_add_sub_cancel, ← two_smul ℂ x, smul_smul,
      show ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
  · rw [imPart_def, hstar, hca,
      show (x + Complex.I • y) - (x - Complex.I • y) = (2 : ℂ) • (Complex.I • y) by module,
      smul_smul, smul_smul, show (-(2⁻¹ : ℝ) * Complex.I) * (2 : ℂ) * Complex.I = 1 by
        ring_nf; rw [Complex.I_sq]; norm_num, one_smul]

/-- The `ℂ`-submodule `A_b(𝒦_ℳ)` of `𝒦_ℳ`-bounded elements (`main.tex:590, 597`). -/
def bddSubmodule [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Submodule ℂ A where
  carrier := bdd (A₀ := A₀) M
  zero_mem' := ⟨0, le_rfl, fun _ _ _ ↦ by simp [rePart_def, imPart_def]⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨γ₁, hγ₁, h₁⟩; rcases hb with ⟨γ₂, hγ₂, h₂⟩
    refine ⟨γ₁ + γ₂, add_nonneg hγ₁ hγ₂, fun φ hφ x ↦ ?_⟩
    rw [show rePart (a + b) = rePart a + rePart b by
        rw [rePart_def, rePart_def, rePart_def, star_add, add_add_add_comm, smul_add],
      show imPart (a + b) = imPart a + imPart b by
        rw [imPart_def, imPart_def, imPart_def, star_add, add_sub_add_comm, smul_add],
      qrmul_add_left, qrmul_add_left, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, Complex.add_re, Complex.add_re]
    exact ⟨(abs_add_le _ _).trans (by linarith [(h₁ φ hφ x).1, (h₂ φ hφ x).1]),
      (abs_add_le _ _).trans (by linarith [(h₁ φ hφ x).2, (h₂ φ hφ x).2])⟩
  smul_mem' c {a} ha := by
    rcases ha with ⟨γ, hγ, h⟩
    refine ⟨(|c.re| + |c.im|) * γ, mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hγ,
      fun φ hφ x ↦ ?_⟩
    rcases rePart_imPart_smul c a with ⟨hre, him⟩
    have hr : ∀ (r : ℝ) (b : A), (φ (qrmul ((r : ℂ) • b) x) (x : A)).re =
        r * (φ (qrmul b x) (x : A)).re := fun r b ↦ by
      rw [qrmul_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hre, him, qrmul_sub_left, qrmul_add_left, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, Complex.sub_re, Complex.add_re, hr, hr, hr, hr]
    have hm : ∀ (r u : ℝ), |u| ≤ γ * (φ (x : A) (x : A)).re →
        |r * u| ≤ |r| * (γ * (φ (x : A) (x : A)).re) := fun r u hu ↦
      (abs_mul r u).le.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg r))
    have h1 := hm c.re _ (h φ hφ x).1; have h2 := hm c.im _ (h φ hφ x).2
    have h3 := hm c.im _ (h φ hφ x).1; have h4 := hm c.re _ (h φ hφ x).2
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩

@[simp]
theorem mem_bddSubmodule_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    a ∈ bddSubmodule (A₀ := A₀) M ↔ IsKBounded (A₀ := A₀) M a := by rfl

instance instStarBddSubmodule [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    Star (bddSubmodule (A₀ := A₀) M) where
  star a := ⟨star (a : A), mem_bddSubmodule_iff.mpr (by
    rcases mem_bddSubmodule_iff.mp a.2 with ⟨γ, hγ, h⟩
    refine ⟨γ, hγ, fun φ hφ x ↦ ?_⟩
    rw [show rePart (star (a : A)) = rePart (a : A) by
        rw [rePart_def, rePart_def, star_star, add_comm],
      show imPart (star (a : A)) = -imPart (a : A) by
        rw [imPart_def, imPart_def, star_star, ← neg_sub, smul_neg],
      qrmul_neg_left, map_neg, LinearMap.neg_apply, Complex.neg_re, abs_neg]
    exact h φ hφ x)⟩

@[simp]
theorem coe_star_bddSubmodule [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (a : bddSubmodule (A₀ := A₀) M) :
    ((star a : bddSubmodule (A₀ := A₀) M) : A) = star (a : A) := by rfl

instance instStarAddMonoidBddSubmodule [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    StarAddMonoid (bddSubmodule (A₀ := A₀) M) where
  star_involutive _ := Subtype.ext (by simp)
  star_add _ _ := Subtype.ext (by simp)

instance instStarModuleBddSubmodule [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    StarModule ℂ (bddSubmodule (A₀ := A₀) M) where
  star_smul _ _ := Subtype.ext (by simp)

/-- The submodule `A_b(𝒦_ℳ) ∩ A₀` inside `A_b(𝒦_ℳ)` (Proposition 4.7, `main.tex:596-601`). -/
def bddInterSubmodule [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    Submodule ℂ (bddSubmodule (A₀ := A₀) M) :=
  A₀.comap (bddSubmodule (A₀ := A₀) M).subtype

@[simp]
theorem mem_bddInterSubmodule_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {x : bddSubmodule (A₀ := A₀) M} :
    x ∈ bddInterSubmodule (A₀ := A₀) M ↔ (x : A) ∈ A₀ := by rfl

theorem star_mem_bddInterSubmodule [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {x : bddSubmodule (A₀ := A₀) M} (hx : x ∈ bddInterSubmodule (A₀ := A₀) M) :
    star x ∈ bddInterSubmodule (A₀ := A₀) M :=
  mem_bddInterSubmodule_iff.mpr (coe_star_bddSubmodule x ▸
    QuasiStarAlgebra.star_mem (A₀ := A₀) (mem_bddInterSubmodule_iff.mp hx))

private abbrev bddInterToA₀ [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (x : bddInterSubmodule (A₀ := A₀) M) : A₀ :=
  ⟨(x : A), mem_bddInterSubmodule_iff.mp x.2⟩

private theorem bddInterToA₀_add [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (x y : bddInterSubmodule (A₀ := A₀) M) :
    bddInterToA₀ (x + y) = bddInterToA₀ x + bddInterToA₀ y := rfl

private theorem bddInterToA₀_smul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (c : ℂ) (x : bddInterSubmodule (A₀ := A₀) M) :
    bddInterToA₀ (c • x) = c • bddInterToA₀ x := rfl

/-- Left module multiplication `x a` on `A_b(𝒦_ℳ)` by `x ∈ A_b(𝒦_ℳ) ∩ A₀` (`main.tex:596, 599`). -/
def bddLmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) :
    bddInterSubmodule (A₀ := A₀) M →ₗ[ℂ]
      bddSubmodule (A₀ := A₀) M →ₗ[ℂ] bddSubmodule (A₀ := A₀) M where
  toFun x :=
    { toFun := fun a ↦ ⟨qlmul (bddInterToA₀ x) (a : A), mem_bddSubmodule_iff.mpr
        (qlmul_mem_bdd hM (mem_bddSubmodule_iff.mp a.2) (mem_bddSubmodule_iff.mp x.1.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (qlmul_add_right _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [qlmul_smul_right]) }
  map_add' x y := LinearMap.ext fun _ ↦
    Subtype.ext (by dsimp; rw [bddInterToA₀_add, qlmul_add_left])
  map_smul' c x := LinearMap.ext fun _ ↦
    Subtype.ext (by dsimp; rw [bddInterToA₀_smul, qlmul_smul_left])

@[simp]
theorem coe_bddLmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x : bddInterSubmodule (A₀ := A₀) M)
    (a : bddSubmodule (A₀ := A₀) M) :
    ((bddLmul hM x a : bddSubmodule (A₀ := A₀) M) : A) =
      qlmul ⟨(x : A), mem_bddInterSubmodule_iff.mp x.2⟩ (a : A) := by rfl

/-- Right module multiplication `a x` on `A_b(𝒦_ℳ)` by `x ∈ A_b(𝒦_ℳ) ∩ A₀` (`main.tex:596`). -/
def bddRmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) :
    bddSubmodule (A₀ := A₀) M →ₗ[ℂ]
      bddInterSubmodule (A₀ := A₀) M →ₗ[ℂ] bddSubmodule (A₀ := A₀) M where
  toFun a :=
    { toFun := fun x ↦ ⟨qrmul (a : A) (bddInterToA₀ x), mem_bddSubmodule_iff.mpr
        (qrmul_mem_bdd hM (mem_bddSubmodule_iff.mp a.2) (mem_bddSubmodule_iff.mp x.1.2))⟩
      map_add' := fun x y ↦ Subtype.ext (by dsimp; rw [bddInterToA₀_add, qrmul_add_right])
      map_smul' := fun c x ↦ Subtype.ext (by dsimp; rw [bddInterToA₀_smul, qrmul_smul_right]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (qrmul_add_left _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [qrmul_smul_left])

@[simp]
theorem coe_bddRmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : bddSubmodule (A₀ := A₀) M)
    (x : bddInterSubmodule (A₀ := A₀) M) :
    ((bddRmul hM a x : bddSubmodule (A₀ := A₀) M) : A) =
      qrmul (a : A) ⟨(x : A), mem_bddInterSubmodule_iff.mp x.2⟩ := by rfl

theorem bddLmul_eq_bddRmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x y : bddInterSubmodule (A₀ := A₀) M) :
    bddLmul hM x (y : bddSubmodule (A₀ := A₀) M) = bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y :=
  Subtype.ext (coe_bddLmul hM x y ▸ coe_bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y ▸
    qlmul_coe_eq_qrmul (bddInterToA₀ x) (bddInterToA₀ y))

theorem bddRmul_mem_bddInterSubmodule [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x y : bddInterSubmodule (A₀ := A₀) M) :
    bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y ∈ bddInterSubmodule (A₀ := A₀) M :=
  mem_bddInterSubmodule_iff.mpr (coe_bddRmul hM _ _ ▸ qrmul_def (A₀ := A₀) _ _ ▸
    QuasiStarAlgebra.mul_mem (bddInterToA₀ x) (bddInterToA₀ y))

theorem bddLmul_bddRmul_assoc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x : bddInterSubmodule (A₀ := A₀) M)
    (a : bddSubmodule (A₀ := A₀) M) (y : bddInterSubmodule (A₀ := A₀) M) :
    bddRmul hM (bddLmul hM x a) y = bddLmul hM x (bddRmul hM a y) :=
  Subtype.ext (by simp [qlmul_qrmul_assoc])

theorem bddRmul_assoc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : bddSubmodule (A₀ := A₀) M)
    (x y : bddInterSubmodule (A₀ := A₀) M) :
    bddRmul hM a ⟨bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y,
        bddRmul_mem_bddInterSubmodule hM x y⟩ = bddRmul hM (bddRmul hM a x) y := by
  have hxy : bddInterToA₀ ⟨bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y,
      bddRmul_mem_bddInterSubmodule hM x y⟩ = subMul (bddInterToA₀ x) (bddInterToA₀ y) :=
    Subtype.ext (by rw [coe_subMul, coe_bddRmul])
  dsimp only [bddInterToA₀] at hxy
  apply Subtype.ext; rw [coe_bddRmul, hxy, qrmul_subMul, coe_bddRmul, coe_bddRmul]

theorem bddLmul_assoc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x y : bddInterSubmodule (A₀ := A₀) M)
    (a : bddSubmodule (A₀ := A₀) M) :
    bddLmul hM ⟨bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y,
        bddRmul_mem_bddInterSubmodule hM x y⟩ a = bddLmul hM x (bddLmul hM y a) := by
  have hxy : bddInterToA₀ ⟨bddRmul hM (x : bddSubmodule (A₀ := A₀) M) y,
      bddRmul_mem_bddInterSubmodule hM x y⟩ = subMul (bddInterToA₀ x) (bddInterToA₀ y) :=
    Subtype.ext (by rw [coe_subMul, coe_bddRmul])
  dsimp only [bddInterToA₀] at hxy
  apply Subtype.ext; rw [coe_bddLmul, hxy, qlmul_subMul, coe_bddLmul, coe_bddLmul]

theorem star_bddRmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : bddSubmodule (A₀ := A₀) M)
    (x : bddInterSubmodule (A₀ := A₀) M) :
    star (bddRmul hM a x) = bddLmul hM
      ⟨star (x : bddSubmodule (A₀ := A₀) M), star_mem_bddInterSubmodule x.2⟩ (star a) := by
  have hx : bddInterToA₀ ⟨star (x : bddSubmodule (A₀ := A₀) M), star_mem_bddInterSubmodule x.2⟩ =
      subStar (bddInterToA₀ x) := Subtype.ext (by rw [coe_subStar, coe_star_bddSubmodule])
  dsimp only [bddInterToA₀] at hx
  apply Subtype.ext
  rw [coe_star_bddSubmodule, coe_bddRmul, star_qrmul, coe_bddLmul, hx, coe_star_bddSubmodule]

theorem star_bddLmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (x : bddInterSubmodule (A₀ := A₀) M)
    (a : bddSubmodule (A₀ := A₀) M) :
    star (bddLmul hM x a) = bddRmul hM (star a)
      ⟨star (x : bddSubmodule (A₀ := A₀) M), star_mem_bddInterSubmodule x.2⟩ := by
  have hx : bddInterToA₀ ⟨star (x : bddSubmodule (A₀ := A₀) M), star_mem_bddInterSubmodule x.2⟩ =
      subStar (bddInterToA₀ x) := Subtype.ext (by rw [coe_subStar, coe_star_bddSubmodule])
  dsimp only [bddInterToA₀] at hx
  apply Subtype.ext
  rw [coe_star_bddSubmodule, coe_bddLmul, star_qlmul, coe_bddRmul, hx, coe_star_bddSubmodule]

/-- Proposition 4.7 (`prop: simil 6.4.2`, `main.tex:595-601`): Quasi \*-algebra structure on
`(A_b(𝒦_ℳ), A_b(𝒦_ℳ) ∩ A₀)` whenever `ℳ ⊆ ℐ_{A₀}(A)` and non-degeneracy (`main.tex:228-231`)
holds on `A_b(𝒦_ℳ) ∩ A₀`. -/
@[instance_reducible]
def quasiStarAlgebra_bdd [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀))
    (hndR : ∀ {a : bddSubmodule (A₀ := A₀) M},
      (∀ x : bddInterSubmodule (A₀ := A₀) M, bddRmul hM a x = 0) → a = 0)
    (hndL : ∀ {x : bddInterSubmodule (A₀ := A₀) M},
      (∀ a : bddSubmodule (A₀ := A₀) M, bddRmul hM a x = 0) → x = 0) :
    QuasiStarAlgebra (bddSubmodule (A₀ := A₀) M) (bddInterSubmodule (A₀ := A₀) M) where
  star_mem := star_mem_bddInterSubmodule
  lmul := bddLmul hM; rmul := bddRmul hM
  lmul_eq_rmul := bddLmul_eq_bddRmul hM; mul_mem := bddRmul_mem_bddInterSubmodule hM
  lmul_rmul_assoc := bddLmul_bddRmul_assoc hM; rmul_assoc := bddRmul_assoc hM
  star_rmul := star_bddRmul hM
  eq_zero_of_rmul_eq_zero := hndR; eq_zero_of_all_rmul_eq_zero := hndL

/-- Variant of Proposition 4.7 (`prop: simil 6.4.2`, `main.tex:595-601`): when `ℳ` is sufficient,
left non-degeneracy on `A_b(𝒦_ℳ) ∩ A₀` follows automatically, so right non-degeneracy alone
suffices for `QuasiStarAlgebra (bddSubmodule M) (bddInterSubmodule M)`. -/
@[instance_reducible]
def quasiStarAlgebra_bdd_of_sufficient [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hndR : ∀ {a : bddSubmodule (A₀ := A₀) M},
      (∀ x : bddInterSubmodule (A₀ := A₀) M, bddRmul hM.1.1 a x = 0) → a = 0) :
    QuasiStarAlgebra (bddSubmodule (A₀ := A₀) M) (bddInterSubmodule (A₀ := A₀) M) :=
  quasiStarAlgebra_bdd hM.1.1 hndR fun {x} hx ↦ by
    have hx0 : qrmul (star (x : A)) (bddInterToA₀ x) = 0 := by
      simpa [coe_bddRmul] using congrArg (fun b : bddSubmodule (A₀ := A₀) M ↦ (b : A))
        (hx (star (x : bddSubmodule (A₀ := A₀) M)))
    refine Subtype.ext (Subtype.ext (eq_zero_of_forall_form_qrmul_eq_zero hM
      ((prop_2_4_tfae hM.1.1 (x : A)).2.mpr fun φ hφ y ↦ ?_)))
    conv_lhs => arg 2; rw [← coe_subMul (bddInterToA₀ x) y]
    rw [(hM.1.1 hφ).1.2 (x : A) y (subMul (bddInterToA₀ x) y), qrmul_subMul, hx0,
      qrmul_zero_left, map_zero]

/-- Proposition 4.7 (`prop: simil 6.4.2`, `main.tex:595-602`): When `(A, A₀)` is a unital quasi
\*-algebra and `ℳ ⊆ ℐ_{A₀}(A)`, `(A_b(𝒦_ℳ), A_b(𝒦_ℳ) ∩ A₀)` is a unital quasi \*-algebra. -/
@[instance_reducible]
def unitalQuasiStarAlgebra_bdd [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    UnitalQuasiStarAlgebra (bddSubmodule (A₀ := A₀) M) (bddInterSubmodule (A₀ := A₀) M) :=
  { quasiStarAlgebra_bdd hM
      (fun {a} ha ↦ Subtype.ext (by
        simpa [coe_bddRmul] using congrArg (fun b : bddSubmodule (A₀ := A₀) M ↦ (b : A))
          (ha ⟨⟨(qunit A A₀ : A), mem_bddSubmodule_iff.mpr (qunit_mem_bdd hM)⟩,
            mem_bddInterSubmodule_iff.mpr (qunit A A₀).2⟩)))
      (fun {x} hx ↦ Subtype.ext (Subtype.ext (by
        simpa [coe_bddRmul, ← qlmul_coe_eq_qrmul] using
          congrArg (fun b : bddSubmodule (A₀ := A₀) M ↦ (b : A))
            (hx ⟨(qunit A A₀ : A), mem_bddSubmodule_iff.mpr (qunit_mem_bdd hM)⟩)))) with
    unit := ⟨⟨(qunit A A₀ : A), mem_bddSubmodule_iff.mpr (qunit_mem_bdd hM)⟩,
      mem_bddInterSubmodule_iff.mpr (qunit A A₀).2⟩
    rmul_unit := fun a ↦ Subtype.ext (by
      change ((bddRmul hM a _ : bddSubmodule (A₀ := A₀) M) : A) = (a : A)
      rw [coe_bddRmul]; exact qrmul_qunit (a : A))
    lmul_unit := fun a ↦ Subtype.ext (by
      change ((bddLmul hM _ a : bddSubmodule (A₀ := A₀) M) : A) = (a : A)
      rw [coe_bddLmul]; exact qlmul_qunit (a : A)) }

/-- Remark 4.9 (`main.tex:635-638`): For `ℳ ⊆ ℐ_{A₀}(A)` and an `ℳ`-bounded element `a ∈ A`,
`‖a‖^ℳ_b = inf {γ ≥ 0 : ∀ φ ∈ ℳ, ∀ x ∈ A₀, φ(a x, a x) ≤ γ² φ(x, x)}`. -/
theorem mBoundNorm_eq_sInf_sq [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundNorm (A₀ := A₀) M a =
      sInf {γ : ℝ | 0 ≤ γ ∧ ∀ φ ∈ M, ∀ x : A₀,
        (φ (qrmul a x) (qrmul a x)).re ≤ γ ^ 2 * (φ (x : A) (x : A)).re} := by
  let S₂ : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ ∀ φ ∈ M, ∀ x : A₀,
    (φ (qrmul a x) (qrmul a x)).re ≤ γ ^ 2 * (φ (x : A) (x : A)).re}
  have hmem : mBoundNorm (A₀ := A₀) M a ∈ S₂ :=
    ⟨mBoundNorm_nonneg M a, fun _ hφ x ↦ form_qrmul_self_le_mBoundNorm_sq hM ha hφ x⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem)
  rintro γ ⟨hγ0, hγ⟩
  refine mBoundNorm_le_of_bound hγ0 fun φ hφ x y ↦ ?_
  have hsqrt : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
      γ * Real.sqrt (φ (x : A) (x : A)).re := by
    simpa [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ0] using Real.sqrt_le_sqrt (hγ φ hφ x)
  exact (QA_cauchy_schwarz (hM hφ).1 (qrmul a x) (y : A)).trans
    (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))

/-- Remark 4.9 (`main.tex:639-641`): For `ℳ ⊆ ℐ_{A₀}(A)` and an `ℳ`-bounded element `a ∈ A`,
`‖a‖^ℳ_b = sup {φ(a x, a x)^{1/2} : φ ∈ ℳ, x ∈ A₀, φ(x, x) = 1}`. -/
theorem mBoundNorm_eq_sSup_sqrt [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundNorm (A₀ := A₀) M a =
      sSup {r : ℝ | ∃ φ ∈ M, ∃ x : A₀,
        (φ (x : A) (x : A)).re = 1 ∧ r = Real.sqrt (φ (qrmul a x) (qrmul a x)).re} := by
  let U₂ : Set ℝ := {r : ℝ | ∃ φ ∈ M, ∃ x : A₀,
    (φ (x : A) (x : A)).re = 1 ∧ r = Real.sqrt (φ (qrmul a x) (qrmul a x)).re}
  change mBoundNorm (A₀ := A₀) M a = sSup U₂
  have hU₂_bdd : BddAbove U₂ := ⟨mBoundNorm (A₀ := A₀) M a, by
    rintro r ⟨φ, hφ, x, hx1, rfl⟩
    simpa [hx1] using sqrt_form_qrmul_self_le_mBoundNorm hM ha hφ x⟩
  have hU₂_nonneg : 0 ≤ sSup U₂ :=
    Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _
  refine le_antisymm (mBoundNorm_le_of_bound hU₂_nonneg fun φ hφ x y ↦ ?_) ?_
  · have hφQA := (hM hφ).1
    let sx : ℝ := Real.sqrt (φ (x : A) (x : A)).re
    have hsx_sq : sx ^ 2 = (φ (x : A) (x : A)).re :=
      Real.sq_sqrt (QA_apply_self_re_nonneg hφQA (x : A))
    have hsqrt_le : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤ sSup U₂ * sx := by
      by_cases hsx : sx = 0
      · have h := sqrt_form_qrmul_self_le_mBoundNorm hM ha hφ x
        change Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤ mBoundNorm (A₀ := A₀) M a * sx at h
        simpa [hsx] using h
      · have hsx_pos : 0 < sx := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsx)
        let x' : A₀ := ((sx⁻¹ : ℝ) : ℂ) • x
        have hx'1 : (φ (x' : A) (x' : A)).re = 1 := by
          change (φ (((sx⁻¹ : ℝ) : ℂ) • (x : A)) (((sx⁻¹ : ℝ) : ℂ) • (x : A))).re = 1
          rw [form_smul_self_re φ sx⁻¹ (x : A), ← hsx_sq, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hsx)]
        have hle_sup : Real.sqrt (φ (qrmul a x') (qrmul a x')).re ≤ sSup U₂ :=
          le_csSup hU₂_bdd ⟨φ, hφ, x', hx'1, rfl⟩
        have hsqrt_eq : Real.sqrt (φ (qrmul a x') (qrmul a x')).re =
            sx⁻¹ * Real.sqrt (φ (qrmul a x) (qrmul a x)).re := by
          change Real.sqrt (φ (qrmul a (((sx⁻¹ : ℝ) : ℂ) • x))
            (qrmul a (((sx⁻¹ : ℝ) : ℂ) • x))).re = _
          rw [qrmul_smul_right, form_smul_self_re φ sx⁻¹ (qrmul a x),
            Real.sqrt_mul (sq_nonneg sx⁻¹), Real.sqrt_sq (le_of_lt (inv_pos.mpr hsx_pos))]
        rw [hsqrt_eq, ← div_eq_inv_mul, div_le_iff₀ hsx_pos] at hle_sup
        exact hle_sup
    exact (QA_cauchy_schwarz hφQA (qrmul a x) (y : A)).trans
      (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
  · by_cases hU₂_emp : U₂ = ∅
    · rw [hU₂_emp, Real.sSup_empty]; exact mBoundNorm_nonneg M a
    · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hU₂_emp) ?_
      rintro r ⟨φ, hφ, x, hx1, rfl⟩
      simpa [hx1] using sqrt_form_qrmul_self_le_mBoundNorm hM ha hφ x

private structure PolyWrap where poly : Polynomial ℂ
private abbrev polyEquiv : PolyWrap ≃ Polynomial ℂ :=
  ⟨PolyWrap.poly, PolyWrap.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
private noncomputable instance instPolyAddCommGroup : AddCommGroup PolyWrap :=
  Equiv.addCommGroup polyEquiv
private noncomputable instance instPolyModule : Module ℂ PolyWrap :=
  AddEquiv.module ℂ { toEquiv := polyEquiv, map_add' := fun _ _ ↦ rfl }
private noncomputable instance instPolyStarAddMonoid : StarAddMonoid PolyWrap where
  star p := ⟨p.poly.map (starRingEnd ℂ)⟩
  star_involutive p := congrArg PolyWrap.mk ((Polynomial.map_map _ _ _).trans (by
    rw [show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from RingHom.ext star_star,
      Polynomial.map_id]))
  star_add _ _ := congrArg PolyWrap.mk (Polynomial.map_add _)
private noncomputable instance instPolyStarModule : StarModule ℂ PolyWrap where
  star_smul c p := congrArg PolyWrap.mk (by
    change (c • p.poly).map _ = star c • p.poly.map _
    simp only [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, Complex.star_def])
private noncomputable def polyMul : PolyWrap →ₗ[ℂ] PolyWrap →ₗ[ℂ] PolyWrap :=
  LinearMap.mk₂ ℂ (fun a b ↦ ⟨a.poly * b.poly⟩)
    (fun _ _ _ ↦ congrArg PolyWrap.mk (add_mul _ _ _))
    (fun c a b ↦ congrArg PolyWrap.mk (smul_mul_assoc c a.poly b.poly))
    (fun _ _ _ ↦ congrArg PolyWrap.mk (mul_add _ _ _))
    (fun c a b ↦ congrArg PolyWrap.mk (mul_smul_comm c a.poly b.poly))

private theorem poly_natDegree_eq_zero_of_bdd_real {p : Polynomial ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ t : ℝ, 1 ≤ t → ‖p.eval (t : ℂ)‖ ≤ C) : p.natDegree = 0 := by
  by_contra hd; set d := p.natDegree; set B : ℝ := ∑ i ∈ Finset.range d, ‖p.coeff i‖
  have ha : 0 < ‖p.coeff d‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ hd (by simp [d, h]))
  set t : ℝ := max 1 ((B + C + 1) / ‖p.coeff d‖); have ht1 : 1 ≤ t := le_max_left _ _
  have hnt : ‖(t : ℂ)‖ = t := by simp [abs_of_nonneg (zero_le_one.trans ht1)]
  have hsum : ‖∑ i ∈ Finset.range d, p.coeff i * (t : ℂ) ^ i‖ ≤ B * t ^ (d - 1) := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul, norm_pow, hnt]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi))) (norm_nonneg _)
  have hlead := (norm_sub_le (p.eval (t : ℂ)) _).trans (add_le_add (hbdd t ht1) hsum)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_sub_cancel_left, norm_mul,
    norm_pow, hnt, show t ^ d = t * t ^ (d - 1) from by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), pow_succ']] at hlead
  change ‖p.coeff d‖ * (t * t ^ (d - 1)) ≤ C + B * t ^ (d - 1) at hlead
  nlinarith [one_le_pow₀ (n := d - 1) ht1, show B + C + 1 ≤ t * ‖p.coeff d‖ from
    (div_le_iff₀ ha).mp (le_max_right 1 _)]

private noncomputable def polyForm (t c : ℝ) : SesquilinearForm PolyWrap :=
  (c : ℂ) • LinearMap.smulRight
    (⟨⟨fun p ↦ p.poly.eval (t : ℂ), fun _ _ ↦ Polynomial.eval_add⟩, fun r p ↦
      show (r • p.poly).eval (t : ℂ) = r * p.poly.eval (t : ℂ) by
        rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]⟩ :
      PolyWrap →ₗ[ℂ] ℂ)
    (⟨⟨fun q ↦ star (q.poly.eval (t : ℂ)), fun q₁ q₂ ↦ show star ((q₁.poly + q₂.poly).eval _) =
      _ from by rw [Polynomial.eval_add, star_add]⟩, fun r q ↦ show star ((r • q.poly).eval _) =
      (starRingEnd ℂ) r * star (q.poly.eval (t : ℂ)) from by
        rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, star_mul,
          Complex.star_def, mul_comm]⟩ : PolyWrap →ₗ⋆[ℂ] ℂ)
private theorem polyForm_apply (t c : ℝ) (p q : PolyWrap) : polyForm t c p q =
    (c : ℂ) * p.poly.eval (t : ℂ) * star (q.poly.eval (t : ℂ)) := (mul_assoc _ _ _).symm
private theorem polyForm_self (t c : ℝ) (p : PolyWrap) : polyForm t c p p =
    ((c * ‖p.poly.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [polyForm_apply, mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

/-- Erratum witness for Proposition 4.7 (`prop: simil 6.4.2`, `main.tex:595-596`): even when
`ℳ ⊆ ℐ_{A₀}(A)` is sufficient, `(A_b(𝒦_ℳ), A_b(𝒦_ℳ) ∩ A₀)` can fail right non-degeneracy. -/
theorem erratum_prop_4_7_nondegenerate_counterexample :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
      (_ : StarAddMonoid A) (_ : StarModule ℂ A)
      (A₀ : Submodule ℂ A) (qsa : QuasiStarAlgebra A A₀) (M : Set (SesquilinearForm A)),
      let _ := qsa
      ∃ hM : IsSufficient (A₀ := A₀) M,
        ∃ a : bddSubmodule (A₀ := A₀) M, a ≠ 0 ∧
          ∀ x : bddInterSubmodule (A₀ := A₀) M, bddRmul hM.1.1 a x = 0 := by
  let A₀ : Submodule ℂ PolyWrap :=
    { carrier := {p | p.poly.coeff 0 = 0}
      zero_mem' := Polynomial.coeff_zero 0
      add_mem' := fun hp hq ↦ (Polynomial.coeff_add _ _ 0).trans (by rw [hp, hq, add_zero])
      smul_mem' := fun c {p} hp ↦ show (c • p.poly).coeff 0 = 0 from by
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hp, mul_zero] }
  let qsa : QuasiStarAlgebra PolyWrap A₀ :=
    { star_mem := fun hp ↦ (Polynomial.coeff_map _ _).trans (by rw [hp, map_zero])
      lmul := polyMul.comp A₀.subtype
      rmul := (polyMul.flip.comp A₀.subtype).flip
      lmul_eq_rmul := fun _ _ ↦ rfl
      mul_mem := fun x _ ↦ (Polynomial.mul_coeff_zero _ _).trans (by rw [x.2, zero_mul])
      lmul_rmul_assoc := fun _ _ _ ↦ congrArg PolyWrap.mk (mul_assoc _ _ _)
      rmul_assoc := fun _ _ _ ↦ congrArg PolyWrap.mk (mul_assoc _ _ _).symm
      star_rmul := fun a x ↦ congrArg PolyWrap.mk ((Polynomial.map_mul _).trans (mul_comm _ _))
      eq_zero_of_rmul_eq_zero := fun {a} ha ↦ congrArg PolyWrap.mk ((mul_eq_zero.mp (congrArg
        PolyWrap.poly (ha ⟨⟨Polynomial.X⟩, Polynomial.coeff_X_zero⟩))).resolve_right
          Polynomial.X_ne_zero)
      eq_zero_of_all_rmul_eq_zero := fun {x} hx ↦ Subtype.ext (congrArg PolyWrap.mk
        (one_mul (x : PolyWrap).poly ▸ congrArg PolyWrap.poly (hx ⟨1⟩))) }
  let _ := qsa
  have hqrmul (a : PolyWrap) (x : A₀) : (qrmul a x).poly = a.poly * (x : PolyWrap).poly := by
    rw [qrmul_def]; rfl
  have hstar_eval (t : ℝ) (p : Polynomial ℂ) :
      (p.map (starRingEnd ℂ)).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
    simpa [Polynomial.eval_map, Complex.star_def] using
      (Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) (t : ℂ)).symm
  let M : Set (SesquilinearForm PolyWrap) :=
    {φ | ∃ t : ℝ, 1 ≤ t ∧ ∃ c : ℝ, 0 ≤ c ∧ φ = polyForm t c}
  have hM_IA : M ⊆ IA (A₀ := A₀) := by
    rintro φ ⟨t, ht, c, hc, rfl⟩
    refine ⟨⟨fun p ↦ ?_, fun a x y ↦ ?_⟩, fun p {ε} hε ↦ ?_⟩
    · rw [polyForm_self]; exact Complex.nonneg_iff.mpr ⟨mul_nonneg hc (sq_nonneg _), rfl⟩
    · rw [polyForm_apply, polyForm_apply, hqrmul, hqrmul, Polynomial.eval_mul,
        Polynomial.eval_mul, show (star a).poly = a.poly.map (starRingEnd ℂ) from rfl,
        hstar_eval, star_mul, star_star]; ring
    · let x0 : PolyWrap := ⟨(p.poly.eval (t : ℂ) / (t : ℂ)) • Polynomial.X⟩
      refine ⟨⟨x0, show x0.poly.coeff 0 = 0 from by simp [x0]⟩, ?_⟩
      have hx0 : (p - x0).poly.eval (t : ℂ) = 0 := by
        change (p.poly - x0.poly).eval _ = 0
        simp [x0, Polynomial.smul_eq_C_mul, Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0)]
      rw [polyForm_self, hx0]; simpa using hε
  have hM : IsSufficient (A₀ := A₀) M := ⟨⟨hM_IA, by
    rintro φ ⟨t, ht, c, hc, rfl⟩ x
    refine ⟨t, ht, c * ‖(x : PolyWrap).poly.eval (t : ℂ)‖ ^ 2, mul_nonneg hc (sq_nonneg _), ?_⟩
    ext p q; rw [shiftForm_apply, polyForm_apply, polyForm_apply, hqrmul, hqrmul,
      Polynomial.eval_mul, Polynomial.eval_mul, star_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; ring⟩, fun p hp ↦ by
    have hp0 : p.poly ≠ 0 := fun h ↦ hp (congrArg PolyWrap.mk h)
    obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.range (p.poly.natDegree + 1),
        ((k + 1 : ℕ) : ℂ) ∉ p.poly.roots := by
      by_contra h; push Not at h
      have h1 := Finset.card_le_card (Finset.image_subset_iff.mpr fun k hk ↦
        Multiset.mem_toFinset.mpr (h k hk))
      rw [Finset.card_image_of_injective _ (fun _ _ e ↦ Nat.succ.inj (Nat.cast_injective e)),
        Finset.card_range] at h1
      have := (Multiset.toFinset_card_le p.poly.roots).trans p.poly.card_roots'; omega
    refine ⟨polyForm (k + 1 : ℕ) 1, ⟨(k + 1 : ℕ), by norm_num, 1, zero_le_one, rfl⟩, ?_⟩
    rw [polyForm_self, Complex.ofReal_re, one_mul]; exact sq_pos_of_pos
      (norm_pos_iff.mpr fun hr ↦ hk ((Polynomial.mem_roots hp0).mpr hr))⟩
  have hone_bdd : (⟨1⟩ : PolyWrap) ∈ bdd (A₀ := A₀) M := ⟨1, zero_le_one, fun φ hφ x ↦ by
    have hs1 : (⟨1⟩ : PolyWrap) = star ⟨1⟩ := congrArg PolyWrap.mk (Polynomial.map_one _).symm
    rw [rePart_of_star_eq_self hs1, imPart_of_star_eq_self hs1, show qrmul (⟨1⟩ : PolyWrap) x =
        (x : PolyWrap) from congrArg PolyWrap.mk (by rw [hqrmul, one_mul]), qrmul_zero_left,
      map_zero, LinearMap.zero_apply, Complex.zero_re, abs_zero, one_mul,
      abs_of_nonneg (QA_apply_self_re_nonneg (hM_IA hφ).1 _)]
    exact ⟨le_rfl, QA_apply_self_re_nonneg (hM_IA hφ).1 _⟩⟩
  refine ⟨PolyWrap, inferInstance, inferInstance, inferInstance, inferInstance, A₀, qsa, M, hM,
    ⟨⟨1⟩, hone_bdd⟩, fun h0 ↦ one_ne_zero (congrArg (fun b ↦ b.1.poly) h0), fun x ↦ ?_⟩
  rcases (thm_simil_6_4_5 hM.1.1 (x : PolyWrap)).2.1.mp
      ((thm_simil_6_4_5 hM.1.1 (x : PolyWrap)).1.mp x.1.2) with ⟨γ, _, hγ⟩
  have hb : ∀ t : ℝ, 1 ≤ t → ‖(x : PolyWrap).poly.eval (t : ℂ)‖ ≤ Real.sqrt γ := fun t ht ↦ by
    have hs := hγ (polyForm t 1) ⟨t, ht, 1, zero_le_one, rfl⟩
      ⟨⟨Polynomial.X⟩, Polynomial.coeff_X_zero⟩
    rw [polyForm_self, polyForm_self, Complex.ofReal_re, Complex.ofReal_re, one_mul, one_mul,
      hqrmul, Polynomial.eval_mul, Polynomial.eval_X, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hs
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (le_of_mul_le_mul_right hs (sq_pos_of_pos (zero_lt_one.trans_le ht))))
  rw [show x = 0 from Subtype.ext (Subtype.ext (congrArg PolyWrap.mk (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (poly_natDegree_eq_zero_of_bdd_real
      (Real.sqrt_nonneg _) hb), mem_bddInterSubmodule_iff.mp x.2, Polynomial.C_0]))), map_zero]

end Papers.arxiv_2304_05725
