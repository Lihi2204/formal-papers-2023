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

public import Papers.arxiv_2304_05725.BoundedElements

/-!
# Section 4.4: Unconditional Extended-Real Remark 4.2 (`mBoundLambda`)

This module formalizes the unconditional extended-real `ℳ`-bound quantity `Λ_a ∈ [0, ∞]`
(`mBoundLambda`, Remark 4.2 `equalities` and Remark 4.9, `main.tex:542-556, 635-641`) of
Bellomonte and Trapani (`arXiv:2304.05725`), together with its characterizations regardless of
whether `a ∈ A` is `ℳ`-bounded:
- `mBoundLambda_eq_top_iff_not_isMBounded` and `mBoundLambda_lt_top_iff_isMBounded`: finiteness
  of `Λ_a` is equivalent to `ℳ`-boundedness, and `Λ_a = ‖a‖^ℳ_b` when finite;
- `mBoundLambda_eq_iSup_unit_eq` and `mBoundLambda_eq_iSup_unit`: unit-sphere and unit-ball
  supremum characterizations;
- `mBoundLambda_eq_iSup_sqrt_eq`, `mBoundLambda_eq_iSup_sqrt`, and `mBoundLambda_eq_iInf_sq`:
  unconditional `L²` supremum and infimum characterizations;
- `mBoundLambda_eq_iSup_unit_eq_of_star_eq_self` and `mBoundLambda_eq_iSup_unit_of_star_eq_self`:
  symmetric-element supremum characterizations via polarization.
-/

public section

namespace Papers.arxiv_2304_05725

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

omit [StarAddMonoid A] [StarModule ℂ A] in
private theorem form_smul_self_re (φ : SesquilinearForm A) (t : ℝ) (a : A) :
    (φ ((t : ℂ) • a) ((t : ℂ) • a)).re = t ^ 2 * (φ a a).re := by
  rw [sesquilinear_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]

section ExtendedRemark42

open scoped ENNReal NNReal

private theorem QA_form_qrmul_eq_zero_of_left_zero [QuasiStarAlgebra A A₀]
    {φ : SesquilinearForm A} (hφ : φ ∈ QA (A₀ := A₀)) (a : A) {x : A₀}
    (hx : (φ (x : A) (x : A)).re = 0) (y : A₀) :
    φ (qrmul a x) (y : A) = 0 := by
  rw [hφ.2 a x y, ← norm_le_zero_iff]
  simpa [hx] using QA_cauchy_schwarz hφ (x : A) (qrmul (star a) y)

private theorem QA_form_qrmul_eq_zero_of_right_zero [QuasiStarAlgebra A A₀]
    {φ : SesquilinearForm A} (hφ : φ ∈ QA (A₀ := A₀)) (a : A) (x : A₀) {y : A₀}
    (hy : (φ (y : A) (y : A)).re = 0) :
    φ (qrmul a x) (y : A) = 0 := by
  rw [← norm_le_zero_iff, QA_norm_comm hφ (y : A) (qrmul a x)]
  simpa [hy] using QA_cauchy_schwarz hφ (y : A) (qrmul a x)

private theorem IA_form_qrmul_self_re_eq_zero_of_zero [QuasiStarAlgebra A A₀]
    {φ : SesquilinearForm A} (hφ : φ ∈ IA (A₀ := A₀)) (a : A) {x : A₀}
    (hx : (φ (x : A) (x : A)).re = 0) :
    (φ (qrmul a x) (qrmul a x)).re = 0 := by
  have hφQA := hφ.1
  let u : A := qrmul a x
  let s : ℝ := Real.sqrt (φ u u).re
  have hs0 : s = 0 := by
    by_contra hne
    have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
    rcases hφ.2 u (half_pos hs_pos) with ⟨y, hy⟩
    have huy : φ u (y : A) = 0 := QA_form_qrmul_eq_zero_of_left_zero hφQA a hx y
    have hre_le : (φ u u).re ≤ s * Real.sqrt (φ (u - (y : A)) (u - (y : A))).re := by
      calc
        (φ u u).re ≤ ‖φ u u‖ := Complex.re_le_norm _
        _ = ‖φ u (u - (y : A))‖ := by rw [map_sub, huy, sub_zero]
        _ ≤ s * Real.sqrt (φ (u - (y : A)) (u - (y : A))).re :=
            QA_cauchy_schwarz hφQA u (u - (y : A))
    have hsq : s ^ 2 = (φ u u).re := Real.sq_sqrt (QA_apply_self_re_nonneg hφQA u)
    nlinarith
  rw [← Real.sq_sqrt (QA_apply_self_re_nonneg hφQA u), show Real.sqrt (φ u u).re = 0 from hs0,
    zero_pow two_ne_zero]

omit [StarAddMonoid A] [StarModule ℂ A] in
private theorem unit_smul_spec (φ : SesquilinearForm A) {x : A₀}
    (hx : 0 < (φ (x : A) (x : A)).re) :
    ∃ x' : A₀, (φ (x' : A) (x' : A)).re = 1 ∧
      x = ((Real.sqrt (φ (x : A) (x : A)).re : ℝ) : ℂ) • x' := by
  let sx : ℝ := Real.sqrt (φ (x : A) (x : A)).re
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr hx
  have hsq : sx ^ 2 = (φ (x : A) (x : A)).re := Real.sq_sqrt (le_of_lt hx)
  refine ⟨((sx⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · change (φ (((sx⁻¹ : ℝ) : ℂ) • (x : A)) (((sx⁻¹ : ℝ) : ℂ) • (x : A))).re = 1
    rw [form_smul_self_re φ sx⁻¹ (x : A), ← hsq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hsx_pos))]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hsx_pos),
      Complex.ofReal_one, one_smul]

private theorem norm_qrmul_smul_real [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A) (a : A)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : A₀) :
    ‖φ (qrmul a ((s : ℂ) • x)) (((t : ℂ) • y : A₀) : A)‖ =
      s * t * ‖φ (qrmul a x) (y : A)‖ := by
  rw [qrmul_smul_right, Submodule.coe_smul_of_tower, sesquilinear_smul_right, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
  ring

/-- Remark 4.2 (`equalities`, `main.tex:545`): The extended-real `ℳ`-bound quantity
`Λ_a ∈ [0, ∞]` defined unconditionally for every `a ∈ A`. -/
noncomputable def mBoundLambda [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) :
    ℝ≥0∞ :=
  ⨅ γ ∈ {γ : ℝ≥0 | ∀ φ ∈ M, ∀ x y : A₀,
    ‖φ (qrmul a x) (y : A)‖ ≤ (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re *
      Real.sqrt (φ (y : A) (y : A)).re}, (γ : ℝ≥0∞)

theorem mBoundLambda_def [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨅ γ ∈ {γ : ℝ≥0 | ∀ φ ∈ M, ∀ x y : A₀,
        ‖φ (qrmul a x) (y : A)‖ ≤ (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re *
          Real.sqrt (φ (y : A) (y : A)).re}, (γ : ℝ≥0∞) := by rfl

/-- Any non-negative uniform bound `γ : ℝ≥0` yields `Λ_a ≤ γ`. -/
theorem mBoundLambda_le_of_bound [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A}
    (γ : ℝ≥0)
    (hγ : ∀ φ ∈ M, ∀ x y : A₀,
      ‖φ (qrmul a x) (y : A)‖ ≤ (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re *
        Real.sqrt (φ (y : A) (y : A)).re) :
    mBoundLambda (A₀ := A₀) M a ≤ (γ : ℝ≥0∞) := by
  rw [mBoundLambda_def]
  exact iInf₂_le γ hγ

/-- `Λ_a = ∞` if and only if `a` is not `ℳ`-bounded (`main.tex:555`). -/
theorem mBoundLambda_eq_top_iff_not_isMBounded [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (a : A) :
    mBoundLambda (A₀ := A₀) M a = ⊤ ↔ ¬ IsMBounded (A₀ := A₀) M a := by
  constructor
  · rintro htop ⟨γ, hγpos, hγ⟩
    have hle := lt_of_le_of_lt (mBoundLambda_le_of_bound ⟨γ, le_of_lt hγpos⟩ hγ) ENNReal.coe_lt_top
    rw [htop] at hle
    exact lt_irrefl (⊤ : ℝ≥0∞) hle
  · intro hnot
    rw [mBoundLambda_def, iInf_eq_top]
    intro γ
    rw [iInf_eq_top]
    intro hγ
    exfalso
    apply hnot
    refine ⟨(γ : ℝ) + 1, by linarith [NNReal.coe_nonneg γ], fun φ hφ x y ↦ ?_⟩
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (γ : ℝ) ≤ (γ : ℝ) + 1)
        (Real.sqrt_nonneg (φ (x : A) (x : A)).re))
      (Real.sqrt_nonneg (φ (y : A) (y : A)).re)
    exact (hγ φ hφ x y).trans hle

/-- Remark 4.2 (`main.tex:555`): `Λ_a < ∞` if and only if `a` is `ℳ`-bounded. -/
theorem mBoundLambda_lt_top_iff_isMBounded [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (a : A) :
    mBoundLambda (A₀ := A₀) M a < ⊤ ↔ IsMBounded (A₀ := A₀) M a := by
  rw [lt_top_iff_ne_top, ne_eq, mBoundLambda_eq_top_iff_not_isMBounded, not_not]

/-- Remark 4.2 (`main.tex:555-556`): For an `ℳ`-bounded element `a`, `Λ_a = ‖a‖^ℳ_b`. -/
theorem mBoundLambda_eq_ofReal_mBoundNorm [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundLambda (A₀ := A₀) M a = ENNReal.ofReal (mBoundNorm (A₀ := A₀) M a) := by
  let S : Set ℝ≥0 := {γ : ℝ≥0 | ∀ φ ∈ M, ∀ x y : A₀,
    ‖φ (qrmul a x) (y : A)‖ ≤ (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re *
      Real.sqrt (φ (y : A) (y : A)).re}
  rcases ha with ⟨γ₀, hγ₀pos, hγ₀⟩
  have hS : S.Nonempty := ⟨⟨γ₀, le_of_lt hγ₀pos⟩, hγ₀⟩
  have hnorm_eq : ((sInf S : ℝ≥0) : ℝ) = mBoundNorm (A₀ := A₀) M a := by
    rw [NNReal.coe_sInf S, mBoundNorm_def]
    congr 1
    ext r
    exact ⟨fun ⟨γ, hγ, h⟩ ↦ h ▸ ⟨NNReal.coe_nonneg γ, hγ⟩,
      fun ⟨hr0, hr⟩ ↦ ⟨⟨r, hr0⟩, hr, rfl⟩⟩
  rw [mBoundLambda_def, ← ENNReal.coe_sInf hS, ← hnorm_eq, ENNReal.ofReal_coe_nnreal]

/-- Remark 4.2 (`equalities`, `main.tex:545`): `Λ_a` is unchanged under `γ > 0`. -/
theorem mBoundLambda_eq_iInf_pos [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨅ γ ∈ {γ : ℝ≥0 | 0 < γ ∧ ∀ φ ∈ M, ∀ x y : A₀,
        ‖φ (qrmul a x) (y : A)‖ ≤ (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re *
          Real.sqrt (φ (y : A) (y : A)).re}, (γ : ℝ≥0∞) := by
  apply le_antisymm
  · exact le_iInf₂ fun γ ⟨_, hγ⟩ ↦ mBoundLambda_le_of_bound γ hγ
  · rw [mBoundLambda_def]
    refine le_iInf₂ fun γ hγ ↦ ?_
    by_cases hγpos : 0 < γ
    · exact iInf₂_le γ ⟨hγpos, hγ⟩
    · have hγ0 : γ = 0 := le_zero_iff.mp (not_lt.mp hγpos)
      subst hγ0
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      rw [ENNReal.coe_zero, zero_add]
      refine iInf₂_le ε ⟨hε, fun φ hφ x y ↦ (hγ φ hφ x y).trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (NNReal.coe_nonneg ε) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)

/-- Remark 4.2 (`equalities`, `main.tex:546`): For `ℳ ⊆ ℐ_{A₀}(A)` and any `a ∈ A`,
`Λ_a = sup {|φ(a x, y)| : φ ∈ ℳ, x, y ∈ A₀, φ(x, x) = φ(y, y) = 1}` in `[0, ∞]`. -/
theorem mBoundLambda_eq_iSup_unit_eq [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ ∈ M) (x : A₀) (_ : (φ (x : A) (x : A)).re = 1)
        (y : A₀) (_ : (φ (y : A) (y : A)).re = 1),
        ENNReal.ofReal ‖φ (qrmul a x) (y : A)‖ := by
  let U := ⨆ (φ ∈ M) (x : A₀) (_ : (φ (x : A) (x : A)).re = 1)
    (y : A₀) (_ : (φ (y : A) (y : A)).re = 1), ENNReal.ofReal ‖φ (qrmul a x) (y : A)‖
  change mBoundLambda (A₀ := A₀) M a = U
  apply le_antisymm
  · by_cases hU : U = ⊤
    · simp [hU]
    · let g : ℝ≥0 := U.toNNReal
      have hg_eq : (g : ℝ≥0∞) = U := ENNReal.coe_toNNReal hU
      rw [← hg_eq]
      refine mBoundLambda_le_of_bound g fun φ hφ x y ↦ ?_
      have hφQA := (hM hφ).1
      rcases eq_or_lt_of_le (QA_apply_self_re_nonneg hφQA (x : A)) with hx0 | hxpos
      · rw [QA_form_qrmul_eq_zero_of_left_zero hφQA a hx0.symm y, norm_zero]
        positivity
      · rcases eq_or_lt_of_le (QA_apply_self_re_nonneg hφQA (y : A)) with hy0 | hypos
        · rw [QA_form_qrmul_eq_zero_of_right_zero hφQA a x hy0.symm, norm_zero]
          positivity
        · rcases unit_smul_spec φ hxpos with ⟨x', hx'1, hx_eq⟩
          rcases unit_smul_spec φ hypos with ⟨y', hy'1, hy_eq⟩
          have hle : ‖φ (qrmul a x') (y' : A)‖ ≤ (g : ℝ) := by
            rw [← ENNReal.ofReal_le_coe, hg_eq]
            exact le_iSup₂_of_le φ hφ (le_iSup₂_of_le x' hx'1 (le_iSup₂_of_le y' hy'1 le_rfl))
          conv_lhs => rw [hx_eq, hy_eq]
          rw [norm_qrmul_smul_real φ a (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) x' y']
          have hmul := mul_le_mul_of_nonneg_left hle
            (mul_nonneg (Real.sqrt_nonneg (φ (x : A) (x : A)).re)
              (Real.sqrt_nonneg (φ (y : A) (y : A)).re))
          linarith
  · rw [mBoundLambda_def]
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun x hx1 ↦ iSup₂_le fun y hy1 ↦ le_iInf₂ fun γ hγ ↦ ?_
    rw [ENNReal.ofReal_le_coe]
    simpa [hx1, hy1] using hγ φ hφ x y

/-- Unconditional unit-ball supremum characterization for `Λ_a` (`main.tex:546`). -/
theorem mBoundLambda_eq_iSup_unit [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ ∈ M) (x : A₀) (_ : (φ (x : A) (x : A)).re ≤ 1)
        (y : A₀) (_ : (φ (y : A) (y : A)).re ≤ 1),
        ENNReal.ofReal ‖φ (qrmul a x) (y : A)‖ := by
  apply le_antisymm
  · rw [mBoundLambda_eq_iSup_unit_eq hM a]
    exact iSup₂_le fun φ hφ ↦ iSup₂_le fun x hx1 ↦ iSup₂_le fun y hy1 ↦
      le_iSup₂_of_le φ hφ (le_iSup₂_of_le x hx1.le (le_iSup₂_of_le y hy1.le le_rfl))
  · rw [mBoundLambda_def]
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun x hx1 ↦ iSup₂_le fun y hy1 ↦ le_iInf₂ fun γ hγ ↦ ?_
    rw [ENNReal.ofReal_le_coe]
    have h1 : (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re ≤ (γ : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hx1) (NNReal.coe_nonneg γ)).trans_eq
        (mul_one _)
    exact (hγ φ hφ x y).trans ((mul_le_mul h1 (Real.sqrt_le_one.mpr hy1) (Real.sqrt_nonneg _)
      (NNReal.coe_nonneg γ)).trans_eq (mul_one _))

/-- Remark 4.9 (`main.tex:639-640`): Unconditional sphere `L²` supremum for `Λ_a`. -/
theorem mBoundLambda_eq_iSup_sqrt_eq [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ ∈ M) (x : A₀) (_ : (φ (x : A) (x : A)).re = 1),
        ENNReal.ofReal (Real.sqrt (φ (qrmul a x) (qrmul a x)).re) := by
  let V := ⨆ (φ ∈ M) (x : A₀) (_ : (φ (x : A) (x : A)).re = 1),
    ENNReal.ofReal (Real.sqrt (φ (qrmul a x) (qrmul a x)).re)
  change mBoundLambda (A₀ := A₀) M a = V
  apply le_antisymm
  · by_cases hV : V = ⊤
    · simp [hV]
    · let g : ℝ≥0 := V.toNNReal
      have hg_eq : (g : ℝ≥0∞) = V := ENNReal.coe_toNNReal hV
      rw [← hg_eq]
      refine mBoundLambda_le_of_bound g fun φ hφ x y ↦ ?_
      have hφQA := (hM hφ).1
      have hsqrt_le : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
          (g : ℝ) * Real.sqrt (φ (x : A) (x : A)).re := by
        rcases eq_or_lt_of_le (QA_apply_self_re_nonneg hφQA (x : A)) with hx0 | hxpos
        · rw [IA_form_qrmul_self_re_eq_zero_of_zero (hM hφ) a hx0.symm, Real.sqrt_zero]
          positivity
        · rcases unit_smul_spec φ hxpos with ⟨x', hx'1, hx_eq⟩
          have hle : Real.sqrt (φ (qrmul a x') (qrmul a x')).re ≤ (g : ℝ) := by
            rw [← ENNReal.ofReal_le_coe, hg_eq]
            exact le_iSup₂_of_le φ hφ (le_iSup₂_of_le x' hx'1 le_rfl)
          have hsqrt_eq : Real.sqrt (φ (qrmul a x) (qrmul a x)).re =
              Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (qrmul a x') (qrmul a x')).re := by
            conv_lhs => rw [hx_eq]
            rw [qrmul_smul_right, form_smul_self_re φ _ (qrmul a x'),
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
          rw [hsqrt_eq, mul_comm]
          exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
      exact (QA_cauchy_schwarz hφQA (qrmul a x) (y : A)).trans
        (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
  · rw [mBoundLambda_def]
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun x hx1 ↦ le_iInf₂ fun γ hγ ↦ ?_
    rw [ENNReal.ofReal_le_coe]
    simpa [hx1] using sqrt_form_qrmul_self_le_of_bound hM (NNReal.coe_nonneg γ) hγ hφ x

/-- Remark 4.9 (`main.tex:639-640`): Unconditional unit-ball `L²` supremum for `Λ_a`. -/
theorem mBoundLambda_eq_iSup_sqrt [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ ∈ M) (x : A₀) (_ : (φ (x : A) (x : A)).re ≤ 1),
        ENNReal.ofReal (Real.sqrt (φ (qrmul a x) (qrmul a x)).re) := by
  apply le_antisymm
  · rw [mBoundLambda_eq_iSup_sqrt_eq hM a]
    exact iSup₂_le fun φ hφ ↦ iSup₂_le fun x hx1 ↦
      le_iSup₂_of_le φ hφ (le_iSup₂_of_le x hx1.le le_rfl)
  · rw [mBoundLambda_def]
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun x hx1 ↦ le_iInf₂ fun γ hγ ↦ ?_
    rw [ENNReal.ofReal_le_coe]
    have h1 := sqrt_form_qrmul_self_le_of_bound hM (NNReal.coe_nonneg γ) hγ hφ x
    exact h1.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hx1)
      (NNReal.coe_nonneg γ)).trans_eq (mul_one _))

/-- Remark 4.9 (`main.tex:637`): Unconditional `L²` infimum characterization for `Λ_a`. -/
theorem mBoundLambda_eq_iInf_sq [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨅ γ ∈ {γ : ℝ≥0 | ∀ φ ∈ M, ∀ x : A₀,
        (φ (qrmul a x) (qrmul a x)).re ≤ (γ : ℝ) ^ 2 * (φ (x : A) (x : A)).re},
        (γ : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf₂ fun γ hγ ↦ mBoundLambda_le_of_bound γ fun φ hφ x y ↦ ?_
    have hφQA := (hM hφ).1
    have hsqrt : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
        (γ : ℝ) * Real.sqrt (φ (x : A) (x : A)).re := by
      have h := Real.sqrt_le_sqrt (hγ φ hφ x)
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg γ)] at h
    exact (QA_cauchy_schwarz hφQA (qrmul a x) (y : A)).trans
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))
  · rw [mBoundLambda_def]
    refine le_iInf₂ fun γ hγ ↦ iInf₂_le γ fun φ hφ x ↦ ?_
    have hφQA := (hM hφ).1
    have hsqrt := sqrt_form_qrmul_self_le_of_bound hM (NNReal.coe_nonneg γ) hγ hφ x
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt
    rw [Real.mul_self_sqrt (QA_apply_self_re_nonneg hφQA _)] at hsq
    refine hsq.trans_eq ?_
    rw [mul_mul_mul_comm, ← sq, Real.mul_self_sqrt (QA_apply_self_re_nonneg hφQA _)]

/-- Remark 4.2 (`equalities`, `main.tex:549-550`): For `ℳ ⊆ ℐ_{A₀}(A)` and symmetric `a = a*`,
`Λ_a = sup {|φ(a z, z)| : φ ∈ ℳ, z ∈ A₀, φ(z, z) = 1}` in `[0, ∞]`. -/
theorem mBoundLambda_eq_iSup_unit_eq_of_star_eq_self [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : a = star a) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ ∈ M) (z : A₀) (_ : (φ (z : A) (z : A)).re = 1),
        ENNReal.ofReal ‖φ (qrmul a z) (z : A)‖ := by
  let W := ⨆ (φ ∈ M) (z : A₀) (_ : (φ (z : A) (z : A)).re = 1),
    ENNReal.ofReal ‖φ (qrmul a z) (z : A)‖
  change mBoundLambda (A₀ := A₀) M a = W
  apply le_antisymm
  · by_cases hW : W = ⊤
    · simp [hW]
    · let g : ℝ≥0 := W.toNNReal
      have hg_eq : (g : ℝ≥0∞) = W := ENNReal.coe_toNNReal hW
      rw [← hg_eq]
      refine mBoundLambda_le_of_bound g fun φ hφ x y ↦ ?_
      refine norm_form_qrmul_le_of_star_eq_self (hM.trans IA_subset_QA) ha (NNReal.coe_nonneg g)
        ?_ hφ x y
      intro ψ hψ z
      have hψQA := (hM hψ).1
      rcases eq_or_lt_of_le (QA_apply_self_re_nonneg hψQA (z : A)) with hz0 | hzpos
      · rw [QA_form_qrmul_eq_zero_of_left_zero hψQA a hz0.symm z, norm_zero, ← hz0, mul_zero]
      · rcases unit_smul_spec ψ hzpos with ⟨z', hz'1, hz_eq⟩
        have hle : ‖ψ (qrmul a z') (z' : A)‖ ≤ (g : ℝ) := by
          rw [← ENNReal.ofReal_le_coe, hg_eq]
          exact le_iSup₂_of_le ψ hψ (le_iSup₂_of_le z' hz'1 le_rfl)
        conv_lhs => rw [hz_eq]
        rw [norm_qrmul_smul_real ψ a (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) z' z',
          Real.mul_self_sqrt (le_of_lt hzpos), mul_comm (g : ℝ)]
        exact mul_le_mul_of_nonneg_left hle (le_of_lt hzpos)
  · rw [mBoundLambda_def]
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun z hz1 ↦ le_iInf₂ fun γ hγ ↦ ?_
    rw [ENNReal.ofReal_le_coe]
    simpa [hz1] using hγ φ hφ z z

/-- Remark 4.2 (`equalities`, `main.tex:549-550`): Unit-ball supremum for symmetric `a = a*`. -/
theorem mBoundLambda_eq_iSup_unit_of_star_eq_self [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : a = star a) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ ∈ M) (z : A₀) (_ : (φ (z : A) (z : A)).re ≤ 1),
        ENNReal.ofReal ‖φ (qrmul a z) (z : A)‖ := by
  apply le_antisymm
  · rw [mBoundLambda_eq_iSup_unit_eq_of_star_eq_self hM ha]
    exact iSup₂_le fun φ hφ ↦ iSup₂_le fun z hz1 ↦
      le_iSup₂_of_le φ hφ (le_iSup₂_of_le z hz1.le le_rfl)
  · rw [mBoundLambda_def]
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun z hz1 ↦ le_iInf₂ fun γ hγ ↦ ?_
    rw [ENNReal.ofReal_le_coe]
    have hz := Real.sqrt_le_one.mpr hz1
    have h1 : (γ : ℝ) * Real.sqrt (φ (z : A) (z : A)).re ≤ (γ : ℝ) :=
      (mul_le_mul_of_nonneg_left hz (NNReal.coe_nonneg γ)).trans_eq (mul_one _)
    exact (hγ φ hφ z z).trans ((mul_le_mul h1 hz (Real.sqrt_nonneg _)
      (NNReal.coe_nonneg γ)).trans_eq (mul_one _))

end ExtendedRemark42

end Papers.arxiv_2304_05725
