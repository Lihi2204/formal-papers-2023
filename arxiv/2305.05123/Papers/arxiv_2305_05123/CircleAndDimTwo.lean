module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Šemrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.DimTwoCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Standard `2 × 2` Nonexpansive Maps, Dimension Two Characterization, and Block Remark

Formalization of standard `2 × 2` nonexpansive maps on `P(ℂ²)`, their Wigner/non-injectivity
properties, Proposition 2.7, Proposition 2.8, and the block-decomposition Remark 2.9 from
Section 2 of Michiya Mori and Peter Šemrl, *"Nonexpansive and noncontractive mappings on the set
of quantum pure states"* (`arXiv:2305.05123v1`), proved under standard Lean axioms. All
declarations from `Papers.arxiv_2305_05123.DimTwoCircle` are re-exported.

## Main declarations

- `Papers.arxiv_2305_05123.stdTwoMap`, `Papers.arxiv_2305_05123.IsStandardTwoMap`,
  `Papers.arxiv_2305_05123.isNonexpansive_stdTwoMap`,
  `Papers.arxiv_2305_05123.stdTwoMap_isWignerSymmetry_of_linear`,
  `Papers.arxiv_2305_05123.stdTwoMap_isWignerSymmetry_of_conj`,
  `Papers.arxiv_2305_05123.stdTwoMap_not_inj_not_surj_of_halfCircle`:
  standard `2 × 2` nonexpansive maps (Eq. (6)) and their Wigner/non-injectivity cases.
- `Papers.arxiv_2305_05123.dim_two_nonexpansive_of_cosp_subset_range`,
  `Papers.arxiv_2305_05123.dim_two_nonexpansive_of_cospSet_subset_range` (Proposition 2.7).
- `Papers.arxiv_2305_05123.isStandardTwoMap_of_fix_stdProj` (Proposition 2.8).
- `Papers.arxiv_2305_05123.blockTopEmbed`, `Papers.arxiv_2305_05123.blockBotEmbed`,
  `Papers.arxiv_2305_05123.blockTopPureState`, `Papers.arxiv_2305_05123.blockBotPureState`,
  `Papers.arxiv_2305_05123.block_decomp_pureStateMatrix`,
  `Papers.arxiv_2305_05123.remark_additional_block_nonexpansive` (Remark 2.9).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): standard `2 × 2` maps (Section 2, Eq. (6)),
  Proposition 2.7 (dimension-two characterization), Proposition 2.8 (standard `2 × 2`
  characterization), and Remark 2.9 (block decomposition).
-/

public section

open scoped ComplexConjugate InnerProductSpace
open InnerProductSpace (rankOne rankOne_apply)
open ContinuousLinearMap PaperLib.ContinuousLinearMap PaperLib.LinearIsometryEquiv

namespace Papers.arxiv_2305_05123

/-! ### Standard `2 × 2` Nonexpansive Maps -/

section StandardTwoMaps

private lemma circle_mul_conj (c : Circle) : (c : ℂ) * conj (c : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private lemma stdProj_two_ne : stdProj 2 0 ≠ stdProj 2 1 :=
  (isOSP_stdProj 2).injective.ne (by decide)

private lemma rankOneTwoProj_ne_stdProj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z : Circle) :
    rankOneTwoProj p hp0.le hp1.le z ≠ stdProj 2 0 ∧
      rankOneTwoProj p hp0.le hp1.le z ≠ stdProj 2 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have h00 := congrArg (fun P ↦ (pureStateMatrix P 0 0).re) h
    rw [pureStateMatrix_rankOneTwoProj, rankOneTwoMatrix_apply_zero_zero, Complex.ofReal_re,
      pureStateMatrix_stdProj] at h00
    simp at h00
    linarith

/-- Standard `2 × 2` nonexpansive map `τ` induced by `g : Circle → Circle`: fixes `stdProj 2 0`
and `stdProj 2 1` and maps `rankOneTwoProj p z` to `rankOneTwoProj p (g z)` for `0 < p < 1`. -/
noncomputable def stdTwoMap (g : Circle → Circle) :
    PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2)) := by
  classical
  exact fun P ↦
    if h0 : P = stdProj 2 0 then stdProj 2 0
    else if h1 : P = stdProj 2 1 then stdProj 2 1
    else
      let spec := exists_strict_rankOneTwoProj_of_pureState_ne h0 h1
      let p := Classical.choose spec
      let hp0 := Classical.choose (Classical.choose_spec spec)
      let hp1 := Classical.choose (Classical.choose_spec (Classical.choose_spec spec))
      let z := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec)))
      rankOneTwoProj p hp0.le hp1.le (g z)

@[simp]
theorem stdTwoMap_stdProj_zero (g : Circle → Circle) :
    stdTwoMap g (stdProj 2 0) = stdProj 2 0 := by
  rw [stdTwoMap]; split_ifs <;> first | rfl | exact absurd rfl ‹_›

@[simp]
theorem stdTwoMap_stdProj_one (g : Circle → Circle) :
    stdTwoMap g (stdProj 2 1) = stdProj 2 1 := by
  rw [stdTwoMap]
  split_ifs <;> first | rfl | exact absurd rfl ‹_› |
    exact absurd ‹stdProj 2 1 = stdProj 2 0›.symm stdProj_two_ne

@[simp]
theorem stdTwoMap_rankOneTwoProj (g : Circle → Circle) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : Circle) :
    stdTwoMap g (rankOneTwoProj p hp0 hp1 z) = rankOneTwoProj p hp0 hp1 (g z) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0_pos
  · rw [rankOneTwoProj_zero, rankOneTwoProj_zero, stdTwoMap_stdProj_one]
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · rw [rankOneTwoProj_one, rankOneTwoProj_one, stdTwoMap_stdProj_zero]
  obtain ⟨hne0, hne1⟩ := rankOneTwoProj_ne_stdProj hp0_pos hp1_lt z
  rw [stdTwoMap]
  split_ifs
  · contradiction
  dsimp only
  set spec := exists_strict_rankOneTwoProj_of_pureState_ne hne0 hne1
  have h_eq := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec)))
  have hmat := congrArg pureStateMatrix h_eq
  rw [pureStateMatrix_rankOneTwoProj, pureStateMatrix_rankOneTwoProj,
    rankOneTwoMatrix_eq_iff hp0_pos hp1_lt] at hmat
  rcases hmat with ⟨hp_eq, hz_eq⟩
  exact pureStateMatrix_injective (by
    rw [pureStateMatrix_rankOneTwoProj, pureStateMatrix_rankOneTwoProj]
    exact congrArg₂ (fun a b ↦ rankOneTwoMatrix a (g b)) hp_eq.symm hz_eq.symm)

/-- Predicate characterizing standard nonexpansive maps on `P(ℂ²)`. -/
def IsStandardTwoMap
    (φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))) : Prop :=
  ∃ g : Circle → Circle, IsNonexpansive g ∧ φ = stdTwoMap g

theorem isStandardTwoMap_def
    (φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))) :
    IsStandardTwoMap φ = (∃ g : Circle → Circle, IsNonexpansive g ∧ φ = stdTwoMap g) := by rfl

@[simp]
theorem isStandardTwoMap_iff
    (φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))) :
    IsStandardTwoMap φ ↔ ∃ g : Circle → Circle, IsNonexpansive g ∧ φ = stdTwoMap g := by
  exact Iff.rfl

/-- Every `stdTwoMap g` induced by a nonexpansive map `g : Circle → Circle` is nonexpansive on
`PureState (EuclideanSpace ℂ (Fin 2))`. -/
theorem isNonexpansive_stdTwoMap {g : Circle → Circle} (hg : IsNonexpansive g) :
    IsNonexpansive (stdTwoMap g) := by
  rw [isNonexpansive_pureState_iff_re_trace]
  intro P₁ P₂
  rcases exists_rankOneTwoProj_of_pureState P₁ with ⟨p₁, hp₁0, hp₁1, z₁, rfl⟩
  rcases exists_rankOneTwoProj_of_pureState P₂ with ⟨p₂, hp₂0, hp₂1, z₂, rfl⟩
  rw [stdTwoMap_rankOneTwoProj, stdTwoMap_rankOneTwoProj, re_operatorTrace_rankOneTwoProj,
    re_operatorTrace_rankOneTwoProj]
  have hre := (isNonexpansive_circle_iff_re g).mp hg z₁ z₂
  gcongr

theorem IsStandardTwoMap.isNonexpansive
    {φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))}
    (hφ : IsStandardTwoMap φ) : IsNonexpansive φ := by
  rcases hφ with ⟨g, hg, rfl⟩
  exact isNonexpansive_stdTwoMap hg

private noncomputable def diagTwoUnitary (c : Circle) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(c : ℂ), (1 : ℂ)], by
    change Matrix.diagonal ![(c : ℂ), (1 : ℂ)] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext i <;> fin_cases i <;>
      simp [Complex.mul_conj', Complex.conj_mul']⟩

private lemma unitaryConj_diagTwoUnitary (c : Circle) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : Circle) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagTwoUnitary c))
      (rankOneTwoProj p hp0 hp1 z) = rankOneTwoProj p hp0 hp1 (c * z) := by
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv (diagTwoUnitary c)
  have h_vec : U (WithLp.toLp 2 ![(z : ℂ) * (√p : ℂ), (√(1 - p) : ℂ)]) =
      WithLp.toLp 2 ![((c * z : Circle) : ℂ) * (√p : ℂ), (√(1 - p) : ℂ)] := by
    ext i
    fin_cases i <;> simp [U, diagTwoUnitary, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.mulVec_diagonal, mul_assoc]
  refine Subtype.ext ?_
  rw [coe_unitaryConjPureState, rankOneTwoProj_def, rankOneTwoProj_def,
    coe_pureStateVec, coe_pureStateVec, unitaryConj_rankOne]
  change rankOne ℂ (U _) (U _) = _
  rw [h_vec]

theorem stdTwoMap_isWignerSymmetry_of_linear {g : Circle → Circle} {c : Circle}
    (hg : ∀ z : Circle, g z = c * z) : IsWignerSymmetry (stdTwoMap g) := by
  rw [isWignerSymmetry_iff]
  refine Or.inl ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv (diagTwoUnitary c), fun P ↦ ?_⟩
  rcases exists_rankOneTwoProj_of_pureState P with ⟨p, hp0, hp1, z, rfl⟩
  rw [stdTwoMap_rankOneTwoProj, hg z, ← unitaryConj_diagTwoUnitary c hp0 hp1 z,
    coe_unitaryConjPureState]

theorem stdTwoMap_isWignerSymmetry_of_conj {g : Circle → Circle} {c : Circle}
    (hg : ∀ z : Circle, g z = c * z⁻¹) : IsWignerSymmetry (stdTwoMap g) := by
  rw [isWignerSymmetry_iff]
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv (diagTwoUnitary c)
  refine Or.inr ⟨(coordConjEquiv 2).trans U, fun P ↦ ?_⟩
  rcases exists_rankOneTwoProj_of_pureState P with ⟨p, hp0, hp1, z, rfl⟩
  have htr : transposePureState (rankOneTwoProj p hp0 hp1 z) =
      rankOneTwoProj p hp0 hp1 z⁻¹ := pureStateMatrix_injective (by
    rw [pureStateMatrix_transposePureState, pureStateMatrix_rankOneTwoProj,
      pureStateMatrix_rankOneTwoProj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← Circle.coe_inv_eq_conj])
  have h1 := congrArg Subtype.val (transposePureState_conj_eq_antiunitaryConj
    (diagTwoUnitary c) (rankOneTwoProj p hp0 hp1 z))
  rw [htr, unitaryConj_diagTwoUnitary c hp0 hp1 z⁻¹, coe_antiunitaryConjPureState] at h1
  rw [stdTwoMap_rankOneTwoProj, hg z, ← h1]

theorem stdTwoMap_not_inj_not_surj_of_halfCircle {g : Circle → Circle} (hg : IsNonexpansive g)
    {c : Circle} (hc : ∀ z : Circle, 0 ≤ ((g z : ℂ) * conj (c : ℂ)).re) :
    ¬ Function.Injective (stdTwoMap g) ∧ ¬ Function.Surjective (stdTwoMap g) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · intro hinj
    have hnot_neg : ∀ z : Circle, c⁻¹ * g z ≠ -1 := fun z hz ↦ by
      have hre := hc z
      have heq : g z = -c := by simpa [eq_neg_iff_add_eq_zero] using congrArg (c * ·) hz
      rw [heq, Circle.coe_neg, neg_mul, Complex.neg_re, circle_mul_conj, Complex.one_re] at hre
      linarith
    let θ : Circle → ℝ := fun z ↦ Complex.arg ((c⁻¹ * g z : Circle) : ℂ)
    have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun z ↦
      ContinuousAt.comp (g := Complex.arg) (f := fun w : Circle ↦ ((c⁻¹ * g w : Circle) : ℂ))
        (Complex.continuousAt_arg (circle_ne_neg_one_mem_slitPlane (hnot_neg z)))
        ((continuous_subtype_val.comp (continuous_const.mul hg.continuous)).continuousAt (x := z))
    let F : ℝ → ℝ := fun t ↦ θ (Circle.exp t) - θ (Circle.exp (t + Real.pi))
    have hF_cont : Continuous F := (hθ_cont.comp Circle.exp.continuous).sub
      (hθ_cont.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const)))
    have hF_pi : F Real.pi = -F 0 := by
      have h2pi : Circle.exp (Real.pi + Real.pi) = Circle.exp 0 := by
        rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
      dsimp only [F]; rw [h2pi, zero_add]; ring
    obtain ⟨t, _, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, F t = 0 := by
      rcases le_total (F 0) 0 with hle | hge
      · exact intermediate_value_Icc Real.pi_pos.le hF_cont.continuousOn ⟨hle, by linarith⟩
      · exact intermediate_value_Icc' Real.pi_pos.le hF_cont.continuousOn ⟨by linarith, hge⟩
    have hg_eq : g (Circle.exp t) = g (Circle.exp (t + Real.pi)) := by
      have h1 := congrArg Circle.exp (sub_eq_zero.mp ht)
      change Circle.exp (Complex.arg ((c⁻¹ * g (Circle.exp t) : Circle) : ℂ)) =
        Circle.exp (Complex.arg ((c⁻¹ * g (Circle.exp (t + Real.pi)) : Circle) : ℂ)) at h1
      rw [Circle.exp_arg, Circle.exp_arg] at h1
      exact mul_left_cancel h1
    have hproj_eq : stdTwoMap g (rankOneTwoProj (1 / 2) hp0.le hp1.le (Circle.exp t)) =
        stdTwoMap g (rankOneTwoProj (1 / 2) hp0.le hp1.le (Circle.exp (t + Real.pi))) := by
      rw [stdTwoMap_rankOneTwoProj, stdTwoMap_rankOneTwoProj, hg_eq]
    have hmat := congrArg pureStateMatrix (hinj hproj_eq)
    rw [pureStateMatrix_rankOneTwoProj, pureStateMatrix_rankOneTwoProj] at hmat
    have hexp_eq := (rankOneTwoMatrix_eq_iff hp0 hp1 _ _).mp hmat
    have hneg : Circle.exp (t + Real.pi) = -Circle.exp t := by
      rw [Circle.exp_add, show Circle.exp Real.pi = -1 from Circle.ext (by
        rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]), mul_neg_one]
    exact Circle.neg_ne_self (Circle.exp t) (by rw [← hneg, ← hexp_eq.2])
  · intro hsurj
    rcases hsurj (rankOneTwoProj (1 / 2) hp0.le hp1.le (-c)) with ⟨P, hP⟩
    rcases exists_rankOneTwoProj_of_pureState P with ⟨p, hp0', hp1', z, rfl⟩
    rw [stdTwoMap_rankOneTwoProj] at hP
    have hmat := congrArg pureStateMatrix hP
    rw [pureStateMatrix_rankOneTwoProj, pureStateMatrix_rankOneTwoProj] at hmat
    have hz : g z = -c := ((rankOneTwoMatrix_eq_iff hp0 hp1 (-c) (g z)).mp hmat.symm).2.symm
    have hre := hc z
    rw [hz, Circle.coe_neg, neg_mul, Complex.neg_re, circle_mul_conj, Complex.one_re] at hre
    linarith

end StandardTwoMaps

/-! ### Proposition 2.8 -/

section PropTwoSeven

/-- Any nonexpansive map on `PureState (EuclideanSpace ℂ (Fin 2))` fixing `stdProj 2 0` and
`stdProj 2 1` is a standard `2 × 2` nonexpansive map. -/
theorem isStandardTwoMap_of_fix_stdProj
    {φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))}
    (hφ : IsNonexpansive φ) (h0 : φ (stdProj 2 0) = stdProj 2 0)
    (h1 : φ (stdProj 2 1) = stdProj 2 1) :
    IsStandardTwoMap φ := by
  have htr := (isNonexpansive_pureState_iff_re_trace φ).mp hφ
  have h_diag : ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle),
      ∃ w : Circle, φ (rankOneTwoProj p hp0 hp1 z) = rankOneTwoProj p hp0 hp1 w := by
    intro p hp0 hp1 z
    rcases exists_rankOneTwoProj_of_pureState (φ (rankOneTwoProj p hp0 hp1 z)) with
      ⟨q, hq0, hq1, w, hqw⟩
    have htr0 := htr (rankOneTwoProj p hp0 hp1 z) (stdProj 2 0)
    rw [h0, hqw, re_operatorTrace_rankOneTwoProj_stdProj_zero,
      re_operatorTrace_rankOneTwoProj_stdProj_zero] at htr0
    have htr1 := htr (rankOneTwoProj p hp0 hp1 z) (stdProj 2 1)
    rw [h1, hqw, re_operatorTrace_rankOneTwoProj_stdProj_one,
      re_operatorTrace_rankOneTwoProj_stdProj_one] at htr1
    have hpq : q = p := by linarith
    subst hpq
    exact ⟨w, hqw⟩
  have hp_half0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp_half1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let T : Circle → PureState (EuclideanSpace ℂ (Fin 2)) :=
    fun u ↦ rankOneTwoProj (1 / 2) hp_half0 hp_half1 u
  let g : Circle → Circle := fun u ↦ Classical.choose (h_diag hp_half0 hp_half1 u)
  have hg_spec : ∀ u : Circle, φ (T u) = T (g u) := fun u ↦
    Classical.choose_spec (h_diag hp_half0 hp_half1 u)
  have hs_half : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg_ne : IsNonexpansive g := by
    rw [isNonexpansive_circle_iff_re]
    intro u₁ u₂
    have htu := htr (T u₁) (T u₂)
    rw [hg_spec u₁, hg_spec u₂] at htu
    dsimp only [T] at htu
    rw [re_operatorTrace_rankOneTwoProj, re_operatorTrace_rankOneTwoProj, hs_half] at htu
    linarith
  refine ⟨g, hg_ne, funext fun P ↦ ?_⟩
  by_cases hP0 : P = stdProj 2 0
  · rw [hP0, h0, stdTwoMap_stdProj_zero]
  by_cases hP1 : P = stdProj 2 1
  · rw [hP1, h1, stdTwoMap_stdProj_one]
  rcases exists_strict_rankOneTwoProj_of_pureState_ne hP0 hP1 with ⟨p, hp0, hp1, z, rfl⟩
  rcases h_diag hp0.le hp1.le z with ⟨w, hw⟩
  have htz := htr (T z) (rankOneTwoProj p hp0.le hp1.le z)
  rw [hg_spec z, hw] at htz
  dsimp only [T] at htz
  rw [re_operatorTrace_rankOneTwoProj, re_operatorTrace_rankOneTwoProj, hs_half,
    circle_mul_conj, Complex.one_re] at htz
  have hs_pos : 0 < √(p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
  have hgw : g z = w := (one_le_re_mul_conj_iff (g z) w).mp (by nlinarith)
  rw [hw, ← hgw, stdTwoMap_rankOneTwoProj]

end PropTwoSeven

/-! ### Proposition 2.7 -/

section PropTwoEight

private lemma norm_inv_smul_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : H} (hu : u ≠ 0) : ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private lemma unitaryOfIsOSPFin {n : ℕ} [NeZero n]
    {Q : Fin n → PureState (EuclideanSpace ℂ (Fin n))} (hQ : IsOSP Q) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ i : Fin n, unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) (Q i) =
        stdProj n i := by
  let q : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
    Classical.choose (exists_pureStateVec (Q i))
  have hq_norm : ∀ i, ‖q i‖ = 1 := fun i ↦
    Classical.choose (Classical.choose_spec (exists_pureStateVec (Q i)))
  have hQ_eq : ∀ i, Q i = pureStateVec (q i) (hq_norm i) := fun i ↦
    Classical.choose_spec (Classical.choose_spec (exists_pureStateVec (Q i)))
  have hq_orth : Orthonormal ℂ q := by
    rw [← isOSP_pureStateVec_iff hq_norm]
    convert hQ using 1
    exact funext fun i ↦ (hQ_eq i).symm
  have hcard : Fintype.card (Fin n) = Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by simp
  let bBase := basisOfLinearIndependentOfCardEqFinrank hq_orth.linearIndependent hcard
  have hbBase_coe : ⇑bBase = q := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    bBase.toOrthonormalBasis (by rw [hbBase_coe]; exact hq_orth)
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective b.repr
  refine ⟨U, fun i ↦ ?_⟩
  rw [hU, hQ_eq i]
  refine pureStateMatrix_injective ?_
  have hbi : b i = q i := by
    dsimp [b]; rw [Module.Basis.coe_toOrthonormalBasis, hbBase_coe]
  have h1 : unitaryConjPureState b.repr (pureStateVec (q i) (hq_norm i)) =
      pureStateVec (EuclideanSpace.single i (1 : ℂ)) (by rw [PiLp.norm_single, norm_one]) := by
    refine Subtype.ext ?_
    rw [coe_unitaryConjPureState, coe_pureStateVec, unitaryConj_rankOne,
      ← hbi, b.repr_self, coe_pureStateVec]
  rw [h1, pureStateMatrix_stdProj]
  ext a b'
  rw [pureStateMatrix_pureStateVec]
  by_cases ha : a = i <;> by_cases hb' : b' = i <;>
    simp [ha, hb', Ne.symm, EuclideanSpace.single]

private lemma unitaryConjPureState_inv_cancel {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (R : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹)
      (unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) R) = R := by
  refine Subtype.ext ?_
  have hinv : Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹ =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv U).symm :=
    LinearIsometryEquiv.ext fun x ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply U x
  rw [coe_unitaryConjPureState, coe_unitaryConjPureState, hinv,
    symm_unitaryConj]

/-- Every nonexpansive map `φ` on `PureState (EuclideanSpace ℂ (Fin 2))` whose image contains a
COSP has the form `φ(P) = V (τ (U P U^*)) V^*` for `2 × 2` unitary matrices `U, V` and a
standard `2 × 2` nonexpansive map `τ`. -/
theorem dim_two_nonexpansive_of_cosp_subset_range
    {φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))}
    (hφ : IsNonexpansive φ)
    (hcosp : ∃ P : Fin 2 → PureState (EuclideanSpace ℂ (Fin 2)),
      IsCOSP P ∧ Set.range P ⊆ Set.range φ) :
    ∃ (U V : Matrix.unitaryGroup (Fin 2) ℂ)
      (τ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))),
      IsStandardTwoMap τ ∧
        ∀ P : PureState (EuclideanSpace ℂ (Fin 2)),
          φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (τ (unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) P)) := by
  rcases hcosp with ⟨P, hP_cosp, hP_range⟩
  have hP_osp : IsOSP P := ((isCOSP_iff P).mp hP_cosp).1
  let Q : Fin 2 → PureState (EuclideanSpace ℂ (Fin 2)) := fun i ↦
    Classical.choose (hP_range ⟨i, rfl⟩)
  have hQ_eq : ∀ i, φ (Q i) = P i := fun i ↦ Classical.choose_spec (hP_range ⟨i, rfl⟩)
  have hQ_osp : IsOSP Q := by
    rw [isOSP_iff]
    intro i j hij
    rw [isOrthogonal_iff_norm_sub_eq_one]
    refine le_antisymm ((Q i).2.norm_sub_le_one (Q j).2) ?_
    have hd := (isNonexpansive_iff φ).mp hφ (Q i) (Q j)
    rw [hQ_eq i, hQ_eq j, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hd
    have hPij := (isOrthogonal_iff_norm_sub_eq_one (P i) (P j)).mp ((isOSP_iff P).mp hP_osp hij)
    linarith
  obtain ⟨U, hU⟩ := unitaryOfIsOSPFin hQ_osp
  obtain ⟨Vinv, hVinv⟩ := unitaryOfIsOSPFin hP_osp
  let τ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2)) :=
    fun R ↦ unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv Vinv)
      (φ (unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹) R))
  have hτ_ne : IsNonexpansive τ :=
    (Isometry.isNonexpansive (isometry_unitaryConjPureState _)).comp
      (hφ.comp (Isometry.isNonexpansive (isometry_unitaryConjPureState _)))
  have hτ_fix : ∀ i : Fin 2, τ (stdProj 2 i) = stdProj 2 i := fun i ↦ by
    have hQi : unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹) (stdProj 2 i) =
        Q i := by rw [← hU i, unitaryConjPureState_inv_cancel]
    dsimp only [τ]
    rw [hQi, hQ_eq i, hVinv i]
  refine ⟨U, Vinv⁻¹, τ, isStandardTwoMap_of_fix_stdProj hτ_ne (hτ_fix 0) (hτ_fix 1), fun R ↦ ?_⟩
  dsimp only [τ]
  rw [unitaryConjPureState_inv_cancel U, unitaryConjPureState_inv_cancel Vinv]

theorem dim_two_nonexpansive_of_cospSet_subset_range
    {φ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))}
    (hφ : IsNonexpansive φ)
    (hcosp : ∃ T : Set (PureState (EuclideanSpace ℂ (Fin 2))),
      IsCOSPSet T ∧ T ⊆ Set.range φ) :
    ∃ (U V : Matrix.unitaryGroup (Fin 2) ℂ)
      (τ : PureState (EuclideanSpace ℂ (Fin 2)) → PureState (EuclideanSpace ℂ (Fin 2))),
      IsStandardTwoMap τ ∧
        ∀ P : PureState (EuclideanSpace ℂ (Fin 2)),
          φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (τ (unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) P)) := by
  rcases hcosp with ⟨T, hT_cosp, hT_sub⟩
  rcases (isCOSPSet_iff T).mp hT_cosp with ⟨hT_osp, hT_max⟩
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h; subst h
    exact hT_max (stdProj 2 0) (by simp)
  rcases hT_ne with ⟨P₀, hP₀⟩
  rcases exists_pureStateVec P₀ with ⟨v₀, hv₀, hP₀_eq⟩
  have hv₀_orth_ne_bot : (Submodule.span ℂ ({v₀} : Set (EuclideanSpace ℂ (Fin 2))))ᗮ ≠ ⊥ := by
    intro hbot
    have hsp : Submodule.span ℂ ({v₀} : Set (EuclideanSpace ℂ (Fin 2))) = ⊤ := by
      simpa using congrArg Submodule.orthogonal hbot
    have hfr := congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) ↦ Module.finrank ℂ S) hsp
    have hle : Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set (EuclideanSpace ℂ (Fin 2)))) ≤ 1 :=
      (finrank_span_le_card ({v₀} : Set (EuclideanSpace ℂ (Fin 2)))).trans (by simp)
    have htop : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) = 2 := by simp
    linarith
  obtain ⟨w, hw_orth, hw_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv₀_orth_ne_bot
  let R : PureState (EuclideanSpace ℂ (Fin 2)) := pureStateRay w hw_ne0
  have hR_orth : IsOrthogonal R P₀ := by
    rw [hP₀_eq, isOrthogonal_iff]
    dsimp only [R]
    rw [pureStateRay_eq_pureStateVec w hw_ne0 (norm_inv_smul_eq_one hw_ne0),
      pureStateVec_mul_eq_zero_iff (norm_inv_smul_eq_one hw_ne0) hv₀, inner_smul_left]
    have hvw : ⟪v₀, w⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw_orth v₀ (Submodule.subset_span (Set.mem_singleton v₀))
    rw [inner_eq_zero_symm.mp hvw, mul_zero]
  have hP₁ : ∃ P₁ ∈ T, ¬ IsOrthogonal R P₁ := by
    by_contra h; push Not at h; exact hT_max R h
  rcases hP₁ with ⟨P₁, hP₁, hR_not_orth⟩
  have hne : P₀ ≠ P₁ := fun heq ↦ hR_not_orth (heq ▸ hR_orth)
  let P : Fin 2 → PureState (EuclideanSpace ℂ (Fin 2)) := ![P₀, P₁]
  have hP_osp : IsOSP P := by
    rw [isOSP_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      exact (isOSPSet_iff T).mp hT_osp hP₀ hP₁ hne |
      exact (isOSPSet_iff T).mp hT_osp hP₁ hP₀ hne.symm
  have hP_cosp : IsCOSP P := by
    rw [isCOSP_iff]
    refine ⟨hP_osp, fun S hS ↦ ?_⟩
    obtain ⟨V, hV⟩ := unitaryOfIsOSPFin hP_osp
    let VS := unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V) S
    have hVS : ∀ i : Fin 2, IsOrthogonal VS (stdProj 2 i) := fun i ↦ by
      rw [← hV i, isOrthogonal_iff, coe_unitaryConjPureState, coe_unitaryConjPureState,
        ← unitaryConj_mul, (isOrthogonal_iff S (P i)).mp (hS i),
        unitaryConj_zero]
    exact ((isCOSP_iff (stdProj 2)).mp (isCOSP_stdProj 2)).2 VS hVS
  have hP_range : Set.range P ⊆ Set.range φ := by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hT_sub hP₀; exact hT_sub hP₁]
  exact dim_two_nonexpansive_of_cosp_subset_range hφ ⟨P, hP_cosp, hP_range⟩

end PropTwoEight

/-! ### Block Decomposition Remark 2.9 -/

section RemarkTwoNine

/-- Isometric embedding of `EuclideanSpace ℂ (Fin r)` into the top `r` coordinates of
`EuclideanSpace ℂ (Fin (r + m))`. -/
noncomputable def blockTopEmbed (r m : ℕ) :
    EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (r + m)) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castAddEmb m)

/-- Isometric embedding of `EuclideanSpace ℂ (Fin m)` into the bottom `m` coordinates of
`EuclideanSpace ℂ (Fin (r + m))`. -/
noncomputable def blockBotEmbed (r m : ℕ) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (r + m)) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.natAddEmb r)

theorem blockTopEmbed_def (r m : ℕ) :
    blockTopEmbed r m = LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castAddEmb m) := by rfl

theorem blockBotEmbed_def (r m : ℕ) :
    blockBotEmbed r m = LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.natAddEmb r) := by rfl

@[simp]
theorem blockTopEmbed_apply_castAdd (r m : ℕ) (v : EuclideanSpace ℂ (Fin r)) (i : Fin r) :
    blockTopEmbed r m v (Fin.castAdd m i) = v i :=
  LinearIsometry.piLpExtendByZero_apply_apply (Fin.castAddEmb m) v i

@[simp]
theorem blockTopEmbed_apply_natAdd (r m : ℕ) (v : EuclideanSpace ℂ (Fin r)) (j : Fin m) :
    blockTopEmbed r m v (Fin.natAdd r j) = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ v
  rintro ⟨i, hi⟩
  exact absurd (congrArg Fin.val hi) (Nat.ne_of_lt (i.isLt.trans_le (Nat.le_add_right r j.val)))

@[simp]
theorem blockBotEmbed_apply_natAdd (r m : ℕ) (v : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    blockBotEmbed r m v (Fin.natAdd r j) = v j :=
  LinearIsometry.piLpExtendByZero_apply_apply (Fin.natAddEmb r) v j

@[simp]
theorem blockBotEmbed_apply_castAdd (r m : ℕ) (v : EuclideanSpace ℂ (Fin m)) (i : Fin r) :
    blockBotEmbed r m v (Fin.castAdd m i) = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ v
  rintro ⟨j, hj⟩
  exact absurd (congrArg Fin.val hj) (Nat.ne_of_gt (i.isLt.trans_le (Nat.le_add_right r j.val)))

theorem inner_blockTopEmbed_blockBotEmbed (r m : ℕ) (v : EuclideanSpace ℂ (Fin r))
    (w : EuclideanSpace ℂ (Fin m)) :
    ⟪blockTopEmbed r m v, blockBotEmbed r m w⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp [RCLike.inner_apply]

private lemma embedPureState_isRankOneProjection {k n : ℕ}
    (L : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (P : PureState (EuclideanSpace ℂ (Fin k))) :
    IsRankOneProjection (L.toContinuousLinearMap ∘L P.1 ∘L L.toContinuousLinearMap.adjoint) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  convert isRankOneProjection_rankOne_self ((L.norm_map v).trans hv) using 1
  ext x
  simp only [coe_pureStateVec, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    rankOne_apply, map_smul, adjoint_inner_right]

/-- Embeds a pure state on `EuclideanSpace ℂ (Fin r)` into the top-left `r × r` block of
`EuclideanSpace ℂ (Fin (r + m))`. -/
noncomputable def blockTopPureState (r m : ℕ) (P : PureState (EuclideanSpace ℂ (Fin r))) :
    PureState (EuclideanSpace ℂ (Fin (r + m))) :=
  ⟨(blockTopEmbed r m).toContinuousLinearMap ∘L P.1 ∘L
    (blockTopEmbed r m).toContinuousLinearMap.adjoint,
    embedPureState_isRankOneProjection (blockTopEmbed r m) P⟩

/-- Embeds a pure state on `EuclideanSpace ℂ (Fin m)` into the bottom-right `m × m` block of
`EuclideanSpace ℂ (Fin (r + m))`. -/
noncomputable def blockBotPureState (r m : ℕ) (P : PureState (EuclideanSpace ℂ (Fin m))) :
    PureState (EuclideanSpace ℂ (Fin (r + m))) :=
  ⟨(blockBotEmbed r m).toContinuousLinearMap ∘L P.1 ∘L
    (blockBotEmbed r m).toContinuousLinearMap.adjoint,
    embedPureState_isRankOneProjection (blockBotEmbed r m) P⟩

theorem blockTopPureState_pureStateVec (r m : ℕ) {v : EuclideanSpace ℂ (Fin r)} (hv : ‖v‖ = 1) :
    blockTopPureState r m (pureStateVec v hv) =
      pureStateVec (blockTopEmbed r m v) (((blockTopEmbed r m).norm_map v).trans hv) :=
  Subtype.ext (by
    ext x; simp only [blockTopPureState, coe_pureStateVec, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, rankOne_apply, map_smul, adjoint_inner_right])

theorem blockBotPureState_pureStateVec (r m : ℕ) {v : EuclideanSpace ℂ (Fin m)} (hv : ‖v‖ = 1) :
    blockBotPureState r m (pureStateVec v hv) =
      pureStateVec (blockBotEmbed r m v) (((blockBotEmbed r m).norm_map v).trans hv) :=
  Subtype.ext (by
    ext x; simp only [blockBotPureState, coe_pureStateVec, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, rankOne_apply, map_smul, adjoint_inner_right])

@[simp]
theorem pureStateMatrix_blockTopPureState_castAdd (r m : ℕ)
    (P : PureState (EuclideanSpace ℂ (Fin r))) (i j : Fin r) :
    pureStateMatrix (blockTopPureState r m P) (Fin.castAdd m i) (Fin.castAdd m j) =
      pureStateMatrix P i j := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [blockTopPureState_pureStateVec, pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec]
  simp

@[simp]
theorem pureStateMatrix_blockTopPureState_natAdd_left (r m : ℕ)
    (P : PureState (EuclideanSpace ℂ (Fin r))) (i : Fin m) (k : Fin (r + m)) :
    pureStateMatrix (blockTopPureState r m P) (Fin.natAdd r i) k = 0 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [blockTopPureState_pureStateVec, pureStateMatrix_pureStateVec]
  simp

@[simp]
theorem pureStateMatrix_blockTopPureState_natAdd_right (r m : ℕ)
    (P : PureState (EuclideanSpace ℂ (Fin r))) (k : Fin (r + m)) (j : Fin m) :
    pureStateMatrix (blockTopPureState r m P) k (Fin.natAdd r j) = 0 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [blockTopPureState_pureStateVec, pureStateMatrix_pureStateVec]
  simp

@[simp]
theorem pureStateMatrix_blockBotPureState_natAdd (r m : ℕ)
    (P : PureState (EuclideanSpace ℂ (Fin m))) (i j : Fin m) :
    pureStateMatrix (blockBotPureState r m P) (Fin.natAdd r i) (Fin.natAdd r j) =
      pureStateMatrix P i j := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [blockBotPureState_pureStateVec, pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec]
  simp

@[simp]
theorem pureStateMatrix_blockBotPureState_castAdd_left (r m : ℕ)
    (P : PureState (EuclideanSpace ℂ (Fin m))) (i : Fin r) (k : Fin (r + m)) :
    pureStateMatrix (blockBotPureState r m P) (Fin.castAdd m i) k = 0 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [blockBotPureState_pureStateVec, pureStateMatrix_pureStateVec]
  simp

@[simp]
theorem pureStateMatrix_blockBotPureState_castAdd_right (r m : ℕ)
    (P : PureState (EuclideanSpace ℂ (Fin m))) (k : Fin (r + m)) (j : Fin r) :
    pureStateMatrix (blockBotPureState r m P) k (Fin.castAdd m j) = 0 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [blockBotPureState_pureStateVec, pureStateMatrix_pureStateVec]
  simp

private lemma block_coord_mul_conj {k : ℕ} (u : EuclideanSpace ℂ (Fin k))
    (P : PureState (EuclideanSpace ℂ (Fin k))) (hP : ∀ hu : u ≠ 0, P = pureStateRay u hu)
    (i j : Fin k) :
    u.ofLp i * conj (u.ofLp j) = ((‖u‖ ^ 2 : ℝ) : ℂ) * pureStateMatrix P i j := by
  by_cases h : u = 0
  · have hui : u.ofLp i = 0 := congrArg (fun x : EuclideanSpace ℂ (Fin k) ↦ x.ofLp i) h
    rw [hui, zero_mul, h, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul]
  · have hvn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    rw [hP h, pureStateRay_eq_pureStateVec u h (norm_inv_smul_eq_one h),
      pureStateMatrix_pureStateVec]
    dsimp only
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    push_cast
    field_simp [hvn]

/-- Block decomposition of a pure state matrix on `ℂ^{r+m}` into top-left `λ P₁` and
bottom-right `(1 - λ) P₂` blocks (`0 ≤ λ ≤ 1`). -/
theorem block_decomp_pureStateMatrix {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (P : PureState (EuclideanSpace ℂ (Fin (r + m)))) :
    ∃ (lam : ℝ) (_ : 0 ≤ lam) (_ : lam ≤ 1)
      (P₁ : PureState (EuclideanSpace ℂ (Fin r)))
      (P₂ : PureState (EuclideanSpace ℂ (Fin m))),
      (∀ i j : Fin r,
        pureStateMatrix P (Fin.castAdd m i) (Fin.castAdd m j) = lam * pureStateMatrix P₁ i j) ∧
      (∀ i j : Fin m,
        pureStateMatrix P (Fin.natAdd r i) (Fin.natAdd r j) =
          (1 - lam) * pureStateMatrix P₂ i j) := by
  classical
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  let v₁ : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 fun i ↦ v (Fin.castAdd m i)
  let v₂ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun j ↦ v (Fin.natAdd r j)
  have hv_split : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_add] at h1
    rw [EuclideanSpace.norm_sq_eq v₁, EuclideanSpace.norm_sq_eq v₂]
    exact h1.symm
  let lam : ℝ := ‖v₁‖ ^ 2
  have h1lam : ‖v₂‖ ^ 2 = 1 - lam := by dsimp [lam]; linarith
  refine ⟨lam, sq_nonneg _, by nlinarith [sq_nonneg ‖v₂‖],
    (if h : v₁ = 0 then stdProj r ⟨0, hr⟩ else pureStateRay v₁ h),
    (if h : v₂ = 0 then stdProj m ⟨0, hm⟩ else pureStateRay v₂ h),
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [pureStateMatrix_pureStateVec]
    exact block_coord_mul_conj v₁ _ (fun _ ↦ by split_ifs <;> [contradiction; rfl]) i j
  · rw [pureStateMatrix_pureStateVec, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← h1lam]
    exact block_coord_mul_conj v₂ _ (fun _ ↦ by split_ifs <;> [contradiction; rfl]) i j

private lemma norm_inner_extendByZero_sq {k n : ℕ} (f : Fin k ↪ Fin n)
    {u : EuclideanSpace ℂ (Fin k)} (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ (Fin n)) (lam : ℝ)
    (hblock : ∀ i j : Fin k, v.ofLp (f i) * conj (v.ofLp (f j)) =
      (lam : ℂ) * (u.ofLp i * conj (u.ofLp j))) :
    ‖⟪LinearIsometry.piLpExtendByZero 2 ℂ ℂ f u, v⟫_ℂ‖ ^ 2 = lam := by
  have h_in : ⟪LinearIsometry.piLpExtendByZero 2 ℂ ℂ f u, v⟫_ℂ =
      ∑ i : Fin k, conj (u.ofLp i) * v.ofLp (f i) := by
    rw [PiLp.inner_apply]
    have hrest : ∀ j : Fin n, j ∉ Finset.univ.map f →
        inner ℂ ((LinearIsometry.piLpExtendByZero 2 ℂ ℂ f u).ofLp j) (v.ofLp j) = 0 := by
      intro j hj
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero
        (fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)) u, inner_zero_left]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (fun j _ hj ↦ hrest j hj),
      Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only; rw [LinearIsometry.piLpExtendByZero_apply_apply, RCLike.inner_apply, mul_comm]
  have hc : ((‖⟪LinearIsometry.piLpExtendByZero 2 ℂ ℂ f u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = (lam : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', h_in, map_sum, Finset.sum_mul_sum]
    have hterm : ∀ i j : Fin k,
        (conj (u.ofLp i) * v.ofLp (f i)) * conj (conj (u.ofLp j) * v.ofLp (f j)) =
        (lam : ℂ) * (u.ofLp i * conj (u.ofLp j)) * (conj (u.ofLp i) * u.ofLp j) := fun i j ↦ by
      simp only [map_mul, Complex.conj_conj]
      calc conj (u.ofLp i) * v.ofLp (f i) * (u.ofLp j * conj (v.ofLp (f j)))
          = (v.ofLp (f i) * conj (v.ofLp (f j))) * (conj (u.ofLp i) * u.ofLp j) := by ring
        _ = (lam : ℂ) * (u.ofLp i * conj (u.ofLp j)) * (conj (u.ofLp i) * u.ofLp j) := by
            rw [hblock i j]
    have hu_sum : (∑ i : Fin k, u.ofLp i * conj (u.ofLp i)) = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h1
      have h2 : (∑ i : Fin k, u.ofLp i * conj (u.ofLp i)) =
          ((∑ i : Fin k, ‖u.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h2, ← h1, Complex.ofReal_one]
    calc ∑ i : Fin k, ∑ j : Fin k,
            (conj (u.ofLp i) * v.ofLp (f i)) * conj (conj (u.ofLp j) * v.ofLp (f j))
        = ∑ i : Fin k, ∑ j : Fin k,
            (lam : ℂ) * (u.ofLp i * conj (u.ofLp j)) * (conj (u.ofLp i) * u.ofLp j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (lam : ℂ) * (∑ i : Fin k, u.ofLp i * conj (u.ofLp i)) *
            (∑ j : Fin k, u.ofLp j * conj (u.ofLp j)) := by
          symm; rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (lam : ℂ) := by rw [hu_sum, mul_one, mul_one]
  exact Complex.ofReal_injective hc

/-- Under the block-decomposition assumptions `R₁ = lam * P₁` and `R₂ = (1 - lam) * P₂`,
nonexpansiveness preserves the diagonal blocks `(lam * Q₁, (1 - lam) * Q₂)` of `φ P`. -/
theorem remark_additional_block_nonexpansive {r m : ℕ}
    {φ : PureState (EuclideanSpace ℂ (Fin (r + m))) →
      PureState (EuclideanSpace ℂ (Fin (r + m)))}
    (hφ : IsNonexpansive φ) {P : PureState (EuclideanSpace ℂ (Fin (r + m)))} {lam : ℝ}
    {P₁ Q₁ : PureState (EuclideanSpace ℂ (Fin r))}
    {P₂ Q₂ : PureState (EuclideanSpace ℂ (Fin m))}
    (htop : ∀ i j : Fin r,
      pureStateMatrix P (Fin.castAdd m i) (Fin.castAdd m j) = lam * pureStateMatrix P₁ i j)
    (hbot : ∀ i j : Fin m,
      pureStateMatrix P (Fin.natAdd r i) (Fin.natAdd r j) = (1 - lam) * pureStateMatrix P₂ i j)
    (hφ1 : φ (blockTopPureState r m P₁) = blockTopPureState r m Q₁)
    (hφ2 : φ (blockBotPureState r m P₂) = blockBotPureState r m Q₂) :
    (∀ i j : Fin r,
      pureStateMatrix (φ P) (Fin.castAdd m i) (Fin.castAdd m j) = lam * pureStateMatrix Q₁ i j) ∧
    (∀ i j : Fin m,
      pureStateMatrix (φ P) (Fin.natAdd r i) (Fin.natAdd r j) =
        (1 - lam) * pureStateMatrix Q₂ i j) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rcases exists_pureStateVec P₁ with ⟨u₁, hu₁, rfl⟩
  rcases exists_pureStateVec P₂ with ⟨u₂, hu₂, rfl⟩
  rcases exists_pureStateVec Q₁ with ⟨w₁, hw₁, rfl⟩
  rcases exists_pureStateVec Q₂ with ⟨w₂, hw₂, rfl⟩
  rcases exists_pureStateVec (φ (pureStateVec v hv)) with ⟨y, hy, hy_eq⟩
  have htr_top_in : ‖⟪blockTopEmbed r m u₁, v⟫_ℂ‖ ^ 2 = lam :=
    norm_inner_extendByZero_sq (Fin.castAddEmb m) hu₁ v lam fun i j ↦ by
      simpa [pureStateMatrix_pureStateVec] using htop i j
  have htr_bot_in : ‖⟪blockBotEmbed r m u₂, v⟫_ℂ‖ ^ 2 = 1 - lam :=
    norm_inner_extendByZero_sq (Fin.natAddEmb r) hu₂ v (1 - lam) fun i j ↦ by
      simpa [pureStateMatrix_pureStateVec] using hbot i j
  have htr := (isNonexpansive_pureState_iff_re_trace φ).mp hφ
  have hle1 : lam ≤ ‖⟪blockTopEmbed r m w₁, y⟫_ℂ‖ ^ 2 := by
    have h1 := htr (pureStateVec v hv) (blockTopPureState r m (pureStateVec u₁ hu₁))
    rw [hy_eq, hφ1, blockTopPureState_pureStateVec, blockTopPureState_pureStateVec,
      coe_pureStateVec, coe_pureStateVec, coe_pureStateVec, coe_pureStateVec,
      operatorTrace_rankOne_mul_rankOne, operatorTrace_rankOne_mul_rankOne] at h1
    simp only [← RCLike.re_to_complex, RCLike.ofReal_re] at h1
    rw [norm_inner_symm v _, norm_inner_symm y _] at h1; linarith
  have hle2 : 1 - lam ≤ ‖⟪blockBotEmbed r m w₂, y⟫_ℂ‖ ^ 2 := by
    have h2 := htr (pureStateVec v hv) (blockBotPureState r m (pureStateVec u₂ hu₂))
    rw [hy_eq, hφ2, blockBotPureState_pureStateVec, blockBotPureState_pureStateVec,
      coe_pureStateVec, coe_pureStateVec, coe_pureStateVec, coe_pureStateVec,
      operatorTrace_rankOne_mul_rankOne, operatorTrace_rankOne_mul_rankOne] at h2
    simp only [← RCLike.re_to_complex, RCLike.ofReal_re] at h2
    rw [norm_inner_symm v _, norm_inner_symm y _] at h2; linarith
  let α : ℂ := ⟪blockTopEmbed r m w₁, y⟫_ℂ
  let β : ℂ := ⟪blockBotEmbed r m w₂, y⟫_ℂ
  let e₁ := blockTopEmbed r m w₁
  let e₂ := blockBotEmbed r m w₂
  have he₁ : ‖e₁‖ = 1 := ((blockTopEmbed r m).norm_map w₁).trans hw₁
  have he₂ : ‖e₂‖ = 1 := ((blockBotEmbed r m).norm_map w₂).trans hw₂
  have hbessel : ‖y - (α • e₁ + β • e₂)‖ ^ 2 = 1 - (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    have horth : ⟪α • e₁, β • e₂⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_blockTopEmbed_blockBotEmbed, mul_zero, mul_zero]
    have he_sq : ‖α • e₁ + β • e₂‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • e₁) (β • e₂) horth
      rw [norm_smul, he₁, mul_one, norm_smul, he₂, mul_one] at h
      linarith [sq ‖α • e₁ + β • e₂‖, sq ‖α‖, sq ‖β‖]
    have hin_y : ⟪y, α • e₁ + β • e₂⟫_ℂ = ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        ← inner_conj_symm y e₁, ← inner_conj_symm y e₂,
        Complex.mul_conj', Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    have hsub := norm_sub_sq (𝕜 := ℂ) y (α • e₁ + β • e₂)
    rw [hy, one_pow, he_sq, hin_y, RCLike.re_to_complex, Complex.ofReal_re] at hsub
    linarith [sq ‖y - (α • e₁ + β • e₂)‖]
  have hy_decomp : y = α • e₁ + β • e₂ :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - (α • e₁ + β • e₂))]))
  have hα_sq : ‖α‖ ^ 2 = lam := by nlinarith [sq_nonneg ‖y - (α • e₁ + β • e₂)‖]
  have hβ_sq : ‖β‖ ^ 2 = 1 - lam := by nlinarith [sq_nonneg ‖y - (α • e₁ + β • e₂)‖]
  rw [hy_eq]
  constructor
  · intro i j
    rw [pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec, hy_decomp]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂,
      blockTopEmbed_apply_castAdd, blockBotEmbed_apply_castAdd, mul_zero, add_zero, map_mul]
    rw [show α * w₁ i * (conj α * conj (w₁ j)) = (α * conj α) * (w₁ i * conj (w₁ j)) by ring,
      Complex.mul_conj', ← Complex.ofReal_pow, hα_sq]
  · intro i j
    rw [pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec, hy_decomp]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂,
      blockTopEmbed_apply_natAdd, blockBotEmbed_apply_natAdd, mul_zero, zero_add, map_mul]
    calc β * w₂.ofLp i * (conj β * conj (w₂.ofLp j))
        = (β * conj β) * (w₂.ofLp i * conj (w₂.ofLp j)) := by ring
      _ = ((1 - lam : ℝ) : ℂ) * (w₂.ofLp i * conj (w₂.ofLp j)) := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, hβ_sq]
      _ = (1 - (lam : ℂ)) * (w₂.ofLp i * conj (w₂.ofLp j)) := by push_cast; ring

end RemarkTwoNine

end Papers.arxiv_2305_05123
