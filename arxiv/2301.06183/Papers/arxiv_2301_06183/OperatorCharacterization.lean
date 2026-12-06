module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar, Ayyaneh Dallaki, Javad
   Baradaran, "On abstract results of operator representation of frames in Hilbert spaces",
   arXiv:2301.06183 (v1), https://arxiv.org/abs/2301.06183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06183.Defs
import Papers.arxiv_2301_06183.Preliminaries
import PaperLib.Analysis.SeipSamplingInterpolation.DynamicalFrameEquivalence

/-!
# Operator Representation of Frames in Hilbert Spaces: Operator Characterizations

Formalization of Propositions 2.2, 2.4, 2.6, Lemma 2.5, and Corollary 2.7 of Cheshmavar, Dallaki,
and Baradaran (*On abstract results of operator representation of frames in Hilbert spaces*,
`arXiv:2301.06183v1`), together with counterexamples and sharp repairs for Proposition 2.2
(`main.tex:301–379`) and Lemma 2.5 (`main.tex:619–668`). Proposition 2.8 (`main.tex:713–765`)
and joint intended-domain witnesses live in `PerturbationAndWitnesses`.

## Main declarations

- `Papers.arxiv_2301_06183.not_denseRange_sub_smul_id_of_unilateralShift`:
  sharp counterexample on `ℓ²(ℕ, ℂ)` showing that the conclusion of Proposition 2.2
  (`main.tex:301–306`) fails for every `λ : ℂ` with `‖λ‖ < 1` for the unilateral right shift.
- `Papers.arxiv_2301_06183.not_denseRange_sub_algebraMap_of_unilateralShift`:
  specialization at `λ = 0` of `not_denseRange_sub_smul_id_of_unilateralShift`.
- `Papers.arxiv_2301_06183.denseRange_sub_smul_id_of_isHilbertFrame_iterate`:
  sharp repaired Proposition 2.2 (`main.tex:301–306`), proving `DenseRange (T - λ • 1)` for every
  `λ : ℂ` with `1 ≤ ‖λ‖`.
- `Papers.arxiv_2301_06183.isHilbertFrame_iterate_iff_tendsto_and_lyapunov`:
  Proposition 2.4 (`main.tex:533–547`), characterizing cyclic frames `{T^n f₁}_{n=0}^∞`
  (`f₁ ≠ 0`) via strong stability `(T^*)^n φ → 0` and the rank-one Lyapunov identity
  `T S T^* = S - ‖f₁‖ Λ_{f₁}^e`.
- `Papers.arxiv_2301_06183.not_isHilbertFrame_of_forall_inner_exists_frame_l2`:
  counterexample on `ℓ²(ℕ, ℂ)` showing that the literal pointwise-bounds converse of Lemma 2.5
  (`main.tex:619–624`) fails when frame bounds depend on `x`.
- `Papers.arxiv_2301_06183.isHilbertFrame_iff_forall_inner_isHilbertFrame` and
  `Papers.arxiv_2301_06183.isHilbertFrame_iff_forall_unit_inner_isHilbertFrame`:
  Lemma 2.5 (`main.tex:619–668`), characterizing Hilbert frames via scalar coefficient frames in
  `ℂ` with quadratic scaling `(A * ‖x‖^2, B * ‖x‖^2)` and uniform unit-sphere bounds `(A, B)`.
- `Papers.arxiv_2301_06183.mem_unitary_of_isTightFrame_zpow`:
  Proposition 2.6 (`main.tex:673–677`), showing that an invertible operator `T` generating a
  two-sided tight frame `{T^k f₀}_{k ∈ ℤ}` is unitary.
- `Papers.arxiv_2301_06183.eq_of_isDualFrame_zpow_of_isTightFrame_zpow`:
  Corollary 2.7 (`main.tex:692–698`), showing uniqueness `U = T` of dual two-sided orbits
  `{U^k g₀}_{k ∈ ℤ}`.

## Source correspondence

From `main.tex` (`arXiv:2301.06183v1`, Section 2):

- Proposition 2.2 (`main.tex:301–306`): `not_denseRange_sub_smul_id_of_unilateralShift`,
  `not_denseRange_sub_algebraMap_of_unilateralShift`,
  `denseRange_sub_smul_id_of_isHilbertFrame_iterate`.
- Proposition 2.4 (`main.tex:533–547`): `isHilbertFrame_iterate_iff_tendsto_and_lyapunov`.
- Lemma 2.5 (`main.tex:619–624`): `not_isHilbertFrame_of_forall_inner_exists_frame_l2`,
  `isHilbertFrame_inner_of_isHilbertFrame`,
  `isHilbertFrame_of_forall_inner_isHilbertFrame`,
  `isHilbertFrame_iff_forall_inner_isHilbertFrame`,
  `isHilbertFrame_iff_forall_unit_inner_isHilbertFrame`.
- Proposition 2.6 & Corollary 2.7 (`main.tex:673–705`): `mem_unitary_of_isTightFrame_zpow`,
  `eq_of_isDualFrame_zpow_of_isTightFrame_zpow`.
- Proposition 2.8 (`main.tex:713–765`) and joint witnesses: moved to `PerturbationAndWitnesses`.

## Formalization notes

- **Proposition 2.2 (`main.tex:301–379`)**: asserts that if `{T^k f₁}_{k=0}^∞` is a frame for
  `H`, then `ran(T - λ I)` is dense in `H` for all `λ ∈ ℂ`. For the unilateral right shift `T` on
  `ℓ²(ℕ, ℂ)` with `f₁ = e₀` and any `λ : ℂ` with `‖λ‖ < 1`, `{T^k f₁}_{k=0}^∞` is an
  orthonormal basis (hence a `(1, 1)`-frame) while `(conj λ)^k ∈ ℓ²` is a nonzero vector
  orthogonal to `ran(T - λ I)` (`not_denseRange_sub_smul_id_of_unilateralShift`, with `λ = 0`
  specialized in `not_denseRange_sub_algebraMap_of_unilateralShift`). Adding the sharp spectral
  bound `1 ≤ ‖λ‖` restores the conclusion (`denseRange_sub_smul_id_of_isHilbertFrame_iterate`).
- **Proposition 2.4 (`main.tex:533–547`)**: adds the explicit domain guard `hf₁ : f₁ ≠ 0` so
  that the unit vector `e = f₁ / ‖f₁‖` in `main.tex:545` is defined without zero division.
- **Lemma 2.5 (`main.tex:619–668`)**: asserts that `{f_k}` is a frame for `H` iff for every
  nonzero `x ∈ H`, `{⟪f_k, x⟫}` is a frame for `ℂ`. In the backward direction
  (`main.tex:648–660`), the proof silently assumes the frame bounds `A, B` of `{⟪f_k, x⟫}`
  are independent of `x`. On `ℓ²(ℕ, ℂ)`, `f_k = (k + 1)⁻¹ • e_k` produces a tight frame for `ℂ`
  for every nonzero `x`, yet fails to be a frame for `ℓ²(ℕ, ℂ)`
  (`not_isHilbertFrame_of_forall_inner_exists_frame_l2`). Requiring either quadratic scaling
  `(A * ‖x‖^2, B * ‖x‖^2)` (`isHilbertFrame_iff_forall_inner_isHilbertFrame`) or uniform bounds
  `(A, B)` on the unit sphere `‖x‖ = 1` (`isHilbertFrame_iff_forall_unit_inner_isHilbertFrame`)
  gives an exact characterization.
- **Corollary 2.7 (`main.tex:692–705`)**: models `U` as an invertible bounded operator
  `eU : H ≃L[ℂ] H` so bilateral powers `U^k` (`k ∈ ℤ`) and the proof's reindexing
  `⟨f, U^k g₀⟩ = ⟨U^* f, U^{k-1} g₀⟩` are well-defined.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2301_06183

section PolarizationHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex quadratic-form polarization: two continuous `ℂ`-linear operators on a complex inner
product space with identical quadratic forms `⟪A x, x⟫_ℂ = ⟪B x, x⟫_ℂ` are equal. -/
private lemma clm_eq_of_forall_inner_self_eq {A B : H →L[ℂ] H}
    (h : ∀ x : H, ⟪A x, x⟫_ℂ = ⟪B x, x⟫_ℂ) : A = B := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  have hpol : ∀ T : H →L[ℂ] H, (4 : ℂ) * ⟪T x, y⟫_ℂ =
      ⟪T (x + y), x + y⟫_ℂ - ⟪T (x - y), x - y⟫_ℂ -
      Complex.I * ⟪T (x + Complex.I • y), x + Complex.I • y⟫_ℂ +
      Complex.I * ⟪T (x - Complex.I • y), x - Complex.I • y⟫_ℂ := fun T ↦ by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h4 : (4 : ℂ) * ⟪A x, y⟫_ℂ = (4 : ℂ) * ⟪B x, y⟫_ℂ := by
    rw [hpol A, hpol B, h (x + y), h (x - y), h (x + Complex.I • y), h (x - Complex.I • y)]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

end PolarizationHelper

section Prop4

/-- **Sharp Counterexample to Proposition 2.2 (`main.tex:301–306`) for all `‖λ‖ < 1`**: on the
separable Hilbert space `H = ℓ²(ℕ, ℂ)`, the unilateral right shift `T = unilateralRightShift`
generates the orthonormal basis frame `{T^k e₀}_{k=0}^∞`, yet for every `λ : ℂ` with `‖λ‖ < 1`,
the vector `v_k = (conj λ)^k` belongs to `ℓ²(ℕ, ℂ)`, is orthogonal to `ran(T - λ • 1)`, and
satisfies `⟪v, e₀⟫_ℂ = 1 ≠ 0`, so `ran(T - λ • 1)` is not dense in `H`. -/
theorem not_denseRange_sub_smul_id_of_unilateralShift :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let T : H →L[ℂ] H := unilateralRightShift
    let f₁ : H := lp.single 2 0 (1 : ℂ)
    TopologicalSpace.SeparableSpace H ∧
      IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) f₁) 1 1 ∧
      ∀ lam : ℂ, ‖lam‖ < 1 →
        ¬ DenseRange (T - lam • ContinuousLinearMap.id ℂ H) := by
  intro H T f₁
  refine ⟨separableSpace_of_countable_isHilbertFrame isHilbertFrame_unilateralRightShift_orbit,
    isHilbertFrame_unilateralRightShift_orbit, fun lam hlam hd ↦ ?_⟩
  let μ : ℂ := starRingEnd ℂ lam
  let vFun : ℕ → ℂ := fun k ↦ μ ^ k
  have hv_mem : Memℓp vFun 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    rw [h2]; simp_rw [Real.rpow_two]
    have hnorm : ∀ k : ℕ, ‖vFun k‖ ^ 2 = (‖lam‖ ^ 2) ^ k := fun k ↦ by
      simp [vFun, μ, ← pow_mul, mul_comm]
    simp_rw [hnorm]
    have hsq_lt : ‖lam‖ ^ 2 < 1 := by nlinarith [norm_nonneg lam]
    exact summable_geometric_of_lt_one (sq_nonneg _) hsq_lt
  let v : H := ⟨vFun, hv_mem⟩
  let φ : H →L[ℂ] ℂ := innerSL ℂ v
  have hzero : ∀ x : H, φ ((T - lam • ContinuousLinearMap.id ℂ H) x) = 0 := by
    intro x
    change ⟪v, T x - lam • x⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, sub_eq_zero]
    have hT : HasSum (fun k : ℕ ↦ ⟪v (k + 1), x k⟫_ℂ) ⟪v, T x⟫_ℂ := by
      have h0 := (hasSum_nat_add_iff' 1
        (f := fun k : ℕ ↦ ⟪v k, (T x) k⟫_ℂ)).mpr (lp.hasSum_inner v (T x))
      have h0_zero : (∑ k ∈ Finset.range 1, ⟪v k, (T x) k⟫_ℂ) = 0 := by
        rw [Finset.sum_range_one]
        change ⟪v 0, unilateralRightShift x 0⟫_ℂ = 0
        rw [unilateralRightShift_apply_zero, inner_zero_right]
      rw [h0_zero, sub_zero] at h0
      have hsucc : ∀ k : ℕ, ⟪v (k + 1), (T x) (k + 1)⟫_ℂ = ⟪v (k + 1), x k⟫_ℂ := fun k ↦ by
        change ⟪v (k + 1), unilateralRightShift x (k + 1)⟫_ℂ = ⟪v (k + 1), x k⟫_ℂ
        rw [unilateralRightShift_apply_succ]
      simpa only [hsucc] using h0
    have hterm : ∀ k : ℕ, ⟪v (k + 1), x k⟫_ℂ = lam * ⟪v k, x k⟫_ℂ := fun k ↦ by
      change ⟪μ ^ (k + 1), x k⟫_ℂ = lam * ⟪μ ^ k, x k⟫_ℂ
      rw [pow_succ, RCLike.inner_apply, RCLike.inner_apply, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp_rw [hterm] at hT
    have hlam_sum : HasSum (fun k : ℕ ↦ lam * ⟪v k, x k⟫_ℂ) (lam * ⟪v, x⟫_ℂ) := by
      convert (lp.hasSum_inner v x).mul_left lam using 1
    exact hT.unique hlam_sum
  have hφ_zero : φ = 0 :=
    DFunLike.ext' (hd.equalizer φ.continuous continuous_const (funext hzero))
  have h1 : (φ f₁ : ℂ) = 0 := by rw [hφ_zero]; rfl
  have h2 : (φ f₁ : ℂ) = 1 := by
    change ⟪v, lp.single 2 0 (1 : ℂ)⟫_ℂ = 1
    rw [lp.inner_single_right]
    simp [v, vFun]
  exact one_ne_zero (h2.symm.trans h1)

/-- **Counterexample to Proposition 2.2 (`main.tex:301–306`) at `λ = 0`**: on `ℓ²(ℕ, ℂ)`, the
unilateral right shift `T = unilateralRightShift` generates the orthonormal basis frame
`{T^k e₀}_{k=0}^∞`, yet for `λ = 0` (`‖λ‖ = 0 < 1`) the range of `T - 0 • 1 = T` is contained in
the closed hyperplane `{y : y 0 = 0}` and is not dense. -/
theorem not_denseRange_sub_algebraMap_of_unilateralShift :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let T : H →L[ℂ] H := unilateralRightShift
    let f₁ : H := lp.single 2 0 (1 : ℂ)
    IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) f₁) 1 1 ∧
      ‖(0 : ℂ)‖ < 1 ∧
      ¬ DenseRange (T - (0 : ℂ) • ContinuousLinearMap.id ℂ H) := by
  intro H T f₁
  obtain ⟨_, hf, hnd⟩ := not_denseRange_sub_smul_id_of_unilateralShift
  exact ⟨hf, by simp, hnd 0 (by simp)⟩

/-- **Sharp Repaired Proposition 2.2 (`main.tex:301–379`)**: if `{T^k f₁}_{k=0}^∞` is a Hilbert
frame for a complete complex Hilbert space `H` with `T ∈ B(H)`, then for every `λ : ℂ` satisfying
`1 ≤ ‖λ‖`, the range of `T - λ • 1` is dense in `H`. -/
theorem denseRange_sub_smul_id_of_isHilbertFrame_iterate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {f₁ : H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) f₁) A B)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    DenseRange (T - lam • ContinuousLinearMap.id ℂ H) := by
  by_contra hnd
  let op : H →L[ℂ] H := T - lam • ContinuousLinearMap.id ℂ H
  let R : Submodule ℂ H := LinearMap.range (op : H →ₗ[ℂ] H)
  have hR_ne_top : R.topologicalClosure ≠ ⊤ := by
    intro htop
    apply hnd
    rw [DenseRange, dense_iff_closure_eq]
    have hcoe : (R.topologicalClosure : Set H) = closure (Set.range op) := rfl
    rw [← hcoe, htop, Submodule.top_coe]
  have hR_orth_ne_bot : R.topologicalClosureᗮ ≠ ⊥ := by
    intro hbot
    exact hR_ne_top ((Submodule.orthogonal_eq_bot_iff).mp hbot)
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_orth_ne_bot
  have hadj_eig : T.adjoint y = starRingEnd ℂ lam • y := by
    refine ext_inner_left ℂ fun x ↦ ?_
    have hopx : op x ∈ R.topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    have h0 : ⟪op x, y⟫_ℂ = 0 := (Submodule.mem_orthogonal R.topologicalClosure y).mp hy_mem _ hopx
    simp only [op, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_smul_left, sub_eq_zero] at h0
    rw [ContinuousLinearMap.adjoint_inner_right, h0, inner_smul_right]
  have hadj_pow : ∀ n : ℕ, (T.adjoint ^ n) y = (starRingEnd ℂ lam ^ n) • y := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hadj_eig, smul_smul, ← pow_succ]
  have hnorm_ge : ∀ n : ℕ, ‖y‖ ≤ ‖(T.adjoint ^ n) y‖ := fun n ↦ by
    rw [hadj_pow n, norm_smul, norm_pow, RCLike.norm_conj]
    have hpow : 1 ≤ ‖lam‖ ^ n := one_le_pow₀ hlam
    simpa using mul_le_mul_of_nonneg_right hpow (norm_nonneg y)
  have hlim := tendsto_adjoint_pow_zero_of_isHilbertFrame_iterate hf y
  have hlim_norm : Tendsto (fun n : ℕ ↦ ‖(T.adjoint ^ n) y‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim
  have hle0 : ‖y‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_norm (Eventually.of_forall hnorm_ge)
  exact hy_ne (norm_le_zero_iff.mp hle0)

end Prop4

section Prop6

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma pow_comp_lyapunov_step (T S Λ : H →L[ℂ] H)
    (hstep : T.comp (S.comp T.adjoint) = S - Λ) (n : ℕ) :
    (T ^ n).comp (S.comp (T.adjoint ^ n)) =
      S - ∑ k ∈ Finset.range n, (T ^ k).comp (Λ.comp (T.adjoint ^ k)) := by
  induction n with
  | zero => ext x; simp
  | succ m ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ← ih]
    ext x
    have h1 : (T ^ (m + 1)) (S ((T.adjoint ^ (m + 1)) x)) =
        (T ^ m) (T (S (T.adjoint ((T.adjoint ^ m) x)))) := by
      have hL : (T ^ (m + 1)) = (T ^ m) * T := pow_succ T m
      have hR : (T.adjoint ^ (m + 1)) = T.adjoint * (T.adjoint ^ m) := pow_succ' T.adjoint m
      rw [hL, hR, mul_apply_eq_comp, mul_apply_eq_comp]
    have h2 : T (S (T.adjoint ((T.adjoint ^ m) x))) =
        S ((T.adjoint ^ m) x) - Λ ((T.adjoint ^ m) x) := by
      have h := DFunLike.congr_fun hstep ((T.adjoint ^ m) x)
      simpa [ContinuousLinearMap.comp_apply, sub_apply] using h
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
    rw [h1, h2, map_sub]

private lemma inner_pow_adjoint_right' (T : H →L[ℂ] H) (n : ℕ) (x y : H) :
    ⟪x, (T.adjoint ^ n) y⟫_ℂ = ⟪(T ^ n) x, y⟫_ℂ := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, ih,
      ← mul_apply_eq_comp, ← pow_succ]

/-- **Proposition 2.4 (`main.tex:533–547`)**: let `{f_k}_{k=1}^∞ = {T^n f₁}_{n=0}^∞` (`f₁ ≠ 0`)
be a Bessel sequence in a complete complex Hilbert space `H` for some `T ∈ B(H)`. Then
`{T^n f₁}_{n=0}^∞` is a Hilbert frame for `H` iff:
1. `(T^*)^n φ → 0` as `n → ∞` for every `φ : H`, and
2. there exists a boundedly invertible operator `S : H ≃L[ℂ] H` such that
   `T S T^* = S - ‖f₁‖ • Λ_{f₁}^e` with `e = ‖f₁‖⁻¹ • f₁`. -/
theorem isHilbertFrame_iterate_iff_tendsto_and_lyapunov {T : H →L[ℂ] H} {f₁ : H} {B : ℝ}
    (hf₁ : f₁ ≠ 0) (hb : IsBesselFamily ℂ (fun n : ℕ ↦ (T ^ n) f₁) B) :
    (∃ A B' : ℝ, IsHilbertFrame ℂ (fun n : ℕ ↦ (T ^ n) f₁) A B') ↔
      (∀ φ : H, Tendsto (fun n : ℕ ↦ (T.adjoint ^ n) φ) atTop (𝓝 0)) ∧
        ∃ S : H ≃L[ℂ] H,
          T.comp ((S : H →L[ℂ] H).comp T.adjoint) =
            (S : H →L[ℂ] H) - ‖f₁‖ • operatorResponse ((‖f₁‖ : ℂ)⁻¹ • f₁) f₁ := by
  rw [norm_smul_operatorResponse_self hf₁]
  refine ⟨fun ⟨A, B', hf⟩ ↦ ?_, fun ⟨hlim, S, hlyap⟩ ↦ ?_⟩
  · refine ⟨tendsto_adjoint_pow_zero_of_isHilbertFrame_iterate hf, hf.frameEquiv, ?_⟩
    ext f
    have hS_eq : (hf.frameEquiv : H →L[ℂ] H) = hb.frameCLM := by
      ext x
      rw [ContinuousLinearEquiv.coe_apply, IsHilbertFrame.frameEquiv_apply,
        IsBesselFamily.frameCLM_apply, IsBesselFamily.frameCLM_apply]
      have hana : hf.isBesselFamily.analysisCLM x = hb.analysisCLM x := by
        ext n; simp [IsBesselFamily.analysisCLM_apply]
      rw [hana]
      exact (hf.isBesselFamily.hasSum_synthesisCLM _).unique (hb.hasSum_synthesisCLM _)
    rw [hS_eq]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, operatorResponse_apply]
    have h1 : HasSum (fun n : ℕ ↦ ⟪(T ^ (n + 1)) f₁, f⟫_ℂ • (T ^ (n + 1)) f₁)
        (T (hb.frameCLM (T.adjoint f))) := by
      rw [hb.frameCLM_apply]
      have h0 := T.hasSum (hb.hasSum_synthesisCLM (hb.analysisCLM (T.adjoint f)))
      have hterm : ∀ n : ℕ, T ((hb.analysisCLM (T.adjoint f)) n • (T ^ n) f₁) =
          ⟪(T ^ (n + 1)) f₁, f⟫_ℂ • (T ^ (n + 1)) f₁ := fun n ↦ by
        rw [map_smul, IsBesselFamily.analysisCLM_apply, ContinuousLinearMap.adjoint_inner_right,
          ← mul_apply_eq_comp, ← pow_succ']
      simpa only [hterm] using h0
    have h2 : HasSum (fun n : ℕ ↦ ⟪(T ^ (n + 1)) f₁, f⟫_ℂ • (T ^ (n + 1)) f₁)
        (hb.frameCLM f - ⟪f₁, f⟫_ℂ • f₁) := by
      rw [hb.frameCLM_apply]
      have h0 := hb.hasSum_synthesisCLM (hb.analysisCLM f)
      have h0' := (hasSum_nat_add_iff' 1
        (f := fun n : ℕ ↦ (hb.analysisCLM f) n • (T ^ n) f₁)).mpr h0
      simpa using h0'
    exact h1.unique h2
  · have hpow := pow_comp_lyapunov_step T (S : H →L[ℂ] H) (operatorResponse f₁ f₁) hlyap
    have hquad : ∀ f : H, ⟪(S : H →L[ℂ] H) f, f⟫_ℂ = ⟪hb.frameCLM f, f⟫_ℂ := by
      intro f
      have hstep_n : ∀ n : ℕ, ⟪(S : H →L[ℂ] H) ((T.adjoint ^ n) f), (T.adjoint ^ n) f⟫_ℂ =
          ⟪(S : H →L[ℂ] H) f, f⟫_ℂ -
            ∑ k ∈ Finset.range n, ((‖⟪(T ^ k) f₁, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        intro n
        have h1 := congrArg (fun u : H ↦ ⟪u, f⟫_ℂ) (DFunLike.congr_fun (hpow n) f)
        simp only [ContinuousLinearMap.comp_apply, sub_apply, inner_sub_left,
          sum_apply, sum_inner] at h1
        rw [← inner_pow_adjoint_right'] at h1
        have hterm : ∀ k : ℕ, ⟪(T ^ k) (operatorResponse f₁ f₁ ((T.adjoint ^ k) f)), f⟫_ℂ =
            ((‖⟪(T ^ k) f₁, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
          rw [operatorResponse_apply, map_smul, inner_smul_left, inner_pow_adjoint_right',
            ← inner_conj_symm ((T ^ k) f₁) f, RCLike.conj_mul, Complex.ofReal_pow]
          rfl
        simp_rw [hterm] at h1
        exact h1
      have hlim_lhs : Tendsto
          (fun n : ℕ ↦ ⟪(S : H →L[ℂ] H) ((T.adjoint ^ n) f), (T.adjoint ^ n) f⟫_ℂ)
          atTop (𝓝 0) := by
        have h1 := Filter.Tendsto.inner (𝕜 := ℂ) ((S.continuous.tendsto 0).comp (hlim f)) (hlim f)
        simpa using h1
      have hlim_rhs : Tendsto
          (fun n : ℕ ↦ ⟪(S : H →L[ℂ] H) f, f⟫_ℂ -
            ∑ k ∈ Finset.range n, ((‖⟪(T ^ k) f₁, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
          atTop (𝓝 (⟪(S : H →L[ℂ] H) f, f⟫_ℂ - ⟪hb.frameCLM f, f⟫_ℂ)) := by
        have hsum_c : Summable (fun k : ℕ ↦ ((‖⟪(T ^ k) f₁, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) :=
          Complex.ofRealCLM.summable (hb.summable f)
        have htsum_c : (∑' k : ℕ, ((‖⟪(T ^ k) f₁, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = ⟪hb.frameCLM f, f⟫_ℂ := by
          have hmap := Complex.ofRealCLM.map_tsum (hb.summable f)
          rw [hb.inner_frameCLM_self f]
          exact hmap.symm
        have hsub :=
          tendsto_const_nhds (x := ⟪(S : H →L[ℂ] H) f, f⟫_ℂ).sub hsum_c.hasSum.tendsto_sum_nat
        rwa [htsum_c] at hsub
      simp_rw [hstep_n] at hlim_lhs
      have heq0 : ⟪(S : H →L[ℂ] H) f, f⟫_ℂ - ⟪hb.frameCLM f, f⟫_ℂ = 0 :=
        tendsto_nhds_unique hlim_rhs hlim_lhs
      exact sub_eq_zero.mp heq0
    have hS_eq : (S : H →L[ℂ] H) = hb.frameCLM := clm_eq_of_forall_inner_self_eq hquad
    let C : ℝ := ‖(S.symm : H →L[ℂ] H)‖
    let A : ℝ := ((C + 1) ^ 2 * (B + 1))⁻¹
    have hA_pos : 0 < A := by
      have : 0 ≤ C := norm_nonneg _
      have : 0 ≤ B := hb.nonneg
      positivity
    refine ⟨A, max A B, isHilbertFrame_iff.mpr ⟨hA_pos, le_max_left A B, fun x ↦ ?_⟩⟩
    refine ⟨hb.summable x, ?_, (hb.tsum_le x).trans
      (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg ‖x‖))⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero]; exact tsum_nonneg fun _ ↦ sq_nonneg _
    have hFx_ne : hb.frameCLM x ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by
        calc x = S.symm (S x) := (S.symm_apply_apply x).symm
          _ = S.symm (hb.frameCLM x) := by rw [← hS_eq]; rfl
          _ = 0 := by rw [h0, map_zero]
      exact hx hx0
    have hcs : ‖hb.frameCLM x‖ ^ 2 ≤ B * ∑' k : ℕ, ‖⟪(T ^ k) f₁, x⟫_ℂ‖ ^ 2 := by
      have h1 : ‖hb.frameCLM x‖ ^ 2 ≤ ‖hb.analysisCLM x‖ * (Real.sqrt B * ‖hb.frameCLM x‖) := by
        calc ‖hb.frameCLM x‖ ^ 2 = RCLike.re ⟪hb.frameCLM x, hb.frameCLM x⟫_ℂ :=
              (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          _ = RCLike.re ⟪hb.analysisCLM x, hb.analysisCLM (hb.frameCLM x)⟫_ℂ := by
              rw [hb.inner_frameCLM_left]
          _ ≤ ‖hb.analysisCLM x‖ * ‖hb.analysisCLM (hb.frameCLM x)‖ :=
              (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖hb.analysisCLM x‖ * (Real.sqrt B * ‖hb.frameCLM x‖) :=
              mul_le_mul_of_nonneg_left ((hb.analysisCLM.le_opNorm _).trans
                (mul_le_mul_of_nonneg_right hb.norm_analysisCLM_le (norm_nonneg _)))
                (norm_nonneg _)
      have h2 : ‖hb.frameCLM x‖ ≤ Real.sqrt B * ‖hb.analysisCLM x‖ := by
        have hpos : 0 < ‖hb.frameCLM x‖ := norm_pos_iff.mpr hFx_ne
        nlinarith [norm_nonneg (hb.analysisCLM x), Real.sqrt_nonneg B]
      calc ‖hb.frameCLM x‖ ^ 2 ≤ (Real.sqrt B * ‖hb.analysisCLM x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = B * ‖hb.analysisCLM x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.nonneg]
        _ = B * ∑' k : ℕ, ‖⟪(T ^ k) f₁, x⟫_ℂ‖ ^ 2 := by rw [hb.norm_analysisCLM_apply_sq]
    have hx_le : ‖x‖ ≤ (C + 1) * ‖hb.frameCLM x‖ := by
      have h1 : ‖x‖ = ‖S.symm (hb.frameCLM x)‖ := by
        congr 1
        calc x = S.symm (S x) := (S.symm_apply_apply x).symm
          _ = S.symm (hb.frameCLM x) := by rw [← hS_eq]; rfl
      rw [h1]
      exact ((S.symm : H →L[ℂ] H).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hsq_le : ‖x‖ ^ 2 ≤ (C + 1) ^ 2 * (B + 1) * ∑' k : ℕ, ‖⟪(T ^ k) f₁, x⟫_ℂ‖ ^ 2 := by
      calc ‖x‖ ^ 2 ≤ ((C + 1) * ‖hb.frameCLM x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        _ = (C + 1) ^ 2 * ‖hb.frameCLM x‖ ^ 2 := by ring
        _ ≤ (C + 1) ^ 2 * (B * ∑' k : ℕ, ‖⟪(T ^ k) f₁, x⟫_ℂ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ (C + 1) ^ 2 * ((B + 1) * ∑' k : ℕ, ‖⟪(T ^ k) f₁, x⟫_ℂ‖ ^ 2) := by
            gcongr; linarith
        _ = (C + 1) ^ 2 * (B + 1) * ∑' k : ℕ, ‖⟪(T ^ k) f₁, x⟫_ℂ‖ ^ 2 := by ring
    dsimp only [A]
    rw [inv_mul_le_iff₀
      (by have := norm_nonneg (S.symm : H →L[ℂ] H); have := hb.nonneg; positivity)]
    exact hsq_le

end Prop6

section Lemma25

private def invNatBasisVec (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (((k : ℝ) + 1)⁻¹ : ℂ) • lp.single 2 k (1 : ℂ)

private lemma inner_invNatBasisVec (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪invNatBasisVec k, x⟫_ℂ = (((k : ℝ) + 1)⁻¹ : ℂ) * x k := by
  rw [invNatBasisVec, inner_smul_left, lp.inner_single_left]
  simp

private lemma norm_sq_inner_invNatBasisVec (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2 = ((k : ℝ) + 1)⁻¹ ^ 2 * ‖x k‖ ^ 2 := by
  have hc : ‖(((k : ℝ) + 1)⁻¹ : ℂ)‖ = ((k : ℝ) + 1)⁻¹ := by
    rw [norm_inv, show (((k : ℝ) : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [inner_invNatBasisVec, norm_mul, hc, mul_pow]

private lemma invNatBasisVec_inner_isHilbertFrame (x : lp (fun _ : ℕ ↦ ℂ) 2) (hx : x ≠ 0) :
    ∃ A B : ℝ, IsHilbertFrame ℂ (fun k : ℕ ↦ ⟪invNatBasisVec k, x⟫_ℂ) A B := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hxsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hle : ∀ k : ℕ, ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2 ≤ ‖x k‖ ^ 2 := fun k ↦ by
    rw [norm_sq_inner_invNatBasisVec]
    have hk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsq : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ (k : ℝ) + 1)]
    simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖x k‖)
  have hsum : Summable (fun k : ℕ ↦ ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hxsum
  have hex : ∃ k₀ : ℕ, x k₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hx (lp.ext (funext hnone))
  obtain ⟨k₀, hk₀⟩ := hex
  have hterm_pos : 0 < ‖⟪invNatBasisVec k₀, x⟫_ℂ‖ ^ 2 := by
    rw [norm_sq_inner_invNatBasisVec]
    have hk_pos : (0 : ℝ) < ((k₀ : ℝ) + 1)⁻¹ := by positivity
    have hx_pos : 0 < ‖x k₀‖ := norm_pos_iff.mpr hk₀
    positivity
  let S : ℝ := ∑' k : ℕ, ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2
  have hS_pos : 0 < S :=
    lt_of_lt_of_le hterm_pos (hsum.le_tsum k₀ (fun _ _ ↦ sq_nonneg _))
  refine ⟨S, S, isHilbertFrame_iff.mpr ⟨hS_pos, le_rfl, fun g ↦ ?_⟩⟩
  have hid : ∀ k : ℕ, ‖⟪⟪invNatBasisVec k, x⟫_ℂ, g⟫_ℂ‖ ^ 2 =
      ‖g‖ ^ 2 * ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]
  simp_rw [hid]
  refine ⟨hsum.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left, mul_comm]
  · rw [tsum_mul_left, mul_comm]

private lemma not_isHilbertFrame_invNatBasisVec (A B : ℝ) :
    ¬ IsHilbertFrame ℂ invNatBasisVec A B := by
  intro hf
  obtain ⟨hA, _, hbound⟩ := isHilbertFrame_iff.mp hf
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hA
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
  have hx_norm : ‖x‖ = 1 := by
    simp [x, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) n (1 : ℂ)]
  have hlow := (hbound x).2.1
  rw [hx_norm, one_pow, mul_one] at hlow
  have hsupp : ∀ k : ℕ, k ∉ ({n} : Finset ℕ) → ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2 = 0 := fun k hk ↦ by
    have hkn : k ≠ n := by simpa using hk
    simp [invNatBasisVec, x, inner_smul_left, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne hkn]
  have htsum : (∑' k : ℕ, ‖⟪invNatBasisVec k, x⟫_ℂ‖ ^ 2) = ((n : ℝ) + 1)⁻¹ ^ 2 := by
    rw [tsum_eq_sum hsupp, Finset.sum_singleton, norm_sq_inner_invNatBasisVec]
    have hxn : ‖x n‖ = 1 := by
      simp [x, lp.single_apply]
    rw [hxn, one_pow, mul_one]
  rw [htsum] at hlow
  have hlt : ((n : ℝ) + 1)⁻¹ ^ 2 < A := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsq : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by nlinarith
    have hn' : ((n : ℝ) + 1)⁻¹ < A := by simpa [one_div] using hn
    exact hsq.trans_lt hn'
  linarith

/-- **Counterexample to the literal pointwise converse of Lemma 2.5 (`main.tex:619–668`)**:
on `H = ℓ²(ℕ, ℂ)`, the sequence `f k = (k + 1)⁻¹ • e_k` satisfies that `k ↦ ⟪f k, x⟫_ℂ` is a
frame for `ℂ` for every nonzero `x : H` (with `x`-dependent bounds `A_x = B_x = ∑_k |x_k|²/(k+1)²`),
yet `{f_k}_{k=0}^∞` is not a Hilbert frame for `H` because `∑_k |⟪f_k, e_n⟫_ℂ|² = (n + 1)⁻² → 0`. -/
theorem not_isHilbertFrame_of_forall_inner_exists_frame_l2 :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let f : ℕ → H := fun k ↦ (((k : ℝ) + 1)⁻¹ : ℂ) • lp.single 2 k (1 : ℂ)
    TopologicalSpace.SeparableSpace H ∧
      (∀ x : H, x ≠ 0 →
        ∃ A B : ℝ, IsHilbertFrame ℂ (fun k : ℕ ↦ ⟪f k, x⟫_ℂ) A B) ∧
      ∀ A B : ℝ, ¬ IsHilbertFrame ℂ f A B := by
  refine ⟨separableSpace_of_countable_isHilbertFrame isHilbertFrame_unilateralRightShift_orbit,
    invNatBasisVec_inner_isHilbertFrame, not_isHilbertFrame_invNatBasisVec⟩

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma 2.5 (`main.tex:619–647`, forward direction)**: if `f : ι → H` is an `(A, B)`-Hilbert
frame for `H`, then for every nonzero `x : H`, the scalar sequence `k ↦ ⟪f k, x⟫_ℂ` is an
`(A * ‖x‖ ^ 2, B * ‖x‖ ^ 2)`-Hilbert frame for `ℂ`. -/
theorem isHilbertFrame_inner_of_isHilbertFrame {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ f A B) {x : H} (hx : x ≠ 0) :
    IsHilbertFrame ℂ (fun k : ι ↦ ⟪f k, x⟫_ℂ) (A * ‖x‖ ^ 2) (B * ‖x‖ ^ 2) := by
  obtain ⟨hA, hAB, hbound⟩ := isHilbertFrame_iff.mp hf
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  refine isHilbertFrame_iff.mpr ⟨mul_pos hA hxpos, mul_le_mul_of_nonneg_right hAB hxpos.le,
    fun g ↦ ?_⟩
  have hid : ∀ k : ι, ‖⟪⟪f k, x⟫_ℂ, g⟫_ℂ‖ ^ 2 = ‖g‖ ^ 2 * ‖⟪f k, x⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]
  simp_rw [hid]
  refine ⟨(hbound x).1.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left]
    calc A * ‖x‖ ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 * (A * ‖x‖ ^ 2) := by ring
      _ ≤ ‖g‖ ^ 2 * ∑' k : ι, ‖⟪f k, x⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hbound x).2.1 (sq_nonneg _)
  · rw [tsum_mul_left]
    calc ‖g‖ ^ 2 * ∑' k : ι, ‖⟪f k, x⟫_ℂ‖ ^ 2 ≤ ‖g‖ ^ 2 * (B * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound x).2.2 (sq_nonneg _)
      _ = B * ‖x‖ ^ 2 * ‖g‖ ^ 2 := by ring

/-- **Lemma 2.5 (`main.tex:619–668`, backward direction)**: if for every nonzero `x : H` the scalar
sequence `k ↦ ⟪f k, x⟫_ℂ` is an `(A * ‖x‖ ^ 2, B * ‖x‖ ^ 2)`-frame for `ℂ` (`0 < A ≤ B`), then
`f : ι → H` is an `(A, B)`-Hilbert frame for `H`. -/
theorem isHilbertFrame_of_forall_inner_isHilbertFrame {f : ι → H} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B)
    (hall : ∀ x : H, x ≠ 0 →
      IsHilbertFrame ℂ (fun k : ι ↦ ⟪f k, x⟫_ℂ) (A * ‖x‖ ^ 2) (B * ‖x‖ ^ 2)) :
    IsHilbertFrame ℂ f A B := by
  refine isHilbertFrame_iff.mpr ⟨hA, hAB, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have h1 := (isHilbertFrame_iff.mp (hall x hx)).2.2 (1 : ℂ)
  have hid : ∀ k : ι, ‖⟪⟪f k, x⟫_ℂ, (1 : ℂ)⟫_ℂ‖ ^ 2 = ‖⟪f k, x⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [RCLike.inner_apply, one_mul, RCLike.norm_conj]
  simp_rw [hid, norm_one, one_pow, mul_one] at h1
  exact h1

/-- **Lemma 2.5 (`main.tex:619–668`, full equivalence)**: `f : ι → H` is a Hilbert frame for `H`
iff there exist `A, B` such that `k ↦ ⟪f k, x⟫_ℂ` is an `(A * ‖x‖ ^ 2, B * ‖x‖ ^ 2)`-frame for `ℂ`
for every nonzero `x : H`. -/
theorem isHilbertFrame_iff_forall_inner_isHilbertFrame {f : ι → H} :
    (∃ A B : ℝ, IsHilbertFrame ℂ f A B) ↔
      (∃ A B : ℝ, ∀ x : H, x ≠ 0 →
        IsHilbertFrame ℂ (fun k : ι ↦ ⟪f k, x⟫_ℂ) (A * ‖x‖ ^ 2) (B * ‖x‖ ^ 2)) :=
  ⟨fun ⟨A, B, hf⟩ ↦ ⟨A, B, fun _ hx ↦ isHilbertFrame_inner_of_isHilbertFrame hf hx⟩,
    fun ⟨A, B, hall⟩ ↦ by
      by_cases hsub : Subsingleton H
      · refine ⟨1, 1, isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
        rw [Subsingleton.elim x 0]; simp
      · push Not at hsub
        obtain ⟨x₀, y₀, hxy⟩ := hsub
        have hex : ∃ z : H, z ≠ 0 := by
          by_cases hx0 : x₀ = 0
          · exact ⟨y₀, fun hy0 ↦ hxy (hx0.trans hy0.symm)⟩
          · exact ⟨x₀, hx0⟩
        obtain ⟨z, hz⟩ := hex
        have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        obtain ⟨hAz, hABz, _⟩ := isHilbertFrame_iff.mp (hall z hz)
        have hA : 0 < A := pos_of_mul_pos_left hAz hz_pos.le
        have hAB : A ≤ B := le_of_mul_le_mul_right hABz hz_pos
        exact ⟨A, B, isHilbertFrame_of_forall_inner_isHilbertFrame hA hAB hall⟩⟩

/-- **Lemma 2.5 (`main.tex:619–668`, unit-sphere uniform-bounds equivalence)**: `f : ι → H` is a
Hilbert frame for `H` iff there exist uniform frame bounds `A, B : ℝ` such that `k ↦ ⟪f k, x⟫_ℂ`
is an `(A, B)`-Hilbert frame for `ℂ` for every unit vector `x : H` (`‖x‖ = 1`). -/
theorem isHilbertFrame_iff_forall_unit_inner_isHilbertFrame {f : ι → H} :
    (∃ A B : ℝ, IsHilbertFrame ℂ f A B) ↔
      ∃ A B : ℝ, ∀ x : H, ‖x‖ = 1 →
        IsHilbertFrame ℂ (fun k : ι ↦ ⟪f k, x⟫_ℂ) A B := by
  refine ⟨fun ⟨A, B, hf⟩ ↦ ⟨A, B, fun x hx ↦ ?_⟩, fun ⟨A, B, hall⟩ ↦ ?_⟩
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    simpa [hx] using isHilbertFrame_inner_of_isHilbertFrame hf hx_ne
  · by_cases hsub : Subsingleton H
    · refine ⟨1, 1, isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
      rw [Subsingleton.elim x 0]; simp
    · push Not at hsub
      obtain ⟨x₀, y₀, hxy⟩ := hsub
      have hex : ∃ z : H, z ≠ 0 := by
        by_cases hx0 : x₀ = 0
        · exact ⟨y₀, fun hy0 ↦ hxy (hx0.trans hy0.symm)⟩
        · exact ⟨x₀, hx0⟩
      obtain ⟨z, hz⟩ := hex
      let u : H := (‖z‖⁻¹ : ℝ) • z
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp (hall u hu_norm)
      refine ⟨A, B, isHilbertFrame_iff.mpr ⟨hA, hAB, fun x ↦ ?_⟩⟩
      by_cases hx : x = 0
      · simp [hx]
      · let w : H := (‖x‖⁻¹ : ℝ) • x
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hw_frame := (isHilbertFrame_iff.mp (hall w hw_norm)).2.2 (1 : ℂ)
        have hid_w : ∀ k : ι, ‖⟪⟪f k, w⟫_ℂ, (1 : ℂ)⟫_ℂ‖ ^ 2 = ‖⟪f k, w⟫_ℂ‖ ^ 2 := fun k ↦ by
          rw [RCLike.inner_apply, one_mul, RCLike.norm_conj]
        simp_rw [hid_w, norm_one, one_pow, mul_one] at hw_frame
        have hscale : ∀ k : ι, ‖⟪f k, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 * ‖⟪f k, w⟫_ℂ‖ ^ 2 := fun k ↦ by
          have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • w := by
            have h1 : ((‖x‖ : ℝ) : ℂ) • (((‖x‖⁻¹ : ℝ) : ℂ) • x) = x := by
              rw [smul_smul, ← Complex.ofReal_mul,
                mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), Complex.ofReal_one, one_smul]
            exact h1.symm
          conv_lhs =>
            rw [hx_eq, inner_smul_right, norm_mul, Complex.norm_of_nonneg (norm_nonneg x),
              mul_pow]
        simp_rw [hscale]
        refine ⟨hw_frame.1.mul_left _, ?_, ?_⟩
        · rw [tsum_mul_left]
          calc A * ‖x‖ ^ 2 = ‖x‖ ^ 2 * A := by ring
            _ ≤ ‖x‖ ^ 2 * ∑' k : ι, ‖⟪f k, w⟫_ℂ‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hw_frame.2.1 (sq_nonneg _)
        · rw [tsum_mul_left]
          calc ‖x‖ ^ 2 * ∑' k : ι, ‖⟪f k, w⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 * B :=
                mul_le_mul_of_nonneg_left hw_frame.2.2 (sq_nonneg _)
            _ = B * ‖x‖ ^ 2 := by ring

end Lemma25

section BilateralTightFrame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 2.6 (`main.tex` lines 673–691)**: if `e : H ≃L[ℂ] H` is an invertible bounded
linear operator and `{e^k f₀}_{k ∈ ℤ}` is an `A`-tight frame for `H`, then `e` is unitary
(`(e : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H)`). -/
theorem mem_unitary_of_isTightFrame_zpow (e : H ≃L[ℂ] H) {f₀ : H} {A : ℝ}
    (htight : IsTightFrame ℂ (fun k : ℤ ↦ (e ^ k) f₀) A) :
    (e : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  have hf : IsHilbertFrame ℂ (fun k : ℤ ↦ (e ^ k) f₀) A A := isTightFrame_iff.mp htight
  obtain ⟨hA, _, hbound⟩ := isHilbertFrame_iff.mp hf
  let hv := hf.isBesselFamily
  let T : H →L[ℂ] H := (e : H →L[ℂ] H)
  have hS_eq : hv.frameCLM = (A : ℂ) • ContinuousLinearMap.id ℂ H := by
    refine clm_eq_of_forall_inner_self_eq fun x ↦ ?_
    rw [hv.inner_frameCLM_self x, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      le_antisymm (hbound x).2.2 (hbound x).2.1]
    push_cast
    rfl
  have hTST : T.comp (hv.frameCLM.comp T.adjoint) = hv.frameCLM := by
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    have h1 : HasSum (fun k : ℤ ↦ ⟪(e ^ (k + 1)) f₀, x⟫_ℂ • (e ^ (k + 1)) f₀)
        (T (hv.frameCLM (T.adjoint x))) := by
      rw [hv.frameCLM_apply]
      have h0 := T.hasSum (hv.hasSum_synthesisCLM (hv.analysisCLM (T.adjoint x)))
      have hterm : ∀ k : ℤ, T ((hv.analysisCLM (T.adjoint x)) k • (e ^ k) f₀) =
          ⟪(e ^ (k + 1)) f₀, x⟫_ℂ • (e ^ (k + 1)) f₀ := fun k ↦ by
        rw [map_smul, IsBesselFamily.analysisCLM_apply, ContinuousLinearMap.adjoint_inner_right]
        have hstep : T ((e ^ k) f₀) = (e ^ (k + 1)) f₀ := by
          rw [add_comm k 1, zpow_one_add]; rfl
        rw [hstep]
      simpa only [hterm] using h0
    have h2 : HasSum (fun k : ℤ ↦ ⟪(e ^ (k + 1)) f₀, x⟫_ℂ • (e ^ (k + 1)) f₀)
        (hv.frameCLM x) := by
      rw [hv.frameCLM_apply]
      have h0 := hv.hasSum_synthesisCLM (hv.analysisCLM x)
      simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h0
    exact h1.unique h2
  rw [hS_eq] at hTST
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hTTstar : T * T.adjoint = 1 := by
    ext x
    have hx := DFunLike.congr_fun hTST x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul] at hx
    exact smul_right_injective H hA_ne hx
  have hTstarT : T.adjoint * T = 1 := by
    ext x
    have h1 := congrArg (fun u : H →L[ℂ] H ↦ e.symm (u (e x))) hTTstar
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1
    have hstep : e.symm (T (T.adjoint (e x))) = (T.adjoint * T) x := by
      change e.symm (e ((T.adjoint * T) x)) = (T.adjoint * T) x
      exact e.symm_apply_apply _
    rw [hstep, e.symm_apply_apply] at h1
    exact h1
  rw [Unitary.mem_iff]
  exact ⟨hTstarT, hTTstar⟩

/-- **Corollary 2.7 (`main.tex` lines 692–705)**: if `{e_T^k f₀}_{k ∈ ℤ}` is a tight frame for `H`
and `{e_U^k g₀}_{k ∈ ℤ}` is a dual frame of `{e_T^k f₀}_{k ∈ ℤ}`, then `e_U = e_T`. -/
theorem eq_of_isDualFrame_zpow_of_isTightFrame_zpow
    (eT eU : H ≃L[ℂ] H) {f₀ g₀ : H} {A : ℝ}
    (htight : IsTightFrame ℂ (fun k : ℤ ↦ (eT ^ k) f₀) A)
    (hdual : IsDualFrame (fun k : ℤ ↦ (eT ^ k) f₀) (fun k : ℤ ↦ (eU ^ k) g₀)) :
    eU = eT := by
  have hT_unitary := mem_unitary_of_isTightFrame_zpow eT htight
  rw [Unitary.mem_iff] at hT_unitary
  obtain ⟨_, _, _, hrec⟩ := InnerProductSpace.isDualFrame_iff.mp hdual
  let T : H →L[ℂ] H := (eT : H →L[ℂ] H)
  let U : H →L[ℂ] H := (eU : H →L[ℂ] H)
  have hTUstar : T * U.adjoint = 1 := by
    ext f
    have hsum1 : HasSum (fun k : ℤ ↦ ⟪(eU ^ (k + 1)) g₀, f⟫_ℂ • (eT ^ (k + 1)) f₀)
        (T (U.adjoint f)) := by
      have h0 := T.hasSum (hrec (U.adjoint f))
      have hterm : ∀ k : ℤ, T (⟪(eU ^ k) g₀, U.adjoint f⟫_ℂ • (eT ^ k) f₀) =
          ⟪(eU ^ (k + 1)) g₀, f⟫_ℂ • (eT ^ (k + 1)) f₀ := fun k ↦ by
        rw [map_smul, ContinuousLinearMap.adjoint_inner_right]
        have hUstep : U ((eU ^ k) g₀) = (eU ^ (k + 1)) g₀ := by
          rw [add_comm k 1, zpow_one_add]; rfl
        have hTstep : T ((eT ^ k) f₀) = (eT ^ (k + 1)) f₀ := by
          rw [add_comm k 1, zpow_one_add]; rfl
        rw [hUstep, hTstep]
      simpa only [hterm] using h0
    have hsum2 : HasSum (fun k : ℤ ↦ ⟪(eU ^ (k + 1)) g₀, f⟫_ℂ • (eT ^ (k + 1)) f₀) f := by
      simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hrec f)
    exact hsum1.unique hsum2
  have hUstar_eq : U.adjoint = T.adjoint := by
    calc U.adjoint = (star T * T) * U.adjoint := by rw [hT_unitary.1, one_mul]
      _ = star T * (T * U.adjoint) := mul_assoc _ _ _
      _ = T.adjoint := by rw [hTUstar, mul_one]; rfl
  have hU_eq : U = T := by
    rw [← ContinuousLinearMap.adjoint_adjoint U, hUstar_eq, ContinuousLinearMap.adjoint_adjoint]
  ext x
  exact DFunLike.congr_fun hU_eq x

end BilateralTightFrame

end Papers.arxiv_2301_06183
