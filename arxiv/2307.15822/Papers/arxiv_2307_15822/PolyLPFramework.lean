module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.LatticesAndLP

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Linear Programming Bounds, Coset Moments, and Polynomial Magic Interpolants

Formalizes Sections 2.3–2.5 of Hardin and Tenpas, *Universally Optimal Periodic Configurations in
the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.moment`, `Papers.arxiv_2307_15822.linear_programming_bound`,
  `Papers.arxiv_2307_15822.isOptimalConfig_of_lp_eq`.
* `Papers.arxiv_2307_15822.generalmoments`, `Papers.arxiv_2307_15822.generalmoments_sym`,
  `Papers.arxiv_2307_15822.momentIndex`, `Papers.arxiv_2307_15822.momentIndex_smul_inv`.
* `Papers.arxiv_2307_15822.gaussianPeriodicPotential_rectLattice`,
  `Papers.arxiv_2307_15822.periodizePotential_coset_sum`,
  `Papers.arxiv_2307_15822.gaussianPeriodicPotential_coset_sum`,
  `Papers.arxiv_2307_15822.thetafnrectlattice`.
* `Papers.arxiv_2307_15822.general_poly_lp_bound`,
  `Papers.arxiv_2307_15822.isOptimalConfig_of_magic_interpolant`.
* `Papers.arxiv_2307_15822.strict_gt_lp_lower_bound_counterexample`,
  `Papers.arxiv_2307_15822.zero_mode_moment_mul_ne_zero_counterexample`: counterexamples for
  minor statement discrepancies in `\eqref{TildeLB}` and the `v = 0` mode in `genlinpoly` and
  `mukd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 2.3 (`\eqref{LPg}`, `\eqref{LPgEq}`): `moment`,
  `linear_programming_bound`, `isOptimalConfig_of_lp_eq`.
* Section 2.4 (`\label{generalmoments}`, `\eqref{Idef}`, `\eqref{MomentFormGEN}`):
  `generalmoments`, `generalmoments_sym`, `momentIndex`, `momentIndex_smul_inv`.
* Section 2.5 (`\eqref{recF}`): `gaussianPeriodicPotential_rectLattice`, `thetafnrectlattice`,
  `general_poly_lp_bound`, `isOptimalConfig_of_magic_interpolant`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* In `\label{genlinpoly}` (`\eqref{TildeLB}`, line 752), `E_g(\omega_n) = n^2 c_0 - n \tilde{g}(1,
  \ldots, 1)` prints `=` where `\ge` holds (cf. `strict_gt_lp_lower_bound_counterexample`), and
  condition 2 (line 757) together with `\label{mukd}` condition 1 (line 779) omit `v \neq 0`
  (cf. `zero_mode_moment_mul_ne_zero_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open MeasureTheory Module Submodule
open scoped InnerProductSpace Pointwise

/-! ### 1. Linear Programming Bounds — Proposition `linearprogramming` -/

section LinearProgramming

private lemma tsum_eq_zero_add_ne_zero {α : Type*} {M : Type} [AddCommGroup M]
    [TopologicalSpace M] [T2Space M] [IsTopologicalAddGroup M] {f : α → M} [Zero α]
    (hf : Summable f) : ∑' x : α, f x = f 0 + ∑' x : {x : α // x ≠ 0}, f x.1 := by
  classical
  have hsub : ∑' x : {x : α // x ≠ 0}, f x.1 = ∑' x : α, ({x : α | x ≠ 0}).indicator f x :=
    tsum_subtype {x : α | x ≠ 0} f
  rw [hf.tsum_eq_add_tsum_ite 0, hsub]; congr 1
  refine tsum_congr fun x ↦ ?_; by_cases hx : x = 0 <;> simp [hx]

/-- The `v`-moment `M_v(ω) = ∑ i, exp(2πi ⟪v, ω i⟫)` of an `n`-point configuration `ω`. -/
def moment {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ω : Fin n → EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ⟪v, ω i⟫_ℝ)

/-- Definitional unfolding of `moment`. -/
theorem moment_def {d n : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    moment v ω = ∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ⟪v, ω i⟫_ℝ) := rfl

@[simp] theorem moment_zero {d n : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    moment 0 ω = n := by simp [moment_def]

/-- Triangle-inequality bound `‖moment v ω‖ ≤ n`. -/
theorem norm_moment_le {d n : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : ‖moment v ω‖ ≤ n := by
  rw [moment_def]
  calc ‖∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ⟪v, ω i⟫_ℝ)‖
      ≤ ∑ i : Fin n, ‖Complex.exp (2 * Real.pi * Complex.I * ⟪v, ω i⟫_ℝ)‖ := norm_sum_le _ _
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ norm_exp_two_pi_I _
    _ = n := by simp

private theorem periodicEnergy_eq_tsum_moment {d n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ZLattice.dual Λ → ℝ} (hc_sum : Summable fun v ↦ |c v|)
    (hg : ∀ x, (g x : ℂ) = ∑' v : ZLattice.dual Λ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    Summable (fun v : {v : ZLattice.dual Λ // v ≠ 0} ↦
      c v.1 * ‖moment (v.1 : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2) ∧
    periodicEnergy g ω = (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g 0 +
      ∑' v : {v : ZLattice.dual Λ // v ≠ 0},
        c v.1 * ‖moment (v.1 : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 := by
  classical
  have hreal_sum : Summable fun v : ZLattice.dual Λ ↦
      c v * ‖moment (v : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 :=
    Summable.of_norm_bounded (hc_sum.mul_right ((n : ℝ) ^ 2)) fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖moment _ ω‖))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_moment_le _ ω) 2) (abs_nonneg _)
  refine ⟨hreal_sum.subtype _, ?_⟩
  have hdiag : periodicEnergy g ω = (∑ i : Fin n, ∑ j : Fin n, g (ω i - ω j)) - (n : ℝ) * g 0 := by
    rw [periodicEnergy_def]
    have hsplit : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, g (ω i - ω j) =
        (∑ j : Fin n, g (ω i - ω j)) - g 0 := fun i ↦ by
      have h := Finset.add_sum_erase Finset.univ (fun j ↦ g (ω i - ω j)) (Finset.mem_univ i)
      rw [sub_self] at h; linarith
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hterm : ∀ i j : Fin n, Summable fun v : ZLattice.dual Λ ↦ (c v : ℂ) * Complex.exp
      (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), ω i - ω j⟫_ℝ) := fun i j ↦
    Summable.of_norm_bounded (by simpa [Complex.norm_real] using hc_sum) fun v ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_two_pi_I, mul_one]
  have hdouble : ((∑ i : Fin n, ∑ j : Fin n, g (ω i - ω j) : ℝ) : ℂ) =
      ∑' v : ZLattice.dual Λ, ((c v * ‖moment (v : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; simp_rw [hg]
    have hswap1 : ∀ i : Fin n, (∑ j : Fin n, ∑' v : ZLattice.dual Λ, (c v : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), ω i - ω j⟫_ℝ)) =
        ∑' v : ZLattice.dual Λ, ∑ j : Fin n, (c v : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), ω i - ω j⟫_ℝ) :=
      fun i ↦ (Summable.tsum_finsetSum fun j _ ↦ hterm i j).symm
    simp_rw [hswap1]; rw [← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hterm i j]
    refine tsum_congr fun v ↦ ?_; simp_rw [← Finset.mul_sum]; congr 1
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      mul_comm (starRingEnd ℂ _) _, moment_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
        ⟪(v : EuclideanSpace ℝ (Fin d)), ω j⟫_ℝ)) = Complex.exp
        (-2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), ω j⟫_ℝ) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [hconj, ← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
  have hre : ∑ i : Fin n, ∑ j : Fin n, g (ω i - ω j) =
      ∑' v : ZLattice.dual Λ, c v * ‖moment (v : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 := by
    rw [← Complex.ofReal_tsum] at hdouble; exact Complex.ofReal_injective hdouble
  rw [hdiag, hre, tsum_eq_zero_add_ne_zero hreal_sum, Submodule.coe_zero, moment_zero,
    Complex.norm_natCast]; ring

/-- Linear programming lower bound for periodic energy: if `g` is `Λ`-CPSD with Fourier
coefficients `c` and `g ≤ F`, then `periodicEnergy F ω ≥ periodicEnergy g ω ≥ n^2 c 0 - n g 0`,
with equality throughout iff `g(ω i - ω j) = F(ω i - ω j)` for all `i ≠ j` and
`c v = 0 ∨ moment v ω = 0` for all `v ≠ 0`. -/
theorem linear_programming_bound {d n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {F g : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ZLattice.dual Λ → ℝ} (hc_sum : Summable fun v ↦ |c v|) (hc_nn : ∀ v ≠ 0, 0 ≤ c v)
    (hg : ∀ x, (g x : ℂ) = ∑' v : ZLattice.dual Λ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (hle : ∀ x, g x ≤ F x) (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    (periodicEnergy g ω ≤ periodicEnergy F ω ∧
      (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g 0 ≤ periodicEnergy g ω) ∧
      (periodicEnergy F ω = (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g 0 ↔
        (∀ i j, i ≠ j → g (ω i - ω j) = F (ω i - ω j)) ∧
        (∀ v : ZLattice.dual Λ, v ≠ 0 →
          c v = 0 ∨ moment (v : EuclideanSpace ℝ (Fin d)) ω = 0)) := by
  have hle_energy : periodicEnergy g ω ≤ periodicEnergy F ω :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle (ω i - ω j)
  obtain ⟨htail_sum, hid⟩ := periodicEnergy_eq_tsum_moment hc_sum hg ω
  have htail_nn : ∀ v : {v : ZLattice.dual Λ // v ≠ 0},
      0 ≤ c v.1 * ‖moment (v.1 : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 := fun v ↦
    mul_nonneg (hc_nn v.1 v.2) (sq_nonneg _)
  have hlb : (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g 0 ≤ periodicEnergy g ω := by
    rw [hid]; exact le_add_of_nonneg_right (tsum_nonneg htail_nn)
  refine ⟨⟨hle_energy, hlb⟩, ⟨fun heq ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩⟩
  · have h1 : periodicEnergy F ω = periodicEnergy g ω := le_antisymm (heq ▸ hlb) hle_energy
    have h2 : periodicEnergy g ω = (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g 0 :=
      le_antisymm (hle_energy.trans heq.le) hlb
    have hdiff0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (F (ω i - ω j) - g (ω i - ω j)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [← periodicEnergy_def, ← periodicEnergy_def, h1, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sub_nonneg.mpr (hle _)] at hdiff0
    have htail0 : ∑' v : {v : ZLattice.dual Λ // v ≠ 0},
        c v.1 * ‖moment (v.1 : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 = 0 := by linarith only [hid, h2]
    refine ⟨fun i j hij ↦ ?_, fun v hv ↦ ?_⟩
    · have hrow := hdiff0 i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sub_nonneg.mpr (hle _)] at hrow
      exact (sub_eq_zero.mp (hrow j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))).symm
    · have hv0 : c v * ‖moment (v : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 = 0 :=
        le_antisymm ((htail_sum.le_tsum ⟨v, hv⟩ fun w _ ↦ htail_nn w).trans htail0.le)
          (htail_nn ⟨v, hv⟩)
      exact (mul_eq_zero.mp hv0).imp_right fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  · have h1 : periodicEnergy F ω = periodicEnergy g ω := Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j hj ↦ (ha i j (Finset.ne_of_mem_erase hj).symm).symm
    have hzero : ∀ v : {v : ZLattice.dual Λ // v ≠ 0},
        c v.1 * ‖moment (v.1 : EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 = 0 := fun ⟨v, hv⟩ ↦ by
      rcases hb v hv with h | h <;> simp [h]
    rw [h1, hid, tsum_congr hzero, tsum_zero, add_zero]

/-- Sufficient criterion for `IsOptimalConfig F ω` from equality in the linear programming bound. -/
theorem isOptimalConfig_of_lp_eq {d n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {F g : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ZLattice.dual Λ → ℝ} (hc_sum : Summable fun v ↦ |c v|) (hc_nn : ∀ v ≠ 0, 0 ≤ c v)
    (hg : ∀ x, (g x : ℂ) = ∑' v : ZLattice.dual Λ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (hle : ∀ x, g x ≤ F x) {ω : Fin n → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ i j, i ≠ j → g (ω i - ω j) = F (ω i - ω j))
    (hb : ∀ v : ZLattice.dual Λ, v ≠ 0 →
      c v = 0 ∨ moment (v : EuclideanSpace ℝ (Fin d)) ω = 0) : IsOptimalConfig F ω := by
  have heq := (linear_programming_bound hc_sum hc_nn hg hle ω).2.mpr ⟨ha, hb⟩
  intro ω'; have hω' := (linear_programming_bound hc_sum hc_nn hg hle ω').1
  linarith [hω'.1, hω'.2, heq]

end LinearProgramming

/-! ### 2. Moments and Moment Index for Coset Lattice Configurations -/

section GeneralMoments

/-- Moments of coset lattice configurations: for `Φ ≤ Λ` and coset representatives `ω` of `Λ ⧸ Φ`,
`moment v ω = κ` if `v ∈ ZLattice.dual Λ` and `0` otherwise. -/
theorem generalmoments {d κ : ℕ} {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (_hΦΛ : Φ ≤ Λ) {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω)
    (v : ZLattice.dual Φ) : moment (v : EuclideanSpace ℝ (Fin d)) ω =
      @ite ℂ ((v : EuclideanSpace ℝ (Fin d)) ∈ ZLattice.dual Λ)
        (Classical.propDecidable _) (κ : ℂ) 0 := by
  classical
  by_cases hvΛ : (v : EuclideanSpace ℝ (Fin d)) ∈ ZLattice.dual Λ
  · simp only [hvΛ, ↓reduceIte, moment_def]
    have hterm : ∀ i : Fin κ, Complex.exp (2 * Real.pi * Complex.I *
        ⟪(v : EuclideanSpace ℝ (Fin d)), ω i⟫_ℝ) = 1 := fun i ↦ by
      obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hvΛ (ω i) (hω.1 i)
      rw [hm, show 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    simp [hterm]
  · simp only [hvΛ, ↓reduceIte]; rw [ZLattice.mem_dual] at hvΛ; push Not at hvΛ
    obtain ⟨x₀, hx₀Λ, hx₀_not⟩ := hvΛ
    let z₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x₀⟫_ℝ)
    have hz₀_ne : z₀ ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, mul_zero, add_zero, zero_mul,
        Complex.mul_re, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at him
      exact hx₀_not m (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith))
    let shift : Fin κ → Fin κ := fun i ↦ (hω.2 (x₀ + ω i) (add_mem hx₀Λ (hω.1 i))).choose
    have hshift_spec : ∀ i, (x₀ + ω i) - ω (shift i) ∈ Φ := fun i ↦
      (hω.2 (x₀ + ω i) (add_mem hx₀Λ (hω.1 i))).choose_spec.1
    have hshift_inj : Function.Injective shift := fun i j hij ↦ by
      have hi := hshift_spec i; have hj := hshift_spec j; rw [← hij] at hj
      exact (hω.2 (ω i) (hω.1 i)).unique (by simp)
        (by rw [show ω i - ω j = ((x₀ + ω i) - ω (shift i)) - ((x₀ + ω j) - ω (shift i)) by abel]
            exact sub_mem hi hj)
    let eShift : Fin κ ≃ Fin κ := Equiv.ofBijective shift
      ((Fintype.bijective_iff_injective_and_card shift).mpr ⟨hshift_inj, rfl⟩)
    have hmul : z₀ * moment (v : EuclideanSpace ℝ (Fin d)) ω =
        moment (v : EuclideanSpace ℝ (Fin d)) ω := by
      rw [moment_def, Finset.mul_sum]
      calc ∑ i : Fin κ, z₀ * Complex.exp
            (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), ω i⟫_ℝ)
          = ∑ i : Fin κ, Complex.exp (2 * Real.pi * Complex.I *
              ⟪(v : EuclideanSpace ℝ (Fin d)), ω (eShift i)⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp v.2 ((x₀ + ω i) - ω (shift i)) (hshift_spec i)
            have hinner : ⟪(v : EuclideanSpace ℝ (Fin d)), x₀⟫_ℝ +
                ⟪(v : EuclideanSpace ℝ (Fin d)), ω i⟫_ℝ =
                ⟪(v : EuclideanSpace ℝ (Fin d)), ω (eShift i)⟫_ℝ + (m : ℝ) := by
              change _ = ⟪(v : EuclideanSpace ℝ (Fin d)), ω (shift i)⟫_ℝ + (m : ℝ)
              rw [← hm, inner_sub_right, inner_add_right]; ring
            dsimp only [z₀]
            rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, hinner, Complex.ofReal_add,
              mul_add, Complex.exp_add, show 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) =
              (m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I, mul_one]
        _ = moment (v : EuclideanSpace ℝ (Fin d)) ω := by
            rw [moment_def]; exact Fintype.sum_equiv eShift _ _ fun _ ↦ rfl
    exact mul_left_cancel₀ (sub_ne_zero.mpr hz₀_ne) (by linear_combination hmul)

/-- Point-symmetry invariance of `moment v ω` when `pointSymGroup Φ ≤ pointSymGroup Λ`. -/
theorem generalmoments_sym {d κ : ℕ} {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (hΦΛ : Φ ≤ Λ) (hSym : pointSymGroup Φ ≤ pointSymGroup Λ)
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω)
    (σ : pointSymGroup Φ) (v : ZLattice.dual Φ) :
    moment ((σ • v : ZLattice.dual Φ) : EuclideanSpace ℝ (Fin d)) ω =
      moment (v : EuclideanSpace ℝ (Fin d)) ω := by
  classical
  rw [generalmoments hΦΛ hω (σ • v), generalmoments hΦΛ hω v, coe_pointSym_smul_dual]
  have hmem : σ.1 (v : EuclideanSpace ℝ (Fin d)) ∈ ZLattice.dual Λ ↔
      (v : EuclideanSpace ℝ (Fin d)) ∈ ZLattice.dual Λ :=
    (mem_pointSymGroup_iff (ZLattice.dual Λ) σ.1).mp
      (pointSymGroup_le_pointSymGroup_dual Λ (hSym σ.2)) v.1
  simp only [hmem]

/-- The moment index `ℐ_Φ(ω) = {v ∈ Φ^* | M_v(ω) = 0}` of a configuration `ω`. -/
def momentIndex {d n : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : Set (ZLattice.dual Φ) :=
  {v | moment (v : EuclideanSpace ℝ (Fin d)) ω = 0}

@[simp]
theorem mem_momentIndex_iff {d n : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (v : ZLattice.dual Φ) :
    v ∈ momentIndex Φ ω ↔ moment (v : EuclideanSpace ℝ (Fin d)) ω = 0 := Iff.rfl

/-- For `Φ ≤ Λ`, `m > 0`, `κ > 0`, and coset representatives `ω` of `((1 / m) • Λ) ⧸ Φ`,
`momentIndex Φ ω = {v ∈ Φ^* | (v : ℝ^d) ∉ m • Λ^*}`. -/
theorem momentIndex_smul_inv {d κ m : ℕ} {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (hΦΛ : Φ ≤ Λ) (hκ : 0 < κ) (hm : 0 < m)
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ ((m : ℝ)⁻¹ • Λ) ω) :
    momentIndex Φ ω =
      {v : ZLattice.dual Φ | (v : EuclideanSpace ℝ (Fin d)) ∉ (m : ℝ) • ZLattice.dual Λ} := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hκ0 : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  have hΦ_le : Φ ≤ (m : ℝ)⁻¹ • Λ := fun v hv ↦ by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨(m : ℝ) • v, hΦΛ (by rw [Nat.cast_smul_eq_nsmul]; exact Φ.nsmul_mem hv m),
      by rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]⟩
  ext v; rw [mem_momentIndex_iff, Set.mem_ofPred_eq, generalmoments hΦ_le hω v,
    ZLattice.dual_smul Λ (inv_ne_zero hm0), inv_inv]
  by_cases hv : (v : EuclideanSpace ℝ (Fin d)) ∈ (m : ℝ) • ZLattice.dual Λ <;> simp [hv, hκ0]

end GeneralMoments

/-! ### 3. Gaussian Periodizations on Rectangular and Coset Lattices -/

section ThetaFnRectLattice

private lemma summable_pi_prod_of_nonneg {r : ℕ} {α : Type*} {g : Fin r → α → ℝ}
    (hg_nn : ∀ j a, 0 ≤ g j a) (hg_sum : ∀ j, Summable (g j)) :
    Summable (fun k : Fin r → α ↦ ∏ j, g j (k j)) ∧
      (∑' k : Fin r → α, ∏ j, g j (k j)) = ∏ j, ∑' a : α, g j a := by
  induction r with
  | zero =>
    exact ⟨(hasSum_fintype _).summable,
      by simp [tsum_fintype, Subsingleton.elim _ (Fin.elim0 : Fin 0 → α)]⟩
  | succ r ih =>
    obtain ⟨h_tail, h_tsum_tail⟩ := ih (fun j a ↦ hg_nn j.succ a) (fun j ↦ hg_sum j.succ)
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) := Fin.consEquiv (fun _ : Fin (r + 1) ↦ α)
    have hprod_eq : ∀ p : α × (Fin r → α),
        (∏ j : Fin (r + 1), g j (e p j)) = g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) :=
      fun p ↦ by rw [Fin.prod_univ_succ]; simp [e]
    have hp_nn : ∀ p : α × (Fin r → α), 0 ≤ g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) :=
      fun p ↦ mul_nonneg (hg_nn 0 p.1) (Finset.prod_nonneg fun j _ ↦ hg_nn j.succ (p.2 j))
    have hp_sum : Summable fun p : α × (Fin r → α) ↦ g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) := by
      rw [summable_prod_of_nonneg hp_nn]; refine ⟨fun a ↦ h_tail.mul_left (g 0 a), ?_⟩
      simp_rw [tsum_mul_left]; exact (hg_sum 0).mul_right _
    refine ⟨e.summable_iff.mp (hp_sum.congr fun p ↦ (hprod_eq p).symm), ?_⟩
    rw [← e.tsum_eq, tsum_congr hprod_eq, ← (hg_sum 0).tsum_mul_tsum h_tail hp_sum,
      h_tsum_tail, Fin.prod_univ_succ]

/-- Tensor-product factorization of the Gaussian periodic potential on `rectLattice r`. -/
theorem gaussianPeriodicPotential_rectLattice {d : ℕ} {a : ℝ} (ha : 0 < a)
    {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPeriodicPotential a (rectLattice r) x =
      ∏ i : Fin d, ∑' k : ℤ, Real.exp (-a * (x i + (k : ℝ) * r i) ^ 2) := by
  let e : (Fin d → ℤ) ≃ rectLattice r :=
    { toFun := fun k ↦ ⟨WithLp.toLp 2 fun i ↦ (k i : ℝ) * r i,
        (mem_rectLattice_iff r _).mpr ⟨k, fun _ ↦ rfl⟩⟩
      invFun := fun v i ↦ round (v.1 i / r i)
      left_inv := fun k ↦ by
        ext i; change round ((k i : ℝ) * r i / r i) = k i
        rw [mul_div_cancel_right₀ _ (hr i), round_intCast]
      right_inv := fun v ↦ by
        ext i; obtain ⟨k, hk⟩ := (mem_rectLattice_iff r v.1).mp v.2
        change (round (v.1 i / r i) : ℝ) * r i = v.1 i
        rw [hk i, mul_div_cancel_right₀ _ (hr i), round_intCast] }
  rw [gaussianPeriodicPotential_def, periodizePotential_def, ← e.tsum_eq]
  have hterm : ∀ k : Fin d → ℤ, Real.exp (-a * ‖x + (e k : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      ∏ i : Fin d, Real.exp (-a * (x i + (k i : ℝ) * r i) ^ 2) := fun k ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]; rfl
  simp_rw [hterm]
  refine (summable_pi_prod_of_nonneg
    (g := fun i (k : ℤ) ↦ Real.exp (-a * (x i + (k : ℝ) * r i) ^ 2))
    (fun _ _ ↦ (Real.exp_pos _).le) fun i ↦ ?_).2
  let eℤ : ℤ ≃ (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) :=
    { toFun := fun k ↦ ⟨(k : ℝ), Submodule.mem_span_singleton.mpr ⟨k, by simp⟩⟩
      invFun := fun v ↦ round v.1
      left_inv := fun k ↦ round_intCast k
      right_inv := fun v ↦ Subtype.ext (by
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp v.2
        change ((round (v.1) : ℤ) : ℝ) = v.1; rw [← hk, zsmul_eq_mul, mul_one, round_intCast]) }
  have hL := ZLattice.summable_exp_neg_mul_norm_add_sq
    (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (mul_pos ha (sq_pos_of_ne_zero (hr i))) (x i / r i)
  refine (eℤ.summable_iff.mpr hL).congr fun k ↦ ?_
  change Real.exp (-(a * r i ^ 2) * ‖x i / r i + (k : ℝ)‖ ^ 2) = _
  rw [Real.norm_eq_abs, sq_abs]; congr 1; field_simp [hr i]

/-- Coset decomposition of a periodized potential over `Λ ⧸ Φ`. -/
theorem periodizePotential_coset_sum {d κ : ℕ} {f : ℝ → ℝ}
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} (hΦΛ : Φ ≤ Λ)
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω)
    (x : EuclideanSpace ℝ (Fin d))
    (hsum : Summable fun v : Λ ↦ f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) :
    periodizePotential f Λ x = ∑ i : Fin κ, periodizePotential f Φ (x + ω i) := by
  classical
  let e : (Fin κ × Φ) ≃ Λ :=
    { toFun := fun p ↦ ⟨ω p.1 + p.2.1, add_mem (hω.1 p.1) (hΦΛ p.2.2)⟩
      invFun := fun v ↦
        ⟨(hω.2 v.1 v.2).choose, ⟨v.1 - ω (hω.2 v.1 v.2).choose, (hω.2 v.1 v.2).choose_spec.1⟩⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        set j := (hω.2 (ω i + u.1) (add_mem (hω.1 i) (hΦΛ u.2))).choose
        have huniq : j = i := (hω.2 (ω i + u.1) (add_mem (hω.1 i) (hΦΛ u.2))).unique
          ((hω.2 (ω i + u.1) (add_mem (hω.1 i) (hΦΛ u.2))).choose_spec.1) (by simp [u.2])
        refine Prod.ext huniq (Subtype.ext ?_); change (ω i + u.1) - ω j = u.1
        rw [huniq, add_sub_cancel_left]
      right_inv := fun v ↦ Subtype.ext (by simp) }
  rw [periodizePotential_def, ← e.tsum_eq]
  have hsum' : Summable fun p : Fin κ × Φ ↦ f (‖x + (e p : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
    e.summable_iff.mpr hsum
  rw [hsum'.tsum_prod' (fun i ↦ hsum'.comp_injective (Prod.mk_right_injective i)), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun u ↦ ?_
  change f (‖x + (ω i + u.1)‖ ^ 2) = f (‖(x + ω i) + u.1‖ ^ 2); rw [add_assoc]

/-- Coset decomposition of `gaussianPeriodicPotential a Λ` over `Λ ⧸ Φ`. -/
theorem gaussianPeriodicPotential_coset_sum {d κ : ℕ} {a : ℝ} (ha : 0 < a)
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology Λ] (hΦΛ : Φ ≤ Λ)
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω)
    (x : EuclideanSpace ℝ (Fin d)) : gaussianPeriodicPotential a Λ x =
      ∑ i : Fin κ, gaussianPeriodicPotential a Φ (x + ω i) :=
  periodizePotential_coset_sum hΦΛ hω x (summable_gaussianPeriodicPotential ha Λ x)

/-- Coset-and-tensor-product factorization of `gaussianPeriodicPotential a Λ` when `Λ` contains
a rectangular sublattice `rectLattice r`. -/
theorem thetafnrectlattice {d κ : ℕ} {a : ℝ} (ha : 0 < a)
    {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology Λ] (hrect : rectLattice r ≤ Λ)
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps (rectLattice r) Λ ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPeriodicPotential a Λ x =
      ∑ i : Fin κ, ∏ j : Fin d, ∑' k : ℤ, Real.exp (-a * (x j + ω i j + (k : ℝ) * r j) ^ 2) := by
  rw [gaussianPeriodicPotential_coset_sum ha hrect hω x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaussianPeriodicPotential_rectLattice ha hr (x + ω i)]
  refine Finset.prod_congr rfl fun j _ ↦ tsum_congr fun k ↦ ?_; simp

end ThetaFnRectLattice

/-! ### 4. Polynomial LP Framework (`genlinpoly`, `mukd`) and Errata Counterexamples -/

section PolyLPFramework

private lemma poly_lp_invariance_and_le {d : ℕ}
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (hH : coordReflGroup d ≤ pointSymGroup Φ)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hrect : rectLattice a ≤ Φ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sym : ∀ σ ∈ pointSymGroup Φ, ∀ v ∈ Φ, ∀ x, F (σ x + v) = F x)
    (Δ : Set (EuclideanSpace ℝ (Fin d)))
    (hΔ : ∀ x, ∃ y ∈ Δ, ∃ σ ∈ pointSymGroup Φ, ∃ v ∈ Φ, x = σ y + v) (c : ZLattice.dual Φ → ℝ)
    (hc_sym : ∀ (σ : pointSymGroup Φ) (v : ZLattice.dual Φ), c (σ • v) = c v)
    (g_tilde : (Fin d → ℝ) → ℝ)
    (hg : ∀ x, (g_tilde (cosTransform a x) : ℂ) = ∑' v : ZLattice.dual Φ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (hle : ∀ t ∈ cosTransform a '' Δ, g_tilde t ≤ F (invCosTransform a t)) :
    (∀ v ∈ Φ, ∀ x, g_tilde (cosTransform a (x + v)) = g_tilde (cosTransform a x)) ∧
    (∀ (σ : pointSymGroup Φ) x, g_tilde (cosTransform a (σ.1 x)) = g_tilde (cosTransform a x)) ∧
    (∀ x, F (invCosTransform a (cosTransform a x)) = F x) ∧
    (∀ x, g_tilde (cosTransform a x) ≤ F x) := by
  have hg_per : ∀ v ∈ Φ, ∀ x, g_tilde (cosTransform a (x + v)) = g_tilde (cosTransform a x) :=
    fun v hv x ↦ Complex.ofReal_injective (periodic_of_hasSum_fourier hg hv x)
  have hg_sym : ∀ (σ : pointSymGroup Φ) x,
      g_tilde (cosTransform a (σ.1 x)) = g_tilde (cosTransform a x) := fun σ x ↦ by
    apply Complex.ofReal_injective; rw [hg (σ.1 x), hg x, ← (MulAction.toPerm σ).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    change (c (σ • v) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
      ⟪σ.1 (v : EuclideanSpace ℝ (Fin d)), σ.1 x⟫_ℝ) = _
    rw [hc_sym σ v, σ.1.inner_map_map]
  have hF_inv := eq_of_S_invariance_invCosTransform hH (fun i ↦ (ha i).ne') hrect hF_sym
  refine ⟨hg_per, hg_sym, hF_inv, fun x ↦ ?_⟩
  obtain ⟨y, hyΔ, σ, hσ, v, hv, rfl⟩ := hΔ x
  rw [hg_per v hv, hg_sym ⟨σ, hσ⟩ y, hF_sym σ hσ v hv y, ← hF_inv y]
  exact hle (cosTransform a y) ⟨y, hyΔ, rfl⟩

/-- Polynomial linear programming bound in cosine coordinates `cosTransform a` for an
`S_Φ`-invariant potential `F` when `coordReflGroup d ≤ pointSymGroup Φ`. -/
theorem general_poly_lp_bound {d n : ℕ}
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (hH : coordReflGroup d ≤ pointSymGroup Φ)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hrect : rectLattice a ≤ Φ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sym : ∀ σ ∈ pointSymGroup Φ, ∀ v ∈ Φ, ∀ x, F (σ x + v) = F x)
    (Δ : Set (EuclideanSpace ℝ (Fin d)))
    (hΔ : ∀ x, ∃ y ∈ Δ, ∃ σ ∈ pointSymGroup Φ, ∃ v ∈ Φ, x = σ y + v)
    (c : ZLattice.dual Φ → ℝ) (hc_nn : ∀ v ≠ 0, 0 ≤ c v) (hc_sum : Summable fun v ↦ |c v|)
    (hc_sym : ∀ (σ : pointSymGroup Φ) (v : ZLattice.dual Φ), c (σ • v) = c v)
    (g_tilde : (Fin d → ℝ) → ℝ)
    (hg : ∀ x, (g_tilde (cosTransform a x) : ℂ) = ∑' v : ZLattice.dual Φ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (hle : ∀ t ∈ cosTransform a '' Δ, g_tilde t ≤ F (invCosTransform a t))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    (periodicEnergy (fun x ↦ g_tilde (cosTransform a x)) ω ≤ periodicEnergy F ω ∧
      (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g_tilde (fun _ ↦ 1) ≤
        periodicEnergy (fun x ↦ g_tilde (cosTransform a x)) ω) ∧
      (periodicEnergy F ω = (n : ℝ) ^ 2 * c 0 - (n : ℝ) * g_tilde (fun _ ↦ 1) ↔
        (∀ t ∈ cosTransform a '' {y | ∃ i j : Fin n, i ≠ j ∧ y = ω i - ω j},
          g_tilde t = F (invCosTransform a t)) ∧
        (∀ v : ZLattice.dual Φ, v ≠ 0 →
          c v = 0 ∨ moment (v : EuclideanSpace ℝ (Fin d)) ω = 0)) := by
  obtain ⟨_, _, hF_inv, hle_all⟩ :=
    poly_lp_invariance_and_le Φ hH ha hrect hF_sym Δ hΔ c hc_sym g_tilde hg hle
  have hlp := linear_programming_bound hc_sum hc_nn hg hle_all ω
  rw [show g_tilde (cosTransform a 0) = g_tilde (fun _ ↦ 1) by simp] at hlp
  refine ⟨hlp.1, hlp.2.trans (and_congr ⟨fun h t ⟨y, ⟨i, j, hij, hy⟩, ht⟩ ↦ ?_,
    fun h i j hij ↦ ?_⟩ Iff.rfl)⟩
  · subst hy ht; exact (h i j hij).trans (hF_inv (ω i - ω j)).symm
  · exact (h (cosTransform a (ω i - ω j)) ⟨ω i - ω j, ⟨i, j, hij, rfl⟩, rfl⟩).trans
      (hF_inv (ω i - ω j))

/-- Optimality criterion for coset configurations `ω` representing `((1 / m) • Λ) ⧸ Φ` via a
magic interpolant `g_tilde` on `cosTransform a '' Δ`. -/
theorem isOptimalConfig_of_magic_interpolant {d κ m : ℕ}
    (Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (hΦΛ : Φ ≤ Λ) (hH : coordReflGroup d ≤ pointSymGroup Φ)
    (hSym : pointSymGroup Φ ≤ pointSymGroup Λ) (hm : 0 < m)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hrect : rectLattice a ≤ Φ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sym : ∀ σ ∈ pointSymGroup Φ, ∀ v ∈ Φ, ∀ x, F (σ x + v) = F x)
    (Δ : Set (EuclideanSpace ℝ (Fin d)))
    (hΔ : ∀ x, ∃ y ∈ Δ, ∃ σ ∈ pointSymGroup Φ, ∃ v ∈ Φ, x = σ y + v)
    (c : ZLattice.dual Φ → ℝ) (hc_nn : ∀ v ≠ 0, 0 ≤ c v) (hc_sum : Summable fun v ↦ |c v|)
    (hc_sym : ∀ (σ : pointSymGroup Φ) (v : ZLattice.dual Φ), c (σ • v) = c v)
    (g_tilde : (Fin d → ℝ) → ℝ)
    (hg : ∀ x, (g_tilde (cosTransform a x) : ℂ) = ∑' v : ZLattice.dual Φ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (hle : ∀ t ∈ cosTransform a '' Δ, g_tilde t ≤ F (invCosTransform a t))
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ ((m : ℝ)⁻¹ • Λ) ω)
    (hc_vanish : ∀ v : ZLattice.dual Φ, v ≠ 0 →
      (v : EuclideanSpace ℝ (Fin d)) ∈ (m : ℝ) • ZLattice.dual Λ → c v = 0)
    (heq : ∀ t ∈ (cosTransform a ''
        (((((m : ℝ)⁻¹ : ℝ) • Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)) \ {fun _ ↦ 1},
        g_tilde t = F (invCosTransform a t)) : IsOptimalConfig F ω := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hΦ_le : Φ ≤ (m : ℝ)⁻¹ • Λ := fun v hv ↦ by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨(m : ℝ) • v, hΦΛ (by rw [Nat.cast_smul_eq_nsmul]; exact Φ.nsmul_mem hv m),
      by rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]⟩
  obtain ⟨hg_per, hg_sym, hF_inv, hle_all⟩ :=
    poly_lp_invariance_and_le Φ hH ha hrect hF_sym Δ hΔ c hc_sym g_tilde hg hle
  refine isOptimalConfig_of_lp_eq hc_sum hc_nn hg hle_all (fun i j hij ↦ ?_) fun v hv0 ↦ ?_
  · have hdiff_nmem : ω i - ω j ∉ Φ := fun hm ↦ hij ((hω.2 (ω i) (hω.1 i)).unique (by simp) hm)
    obtain ⟨y, hyΔ, σ, hσ, v, hv, hxy⟩ := hΔ (ω i - ω j)
    have hy_mem : y ∈ (m : ℝ)⁻¹ • Λ := by
      have hσ' : σ ∈ pointSymGroup ((m : ℝ)⁻¹ • Λ) := by
        rw [pointSymGroup_smul Λ (inv_ne_zero hm0)]; exact hSym hσ
      exact ((mem_pointSymGroup_iff _ σ).mp hσ' y).mp ((show σ y = (ω i - ω j) - v by
        rw [hxy]; abel) ▸ sub_mem (sub_mem (hω.1 i) (hω.1 j)) (hΦ_le hv))
    have hy_nmem : y ∉ Φ := fun hyΦ ↦ hdiff_nmem
      (hxy ▸ add_mem (((mem_pointSymGroup_iff Φ σ).mp hσ y).mpr hyΦ) hv)
    have hcos_ne : cosTransform a y ≠ fun _ ↦ 1 := fun hcos1 ↦ hy_nmem <| hrect <| by
      rw [mem_rectLattice_iff]
      have hex : ∀ i, ∃ k : ℤ, y i = (k : ℝ) * a i := fun i ↦ by
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (congrFun hcos1 i)
        refine ⟨k, ?_⟩; field_simp [(ha i).ne', (by positivity : 2 * Real.pi ≠ 0)] at hk ⊢; linarith
      exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩
    rw [hxy, hg_per v hv, hg_sym ⟨σ, hσ⟩ y, hF_sym σ hσ v hv y, ← hF_inv y]
    exact heq (cosTransform a y) ⟨⟨y, ⟨hy_mem, hyΔ⟩, rfl⟩, hcos_ne⟩
  · rw [generalmoments hΦ_le hω v, ZLattice.dual_smul Λ (inv_ne_zero hm0), inv_inv]
    by_cases hvΛ : (v : EuclideanSpace ℝ (Fin d)) ∈ (m : ℝ) • ZLattice.dual Λ
    · simp only [hvΛ, ↓reduceIte]; exact Or.inl (hc_vanish v hv0 hvΛ)
    · simp [hvΛ]

/-- Counterexample on `rectLattice (fun _ : Fin 1 ↦ 1)` (`ℤ ⊆ ℝ¹`) showing that `periodicEnergy g ω`
can strictly exceed `(n : ℝ) ^ 2 * c 0 - (n : ℝ) * g 0` when `g` has a positive nonzero Fourier
mode (`=` in `\eqref{TildeLB}` should be `≥`). -/
theorem strict_gt_lp_lower_bound_counterexample :
    let Φ := rectLattice (fun _ : Fin 1 ↦ (1 : ℝ))
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x 0)
    let ω : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    IsCPSD Φ g ∧ (2 : ℝ) ^ 2 * (0 : ℝ) - (2 : ℝ) * g 0 < periodicEnergy g ω := by
  classical
  let Φ := rectLattice (fun _ : Fin 1 ↦ (1 : ℝ))
  let v₁ : ZLattice.dual Φ := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [dual_rectLattice (fun _ ↦ one_ne_zero), mem_rectLattice_iff]
    exact ⟨fun _ ↦ 1, fun i ↦ by fin_cases i; simp⟩⟩
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : ZLattice.dual Φ ↦ z.1 0) h
    simp [v₁] at this
  have hv_neg : -v₁ ≠ v₁ := fun h ↦ by
    have := congrArg (fun z : ZLattice.dual Φ ↦ z.1 0) h
    simp [v₁] at this; linarith
  let c : ZLattice.dual Φ → ℝ := fun v ↦ if v = v₁ ∨ v = -v₁ then 1 else 0
  refine ⟨⟨c, ?_, ?_, fun x ↦ ?_⟩, ?_⟩
  · refine summable_of_ne_finset_zero (s := {v₁, -v₁}) fun v hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [c, hv.1, hv.2]
  · intro v _; dsimp [c]; split_ifs <;> norm_num
  · rw [tsum_eq_sum (s := {v₁, -v₁}) fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [c, hv.1, hv.2]]
    rw [Finset.sum_pair hv_neg.symm]
    simp only [c, true_or, or_true, ↓reduceIte, Complex.ofReal_one, one_mul]
    have hin1 : ⟪(v₁ : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ = x 0 := by
      simp [v₁, EuclideanSpace.inner_single_left]
    have hin2 : ⟪((-v₁ : ZLattice.dual Φ) : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ = -x 0 := by
      simp [v₁, inner_neg_left, EuclideanSpace.inner_single_left]
    rw [hin1, hin2,
      show 2 * Real.pi * Complex.I * (x 0 : ℂ) = ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show 2 * Real.pi * Complex.I * ((-x 0 : ℝ) : ℂ) =
        (-(2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  · simp [periodicEnergy_def, Real.cos_zero]

/-- Counterexample on `rectLattice (fun _ : Fin 1 ↦ 1)` (`ℤ ⊆ ℝ¹`) showing that at `v = 0`, an
optimal constant CPSD interpolant `g = 1` for `F = 1` achieves equality in the LP bound with
`c 0 * moment 0 ω ≠ 0` and `c 0 ≠ 0` (`v ≠ 0` is required in condition 2 of `genlinpoly` and
condition 1 of `mukd`). -/
theorem zero_mode_moment_mul_ne_zero_counterexample :
    let Φ := rectLattice (fun _ : Fin 1 ↦ (1 : ℝ))
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let c : ZLattice.dual Φ → ℝ := fun v ↦ if v = 0 then 1 else 0
    let ω : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 (1 / 2)]
    IsCosetReps Φ ((2 : ℝ)⁻¹ • Φ) ω ∧
      periodicEnergy F ω = (2 : ℝ) ^ 2 * c 0 - (2 : ℝ) * F 0 ∧
      (c 0 : ℂ) * moment (0 : EuclideanSpace ℝ (Fin 1)) ω ≠ 0 ∧ c 0 ≠ 0 := by
  classical
  intro Φ F c ω
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact zero_mem _
    · rw [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
      · rw [mem_rectLattice_iff]; exact ⟨fun _ ↦ 1, fun j ↦ by fin_cases j; simp⟩
      · ext j; fin_cases j; simp [ω]
  · intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨k, hk⟩ := (mem_rectLattice_iff _ w).mp hw
    by_cases hev : Even (k 0)
    · obtain ⟨q, hq⟩ := hev
      refine ⟨0, ?_, fun j hj ↦ ?_⟩
      · dsimp only [Φ, ω]; rw [mem_rectLattice_iff]
        exact ⟨fun _ ↦ q, fun i ↦ by fin_cases i; simp [hk 0, hq]; ring⟩
      · fin_cases j; · rfl
        exfalso
        obtain ⟨m, hm⟩ := (mem_rectLattice_iff _ _).mp hj
        have h0 := hm 0
        have hω1 : (ω 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 / 2 := by simp [ω]
        change (2 : ℝ)⁻¹ * w 0 - (ω 1 : EuclideanSpace ℝ (Fin 1)) 0 = (m 0 : ℝ) * 1 at h0
        rw [hk 0, hq, hω1] at h0; push_cast at h0
        have h2 : (2 : ℝ) * q - 1 = 2 * m 0 := by linarith
        have h2z : 2 * q - 1 = 2 * m 0 := by exact_mod_cast h2
        omega
    · obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hev
      refine ⟨1, ?_, fun j hj ↦ ?_⟩
      · dsimp only [Φ, ω]; rw [mem_rectLattice_iff]
        refine ⟨fun _ ↦ q, fun i ↦ ?_⟩
        fin_cases i
        change (2 : ℝ)⁻¹ * w 0 - (ω 1 : EuclideanSpace ℝ (Fin 1)) 0 = (q : ℝ) * 1
        have hω1 : (ω 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 / 2 := by simp [ω]
        rw [hk 0, hq, hω1]; push_cast; ring
      · fin_cases j
        · exfalso
          obtain ⟨m, hm⟩ := (mem_rectLattice_iff _ _).mp hj
          have h0 := hm 0
          have hω0 : (ω 0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by simp [ω]
          change (2 : ℝ)⁻¹ * w 0 - (ω 0 : EuclideanSpace ℝ (Fin 1)) 0 = (m 0 : ℝ) * 1 at h0
          rw [hk 0, hq, hω0] at h0; push_cast at h0
          have h2 : (2 : ℝ) * q + 1 = 2 * m 0 := by linarith
          have h2z : 2 * q + 1 = 2 * m 0 := by exact_mod_cast h2
          omega
        · rfl
  · simp [periodicEnergy_def, F, c]; norm_num
  · simp [c, moment_zero]
  · simp [c]

end PolyLPFramework

end

end Papers.arxiv_2307_15822
