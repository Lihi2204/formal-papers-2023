module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.PoleReduction

/-!
# Pole Dynamics and Calogero–Moser–Sutherland Reduction (Section 4.1)

Formalizes Proposition 4.1 (`(4.2)`–`(4.5)`) and Remark 4.1 (`(4.6)`) of Matsuno
(`arXiv:2302.05108v1`).

## Main declarations

- `Papers.arxiv_2302_05108.prop4_1_pole_dynamics`: Proposition 4.1 (`(4.2)`–`(4.5)`).
- `Papers.arxiv_2302_05108.hasDerivAt_poleAmpA_of_ode`,
  `Papers.arxiv_2302_05108.remark4_1_constraint_preserved`: Remark 4.1 preservation of `(4.5)`.
- `Papers.arxiv_2302_05108.remark4_1_trig_calogero_moser`: Remark 4.1 (`(4.6)`).

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Section 4.1 (Proposition 4.1 `(4.2)`–`(4.5)` and Remark 4.1 `(4.6)`).

## Formalization Notes

- In Proposition 4.1 (`preprintR.tex`, lines 568–569), `(4.3)` prints `\Phi'(x_j - x_k)` where
  the second-order pole balance requires `\Phi(x_j - x_k)`, and `(4.4)` prints
  `-2{\rm i}\sum_{k\ne j} c_k^*\Phi'(x_j - x_k)` where the first-order pole balance (and
  compatibility with `(4.6)`) requires `-2{\rm i}\sum_{l\ne j} (c_j - c_l)\Phi'(x_j - x_l)`.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Filter Topology

public section

noncomputable section

private noncomputable def poleResidualMeromorphic {N : ℕ} (k β : ℝ)
    (c_t x_t dx_t dc_t : Fin N → ℂ) (z : ℂ) : ℂ :=
  let A := poleAmpA k β c_t x_t
  (∑ m : Fin N,
    (2 * c_t m * (A m - Complex.I) * (cotKernel k (z - x_t m)) ^ 3 +
      (c_t m * dx_t m + 2 * Complex.I * (β : ℂ) * A m) * cotKernelDeriv k (z - x_t m) +
      (-dc_t m + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * (A m - Complex.I)) *
        cotKernel k (z - x_t m))) -
  2 * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
    c_t l * A m * cotKernel k (z - x_t l) * cotKernelDeriv k (z - x_t m)

private noncomputable def clearedPoleResidual {N : ℕ} (k β : ℝ)
    (c_t x_t dx_t dc_t : Fin N → ℂ) (z : ℂ) : ℂ :=
  let A := poleAmpA k β c_t x_t
  let s : Fin N → ℂ := fun m ↦ Complex.sin ((k : ℂ) * (z - x_t m) / 2)
  let ccos : Fin N → ℂ := fun m ↦ Complex.cos ((k : ℂ) * (z - x_t m) / 2)
  (∑ m : Fin N, (∏ i ∈ Finset.univ.erase m, s i) ^ 3 *
    (2 * c_t m * (A m - Complex.I) * (((k / 2 : ℝ) : ℂ) * ccos m) ^ 3 +
      (c_t m * dx_t m + 2 * Complex.I * (β : ℂ) * A m) * (-((k ^ 2 / 4 : ℝ) : ℂ) * s m) +
      (-dc_t m + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * (A m - Complex.I)) *
        (((k / 2 : ℝ) : ℂ) * ccos m * (s m) ^ 2))) -
  2 * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
    ((s l) ^ 2 * s m * (∏ i ∈ (Finset.univ.erase m).erase l, s i) ^ 3) *
    (c_t l * A m * (((k / 2 : ℝ) : ℂ) * ccos l) * (-((k ^ 2 / 4 : ℝ) : ℂ)))

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun z : ℂ ↦ ∏ i ∈ insert a s, f i z) = fun z : ℂ ↦ f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma clearedPoleResidual_differentiable {N : ℕ} (k β : ℝ)
    (c_t x_t dx_t dc_t : Fin N → ℂ) :
    Differentiable ℂ (clearedPoleResidual k β c_t x_t dx_t dc_t) := by
  unfold clearedPoleResidual; dsimp only
  have hs_diff (m : Fin N) :
      Differentiable ℂ (fun z : ℂ ↦ Complex.sin ((k : ℂ) * (z - x_t m) / 2)) :=
    Complex.differentiable_sin.comp
      (((differentiable_id.sub (differentiable_const _)).const_mul _).div_const _)
  have hc_diff (m : Fin N) :
      Differentiable ℂ (fun z : ℂ ↦ Complex.cos ((k : ℂ) * (z - x_t m) / 2)) :=
    Complex.differentiable_cos.comp
      (((differentiable_id.sub (differentiable_const _)).const_mul _).div_const _)
  refine Differentiable.sub (Differentiable.fun_sum fun m _ ↦ ?_)
    ((Differentiable.fun_sum fun m _ ↦ Differentiable.fun_sum fun l _ ↦ ?_).const_mul 2)
  · refine Differentiable.mul
      ((differentiable_finset_prod _ _ fun i _ ↦ hs_diff i).pow 3) ?_
    exact (((((hc_diff m).const_mul _).pow 3).const_mul _).add
      (((hs_diff m).const_mul _).const_mul _)).add
      ((((hc_diff m).const_mul _).mul ((hs_diff m).pow 2)).const_mul _)
  · refine Differentiable.mul
      ((((hs_diff l).pow 2).mul (hs_diff m)).mul
        ((differentiable_finset_prod _ _ fun i _ ↦ hs_diff i).pow 3)) ?_
    exact (((hc_diff l).const_mul _).const_mul _).mul_const _

private lemma clearedPoleResidual_eq_mul {N : ℕ} (k β : ℝ)
    (c_t x_t dx_t dc_t : Fin N → ℂ) {z : ℂ}
    (hsin : ∀ m : Fin N, Complex.sin ((k : ℂ) * (z - x_t m) / 2) ≠ 0) :
    clearedPoleResidual k β c_t x_t dx_t dc_t z =
      (∏ i : Fin N, Complex.sin ((k : ℂ) * (z - x_t i) / 2)) ^ 3 *
        poleResidualMeromorphic k β c_t x_t dx_t dc_t z := by
  unfold clearedPoleResidual poleResidualMeromorphic; dsimp only
  set s : Fin N → ℂ := fun m ↦ Complex.sin ((k : ℂ) * (z - x_t m) / 2)
  set ccos : Fin N → ℂ := fun m ↦ Complex.cos ((k : ℂ) * (z - x_t m) / 2)
  have hP_m (m : Fin N) :
      (∏ i : Fin N, s i) ^ 3 = (∏ i ∈ Finset.univ.erase m, s i) ^ 3 * (s m) ^ 3 := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ m)]; ring
  have hP_ml (m : Fin N) {l : Fin N} (hl : l ∈ Finset.univ.erase m) :
      (∏ i : Fin N, s i) ^ 3 =
        ((s l) ^ 2 * s m * (∏ i ∈ (Finset.univ.erase m).erase l, s i) ^ 3) *
          (s l * (s m) ^ 2) := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ m),
      ← Finset.mul_prod_erase (Finset.univ.erase m) s hl]; ring
  conv_rhs => rw [mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsm : s m ≠ 0 := hsin m
    rw [hP_m m, cotKernel_def, cotKernelDeriv_def]
    dsimp only [s, ccos] at hsm ⊢; field_simp [hsm]
  · conv_rhs => rw [mul_left_comm ((∏ i : Fin N, s i) ^ 3) 2, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hsm : s m ≠ 0 := hsin m
    have hsl : s l ≠ 0 := hsin l
    rw [hP_ml m hl, cotKernel_def, cotKernelDeriv_def]
    dsimp only [s, ccos] at hsm hsl ⊢; field_simp [hsm, hsl]

private lemma fnnlsResidual_poleAnsatz_eq {N : ℕ} {k β : ℝ} (hk : k ≠ 0)
    (H : (ℝ → ℂ) → (ℝ → ℂ)) {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (him : ∀ j : Fin N, (x_pole j t).im < 0)
    (hH : ∀ x : ℝ,
      H (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (periodicPoleAnsatz k β (fun j ↦ c j t) (fun j ↦ x_pole j t) z) : ℂ))
        y) x =
      Complex.I *
        ∑ j : Fin N, poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j *
          cotKernelDeriv k ((x : ℂ) - x_pole j t) -
      Complex.I *
        ∑ j : Fin N, star (poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j) *
          cotKernelDeriv k ((x : ℂ) - star (x_pole j t)))
    (x : ℝ) :
    fnnlsResidual H (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y)
        x t =
      poleResidualMeromorphic k β (fun j ↦ c j t) (fun j ↦ x_pole j t)
        (fun j ↦ deriv (x_pole j) t) (fun j ↦ deriv (c j) t) (x : ℂ) := by
  let u : ℝ → ℝ → ℂ := fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y
  let c_t : Fin N → ℂ := fun j ↦ c j t
  let x_t : Fin N → ℂ := fun j ↦ x_pole j t
  let A : Fin N → ℂ := poleAmpA k β c_t x_t
  have hsin_x (j : Fin N) : Complex.sin ((k : ℂ) * ((x : ℂ) - x_t j) / 2) ≠ 0 :=
    sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him j])
  have hut :
      deriv (fun s ↦ u x s) t = Complex.I * ∑ j : Fin N,
        (deriv (c j) t * cotKernel k ((x : ℂ) - x_t j) -
          c_t j * deriv (x_pole j) t * cotKernelDeriv k ((x : ℂ) - x_t j)) := by
    have hd_sum :
        HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N, c j s * cotKernel k ((x : ℂ) - x_pole j s))
          (∑ j : Fin N, (deriv (c j) t * cotKernel k ((x : ℂ) - x_t j) -
            c_t j * deriv (x_pole j) t * cotKernelDeriv k ((x : ℂ) - x_t j))) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hcot : HasDerivAt (fun s : ℝ ↦ cotKernel k ((x : ℂ) - x_pole j s))
          ((0 - deriv (x_pole j) t) * cotKernelDeriv k ((x : ℂ) - x_t j)) t := by
        simpa [Function.comp_def, smul_eq_mul] using
          (hasDerivAt_cotKernel (hsin_x j)).scomp t
            ((hasDerivAt_const t (x : ℂ)).sub (hx_diff j).hasDerivAt)
      convert (hc_diff j).hasDerivAt.mul hcot using 1; ring
    rw [show (fun s ↦ u x s) = fun s ↦ (β : ℂ) +
        Complex.I * ∑ j : Fin N, c j s * cotKernel k ((x : ℂ) - x_pole j s) from
      funext fun s ↦ periodicPoleAnsatz_def k β (fun j ↦ c j s) (fun j ↦ x_pole j s) x,
      ((hasDerivAt_const t (β : ℂ)).fun_add (hd_sum.const_mul Complex.I)).deriv]
    ring
  have hux_fn (y : ℝ) : deriv (fun z ↦ u z t) y =
      Complex.I * ∑ j : Fin N, c_t j * cotKernelDeriv k ((y : ℂ) - x_t j) := by
    have hd_sum :
        HasDerivAt (fun z : ℝ ↦ ∑ j : Fin N, c_t j * cotKernel k ((z : ℂ) - x_t j))
          (∑ j : Fin N, c_t j * cotKernelDeriv k ((y : ℂ) - x_t j)) y := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hsin_y : Complex.sin ((k : ℂ) * ((y : ℂ) - x_t j) / 2) ≠ 0 :=
        sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him j])
      simpa [Function.comp_def, smul_eq_mul] using
        ((hasDerivAt_cotKernel hsin_y).scomp y
          ((HasDerivAt.ofReal_comp (hasDerivAt_id y)).sub_const (x_t j))).const_mul (c_t j)
    rw [show (fun z : ℝ ↦ u z t) = fun z : ℝ ↦ (β : ℂ) +
        Complex.I * ∑ j : Fin N, c_t j * cotKernel k ((z : ℂ) - x_t j) from
      funext fun z ↦ periodicPoleAnsatz_def k β c_t x_t z,
      ((hasDerivAt_const y (β : ℂ)).fun_add (hd_sum.const_mul Complex.I)).deriv]
    ring
  have huxx :
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = Complex.I * ∑ j : Fin N,
        c_t j * (2 * (cotKernel k ((x : ℂ) - x_t j)) ^ 3 +
          ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k ((x : ℂ) - x_t j)) := by
    rw [funext hux_fn]
    have hd_sum :
        HasDerivAt (fun y : ℝ ↦ ∑ j : Fin N, c_t j * cotKernelDeriv k ((y : ℂ) - x_t j))
          (∑ j : Fin N, c_t j * (2 * (cotKernel k ((x : ℂ) - x_t j)) ^ 3 +
            ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k ((x : ℂ) - x_t j))) x := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      simpa [Function.comp_def, smul_eq_mul] using ((hasDerivAt_cotKernelDeriv (hsin_x j)).scomp x
        ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).sub_const (x_t j))).const_mul (c_t j)
    rw [(hd_sum.const_mul Complex.I).deriv]
  have hnonlin_bracket :
      deriv (fun y : ℝ ↦ (Complex.normSq (u y t) : ℂ)) x -
        Complex.I * H (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (u z t) : ℂ)) y) x =
      2 * ∑ m : Fin N, A m * cotKernelDeriv k ((x : ℂ) - x_t m) := by
    rw [(hasDerivAt_normSq_periodicPoleAnsatz hk c_t x_t him x).deriv, hH x]
    linear_combination
      -(∑ m : Fin N, A m * cotKernelDeriv k ((x : ℂ) - x_t m) -
        ∑ m : Fin N, star (A m) * cotKernelDeriv k ((x : ℂ) - star (x_t m))) * Complex.I_sq
  have hnonlin :
      Complex.I * u x t *
        (deriv (fun y : ℝ ↦ (Complex.normSq (u y t) : ℂ)) x -
          Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x) =
      (∑ m : Fin N,
        (2 * Complex.I * (β : ℂ) * A m * cotKernelDeriv k ((x : ℂ) - x_t m) +
          2 * c_t m * A m * (cotKernel k ((x : ℂ) - x_t m)) ^ 3 +
          ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * A m * cotKernel k ((x : ℂ) - x_t m))) -
      2 * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
        c_t l * A m * cotKernel k ((x : ℂ) - x_t l) * cotKernelDeriv k ((x : ℂ) - x_t m) := by
    let Φ : Fin N → ℂ := fun m ↦ cotKernel k ((x : ℂ) - x_t m)
    let Φ' : Fin N → ℂ := fun m ↦ cotKernelDeriv k ((x : ℂ) - x_t m)
    rw [hnonlin_bracket, show u x t = (β : ℂ) + Complex.I * ∑ l : Fin N, c_t l * Φ l from
      periodicPoleAnsatz_def k β c_t x_t x]
    change Complex.I * ((β : ℂ) + Complex.I * ∑ l : Fin N, c_t l * Φ l) *
        (2 * ∑ m : Fin N, A m * Φ' m) =
      (∑ m : Fin N, (2 * Complex.I * (β : ℂ) * A m * Φ' m +
        2 * c_t m * A m * (Φ m) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * A m * Φ m)) -
      2 * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m, c_t l * A m * Φ l * Φ' m
    have hsplit_double : (∑ l : Fin N, ∑ m : Fin N, c_t l * A m * Φ l * Φ' m) =
        (∑ m : Fin N, c_t m * A m * Φ m * Φ' m) +
          ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m, c_t l * A m * Φ l * Φ' m := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦
        (Finset.add_sum_erase Finset.univ (fun l ↦ c_t l * A m * Φ l * Φ' m)
          (Finset.mem_univ m)).symm
    have hdiag (m : Fin N) : -2 * (c_t m * A m * Φ m * Φ' m) =
        2 * c_t m * A m * (Φ m) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * A m * Φ m := by
      dsimp only [Φ, Φ']; rw [cotKernelDeriv_eq_neg_sq (hsin_x m)]; push_cast; ring
    have hexp : Complex.I * ((β : ℂ) + Complex.I * ∑ l : Fin N, c_t l * Φ l) *
        (2 * ∑ m : Fin N, A m * Φ' m) =
        (∑ m : Fin N, 2 * Complex.I * (β : ℂ) * A m * Φ' m) -
          2 * ∑ l : Fin N, ∑ m : Fin N, c_t l * A m * Φ l * Φ' m := by
      have hI2 : Complex.I * (Complex.I * ∑ l : Fin N, c_t l * Φ l) =
          -∑ l : Fin N, c_t l * Φ l := by
        linear_combination (∑ l : Fin N, c_t l * Φ l) * Complex.I_sq
      rw [show Complex.I * ((β : ℂ) + Complex.I * ∑ l : Fin N, c_t l * Φ l) *
          (2 * ∑ m : Fin N, A m * Φ' m) =
        2 * Complex.I * (β : ℂ) * (∑ m : Fin N, A m * Φ' m) -
          2 * ((∑ l : Fin N, c_t l * Φ l) * (∑ m : Fin N, A m * Φ' m)) by
          linear_combination 2 * (∑ m : Fin N, A m * Φ' m) * hI2,
        Finset.mul_sum, Finset.sum_mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact congr_arg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hdiag_sum : (∑ m : Fin N, 2 * Complex.I * (β : ℂ) * A m * Φ' m) +
        -(2 * ∑ m : Fin N, c_t m * A m * Φ m * Φ' m) =
        ∑ m : Fin N, (2 * Complex.I * (β : ℂ) * A m * Φ' m +
          2 * c_t m * A m * (Φ m) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * A m * Φ m) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by linear_combination hdiag m
    rw [hexp, hsplit_double, mul_add]; linear_combination hdiag_sum
  rw [fnnlsResidual_apply, hut, huxx, hnonlin]
  unfold poleResidualMeromorphic; dsimp only [A, c_t, x_t]
  let Φ : Fin N → ℂ := fun m ↦ cotKernel k ((x : ℂ) - x_pole m t)
  let Φ' : Fin N → ℂ := fun m ↦ cotKernelDeriv k ((x : ℂ) - x_pole m t)
  have hIt : Complex.I * (Complex.I * ∑ j : Fin N, (deriv (c j) t * Φ j -
      c j t * deriv (x_pole j) t * Φ' j)) =
      ∑ j : Fin N, (-deriv (c j) t * Φ j + c j t * deriv (x_pole j) t * Φ' j) := by
    rw [show Complex.I * (Complex.I * ∑ j : Fin N, (deriv (c j) t * Φ j -
        c j t * deriv (x_pole j) t * Φ' j)) =
      -∑ j : Fin N, (deriv (c j) t * Φ j - c j t * deriv (x_pole j) t * Φ' j) by
        linear_combination (∑ j : Fin N, (deriv (c j) t * Φ j -
          c j t * deriv (x_pole j) t * Φ' j)) * Complex.I_sq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have huxx_in : Complex.I * ∑ j : Fin N, c j t * (2 * (Φ j) ^ 3 +
      ((k ^ 2 / 2 : ℝ) : ℂ) * Φ j) =
      ∑ j : Fin N, Complex.I * c j t * (2 * (Φ j) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * Φ j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change Complex.I * (Complex.I * ∑ j : Fin N, (deriv (c j) t * Φ j -
      c j t * deriv (x_pole j) t * Φ' j)) -
    Complex.I * ∑ j : Fin N, c j t * (2 * (Φ j) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * Φ j) +
    ((∑ m : Fin N, (2 * Complex.I * (β : ℂ) * poleAmpA k β c_t x_t m * Φ' m +
      2 * c m t * poleAmpA k β c_t x_t m * (Φ m) ^ 3 +
      ((k ^ 2 / 2 : ℝ) : ℂ) * c m t * poleAmpA k β c_t x_t m * Φ m)) -
      2 * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m, c l t * poleAmpA k β c_t x_t m * Φ l * Φ' m) =
    (∑ m : Fin N, (2 * c_t m * (poleAmpA k β c_t x_t m - Complex.I) * (Φ m) ^ 3 +
      (c_t m * deriv (x_pole m) t + 2 * Complex.I * (β : ℂ) * poleAmpA k β c_t x_t m) * Φ' m +
      (-deriv (c m) t + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m *
        (poleAmpA k β c_t x_t m - Complex.I)) * Φ m)) -
    2 * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m, c_t l * poleAmpA k β c_t x_t m * Φ l * Φ' m
  rw [hIt, huxx_in]
  have hcomb : (∑ j : Fin N, (-deriv (c j) t * Φ j + c j t * deriv (x_pole j) t * Φ' j)) -
      (∑ j : Fin N, Complex.I * c j t * (2 * (Φ j) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * Φ j)) +
      (∑ m : Fin N, (2 * Complex.I * (β : ℂ) * poleAmpA k β c_t x_t m * Φ' m +
        2 * c m t * poleAmpA k β c_t x_t m * (Φ m) ^ 3 +
        ((k ^ 2 / 2 : ℝ) : ℂ) * c m t * poleAmpA k β c_t x_t m * Φ m)) =
      ∑ m : Fin N, (2 * c_t m * (poleAmpA k β c_t x_t m - Complex.I) * (Φ m) ^ 3 +
        (c_t m * deriv (x_pole m) t + 2 * Complex.I * (β : ℂ) * poleAmpA k β c_t x_t m) * Φ' m +
        (-deriv (c m) t + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m *
          (poleAmpA k β c_t x_t m - Complex.I)) * Φ m) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c_t]; ring
  linear_combination hcomb

private lemma tendsto_nhdsWithin_zero_eq_zero {f : ℂ → ℂ} {L : ℂ}
    (hlim : Tendsto f (𝓝[≠] 0) (𝓝 L)) (hzero : ∀ᶠ w : ℂ in 𝓝[≠] 0, f w = 0) : L = 0 :=
  tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

private lemma tendsto_sum_nhdsWithin_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (L : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[≠] 0) (𝓝 (L i))) :
    Tendsto (fun w : ℂ ↦ ∑ i ∈ s, f i w) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_id_nhdsWithin_zero : Tendsto (fun w : ℂ ↦ w) (𝓝[≠] 0) (𝓝 0) :=
  continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_cotKernel_sub_shift {k : ℝ} {a b : ℂ}
    (hsin : Complex.sin ((k : ℂ) * (a - b) / 2) ≠ 0) :
    Tendsto (fun w : ℂ ↦ cotKernel k (a + w - b)) (𝓝[≠] 0) (𝓝 (cotKernel k (a - b))) := by
  have hca : ContinuousAt (fun w : ℂ ↦ cotKernel k (a + w - b)) 0 := by
    simp_rw [cotKernel_def]; refine ContinuousAt.div ?_ ?_ (by simpa using hsin) <;> fun_prop
  simpa using hca.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_cotKernelDeriv_sub_shift {k : ℝ} {a b : ℂ}
    (hsin : Complex.sin ((k : ℂ) * (a - b) / 2) ≠ 0) :
    Tendsto (fun w : ℂ ↦ cotKernelDeriv k (a + w - b))
      (𝓝[≠] 0) (𝓝 (cotKernelDeriv k (a - b))) := by
  have hca : ContinuousAt (fun w : ℂ ↦ cotKernelDeriv k (a + w - b)) 0 := by
    simp_rw [cotKernelDeriv_def]
    refine ContinuousAt.div continuousAt_const ?_ (by simpa using pow_ne_zero 2 hsin); fun_prop
  simpa using hca.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_cotKernel_slope_zero {k : ℝ} {a b : ℂ}
    (hsin : Complex.sin ((k : ℂ) * (a - b) / 2) ≠ 0) :
    Tendsto (fun w : ℂ ↦ (cotKernel k (a + w - b) - cotKernel k (a - b)) / w)
      (𝓝[≠] 0) (𝓝 (cotKernelDeriv k (a - b))) := by
  refine (hasDerivAt_cotKernel hsin).tendsto_slope_zero.congr fun w ↦ ?_
  simp only [div_eq_mul_inv]; rw [sub_add_eq_add_sub]; ring

/-- Proposition 4.1 (`(4.2)`–`(4.5)`): when the periodic cotangent pole ansatz `(4.2)` solves
the focusing nonlocal NLS equation `(1.1a)` with distinct poles `x_j(t)` in `{\rm Im}\,x_j < 0`
(modulo `2\pi/k`) and nonvanishing residues `c_j(t) \ne 0`, comparing the third-, second-, and
first-order poles at `x = x_j` yields the pole ODEs `(4.3)`–`(4.4)` and algebraic constraints
`(4.5)`. -/
theorem prop4_1_pole_dynamics {N : ℕ} {k β : ℝ} (hk : k ≠ 0)
    (H : (ℝ → ℂ) → (ℝ → ℂ)) {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (him : ∀ j : Fin N, (x_pole j t).im < 0)
    (hdist : ∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0)
    (hH : ∀ x : ℝ,
      H (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (periodicPoleAnsatz k β (fun j ↦ c j t) (fun j ↦ x_pole j t) z) : ℂ))
        y) x =
      Complex.I *
        ∑ j : Fin N, poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j *
          cotKernelDeriv k ((x : ℂ) - x_pole j t) -
      Complex.I *
        ∑ j : Fin N, star (poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j) *
          cotKernelDeriv k ((x : ℂ) - star (x_pole j t)))
    (hsol : ∀ x : ℝ,
      fnnlsResidual H
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) :
    (∀ j : Fin N,
      deriv (x_pole j) t =
        2 * (β : ℂ) / c j t +
          (2 * Complex.I / c j t) *
            ∑ l ∈ Finset.univ.erase j, c l t * cotKernel k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      deriv (c j) t =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j t - c l t) * cotKernelDeriv k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      1 - (β : ℂ) * c j t +
        Complex.I * c j t *
          ∑ l : Fin N, cotKernel k (x_pole j t - star (x_pole l t)) * star (c l t) = 0) := by
  let c_t : Fin N → ℂ := fun j ↦ c j t; let x_t : Fin N → ℂ := fun j ↦ x_pole j t
  let dx_t : Fin N → ℂ := fun j ↦ deriv (x_pole j) t
  let dc_t : Fin N → ℂ := fun j ↦ deriv (c j) t
  let A : Fin N → ℂ := poleAmpA k β c_t x_t
  let F : ℂ → ℂ := clearedPoleResidual k β c_t x_t dx_t dc_t
  let Φ := cotKernel k; let Φ' := cotKernelDeriv k
  have hF_entire : ∀ z : ℂ, F z = 0 := by
    have hF_zero_real (x : ℝ) : F (x : ℂ) = 0 := by
      have hsin (m : Fin N) : Complex.sin ((k : ℂ) * ((x : ℂ) - x_t m) / 2) ≠ 0 :=
        sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him m])
      rw [show F (x : ℂ) = clearedPoleResidual k β c_t x_t dx_t dc_t (x : ℂ) from rfl,
        clearedPoleResidual_eq_mul k β c_t x_t dx_t dc_t hsin,
        ← fnnlsResidual_poleAnsatz_eq hk H hc_diff hx_diff him hH x, hsol x, mul_zero]
    have hanal : AnalyticOnNhd ℂ F Set.univ :=
      (clearedPoleResidual_differentiable k β c_t x_t dx_t dc_t).differentiableOn.analyticOnNhd
        isOpen_univ
    have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, F z = 0 := by
      have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with x hx; exact Complex.ofReal_ne_zero.mpr hx)
      exact htend.frequently (Frequently.of_forall hF_zero_real)
    exact fun z ↦ hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ z)
  have hres_near (j : Fin N) :
      ∀ᶠ w : ℂ in 𝓝[≠] 0, poleResidualMeromorphic k β c_t x_t dx_t dc_t (x_t j + w) = 0 := by
    have hall_sin :
        ∀ᶠ w : ℂ in 𝓝[≠] 0, ∀ m : Fin N, Complex.sin ((k : ℂ) * (x_t j + w - x_t m) / 2) ≠ 0 := by
      rw [eventually_all]; intro m; by_cases hmj : m = j
      · subst hmj; filter_upwards [eventually_sin_half_mul_ne_zero hk] with w hw; simpa using hw
      · have hc : Continuous (fun w : ℂ ↦ Complex.sin ((k : ℂ) * (x_t j + w - x_t m) / 2)) := by
          fun_prop
        exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
          (by simpa using hdist j m (Ne.symm hmj))
    filter_upwards [hall_sin] with w hw
    have hFz := hF_entire (x_t j + w)
    rw [show F (x_t j + w) = clearedPoleResidual k β c_t x_t dx_t dc_t (x_t j + w) from rfl,
      clearedPoleResidual_eq_mul k β c_t x_t dx_t dc_t hw] at hFz
    exact (mul_eq_zero.mp hFz).resolve_left
      (pow_ne_zero 3 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i))
  have hw1 := tendsto_id_nhdsWithin_zero
  have hw2 : Tendsto (fun w : ℂ ↦ w ^ 2) (𝓝[≠] 0) (𝓝 0) := by simpa using hw1.pow 2
  have hw3 : Tendsto (fun w : ℂ ↦ w ^ 3) (𝓝[≠] 0) (𝓝 0) := by simpa using hw1.pow 3
  -- Step 2: Match `Φ^3(x - x_j)` (`w^3` limit) to obtain `(4.5)` (`A j = I`)
  have hA_eq_I (j : Fin N) : A j = Complex.I := by
    have hs1 : Tendsto (fun w : ℂ ↦ ∑ m : Fin N, w ^ 3 *
        (2 * c_t m * (A m - Complex.I) * (Φ (x_t j + w - x_t m)) ^ 3 +
          (c_t m * dx_t m + 2 * Complex.I * (β : ℂ) * A m) * Φ' (x_t j + w - x_t m) +
          (-dc_t m + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * (A m - Complex.I)) *
            Φ (x_t j + w - x_t m))) (𝓝[≠] 0) (𝓝 (2 * c_t j * (A j - Complex.I))) := by
      have hterm (m : Fin N) : Tendsto (fun w : ℂ ↦ w ^ 3 *
          (2 * c_t m * (A m - Complex.I) * (Φ (x_t j + w - x_t m)) ^ 3 +
            (c_t m * dx_t m + 2 * Complex.I * (β : ℂ) * A m) * Φ' (x_t j + w - x_t m) +
            (-dc_t m + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * (A m - Complex.I)) *
              Φ (x_t j + w - x_t m)))
          (𝓝[≠] 0) (𝓝 (if m = j then 2 * c_t j * (A j - Complex.I) else 0)) := by
        by_cases hmj : m = j
        · subst hmj; simp only [↓reduceIte, add_sub_cancel_left]
          have t1 := (tendsto_cube_mul_cotKernel_cube_zero hk).const_mul
            (2 * c_t m * (A m - Complex.I))
          have t2 := (hw1.mul (tendsto_sq_mul_cotKernelDeriv_zero hk)).const_mul
            (c_t m * dx_t m + 2 * Complex.I * (β : ℂ) * A m)
          have t3 := (hw2.mul (tendsto_mul_cotKernel_zero hk)).const_mul
            (-dc_t m + ((k ^ 2 / 2 : ℝ) : ℂ) * c_t m * (A m - Complex.I))
          simpa using (t1.add t2).add t3 |>.congr fun w ↦ by push_cast; ring
        · simp only [hmj, ↓reduceIte]
          have hc := tendsto_cotKernel_sub_shift (hdist j m (Ne.symm hmj))
          have hcd := tendsto_cotKernelDeriv_sub_shift (hdist j m (Ne.symm hmj))
          simpa using hw3.mul
            ((((hc.pow 3).const_mul _).add (hcd.const_mul _)).add (hc.const_mul _))
      have hs := tendsto_sum_nhdsWithin_zero Finset.univ _ _ fun m _ ↦ hterm m
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs; exact hs
    have hs2 : Tendsto (fun w : ℂ ↦ ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
        w ^ 3 * (c_t l * A m * Φ (x_t j + w - x_t l) * Φ' (x_t j + w - x_t m)))
        (𝓝[≠] 0) (𝓝 0) := by
      have hterm (m : Fin N) (l : Fin N) (hl : l ∈ Finset.univ.erase m) :
          Tendsto (fun w : ℂ ↦ w ^ 3 * (c_t l * A m * Φ (x_t j + w - x_t l) *
            Φ' (x_t j + w - x_t m))) (𝓝[≠] 0) (𝓝 0) := by
        have hlm : l ≠ m := Finset.ne_of_mem_erase hl
        by_cases hmj : m = j
        · subst hmj; simp only [add_sub_cancel_left]
          have hc := tendsto_cotKernel_sub_shift (hdist m l (Ne.symm hlm))
          simpa using (((hc.const_mul (c_t l * A m)).mul
            (hw1.mul (tendsto_sq_mul_cotKernelDeriv_zero hk))).congr fun w ↦ by ring)
        · by_cases hlj : l = j
          · subst hlj; simp only [add_sub_cancel_left]
            have hcd := tendsto_cotKernelDeriv_sub_shift (hdist l m (Ne.symm hmj))
            simpa using ((((hw2.mul (tendsto_mul_cotKernel_zero hk)).const_mul
              (c_t l * A m)).mul hcd).congr fun w ↦ by ring)
          · have hc := tendsto_cotKernel_sub_shift (hdist j l (Ne.symm hlj))
            have hcd := tendsto_cotKernelDeriv_sub_shift (hdist j m (Ne.symm hmj))
            simpa using hw3.mul ((hc.const_mul (c_t l * A m)).mul hcd)
      simpa using tendsto_sum_nhdsWithin_zero Finset.univ _ _ fun m _ ↦
        tendsto_sum_nhdsWithin_zero (Finset.univ.erase m) _ _ fun l hl ↦ hterm m l hl
    have hlim_val : Tendsto (fun w : ℂ ↦
        w ^ 3 * poleResidualMeromorphic k β c_t x_t dx_t dc_t (x_t j + w))
        (𝓝[≠] 0) (𝓝 (2 * c_t j * (A j - Complex.I))) := by
      have htot := hs1.sub (hs2.const_mul 2); simp only [mul_zero, sub_zero] at htot
      exact htot.congr fun w ↦ by
        unfold poleResidualMeromorphic; dsimp only [A, Φ, Φ']
        simp only [mul_sub, Finset.mul_sum, mul_left_comm (2 : ℂ)]
    have heq0 := tendsto_nhdsWithin_zero_eq_zero hlim_val
      ((hres_near j).mono fun w hw ↦ by rw [hw, mul_zero])
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left (mul_ne_zero two_ne_zero (hc_ne j)))
  have hres_simp (z : ℂ) : poleResidualMeromorphic k β c_t x_t dx_t dc_t z =
      (∑ m : Fin N, ((c_t m * dx_t m - 2 * (β : ℂ)) * Φ' (z - x_t m) -
        dc_t m * Φ (z - x_t m))) -
      2 * Complex.I * ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
        c_t l * Φ (z - x_t l) * Φ' (z - x_t m) := by
    have hA' : ∀ j : Fin N, poleAmpA k β c_t x_t j = Complex.I := hA_eq_I
    unfold poleResidualMeromorphic; dsimp only [Φ, Φ']; simp_rw [hA']; congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h2I : 2 * Complex.I * (β : ℂ) * Complex.I = -2 * (β : ℂ) := by
        linear_combination (2 * (β : ℂ)) * Complex.I_sq
      rw [h2I]; ring
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Step 3: Match `Φ'(x - x_j)` (`w^2` limit) to obtain `(4.3)`
  have hdx_eq (j : Fin N) : dx_t j = 2 * (β : ℂ) / c_t j +
      (2 * Complex.I / c_t j) * ∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j - x_t l) := by
    have hs1 : Tendsto (fun w : ℂ ↦ ∑ m : Fin N, w ^ 2 *
        ((c_t m * dx_t m - 2 * (β : ℂ)) * Φ' (x_t j + w - x_t m) -
          dc_t m * Φ (x_t j + w - x_t m))) (𝓝[≠] 0) (𝓝 (-(c_t j * dx_t j - 2 * (β : ℂ)))) := by
      have hterm (m : Fin N) : Tendsto (fun w : ℂ ↦ w ^ 2 *
          ((c_t m * dx_t m - 2 * (β : ℂ)) * Φ' (x_t j + w - x_t m) -
            dc_t m * Φ (x_t j + w - x_t m)))
          (𝓝[≠] 0) (𝓝 (if m = j then -(c_t j * dx_t j - 2 * (β : ℂ)) else 0)) := by
        by_cases hmj : m = j
        · subst hmj; simp only [↓reduceIte, add_sub_cancel_left]
          have t1 := (tendsto_sq_mul_cotKernelDeriv_zero hk).const_mul
            (c_t m * dx_t m - 2 * (β : ℂ))
          have t2 := (hw1.mul (tendsto_mul_cotKernel_zero hk)).const_mul (dc_t m)
          simpa using (t1.sub t2).congr fun w ↦ by ring
        · simp only [hmj, ↓reduceIte]
          have hc := tendsto_cotKernel_sub_shift (hdist j m (Ne.symm hmj))
          have hcd := tendsto_cotKernelDeriv_sub_shift (hdist j m (Ne.symm hmj))
          simpa using hw2.mul ((hcd.const_mul _).sub (hc.const_mul _))
      have hs := tendsto_sum_nhdsWithin_zero Finset.univ _ _ fun m _ ↦ hterm m
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs; exact hs
    have hs2 : Tendsto (fun w : ℂ ↦ ∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
        w ^ 2 * (c_t l * Φ (x_t j + w - x_t l) * Φ' (x_t j + w - x_t m)))
        (𝓝[≠] 0) (𝓝 (-∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j - x_t l))) := by
      have hterm (m : Fin N) (l : Fin N) (hl : l ∈ Finset.univ.erase m) :
          Tendsto (fun w : ℂ ↦ w ^ 2 * (c_t l * Φ (x_t j + w - x_t l) *
            Φ' (x_t j + w - x_t m)))
            (𝓝[≠] 0) (𝓝 (if m = j then -(c_t l * Φ (x_t j - x_t l)) else 0)) := by
        have hlm : l ≠ m := Finset.ne_of_mem_erase hl
        by_cases hmj : m = j
        · subst hmj; simp only [↓reduceIte, add_sub_cancel_left]
          have hc := tendsto_cotKernel_sub_shift (hdist m l (Ne.symm hlm))
          simpa using (((hc.const_mul (c_t l)).mul
            (tendsto_sq_mul_cotKernelDeriv_zero hk)).congr fun w ↦ by ring)
        · simp only [hmj, ↓reduceIte]; by_cases hlj : l = j
          · subst hlj; simp only [add_sub_cancel_left]
            have hcd := tendsto_cotKernelDeriv_sub_shift (hdist l m (Ne.symm hmj))
            simpa using ((((hw1.mul (tendsto_mul_cotKernel_zero hk)).const_mul
              (c_t l)).mul hcd).congr fun w ↦ by ring)
          · have hc := tendsto_cotKernel_sub_shift (hdist j l (Ne.symm hlj))
            have hcd := tendsto_cotKernelDeriv_sub_shift (hdist j m (Ne.symm hmj))
            simpa using hw2.mul ((hc.const_mul (c_t l)).mul hcd)
      have hs := tendsto_sum_nhdsWithin_zero Finset.univ _ _ fun m _ ↦
        tendsto_sum_nhdsWithin_zero (Finset.univ.erase m) _ _ fun l hl ↦ hterm m l hl
      have hlim_eq : (∑ m : Fin N, ∑ l ∈ Finset.univ.erase m,
          if m = j then -(c_t l * Φ (x_t j - x_t l)) else 0) =
          -∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j - x_t l) := by
        rw [Finset.sum_eq_single j]
        · simp only [Finset.sum_neg_distrib, ↓reduceIte]
        · intro m _ hmj; simp [hmj]
        · intro h; exact absurd (Finset.mem_univ j) h
      exact hs.trans_eq (congr_arg 𝓝 hlim_eq)
    have hlim_val : Tendsto (fun w : ℂ ↦
        w ^ 2 * poleResidualMeromorphic k β c_t x_t dx_t dc_t (x_t j + w)) (𝓝[≠] 0)
        (𝓝 (-(c_t j * dx_t j - 2 * (β : ℂ)) +
          2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j - x_t l))) := by
      have htot := hs1.sub (hs2.const_mul (2 * Complex.I))
      refine (htot.congr' (Eventually.of_forall fun w ↦ ?_)).trans_eq (congr_arg 𝓝 (by ring))
      rw [hres_simp]; simp only [mul_sub, Finset.mul_sum, mul_left_comm (2 * Complex.I)]
    have heq0 := tendsto_nhdsWithin_zero_eq_zero hlim_val
      ((hres_near j).mono fun w hw ↦ by rw [hw, mul_zero])
    have hcj : c_t j ≠ 0 := hc_ne j
    field_simp [hcj]; linear_combination -heq0
  -- Step 4: Match `Φ(x - x_j)` (`w` limit) to obtain `(4.4)`
  have hdc_eq (j : Fin N) : dc_t j = -2 * Complex.I *
      ∑ l ∈ Finset.univ.erase j, (c_t j - c_t l) * Φ' (x_t j - x_t l) := by
    have hcdx : c_t j * dx_t j - 2 * (β : ℂ) =
        2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j - x_t l) := by
      have h := congr_arg (c_t j * ·) (hdx_eq j)
      have hcj : c_t j ≠ 0 := hc_ne j
      field_simp [hcj] at h; linear_combination h
    have hpair_lim : Tendsto (fun w : ℂ ↦ w * ((c_t j * dx_t j - 2 * (β : ℂ)) * Φ' w -
        2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j + w - x_t l) * Φ' w))
        (𝓝[≠] 0) (𝓝 (2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ' (x_t j - x_t l))) := by
      have hrew (w : ℂ) : w * ((c_t j * dx_t j - 2 * (β : ℂ)) * Φ' w -
          2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j + w - x_t l) * Φ' w) =
          -2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
            c_t l * ((Φ (x_t j + w - x_t l) - Φ (x_t j - x_t l)) / w) * (w ^ 2 * Φ' w) := by
        by_cases hw0 : w = 0
        · subst hw0; simp
        · rw [hcdx, show w * ((2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
              c_t l * Φ (x_t j - x_t l)) * Φ' w - 2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
              c_t l * Φ (x_t j + w - x_t l) * Φ' w) = ∑ l ∈ Finset.univ.erase j,
              w * (2 * Complex.I * (c_t l * Φ (x_t j - x_t l)) * Φ' w -
                2 * Complex.I * (c_t l * Φ (x_t j + w - x_t l) * Φ' w)) by
              simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib],
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hw0]; ring
      have hterm (l : Fin N) (hl : l ∈ Finset.univ.erase j) : Tendsto (fun w : ℂ ↦
          c_t l * ((Φ (x_t j + w - x_t l) - Φ (x_t j - x_t l)) / w) * (w ^ 2 * Φ' w))
          (𝓝[≠] 0) (𝓝 (c_t l * Φ' (x_t j - x_t l) * (-1))) :=
        ((tendsto_cotKernel_slope_zero
          (hdist j l (Ne.symm (Finset.ne_of_mem_erase hl)))).const_mul (c_t l)).mul
          (tendsto_sq_mul_cotKernelDeriv_zero hk)
      have hsum := (tendsto_sum_nhdsWithin_zero (Finset.univ.erase j) _ _ hterm).const_mul
        (-2 * Complex.I)
      refine (hsum.congr fun w ↦ (hrew w).symm).trans_eq (congr_arg 𝓝 ?_)
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrest_s1 : Tendsto (fun w : ℂ ↦ ∑ m ∈ Finset.univ.erase j,
        w * ((c_t m * dx_t m - 2 * (β : ℂ)) * Φ' (x_t j + w - x_t m) -
          dc_t m * Φ (x_t j + w - x_t m))) (𝓝[≠] 0) (𝓝 0) := by
      have hz : (∑ _m ∈ Finset.univ.erase j, (0 : ℂ)) = 0 := Finset.sum_const_zero
      conv_rhs => rw [← hz]
      refine tendsto_sum_nhdsWithin_zero (Finset.univ.erase j) _ _ fun m hm ↦ ?_
      have hc := tendsto_cotKernel_sub_shift (hdist j m (Ne.symm (Finset.ne_of_mem_erase hm)))
      have hcd :=
        tendsto_cotKernelDeriv_sub_shift (hdist j m (Ne.symm (Finset.ne_of_mem_erase hm)))
      simpa using hw1.mul ((hcd.const_mul _).sub (hc.const_mul _))
    have hdouble_other : Tendsto (fun w : ℂ ↦ ∑ m ∈ Finset.univ.erase j,
        ∑ l ∈ Finset.univ.erase m, w * (c_t l * Φ (x_t j + w - x_t l) *
          Φ' (x_t j + w - x_t m))) (𝓝[≠] 0)
        (𝓝 (∑ m ∈ Finset.univ.erase j, c_t j * Φ' (x_t j - x_t m))) := by
      have hterm (m : Fin N) (hm : m ∈ Finset.univ.erase j) (l : Fin N)
          (hl : l ∈ Finset.univ.erase m) :
          Tendsto (fun w : ℂ ↦ w * (c_t l * Φ (x_t j + w - x_t l) * Φ' (x_t j + w - x_t m)))
            (𝓝[≠] 0) (𝓝 (if l = j then c_t j * Φ' (x_t j - x_t m) else 0)) := by
        have hmj : m ≠ j := Finset.ne_of_mem_erase hm
        by_cases hlj : l = j
        · subst hlj; simp only [↓reduceIte, add_sub_cancel_left]
          have hcd := tendsto_cotKernelDeriv_sub_shift (hdist l m (Ne.symm hmj))
          simpa using ((((tendsto_mul_cotKernel_zero hk).const_mul (c_t l)).mul hcd).congr
            fun w ↦ by ring)
        · simp only [hlj, ↓reduceIte]
          have hc := tendsto_cotKernel_sub_shift (hdist j l (Ne.symm hlj))
          have hcd := tendsto_cotKernelDeriv_sub_shift (hdist j m (Ne.symm hmj))
          simpa using hw1.mul ((hc.const_mul (c_t l)).mul hcd)
      have hs := tendsto_sum_nhdsWithin_zero (Finset.univ.erase j) _ _ fun m hm ↦
        tendsto_sum_nhdsWithin_zero (Finset.univ.erase m) _ _ fun l hl ↦ hterm m hm l hl
      refine hs.trans_eq (congr_arg 𝓝 (Finset.sum_congr rfl fun m hm ↦ ?_))
      simp [Finset.mem_erase.mpr ⟨Ne.symm (Finset.ne_of_mem_erase hm), Finset.mem_univ j⟩]
    have hdc_term : Tendsto (fun w : ℂ ↦ w * (-dc_t j * Φ w)) (𝓝[≠] 0) (𝓝 (-dc_t j)) :=
      (((tendsto_mul_cotKernel_zero hk).const_mul (-dc_t j)).congr fun w ↦ by ring).trans_eq
        (by simp)
    have hlim_val : Tendsto (fun w : ℂ ↦
        w * poleResidualMeromorphic k β c_t x_t dx_t dc_t (x_t j + w)) (𝓝[≠] 0)
        (𝓝 (-dc_t j + 2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ' (x_t j - x_t l) -
          2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t j * Φ' (x_t j - x_t l))) := by
      have htot :=
        ((hdc_term.add hpair_lim).add hrest_s1).sub (hdouble_other.const_mul (2 * Complex.I))
      simpa only [add_zero] using htot.congr fun w ↦ by
        rw [hres_simp, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [add_sub_cancel_left, mul_add, mul_sub, Finset.mul_sum]; ring
    have heq0 := tendsto_nhdsWithin_zero_eq_zero hlim_val
      ((hres_near j).mono fun w hw ↦ by rw [hw, mul_zero])
    have hdiff : 2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ' (x_t j - x_t l) -
        2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t j * Φ' (x_t j - x_t l) =
        -2 * Complex.I * ∑ l ∈ Finset.univ.erase j, (c_t j - c_t l) * Φ' (x_t j - x_t l) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination -heq0 + hdiff
  refine ⟨hdx_eq, hdc_eq, fun j ↦ (poleAmpA_eq_I_iff_4_5 k β c_t x_t j).mp (hA_eq_I j)⟩

/-! ### Remark 4.1 (`(4.6)`): Trigonometric Calogero–Moser–Sutherland system -/

/-- Remark 4.1 (`(4.6)`): differentiating `(4.3)` with respect to `t` along any differentiable
solution of `(4.3)`–`(4.4)` eliminates the residues `c_j(t)` and yields the trigonometric
Calogero–Moser–Sutherland equations of motion
`\ddot{x}_j = \sum_{l \ne j} k^3 \cos[(k/2)(x_j - x_l)] / \sin^3[(k/2)(x_j - x_l)]`
(`= -\partial_{x_j} \sum_{l \ne j} k^2 / \sin^2[(k/2)(x_j - x_l)]`). -/
theorem remark4_1_trig_calogero_moser {N : ℕ} (k β : ℝ)
    {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_nhds : ∀ᶠ s in 𝓝 t, ∀ j : Fin N, DifferentiableAt ℝ (c j) s)
    (hx_nhds : ∀ᶠ s in 𝓝 t, ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) s)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0)
    (hdist : ∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0)
    (hode_x : ∀ᶠ s in 𝓝 t, ∀ j : Fin N,
      deriv (x_pole j) s =
        2 * (β : ℂ) / c j s +
          (2 * Complex.I / c j s) *
            ∑ l ∈ Finset.univ.erase j, c l s * cotKernel k (x_pole j s - x_pole l s))
    (hode_c : ∀ j : Fin N,
      deriv (c j) t =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j t - c l t) * cotKernelDeriv k (x_pole j t - x_pole l t))
    (j : Fin N) :
    deriv (fun s : ℝ ↦ deriv (x_pole j) s) t =
      ∑ l ∈ Finset.univ.erase j,
        ((k ^ 3 : ℝ) : ℂ) * Complex.cos ((k : ℂ) * (x_pole j t - x_pole l t) / 2) /
          Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ^ 3 := by
  have hc_t : DifferentiableAt ℝ (c j) t := hc_nhds.self_of_nhds j
  have hx_t : DifferentiableAt ℝ (x_pole j) t := hx_nhds.self_of_nhds j
  have hdx_ev :
      (fun s : ℝ ↦ deriv (x_pole j) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦
        (2 * (β : ℂ) + 2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j, c l s * cotKernel k (x_pole j s - x_pole l s)) / c j s := by
    filter_upwards [hode_x, hc_t.continuousAt.eventually_ne (hc_ne j)] with s hs hcs
    rw [hs j]; field_simp [hcs]
  rw [Filter.EventuallyEq.deriv_eq hdx_ev]
  have hnum_deriv :
      HasDerivAt
        (fun s : ℝ ↦
          2 * (β : ℂ) + 2 * Complex.I *
            ∑ l ∈ Finset.univ.erase j, c l s * cotKernel k (x_pole j s - x_pole l s))
        (2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (deriv (c l) t * cotKernel k (x_pole j t - x_pole l t) +
              c l t * cotKernelDeriv k (x_pole j t - x_pole l t) *
                (deriv (x_pole j) t - deriv (x_pole l) t))) t := by
    have hsum_d :
        HasDerivAt
          (fun s : ℝ ↦ ∑ l ∈ Finset.univ.erase j, c l s * cotKernel k (x_pole j s - x_pole l s))
          (∑ l ∈ Finset.univ.erase j,
            (deriv (c l) t * cotKernel k (x_pole j t - x_pole l t) +
              c l t * cotKernelDeriv k (x_pole j t - x_pole l t) *
                (deriv (x_pole j) t - deriv (x_pole l) t))) t := by
      refine HasDerivAt.fun_sum fun l (hl : l ∈ Finset.univ.erase j) ↦ ?_
      have hcot :
          HasDerivAt (fun s : ℝ ↦ cotKernel k (x_pole j s - x_pole l s))
            ((deriv (x_pole j) t - deriv (x_pole l) t) *
              cotKernelDeriv k (x_pole j t - x_pole l t)) t := by
        simpa [Function.comp_def, smul_eq_mul] using
          (hasDerivAt_cotKernel (hdist j l (Ne.symm (Finset.ne_of_mem_erase hl)))).scomp t
            (hx_t.hasDerivAt.sub (hx_nhds.self_of_nhds l).hasDerivAt)
      convert (hc_nhds.self_of_nhds l).hasDerivAt.mul hcot using 1; ring
    simpa using (hasDerivAt_const t (2 * (β : ℂ))).fun_add (hsum_d.const_mul (2 * Complex.I))
  rw [(hnum_deriv.fun_div hc_t.hasDerivAt (hc_ne j)).deriv]
  have hcj : c j t ≠ 0 := hc_ne j
  have hnum_val (l : Fin N) :
      2 * (β : ℂ) + 2 * Complex.I *
        ∑ m ∈ Finset.univ.erase l, c m t * cotKernel k (x_pole l t - x_pole m t) =
      c l t * deriv (x_pole l) t := by
    have hcl := hc_ne l; rw [(hode_x.self_of_nhds) l]; field_simp [hcl]
  rw [hnum_val j]
  have hcoeff_dx :
      2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
        c l t * cotKernelDeriv k (x_pole j t - x_pole l t) - deriv (c j) t =
      2 * Complex.I * c j t * ∑ l ∈ Finset.univ.erase j,
        cotKernelDeriv k (x_pole j t - x_pole l t) := by
    rw [hode_c j, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2I2 : 2 * Complex.I * (-2 * Complex.I) = 4 := by linear_combination -4 * Complex.I_sq
  have h2I_sq : 2 * Complex.I * (2 * Complex.I) = -4 := by linear_combination 4 * Complex.I_sq
  have hmain :
      (2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
        (deriv (c l) t * cotKernel k (x_pole j t - x_pole l t) +
          c l t * cotKernelDeriv k (x_pole j t - x_pole l t) *
            (deriv (x_pole j) t - deriv (x_pole l) t))) -
        deriv (x_pole j) t * deriv (c j) t =
      c j t * ∑ l ∈ Finset.univ.erase j,
        -8 * cotKernel k (x_pole j t - x_pole l t) *
          cotKernelDeriv k (x_pole j t - x_pole l t) := by
    let c_t : Fin N → ℂ := fun i ↦ c i t; let x_t : Fin N → ℂ := fun i ↦ x_pole i t
    let Φ := cotKernel k; let Φ' := cotKernelDeriv k
    have hode_c' (l : Fin N) : deriv (c l) t = -2 * Complex.I *
        ∑ m ∈ Finset.univ.erase l, (c_t l - c_t m) * Φ' (x_t l - x_t m) := hode_c l
    have hnum_val' (l : Fin N) : 2 * (β : ℂ) + 2 * Complex.I *
        ∑ m ∈ Finset.univ.erase l, c_t m * Φ (x_t l - x_t m) = c_t l * deriv (x_pole l) t :=
      hnum_val l
    change (2 * Complex.I * ∑ l ∈ Finset.univ.erase j, (deriv (c l) t * Φ (x_t j - x_t l) +
        c_t l * Φ' (x_t j - x_t l) * (deriv (x_pole j) t - deriv (x_pole l) t))) -
      deriv (x_pole j) t * deriv (c j) t =
      c_t j * ∑ l ∈ Finset.univ.erase j, -8 * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l)
    have hsplit :
        (2 * Complex.I * ∑ l ∈ Finset.univ.erase j, (deriv (c l) t * Φ (x_t j - x_t l) +
          c_t l * Φ' (x_t j - x_t l) * (deriv (x_pole j) t - deriv (x_pole l) t))) -
          deriv (x_pole j) t * deriv (c j) t =
        deriv (x_pole j) t * (2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          c_t l * Φ' (x_t j - x_t l) - deriv (c j) t) +
        2 * Complex.I * ∑ l ∈ Finset.univ.erase j, deriv (c l) t * Φ (x_t j - x_t l) -
        2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          c_t l * deriv (x_pole l) t * Φ' (x_t j - x_t l) := by
      have hsum_eq : (∑ l ∈ Finset.univ.erase j, (deriv (c l) t * Φ (x_t j - x_t l) +
          c_t l * Φ' (x_t j - x_t l) * (deriv (x_pole j) t - deriv (x_pole l) t))) =
          (∑ l ∈ Finset.univ.erase j, deriv (c l) t * Φ (x_t j - x_t l)) +
            deriv (x_pole j) t * (∑ l ∈ Finset.univ.erase j, c_t l * Φ' (x_t j - x_t l)) -
            ∑ l ∈ Finset.univ.erase j, c_t l * deriv (x_pole l) t * Φ' (x_t j - x_t l) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]; ring
    rw [hsplit, show 2 * Complex.I * ∑ l ∈ Finset.univ.erase j, c_t l * Φ' (x_t j - x_t l) -
      deriv (c j) t = 2 * Complex.I * c_t j * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l) from
      hcoeff_dx]
    have hT1 : deriv (x_pole j) t *
        (2 * Complex.I * c_t j * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l)) =
        4 * Complex.I * (β : ℂ) * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l) -
        4 * ∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase j,
          c_t m * Φ (x_t j - x_t m) * Φ' (x_t j - x_t l) := by
      have hexp : (2 * (β : ℂ) + 2 * Complex.I *
          ∑ m ∈ Finset.univ.erase j, c_t m * Φ (x_t j - x_t m)) *
          (2 * Complex.I * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l)) =
          4 * Complex.I * (β : ℂ) * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l) -
          4 * (∑ m ∈ Finset.univ.erase j, c_t m * Φ (x_t j - x_t m)) *
            ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l) :=
        by linear_combination ((∑ m ∈ Finset.univ.erase j, c_t m * Φ (x_t j - x_t m)) *
          ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l)) * h2I_sq
      rw [show deriv (x_pole j) t * (2 * Complex.I * c_t j *
          ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l)) = (c_t j * deriv (x_pole j) t) *
          (2 * Complex.I * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l)) by ring,
        ← hnum_val' j, hexp]
      congr 1; rw [mul_assoc (4 : ℂ), Finset.sum_mul_sum, Finset.sum_comm]
    have hT2 : 2 * Complex.I * ∑ l ∈ Finset.univ.erase j, deriv (c l) t * Φ (x_t j - x_t l) =
        4 * ∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase l,
          (c_t l - c_t m) * Φ (x_t j - x_t l) * Φ' (x_t l - x_t m) := by
      simp only [hode_c', Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [← h2I2]; ring
    have hT3 : 2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
        c_t l * deriv (x_pole l) t * Φ' (x_t j - x_t l) =
        4 * Complex.I * (β : ℂ) * ∑ l ∈ Finset.univ.erase j, Φ' (x_t j - x_t l) -
        4 * ∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase l,
          c_t m * Φ (x_t l - x_t m) * Φ' (x_t j - x_t l) := by
      simp_rw [← hnum_val', add_mul, Finset.sum_add_distrib, mul_add]
      rw [sub_eq_add_neg]; congr 1
      · rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
          linear_combination (c_t m * Φ (x_t l - x_t m) * Φ' (x_t j - x_t l)) * h2I_sq
    rw [hT1, hT2, hT3]
    have hT1_split : (∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase j,
        c_t m * Φ (x_t j - x_t m) * Φ' (x_t j - x_t l)) =
        (∑ l ∈ Finset.univ.erase j, c_t l * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l)) +
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * Φ (x_t j - x_t m) * Φ' (x_t j - x_t l) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l hl ↦ (Finset.add_sum_erase _ _ hl).symm
    have hT2_split : (∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase l,
        (c_t l - c_t m) * Φ (x_t j - x_t l) * Φ' (x_t l - x_t m)) =
        (∑ l ∈ Finset.univ.erase j,
          (c_t l - c_t j) * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l)) +
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          (c_t l - c_t m) * Φ (x_t j - x_t l) * Φ' (x_t l - x_t m) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hjl := Finset.mem_erase.mpr ⟨Ne.symm (Finset.ne_of_mem_erase hl), Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjl, Finset.erase_right_comm]
      congr 1; dsimp only [Φ']; rw [← cotKernelDeriv_neg]; congr 1; ring
    have hT3_split : (∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase l,
        c_t m * Φ (x_t l - x_t m) * Φ' (x_t j - x_t l)) =
        -(∑ l ∈ Finset.univ.erase j, c_t j * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l)) +
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * Φ (x_t l - x_t m) * Φ' (x_t j - x_t l) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hjl := Finset.mem_erase.mpr ⟨Ne.symm (Finset.ne_of_mem_erase hl), Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjl, Finset.erase_right_comm]
      congr 1; have hodd : Φ (x_t l - x_t j) = -Φ (x_t j - x_t l) := by
        dsimp only [Φ]; rw [← cotKernel_neg]; congr 1; ring
      rw [hodd]; ring
    have hT2_swap : (∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
        c_t l * Φ (x_t j - x_t l) * Φ' (x_t l - x_t m)) =
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * Φ (x_t j - x_t m) * Φ' (x_t m - x_t l) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
        (simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hp ⊢
         exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩)
    have hT2_off : (∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
        (c_t l - c_t m) * Φ (x_t j - x_t l) * Φ' (x_t l - x_t m)) =
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * (Φ (x_t j - x_t m) * Φ' (x_t m - x_t l) -
            Φ (x_t j - x_t l) * Φ' (x_t l - x_t m)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [hT2_swap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hoff_zero (l : Fin N) (hl : l ∈ Finset.univ.erase j) (m : Fin N)
        (hm : m ∈ (Finset.univ.erase j).erase l) :
        -c_t m * Φ (x_t j - x_t m) * Φ' (x_t j - x_t l) +
          c_t m * (Φ (x_t j - x_t m) * Φ' (x_t m - x_t l) -
            Φ (x_t j - x_t l) * Φ' (x_t l - x_t m)) +
          c_t m * Φ (x_t l - x_t m) * Φ' (x_t j - x_t l) = 0 := by
      have hab : Complex.sin ((k : ℂ) * ((x_t j - x_t l) + (x_t l - x_t m)) / 2) ≠ 0 := by
        rw [show (x_t j - x_t l) + (x_t l - x_t m) = x_t j - x_t m by ring]
        exact hdist j m (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1)
      have hid := cotKernel_addition_deriv_identity
        (hdist j l (Ne.symm (Finset.ne_of_mem_erase hl)))
        (hdist l m (Ne.symm (Finset.mem_erase.mp hm).1)) hab
      rw [show (x_t j - x_t l) + (x_t l - x_t m) = x_t j - x_t m by ring] at hid
      dsimp only [Φ, Φ']
      rw [show cotKernelDeriv k (x_t m - x_t l) = cotKernelDeriv k (x_t l - x_t m) by
        rw [← cotKernelDeriv_neg]; congr 1; ring]
      linear_combination c_t m * hid
    rw [hT1_split, hT2_split, hT2_off, hT3_split]
    have hs : (-(∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * Φ (x_t j - x_t m) * Φ' (x_t j - x_t l)) +
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * (Φ (x_t j - x_t m) * Φ' (x_t m - x_t l) -
            Φ (x_t j - x_t l) * Φ' (x_t l - x_t m)) +
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          c_t m * Φ (x_t l - x_t m) * Φ' (x_t j - x_t l)) = 0 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun m hm ↦ by linear_combination hoff_zero l hl m hm
    have hdiag_sum : 4 * (-(∑ l ∈ Finset.univ.erase j,
          c_t l * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l)) +
        (∑ l ∈ Finset.univ.erase j, (c_t l - c_t j) * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l)) -
        (∑ l ∈ Finset.univ.erase j, c_t j * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l))) =
        c_t j * ∑ l ∈ Finset.univ.erase j, -8 * Φ (x_t j - x_t l) * Φ' (x_t j - x_t l) := by
      rw [mul_sub, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination 4 * hs + hdiag_sum
  have hquot :
      ((2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          (deriv (c l) t * cotKernel k (x_pole j t - x_pole l t) +
            c l t * cotKernelDeriv k (x_pole j t - x_pole l t) *
              (deriv (x_pole j) t - deriv (x_pole l) t))) * c j t -
        c j t * deriv (x_pole j) t * deriv (c j) t) / c j t ^ 2 =
      ((2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          (deriv (c l) t * cotKernel k (x_pole j t - x_pole l t) +
            c l t * cotKernelDeriv k (x_pole j t - x_pole l t) *
              (deriv (x_pole j) t - deriv (x_pole l) t))) -
        deriv (x_pole j) t * deriv (c j) t) / c j t := by
    field_simp [hcj]
  rw [hquot, hmain, mul_div_cancel_left₀ _ hcj]
  simp_rw [neg_eight_mul_cotKernel_mul_cotKernelDeriv]

/-! ### Remark 4.1 (`(4.5)`): Preservation of the pole constraints along `(4.3)`–`(4.4)` -/

private lemma cotKernel_sub (k : ℝ) (a b : ℂ) : cotKernel k (a - b) = -cotKernel k (b - a) := by
  rw [← neg_sub b a, cotKernel_neg]

private lemma cotKernelDeriv_sub (k : ℝ) (a b : ℂ) :
    cotKernelDeriv k (a - b) = cotKernelDeriv k (b - a) := by
  rw [← neg_sub b a, cotKernelDeriv_neg]

private lemma cotKernelDeriv_conj (k : ℝ) (z : ℂ) :
    star (cotKernelDeriv k z) = cotKernelDeriv k (star z) := by
  simp only [cotKernelDeriv_def, Complex.star_def, map_div₀, map_neg, map_pow,
    Complex.conj_ofReal, Complex.conj_ofNat, ← Complex.sin_conj, map_mul]

private lemma hasDerivAt_star_complex {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ star (g s)) (star g') t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg

private lemma sum_erase_swap {N : ℕ} (f : Fin N → Fin N → ℂ) :
    (∑ l : Fin N, ∑ m ∈ Finset.univ.erase l, f l m) =
      ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l, f m l := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

private lemma poleAmpA_ode_nonβ_cancel {N : ℕ} (k : ℝ) (c_t x_t : Fin N → ℂ) (j : Fin N)
    (hdist : ∀ a b : Fin N, a ≠ b → Complex.sin ((k : ℂ) * (x_t a - x_t b) / 2) ≠ 0)
    (hstar_dist : ∀ a b : Fin N, Complex.sin ((k : ℂ) * (x_t a - star (x_t b)) / 2) ≠ 0) :
    let Φ := cotKernel k; let Φ' := cotKernelDeriv k
    let S : Fin N → ℂ := fun a ↦ ∑ l : Fin N, star (c_t l) * Φ (x_t a - star (x_t l));
    -(∑ m ∈ Finset.univ.erase j, (c_t j - c_t m) * Φ' (x_t j - x_t m)) * S j +
      c_t j * ∑ l : Fin N, (∑ m ∈ Finset.univ.erase l,
        (star (c_t l) - star (c_t m)) * Φ' (star (x_t l) - star (x_t m))) *
          Φ (x_t j - star (x_t l)) +
      ∑ l : Fin N, Φ' (x_t j - star (x_t l)) *
        (star (c_t l) * ∑ m ∈ Finset.univ.erase j, c_t m * Φ (x_t j - x_t m) -
          c_t j * ∑ m ∈ Finset.univ.erase l, star (c_t m) * Φ (star (x_t m) - star (x_t l))) =
    ∑ l : Fin N, Φ' (x_t j - star (x_t l)) * (c_t j * S j + star (c_t l * S l)) -
      ∑ m ∈ Finset.univ.erase j, Φ' (x_t j - x_t m) * (c_t j * S j - c_t m * S m) := by
  intro Φ Φ' S
  have hF (m : Fin N) (hm : m ∈ Finset.univ.erase j) (l : Fin N) :
      c_t m * star (c_t l) * (Φ (x_t j - star (x_t l)) - Φ (x_t m - star (x_t l))) *
        Φ' (x_t j - x_t m) +
      c_t m * star (c_t l) * Φ (x_t j - x_t m) * Φ' (x_t j - star (x_t l)) +
      c_t m * star (c_t l) * Φ (x_t m - star (x_t l)) * Φ' (x_t j - star (x_t l)) = 0 := by
    have ha : Complex.sin ((k : ℂ) * -(x_t j - x_t m) / 2) ≠ 0 := by
      rw [show -(x_t j - x_t m) = x_t m - x_t j by ring]
      exact hdist m j (Finset.ne_of_mem_erase hm)
    have hid := cotKernel_addition_deriv_identity ha (hstar_dist j l)
      (by rw [show -(x_t j - x_t m) + (x_t j - star (x_t l)) = x_t m - star (x_t l) by ring]
          exact hstar_dist m l)
    rw [show -(x_t j - x_t m) + (x_t j - star (x_t l)) = x_t m - star (x_t l) by ring,
      cotKernel_neg, cotKernelDeriv_neg] at hid
    linear_combination (c_t m * star (c_t l)) * hid
  have hG (l m : Fin N) (hm : m ∈ Finset.univ.erase l) :
      c_t j * star (c_t l) * (Φ (x_t j - star (x_t l)) - Φ (x_t j - star (x_t m))) *
        Φ' (star (x_t m) - star (x_t l)) +
      c_t j * star (c_t l) * Φ (star (x_t m) - star (x_t l)) * Φ' (x_t j - star (x_t m)) -
      c_t j * star (c_t l) * Φ (x_t j - star (x_t l)) * Φ' (x_t j - star (x_t m)) = 0 := by
    have hs : Complex.sin ((k : ℂ) * (star (x_t m) - star (x_t l)) / 2) ≠ 0 := by
      intro h0; apply hdist m l (Finset.ne_of_mem_erase hm); have h := congr_arg star h0
      simp only [Complex.star_def, ← Complex.sin_conj, map_div₀, map_mul, map_sub,
        Complex.conj_ofReal, Complex.conj_ofNat, starRingEnd_self_apply, map_zero] at h; exact h
    have hid := cotKernel_addition_deriv_identity (hstar_dist j m) hs
      (by rw [show (x_t j - star (x_t m)) + (star (x_t m) - star (x_t l)) =
            x_t j - star (x_t l) by ring]; exact hstar_dist j l)
    rw [show (x_t j - star (x_t m)) + (star (x_t m) - star (x_t l)) =
      x_t j - star (x_t l) by ring] at hid
    linear_combination (c_t j * star (c_t l)) * hid
  have h15 : -(∑ m ∈ Finset.univ.erase j, (c_t j - c_t m) * Φ' (x_t j - x_t m)) * S j +
      ∑ m ∈ Finset.univ.erase j, Φ' (x_t j - x_t m) * (c_t j * S j - c_t m * S m) =
      ∑ m ∈ Finset.univ.erase j, ∑ l : Fin N, c_t m * star (c_t l) *
        (Φ (x_t j - star (x_t l)) - Φ (x_t m - star (x_t l))) * Φ' (x_t j - x_t m) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show -((c_t j - c_t m) * Φ' (x_t j - x_t m) * S j) +
        Φ' (x_t j - x_t m) * (c_t j * S j - c_t m * S m) =
        c_t m * Φ' (x_t j - x_t m) * (S j - S m) by ring]
    dsimp only [S]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : c_t j * ∑ l : Fin N, (∑ m ∈ Finset.univ.erase l,
        (star (c_t l) - star (c_t m)) * Φ' (star (x_t l) - star (x_t m))) *
          Φ (x_t j - star (x_t l)) =
      ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l, c_t j * star (c_t l) *
        (Φ (x_t j - star (x_t l)) - Φ (x_t j - star (x_t m))) *
          Φ' (star (x_t m) - star (x_t l)) := by
    rw [Finset.mul_sum]; simp_rw [mul_left_comm (c_t j), Finset.sum_mul, sub_mul,
      Finset.sum_sub_distrib]
    rw [sum_erase_swap (fun l m ↦ star (c_t m) * Φ' (star (x_t l) - star (x_t m)) *
      (c_t j * Φ (x_t j - star (x_t l)))), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [Φ']; rw [cotKernelDeriv_sub k (star (x_t l)) (star (x_t m))]; ring
  have h3 : ∑ l : Fin N, Φ' (x_t j - star (x_t l)) *
        (star (c_t l) * ∑ m ∈ Finset.univ.erase j, c_t m * Φ (x_t j - x_t m) -
          c_t j * ∑ m ∈ Finset.univ.erase l, star (c_t m) * Φ (star (x_t m) - star (x_t l))) =
      (∑ m ∈ Finset.univ.erase j, ∑ l : Fin N,
          c_t m * star (c_t l) * Φ (x_t j - x_t m) * Φ' (x_t j - star (x_t l))) +
        ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
          c_t j * star (c_t l) * Φ (star (x_t m) - star (x_t l)) * Φ' (x_t j - star (x_t m)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; rw [sub_eq_add_neg]; congr 1
    · exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    · rw [← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib]
      rw [sum_erase_swap (fun l m ↦ -(Φ' (x_t j - star (x_t l)) *
        (c_t j * (star (c_t m) * Φ (star (x_t m) - star (x_t l))))))]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        dsimp only [Φ]; rw [cotKernel_sub k (star (x_t l)) (star (x_t m))]; ring
  have h4 : ∑ l : Fin N, Φ' (x_t j - star (x_t l)) * (c_t j * S j + star (c_t l * S l)) =
      (∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
          c_t j * star (c_t l) * Φ (x_t j - star (x_t l)) * Φ' (x_t j - star (x_t m))) -
        ∑ m ∈ Finset.univ.erase j, ∑ l : Fin N,
          c_t m * star (c_t l) * Φ (x_t m - star (x_t l)) * Φ' (x_t j - star (x_t l)) := by
    have hsplit (l : Fin N) : Φ' (x_t j - star (x_t l)) * (c_t j * S j + star (c_t l * S l)) =
        (∑ m ∈ Finset.univ.erase l,
            c_t j * star (c_t m) * Φ (x_t j - star (x_t m)) * Φ' (x_t j - star (x_t l))) -
          ∑ m ∈ Finset.univ.erase j,
            c_t m * star (c_t l) * Φ (x_t m - star (x_t l)) * Φ' (x_t j - star (x_t l)) := by
      have hst : star (c_t l * S l) =
          -star (c_t l) * ∑ m : Fin N, c_t m * Φ (x_t m - star (x_t l)) := by
        simp only [S, Φ, star_mul, star_sum, star_star, cotKernel_conj, star_sub]
        rw [Finset.sum_mul, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [cotKernel_sub k (star (x_t l)) (x_t m)]; ring
      rw [hst]; dsimp only [S]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        show ∀ a b c d e f : ℂ, a * (b * (c * d + e) + -c * (b * d + f)) =
          (a * b) * e - (a * c) * f from fun _ _ _ _ _ _ ↦ by ring,
        Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]; congr 1
    · exact sum_erase_swap fun l m ↦
        c_t j * star (c_t m) * Φ (x_t j - star (x_t m)) * Φ' (x_t j - star (x_t l))
    · exact Finset.sum_comm
  apply sub_eq_zero.mp
  rw [show ∀ a b c d e : ℂ, (a + b + c) - (d - e) = (a + e) + b + c - d from
      fun _ _ _ _ _ ↦ by ring, h15, h2, h3, h4,
    show ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ,
      a₁ + b₁ + (a₂ + b₂) - (b₃ - a₃) = (a₁ + a₂ + a₃) + (b₁ + b₂ - b₃) from
      fun _ _ _ _ _ _ ↦ by ring]
  calc _ = (0 : ℂ) + 0 := congr_arg₂ (· + ·)
        (by rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun m hm ↦ by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_eq_zero fun l _ ↦ hF m hm l)
        (by rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun l _ ↦ by
              rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_eq_zero fun m hm ↦ hG l m hm)
    _ = 0 := zero_add 0

/-- Remark 4.1 (`(4.5)` evolution equation): along any solution of `(4.3)`–`(4.4)`, the
constraint residuals `A_j(t) - {\rm i}` satisfy a homogeneous linear ODE, preserving `(4.5)`. -/
theorem hasDerivAt_poleAmpA_of_ode {N : ℕ} (k β : ℝ) {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0)
    (hdist : ∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0)
    (hstar_dist : ∀ j l : Fin N,
      Complex.sin ((k : ℂ) * (x_pole j t - star (x_pole l t)) / 2) ≠ 0)
    (hode_x : ∀ j : Fin N,
      deriv (x_pole j) t =
        2 * (β : ℂ) / c j t +
          (2 * Complex.I / c j t) *
            ∑ l ∈ Finset.univ.erase j, c l t * cotKernel k (x_pole j t - x_pole l t))
    (hode_c : ∀ j : Fin N,
      deriv (c j) t =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j t - c l t) * cotKernelDeriv k (x_pole j t - x_pole l t))
    (j : Fin N) :
    HasDerivAt
      (fun s : ℝ ↦ poleAmpA k β (fun i ↦ c i s) (fun i ↦ x_pole i s) j - Complex.I)
      (2 * Complex.I * ∑ l : Fin N,
          cotKernelDeriv k (x_pole j t - star (x_pole l t)) *
            ((poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j - Complex.I) +
              star (poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) l - Complex.I)) -
        2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          cotKernelDeriv k (x_pole j t - x_pole l t) *
            ((poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j - Complex.I) -
              (poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) l - Complex.I))) t := by
  let c_t : Fin N → ℂ := fun i ↦ c i t; let x_t : Fin N → ℂ := fun i ↦ x_pole i t
  let S : Fin N → ℂ := fun a ↦ ∑ l : Fin N, star (c_t l) * cotKernel k (x_t a - star (x_t l))
  have hd_S : HasDerivAt (fun s : ℝ ↦ ∑ l : Fin N, star (c l s) *
        cotKernel k (x_pole j s - star (x_pole l s)))
      (∑ l : Fin N, (star (deriv (c l) t) * cotKernel k (x_t j - star (x_t l)) +
        star (c_t l) * ((deriv (x_pole j) t - star (deriv (x_pole l) t)) *
          cotKernelDeriv k (x_t j - star (x_t l))))) t := by
    refine HasDerivAt.fun_sum fun l _ ↦ (hasDerivAt_star_complex (hc_diff l).hasDerivAt).mul ?_
    simpa [Function.comp_def, smul_eq_mul] using (hasDerivAt_cotKernel (hstar_dist j l)).scomp t
      ((hx_diff j).hasDerivAt.sub (hasDerivAt_star_complex (hx_diff l).hasDerivAt))
  have hd_raw :
      HasDerivAt (fun s : ℝ ↦ poleAmpA k β (fun i ↦ c i s) (fun i ↦ x_pole i s) j - Complex.I)
        ((Complex.I * (β : ℂ) * deriv (c j) t + (deriv (c j) t * S j + c_t j * ∑ l : Fin N,
          (star (deriv (c l) t) * cotKernel k (x_t j - star (x_t l)) +
            star (c_t l) * ((deriv (x_pole j) t - star (deriv (x_pole l) t)) *
              cotKernelDeriv k (x_t j - star (x_t l)))))) - 0) t := by
    rw [show (fun s : ℝ ↦ poleAmpA k β (fun i ↦ c i s) (fun i ↦ x_pole i s) j - Complex.I) =
        fun s : ℝ ↦ Complex.I * (β : ℂ) * c j s + c j s * ∑ l : Fin N,
          star (c l s) * cotKernel k (x_pole j s - star (x_pole l s)) - Complex.I from
        funext fun s ↦ by rw [poleAmpA_def]]
    exact (((hc_diff j).hasDerivAt.const_mul (Complex.I * (β : ℂ))).add
      ((hc_diff j).hasDerivAt.mul hd_S)).sub (hasDerivAt_const t Complex.I)
  refine hd_raw.congr_deriv ?_
  have hI : star Complex.I = -Complex.I := by simp
  have hβs : star (β : ℂ) = (β : ℂ) := by simp
  have hdc_star (l : Fin N) :
      star (deriv (c l) t) = 2 * Complex.I * ∑ m ∈ Finset.univ.erase l,
        (star (c_t l) - star (c_t m)) * cotKernelDeriv k (star (x_t l) - star (x_t m)) := by
    have h := congr_arg star (hode_c l)
    simp only [star_mul, star_neg, star_sum, star_sub, cotKernelDeriv_conj, hI,
      show star (2 : ℂ) = 2 by simp] at h
    rw [h, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL (l : Fin N) : c_t l * deriv (x_pole l) t = 2 * (β : ℂ) + 2 * Complex.I *
      ∑ m ∈ Finset.univ.erase l, c_t m * cotKernel k (x_t l - x_t m) := by
    rw [hode_x l]; field_simp [hc_ne l]; ring
  have hdx_sub (l : Fin N) :
      c_t j * star (c_t l) * (deriv (x_pole j) t - star (deriv (x_pole l) t)) =
        2 * (β : ℂ) * (star (c_t l) - c_t j) + 2 * Complex.I * (star (c_t l) *
          ∑ m ∈ Finset.univ.erase j, c_t m * cotKernel k (x_t j - x_t m) -
          c_t j * ∑ m ∈ Finset.univ.erase l,
            star (c_t m) * cotKernel k (star (x_t m) - star (x_t l))) := by
    have hR : star (c_t l) * star (deriv (x_pole l) t) = 2 * (β : ℂ) + 2 * Complex.I *
        ∑ m ∈ Finset.univ.erase l, star (c_t m) * cotKernel k (star (x_t m) - star (x_t l)) := by
      have h := congr_arg star (hL l)
      simp only [star_mul, star_add, star_sum, cotKernel_conj, star_sub, hI, hβs,
        show star (2 : ℂ) = 2 by simp] at h
      have hs : (∑ m ∈ Finset.univ.erase l, cotKernel k (star (x_t l) - star (x_t m)) *
          star (c_t m)) = -∑ m ∈ Finset.univ.erase l,
          star (c_t m) * cotKernel k (star (x_t m) - star (x_t l)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [cotKernel_sub k (star (x_t l)) (star (x_t m))]; ring
      rw [mul_comm (star (c_t l)), h, hs]; ring
    linear_combination star (c_t l) * (hL j) - c_t j * hR
  have hnon := congr_arg (2 * Complex.I * ·)
    (poleAmpA_ode_nonβ_cancel k c_t x_t j hdist hstar_dist)
  have hA1 (l : Fin N) :
      (poleAmpA k β c_t x_t j - Complex.I) + star (poleAmpA k β c_t x_t l - Complex.I) =
        (Complex.I * (β : ℂ) * c_t j + star (Complex.I * (β : ℂ) * c_t l)) +
          (c_t j * S j + star (c_t l * S l)) := by
    simp only [poleAmpA_def, S, star_sub, star_add, hI]; ring
  have hA2 (l : Fin N) :
      (poleAmpA k β c_t x_t j - Complex.I) - (poleAmpA k β c_t x_t l - Complex.I) =
        (Complex.I * (β : ℂ) * c_t j - Complex.I * (β : ℂ) * c_t l) +
          (c_t j * S j - c_t l * S l) := by simp only [poleAmpA_def, S]; ring
  have hs1 : (2 * Complex.I * ∑ l : Fin N, cotKernelDeriv k (x_t j - star (x_t l)) *
      (Complex.I * (β : ℂ) * c_t j + star (Complex.I * (β : ℂ) * c_t l))) =
      ∑ l : Fin N, cotKernelDeriv k (x_t j - star (x_t l)) *
        (2 * (β : ℂ) * (star (c_t l) - c_t j)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul, star_mul, hI, hβs]
    linear_combination (2 * (β : ℂ) * cotKernelDeriv k (x_t j - star (x_t l)) *
      (c_t j - star (c_t l))) * Complex.I_sq
  have hs2 : (2 * Complex.I * ∑ l ∈ Finset.univ.erase j, cotKernelDeriv k (x_t j - x_t l) *
      (Complex.I * (β : ℂ) * c_t j - Complex.I * (β : ℂ) * c_t l)) =
      -(Complex.I * (β : ℂ) * (-2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
        (c_t j - c_t l) * cotKernelDeriv k (x_t j - x_t l))) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul_sum (u : Finset (Fin N)) (w f₁ f₂ : Fin N → ℂ) :
      ∑ l ∈ u, w l * (f₁ l + f₂ l) = (∑ l ∈ u, w l * f₁ l) + ∑ l ∈ u, w l * f₂ l := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [sub_zero, show c_t j * ∑ l : Fin N, (star (deriv (c l) t) *
        cotKernel k (x_t j - star (x_t l)) + star (c_t l) *
          ((deriv (x_pole j) t - star (deriv (x_pole l) t)) *
            cotKernelDeriv k (x_t j - star (x_t l)))) =
      c_t j * ∑ l : Fin N, star (deriv (c l) t) * cotKernel k (x_t j - star (x_t l)) +
        ∑ l : Fin N, cotKernelDeriv k (x_t j - star (x_t l)) *
          (c_t j * star (c_t l) * (deriv (x_pole j) t - star (deriv (x_pole l) t))) by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp_rw [hdx_sub, hdc_star, hode_c j]
  change _ = 2 * Complex.I * ∑ l : Fin N, cotKernelDeriv k (x_t j - star (x_t l)) *
      ((poleAmpA k β c_t x_t j - Complex.I) + star (poleAmpA k β c_t x_t l - Complex.I)) -
    2 * Complex.I * ∑ l ∈ Finset.univ.erase j, cotKernelDeriv k (x_t j - x_t l) *
      ((poleAmpA k β c_t x_t j - Complex.I) - (poleAmpA k β c_t x_t l - Complex.I))
  conv_rhs =>
    simp only [hA1, hA2]
    rw [hmul_sum Finset.univ, hmul_sum (Finset.univ.erase j),
      show ∀ a₁ a₂ b₁ b₂ : ℂ, 2 * Complex.I * (a₁ + a₂) - 2 * Complex.I * (b₁ + b₂) =
        (2 * Complex.I * a₁ - 2 * Complex.I * b₁) + 2 * Complex.I * (a₂ - b₂) from
        fun _ _ _ _ ↦ by ring, hs1, hs2]
  have hsp_lhs : ∑ l : Fin N, cotKernelDeriv k (x_t j - star (x_t l)) *
      (2 * (β : ℂ) * (star (c_t l) - c_t j) + 2 * Complex.I * (star (c_t l) *
        ∑ m ∈ Finset.univ.erase j, c_t m * cotKernel k (x_t j - x_t m) -
        c_t j * ∑ m ∈ Finset.univ.erase l,
          star (c_t m) * cotKernel k (star (x_t m) - star (x_t l)))) =
      (∑ l : Fin N, cotKernelDeriv k (x_t j - star (x_t l)) *
        (2 * (β : ℂ) * (star (c_t l) - c_t j))) + 2 * Complex.I * ∑ l : Fin N,
        cotKernelDeriv k (x_t j - star (x_t l)) * (star (c_t l) *
          ∑ m ∈ Finset.univ.erase j, c_t m * cotKernel k (x_t j - x_t m) -
          c_t j * ∑ m ∈ Finset.univ.erase l,
            star (c_t m) * cotKernel k (star (x_t m) - star (x_t l))) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2pull : c_t j * ∑ l : Fin N, (2 * Complex.I * ∑ m ∈ Finset.univ.erase l,
      (star (c_t l) - star (c_t m)) * cotKernelDeriv k (star (x_t l) - star (x_t m))) *
        cotKernel k (x_t j - star (x_t l)) =
      2 * Complex.I * (c_t j * ∑ l : Fin N, (∑ m ∈ Finset.univ.erase l,
        (star (c_t l) - star (c_t m)) * cotKernelDeriv k (star (x_t l) - star (x_t m))) *
          cotKernel k (x_t j - star (x_t l))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsp_lhs, h2pull]; dsimp only [S] at hnon ⊢; linear_combination hnon

private lemma gronwall_zero_fwd {E E' : ℝ → ℝ} {t₀ b C : ℝ} (hb : t₀ ≤ b)
    (hE_nonneg : ∀ s, 0 ≤ E s) (hE_t0 : E t₀ = 0)
    (hE_deriv : ∀ s ∈ Set.Icc t₀ b, HasDerivAt E (E' s) s)
    (hE_bound : ∀ s ∈ Set.Icc t₀ b, |E' s| ≤ C * E s) :
    ∀ t ∈ Set.Icc t₀ b, E t = 0 := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-C * (s - t₀)) * E s
  have hf_cont : ContinuousOn f (Set.Icc t₀ b) :=
    ((Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).const_mul (-C))).continuousOn).mul
      fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt
  have hf_anti : AntitoneOn f (Set.Icc t₀ b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ b) hf_cont
      (fun s hs ↦ (((((hasDerivAt_id' s).sub_const t₀).const_mul (-C)).exp.mul
        (hE_deriv s (interior_subset hs))).congr_deriv (by ring)).hasDerivWithinAt)
      fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (sub_nonpos.mpr (abs_le.mp (hE_bound s (interior_subset hs))).2)
  intro t ht
  have hle : f t ≤ 0 := by simpa [f, hE_t0] using hf_anti ⟨le_rfl, hb⟩ ht ht.1
  exact le_antisymm (not_lt.mp fun hpos ↦ by
    linarith [mul_pos (Real.exp_pos (-C * (t - t₀))) hpos]) (hE_nonneg t)

private lemma gronwall_zero_on_Icc {E E' : ℝ → ℝ} {a t₀ b C : ℝ} (ha : a ≤ t₀) (hb : t₀ ≤ b)
    (hE_nonneg : ∀ s, 0 ≤ E s) (hE_t0 : E t₀ = 0)
    (hE_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt E (E' s) s)
    (hE_bound : ∀ s ∈ Set.Icc a b, |E' s| ≤ C * E s) :
    ∀ t ∈ Set.Icc a b, E t = 0 := by
  have hfwd := gronwall_zero_fwd hb hE_nonneg hE_t0
    (fun s hs ↦ hE_deriv s (Set.Icc_subset_Icc_left ha hs))
    (fun s hs ↦ hE_bound s (Set.Icc_subset_Icc_left ha hs))
  have hbwd := gronwall_zero_fwd (E := fun r ↦ E (-r)) (E' := fun r ↦ -E' (-r))
    (t₀ := -t₀) (b := -a) (C := C) (neg_le_neg ha) (fun r ↦ hE_nonneg (-r)) (by simp [hE_t0])
    (fun r hr ↦ ((hE_deriv (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).comp r
      (hasDerivAt_neg r)).congr_deriv (by ring))
    (fun r hr ↦ by simpa [abs_neg] using hE_bound (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  intro t ht
  rcases le_or_gt t₀ t with htt | htt
  · exact hfwd t ⟨htt, ht.2⟩
  · simpa using hbwd (-t) ⟨by linarith, by linarith [ht.1]⟩

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Remark 4.1 (`(4.5)` constraint preservation): if `c_j(t)` and `x_j(t)` are differentiable on
`[a, b]`, satisfy `(4.3)`–`(4.4)`, remain nonvanishing (`c_j(s) ≠ 0`), lie in the lower
half-plane (`{\rm Im}\,x_j(s) < 0`) with distinct poles mod `2\pi/k`, and satisfy `(4.5)` at
`t₀ ∈ [a, b]`, then `(4.5)` holds for all `t ∈ [a, b]`. -/
theorem remark4_1_constraint_preserved {N : ℕ} {k β : ℝ} (hk : k ≠ 0)
    {a t₀ b : ℝ} (ha : a ≤ t₀) (hb : t₀ ≤ b) {c x_pole : Fin N → ℝ → ℂ}
    (hc_diff : ∀ s ∈ Set.Icc a b, ∀ j : Fin N, DifferentiableAt ℝ (c j) s)
    (hx_diff : ∀ s ∈ Set.Icc a b, ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) s)
    (hc_ne : ∀ s ∈ Set.Icc a b, ∀ j : Fin N, c j s ≠ 0)
    (him : ∀ s ∈ Set.Icc a b, ∀ j : Fin N, (x_pole j s).im < 0)
    (hdist : ∀ s ∈ Set.Icc a b, ∀ j l : Fin N, j ≠ l →
      Complex.sin ((k : ℂ) * (x_pole j s - x_pole l s) / 2) ≠ 0)
    (hode_x : ∀ s ∈ Set.Icc a b, ∀ j : Fin N,
      deriv (x_pole j) s =
        2 * (β : ℂ) / c j s +
          (2 * Complex.I / c j s) *
            ∑ l ∈ Finset.univ.erase j, c l s * cotKernel k (x_pole j s - x_pole l s))
    (hode_c : ∀ s ∈ Set.Icc a b, ∀ j : Fin N,
      deriv (c j) s =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j s - c l s) * cotKernelDeriv k (x_pole j s - x_pole l s))
    (ht0 : ∀ j : Fin N,
      1 - (β : ℂ) * c j t₀ +
        Complex.I * c j t₀ *
          ∑ l : Fin N, cotKernel k (x_pole j t₀ - star (x_pole l t₀)) * star (c l t₀) = 0) :
    ∀ t ∈ Set.Icc a b, ∀ j : Fin N,
      1 - (β : ℂ) * c j t +
        Complex.I * c j t *
          ∑ l : Fin N, cotKernel k (x_pole j t - star (x_pole l t)) * star (c l t) = 0 := by
  let z : ℝ → Fin N → ℂ := fun s j ↦
    poleAmpA k β (fun i ↦ c i s) (fun i ↦ x_pole i s) j - Complex.I
  let dz : ℝ → Fin N → ℂ := fun s j ↦
    2 * Complex.I * ∑ l : Fin N,
        cotKernelDeriv k (x_pole j s - star (x_pole l s)) * (z s j + star (z s l)) -
      2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
        cotKernelDeriv k (x_pole j s - x_pole l s) * (z s j - z s l)
  let E : ℝ → ℝ := fun s ↦ ∑ j : Fin N, Complex.normSq (z s j)
  let E' : ℝ → ℝ := fun s ↦ ∑ j : Fin N, 2 * (star (z s j) * dz s j).re
  have hstar_dist (s : ℝ) (hs : s ∈ Set.Icc a b) (j l : Fin N) :
      Complex.sin ((k : ℂ) * (x_pole j s - star (x_pole l s)) / 2) ≠ 0 :=
    sin_half_mul_ne_zero_of_im_ne_zero hk (by
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im]
      linarith [him s hs j, him s hs l])
  have hE_deriv (s : ℝ) (hs : s ∈ Set.Icc a b) : HasDerivAt E (E' s) s := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hzj : HasDerivAt (fun r ↦ z r j) (dz s j) s :=
      hasDerivAt_poleAmpA_of_ode k β (hc_diff s hs) (hx_diff s hs) (hc_ne s hs)
        (hdist s hs) (hstar_dist s hs) (hode_x s hs) (hode_c s hs) j
    have hre :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_star_complex hzj).mul hzj)
    rw [show (fun r : ℝ ↦ Complex.normSq (z r j)) = fun r ↦ (star (z r j) * z r j).re from
      funext fun r ↦ by rw [Complex.normSq_apply]; simp [Complex.mul_re]]
    refine hre.congr_deriv ?_
    have hconj : (star (dz s j) * z s j).re = (star (z s j) * dz s j).re := by
      rw [show star (dz s j) * z s j = star (star (z s j) * dz s j) by simp [star_mul]]; simp
    simp only [Complex.reCLM_apply, Complex.add_re, hconj]; ring
  let B₁ : ℝ → ℝ := fun s ↦
    ∑ j : Fin N, ∑ l : Fin N, ‖cotKernelDeriv k (x_pole j s - star (x_pole l s))‖
  let B₂ : ℝ → ℝ := fun s ↦
    ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, ‖cotKernelDeriv k (x_pole j s - x_pole l s)‖
  have hx_cont (j : Fin N) : ContinuousOn (x_pole j) (Set.Icc a b) :=
    fun s hs ↦ (hx_diff s hs j).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn (fun s ↦ B₁ s + B₂ s) (Set.Icc a b) := by
    refine (continuousOn_sum_real _ fun j _ ↦ continuousOn_sum_real _ fun l _ ↦
        ContinuousOn.norm ?_).add
      (continuousOn_sum_real _ fun j _ ↦ continuousOn_sum_real _ fun l hl ↦
        ContinuousOn.norm ?_) <;> simp_rw [cotKernelDeriv_def]
    · exact ContinuousOn.div continuousOn_const ((Complex.continuous_sin.comp_continuousOn
        ((continuousOn_const.mul ((hx_cont j).sub (Complex.conjCLE.continuous.comp_continuousOn
          (hx_cont l)))).div_const _)).pow 2) fun s hs ↦ pow_ne_zero 2 (hstar_dist s hs j l)
    · exact ContinuousOn.div continuousOn_const ((Complex.continuous_sin.comp_continuousOn
        ((continuousOn_const.mul ((hx_cont j).sub (hx_cont l))).div_const _)).pow 2) fun s hs ↦
        pow_ne_zero 2 (hdist s hs j l (Ne.symm (Finset.ne_of_mem_erase hl)))
  obtain ⟨smax, _, hsmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_trans ha hb)) hB_cont
  let K : ℝ := B₁ smax + B₂ smax
  have hB_nn (s : ℝ) : 0 ≤ B₁ s ∧ 0 ≤ B₂ s :=
    ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
  have hK_nonneg : 0 ≤ K := add_nonneg (hB_nn smax).1 (hB_nn smax).2
  have hK_le (s : ℝ) (hs : s ∈ Set.Icc a b) (j l : Fin N) :
      ‖cotKernelDeriv k (x_pole j s - star (x_pole l s))‖ ≤ K ∧
        (l ∈ Finset.univ.erase j → ‖cotKernelDeriv k (x_pole j s - x_pole l s)‖ ≤ K) :=
    ⟨(le_trans (Finset.single_le_sum (f := fun l' ↦
          ‖cotKernelDeriv k (x_pole j s - star (x_pole l' s))‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l))
        (Finset.single_le_sum (f := fun j' ↦ ∑ l' : Fin N,
          ‖cotKernelDeriv k (x_pole j' s - star (x_pole l' s))‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))).trans
        ((le_add_of_nonneg_right (hB_nn s).2).trans (hsmax hs)),
      fun hl ↦ (le_trans (Finset.single_le_sum (f := fun l' ↦
          ‖cotKernelDeriv k (x_pole j s - x_pole l' s)‖) (fun _ _ ↦ norm_nonneg _) hl)
        (Finset.single_le_sum (f := fun j' ↦ ∑ l' ∈ Finset.univ.erase j',
          ‖cotKernelDeriv k (x_pole j' s - x_pole l' s)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))).trans
        ((le_add_of_nonneg_left (hB_nn s).1).trans (hsmax hs))⟩
  let C : ℝ := 24 * (N : ℝ) * K
  have hE_bound (s : ℝ) (hs : s ∈ Set.Icc a b) : |E' s| ≤ C * E s := by
    have hE_norm : E s = ∑ j : Fin N, ‖z s j‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
      (g := fun j ↦ 8 * K * (2 * (N : ℝ) * ‖z s j‖ ^ 2 + E s)) fun j _ ↦ ?_) ?_)
    · have hre_le : |2 * (star (z s j) * dz s j).re| ≤ 2 * ‖z s j‖ * ‖dz s j‖ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) (by norm_num)
        rw [norm_mul, norm_star]
      have h1 : ‖2 * Complex.I * ∑ l : Fin N,
          cotKernelDeriv k (x_pole j s - star (x_pole l s)) * (z s j + star (z s l))‖ ≤
          2 * K * ∑ l : Fin N, (‖z s j‖ + ‖z s l‖) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [norm_mul]; exact mul_le_mul (hK_le s hs j l).1
          ((norm_add_le _ _).trans_eq (by simp)) (norm_nonneg _) hK_nonneg
      have h2 : ‖2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          cotKernelDeriv k (x_pole j s - x_pole l s) * (z s j - z s l)‖ ≤
          2 * K * ∑ l : Fin N, (‖z s j‖ + ‖z s l‖) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun l hl ↦ ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
            fun _ _ _ ↦ by positivity)
        rw [norm_mul]
        exact mul_le_mul ((hK_le s hs j l).2 hl) (norm_sub_le _ _) (norm_nonneg _) hK_nonneg
      have hd_le : ‖dz s j‖ ≤ 4 * K * ∑ l : Fin N, (‖z s j‖ + ‖z s l‖) :=
        (norm_sub_le _ _).trans (by linarith)
      calc |2 * (star (z s j) * dz s j).re| ≤ 2 * ‖z s j‖ * ‖dz s j‖ := hre_le
        _ ≤ 2 * ‖z s j‖ * (4 * K * ∑ l : Fin N, (‖z s j‖ + ‖z s l‖)) :=
            mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ = 8 * K * ∑ l : Fin N, (‖z s j‖ ^ 2 + ‖z s j‖ * ‖z s l‖) := by
            simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 8 * K * ∑ l : Fin N, (2 * ‖z s j‖ ^ 2 + ‖z s l‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ by
              nlinarith [sq_nonneg (‖z s j‖ - ‖z s l‖)]) (by positivity)
        _ = 8 * K * (2 * (N : ℝ) * ‖z s j‖ ^ 2 + E s) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hE_norm]
            ring
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← hE_norm]
      exact le_of_eq (by dsimp only [C]; ring)
  have hE_t0 : E t₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hz0 : z t₀ j = 0 := sub_eq_zero.mpr
      ((poleAmpA_eq_I_iff_4_5 k β (fun i ↦ c i t₀) (fun i ↦ x_pole i t₀) j).mpr (ht0 j))
    simp [hz0]
  have hE_zero := gronwall_zero_on_Icc ha hb
    (fun s ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) hE_t0 hE_deriv hE_bound
  intro t ht j
  exact (poleAmpA_eq_I_iff_4_5 k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j).mp (sub_eq_zero.mp
    (Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).mp (hE_zero t ht) j (Finset.mem_univ j))))

end

end

end Papers.arxiv_2302_05108
