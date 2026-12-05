module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.CharFunEstimates

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Upper Bound on the Characteristic Function

This module establishes the exponential decay bound
$\|S_t(\vartheta)\|_\infty \le (1 - \vartheta^2 / 128)^{\lfloor N / 2 \rfloor}$ and
$|\gamma_t(\vartheta)| \le (1 - \vartheta^2 / 128)^{\lfloor N / 2 \rfloor}$ for all
$t \in \mathbb{N}$ and $|\vartheta| \le \pi$, where $N = |t|_{\mathtt{01}}$ is the number of
maximal blocks of $\mathtt{1}$s in the binary expansion of $t$, from Bartosz Sobolewski and Lukas
Spiegelhofer, *Block occurrences in the binary expansion* (`arXiv:2309.00142`,
`Block_occurences.tex`, Subsection 3.3).

## Main declarations

* `Papers.arxiv_2309_00142.norm_charVec_le`: vector norm decay
  $\|S_t(\vartheta)\|_\infty \le (1 - \vartheta^2 / 128)^{\lfloor N / 2 \rfloor}$.
* `Papers.arxiv_2309_00142.norm_charFun_le`: Proposition `\ref{prop_char_fun_bound}`.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Subsection 3.3 (lines 1366–1413): `norm_charVec_le` and `norm_charFun_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex

namespace Papers.arxiv_2309_00142

/-! ### Contraction of single matrix steps -/

private lemma norm_half_add_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(a + b) / 2‖ ≤ B := by
  rw [norm_div, Complex.norm_ofNat]
  linarith [norm_add_le a b]

private lemma norm_half_expI_mul_add_le (x : ℝ) {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(expI x * a + b) / 2‖ ≤ B := by
  refine norm_half_add_le ?_ hb
  rw [norm_mul, norm_expI, one_mul]
  exact ha

private lemma norm_half_add_expI_mul_le (x : ℝ) {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(a + expI x * b) / 2‖ ≤ B := by
  refine norm_half_add_le ha ?_
  rw [norm_mul, norm_expI, one_mul]
  exact hb

private lemma norm_half_expI_mul_add_expI_mul_le (x y : ℝ) {a b : ℂ} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(expI x * a + expI y * b) / 2‖ ≤ B := by
  refine norm_half_add_le ?_ ?_
  · rw [norm_mul, norm_expI, one_mul]; exact ha
  · rw [norm_mul, norm_expI, one_mul]; exact hb

private lemma vecSupNorm_matD0_mulVec_le (θ : ℝ) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD0 θ) v) ≤ vecSupNorm v := by
  rw [vecSupNorm_le_iff]
  intro i
  have h0 := norm_apply_le_vecSupNorm v 0
  have h1 := norm_apply_le_vecSupNorm v 1
  have h2 := norm_apply_le_vecSupNorm v 2
  have h3 := norm_apply_le_vecSupNorm v 3
  rw [matD0_mulVec]
  fin_cases i
  · exact norm_half_add_le h0 h1
  · exact norm_half_add_le h0 h1
  · exact norm_half_add_expI_mul_le θ h0 h1
  · exact norm_half_add_expI_mul_le (-θ) h2 h3
  · exact norm_half_add_le h2 h3
  · exact norm_half_expI_mul_add_expI_mul_le θ (-θ) h2 h3

private lemma vecSupNorm_matD1_mulVec_le (θ : ℝ) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD1 θ) v) ≤ vecSupNorm v := by
  rw [vecSupNorm_le_iff]
  intro i
  have h2 := norm_apply_le_vecSupNorm v 2
  have h3 := norm_apply_le_vecSupNorm v 3
  have h4 := norm_apply_le_vecSupNorm v 4
  have h5 := norm_apply_le_vecSupNorm v 5
  rw [matD1_mulVec]
  fin_cases i
  · exact norm_half_add_le h2 h3
  · exact norm_half_expI_mul_add_expI_mul_le θ (-θ) h2 h3
  · exact norm_half_expI_mul_add_le θ h2 h3
  · exact norm_half_add_expI_mul_le (-θ) h4 h5
  · exact norm_half_add_le h4 h5
  · exact norm_half_add_le h4 h5

/-! ### Phase-cancellation bound and four-step contraction -/

private noncomputable def expZ (k : ℤ) (θ : ℝ) : ℂ :=
  expI ((k : ℝ) * θ)

private lemma expZ_zero (θ : ℝ) : expZ 0 θ = 1 := by
  simp [expZ]

private lemma expZ_one (θ : ℝ) : expZ 1 θ = expI θ := by
  simp [expZ]

private lemma expZ_neg_one (θ : ℝ) : expZ (-1) θ = expI (-θ) := by
  simp [expZ]

private lemma expZ_add (a b : ℤ) (θ : ℝ) : expZ (a + b) θ = expZ a θ * expZ b θ := by
  simp only [expZ, Int.cast_add, add_mul, expI_add]

private lemma expZ_pow (a : ℤ) (n : ℕ) (θ : ℝ) : expZ a θ ^ n = expZ (n * a) θ := by
  induction n with
  | zero => simp [expZ]
  | succ n ih =>
    rw [pow_succ', ih, ← expZ_add]
    congr 1
    push_cast
    ring

private lemma expZ_mul_right_comm (a b : ℤ) (θ : ℝ) (w : ℂ) :
    expZ a θ * w * expZ b θ = expZ (a + b) θ * w := by
  rw [mul_right_comm, ← expZ_add]

private lemma mul_expZ_mul_expZ (a b : ℤ) (θ : ℝ) (w : ℂ) :
    w * expZ a θ * expZ b θ = expZ (a + b) θ * w := by
  rw [mul_assoc, ← expZ_add, mul_comm]

private lemma norm_expZ (k : ℤ) (θ : ℝ) : ‖expZ k θ‖ = 1 :=
  norm_expI _

private lemma norm_one_add_expI_le {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖(1 : ℂ) + expI θ‖ ≤ 2 - θ ^ 2 / 8 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hexp : expI θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [expI_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((1 : ℂ) + expI θ).re = 1 + Real.cos θ := by
    rw [hexp, Complex.add_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((1 : ℂ) + expI θ).im = Real.sin θ := by
    rw [hexp, Complex.add_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hnsq : Complex.normSq ((1 : ℂ) + expI θ) = (2 * Real.cos (θ / 2)) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    nlinarith
  have hcos_nn : 0 ≤ 2 * Real.cos (θ / 2) := by
    have habs : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp habs)
    linarith
  have hnorm_eq : ‖(1 : ℂ) + expI θ‖ = 2 * Real.cos (θ / 2) := by
    rw [Complex.norm_def, hnsq, Real.sqrt_sq hcos_nn]
  rw [hnorm_eq]
  set x := |θ| / 4
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt : x < 1 := by
    dsimp [x]; linarith
  have hcos2 : Real.cos (θ / 2) = 1 - 2 * Real.sin x ^ 2 := by
    rw [← Real.cos_abs (θ / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |θ| / 2 = 2 * x by dsimp [x]; ring, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq x
    linarith
  rw [hcos2]
  rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
  · have hθ0 : θ = 0 := by
      have : |θ| = 0 := by dsimp [x] at hx0; linarith
      exact abs_eq_zero.mp this
    simp [← hx0, hθ0]
  · have hsin_gt := Real.sin_gt_sub_cube hx_pos
    have hsin_lb : (3 / 4 : ℝ) * x ≤ Real.sin x := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have hx3 : x ^ 3 ≤ x := by nlinarith
      linarith
    have hsin_sq : (9 / 16 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 := by nlinarith
    have hxsq : x ^ 2 = θ ^ 2 / 16 := by dsimp [x]; rw [div_pow, sq_abs]; norm_num
    nlinarith

private lemma norm_expZ_add_succ_le (k : ℤ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖expZ k θ + expZ (k + 1) θ‖ ≤ 2 - θ ^ 2 / 8 := by
  have h : expZ k θ + expZ (k + 1) θ = expZ k θ * ((1 : ℂ) + expI θ) := by
    rw [expZ_add, expZ_one, mul_add, mul_one]
  rw [h, norm_mul, norm_expZ, one_mul]
  exact norm_one_add_expI_le hθ

private lemma norm_expZ_mul_le (k : ℤ) (θ : ℝ) {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) :
    ‖expZ k θ * z‖ ≤ B := by
  rw [norm_mul, norm_expZ, one_mul]; exact hz

private lemma norm_sixteen_div_le {w s : ℂ} {B θ : ℝ} (hw : ‖w‖ ≤ (2 - θ ^ 2 / 8) * B)
    (hs : ‖s‖ ≤ 14 * B) :
    ‖(w + s) / 16‖ ≤ (1 - θ ^ 2 / 128) * B := by
  rw [norm_div, Complex.norm_ofNat]
  have htri := norm_add_le w s
  linarith

private lemma norm_eight_div_le {w s : ℂ} {B θ : ℝ} (hw : ‖w‖ ≤ (2 - θ ^ 2 / 8) * B)
    (hs : ‖s‖ ≤ 6 * B) :
    ‖(w + s) / 8‖ ≤ (1 - θ ^ 2 / 128) * B := by
  rw [norm_div, Complex.norm_ofNat]
  have htri := norm_add_le w s
  have hθ2 : 0 ≤ θ ^ 2 * B := by
    have hB : 0 ≤ B := by
      have : 0 ≤ 6 * B := (norm_nonneg s).trans hs
      linarith
    positivity
  linarith

private lemma norm_sum_list_le (l : List ℂ) (B : ℝ) (hl : ∀ z ∈ l, ‖z‖ ≤ B) :
    ‖l.sum‖ ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hz := hl z (by simp)
    have hzs := ih (fun w hw ↦ hl w (by simp [hw]))
    calc ‖z + zs.sum‖ ≤ ‖z‖ + ‖zs.sum‖ := norm_add_le _ _
      _ ≤ B + (zs.length : ℝ) * B := add_le_add hz hzs
      _ = ((zs.length : ℝ) + 1) * B := by ring

private lemma norm_expZ_list_le (θ : ℝ) (v : Fin 6 → ℂ) (B : ℝ)
    (hv : ∀ j : Fin 6, ‖v j‖ ≤ B) (l : List (ℤ × Fin 6)) :
    ‖(l.map fun p ↦ expZ p.1 θ * v p.2).sum‖ ≤ (l.length : ℝ) * B := by
  simpa using norm_sum_list_le (l.map fun p ↦ expZ p.1 θ * v p.2) B (by
    intro z hz
    rcases List.mem_map.mp hz with ⟨p, _, rfl⟩
    exact norm_expZ_mul_le p.1 θ (hv p.2))

private lemma vec6_apply_eq {α : Type*} (a b c d e f a' b' c' d' e' f' : α)
    (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') (h4 : e = e') (h5 : f = f') :
    (![a, b, c, d, e, f] : Fin 6 → α) = ![a', b', c', d', e', f'] := by
  subst h0 h1 h2 h3 h4 h5; rfl

private lemma vecSupNorm_D1_D0_D0_Da_mulVec_le {θ : ℝ} (hθ : |θ| ≤ Real.pi)
    (a : Bool) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD1 θ) (Matrix.mulVec (matD0 θ) (Matrix.mulVec (matD0 θ)
      (Matrix.mulVec (if a then matD1 θ else matD0 θ) v)))) ≤
      (1 - θ ^ 2 / 128) * vecSupNorm v := by
  set y := Matrix.mulVec (if a then matD1 θ else matD0 θ) v
  have hyB : vecSupNorm y ≤ vecSupNorm v := by
    cases a
    · exact vecSupNorm_matD0_mulVec_le θ v
    · exact vecSupNorm_matD1_mulVec_le θ v
  set B := vecSupNorm v
  have hB : 0 ≤ B := vecSupNorm_nonneg v
  have hv : ∀ j : Fin 6, ‖v j‖ ≤ B := norm_apply_le_vecSupNorm v
  have hy : ∀ j : Fin 6, ‖y j‖ ≤ B := fun j ↦ (norm_apply_le_vecSupNorm y j).trans hyB
  have hpair_y : ∀ k : ℤ, ∀ j : Fin 6,
      ‖(expZ k θ + expZ (k + 1) θ) * y j‖ ≤ (2 - θ ^ 2 / 8) * B := fun k j ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_expZ_add_succ_le k hθ) (hy j) (norm_nonneg _)
      (by have hpi : Real.pi < 4 := Real.pi_lt_four; have := abs_le.mp hθ; nlinarith)
  have hpair_v : ∀ k : ℤ, ∀ j : Fin 6,
      ‖(expZ k θ + expZ (k + 1) θ) * v j‖ ≤ (2 - θ ^ 2 / 8) * B := fun k j ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_expZ_add_succ_le k hθ) (hv j) (norm_nonneg _)
      (by have hpi : Real.pi < 4 := Real.pi_lt_four; have := abs_le.mp hθ; nlinarith)
  have hlist6_y : ∀ l : List (ℤ × Fin 6), l.length ≤ 6 →
      ‖(l.map fun p ↦ expZ p.1 θ * y p.2).sum‖ ≤ 6 * B := fun l hl ↦ by
    have hlen : (l.length : ℝ) ≤ 6 := by exact_mod_cast hl
    exact (norm_expZ_list_le θ y B hy l).trans (mul_le_mul_of_nonneg_right hlen hB)
  have hlist14_v : ∀ l : List (ℤ × Fin 6), l.length ≤ 14 →
      ‖(l.map fun p ↦ expZ p.1 θ * v p.2).sum‖ ≤ 14 * B := fun l hl ↦ by
    have hlen : (l.length : ℝ) ≤ 14 := by exact_mod_cast hl
    exact (norm_expZ_list_le θ v B hv l).trans (mul_le_mul_of_nonneg_right hlen hB)
  let u1 := Matrix.mulVec (matD0 θ) y
  let u2 := Matrix.mulVec (matD0 θ) u1
  have hu1_0 : u1 0 = (y 0 + y 1) / 2 := by simp [u1, matD0_mulVec]
  have hu1_1 : u1 1 = (y 0 + y 1) / 2 := by simp [u1, matD0_mulVec]
  have hu1_2 : u1 2 = (y 0 + expI θ * y 1) / 2 := by simp [u1, matD0_mulVec]
  have hu1_3 : u1 3 = (y 2 + expI (-θ) * y 3) / 2 := by simp [u1, matD0_mulVec]
  have hu2_2 : u2 2 = (u1 0 + expI θ * u1 1) / 2 := by simp [u2, matD0_mulVec]
  have hu2_3 : u2 3 = (u1 2 + expI (-θ) * u1 3) / 2 := by simp [u2, matD0_mulVec]
  have hu2_4 : u2 4 = (u1 2 + u1 3) / 2 := by simp [u2, matD0_mulVec]
  have hu2_5 : u2 5 = (expI θ * u1 2 + expI (-θ) * u1 3) / 2 := by simp [u2, matD0_mulVec]
  have hrow3 : (u2 4 + expI (-θ) * u2 5) / 2 =
      ((expZ 0 θ + expZ 1 θ) * v (if a then 2 else 0) +
        ((if a then
          [(0, 2), (2, 2), (2, 2), (-1, 2),
           (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (-2, 3),
           (-1, 4), (-3, 4), (-2, 5), (-4, 5)]
         else
          [(0, 0), (0, 0), (1, 0), (-2, 0),
           (0, 1), (0, 1), (1, 1), (1, 1), (1, 1), (-1, 1),
           (-1, 2), (-3, 2), (-2, 3), (-4, 3)]).map
          fun p ↦ expZ p.1 θ * v p.2).sum) / 16 := by
    rw [hu2_4, hu2_5, hu1_2, hu1_3]
    dsimp only [y]
    cases a
    · simp [matD0_mulVec, ← expZ_one θ, ← expZ_neg_one θ]
      ring_nf; simp only [expZ_pow]
      simp only [mul_expZ_mul_expZ]
      simp [expZ, expI_zero]
      ring
    · simp [matD1_mulVec, ← expZ_one θ, ← expZ_neg_one θ]
      ring_nf; simp only [expZ_pow]
      simp only [mul_expZ_mul_expZ]
      simp [expZ, expI_zero]
      ring
  have hmul : Matrix.mulVec (matD1 θ) (Matrix.mulVec (matD0 θ) (Matrix.mulVec (matD0 θ) y)) =
      ![((expZ 0 θ + expZ 1 θ) * y 0 +
          ([(0, 0), (0, 1), (1, 1), (1, 1), (-1, 2), (-2, 3)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 1 θ + expZ 2 θ) * y 0 +
          ([(-1, 0), (0, 1), (1, 1), (2, 1), (-2, 2), (-3, 3)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 0 θ + expZ 1 θ) * y 0 +
          ([(2, 0), (1, 1), (1, 1), (2, 1), (-1, 2), (-2, 3)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 0 θ + expZ 1 θ) * v (if a then 2 else 0) +
          ((if a then
            [(0, 2), (2, 2), (2, 2), (-1, 2),
             (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (-2, 3),
             (-1, 4), (-3, 4), (-2, 5), (-4, 5)]
           else
            [(0, 0), (0, 0), (1, 0), (-2, 0),
             (0, 1), (0, 1), (1, 1), (1, 1), (1, 1), (-1, 1),
             (-1, 2), (-3, 2), (-2, 3), (-4, 3)]).map
            fun p ↦ expZ p.1 θ * v p.2).sum) / 16,
        ((expZ 0 θ + expZ 1 θ) * y 0 +
          ([(1, 1), (2, 1), (0, 2), (-1, 2), (-1, 3), (-2, 3)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 0 θ + expZ 1 θ) * y 0 +
          ([(1, 1), (2, 1), (0, 2), (-1, 2), (-1, 3), (-2, 3)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8] := by
    change Matrix.mulVec (matD1 θ) u2 = _
    rw [matD1_mulVec]
    refine vec6_apply_eq _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hu2_2, hu2_3, hu1_0, hu1_1, hu1_2, hu1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hu2_2, hu2_3, hu1_0, hu1_1, hu1_2, hu1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_mul_right_comm]
      simp only [Int.reduceAdd, expZ_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hu2_2, hu2_3, hu1_0, hu1_1, hu1_2, hu1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_zero]
      ring
    · exact hrow3
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hu2_4, hu2_5, hu1_2, hu1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hu2_4, hu2_5, hu1_2, hu1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_zero]
      ring
  rw [hmul, vecSupNorm_le_iff]
  intro i
  fin_cases i
  · exact norm_eight_div_le (hpair_y 0 0) (hlist6_y _ (by decide))
  · exact norm_eight_div_le (hpair_y 1 0) (hlist6_y _ (by decide))
  · exact norm_eight_div_le (hpair_y 0 0) (hlist6_y _ (by decide))
  · refine norm_sixteen_div_le (hpair_v 0 _) (hlist14_v _ ?_)
    cases a <;> decide
  · exact norm_eight_div_le (hpair_y 0 0) (hlist6_y _ (by decide))
  · exact norm_eight_div_le (hpair_y 0 0) (hlist6_y _ (by decide))

private lemma vecSupNorm_D1_D0_D1_Da_mulVec_le {θ : ℝ} (hθ : |θ| ≤ Real.pi)
    (a : Bool) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD1 θ) (Matrix.mulVec (matD0 θ) (Matrix.mulVec (matD1 θ)
      (Matrix.mulVec (if a then matD1 θ else matD0 θ) v)))) ≤
      (1 - θ ^ 2 / 128) * vecSupNorm v := by
  set y := Matrix.mulVec (if a then matD1 θ else matD0 θ) v
  have hyB : vecSupNorm y ≤ vecSupNorm v := by
    cases a
    · exact vecSupNorm_matD0_mulVec_le θ v
    · exact vecSupNorm_matD1_mulVec_le θ v
  set B := vecSupNorm v
  have hB : 0 ≤ B := vecSupNorm_nonneg v
  have hv : ∀ j : Fin 6, ‖v j‖ ≤ B := norm_apply_le_vecSupNorm v
  have hy : ∀ j : Fin 6, ‖y j‖ ≤ B := fun j ↦ (norm_apply_le_vecSupNorm y j).trans hyB
  have hpair_y : ∀ k : ℤ, ∀ j : Fin 6,
      ‖(expZ k θ + expZ (k + 1) θ) * y j‖ ≤ (2 - θ ^ 2 / 8) * B := fun k j ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_expZ_add_succ_le k hθ) (hy j) (norm_nonneg _)
      (by have hpi : Real.pi < 4 := Real.pi_lt_four; have := abs_le.mp hθ; nlinarith)
  have hpair_v : ∀ k : ℤ, ∀ j : Fin 6,
      ‖(expZ k θ + expZ (k + 1) θ) * v j‖ ≤ (2 - θ ^ 2 / 8) * B := fun k j ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_expZ_add_succ_le k hθ) (hv j) (norm_nonneg _)
      (by have hpi : Real.pi < 4 := Real.pi_lt_four; have := abs_le.mp hθ; nlinarith)
  have hlist6_y : ∀ l : List (ℤ × Fin 6), l.length ≤ 6 →
      ‖(l.map fun p ↦ expZ p.1 θ * y p.2).sum‖ ≤ 6 * B := fun l hl ↦ by
    have hlen : (l.length : ℝ) ≤ 6 := by exact_mod_cast hl
    exact (norm_expZ_list_le θ y B hy l).trans (mul_le_mul_of_nonneg_right hlen hB)
  have hlist14_v : ∀ l : List (ℤ × Fin 6), l.length ≤ 14 →
      ‖(l.map fun p ↦ expZ p.1 θ * v p.2).sum‖ ≤ 14 * B := fun l hl ↦ by
    have hlen : (l.length : ℝ) ≤ 14 := by exact_mod_cast hl
    exact (norm_expZ_list_le θ v B hv l).trans (mul_le_mul_of_nonneg_right hlen hB)
  let z1 := Matrix.mulVec (matD1 θ) y
  let z2 := Matrix.mulVec (matD0 θ) z1
  have hz1_0 : z1 0 = (y 2 + y 3) / 2 := by simp [z1, matD1_mulVec]
  have hz1_1 : z1 1 = (expI θ * y 2 + expI (-θ) * y 3) / 2 := by simp [z1, matD1_mulVec]
  have hz1_2 : z1 2 = (expI θ * y 2 + y 3) / 2 := by simp [z1, matD1_mulVec]
  have hz1_3 : z1 3 = (y 4 + expI (-θ) * y 5) / 2 := by simp [z1, matD1_mulVec]
  have hz2_2 : z2 2 = (z1 0 + expI θ * z1 1) / 2 := by simp [z2, matD0_mulVec]
  have hz2_3 : z2 3 = (z1 2 + expI (-θ) * z1 3) / 2 := by simp [z2, matD0_mulVec]
  have hz2_4 : z2 4 = (z1 2 + z1 3) / 2 := by simp [z2, matD0_mulVec]
  have hz2_5 : z2 5 = (expI θ * z1 2 + expI (-θ) * z1 3) / 2 := by simp [z2, matD0_mulVec]
  have hrow3 : (z2 4 + expI (-θ) * z2 5) / 2 =
      ((expZ (-1) θ + expZ 0 θ) * v (if a then 5 else 3) +
        ((if a then
          [(2, 2), (2, 2), (1, 3), (1, 3),
           (0, 4), (0, 4), (0, 4), (-1, 4), (-2, 4), (-3, 4),
           (-1, 5), (-1, 5), (-2, 5), (-3, 5)]
         else
          [(1, 0), (1, 0), (2, 1), (2, 1), (0, 2), (0, 2), (0, 2), (0, 2),
           (-2, 2), (-2, 2), (-1, 3), (-2, 3), (-2, 3), (-4, 3)]).map
          fun p ↦ expZ p.1 θ * v p.2).sum) / 16 := by
    rw [hz2_4, hz2_5, hz1_2, hz1_3]
    dsimp only [y]
    cases a
    · simp [matD0_mulVec, ← expZ_one θ, ← expZ_neg_one θ]
      ring_nf; simp only [expZ_pow]
      simp only [← expZ_add, expZ_mul_right_comm]
      simp [expZ, expI_zero]
      ring
    · simp [matD1_mulVec, ← expZ_one θ, ← expZ_neg_one θ]
      ring_nf; simp only [expZ_pow]
      simp only [← expZ_add, expZ_mul_right_comm]
      simp [expZ, expI_zero]
      ring
  have hmul : Matrix.mulVec (matD1 θ) (Matrix.mulVec (matD0 θ) (Matrix.mulVec (matD1 θ) y)) =
      ![((expZ 0 θ + expZ 1 θ) * y 2 +
          ([(2, 2), (0, 3), (0, 3), (0, 3), (-1, 4), (-2, 5)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 0 θ + expZ 1 θ) * y 2 +
          ([(3, 2), (1, 3), (1, 3), (-1, 3), (-2, 4), (-3, 5)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 0 θ + expZ 1 θ) * y 3 +
          ([(1, 2), (1, 2), (3, 2), (1, 3), (-1, 4), (-2, 5)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ (-1) θ + expZ 0 θ) * v (if a then 5 else 3) +
          ((if a then
            [(2, 2), (2, 2), (1, 3), (1, 3),
             (0, 4), (0, 4), (0, 4), (-1, 4), (-2, 4), (-3, 4),
             (-1, 5), (-1, 5), (-2, 5), (-3, 5)]
           else
            [(1, 0), (1, 0), (2, 1), (2, 1), (0, 2), (0, 2), (0, 2), (0, 2),
             (-2, 2), (-2, 2), (-1, 3), (-2, 3), (-2, 3), (-4, 3)]).map
            fun p ↦ expZ p.1 θ * v p.2).sum) / 16,
        ((expZ 0 θ + expZ 1 θ) * y 3 +
          ([(1, 2), (2, 2), (0, 4), (-1, 4), (-1, 5), (-2, 5)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8,
        ((expZ 0 θ + expZ 1 θ) * y 3 +
          ([(1, 2), (2, 2), (0, 4), (-1, 4), (-1, 5), (-2, 5)].map
            fun p ↦ expZ p.1 θ * y p.2).sum) / 8] := by
    change Matrix.mulVec (matD1 θ) z2 = _
    rw [matD1_mulVec]
    refine vec6_apply_eq _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hz2_2, hz2_3, hz1_0, hz1_1, hz1_2, hz1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [mul_expZ_mul_expZ]
      simp only [Int.reduceAdd, expZ_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hz2_2, hz2_3, hz1_0, hz1_1, hz1_2, hz1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_mul_right_comm]
      simp only [Int.reduceAdd, expZ_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hz2_2, hz2_3, hz1_0, hz1_1, hz1_2, hz1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_mul_right_comm]
      simp only [expZ_zero]
      ring
    · exact hrow3
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hz2_4, hz2_5, hz1_2, hz1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hz2_4, hz2_5, hz1_2, hz1_3]
      simp only [← expZ_one θ, ← expZ_neg_one θ]
      ring_nf
      simp only [expZ_pow]
      simp only [expZ_zero]
      ring
  rw [hmul, vecSupNorm_le_iff]
  intro i
  fin_cases i
  · exact norm_eight_div_le (hpair_y 0 2) (hlist6_y _ (by decide))
  · exact norm_eight_div_le (hpair_y 0 2) (hlist6_y _ (by decide))
  · exact norm_eight_div_le (hpair_y 0 3) (hlist6_y _ (by decide))
  · refine norm_sixteen_div_le (hpair_v (-1) _) (hlist14_v _ ?_)
    cases a <;> decide
  · exact norm_eight_div_le (hpair_y 0 3) (hlist6_y _ (by decide))
  · exact norm_eight_div_le (hpair_y 0 3) (hlist6_y _ (by decide))

private lemma vecSupNorm_charVec_zero (θ : ℝ) : vecSupNorm (charVec 0 θ) ≤ 1 := by
  rw [vecSupNorm_le_iff]
  intro i
  rw [charVec_zero]
  have hden : (1 : ℝ) ≤ ‖(2 : ℂ) - expI (-θ)‖ := by
    have := norm_sub_norm_le (2 : ℂ) (expI (-θ))
    rw [Complex.norm_ofNat, norm_expI] at this; linarith
  fin_cases i
  · simp
  · simp
  · change ‖(expI θ + 1) / 2‖ ≤ 1
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (expI θ) 1
    rw [norm_expI, norm_one] at this; linarith
  · change ‖(expI θ + 1) / (2 * (2 - expI (-θ)))‖ ≤ 1
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have hnum : ‖expI θ + 1‖ ≤ 2 := by
      have := norm_add_le (expI θ) 1
      rw [norm_expI, norm_one] at this; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · change ‖(3 * expI θ + 2 - expI (-θ)) / (4 * (2 - expI (-θ)))‖ ≤ 1
    have hpos4 : 0 < ‖(4 : ℂ) * (2 - expI (-θ))‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    rw [norm_div, div_le_iff₀ hpos4, one_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hexp1 : expI θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [expI_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hexp2 : expI (-θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [expI_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hexp1, hexp2, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.im_ofNat]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hc1 := Real.cos_le_one θ
    nlinarith
  · dsimp only
    change ‖(2 * expI (2 * θ) + expI θ + expI (-θ)) / (4 * (2 - expI (-θ)))‖ ≤ 1
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have hnum : ‖2 * expI (2 * θ) + expI θ + expI (-θ)‖ ≤ 4 := by
      have ht1 := norm_add_le (2 * expI (2 * θ) + expI θ) (expI (-θ))
      have ht2 := norm_add_le (2 * expI (2 * θ)) (expI θ)
      simp only [norm_mul, Complex.norm_ofNat, norm_expI] at ht1 ht2
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Vector norm decay
$\|S_t(\vartheta)\|_\infty \le (1 - \vartheta^2 / 128)^{\lfloor N / 2 \rfloor}$
for all $t \in \mathbb{N}$ and $|\vartheta| \le \pi$, where $N = |t|_{\mathtt{01}}$. -/
theorem norm_charVec_le (t : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    vecSupNorm (charVec t θ) ≤ (1 - θ ^ 2 / 128) ^ (blockCount01 t / 2) := by
  have hbase_nn : 0 ≤ 1 - θ ^ 2 / 128 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have := abs_le.mp hθ
    nlinarith
  have hbase_le : 1 - θ ^ 2 / 128 ≤ 1 := by nlinarith [sq_nonneg θ]
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [blockCount01_zero, Nat.zero_div, pow_zero]
      exact vecSupNorm_charVec_zero θ
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨m, rfl⟩
    · have h2s : s + s = 2 * s := by omega
      have hs_lt : s < s + s := by omega
      rw [h2s, blockCount01_two_mul, charVec_two_mul]
      exact (vecSupNorm_matD0_mulVec_le θ _).trans (ih s hs_lt)
    · rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h41 : 2 * (q + q) + 1 = 4 * q + 1 := by omega
        rw [h41]
        have hcnt : blockCount01 (4 * q + 1) = blockCount01 q + 1 :=
          blockCount01_four_mul_add_one q
        have hq_mod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
        obtain ⟨s, r, hr_lt4, hq_eq⟩ : ∃ s r, r < 4 ∧ q = 4 * s + r :=
          ⟨q / 4, q % 4, by omega, by omega⟩
        have hs_lt : s < 2 * (q + q) + 1 := by omega
        have hcnt_s : blockCount01 (4 * q + 1) ≤ blockCount01 s + 2 := by
          rw [hcnt, hq_eq]
          rcases hq_mod with h0 | h1 | h2 | h3
          · have hr0 : r = 0 := by omega
            simp [hr0, show 4 * s = 2 * (2 * s) by omega]
          · have hr1 : r = 1 := by omega
            simp [hr1]
          · have hr2 : r = 2 := by omega
            have h42 : 4 * s + 2 = 2 * (2 * s + 1) := by omega
            rw [hr2, h42, blockCount01_two_mul, blockCount01_two_mul_add_one]
            split_ifs <;> omega
          · have hr3 : r = 3 := by omega
            rw [hr3, blockCount01_four_mul_add_three, blockCount01_two_mul_add_one]
            split_ifs <;> omega
        have hpow_mono : (1 - θ ^ 2 / 128) ^ (blockCount01 s / 2 + 1) ≤
            (1 - θ ^ 2 / 128) ^ (blockCount01 (4 * q + 1) / 2) :=
          pow_le_pow_of_le_one hbase_nn hbase_le (by omega)
        have hstep4 : vecSupNorm (charVec (4 * q + 1) θ) ≤
            (1 - θ ^ 2 / 128) * vecSupNorm (charVec s θ) := by
          rw [hq_eq]
          rcases hq_mod with h0 | h1 | h2 | h3
          · have hr0 : r = 0 := by omega
            have h16 : 4 * (4 * s + r) + 1 = 2 * (2 * (2 * (2 * s))) + 1 := by omega
            rw [h16, charVec_two_mul_add_one, charVec_two_mul, charVec_two_mul, charVec_two_mul]
            simpa using vecSupNorm_D1_D0_D0_Da_mulVec_le hθ false (charVec s θ)
          · have hr1 : r = 1 := by omega
            have h16 : 4 * (4 * s + r) + 1 = 2 * (2 * (2 * (2 * s) + 1)) + 1 := by omega
            rw [h16, charVec_two_mul_add_one, charVec_two_mul, charVec_two_mul_add_one,
              charVec_two_mul]
            simpa using vecSupNorm_D1_D0_D1_Da_mulVec_le hθ false (charVec s θ)
          · have hr2 : r = 2 := by omega
            have h16 : 4 * (4 * s + r) + 1 = 2 * (2 * (2 * (2 * s + 1))) + 1 := by omega
            rw [h16, charVec_two_mul_add_one, charVec_two_mul, charVec_two_mul,
              charVec_two_mul_add_one]
            simpa using vecSupNorm_D1_D0_D0_Da_mulVec_le hθ true (charVec s θ)
          · have hr3 : r = 3 := by omega
            have h16 : 4 * (4 * s + r) + 1 = 2 * (2 * (2 * (2 * s + 1) + 1)) + 1 := by omega
            rw [h16, charVec_two_mul_add_one, charVec_two_mul, charVec_two_mul_add_one,
              charVec_two_mul_add_one]
            simpa using vecSupNorm_D1_D0_D1_Da_mulVec_le hθ true (charVec s θ)
        calc vecSupNorm (charVec (4 * q + 1) θ)
            ≤ (1 - θ ^ 2 / 128) * vecSupNorm (charVec s θ) := hstep4
          _ ≤ (1 - θ ^ 2 / 128) * ((1 - θ ^ 2 / 128) ^ (blockCount01 s / 2)) :=
              mul_le_mul_of_nonneg_left (ih s hs_lt) hbase_nn
          _ = (1 - θ ^ 2 / 128) ^ (blockCount01 s / 2 + 1) := by ring
          _ ≤ (1 - θ ^ 2 / 128) ^ (blockCount01 (4 * q + 1) / 2) := hpow_mono
      · have h43 : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by omega
        have h21_lt : 2 * q + 1 < 2 * (2 * q + 1) + 1 := by omega
        rw [h43, blockCount01_four_mul_add_three]
        have h43' : 4 * q + 3 = 2 * (2 * q + 1) + 1 := by omega
        rw [h43', charVec_two_mul_add_one]
        exact (vecSupNorm_matD1_mulVec_le θ _).trans (ih (2 * q + 1) h21_lt)

/-- Exponential decay of the characteristic function: for all $t \in \mathbb{N}$ and
$|\vartheta| \le \pi$, $|\gamma_t(\vartheta)| \le (1 - \vartheta^2 / 128)^{\lfloor N / 2 \rfloor}$,
where $N = |t|_{\mathtt{01}}$. -/
theorem norm_charFun_le (t : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖charFun t θ‖ ≤ (1 - θ ^ 2 / 128) ^ (blockCount01 t / 2) := by
  have hγ : charFun t θ = charVec t θ 0 := by
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have h2s : s + s = 2 * s := by omega
      rw [h2s]
      have hrow0 := congr_fun (charVec_two_mul s θ) 0
      rw [matD0_mulVec] at hrow0
      simp only [charVec_zero_apply, charVec_one_apply, Fin.isValue, Matrix.cons_val_zero] at hrow0
      rw [charVec_zero_apply, charFun_eq, ← hrow0]
    · have hrow0 := congr_fun (charVec_two_mul_add_one s θ) 0
      rw [matD1_mulVec] at hrow0
      simp only [charVec_zero_apply, charVec_two_apply, charVec_three_apply, Fin.isValue,
        Matrix.cons_val_zero] at hrow0
      rw [charVec_zero_apply, charFun_eq, ← hrow0]
  rw [hγ]
  exact (norm_apply_le_vecSupNorm (charVec t θ) 0).trans (norm_charVec_le t hθ)

end Papers.arxiv_2309_00142
