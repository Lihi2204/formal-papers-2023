module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04674.NablaLaplace

/-!
# Discrete Convolution Commutativity and Integration by Parts for Tempered Operators

This module formalizes the discrete convolution commutativity with exponentially tempered
Grünwald--Letnikov operators and the discrete convolution integration-by-parts (summation-by-parts)
formulas for exponentially tempered integer-order, Riemann--Liouville, and Caputo differences from
Section 3.3 of Yiheng Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic properties of
nabla tempered fractional calculus"* (`arXiv:2302.04674v1`, lines 1382--1499 of `TEquation.tex`).

## Main declarations

* `Papers.arxiv_2302_04674.nablaConv_comm`, `Papers.arxiv_2302_04674.nablaConv_assoc`,
  `Papers.arxiv_2302_04674.raySum_expGrunwaldNabla_comm`,
  `Papers.arxiv_2302_04674.nablaConv_expGrunwaldNabla`,
  `Papers.arxiv_2302_04674.nablaLaplace_nablaConv_expGrunwaldNabla`: commutativity and
  associativity of `nablaConv` and commutation with `expGrunwaldNabla` in both time and frequency
  domains.
* `Papers.arxiv_2302_04674.temperedRLNabla_eq_temperedGrunwaldNabla_of_mem_Ioo_neg_one_zero`,
  `Papers.arxiv_2302_04674.raySum_expNablaDiff_conv`,
  `Papers.arxiv_2302_04674.nablaConv_expNablaDiff`,
  `Papers.arxiv_2302_04674.raySum_expRLNabla_conv_expCaputoNabla`,
  `Papers.arxiv_2302_04674.nablaConv_expRLNabla_eq_expCaputoNabla`,
  `Papers.arxiv_2302_04674.raySum_iter_backwardDiff_conv`,
  `Papers.arxiv_2302_04674.raySum_nablaRLDiff_conv_nablaCaputoDiff`: discrete convolution
  integration-by-parts identities for exponentially tempered and untempered operators.
* `Papers.arxiv_2302_04674.errata_theorem3_17_eq3_107_missing_inv_one_sub_lam_counterexample`,
  `Papers.arxiv_2302_04674.errata_theorem3_17_eq3_108_missing_inv_one_sub_lam_counterexample`:
  counterexamples witnessing the omitted `(1 - \lambda)^{-1}` boundary prefactor when
  `\lambda \neq 0`.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Theorem3.16}`, `\label{Eq3.103}`--`\label{Eq3.106}` (lines 1382--1413):
    `nablaConv_comm`, `nablaConv_assoc`, `raySum_expGrunwaldNabla_comm`,
    `nablaConv_expGrunwaldNabla`, `nablaLaplace_nablaConv_expGrunwaldNabla`.
  - `\label{Theorem3.17}`, `\label{Eq3.107}`--`\label{Eq3.113}` (lines 1415--1497):
    `temperedRLNabla_eq_temperedGrunwaldNabla_of_mem_Ioo_neg_one_zero`,
    `raySum_expNablaDiff_conv`, `nablaConv_expNablaDiff`,
    `raySum_expRLNabla_conv_expCaputoNabla`, `nablaConv_expRLNabla_eq_expCaputoNabla`,
    `raySum_iter_backwardDiff_conv`, `raySum_nablaRLDiff_conv_nablaCaputoDiff`.

## Formalization Notes

* `\label{Theorem3.17}`, `\label{Eq3.107}`--`\label{Eq3.113}` (`TEquation.tex`, lines 1421--1494):
  in `\label{Eq3.109}` and `\label{Eq3.110}`, invoking `\label{Theorem3.15}`
  omits the factor `\frac{1}{1 - \lambda}` multiplying the initial-value sum, propagating the
  missing `(1 - \lambda)^{-1}` prefactor onto the boundary terms in `\label{Eq3.107}`, and
  `\label{Eq3.113}` whenever `\lambda \neq 0`. See
  `errata_theorem3_17_eq3_107_missing_inv_one_sub_lam_counterexample` and
  `errata_theorem3_17_eq3_108_missing_inv_one_sub_lam_counterexample`.
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial Filter

/-! ### Discrete convolution commutativity with exponentially tempered Grünwald--Letnikov -/

private lemma nablaConv_add_one_add_natCast_eq_antidiagonal (a : ℝ) (f g : ℝ → ℝ) (m : ℕ) :
    nablaConv a f g (a + 1 + (m : ℝ)) =
      ∑ ij ∈ Finset.antidiagonal m,
        f (a + 1 + (ij.1 : ℝ)) * g (a + 1 + (ij.2 : ℝ)) := by
  rw [nablaConv_def, raySum_add_natCast, ← Finset.sum_flip,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have harg : a + 1 + (m : ℝ) + a + 1 - (a + 1 + ((m - i : ℕ) : ℝ)) = a + 1 + (i : ℝ) := by
    rw [Nat.cast_sub hi']; ring
  rw [harg]

private lemma nablaConv_congr {a k : ℝ} (hk : k ∈ discreteRay (a + 1)) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : ∀ j ∈ discreteRay (a + 1), f₁ j = f₂ j)
    (hg : ∀ j ∈ discreteRay (a + 1), g₁ j = g₂ j) :
    nablaConv a f₁ g₁ k = nablaConv a f₂ g₂ k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [nablaConv_add_one_add_natCast_eq_antidiagonal,
    nablaConv_add_one_add_natCast_eq_antidiagonal]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [hf _ ⟨ij.1, rfl⟩, hg _ ⟨ij.2, rfl⟩]

/-- Commutativity of discrete nabla convolution `nablaConv` on `discreteRay (a + 1)`. -/
theorem nablaConv_comm {a k : ℝ} (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    nablaConv a x y k = nablaConv a y x k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [nablaConv_add_one_add_natCast_eq_antidiagonal,
    nablaConv_add_one_add_natCast_eq_antidiagonal, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  dsimp only [Prod.swap]
  ring

/-- Associativity of discrete nabla convolution `nablaConv` on `discreteRay (a + 1)`. -/
theorem nablaConv_assoc {a k : ℝ} (hk : k ∈ discreteRay (a + 1)) (x y z : ℝ → ℝ) :
    nablaConv a (nablaConv a x y) z k = nablaConv a x (nablaConv a y z) k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [nablaConv_add_one_add_natCast_eq_antidiagonal,
    nablaConv_add_one_add_natCast_eq_antidiagonal]
  simp_rw [nablaConv_add_one_add_natCast_eq_antidiagonal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨(p.2.1, m - p.2.1), (p.2.2, p.1.2)⟩)
    (fun q ↦ ⟨(q.1.1 + q.2.1, q.2.2), (q.1.1, q.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 : a1 + a2 = m := Finset.mem_antidiagonal.mp hp1
    have h2 : b1 + b2 = a1 := Finset.mem_antidiagonal.mp hp2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega),
      Finset.mem_antidiagonal.mpr (by dsimp; omega)⟩
  · rintro ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    have h1 : c1 + c2 = m := Finset.mem_antidiagonal.mp hq1
    have h2 : d1 + d2 = c2 := Finset.mem_antidiagonal.mp hq2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega),
      Finset.mem_antidiagonal.mpr (by dsimp)⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 : a1 + a2 = m := Finset.mem_antidiagonal.mp hp1
    have h2 : b1 + b2 = a1 := Finset.mem_antidiagonal.mp hp2
    rw [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, Prod.mk.injEq]
    dsimp; omega
  · rintro ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    have h1 : c1 + c2 = m := Finset.mem_antidiagonal.mp hq1
    have h2 : d1 + d2 = c2 := Finset.mem_antidiagonal.mp hq2
    rw [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, Prod.mk.injEq]
    dsimp; omega
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; dsimp; ring

private lemma expGrunwaldNabla_eq_nablaConv_impulse {a α lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (z : ℝ → ℝ) :
    expGrunwaldNabla a α lam z k =
      nablaConv a
        (expGrunwaldNabla a α lam (fun r ↦ if r = a + 1 then (1 : ℝ) else 0))
        z k := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [expGrunwaldNabla_def, temperedGrunwaldNabla_def, grunwaldNabla_add_one_add_natCast,
    nablaConv_add_one_add_natCast_eq_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hw_m : expWeight a lam (a + 1 + (m : ℝ)) = (1 - lam) ^ (m + 1) := by
    rw [show a + 1 + (m : ℝ) = a + (((m + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring,
      expWeight_add_intCast, zpow_natCast]
  have hw_mi : expWeight a lam (a + 1 + (m : ℝ) - (i : ℝ)) = (1 - lam) ^ (m - i + 1) := by
    have hidx : a + 1 + (m : ℝ) - (i : ℝ) = a + (((m - i + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast; rw [Nat.cast_sub hi']; ring
    rw [hidx, expWeight_add_intCast, zpow_natCast]
  have hw_i : expWeight a lam (a + 1 + (i : ℝ)) = (1 - lam) ^ (i + 1) := by
    rw [show a + 1 + (i : ℝ) = a + (((i + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring,
      expWeight_add_intCast, zpow_natCast]
  have hw_1 : expWeight a lam (a + 1) = 1 - lam := by
    rw [show a + 1 = a + ((1 : ℤ) : ℝ) by push_cast; ring, expWeight_add_intCast, zpow_one]
  have hdelta :
      (fun r ↦ expWeight a lam r * (if r = a + 1 then (1 : ℝ) else 0)) =
        fun r ↦ (1 - lam) * (if r = a + 1 then (1 : ℝ) else 0) := by
    ext r; split_ifs with hr <;> simp [hr, hw_1]
  have harg : a + 1 + ((m - i : ℕ) : ℝ) = a + 1 + (m : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub hi']; ring
  rw [expGrunwaldNabla_def, temperedGrunwaldNabla_def, hdelta, grunwaldNabla_const_mul,
    grunwaldNabla_delta_succ, ← neg_one_pow_mul_choose_eq_multichoose, hw_m, hw_mi, hw_i, harg]
  have hpow : (1 - lam) ^ (m + 1) = (1 - lam) ^ i * (1 - lam) ^ (m - i + 1) := by
    rw [← pow_add, show i + (m - i + 1) = m + 1 by omega]
  rw [hpow, pow_succ (1 - lam) i]
  field_simp [h1lam, pow_ne_zero i h1lam, pow_ne_zero (m - i + 1) h1lam]

/-- Commutation of `expGrunwaldNabla` across discrete convolution (`nablaConv` form), valid for
every real order `α : ℝ` (covering `α ∉ posInts` as well as `α = 0`, `α > 0`, and `α < 0`). -/
theorem nablaConv_expGrunwaldNabla {a α lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    nablaConv a x (expGrunwaldNabla a α lam y) k =
      nablaConv a (expGrunwaldNabla a α lam x) y k := by
  let K : ℝ → ℝ := expGrunwaldNabla a α lam (fun r ↦ if r = a + 1 then (1 : ℝ) else 0)
  have h1 : nablaConv a x (expGrunwaldNabla a α lam y) k =
      nablaConv a x (nablaConv a K y) k :=
    nablaConv_congr hk (fun _ _ ↦ rfl) fun j hj ↦ expGrunwaldNabla_eq_nablaConv_impulse hlam hj y
  have h2 : nablaConv a (expGrunwaldNabla a α lam x) y k =
      nablaConv a (nablaConv a K x) y k :=
    nablaConv_congr hk (fun j hj ↦ expGrunwaldNabla_eq_nablaConv_impulse hlam hj x) fun _ _ ↦ rfl
  have h3 : nablaConv a (nablaConv a x K) y k = nablaConv a (nablaConv a K x) y k :=
    nablaConv_congr hk (fun j hj ↦ nablaConv_comm hj x K) fun _ _ ↦ rfl
  rw [h1, ← nablaConv_assoc hk, h3, h2]

/-- Commutation of `expGrunwaldNabla` across discrete convolution (`raySum` form), valid for every
real order `α : ℝ` and `lam ≠ 1` on `discreteRay (a + 1)`. -/
theorem raySum_expGrunwaldNabla_comm {a α lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    raySum (a + 1) k (fun j ↦ x (k + a + 1 - j) * expGrunwaldNabla a α lam y j) =
      raySum (a + 1) k (fun j ↦ expGrunwaldNabla a α lam x j * y (k + a + 1 - j)) := by
  have h := nablaConv_expGrunwaldNabla (α := α) hlam hk x y
  rw [nablaConv_comm hk (expGrunwaldNabla a α lam x) y] at h
  rw [nablaConv_def, nablaConv_def] at h
  rw [h]
  exact raySum_congr fun _ _ _ ↦ mul_comm _ _

/-- Frequency-domain commutation identity for `nablaConv` and `expGrunwaldNabla`: when `x` and `y`
have convergent nabla Laplace transforms on `‖z - 1‖ < r` (`0 < r`) and `lam ≠ 1`, both
`nablaConv a x (expGrunwaldNabla a α lam y)` and `nablaConv a (expGrunwaldNabla a α lam x) y`
converge on `‖s - 1‖ < min r |1 - lam|` with transform
`((s - lam) / (1 - lam)) ^ α * nablaLaplace a x s * nablaLaplace a y s`. -/
theorem nablaLaplace_nablaConv_expGrunwaldNabla {a α lam r : ℝ} (hr : 0 < r) {x y : ℝ → ℝ}
    (hx : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z)
    (hy : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a y z)
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < min r |1 - lam|) :
    nablaLaplaceSummable a (nablaConv a x (expGrunwaldNabla a α lam y)) s ∧
      nablaLaplaceSummable a (nablaConv a (expGrunwaldNabla a α lam x) y) s ∧
      nablaLaplace a (nablaConv a x (expGrunwaldNabla a α lam y)) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) *
          nablaLaplace a x s * nablaLaplace a y s ∧
      nablaLaplace a (nablaConv a (expGrunwaldNabla a α lam x) y) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) *
          nablaLaplace a x s * nablaLaplace a y s := by
  let r' : ℝ := min r |1 - lam|
  have hr' : 0 < r' := lt_min hr (abs_pos.mpr (sub_ne_zero.mpr hlam.symm))
  have hx' : ∀ z : ℂ, ‖z - 1‖ < r' → nablaLaplaceSummable a x z :=
    fun z hz ↦ hx z (lt_min_iff.mp hz).1
  have hy' : ∀ z : ℂ, ‖z - 1‖ < r' → nablaLaplaceSummable a y z :=
    fun z hz ↦ hy z (lt_min_iff.mp hz).1
  have hGx : ∀ z : ℂ, ‖z - 1‖ < r' → nablaLaplaceSummable a (expGrunwaldNabla a α lam x) z :=
    fun z hz ↦ (nablaLaplace_expGrunwaldNabla hr hx hlam hz).1
  have hGy : ∀ z : ℂ, ‖z - 1‖ < r' → nablaLaplaceSummable a (expGrunwaldNabla a α lam y) z :=
    fun z hz ↦ (nablaLaplace_expGrunwaldNabla hr hy hlam hz).1
  obtain ⟨hsum1, heq1⟩ := nablaLaplace_nablaConv hr' hx' hGy hs
  obtain ⟨hsum2, heq2⟩ := nablaLaplace_nablaConv hr' hGx hy' hs
  rw [(nablaLaplace_expGrunwaldNabla hr hy hlam hs).2] at heq1
  rw [(nablaLaplace_expGrunwaldNabla hr hx hlam hs).2] at heq2
  exact ⟨hsum1, hsum2, by rw [heq1]; ring, heq2⟩

/-! ### Discrete convolution integration-by-parts formulas -/

/-- For negative fractional orders `β ∈ (-1, 0)`, `temperedRLNabla a β w y` agrees with
`temperedGrunwaldNabla a β w y` on `discreteRay (a + 1)` (since `Nat.floor β = 0` gives a
first-order backward difference of a fractional sum of order `1 - β > 1`). -/
theorem temperedRLNabla_eq_temperedGrunwaldNabla_of_mem_Ioo_neg_one_zero {a β k : ℝ}
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 0) (hk : k ∈ discreteRay (a + 1)) (w y : ℝ → ℝ) :
    temperedRLNabla a β w y k = temperedGrunwaldNabla a β w y k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hk1_grid : k - 1 ∈ discreteGrid a := by simpa using sub_natCast_mem_discreteGrid hk_grid 1
  have hfl : Nat.floor β = 0 := Nat.floor_of_nonpos hβ.2.le
  have hgam : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ.2])).ne'
  rw [temperedRLNabla_def, temperedGrunwaldNabla_def, nablaRLDiff_def]
  dsimp only
  rw [hfl, zero_add, Nat.cast_one, Function.iterate_one, backwardDiff_apply,
    ← grunwaldNabla_neg_eq_nablaFracSum hgam hk_grid,
    ← grunwaldNabla_neg_eq_nablaFracSum hgam hk1_grid,
    ← backwardDiff_apply 1 (grunwaldNabla a (-(1 - β)) (fun m ↦ w m * y m)) k,
    ← Function.iterate_one (backwardDiff (1 : ℝ)),
    iter_backwardDiff_grunwaldNabla 1 _ hk_grid]
  congr 2; push_cast; ring

private lemma expNablaDiff_one_of_mem_discreteGrid {a lam j : ℝ} (hlam : lam ≠ 1)
    (hj : j ∈ discreteGrid a) (z : ℝ → ℝ) :
    expNablaDiff a 1 lam z j = z j - (1 - lam)⁻¹ * z (j - 1) := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rcases mem_discreteGrid_iff.mp hj with ⟨r, rfl⟩
  have hw_r : expWeight a lam (a + (r : ℝ)) = (1 - lam) ^ r := expWeight_add_intCast a lam r
  have hw_pred : expWeight a lam (a + (r : ℝ) - 1) = (1 - lam) ^ r * (1 - lam)⁻¹ := by
    rw [show a + (r : ℝ) - 1 = a + (((r - 1 : ℤ) : ℝ)) by push_cast; ring,
      expWeight_add_intCast, zpow_sub_one₀ h1lam]
  rw [expNablaDiff_def, temperedNablaDiff_def, Function.iterate_one, backwardDiff_apply,
    hw_r, hw_pred]
  have hr_ne : (1 - lam) ^ r ≠ 0 := zpow_ne_zero r h1lam
  field_simp [hr_ne]

private lemma expNablaDiff_add_of_mem_discreteGrid {a lam j : ℝ} (p q : ℕ) (hlam : lam ≠ 1)
    (hj : j ∈ discreteGrid a) (z : ℝ → ℝ) :
    expNablaDiff a (p + q) lam z j =
      expNablaDiff a p lam (expNablaDiff a q lam z) j := by
  rw [expNablaDiff_def, expNablaDiff_def, temperedNablaDiff_def, temperedNablaDiff_def]
  congr 1
  rw [Function.iterate_add_apply, backwardDiff_iter_eq_sum_range_ring,
    backwardDiff_iter_eq_sum_range_ring]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_grid : j - (i : ℝ) * 1 ∈ discreteGrid a := by
    simpa using sub_natCast_mem_discreteGrid hj i
  rw [expNablaDiff_def, temperedNablaDiff_def,
    mul_inv_cancel_left₀ (expWeight_ne_zero_of_mem_discreteGrid hlam hi_grid)]

private lemma nablaConv_expNablaDiff_one {a lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    nablaConv a x (expNablaDiff a 1 lam y) k =
      nablaConv a (expNablaDiff a 1 lam x) y k +
        (1 - lam)⁻¹ * (x a * y k - x k * y a) := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [nablaConv_def, nablaConv_def, raySum_add_natCast, raySum_add_natCast]
  have hlhs :
      (∑ r ∈ Finset.range (m + 1),
        x (a + 1 + (m : ℝ) + a + 1 - (a + 1 + (r : ℝ))) *
          expNablaDiff a 1 lam y (a + 1 + (r : ℝ))) =
        (∑ r ∈ Finset.range (m + 1),
          x (a + 1 + (m : ℝ) - (r : ℝ)) * y (a + 1 + (r : ℝ))) -
        (1 - lam)⁻¹ * ∑ r ∈ Finset.range (m + 1),
          x (a + 1 + (m : ℝ) - (r : ℝ)) * y (a + (r : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_grid : a + 1 + (r : ℝ) ∈ discreteGrid a :=
      discreteRay_succ_subset_discreteGrid a ⟨r, rfl⟩
    rw [expNablaDiff_one_of_mem_discreteGrid hlam hr_grid,
      show a + 1 + (m : ℝ) + a + 1 - (a + 1 + (r : ℝ)) = a + 1 + (m : ℝ) - (r : ℝ) by ring,
      show a + 1 + (r : ℝ) - 1 = a + (r : ℝ) by ring]
    ring
  have hrhs :
      (∑ s ∈ Finset.range (m + 1),
        expNablaDiff a 1 lam x (a + 1 + (m : ℝ) + a + 1 - (a + 1 + (s : ℝ))) *
          y (a + 1 + (s : ℝ))) =
        (∑ s ∈ Finset.range (m + 1),
          x (a + 1 + (m : ℝ) - (s : ℝ)) * y (a + 1 + (s : ℝ))) -
        (1 - lam)⁻¹ * ∑ s ∈ Finset.range (m + 1),
          x (a + (m : ℝ) - (s : ℝ)) * y (a + 1 + (s : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have harg : a + 1 + (m : ℝ) + a + 1 - (a + 1 + (s : ℝ)) =
        a + 1 + ((m - s : ℕ) : ℝ) := by rw [Nat.cast_sub hs']; ring
    have hs_grid : a + 1 + ((m - s : ℕ) : ℝ) ∈ discreteGrid a :=
      discreteRay_succ_subset_discreteGrid a ⟨m - s, rfl⟩
    rw [harg, expNablaDiff_one_of_mem_discreteGrid hlam hs_grid, Nat.cast_sub hs']
    have h1 : a + 1 + ((m : ℝ) - (s : ℝ)) = a + 1 + (m : ℝ) - (s : ℝ) := by ring
    have h2 : a + 1 + (m : ℝ) - (s : ℝ) - 1 = a + (m : ℝ) - (s : ℝ) := by ring
    rw [h1, h2]; ring
  have htel :
      (∑ s ∈ Finset.range (m + 1), x (a + (m : ℝ) - (s : ℝ)) * y (a + 1 + (s : ℝ))) -
        (∑ r ∈ Finset.range (m + 1), x (a + 1 + (m : ℝ) - (r : ℝ)) * y (a + (r : ℝ))) =
        x a * y (a + 1 + (m : ℝ)) - x (a + 1 + (m : ℝ)) * y a := by
    rw [Finset.sum_range_succ (fun s ↦ x (a + (m : ℝ) - (s : ℝ)) * y (a + 1 + (s : ℝ))) m,
      Finset.sum_range_succ' (fun r ↦ x (a + 1 + (m : ℝ) - (r : ℝ)) * y (a + (r : ℝ))) m]
    have hmid :
        (∑ s ∈ Finset.range m, x (a + (m : ℝ) - (s : ℝ)) * y (a + 1 + (s : ℝ))) =
          ∑ s ∈ Finset.range m,
            x (a + 1 + (m : ℝ) - ((s + 1 : ℕ) : ℝ)) * y (a + ((s + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have harg1 : a + (m : ℝ) - (s : ℝ) = a + 1 + (m : ℝ) - ((s + 1 : ℕ) : ℝ) := by
        push_cast; ring
      have harg2 : a + 1 + (s : ℝ) = a + ((s + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [harg1, harg2]
    rw [hmid, show a + (m : ℝ) - (m : ℝ) = a by ring]
    simp only [Nat.cast_zero, sub_zero, add_zero]
    ring
  rw [hlhs, hrhs, ← htel]
  ring

/-- Discrete convolution integration-by-parts formula for `expNablaDiff` (`nablaConv` form),
carrying the boundary prefactor `(1 - lam)⁻¹`. -/
theorem nablaConv_expNablaDiff (n : ℕ) {a lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    nablaConv a x (expNablaDiff a n lam y) k =
      nablaConv a (expNablaDiff a n lam x) y k +
        (1 - lam)⁻¹ *
          ∑ i ∈ Finset.range n,
            (expNablaDiff a i lam x a * expNablaDiff a (n - i - 1) lam y k -
              expNablaDiff a i lam x k * expNablaDiff a (n - i - 1) lam y a) := by
  induction n generalizing x y with
  | zero =>
    have hc : nablaConv a x (expNablaDiff a 0 lam y) k =
        nablaConv a (expNablaDiff a 0 lam x) y k := by
      refine nablaConv_congr hk (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · symm; rw [expNablaDiff_def]
        exact temperedNablaDiff_zero
          (expWeight_ne_zero_of_mem_discreteGrid hlam (discreteRay_succ_subset_discreteGrid a hj)) x
      · rw [expNablaDiff_def]
        exact temperedNablaDiff_zero
          (expWeight_ne_zero_of_mem_discreteGrid hlam (discreteRay_succ_subset_discreteGrid a hj)) y
    simp [hc]
  | succ n ih =>
    have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
    have ha_grid : a ∈ discreteGrid a := self_mem_discreteGrid a
    have hc1 : nablaConv a x (expNablaDiff a (n + 1) lam y) k =
        nablaConv a x (expNablaDiff a n lam (expNablaDiff a 1 lam y)) k :=
      nablaConv_congr hk (fun _ _ ↦ rfl) fun j hj ↦
        expNablaDiff_add_of_mem_discreteGrid n 1 hlam
          (discreteRay_succ_subset_discreteGrid a hj) y
    have hc2 : nablaConv a (expNablaDiff a 1 lam (expNablaDiff a n lam x)) y k =
        nablaConv a (expNablaDiff a (n + 1) lam x) y k :=
      nablaConv_congr hk (fun j hj ↦ (expNablaDiff_add_of_mem_discreteGrid 1 n hlam
        (discreteRay_succ_subset_discreteGrid a hj) x).symm.trans
        (by rw [Nat.add_comm])) fun _ _ ↦ rfl
    rw [hc1, ih x (expNablaDiff a 1 lam y), nablaConv_expNablaDiff_one hlam hk, hc2,
      Finset.sum_range_succ]
    have hsum_eq :
        (∑ i ∈ Finset.range n,
          (expNablaDiff a i lam x a *
              expNablaDiff a (n - i - 1) lam (expNablaDiff a 1 lam y) k -
            expNablaDiff a i lam x k *
              expNablaDiff a (n - i - 1) lam (expNablaDiff a 1 lam y) a)) =
          ∑ i ∈ Finset.range n,
            (expNablaDiff a i lam x a * expNablaDiff a (n + 1 - i - 1) lam y k -
              expNablaDiff a i lam x k * expNablaDiff a (n + 1 - i - 1) lam y a) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hidx : n - i - 1 + 1 = n + 1 - i - 1 := by omega
      rw [← expNablaDiff_add_of_mem_discreteGrid (n - i - 1) 1 hlam hk_grid y,
        ← expNablaDiff_add_of_mem_discreteGrid (n - i - 1) 1 hlam ha_grid y, hidx]
    have hy0_k : expNablaDiff a (n + 1 - n - 1) lam y k = y k := by
      rw [show n + 1 - n - 1 = 0 by omega, expNablaDiff_def]
      exact temperedNablaDiff_zero (expWeight_ne_zero_of_mem_discreteGrid hlam hk_grid) y
    have hy0_a : expNablaDiff a (n + 1 - n - 1) lam y a = y a := by
      rw [show n + 1 - n - 1 = 0 by omega, expNablaDiff_def]
      exact temperedNablaDiff_zero (expWeight_ne_zero_of_mem_discreteGrid hlam ha_grid) y
    rw [hsum_eq, hy0_k, hy0_a]
    ring

/-- Discrete convolution integration-by-parts formula for `expNablaDiff` (`raySum` form), carrying
the boundary prefactor `(1 - lam)⁻¹`. -/
theorem raySum_expNablaDiff_conv (n : ℕ) {a lam k : ℝ} (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    raySum (a + 1) k (fun j ↦ x (k + a + 1 - j) * expNablaDiff a n lam y j) =
      raySum (a + 1) k (fun j ↦ expNablaDiff a n lam x j * y (k + a + 1 - j)) +
        (1 - lam)⁻¹ *
          ∑ i ∈ Finset.range n,
            (expNablaDiff a i lam x a * expNablaDiff a (n - i - 1) lam y k -
              expNablaDiff a i lam x k * expNablaDiff a (n - i - 1) lam y a) := by
  have h := nablaConv_expNablaDiff n hlam hk x y
  rw [nablaConv_comm hk (expNablaDiff a n lam x) y] at h
  rw [nablaConv_def, nablaConv_def] at h
  rw [h]
  congr 1
  exact raySum_congr fun _ _ _ ↦ mul_comm _ _

/-- Discrete convolution integration-by-parts formula relating `expRLNabla` and `expCaputoNabla`
(`nablaConv` form) on `α ∈ (n - 1, n)` (`1 ≤ n`), carrying the boundary prefactor `(1 - lam)⁻¹`. -/
theorem nablaConv_expRLNabla_eq_expCaputoNabla {n : ℕ} (hn : 1 ≤ n) {a α lam k : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    nablaConv a x (expRLNabla a α lam y) k =
      nablaConv a (expCaputoNabla a α lam x) y k +
        (1 - lam)⁻¹ *
          ∑ i ∈ Finset.range n,
            (expNablaDiff a i lam x a * expRLNabla a (α - (i : ℝ) - 1) lam y k -
              expNablaDiff a i lam x k * expRLNabla a (α - (i : ℝ) - 1) lam y a) := by
  have hw_ray : ∀ m ∈ discreteRay (a + 1), expWeight a lam m ≠ 0 :=
    fun m hm ↦ expWeight_ne_zero_of_mem_discreteGrid hlam
      (discreteRay_succ_subset_discreteGrid a hm)
  have heg_y : expGrunwaldNabla a (α - (n : ℝ)) lam y =
      temperedGrunwaldNabla a (α - (n : ℝ)) (expWeight a lam) y :=
    funext (expGrunwaldNabla_def a (α - (n : ℝ)) lam y)
  have hed_x : expNablaDiff a n lam x = temperedNablaDiff n (expWeight a lam) x :=
    funext (expNablaDiff_def a n lam x)
  have hrl_congr : nablaConv a x (expRLNabla a α lam y) k =
      nablaConv a x (expNablaDiff a n lam (expGrunwaldNabla a (α - (n : ℝ)) lam y)) k := by
    refine nablaConv_congr hk (fun _ _ ↦ rfl) fun j hj ↦ ?_
    rw [expRLNabla_def, expNablaDiff_def, heg_y]
    exact temperedRLNabla_eq_temperedNablaDiff_temperedGrunwaldNabla hn hα hw_ray hj y
  have hcap_congr :
      nablaConv a (expNablaDiff a n lam x) (expGrunwaldNabla a (α - (n : ℝ)) lam y) k =
        nablaConv a (expCaputoNabla a α lam x) y k := by
    rw [nablaConv_expGrunwaldNabla hlam hk]
    refine nablaConv_congr hk (fun j hj ↦ ?_) fun _ _ ↦ rfl
    symm
    rw [expCaputoNabla_def, expGrunwaldNabla_def, hed_x]
    exact temperedCaputoNabla_eq_temperedGrunwaldNabla_temperedNablaDiff hn hα hw_ray hj x
  rw [hrl_congr, nablaConv_expNablaDiff n hlam hk, hcap_congr]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hvan_a1 : expNablaDiff a (n - i - 1) lam (expGrunwaldNabla a (α - (n : ℝ)) lam y) a = 0 := by
    rw [expNablaDiff_def, temperedNablaDiff_def, backwardDiff_iter_eq_sum_range_ring]
    simp only [expWeight_self, inv_one, one_mul]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hle : a - (r : ℝ) * 1 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [expGrunwaldNabla_def, temperedGrunwaldNabla_def, grunwaldNabla_of_le hle]
    ring
  have hvan_a2 : expRLNabla a (α - (i : ℝ) - 1) lam y a = 0 := expRLNabla_at_base_eq_zero _ _ _ _
  have hmatch_k :
      expNablaDiff a (n - i - 1) lam (expGrunwaldNabla a (α - (n : ℝ)) lam y) k =
        expRLNabla a (α - (i : ℝ) - 1) lam y k := by
    by_cases him : i + 1 < n
    · have hm : 1 ≤ n - i - 1 := by omega
      have hcast : ((n - i - 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) - 1 := by
        rw [show n - i - 1 = n - (i + 1) by omega, Nat.cast_sub him.le]; push_cast; ring
      have hβ_mem : α - (i : ℝ) - 1 ∈
          Set.Ioo (((n - i - 1 : ℕ) : ℝ) - 1) ((n - i - 1 : ℕ) : ℝ) := by
        rw [Set.mem_Ioo, hcast]; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hsub : α - (i : ℝ) - 1 - ((n - i - 1 : ℕ) : ℝ) = α - (n : ℝ) := by rw [hcast]; ring
      symm
      rw [expRLNabla_def, expNablaDiff_def, heg_y, ← hsub]
      exact temperedRLNabla_eq_temperedNablaDiff_temperedGrunwaldNabla hm hβ_mem hw_ray hk y
    · have hi_eq : i = n - 1 := by omega
      subst hi_eq
      have h0 : n - (n - 1) - 1 = 0 := by omega
      have hβ_eq : α - ((n - 1 : ℕ) : ℝ) - 1 = α - (n : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      have hβ_neg : α - (n : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 :=
        ⟨by linarith [hα.1], by linarith [hα.2]⟩
      rw [h0, hβ_eq, expNablaDiff_def, temperedNablaDiff_zero (hw_ray k hk), expRLNabla_def,
        temperedRLNabla_eq_temperedGrunwaldNabla_of_mem_Ioo_neg_one_zero hβ_neg hk,
        expGrunwaldNabla_def]
  rw [hvan_a1, hvan_a2, hmatch_k]

/-- Discrete convolution integration-by-parts formula relating `expRLNabla` and `expCaputoNabla`
(`raySum` form) on `α ∈ (n - 1, n)` (`1 ≤ n`), carrying the boundary prefactor `(1 - lam)⁻¹`. -/
theorem raySum_expRLNabla_conv_expCaputoNabla {n : ℕ} (hn : 1 ≤ n) {a α lam k : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hlam : lam ≠ 1)
    (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    raySum (a + 1) k (fun j ↦ x (k + a + 1 - j) * expRLNabla a α lam y j) =
      raySum (a + 1) k (fun j ↦ expCaputoNabla a α lam x j * y (k + a + 1 - j)) +
        (1 - lam)⁻¹ *
          ∑ i ∈ Finset.range n,
            (expNablaDiff a i lam x a * expRLNabla a (α - (i : ℝ) - 1) lam y k -
              expNablaDiff a i lam x k * expRLNabla a (α - (i : ℝ) - 1) lam y a) := by
  have h := nablaConv_expRLNabla_eq_expCaputoNabla hn hα hlam hk x y
  rw [nablaConv_comm hk (expCaputoNabla a α lam x) y] at h
  rw [nablaConv_def, nablaConv_def] at h
  rw [h]
  congr 1
  exact raySum_congr fun _ _ _ ↦ mul_comm _ _

private lemma expWeight_zero_eq_one (a k : ℝ) : expWeight a 0 k = 1 := by
  simp [expWeight_def]

private lemma expNablaDiff_zero_lam (a : ℝ) (m : ℕ) (z : ℝ → ℝ) (t : ℝ) :
    expNablaDiff a m 0 z t = (backwardDiff (1 : ℝ))^[m] z t := by
  have hw : expWeight a 0 = fun _ ↦ (1 : ℝ) := funext (expWeight_zero_eq_one a)
  simp [expNablaDiff_def, temperedNablaDiff_def, hw]

private lemma expRLNabla_zero_lam (a β : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    expRLNabla a β 0 z t = nablaRLDiff a β z t := by
  have hw : expWeight a 0 = fun _ ↦ (1 : ℝ) := funext (expWeight_zero_eq_one a)
  simp [expRLNabla_def, temperedRLNabla_def, hw]

private lemma expCaputoNabla_zero_lam (a β : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    expCaputoNabla a β 0 z t = nablaCaputoDiff a β z t := by
  have hw : expWeight a 0 = fun _ ↦ (1 : ℝ) := funext (expWeight_zero_eq_one a)
  simp [expCaputoNabla_def, temperedCaputoNabla_def, hw]

/-- Untempered (`lam = 0`) discrete convolution integration-by-parts formula for iterated backward
differences on `discreteRay (a + 1)`. -/
theorem raySum_iter_backwardDiff_conv (n : ℕ) {a k : ℝ} (hk : k ∈ discreteRay (a + 1))
    (x y : ℝ → ℝ) :
    raySum (a + 1) k (fun j ↦ x (k + a + 1 - j) * (backwardDiff (1 : ℝ))^[n] y j) =
      raySum (a + 1) k (fun j ↦ (backwardDiff (1 : ℝ))^[n] x j * y (k + a + 1 - j)) +
        ∑ i ∈ Finset.range n,
          ((backwardDiff (1 : ℝ))^[i] x a * (backwardDiff (1 : ℝ))^[n - i - 1] y k -
            (backwardDiff (1 : ℝ))^[i] x k * (backwardDiff (1 : ℝ))^[n - i - 1] y a) := by
  have h := raySum_expNablaDiff_conv n (a := a) (lam := 0) (by norm_num) hk x y
  simpa only [expNablaDiff_zero_lam, sub_zero, inv_one, one_mul] using h

/-- Untempered (`lam = 0`) discrete convolution integration-by-parts formula relating
`nablaRLDiff` and `nablaCaputoDiff` on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem raySum_nablaRLDiff_conv_nablaCaputoDiff {n : ℕ} (hn : 1 ≤ n) {a α k : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (x y : ℝ → ℝ) :
    raySum (a + 1) k (fun j ↦ x (k + a + 1 - j) * nablaRLDiff a α y j) =
      raySum (a + 1) k (fun j ↦ nablaCaputoDiff a α x j * y (k + a + 1 - j)) +
        ∑ i ∈ Finset.range n,
          ((backwardDiff (1 : ℝ))^[i] x a * nablaRLDiff a (α - (i : ℝ) - 1) y k -
            (backwardDiff (1 : ℝ))^[i] x k * nablaRLDiff a (α - (i : ℝ) - 1) y a) := by
  have h := raySum_expRLNabla_conv_expCaputoNabla hn hα (lam := 0) (by norm_num) hk x y
  simpa only [expRLNabla_zero_lam, expCaputoNabla_zero_lam, expNablaDiff_zero_lam, sub_zero,
    inv_one, one_mul] using h

/-- Counterexample (`n = 1`, `a = 0`, `k = 1`, `lam = -1`, `x = δ_0`, `y = δ_1`, both entire-plane
nabla-Laplace summable) showing that omitting the prefactor `(1 - lam)⁻¹` on the boundary sum in
the `expNablaDiff` convolution integration-by-parts identity fails (`0 ≠ 1 / 2`). -/
theorem errata_theorem3_17_eq3_107_missing_inv_one_sub_lam_counterexample :
    let x : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    let y : ℝ → ℝ := fun t ↦ if t = 1 then 1 else 0
    1 ≤ (1 : ℕ) ∧ (-1 : ℝ) ≠ 1 ∧ (1 : ℝ) ∈ discreteRay (0 + 1) ∧
      (∀ z : ℂ, nablaLaplaceSummable 0 x z) ∧
      (∀ z : ℂ, nablaLaplaceSummable 0 y z) ∧
      raySum (0 + 1) 1 (fun j ↦ x (1 + 0 + 1 - j) * expNablaDiff 0 1 (-1) y j) ≠
        raySum (0 + 1) 1 (fun j ↦ expNablaDiff 0 1 (-1) x j * y (1 + 0 + 1 - j)) +
          ∑ i ∈ Finset.range 1,
            (expNablaDiff 0 i (-1) x 0 * expNablaDiff 0 (1 - i - 1) (-1) y 1 -
              expNablaDiff 0 i (-1) x 1 * expNablaDiff 0 (1 - i - 1) (-1) y 0) := by
  intro x y
  have hk : (1 : ℝ) ∈ discreteRay (0 + 1) := ⟨0, by norm_num⟩
  have hx_sum : ∀ z : ℂ, nablaLaplaceSummable 0 x z := by
    intro z; rw [nablaLaplaceSummable_iff]
    refine summable_of_ne_finset_zero (s := ∅) fun j _ ↦ ?_
    have hne : (0 : ℝ) + ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hx0 : x ((0 : ℝ) + ((j + 1 : ℕ) : ℝ)) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hx0, Complex.ofReal_zero, mul_zero]
  have hy_sum : ∀ z : ℂ, nablaLaplaceSummable 0 y z := by
    intro z; rw [nablaLaplaceSummable_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj_ne : j ≠ 0 := Finset.notMem_singleton.mp hj
    have hne : (0 : ℝ) + ((j + 1 : ℕ) : ℝ) ≠ 1 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj_ne
      push_cast; linarith
    have hy0 : y ((0 : ℝ) + ((j + 1 : ℕ) : ℝ)) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hy0, Complex.ofReal_zero, mul_zero]
  refine ⟨le_refl 1, by norm_num, hk, hx_sum, hy_sum, ?_⟩
  intro hfalse
  have htrue := raySum_expNablaDiff_conv 1 (a := 0) (lam := -1) (by norm_num) hk x y
  have hbnd :
      (∑ i ∈ Finset.range 1,
        (expNablaDiff 0 i (-1) x 0 * expNablaDiff 0 (1 - i - 1) (-1) y 1 -
          expNablaDiff 0 i (-1) x 1 * expNablaDiff 0 (1 - i - 1) (-1) y 0)) = 1 := by
    rw [Finset.sum_range_one]
    simp only [Nat.sub_self, expNablaDiff_def, temperedNablaDiff_def, Function.iterate_zero_apply,
      x, y]
    norm_num [expWeight_def]
  rw [hbnd] at htrue hfalse
  have hinv : ((1 : ℝ) - (-1))⁻¹ * 1 = 1 / 2 := by norm_num
  rw [hinv, hfalse] at htrue
  linarith

/-- Counterexample (`n = 1`, `α = 1 / 2`, `a = 0`, `k = 1`, `lam = -1`, `x = δ_0`, `y = δ_1`, both
entire-plane nabla-Laplace summable) showing that omitting the prefactor `(1 - lam)⁻¹` on the
boundary sum in the `expRLNabla`/`expCaputoNabla` convolution integration-by-parts identity fails
(`0 ≠ 1 / 2`). -/
theorem errata_theorem3_17_eq3_108_missing_inv_one_sub_lam_counterexample :
    let x : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    let y : ℝ → ℝ := fun t ↦ if t = 1 then 1 else 0
    1 ≤ (1 : ℕ) ∧ (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (-1 : ℝ) ≠ 1 ∧ (1 : ℝ) ∈ discreteRay (0 + 1) ∧
      (∀ z : ℂ, nablaLaplaceSummable 0 x z) ∧
      (∀ z : ℂ, nablaLaplaceSummable 0 y z) ∧
      raySum (0 + 1) 1 (fun j ↦ x (1 + 0 + 1 - j) * expRLNabla 0 (1 / 2) (-1) y j) ≠
        raySum (0 + 1) 1 (fun j ↦ expCaputoNabla 0 (1 / 2) (-1) x j * y (1 + 0 + 1 - j)) +
          ∑ i ∈ Finset.range 1,
            (expNablaDiff 0 i (-1) x 0 * expRLNabla 0 ((1 / 2 : ℝ) - (i : ℝ) - 1) (-1) y 1 -
              expNablaDiff 0 i (-1) x 1 * expRLNabla 0 ((1 / 2 : ℝ) - (i : ℝ) - 1) (-1) y 0) := by
  intro x y
  obtain ⟨_, hlam, hk, hx_sum, hy_sum, _⟩ :=
    errata_theorem3_17_eq3_107_missing_inv_one_sub_lam_counterexample
  have hIoo : (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by
    rw [Set.mem_Ioo]; norm_num
  refine ⟨le_refl 1, hIoo, hlam, hk, hx_sum, hy_sum, ?_⟩
  intro hfalse
  have htrue :=
    raySum_expRLNabla_conv_expCaputoNabla (le_refl 1) hIoo (lam := -1) hlam hk x y
  have hneg_Ioo : (1 / 2 : ℝ) - ((0 : ℕ) : ℝ) - 1 ∈ Set.Ioo (-1 : ℝ) 0 := by
    rw [Set.mem_Ioo]; norm_num
  have hrl1 : expRLNabla 0 ((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) - 1) (-1) y 1 = 1 := by
    rw [expRLNabla_def,
      temperedRLNabla_eq_temperedGrunwaldNabla_of_mem_Ioo_neg_one_zero hneg_Ioo hk,
      temperedGrunwaldNabla_def, show (1 : ℝ) = 0 + 1 + ((0 : ℕ) : ℝ) by norm_num,
      grunwaldNabla_add_one_add_natCast, Finset.sum_range_one]
    simp only [y, expWeight_def]
    norm_num
  have hbnd :
      (∑ i ∈ Finset.range 1,
        (expNablaDiff 0 i (-1) x 0 * expRLNabla 0 ((1 / 2 : ℝ) - (i : ℝ) - 1) (-1) y 1 -
          expNablaDiff 0 i (-1) x 1 * expRLNabla 0 ((1 / 2 : ℝ) - (i : ℝ) - 1) (-1) y 0)) = 1 := by
    rw [Finset.sum_range_one, hrl1, expRLNabla_at_base_eq_zero]
    simp only [expNablaDiff_def, temperedNablaDiff_def, Function.iterate_zero_apply,
      expWeight_self, inv_one, one_mul, x]
    norm_num
  rw [hbnd] at htrue hfalse
  have hinv : ((1 : ℝ) - (-1))⁻¹ * 1 = 1 / 2 := by norm_num
  rw [hinv, hfalse] at htrue
  linarith

end Papers.arxiv_2302_04674
