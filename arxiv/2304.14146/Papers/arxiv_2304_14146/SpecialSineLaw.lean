module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine addition law on semigroups", arXiv:2304.14146 (v1),
   https://arxiv.org/abs/2304.14146v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Topology.Algebra.Constructions
public import Papers.arxiv_2304_14146.Preparatory

/-!
# Structural Reductions and Exponential-Case Classification

This module formalizes Lemmas 4.1–4.2 and Proposition 4.3 of Section 4 of Ahmed Jafar, Omar
Ajebbar, and Elhoucien Elqorachi, *A Kannappan-sine addition law on semigroups*
(`arXiv:2304.14146v1`).

## Main declarations

- `Papers.arxiv_2304_14146.IsKannappanSineLaw.eq_of_apply_right_eq_zero`: reduction identity
  when `f z₀ = 0`.
- `Papers.arxiv_2304_14146.IsKannappanSineLaw.exists_sq_eq_of_apply_right_ne_zero`: companion
  cosine-type equation `g (x * y * z₀) = g x * g y + γ ^ 2 * f x * f y` when `f z₀ ≠ 0`.
- `Papers.arxiv_2304_14146.IsKannappanSineLaw.apply_sq_eq_zero_of_apply_sq_ne_zero`,
  `Papers.arxiv_2304_14146.IsKannappanSineLaw.apply_right_ne_zero_of_linearIndependent`,
  `Papers.arxiv_2304_14146.IsKannappanSineLaw.apply_sq_ne_zero_of_apply_sq_eq_zero`:
  non-vanishing properties of `g z₀` and `g (z₀ * z₀)` when `f z₀ = 0`.
- `Papers.arxiv_2304_14146.isSpecialKannappanSineLaw_iff`: complete necessary and sufficient
  piecewise characterization of `f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x` for an
  exponential function `χ` with `χ z₀ ≠ 0`.
- `Papers.arxiv_2304_14146.IsKannappanSpecialSineLaw.isAbelian`: abelianness of every solution
  of the exponential-parameterized Kannappan-sine equation.
- `Papers.arxiv_2304_14146.IsKannappanSpecialSineLaw.continuous_witnesses`: continuity of `χ`,
  `A`, and `ρ` on a topological semigroup when `f` is continuous and non-zero.

## Source correspondence

- **Section 4, Lemma 4.1(i)–(ii)** (`\label{l1}`, lines 226–294):
  `IsKannappanSineLaw.eq_of_apply_right_eq_zero`,
  `IsKannappanSineLaw.exists_sq_eq_of_apply_right_ne_zero`.
- **Section 4, Lemma 4.2(i)–(ii)** (`\label{l2}`, lines 295–344):
  `IsKannappanSineLaw.apply_sq_eq_zero_of_apply_sq_ne_zero`,
  `IsKannappanSineLaw.apply_right_ne_zero_of_linearIndependent`,
  `IsKannappanSineLaw.apply_sq_ne_zero_of_apply_sq_eq_zero`.
- **Section 4, Proposition 4.3** (`\label{t2}`, lines 352–492):
  `isSpecialKannappanSineLaw_iff`, `IsKannappanSpecialSineLaw.isAbelian`,
  `IsKannappanSpecialSineLaw.continuous_witnesses`.

## Formalization Notes

In Proposition 4.3 (`\label{t2}`, lines 352–372, proof line 488), continuity of `χ` from
continuity of `f` requires `f ≠ 0` (which the proof implicitly invokes on line 488 when choosing
`a` with `f(a) ≠ 0`). When `f = 0`, `A = 0` and `ρ = 0` remain continuous, whereas `χ` need not
be continuous; see `Papers.arxiv_2304_14146.prop_t2_zero_continuity_counterexample` in
`Papers/arxiv_2304_14146/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2304_14146

section ReductionLemmas

variable {S : Type*} [Semigroup S]

/-- If `(f, g)` solves `IsKannappanSineLaw z₀ f g` and `f z₀ = 0`, then
`g (z₀ * z₀) * f (x * y) = g z₀ * (f x * g y + f y * g x) - f (z₀ * z₀) * g (x * y)` for all
`x, y : S`. -/
theorem IsKannappanSineLaw.eq_of_apply_right_eq_zero {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ = 0) (x y : S) :
    g (z₀ * z₀) * f (x * y) = g z₀ * (f x * g y + f y * g x) - f (z₀ * z₀) * g (x * y) := by
  have h1 : f ((x * y * z₀) * z₀ * z₀) = g z₀ * (f x * g y + f y * g x) := by
    rw [hsol (x * y * z₀) z₀, hsol x y, hfz₀]
    ring
  have h2 : f ((x * y) * (z₀ * z₀) * z₀) = f (x * y) * g (z₀ * z₀) + f (z₀ * z₀) * g (x * y) :=
    hsol (x * y) (z₀ * z₀)
  have hassoc : (x * y * z₀) * z₀ * z₀ = (x * y) * (z₀ * z₀) * z₀ := by simp only [mul_assoc]
  rw [hassoc, h2] at h1
  linear_combination h1

/-- If `(f, g)` solves `IsKannappanSineLaw z₀ f g` and `f z₀ ≠ 0`, then there exists `γ : ℂ`
such that `g (x * y * z₀) = g x * g y + γ ^ 2 * f x * f y` for all `x, y : S`. -/
theorem IsKannappanSineLaw.exists_sq_eq_of_apply_right_ne_zero {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ ≠ 0) :
    ∃ γ : ℂ, ∀ x y : S, g (x * y * z₀) = g x * g y + γ ^ 2 * f x * f y := by
  have hrel : ∀ x y : S,
      f z₀ * (g (x * y * z₀) - g x * g y) = f x * (g (y * (z₀ * z₀)) - g y * g z₀) := by
    intro x y
    have h1 : f ((x * y * z₀) * z₀ * z₀) =
        g z₀ * f x * g y + g z₀ * f y * g x + f z₀ * g (x * y * z₀) := by
      rw [hsol (x * y * z₀) z₀, hsol x y]
      ring
    have h2 : f (x * (y * (z₀ * z₀)) * z₀) =
        f x * g (y * (z₀ * z₀)) + g z₀ * g x * f y + f z₀ * g x * g y := by
      have hyz : y * (z₀ * z₀) = y * z₀ * z₀ := by simp only [mul_assoc]
      rw [hsol x (y * (z₀ * z₀)), hyz, hsol y z₀]
      ring
    have hassoc : (x * y * z₀) * z₀ * z₀ = x * (y * (z₀ * z₀)) * z₀ := by simp only [mul_assoc]
    rw [hassoc, h2] at h1
    linear_combination -h1
  let φ : S → ℂ := fun y ↦ (g (y * (z₀ * z₀)) - g y * g z₀) / f z₀
  have hφ : ∀ x y : S, g (x * y * z₀) = g x * g y + f x * φ y := by
    intro x y
    dsimp only [φ]
    have hx := hrel x y
    calc
      g (x * y * z₀) = g x * g y + (f z₀ * (g (x * y * z₀) - g x * g y)) / f z₀ := by
        field_simp [hfz₀]
        ring
      _ = g x * g y + f x * ((g (y * (z₀ * z₀)) - g y * g z₀) / f z₀) := by
        rw [hx]
        ring
  have hφ_eq : ∀ y : S, φ y = (φ z₀ / f z₀) * f y := by
    intro y
    have h0 := hrel z₀ y
    rw [hφ z₀ y] at h0
    have h1 : f z₀ * (f z₀ * φ y) = f z₀ * (f y * φ z₀) := by
      have hφz₀ : f z₀ * φ z₀ = g (z₀ * (z₀ * z₀)) - g z₀ * g z₀ := by
        dsimp only [φ]
        exact mul_div_cancel₀ _ hfz₀
      calc
        f z₀ * (f z₀ * φ y) = f z₀ * (g z₀ * g y + f z₀ * φ y - g z₀ * g y) := by ring
        _ = f z₀ * (g (y * (z₀ * z₀)) - g y * g z₀) := h0
        _ = f y * (g (z₀ * (z₀ * z₀)) - g z₀ * g z₀) := by simpa only [mul_assoc] using hrel y z₀
        _ = f y * (f z₀ * φ z₀) := by rw [← hφz₀]
        _ = f z₀ * (f y * φ z₀) := by ring
    have h2 : f z₀ * φ y = f y * φ z₀ := mul_left_cancel₀ hfz₀ h1
    calc
      φ y = (f z₀ * φ y) / f z₀ := by field_simp [hfz₀]
      _ = (f y * φ z₀) / f z₀ := by rw [h2]
      _ = (φ z₀ / f z₀) * f y := by ring
  obtain ⟨γ, hγ⟩ := exists_complex_sq_eq (φ z₀ / f z₀)
  refine ⟨γ, fun x y ↦ ?_⟩
  rw [hφ x y, hφ_eq y, ← hγ]
  ring

omit [Semigroup S] in
private lemma eq_zero_or_eq_zero_of_skew_mul {f g : S → ℂ}
    (hskew : ∀ x y : S, f x * g y = -(f y * g x)) : f = 0 ∨ g = 0 := by
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by simpa [funext_iff] using hf0
    have hgx₀ : g x₀ = 0 := by
      have h0 := hskew x₀ x₀
      have h2 : (2 : ℂ) * f x₀ * g x₀ = 0 := by linear_combination h0
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hx₀)
    refine Or.inr (funext fun y ↦ ?_)
    have hy := hskew x₀ y
    rw [hgx₀, mul_zero, neg_zero] at hy
    exact (mul_eq_zero.1 hy).resolve_left hx₀

/-- If `(f, g)` solves `IsKannappanSineLaw z₀ f g`, `f z₀ = 0`, and `f (z₀ * z₀) ≠ 0`, then
`g (z₀ * z₀) = 0`. -/
theorem IsKannappanSineLaw.apply_sq_eq_zero_of_apply_sq_ne_zero {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ = 0) (hfz₀2 : f (z₀ * z₀) ≠ 0) :
    g (z₀ * z₀) = 0 := by
  have hf3 : f (z₀ * z₀ * z₀) = 0 := by
    rw [hsol z₀ z₀, hfz₀]
    ring
  have hf5_left : f ((z₀ * z₀) * (z₀ * z₀) * z₀) = 2 * f (z₀ * z₀) * g (z₀ * z₀) := by
    rw [hsol (z₀ * z₀) (z₀ * z₀)]
    ring
  have hf5_right : f (z₀ * (z₀ * z₀ * z₀) * z₀) = 0 := by
    rw [hsol z₀ (z₀ * z₀ * z₀), hfz₀, hf3]
    ring
  have hassoc : (z₀ * z₀) * (z₀ * z₀) * z₀ = z₀ * (z₀ * z₀ * z₀) * z₀ := by simp only [mul_assoc]
  rw [hassoc, hf5_right] at hf5_left
  exact (mul_eq_zero.1 hf5_left.symm).resolve_left (mul_ne_zero two_ne_zero hfz₀2)

/-- If `(f, g)` solves `IsKannappanSineLaw z₀ f g`, `f z₀ = 0`, and `{f, g}` is linearly
independent over `ℂ`, then `g z₀ ≠ 0`. -/
theorem IsKannappanSineLaw.apply_right_ne_zero_of_linearIndependent {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ = 0)
    (hlin : LinearIndependent ℂ ![f, g]) : g z₀ ≠ 0 := by
  intro hgz₀
  have hlin' := linearIndependent_pair_iff_comb.1 hlin
  have hf_right : ∀ y : S, f (y * z₀) = 0 := by
    have hcomb : ∀ y : S, g (y * z₀) • f + f (y * z₀) • g = 0 := by
      intro y
      ext x
      have h1 : f ((x * (y * z₀)) * z₀) = f x * g (y * z₀) + f (y * z₀) * g x :=
        hsol x (y * z₀)
      have h2 : f ((x * y) * z₀ * z₀) = 0 := by
        rw [hsol (x * y) z₀, hfz₀, hgz₀]
        ring
      have hassoc : x * (y * z₀) * z₀ = (x * y) * z₀ * z₀ := by simp only [mul_assoc]
      rw [hassoc, h2] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h1
    intro y
    exact (hlin' (g (y * z₀)) (f (y * z₀)) (hcomb y)).2
  have hskew : ∀ x y : S, f x * g y = -(f y * g x) := by
    intro x y
    have hxy := hsol x y
    rw [hf_right (x * y)] at hxy
    linear_combination -hxy
  rcases eq_zero_or_eq_zero_of_skew_mul hskew with rfl | rfl
  · exact one_ne_zero (hlin' 1 0 (by simp)).1
  · exact one_ne_zero (hlin' 0 1 (by simp)).2

/-- If `(f, g)` solves `IsKannappanSineLaw z₀ f g`, `f z₀ = 0`, `f (z₀ * z₀) = 0`, and `{f, g}` is
linearly independent over `ℂ`, then `g (z₀ * z₀) ≠ 0`. -/
theorem IsKannappanSineLaw.apply_sq_ne_zero_of_apply_sq_eq_zero {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ = 0) (hfz₀2 : f (z₀ * z₀) = 0)
    (hlin : LinearIndependent ℂ ![f, g]) : g (z₀ * z₀) ≠ 0 := by
  have hgz₀ := hsol.apply_right_ne_zero_of_linearIndependent hfz₀ hlin
  have hlin' := linearIndependent_pair_iff_comb.1 hlin
  intro hgz₀2
  have hskew : ∀ x y : S, f x * g y = -(f y * g x) := by
    intro x y
    have h0 := hsol.eq_of_apply_right_eq_zero hfz₀ x y
    rw [hgz₀2, hfz₀2, zero_mul, zero_mul, sub_zero] at h0
    have hfac : g z₀ * (f x * g y + f y * g x) = 0 := h0.symm
    have hsum := (mul_eq_zero.1 hfac).resolve_left hgz₀
    linear_combination hsum
  rcases eq_zero_or_eq_zero_of_skew_mul hskew with rfl | rfl
  · exact one_ne_zero (hlin' 1 0 (by simp)).1
  · exact one_ne_zero (hlin' 0 1 (by simp)).2

end ReductionLemmas

section SpecialKannappanSineLaw

variable {S : Type*} [Semigroup S]

private lemma specialKannappanSineLaw_eq_zero_of_mem_sqSet_zeroIdeal {z₀ : S} {χ f : S → ℂ}
    (hχ : IsMultiplicative χ) (hz₀ : χ z₀ ≠ 0) (hf : IsKannappanSpecialSineLaw z₀ χ f)
    {z : S} (hz : z ∈ sqSet (zeroIdeal χ)) : f z = 0 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := (mem_sqSet_iff).1 hz
  rw [mem_zeroIdeal_iff] at hx hy
  have h1 : f ((x * y) * z₀ * z₀) = f (x * y) * χ z₀ ^ 2 := by
    rw [isKannappanSpecialSineLaw_iff.1 hf (x * y) z₀, hχ x y, hx, hy]
    ring
  have h2 : f (x * (y * z₀) * z₀) = 0 := by
    rw [isKannappanSpecialSineLaw_iff.1 hf x (y * z₀), hχ y z₀, hx, hy]
    ring
  have hassoc : (x * y) * z₀ * z₀ = x * (y * z₀) * z₀ := by simp only [mul_assoc]
  rw [hassoc, h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right (pow_ne_zero 2 hz₀)

private lemma specialKannappanSineLaw_eq_zero_of_mem_zeroIdeal_diff_primeResidual
    {z₀ : S} {χ f : S → ℂ} (hχ : IsMultiplicative χ) (hz₀ : χ z₀ ≠ 0)
    (hf : IsKannappanSpecialSineLaw z₀ χ f)
    {x : S} (hx : x ∈ zeroIdeal χ \ primeResidual χ) : f x = 0 := by
  rcases hx with ⟨hx0, hxnot⟩
  rw [mem_primeResidual_iff] at hxnot
  by_cases hxsq : x ∈ sqSet (zeroIdeal χ)
  · exact specialKannappanSineLaw_eq_zero_of_mem_sqSet_zeroIdeal hχ hz₀ hf hxsq
  · have hnotall : ¬ ∀ u ∉ zeroIdeal χ, ∀ v ∉ zeroIdeal χ,
        u * x ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
        x * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
        u * x * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) :=
      fun hall ↦ hxnot ⟨⟨hx0, hxsq⟩, hall⟩
    push Not at hnotall
    obtain ⟨u, hu, v, hv, hbad⟩ := hnotall
    have hu0 : χ u ≠ 0 := notMem_zeroIdeal_iff.1 hu
    have hv0 : χ v ≠ 0 := notMem_zeroIdeal_iff.1 hv
    have hx0' : χ x = 0 := mem_zeroIdeal_iff.1 hx0
    have hux0 : u * x ∈ zeroIdeal χ := hχ.mul_mem_zeroIdeal_iff.2 (Or.inr hx0)
    have hxv0 : x * v ∈ zeroIdeal χ := hχ.mul_mem_zeroIdeal_iff.2 (Or.inl hx0)
    have huxv0 : u * x * v ∈ zeroIdeal χ := hχ.mul_mem_zeroIdeal_iff.2 (Or.inl hux0)
    have hleft_cancel : ∀ w : S, w ∉ zeroIdeal χ → w * x ∈ sqSet (zeroIdeal χ) → f x = 0 := by
      intro w hw hwsq
      have hw0 : χ w ≠ 0 := notMem_zeroIdeal_iff.1 hw
      have h1 : f (z₀ * (w * x) * z₀) = 0 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf z₀ (w * x),
          specialKannappanSineLaw_eq_zero_of_mem_sqSet_zeroIdeal hχ hz₀ hf hwsq,
          hχ w x, hx0']
        ring
      have h2 : f ((z₀ * w) * x * z₀) = f x * χ w * χ z₀ ^ 2 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf (z₀ * w) x, hχ z₀ w, hx0']
        ring
      have hassoc : z₀ * (w * x) * z₀ = (z₀ * w) * x * z₀ := by simp only [mul_assoc]
      rw [hassoc, h2] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hz₀))).resolve_right hw0
    have hright_cancel : ∀ w : S, w ∉ zeroIdeal χ → x * w ∈ sqSet (zeroIdeal χ) → f x = 0 := by
      intro w hw hwsq
      have hw0 : χ w ≠ 0 := notMem_zeroIdeal_iff.1 hw
      have h1 : f ((x * w) * z₀ * z₀) = 0 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf (x * w) z₀,
          specialKannappanSineLaw_eq_zero_of_mem_sqSet_zeroIdeal hχ hz₀ hf hwsq,
          hχ x w, hx0']
        ring
      have h2 : f (x * (w * z₀) * z₀) = f x * χ w * χ z₀ ^ 2 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf x (w * z₀), hχ w z₀, hx0']
        ring
      have hassoc : (x * w) * z₀ * z₀ = x * (w * z₀) * z₀ := by simp only [mul_assoc]
      rw [hassoc, h2] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hz₀))).resolve_right hw0
    by_cases hux_mem : u * x ∈ zeroIdeal χ \ sqSet (zeroIdeal χ)
    · by_cases hxv_mem : x * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ)
      · have huxv_sq : u * x * v ∈ sqSet (zeroIdeal χ) := by
          by_contra hnsq
          exact hbad hux_mem hxv_mem ⟨huxv0, hnsq⟩
        have h1 : f ((u * x * v) * z₀ * z₀) = 0 := by
          rw [isKannappanSpecialSineLaw_iff.1 hf (u * x * v) z₀,
            specialKannappanSineLaw_eq_zero_of_mem_sqSet_zeroIdeal hχ hz₀ hf huxv_sq,
            hχ (u * x) v, mem_zeroIdeal_iff.1 hux0]
          ring
        have h2 : f (u * (x * v * z₀) * z₀) = f x * χ (u * v) * χ z₀ ^ 2 := by
          rw [isKannappanSpecialSineLaw_iff.1 hf u (x * v * z₀),
            isKannappanSpecialSineLaw_iff.1 hf x v, hχ (x * v) z₀, hχ x v, hχ u v, hx0']
          ring
        have hassoc : (u * x * v) * z₀ * z₀ = u * (x * v * z₀) * z₀ := by simp only [mul_assoc]
        rw [hassoc, h2] at h1
        have huv0 : χ (u * v) ≠ 0 := by
          rw [hχ u v]
          exact mul_ne_zero hu0 hv0
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hz₀))).resolve_right
          huv0
      · exact hright_cancel v hv (by by_contra hnsq; exact hxv_mem ⟨hxv0, hnsq⟩)
    · exact hleft_cancel u hu (by by_contra hnsq; exact hux_mem ⟨hux0, hnsq⟩)

private lemma specialKannappanSineLaw_forward {z₀ : S} {χ f : S → ℂ}
    (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0)
    (hf : IsKannappanSpecialSineLaw z₀ χ f) :
    ∃ (A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ) (ρ : ↥(primeResidual χ) → ℂ),
      IsAdditive A ∧ f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ ∧
      (∀ x ∈ zeroIdeal χ \ primeResidual χ, ∀ y ∉ zeroIdeal χ, f (x * y) = 0 ∧ f (y * x) = 0) ∧
      (∀ (p : ↥(primeResidual χ)) (u v : ↥(nonZeroSubsemigroup χ hχ.1)),
        ρ (mulLeftPrimeResidual hχ.1 p u) = ρ p * χ u.1 ∧
        ρ (mulRightPrimeResidual hχ.1 p v) = ρ p * χ v.1 ∧
        ρ (mulSandwichPrimeResidual hχ.1 p u v) = ρ p * χ (u.1 * v.1)) := by
  let U := nonZeroSubsemigroup χ hχ.1
  let uz₀ : U := ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩
  let q : U → ℂ := fun u ↦ f u.1 / χ u.1
  have hq_add : IsKannappanAddLaw uz₀ q := by
    rw [isKannappanAddLaw_iff]
    intro u v
    have hu0 : χ u.1 ≠ 0 := notMem_zeroIdeal_iff.1 ((mem_nonZeroSubsemigroup_iff hχ.1).1 u.2)
    have hv0 : χ v.1 ≠ 0 := notMem_zeroIdeal_iff.1 ((mem_nonZeroSubsemigroup_iff hχ.1).1 v.2)
    dsimp only [q]
    change f (u.1 * v.1 * z₀) / χ (u.1 * v.1 * z₀) = f u.1 / χ u.1 + f v.1 / χ v.1
    rw [isKannappanSpecialSineLaw_iff.1 hf u.1 v.1, hχ.1 (u.1 * v.1) z₀, hχ.1 u.1 v.1]
    field_simp [hu0, hv0, hz₀]
  obtain ⟨A, hA_add, hq_eq⟩ := isKannappanAddLaw_iff_exists_isAdditive.1 hq_add
  let ρ : ↥(primeResidual χ) → ℂ := fun p ↦ f p.1
  have hf_eq : f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ := by
    ext x
    by_cases hx : x ∉ zeroIdeal χ
    · rw [kannappanEbanksPiecewise_of_notMem_zeroIdeal hχ.1 hz₀ A ρ hx]
      have hx0 : χ x ≠ 0 := notMem_zeroIdeal_iff.1 hx
      have hqx := hq_eq ⟨x, hx⟩
      dsimp only [q, uz₀] at hqx
      calc
        f x = χ x * (f x / χ x) := by field_simp [hx0]
        _ = χ x * (A ⟨x, hx⟩ + A ⟨z₀, hz₀⟩) := by rw [hqx]
    · have hx0 : x ∈ zeroIdeal χ := not_not.1 hx
      by_cases hp : x ∈ primeResidual χ
      · rw [kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hp]
      · rw [kannappanEbanksPiecewise_of_mem_zeroIdeal_diff_primeResidual hχ.1 hz₀ A ρ ⟨hx0, hp⟩]
        exact specialKannappanSineLaw_eq_zero_of_mem_zeroIdeal_diff_primeResidual hχ.1 hz₀ hf
          ⟨hx0, hp⟩
  have hcond1 : ∀ x ∈ zeroIdeal χ \ primeResidual χ, ∀ y ∉ zeroIdeal χ,
      f (x * y) = 0 ∧ f (y * x) = 0 := by
    intro x hx y hy
    have hx0 : χ x = 0 := mem_zeroIdeal_iff.1 hx.1
    have hfx0 : f x = 0 :=
      specialKannappanSineLaw_eq_zero_of_mem_zeroIdeal_diff_primeResidual hχ.1 hz₀ hf hx
    refine ⟨?_, ?_⟩
    · have h1 : f ((x * y) * z₀ * z₀) = f (x * y) * χ z₀ ^ 2 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf (x * y) z₀, hχ.1 x y, hx0]
        ring
      have h2 : f (x * (y * z₀) * z₀) = 0 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf x (y * z₀), hfx0, hx0]
        ring
      have hassoc : (x * y) * z₀ * z₀ = x * (y * z₀) * z₀ := by simp only [mul_assoc]
      rw [hassoc, h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (pow_ne_zero 2 hz₀)
    · have h1 : f ((y * x) * z₀ * z₀) = f (y * x) * χ z₀ ^ 2 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf (y * x) z₀, hχ.1 y x, hx0]
        ring
      have h2 : f (y * (x * z₀) * z₀) = 0 := by
        have hfxz₀ : f (x * z₀) = 0 := by
          have h1' : f ((x * z₀) * z₀ * z₀) = f (x * z₀) * χ z₀ ^ 2 := by
            rw [isKannappanSpecialSineLaw_iff.1 hf (x * z₀) z₀, hχ.1 x z₀, hx0]
            ring
          have h2' : f (x * (z₀ * z₀) * z₀) = 0 := by
            rw [isKannappanSpecialSineLaw_iff.1 hf x (z₀ * z₀), hfx0, hx0]
            ring
          have hassoc' : (x * z₀) * z₀ * z₀ = x * (z₀ * z₀) * z₀ := by simp only [mul_assoc]
          rw [hassoc', h2'] at h1'
          exact (mul_eq_zero.1 h1'.symm).resolve_right (pow_ne_zero 2 hz₀)
        rw [isKannappanSpecialSineLaw_iff.1 hf y (x * z₀), hχ.1 x z₀, hfxz₀, hx0]
        ring
      have hassoc : (y * x) * z₀ * z₀ = y * (x * z₀) * z₀ := by simp only [mul_assoc]
      rw [hassoc, h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (pow_ne_zero 2 hz₀)
  have hcond2 : ∀ (p : ↥(primeResidual χ)) (u v : U),
      ρ (mulLeftPrimeResidual hχ.1 p u) = ρ p * χ u.1 ∧
      ρ (mulRightPrimeResidual hχ.1 p v) = ρ p * χ v.1 ∧
      ρ (mulSandwichPrimeResidual hχ.1 p u v) = ρ p * χ (u.1 * v.1) := by
    have hleft_all : ∀ (p : ↥(primeResidual χ)) (u : U),
        f (u.1 * p.1) = f p.1 * χ u.1 := by
      intro p u
      have hp0 : χ p.1 = 0 := mem_zeroIdeal_iff.1 (primeResidual_subset_zeroIdeal χ p.2)
      have h1 : f ((u.1 * p.1) * (z₀ * z₀) * z₀) = f (u.1 * p.1) * χ z₀ ^ 3 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf (u.1 * p.1) (z₀ * z₀),
          hχ.1 u.1 p.1, hχ.1 z₀ z₀, hp0]
        ring
      have h2 : f (u.1 * (p.1 * (z₀ * z₀)) * z₀) = f p.1 * χ u.1 * χ z₀ ^ 3 := by
        have hpz : p.1 * (z₀ * z₀) = p.1 * z₀ * z₀ := by simp only [mul_assoc]
        rw [isKannappanSpecialSineLaw_iff.1 hf u.1 (p.1 * (z₀ * z₀)), hpz,
          isKannappanSpecialSineLaw_iff.1 hf p.1 z₀, hχ.1 (p.1 * z₀) z₀, hχ.1 p.1 z₀, hp0]
        ring
      have hassoc : (u.1 * p.1) * (z₀ * z₀) * z₀ = u.1 * (p.1 * (z₀ * z₀)) * z₀ := by
        simp only [mul_assoc]
      rw [hassoc] at h1
      exact mul_right_cancel₀ (pow_ne_zero 3 hz₀) (h1.symm.trans h2)
    have hright_all : ∀ (p : ↥(primeResidual χ)) (v : U),
        f (p.1 * v.1) = f p.1 * χ v.1 := by
      intro p v
      have hp0 : χ p.1 = 0 := mem_zeroIdeal_iff.1 (primeResidual_subset_zeroIdeal χ p.2)
      have h1 : f ((p.1 * v.1) * (z₀ * z₀) * z₀) = f (p.1 * v.1) * χ z₀ ^ 3 := by
        rw [isKannappanSpecialSineLaw_iff.1 hf (p.1 * v.1) (z₀ * z₀),
          hχ.1 p.1 v.1, hχ.1 z₀ z₀, hp0]
        ring
      have h2 : f (p.1 * (v.1 * (z₀ * z₀)) * z₀) = f p.1 * χ v.1 * χ z₀ ^ 3 := by
        have hvz : v.1 * (z₀ * z₀) = v.1 * z₀ * z₀ := by simp only [mul_assoc]
        rw [isKannappanSpecialSineLaw_iff.1 hf p.1 (v.1 * (z₀ * z₀)), hvz,
          isKannappanSpecialSineLaw_iff.1 hf v.1 z₀, hχ.1 (v.1 * z₀) z₀, hχ.1 v.1 z₀, hp0]
        ring
      have hassoc : (p.1 * v.1) * (z₀ * z₀) * z₀ = p.1 * (v.1 * (z₀ * z₀)) * z₀ := by
        simp only [mul_assoc]
      rw [hassoc] at h1
      exact mul_right_cancel₀ (pow_ne_zero 3 hz₀) (h1.symm.trans h2)
    intro p u v
    refine ⟨hleft_all p u, hright_all p v, ?_⟩
    dsimp only [ρ]
    have hsand := hright_all (mulLeftPrimeResidual hχ.1 p u) v
    rw [mulLeftPrimeResidual_val] at hsand
    rw [mulSandwichPrimeResidual_val, hsand, hleft_all p u, hχ.1 u.1 v.1]
    ring
  exact ⟨A, ρ, hA_add, hf_eq, hcond1, hcond2⟩

private lemma specialKannappanSineLaw_converse {z₀ : S} {χ f : S → ℂ}
    (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0)
    (hdec : ∃ (A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ) (ρ : ↥(primeResidual χ) → ℂ),
      IsAdditive A ∧ f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ ∧
      (∀ x ∈ zeroIdeal χ \ primeResidual χ, ∀ y ∉ zeroIdeal χ, f (x * y) = 0 ∧ f (y * x) = 0) ∧
      (∀ (p : ↥(primeResidual χ)) (u v : ↥(nonZeroSubsemigroup χ hχ.1)),
        ρ (mulLeftPrimeResidual hχ.1 p u) = ρ p * χ u.1 ∧
        ρ (mulRightPrimeResidual hχ.1 p v) = ρ p * χ v.1 ∧
        ρ (mulSandwichPrimeResidual hχ.1 p u v) = ρ p * χ (u.1 * v.1))) :
    IsKannappanSpecialSineLaw z₀ χ f := by
  rcases hdec with ⟨A, ρ, hA_add, hf_eq, hcond1, hcond2⟩
  let uz₀ : ↥(nonZeroSubsemigroup χ hχ.1) := ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩
  rw [isKannappanSpecialSineLaw_iff]
  intro x y
  by_cases hx : x ∉ zeroIdeal χ
  · by_cases hy : y ∉ zeroIdeal χ
    · have hxyz₀ : x * y * z₀ ∉ zeroIdeal χ :=
        hχ.1.mul_notMem_zeroIdeal (hχ.1.mul_notMem_zeroIdeal hx hy) (notMem_zeroIdeal_iff.2 hz₀)
      rw [hf_eq, kannappanEbanksPiecewise_of_notMem_zeroIdeal hχ.1 hz₀ A ρ hxyz₀,
        kannappanEbanksPiecewise_of_notMem_zeroIdeal hχ.1 hz₀ A ρ hx,
        kannappanEbanksPiecewise_of_notMem_zeroIdeal hχ.1 hz₀ A ρ hy]
      have hmul :
          (⟨x * y * z₀, hxyz₀⟩ : ↥(nonZeroSubsemigroup χ hχ.1)) =
            (⟨x, hx⟩ : ↥(nonZeroSubsemigroup χ hχ.1)) * ⟨y, hy⟩ * uz₀ := Subtype.ext rfl
      rw [hmul, isAdditive_iff.1 hA_add _ uz₀, isAdditive_iff.1 hA_add ⟨x, hx⟩ ⟨y, hy⟩,
        hχ.1 (x * y) z₀, hχ.1 x y]
      dsimp only [uz₀]
      ring
    · have hy0 : y ∈ zeroIdeal χ := not_not.1 hy
      have hcy0 : χ y = 0 := mem_zeroIdeal_iff.1 hy0
      by_cases hyp : y ∈ primeResidual χ
      · have hxyz₀ : x * y * z₀ ∈ primeResidual χ :=
          mul_sandwich_mem_primeResidual hχ.1 hx (notMem_zeroIdeal_iff.2 hz₀) hyp
        rw [hf_eq, kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hxyz₀,
          kannappanEbanksPiecewise_of_notMem_zeroIdeal hχ.1 hz₀ A ρ hx,
          kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hyp, hcy0]
        have hsub :
            (⟨x * y * z₀, hxyz₀⟩ : ↥(primeResidual χ)) =
              mulSandwichPrimeResidual hχ.1 ⟨y, hyp⟩ ⟨x, hx⟩ uz₀ := Subtype.ext rfl
        rw [hsub, (hcond2 ⟨y, hyp⟩ ⟨x, hx⟩ uz₀).2.2, hχ.1 x z₀]
        ring
      · have hy_diff : y ∈ zeroIdeal χ \ primeResidual χ := ⟨hy0, hyp⟩
        have hfy : f y = 0 := by
          rw [hf_eq,
            kannappanEbanksPiecewise_of_mem_zeroIdeal_diff_primeResidual hχ.1 hz₀ A ρ hy_diff]
        have hfyz₀ : f (y * z₀) = 0 := (hcond1 y hy_diff z₀ (notMem_zeroIdeal_iff.2 hz₀)).1
        have hyz₀0 : y * z₀ ∈ zeroIdeal χ := hχ.1.mul_mem_zeroIdeal_iff.2 (Or.inl hy0)
        have hfxyz₀ : f (x * y * z₀) = 0 := by
          rw [mul_assoc]
          by_cases hyz₀p : y * z₀ ∈ primeResidual χ
          · have hxp : x * (y * z₀) ∈ primeResidual χ :=
              mul_left_mem_primeResidual hχ.1 hx hyz₀p
            have hfyz₀_rho : ρ ⟨y * z₀, hyz₀p⟩ = 0 := by
              rw [← kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hyz₀p,
                ← hf_eq, hfyz₀]
            rw [hf_eq, kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hxp]
            have hsub :
                (⟨x * (y * z₀), hxp⟩ : ↥(primeResidual χ)) =
                  mulLeftPrimeResidual hχ.1 ⟨y * z₀, hyz₀p⟩ ⟨x, hx⟩ := Subtype.ext rfl
            rw [hsub, (hcond2 ⟨y * z₀, hyz₀p⟩ ⟨x, hx⟩ ⟨x, hx⟩).1, hfyz₀_rho, zero_mul]
          · exact (hcond1 (y * z₀) ⟨hyz₀0, hyz₀p⟩ x hx).2
        rw [hfxyz₀, hfy, hcy0]
        ring
  · have hx0 : x ∈ zeroIdeal χ := not_not.1 hx
    have hcx0 : χ x = 0 := mem_zeroIdeal_iff.1 hx0
    by_cases hy : y ∉ zeroIdeal χ
    · have hyz₀ : y * z₀ ∉ zeroIdeal χ :=
        hχ.1.mul_notMem_zeroIdeal hy (notMem_zeroIdeal_iff.2 hz₀)
      by_cases hxp : x ∈ primeResidual χ
      · have hxyz₀ : x * (y * z₀) ∈ primeResidual χ :=
          mul_right_mem_primeResidual hχ.1 hyz₀ hxp
        rw [mul_assoc, hf_eq, kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hxyz₀,
          kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ hxp, hcx0]
        have hsub :
            (⟨x * (y * z₀), hxyz₀⟩ : ↥(primeResidual χ)) =
              mulRightPrimeResidual hχ.1 ⟨x, hxp⟩ ⟨y * z₀, hyz₀⟩ := Subtype.ext rfl
        rw [hsub, (hcond2 ⟨x, hxp⟩ ⟨y * z₀, hyz₀⟩ ⟨y * z₀, hyz₀⟩).2.1, hχ.1 y z₀]
        ring
      · have hx_diff : x ∈ zeroIdeal χ \ primeResidual χ := ⟨hx0, hxp⟩
        have hfx : f x = 0 := by
          rw [hf_eq,
            kannappanEbanksPiecewise_of_mem_zeroIdeal_diff_primeResidual hχ.1 hz₀ A ρ hx_diff]
        rw [mul_assoc, (hcond1 x hx_diff (y * z₀) hyz₀).1, hfx, hcx0]
        ring
    · have hy0 : y ∈ zeroIdeal χ := not_not.1 hy
      have hcy0 : χ y = 0 := mem_zeroIdeal_iff.1 hy0
      have hyz₀0 : y * z₀ ∈ zeroIdeal χ := hχ.1.mul_mem_zeroIdeal_iff.2 (Or.inl hy0)
      have hxyz₀_sq : x * y * z₀ ∈ sqSet (zeroIdeal χ) := by
        rw [mul_assoc]
        exact mul_mem_sqSet hx0 hyz₀0
      have hxyz₀_diff : x * y * z₀ ∈ zeroIdeal χ \ primeResidual χ :=
        ⟨hχ.1.mul_mem_zeroIdeal_iff.2 (Or.inl (hχ.1.mul_mem_zeroIdeal_iff.2 (Or.inl hx0))),
          notMem_primeResidual_of_mem_sqSet_zeroIdeal hxyz₀_sq⟩
      rw [hf_eq, kannappanEbanksPiecewise_of_mem_zeroIdeal_diff_primeResidual hχ.1 hz₀ A ρ
        hxyz₀_diff, hcx0, hcy0]
      ring

/-- Algebraic piecewise characterization: for an exponential function `χ : S → ℂ` with
`χ z₀ ≠ 0`, a function `f : S → ℂ` satisfies
`f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x` if and only if `f` admits the
piecewise decomposition `kannappanEbanksPiecewise` for an additive `A : S \ I_χ → ℂ` and
`ρ : P_χ → ℂ` satisfying conditions (I) and (II). -/
theorem isSpecialKannappanSineLaw_iff {z₀ : S} {χ f : S → ℂ}
    (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0) :
    IsKannappanSpecialSineLaw z₀ χ f ↔
      ∃ (A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ) (ρ : ↥(primeResidual χ) → ℂ),
        IsAdditive A ∧ f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ ∧
        (∀ x ∈ zeroIdeal χ \ primeResidual χ, ∀ y ∉ zeroIdeal χ,
          f (x * y) = 0 ∧ f (y * x) = 0) ∧
        (∀ (p : ↥(primeResidual χ)) (u v : ↥(nonZeroSubsemigroup χ hχ.1)),
          ρ (mulLeftPrimeResidual hχ.1 p u) = ρ p * χ u.1 ∧
          ρ (mulRightPrimeResidual hχ.1 p v) = ρ p * χ v.1 ∧
          ρ (mulSandwichPrimeResidual hχ.1 p u v) = ρ p * χ (u.1 * v.1)) :=
  ⟨specialKannappanSineLaw_forward hχ hz₀, specialKannappanSineLaw_converse hχ hz₀⟩

/-- Every solution `f : S → ℂ` of `IsKannappanSpecialSineLaw z₀ χ f` for an exponential `χ` with
`χ z₀ ≠ 0` is abelian. -/
theorem IsKannappanSpecialSineLaw.isAbelian {z₀ : S} {χ f : S → ℂ}
    (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0)
    (hf : IsKannappanSpecialSineLaw z₀ χ f) : IsAbelian f := by
  have hcomm : ∀ x y u : S, f (x * y * u) = f (x * u * y) := by
    intro x y u
    have h1 : f ((x * y * u) * z₀ * z₀) =
        χ z₀ ^ 2 * f (x * y * u) + χ z₀ * f z₀ * χ (x * y * u) := by
      rw [isKannappanSpecialSineLaw_iff.1 hf (x * y * u) z₀]
      ring
    have h2 : f ((x * u * y) * z₀ * z₀) =
        χ z₀ ^ 2 * f (x * u * y) + χ z₀ * f z₀ * χ (x * u * y) := by
      rw [isKannappanSpecialSineLaw_iff.1 hf (x * u * y) z₀]
      ring
    have hsym_rhs : f ((x * y * u) * z₀ * z₀) = f ((x * u * y) * z₀ * z₀) := by
      have hassoc1 : (x * y * u) * z₀ * z₀ = x * (y * u * z₀) * z₀ := by simp only [mul_assoc]
      have hassoc2 : (x * u * y) * z₀ * z₀ = x * (u * y * z₀) * z₀ := by simp only [mul_assoc]
      rw [hassoc1, hassoc2, isKannappanSpecialSineLaw_iff.1 hf x (y * u * z₀),
        isKannappanSpecialSineLaw_iff.1 hf x (u * y * z₀),
        isKannappanSpecialSineLaw_iff.1 hf y u, isKannappanSpecialSineLaw_iff.1 hf u y,
        hχ.1 (y * u) z₀, hχ.1 y u, hχ.1 (u * y) z₀, hχ.1 u y]
      ring
    have hχ_eq : χ (x * y * u) = χ (x * u * y) := by
      rw [hχ.1 (x * y) u, hχ.1 x y, hχ.1 (x * u) y, hχ.1 x u]
      ring
    rw [h1, h2, hχ_eq] at hsym_rhs
    have hdiff : χ z₀ ^ 2 * f (x * y * u) = χ z₀ ^ 2 * f (x * u * y) := by
      linear_combination hsym_rhs
    exact mul_left_cancel₀ (pow_ne_zero 2 hz₀) hdiff
  have hcent : IsCentral f := by
    rw [isCentral_iff]
    intro x y
    have h1 : f ((x * y) * (z₀ * z₀) * z₀) =
        χ z₀ ^ 3 * f (x * y) + χ z₀ * f (z₀ * z₀) * χ (x * y) := by
      rw [isKannappanSpecialSineLaw_iff.1 hf (x * y) (z₀ * z₀), hχ.1 z₀ z₀]
      ring
    have h2 : f ((y * x) * (z₀ * z₀) * z₀) =
        χ z₀ ^ 3 * f (y * x) + χ z₀ * f (z₀ * z₀) * χ (y * x) := by
      rw [isKannappanSpecialSineLaw_iff.1 hf (y * x) (z₀ * z₀), hχ.1 z₀ z₀]
      ring
    have hsym_rhs : f ((x * y) * (z₀ * z₀) * z₀) = f ((y * x) * (z₀ * z₀) * z₀) := by
      have hassoc1 : (x * y) * (z₀ * z₀) * z₀ = (x * y * z₀) * z₀ * z₀ := by simp only [mul_assoc]
      have hassoc2 : (y * x) * (z₀ * z₀) * z₀ = (y * x * z₀) * z₀ * z₀ := by simp only [mul_assoc]
      rw [hassoc1, hassoc2, isKannappanSpecialSineLaw_iff.1 hf (x * y * z₀) z₀,
        isKannappanSpecialSineLaw_iff.1 hf (y * x * z₀) z₀,
        isKannappanSpecialSineLaw_iff.1 hf x y, isKannappanSpecialSineLaw_iff.1 hf y x,
        hχ.1 (x * y) z₀, hχ.1 x y, hχ.1 (y * x) z₀, hχ.1 y x]
      ring
    have hχ_eq : χ (x * y) = χ (y * x) := by
      rw [hχ.1 x y, hχ.1 y x]
      ring
    rw [h1, h2, hχ_eq] at hsym_rhs
    have hdiff : χ z₀ ^ 3 * f (x * y) = χ z₀ ^ 3 * f (y * x) := by
      linear_combination hsym_rhs
    exact mul_left_cancel₀ (pow_ne_zero 3 hz₀) hdiff
  exact isAbelian_iff_central_and_right_comm.2 ⟨hcent, hcomm⟩

/-- On a topological semigroup `S`, if `f` is a non-zero continuous solution of
`IsKannappanSpecialSineLaw z₀ χ f` (`χ` exponential, `χ z₀ ≠ 0`) with piecewise witnesses `A` and
`ρ`, then `χ`, `A`, and `ρ` are continuous. -/
theorem IsKannappanSpecialSineLaw.continuous_witnesses [TopologicalSpace S] [ContinuousMul S]
    {z₀ : S} {χ f : S → ℂ} (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0)
    (hf : IsKannappanSpecialSineLaw z₀ χ f) (hf_cont : Continuous f) (hf0 : f ≠ 0)
    {A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ} {ρ : ↥(primeResidual χ) → ℂ}
    (hdec : f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ) :
    Continuous χ ∧ Continuous A ∧ Continuous ρ := by
  obtain ⟨a, ha⟩ : ∃ a : S, f a ≠ 0 := by simpa [funext_iff] using hf0
  have hχ_formula : ∀ x : S, χ x = (f (x * a * z₀) - χ z₀ * χ a * f x) / (f a * χ z₀) := by
    intro x
    have heq := isKannappanSpecialSineLaw_iff.1 hf x a
    have hdenom : f a * χ z₀ ≠ 0 := mul_ne_zero ha hz₀
    calc
      χ x = (χ z₀ * f x * χ a + χ z₀ * f a * χ x - χ z₀ * χ a * f x) / (f a * χ z₀) := by
        field_simp [hdenom]
        ring
      _ = (f (x * a * z₀) - χ z₀ * χ a * f x) / (f a * χ z₀) := by rw [← heq]
  have hχ_cont : Continuous χ := by
    have hshift : Continuous (fun x : S ↦ f (x * a * z₀)) :=
      hf_cont.comp ((continuous_mul_const z₀).comp (continuous_mul_const a))
    have hnum : Continuous (fun x : S ↦ f (x * a * z₀) - χ z₀ * χ a * f x) :=
      hshift.sub (continuous_const.mul hf_cont)
    have hquot : Continuous (fun x : S ↦ (f (x * a * z₀) - χ z₀ * χ a * f x) / (f a * χ z₀)) :=
      hnum.div_const (f a * χ z₀)
    exact (continuous_congr hχ_formula).2 hquot
  have hA_formula : ∀ u : ↥(nonZeroSubsemigroup χ hχ.1),
      A u = f u.1 / χ u.1 - A ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩ := by
    intro u
    have hu : u.1 ∉ zeroIdeal χ := (mem_nonZeroSubsemigroup_iff hχ.1).1 u.2
    have hu0 : χ u.1 ≠ 0 := notMem_zeroIdeal_iff.1 hu
    have hfu : f u.1 = χ u.1 * (A u + A ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩) := by
      rw [hdec, kannappanEbanksPiecewise_of_notMem_zeroIdeal hχ.1 hz₀ A ρ hu]
    calc
      A u = (χ u.1 * (A u + A ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩)) / χ u.1 -
          A ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩ := by
        field_simp [hu0]
        ring
      _ = f u.1 / χ u.1 - A ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩ := by rw [← hfu]
  have hA_cont : Continuous A := by
    have hnum : Continuous (fun u : ↥(nonZeroSubsemigroup χ hχ.1) ↦ f u.1) :=
      hf_cont.comp continuous_subtype_val
    have hden : Continuous (fun u : ↥(nonZeroSubsemigroup χ hχ.1) ↦ χ u.1) :=
      hχ_cont.comp continuous_subtype_val
    have hne : ∀ u : ↥(nonZeroSubsemigroup χ hχ.1), χ u.1 ≠ 0 := fun u ↦
      notMem_zeroIdeal_iff.1 ((mem_nonZeroSubsemigroup_iff hχ.1).1 u.2)
    have hdiff : Continuous (fun u : ↥(nonZeroSubsemigroup χ hχ.1) ↦
        f u.1 / χ u.1 - A ⟨z₀, notMem_zeroIdeal_iff.2 hz₀⟩) :=
      (hnum.div hden hne).sub continuous_const
    exact (continuous_congr hA_formula).2 hdiff
  have hρ_formula : ∀ p : ↥(primeResidual χ), ρ p = f p.1 := by
    intro p
    rw [hdec, kannappanEbanksPiecewise_of_mem_primeResidual hχ.1 hz₀ A ρ p.2]
  have hρ_cont : Continuous ρ := by
    have hsub : Continuous (fun p : ↥(primeResidual χ) ↦ f p.1) :=
      hf_cont.comp continuous_subtype_val
    exact (continuous_congr hρ_formula).2 hsub
  exact ⟨hχ_cont, hA_cont, hρ_cont⟩

end SpecialKannappanSineLaw

end Papers.arxiv_2304_14146
