module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2302_10731.DepressedCubic
public import Papers.arxiv_2302_10731.GeneralCubicBasic

/-!
# The General Cubic: Root Classification and Trichotomy

This module completes the formalization of Section 3 ("The general cubic") of Bauschke, Krishan
Lal, and Wang, *Real roots of real cubics and optimization* (`arXiv:2302.10731v1`, staged
`230220.tex`), transferring the depressed-cubic root classifications to the general real cubic
`a * x^3 + b * x^2 + c * x + d` (`a > 0`) via the inflection shift `x = z + x₀`.

## Main declarations

* `Papers.arxiv_2302_10731.generalCubic_case1a`,
  `Papers.arxiv_2302_10731.generalCubic_case1b`,
  `Papers.arxiv_2302_10731.generalCubic_case1c`,
  `Papers.arxiv_2302_10731.generalCubic_case2`,
  `Papers.arxiv_2302_10731.generalCubic_case3`: full classification Theorem `\label{t:genroots}`
  (`\label{t:genroots1a}`–`\label{t:genroots3}`).
* `Papers.arxiv_2302_10731.generalCubic_trichotomy_exclusive`,
  `Papers.arxiv_2302_10731.generalCubic_trichotomy_rootSet`: exact trichotomy Corollary
  `\label{c:genroots}`, together with concrete non-vacuity examples with `a > 0`, `b ≠ 0`.

## Source correspondence

* `230220.tex` (`arXiv:2302.10731v1`), Section `\label{sec:gencubic}`
  (lines 1102–1213):
  - Theorem `\label{t:genroots}` root subcases `\label{t:genroots1a}`, `\label{t:genroots3}`.
  - Corollary `\label{c:genroots}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Polynomial Real Complex

private lemma strictMono_shift_mul {g f : ℝ → ℝ} {a x₀ : ℝ}
    (ha : 0 < a) (hf : ∀ x, f x = a * g (x - x₀)) (hg : StrictMono g) :
    StrictMono f := by
  intro x y hxy
  rw [hf x, hf y]
  exact mul_lt_mul_of_pos_left (hg (by linarith)) ha

/-! ### Root classification cases (`\label{t:genroots1a}`–`\label{t:genroots3}`) -/

private def generalCubicOneRootProp (a b c d r diff : ℝ) : Prop :=
  let x₀ := generalInflection a b
  let c₁ : ℂ := (x₀ : ℂ) - ((r - x₀ : ℝ) : ℂ) / 2 +
    Complex.I * (√3 / 2 : ℂ) * (diff : ℂ)
  let c₂ : ℂ := (x₀ : ℂ) - ((r - x₀ : ℝ) : ℂ) / 2 -
    Complex.I * (√3 / 2 : ℂ) * (diff : ℂ)
  (∀ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x = r) ∧
    IsSimpleRoot (cubicPoly a b c d) r ∧
    deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r ≠ 0 ∧
    c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
    ((cubicPoly a b c d).map Complex.ofRealHom).roots = {(r : ℂ), c₁, c₂} ∧
    IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (r : ℂ) ∧
    IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₁ ∧
    IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₂

private lemma generalCubic_oneRoot_transfer {a : ℝ} (ha : 0 < a) {b c d rz diff : ℝ}
    {diffC : ℂ} (hdiffC : (diff : ℂ) = diffC)
    (huniq_g : ∀ z : ℝ, Real.depressedCubic (generalDepressedP a b c)
      (generalDepressedQ a b c d) z = 0 ↔ z = rz)
    (hmult_g : (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
      (generalDepressedQ a b c d)).rootMultiplicity rz = 1)
    (hder_g : deriv (Real.depressedCubic (generalDepressedP a b c)
      (generalDepressedQ a b c d)) rz ≠ 0)
    (him1 : (-((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * diffC).im ≠ 0)
    (him2 : (-((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * diffC).im ≠ 0)
    (hconj : starRingEnd ℂ (-((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * diffC) =
      -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * diffC)
    (hne : -((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * diffC ≠
      -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * diffC)
    (hrootsC_g : ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
        (generalDepressedQ a b c d)).map (algebraMap ℝ ℂ)).roots =
      {(rz : ℂ), -((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * diffC,
        -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * diffC})
    (hmC_r : ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
      (generalDepressedQ a b c d)).map (algebraMap ℝ ℂ)).rootMultiplicity (rz : ℂ) = 1)
    (hmC_1 : ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
        (generalDepressedQ a b c d)).map (algebraMap ℝ ℂ)).rootMultiplicity
      (-((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * diffC) = 1)
    (hmC_2 : ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
        (generalDepressedQ a b c d)).map (algebraMap ℝ ℂ)).rootMultiplicity
      (-((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * diffC) = 1) :
    generalCubicOneRootProp a b c d (generalInflection a b + rz) diff := by
  dsimp [generalCubicOneRootProp]
  subst hdiffC
  set x₀ := generalInflection a b
  set r := x₀ + rz
  set d₁ : ℂ := -((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * (diff : ℂ)
  set d₂ : ℂ := -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * (diff : ℂ)
  have hsub : r - x₀ = rz := by dsimp [r]; ring
  have hc₁_eq : (x₀ : ℂ) - ((r - x₀ : ℝ) : ℂ) / 2 + Complex.I * (√3 / 2 : ℂ) * (diff : ℂ) =
      (x₀ : ℂ) + d₁ := by dsimp [d₁]; rw [hsub]; ring
  have hc₂_eq : (x₀ : ℂ) - ((r - x₀ : ℝ) : ℂ) / 2 - Complex.I * (√3 / 2 : ℂ) * (diff : ℂ) =
      (x₀ : ℂ) + d₂ := by dsimp [d₂]; rw [hsub]; ring
  have hc₁_im : ((x₀ : ℂ) - ((r - x₀ : ℝ) : ℂ) / 2 +
      Complex.I * (√3 / 2 : ℂ) * (diff : ℂ)).im ≠ 0 := by
    rw [hc₁_eq, Complex.add_im, Complex.ofReal_im, zero_add]; exact him1
  have hc₂_im : ((x₀ : ℂ) - ((r - x₀ : ℝ) : ℂ) / 2 -
      Complex.I * (√3 / 2 : ℂ) * (diff : ℂ)).im ≠ 0 := by
    rw [hc₂_eq, Complex.add_im, Complex.ofReal_im, zero_add]; exact him2
  refine ⟨?_, ?_, ?_, hc₁_im, hc₂_im, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [generalCubic_eq_zero_iff_depressed ha.ne' b c d x, huniq_g (x - x₀)]
    exact ⟨fun h ↦ by dsimp [r]; linarith, fun h ↦ by dsimp [r] at h; linarith⟩
  · rw [isSimpleRoot_iff, cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d rz]
    exact hmult_g
  · rw [deriv_generalCubic_eq_mul_depressed ha.ne' b c d r, hsub]
    exact mul_ne_zero ha.ne' hder_g
  · rw [hc₁_eq, hc₂_eq, map_add, Complex.conj_ofReal, hconj]
  · rw [hc₁_eq, hc₂_eq]; intro h; exact hne (add_left_cancel h)
  · rw [cubicPoly_map_roots_eq_map_depressed ha.ne' b c d, hrootsC_g]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [← hc₁_eq, ← hc₂_eq, show (x₀ : ℂ) + (rz : ℂ) = (r : ℂ) from by dsimp [r]; push_cast; ring]
  · rw [isSimpleRoot_iff, show (r : ℂ) = (x₀ : ℂ) + (rz : ℂ) from by
        dsimp [r]; push_cast; ring,
      cubicPoly_map_rootMultiplicity_eq_depressed ha.ne' b c d (rz : ℂ)]
    exact hmC_r
  · rw [isSimpleRoot_iff, hc₁_eq, cubicPoly_map_rootMultiplicity_eq_depressed ha.ne' b c d d₁]
    exact hmC_1
  · rw [isSimpleRoot_iff, hc₂_eq, cubicPoly_map_rootMultiplicity_eq_depressed ha.ne' b c d d₂]
    exact hmC_2

private lemma depressed_zero_p_pos_delta_transfer {q : ℝ} (hq_ne : q ≠ 0) :
    let uNeg := cardanoUNeg 0 q
    let uPos := cardanoUPos 0 q
    let rz := uNeg + uPos
    (∀ z : ℝ, Real.depressedCubic 0 q z = 0 ↔ z = rz) ∧
      (cubicPoly (1 : ℝ) 0 0 q).rootMultiplicity rz = 1 ∧
      deriv (Real.depressedCubic 0 q) rz ≠ 0 ∧
      (-((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ))).im ≠ 0 ∧
      (-((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ))).im ≠ 0 ∧
      starRingEnd ℂ (-((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ))) =
        -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ)) ∧
      -((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ)) ≠
        -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ)) ∧
      ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).roots =
        {(rz : ℂ), -((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ)),
          -((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ))} ∧
      ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity (rz : ℂ) = 1 ∧
      ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity
        (-((rz : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ))) = 1 ∧
      ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity
        (-((rz : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * ((uNeg : ℂ) - (uPos : ℂ))) = 1 := by
  intro uNeg uPos rz
  have hzp := (depressedCubic_zero_p q).2.2.2.2.2 hq_ne
  have hrz : rz = Real.signedCbrt (-q) := by
    dsimp [rz, uNeg, uPos]; rw [cardanoUNeg_add_cardanoUPos, cardanoRoot_zero_p]
  have hs : √(depressedDelta 0 q) = |q / 2| := by
    rw [depressedDelta_def]; simpa using Real.sqrt_sq_eq_abs (q / 2)
  have hdiff : uNeg - uPos = Real.signedCbrt (-q) ∨ uNeg - uPos = -Real.signedCbrt (-q) := by
    dsimp [uNeg, uPos]; rw [cardanoUNeg_def, cardanoUPos_def, hs]
    rcases le_or_gt 0 q with hqp | hqn
    · rw [abs_of_nonneg (by linarith), show -q / 2 - q / 2 = -q by ring,
        show -q / 2 + q / 2 = 0 by ring, Real.signedCbrt_zero, sub_zero]
      exact Or.inl rfl
    · rw [abs_of_neg (by linarith), show -q / 2 - -(q / 2) = 0 by ring,
        show -q / 2 + -(q / 2) = -q by ring, Real.signedCbrt_zero, zero_sub]
      exact Or.inr rfl
  have huniq : ∀ z : ℝ, Real.depressedCubic 0 q z = 0 ↔ z = Real.signedCbrt (-q) :=
    (depressedCubic_zero_p q).2.2.2.1
  rcases hzp with ⟨hmR, hdr, him1, him2, hconj, hne, hrc, hmC_r, hmC_1, hmC_2⟩
  have hrzC : ((uNeg + uPos : ℝ) : ℂ) = (Real.signedCbrt (-q) : ℂ) := by exact_mod_cast hrz
  have hrz' : uNeg + uPos = Real.signedCbrt (-q) := hrz
  change (∀ z : ℝ, Real.depressedCubic 0 q z = 0 ↔ z = uNeg + uPos) ∧
    (cubicPoly (1 : ℝ) 0 0 q).rootMultiplicity (uNeg + uPos) = 1 ∧
    deriv (Real.depressedCubic 0 q) (uNeg + uPos) ≠ 0 ∧ _
  rw [hrz', hrzC]
  rcases hdiff with hdiff | hdiff
  · have hdiffC : (uNeg : ℂ) - (uPos : ℂ) = (Real.signedCbrt (-q) : ℂ) := by exact_mod_cast hdiff
    rw [hdiffC]
    exact ⟨huniq, hmR, hdr, him1, him2, hconj, hne, hrc, hmC_r, hmC_1, hmC_2⟩
  · have hdiffC : (uNeg : ℂ) - (uPos : ℂ) = -(Real.signedCbrt (-q) : ℂ) := by exact_mod_cast hdiff
    rw [hdiffC]
    have h1' : -((Real.signedCbrt (-q) : ℂ) / 2) +
        Complex.I * (√3 / 2 : ℂ) * -(Real.signedCbrt (-q) : ℂ) =
        -((Real.signedCbrt (-q) : ℂ) / 2) -
          Complex.I * (√3 / 2 : ℂ) * (Real.signedCbrt (-q) : ℂ) := by ring
    have h2' : -((Real.signedCbrt (-q) : ℂ) / 2) -
        Complex.I * (√3 / 2 : ℂ) * -(Real.signedCbrt (-q) : ℂ) =
        -((Real.signedCbrt (-q) : ℂ) / 2) +
          Complex.I * (√3 / 2 : ℂ) * (Real.signedCbrt (-q) : ℂ) := by ring
    rw [h1', h2']
    refine ⟨huniq, hmR, hdr, him2, him1, ?_, Ne.symm hne, ?_, hmC_r, hmC_2, hmC_1⟩
    · have hst := congrArg (starRingEnd ℂ) hconj; simpa using hst.symm
    · rw [hrc]
      ext w
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring

private lemma pos_delta_transfer_aux {a : ℝ} (ha : 0 < a) {b c d p q : ℝ}
    (hp_eq : generalDepressedP a b c = p) (hq_eq : generalDepressedQ a b c d = q)
    (hcase : 0 < depressedDelta p q) :
    let x₀ := generalInflection a b
    let uNeg := cardanoUNeg p q
    let uPos := cardanoUPos p q
    generalCubicOneRootProp a b c d (x₀ + (uNeg + uPos)) (uNeg - uPos) := by
  intro x₀ uNeg uPos
  have hsubC : ((uNeg - uPos : ℝ) : ℂ) = (uNeg : ℂ) - (uPos : ℂ) := Complex.ofReal_sub _ _
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      depressedCubic_of_pos_delta hcase
    exact generalCubic_oneRoot_transfer ha hsubC (by rw [hp_eq, hq_eq]; exact h1)
      (by rw [hp_eq, hq_eq]; exact h2) (by rw [hp_eq, hq_eq]; exact h3) h4 h5 h6 h7
      (by rw [hp_eq, hq_eq]; exact h8) (by rw [hp_eq, hq_eq]; exact h9)
      (by rw [hp_eq, hq_eq]; exact h10) (by rw [hp_eq, hq_eq]; exact h11)
  · have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, depressedDelta_def] at hcase; norm_num at hcase
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      depressed_zero_p_pos_delta_transfer hq_ne
    exact generalCubic_oneRoot_transfer ha hsubC (by rw [hp_eq, hq_eq]; exact h1)
      (by rw [hp_eq, hq_eq]; exact h2) (by rw [hp_eq, hq_eq]; exact h3) h4 h5 h6 h7
      (by rw [hp_eq, hq_eq]; exact h8) (by rw [hp_eq, hq_eq]; exact h9)
      (by rw [hp_eq, hq_eq]; exact h10) (by rw [hp_eq, hq_eq]; exact h11)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      (depressedCubic_pos_p hp_pos q).2.2.2.2
    exact generalCubic_oneRoot_transfer ha hsubC (by rw [hp_eq, hq_eq]; exact h1)
      (by rw [hp_eq, hq_eq]; exact h2) (by rw [hp_eq, hq_eq]; exact h3) h4 h5 h6 h7
      (by rw [hp_eq, hq_eq]; exact h8) (by rw [hp_eq, hq_eq]; exact h9)
      (by rw [hp_eq, hq_eq]; exact h10) (by rw [hp_eq, hq_eq]; exact h11)

private lemma pos_delta_transfer {a : ℝ} (ha : 0 < a) {b c d : ℝ}
    (hΔ : 0 < generalDelta a b c d) :
    generalCubicOneRootProp a b c d
      (generalInflection a b +
        cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
        cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d))
      (cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) -
        cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d)) := by
  have hcase : 0 < depressedDelta (generalDepressedP a b c) (generalDepressedQ a b c d) := by
    simpa [generalDelta_eq_depressedDelta] using hΔ
  have hres := pos_delta_transfer_aux ha rfl rfl hcase
  dsimp only at hres
  rwa [add_assoc]

/-- Case 1(a): when `a > 0`, `b ^ 2 > 3 * a * c`, and `0 < Δ`, `f` has a
unique real root `r = x₀ + u_- + u_+`, which lies outside `[x_-, x_+]`
(`r < generalCritNeg a b c ∨ generalCritPos a b c < r`) and is simple, and two conjugate nonreal
simple complex roots `x₀ - (u_- + u_+) / 2 ± i * (√3 / 2) * (u_- - u_+)`. -/
theorem generalCubic_case1a {a : ℝ} (ha : 0 < a) {b c : ℝ} (hb : 3 * a * c < b ^ 2) {d : ℝ}
    (hΔ : 0 < generalDelta a b c d) :
    let x₀ := generalInflection a b
    let p := generalDepressedP a b c
    let q := generalDepressedQ a b c d
    let uNeg := cardanoUNeg p q
    let uPos := cardanoUPos p q
    let r := x₀ + uNeg + uPos
    let c₁ : ℂ := (x₀ : ℂ) - ((uNeg + uPos : ℝ) : ℂ) / 2 +
      Complex.I * (√3 / 2 : ℂ) * ((uNeg - uPos : ℝ) : ℂ)
    let c₂ : ℂ := (x₀ : ℂ) - ((uNeg + uPos : ℝ) : ℂ) / 2 -
      Complex.I * (√3 / 2 : ℂ) * ((uNeg - uPos : ℝ) : ℂ)
    (r < generalCritNeg a b c ∨ generalCritPos a b c < r) ∧
      (∀ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x = r) ∧
      IsSimpleRoot (cubicPoly a b c d) r ∧
      deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r ≠ 0 ∧
      c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
      ((cubicPoly a b c d).map Complex.ofRealHom).roots = {(r : ℂ), c₁, c₂} ∧
      IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (r : ℂ) ∧
      IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₁ ∧
      IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₂ := by
  have hp_neg : generalDepressedP a b c < 0 := (generalDepressedP_neg_iff ha b c).mp hb
  have hΔ_dep : 0 < depressedDelta (generalDepressedP a b c) (generalDepressedQ a b c d) := by
    simpa [generalDelta_eq_depressedDelta] using hΔ
  have hloc_dep := (depressedCubic_neg_p_pos_delta hp_neg hΔ_dep).1
  have hloc :
      generalInflection a b +
        cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
        cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) <
        generalCritNeg a b c ∨
      generalCritPos a b c <
        generalInflection a b +
        cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
        cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) := by
    rw [← inflection_sub_sqrt_eq_generalCritNeg ha hb.le,
      ← inflection_add_sqrt_eq_generalCritPos ha hb.le]
    rcases hloc_dep with hlt | hgt
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hdet := pos_delta_transfer ha hΔ
  dsimp [generalCubicOneRootProp] at hdet
  rw [show generalInflection a b +
      cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
      cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) -
      generalInflection a b =
      cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
      cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) from by ring] at hdet
  exact ⟨hloc, hdet⟩

/-- Case 1(b): when `a > 0`, `b ^ 2 > 3 * a * c`, and `Δ = 0`, `f` has
two distinct real roots: a simple root
`x₀ + 3*q/p = x₀ + 2 * (-q/2)^(1/3) = (4*a*b*c - b^3 - 9*a^2*d) / (a*(b^2 - 3*a*c))`
and a double root
`x₀ - 3*q/(2*p) = x₀ - (-q/2)^(1/3) = (9*a*d - b*c) / (2*(b^2 - 3*a*c))`. -/
theorem generalCubic_case1b {a : ℝ} (ha : 0 < a) {b c : ℝ} (hb : 3 * a * c < b ^ 2) {d : ℝ}
    (hΔ : generalDelta a b c d = 0) :
    let x₀ := generalInflection a b
    let p := generalDepressedP a b c
    let q := generalDepressedQ a b c d
    let r₁ := x₀ + 3 * q / p
    let r₂ := x₀ - 3 * q / (2 * p)
    r₁ = x₀ + 2 * Real.signedCbrt (-q / 2) ∧
      r₁ = (4 * a * b * c - b ^ 3 - 9 * a ^ 2 * d) / (a * (b ^ 2 - 3 * a * c)) ∧
      r₂ = x₀ - Real.signedCbrt (-q / 2) ∧
      r₂ = (9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c)) ∧
      r₁ ≠ r₂ ∧
      IsSimpleRoot (cubicPoly a b c d) r₁ ∧
      deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r₁ ≠ 0 ∧
      IsDoubleRoot (cubicPoly a b c d) r₂ ∧
      {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} = {r₁, r₂} ∧
      (cubicPoly a b c d).roots = {r₁, r₂, r₂} := by
  intro x₀ p q r₁ r₂
  have hp : p < 0 := (generalDepressedP_neg_iff ha b c).mp hb
  have hΔ' : depressedDelta p q = 0 := by simpa [generalDelta_eq_depressedDelta] using hΔ
  obtain ⟨_, hr1_cbrt, hr2_cbrt, hne_dep, hmult1, hder1, hmult2, hset_dep, hroots_dep, _, _⟩ :=
    depressedCubic_neg_p_zero_delta hp hΔ'
  have hb_ne : b ^ 2 - 3 * a * c ≠ 0 := by linarith
  have hp_val : p = -(b ^ 2 - 3 * a * c) / (3 * a ^ 2) := by
    dsimp [p]; rw [generalDepressedP_def]; ring
  have hq_val : q = (27 * a ^ 2 * d + 2 * b ^ 3 - 9 * a * b * c) / (27 * a ^ 3) :=
    generalDepressedQ_def a b c d
  have hx0_val : x₀ = -b / (3 * a) := generalInflection_def a b
  have hr1_eq_cbrt : r₁ = x₀ + 2 * Real.signedCbrt (-q / 2) := by dsimp [r₁]; rw [hr1_cbrt]
  have hr1_eq_rat : r₁ = (4 * a * b * c - b ^ 3 - 9 * a ^ 2 * d) / (a * (b ^ 2 - 3 * a * c)) := by
    dsimp [r₁]; rw [hx0_val, hp_val, hq_val]; field_simp [ha.ne', hb_ne]; ring
  have hr2_eq_cbrt : r₂ = x₀ - Real.signedCbrt (-q / 2) := by
    dsimp [r₂]
    rw [sub_eq_add_neg, show -(3 * q / (2 * p)) = -3 * q / (2 * p) by ring, hr2_cbrt]
    ring
  have hr2_eq_rat : r₂ = (9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c)) := by
    dsimp [r₂]; rw [hx0_val, hp_val, hq_val]; field_simp [ha.ne', hb_ne]; ring
  have hne : r₁ ≠ r₂ := fun h ↦ hne_dep (by dsimp [r₁, r₂] at h; linarith)
  have hsimple1 : IsSimpleRoot (cubicPoly a b c d) r₁ := by
    rw [isSimpleRoot_iff, show r₁ = x₀ + 3 * q / p from rfl,
      cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d (3 * q / p)]
    exact hmult1
  have hder_f1 : deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r₁ ≠ 0 := by
    rw [deriv_generalCubic_eq_mul_depressed ha.ne' b c d r₁,
      show r₁ - x₀ = 3 * q / p from by dsimp [r₁]; ring]
    exact mul_ne_zero ha.ne' hder1
  have hdouble2 : IsDoubleRoot (cubicPoly a b c d) r₂ := by
    rw [isDoubleRoot_iff, show r₂ = x₀ + (-3 * q / (2 * p)) from by dsimp [r₂]; ring,
      cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d (-3 * q / (2 * p))]
    exact hmult2
  have hset_f : {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} = {r₁, r₂} := by
    rw [generalCubic_rootSet_eq_image ha.ne' b c d, hset_dep]
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (by dsimp [r₂]; ring)
    · rintro (rfl | rfl)
      · exact ⟨3 * q / p, Or.inl rfl, rfl⟩
      · exact ⟨-3 * q / (2 * p), Or.inr rfl, by dsimp [r₂]; ring⟩
  have hroots_f : (cubicPoly a b c d).roots = {r₁, r₂, r₂} := by
    rw [cubicPoly_roots_eq_map_depressed ha.ne' b c d, hroots_dep]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [show x₀ + 3 * q / p = r₁ from rfl, show x₀ + -3 * q / (2 * p) = r₂ from by dsimp [r₂]; ring]
  exact ⟨hr1_eq_cbrt, hr1_eq_rat, hr2_eq_cbrt, hr2_eq_rat, hne,
    hsimple1, hder_f1, hdouble2, hset_f, hroots_f⟩

/-- Case 1(c): when `a > 0`, `b ^ 2 > 3 * a * c`, and `Δ < 0`,
`θ ∈ (0, π)` and `f` has three simple real roots `r₋ < x₋ < r₀ < x₊ < r₊` given by
`r₋ = y₁`, `r₀ = y₂`, `r₊ = y₀`. -/
theorem generalCubic_case1c {a : ℝ} (ha : 0 < a) {b c : ℝ} (hb : 3 * a * c < b ^ 2) {d : ℝ}
    (hΔ : generalDelta a b c d < 0) :
    let p := generalDepressedP a b c
    let q := generalDepressedQ a b c d
    let rNeg := generalTrigRoot a b c d 1
    let rZero := generalTrigRoot a b c d 2
    let rPos := generalTrigRoot a b c d 0
    let xNeg := generalCritNeg a b c
    let xPos := generalCritPos a b c
    depressedTrigAngle p q ∈ Set.Ioo 0 Real.pi ∧
      rNeg < xNeg ∧ xNeg < rZero ∧ rZero < xPos ∧ xPos < rPos ∧
      a * rNeg ^ 3 + b * rNeg ^ 2 + c * rNeg + d = 0 ∧
      a * rZero ^ 3 + b * rZero ^ 2 + c * rZero + d = 0 ∧
      a * rPos ^ 3 + b * rPos ^ 2 + c * rPos + d = 0 ∧
      IsSimpleRoot (cubicPoly a b c d) rNeg ∧
      IsSimpleRoot (cubicPoly a b c d) rZero ∧
      IsSimpleRoot (cubicPoly a b c d) rPos ∧
      deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) rNeg ≠ 0 ∧
      deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) rZero ≠ 0 ∧
      deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) rPos ≠ 0 ∧
      {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} = {rNeg, rZero, rPos} ∧
      (cubicPoly a b c d).roots = {rNeg, rZero, rPos} := by
  intro p q rNeg rZero rPos xNeg xPos
  set x₀ := generalInflection a b
  have hp : p < 0 := (generalDepressedP_neg_iff ha b c).mp hb
  have hΔ' : depressedDelta p q < 0 := by simpa [generalDelta_eq_depressedDelta] using hΔ
  obtain ⟨hθ, hz1, hz2, hz3, hz4, hroot1, hroot2, hroot0, hm1, hm2, hm0,
      hd1, hd2, hd0, hset_dep, hroots_dep⟩ :=
    depressedCubic_neg_p_neg_delta hp hΔ'
  have hxNeg_eq : xNeg = x₀ - √(-p / 3) := (inflection_sub_sqrt_eq_generalCritNeg ha hb.le).symm
  have hxPos_eq : xPos = x₀ + √(-p / 3) := (inflection_add_sqrt_eq_generalCritPos ha hb.le).symm
  have hr1_lt : rNeg < xNeg := by dsimp [rNeg]; rw [generalTrigRoot_def, hxNeg_eq]; linarith
  have hx1_lt : xNeg < rZero := by dsimp [rZero]; rw [generalTrigRoot_def, hxNeg_eq]; linarith
  have hr2_lt : rZero < xPos := by dsimp [rZero]; rw [generalTrigRoot_def, hxPos_eq]; linarith
  have hx2_lt : xPos < rPos := by dsimp [rPos]; rw [generalTrigRoot_def, hxPos_eq]; linarith
  have hf_root1 : a * rNeg ^ 3 + b * rNeg ^ 2 + c * rNeg + d = 0 := by
    rw [generalCubic_eq_zero_iff_depressed ha.ne' b c d rNeg]; simpa [rNeg] using hroot1
  have hf_root2 : a * rZero ^ 3 + b * rZero ^ 2 + c * rZero + d = 0 := by
    rw [generalCubic_eq_zero_iff_depressed ha.ne' b c d rZero]; simpa [rZero] using hroot2
  have hf_root0 : a * rPos ^ 3 + b * rPos ^ 2 + c * rPos + d = 0 := by
    rw [generalCubic_eq_zero_iff_depressed ha.ne' b c d rPos]; simpa [rPos] using hroot0
  have hsimple1 : IsSimpleRoot (cubicPoly a b c d) rNeg := by
    rw [isSimpleRoot_iff, show rNeg = x₀ + depressedTrigRoot p q 1 from rfl,
      cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d]
    exact hm1
  have hsimple2 : IsSimpleRoot (cubicPoly a b c d) rZero := by
    rw [isSimpleRoot_iff, show rZero = x₀ + depressedTrigRoot p q 2 from rfl,
      cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d]
    exact hm2
  have hsimple0 : IsSimpleRoot (cubicPoly a b c d) rPos := by
    rw [isSimpleRoot_iff, show rPos = x₀ + depressedTrigRoot p q 0 from rfl,
      cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d]
    exact hm0
  have hder1 : deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) rNeg ≠ 0 := by
    rw [deriv_generalCubic_eq_mul_depressed ha.ne' b c d rNeg]
    exact mul_ne_zero ha.ne' (by simpa [rNeg] using hd1)
  have hder2 : deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) rZero ≠ 0 := by
    rw [deriv_generalCubic_eq_mul_depressed ha.ne' b c d rZero]
    exact mul_ne_zero ha.ne' (by simpa [rZero] using hd2)
  have hder0 : deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) rPos ≠ 0 := by
    rw [deriv_generalCubic_eq_mul_depressed ha.ne' b c d rPos]
    exact mul_ne_zero ha.ne' (by simpa [rPos] using hd0)
  have hset_f : {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} = {rNeg, rZero, rPos} := by
    rw [generalCubic_rootSet_eq_image ha.ne' b c d, hset_dep]
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨depressedTrigRoot p q 1, Or.inl rfl, rfl⟩
      · exact ⟨depressedTrigRoot p q 2, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨depressedTrigRoot p q 0, Or.inr (Or.inr rfl), rfl⟩
  have hroots_f : (cubicPoly a b c d).roots = {rNeg, rZero, rPos} := by
    rw [cubicPoly_roots_eq_map_depressed ha.ne' b c d, hroots_dep]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rfl
  exact ⟨hθ, hr1_lt, hx1_lt, hr2_lt, hx2_lt, hf_root1, hf_root2, hf_root0,
    hsimple1, hsimple2, hsimple0, hder1, hder2, hder0, hset_f, hroots_f⟩

/-- Case 2: when `a > 0` and `b ^ 2 = 3 * a * c`, `f'` has a double root
at `x₀`, `f` is strictly increasing on `ℝ`, and the unique real root is `r = x₀ + (-q)^(1/3)`.
If `q = 0`, `r` is a triple root; if `q ≠ 0`, `r` is a simple root and the two remaining nonreal
simple roots are `x₀ - (-q)^(1/3)/2 ± i * (√3/2) * (-q)^(1/3)`. -/
theorem generalCubic_case2 {a : ℝ} (ha : 0 < a) {b c : ℝ} (hb : b ^ 2 = 3 * a * c) (d : ℝ) :
    let x₀ := generalInflection a b
    let q := generalDepressedQ a b c d
    let s := Real.signedCbrt (-q)
    let r := x₀ + s
    IsDoubleRoot (cubicPoly a b c d).derivative x₀ ∧
      (cubicPoly a b c d).derivative.roots = {x₀, x₀} ∧
      StrictMono (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) ∧
      (∀ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x = r) ∧
      (q = 0 → IsTripleRoot (cubicPoly a b c d) r ∧
        (cubicPoly a b c d).roots = {r, r, r}) ∧
      (q ≠ 0 →
        let c₁ : ℂ := (x₀ : ℂ) - (s : ℂ) / 2 + Complex.I * (√3 / 2 : ℂ) * (s : ℂ)
        let c₂ : ℂ := (x₀ : ℂ) - (s : ℂ) / 2 - Complex.I * (√3 / 2 : ℂ) * (s : ℂ)
        IsSimpleRoot (cubicPoly a b c d) r ∧
          deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r ≠ 0 ∧
          c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧
          starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
          ((cubicPoly a b c d).map Complex.ofRealHom).roots = {(r : ℂ), c₁, c₂} ∧
          IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (r : ℂ) ∧
          IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₁ ∧
          IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₂) := by
  intro x₀ q s r
  have hp : generalDepressedP a b c = 0 := (generalDepressedP_eq_zero_iff ha.ne' b c).mp hb
  obtain ⟨hder_mult, hder_roots, hmono_g, huniq_g, hq0_g, hqne_g⟩ := depressedCubic_zero_p q
  have hder_double : IsDoubleRoot (cubicPoly a b c d).derivative x₀ := by
    rw [isDoubleRoot_iff, show x₀ = x₀ + 0 from (add_zero x₀).symm,
      cubicPoly_derivative_rootMultiplicity_eq_depressed ha.ne' b c d 0, hp]
    exact hder_mult
  have hder_roots_f : (cubicPoly a b c d).derivative.roots = {x₀, x₀} := by
    rw [cubicPoly_derivative_roots_eq_map_depressed ha.ne' b c d, hp, hder_roots]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, add_zero]
    rfl
  have hmono_f : StrictMono (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) := by
    refine strictMono_shift_mul ha (generalCubic_eval_eq_depressedCubic ha.ne' b c d) ?_
    simpa [hp] using hmono_g
  have huniq_f : ∀ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x = r := by
    intro x
    rw [generalCubic_eq_zero_iff_depressed ha.ne' b c d x, hp, huniq_g (x - x₀)]
    constructor <;> intro h <;> linarith
  have hq0_f : q = 0 → IsTripleRoot (cubicPoly a b c d) r ∧
      (cubicPoly a b c d).roots = {r, r, r} := by
    intro hq0
    obtain ⟨htrip_g, hroots_g⟩ := hq0_g hq0
    have hs0 : s = 0 := by dsimp [s]; rw [hq0, neg_zero, Real.signedCbrt_zero]
    have hr0 : r = x₀ := by dsimp [r]; rw [hs0, add_zero]
    refine ⟨?_, ?_⟩
    · rw [isTripleRoot_iff, hr0, show x₀ = x₀ + 0 from (add_zero x₀).symm,
        cubicPoly_rootMultiplicity_eq_depressed ha.ne' b c d 0, hp]
      exact htrip_g
    · rw [cubicPoly_roots_eq_map_depressed ha.ne' b c d, hp, hroots_g, hr0]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, add_zero]
      rfl
  have hqne_f : q ≠ 0 →
      let c₁ : ℂ := (x₀ : ℂ) - (s : ℂ) / 2 + Complex.I * (√3 / 2 : ℂ) * (s : ℂ);
      let c₂ : ℂ := (x₀ : ℂ) - (s : ℂ) / 2 - Complex.I * (√3 / 2 : ℂ) * (s : ℂ);
      IsSimpleRoot (cubicPoly a b c d) r ∧
        deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r ≠ 0 ∧
        c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧
        starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
        ((cubicPoly a b c d).map Complex.ofRealHom).roots = {(r : ℂ), c₁, c₂} ∧
        IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (r : ℂ) ∧
        IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₁ ∧
        IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₂ := by
    intro hqne c₁ c₂
    obtain ⟨hm_g, hdr_g, him1, him2, hconj_g, hne_g, hrootsC_g, hmC_r, hmC_1, hmC_2⟩ :=
      hqne_g hqne
    have htr := generalCubic_oneRoot_transfer (b := b) (c := c) (d := d) (rz := s) (diff := s) ha
      rfl (by intro z; rw [hp]; exact huniq_g z) (by rw [hp]; exact hm_g)
      (by rw [hp]; exact hdr_g) him1 him2 hconj_g hne_g (by rw [hp]; exact hrootsC_g)
      (by rw [hp]; exact hmC_r) (by rw [hp]; exact hmC_1) (by rw [hp]; exact hmC_2)
    dsimp [generalCubicOneRootProp] at htr
    rw [show x₀ + s = r from rfl, show r - x₀ = s from by dsimp [r]; ring] at htr
    exact htr.2
  exact ⟨hder_double, hder_roots_f, hmono_f, huniq_f, hq0_f, hqne_f⟩

/-- Case 3: when `a > 0` and `b ^ 2 < 3 * a * c`, `f'` has no real root,
`f` is strictly increasing on `ℝ`, `0 < Δ`, and `f` has a unique real root `r = x₀ + u_- + u_+`,
which is simple, together with two conjugate nonreal simple complex roots
`x₀ - (u_- + u_+)/2 ± i * (√3 / 2) * (u_- - u_+)`. -/
theorem generalCubic_case3 {a : ℝ} (ha : 0 < a) {b c : ℝ} (hb : b ^ 2 < 3 * a * c) (d : ℝ) :
    let x₀ := generalInflection a b
    let p := generalDepressedP a b c
    let q := generalDepressedQ a b c d
    let uNeg := cardanoUNeg p q
    let uPos := cardanoUPos p q
    let r := x₀ + uNeg + uPos
    let c₁ : ℂ := (x₀ : ℂ) - ((uNeg + uPos : ℝ) : ℂ) / 2 +
      Complex.I * (√3 / 2 : ℂ) * ((uNeg - uPos : ℝ) : ℂ)
    let c₂ : ℂ := (x₀ : ℂ) - ((uNeg + uPos : ℝ) : ℂ) / 2 -
      Complex.I * (√3 / 2 : ℂ) * ((uNeg - uPos : ℝ) : ℂ)
    (∀ x : ℝ, deriv (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x ≠ 0) ∧
      (cubicPoly a b c d).derivative.roots = 0 ∧
      StrictMono (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) ∧
      0 < generalDelta a b c d ∧
      (∀ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x = r) ∧
      IsSimpleRoot (cubicPoly a b c d) r ∧
      deriv (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) r ≠ 0 ∧
      c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
      ((cubicPoly a b c d).map Complex.ofRealHom).roots = {(r : ℂ), c₁, c₂} ∧
      IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (r : ℂ) ∧
      IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₁ ∧
      IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) c₂ := by
  have hp : 0 < generalDepressedP a b c := (generalDepressedP_pos_iff ha b c).mp hb
  obtain ⟨hder_ne_g, hder_roots_g, hmono_g, hΔ_g, _⟩ :=
    depressedCubic_pos_p hp (generalDepressedQ a b c d)
  have hder_ne_f : ∀ x : ℝ, deriv (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x ≠ 0 := by
    intro x
    rw [deriv_generalCubic_eq_mul_depressed ha.ne' b c d x]
    exact mul_ne_zero ha.ne' (hder_ne_g _)
  have hder_roots_f : (cubicPoly a b c d).derivative.roots = 0 := by
    rw [cubicPoly_derivative_roots_eq_map_depressed ha.ne' b c d, hder_roots_g,
      Multiset.map_zero]
  have hmono_f : StrictMono (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) :=
    strictMono_shift_mul ha (generalCubic_eval_eq_depressedCubic ha.ne' b c d) hmono_g
  have hΔ_f : 0 < generalDelta a b c d := by simpa [generalDelta_eq_depressedDelta] using hΔ_g
  have hdet := pos_delta_transfer ha hΔ_f
  dsimp [generalCubicOneRootProp] at hdet
  rw [show generalInflection a b +
      cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
      cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) -
      generalInflection a b =
      cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d) +
      cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) from by ring] at hdet
  exact ⟨hder_ne_f, hder_roots_f, hmono_f, hΔ_f, hdet⟩

/-! ### Trichotomy corollary and root-classification bridge -/

/-- Exact exclusivity and exhaustiveness of the three general-cubic regimes:
`(b^2 = 3*a*c ∨ 0 < Δ)`, `(b^2 > 3*a*c ∧ Δ = 0)`, and `(Δ < 0)` for `a > 0`. -/
theorem generalCubic_trichotomy_exclusive {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    ((b ^ 2 = 3 * a * c ∨ 0 < generalDelta a b c d) ∨
        (3 * a * c < b ^ 2 ∧ generalDelta a b c d = 0) ∨
        generalDelta a b c d < 0) ∧
      ¬ ((b ^ 2 = 3 * a * c ∨ 0 < generalDelta a b c d) ∧
          (3 * a * c < b ^ 2 ∧ generalDelta a b c d = 0)) ∧
      ¬ ((b ^ 2 = 3 * a * c ∨ 0 < generalDelta a b c d) ∧ generalDelta a b c d < 0) ∧
      ¬ ((3 * a * c < b ^ 2 ∧ generalDelta a b c d = 0) ∧ generalDelta a b c d < 0) := by
  have hdep := depressedCubic_trichotomy_exclusive (generalDepressedP a b c)
    (generalDepressedQ a b c d)
  simp only [← generalDelta_eq_depressedDelta, ← generalDepressedP_eq_zero_iff ha.ne',
    ← generalDepressedP_neg_iff ha] at hdep
  exact hdep

/-- Root-set trichotomy for the general cubic, including root-multiplicity
classification (`RealCubicOneRoot`, `RealCubicTwoRoots`, `RealCubicThreeRoots`):
1. `b^2 = 3*a*c ∨ 0 < Δ`: `f` has exactly one real root `x₀ + u₊ + u₋`;
2. `b^2 > 3*a*c ∧ Δ = 0`: `f` has two distinct real roots `x₀ + 3q/p = x₀ + 2(-q/2)^(1/3)` and
   `x₀ - 3q/(2p) = x₀ - (-q/2)^(1/3)`;
3. `Δ < 0`: `b^2 > 3*a*c` and `f` has three distinct simple real roots `r₁ < r₂ < r₀` given by
   `generalTrigRoot`. -/
theorem generalCubic_trichotomy_rootSet {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    ((b ^ 2 = 3 * a * c ∨ 0 < generalDelta a b c d) →
        {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
          {generalInflection a b +
            cardanoUPos (generalDepressedP a b c) (generalDepressedQ a b c d) +
            cardanoUNeg (generalDepressedP a b c) (generalDepressedQ a b c d)} ∧
          RealCubicOneRoot a b c d) ∧
      ((3 * a * c < b ^ 2 ∧ generalDelta a b c d = 0) →
        generalInflection a b + 3 * generalDepressedQ a b c d / generalDepressedP a b c =
            generalInflection a b + 2 * Real.signedCbrt (-generalDepressedQ a b c d / 2) ∧
          generalInflection a b - 3 * generalDepressedQ a b c d / (2 * generalDepressedP a b c) =
            generalInflection a b - Real.signedCbrt (-generalDepressedQ a b c d / 2) ∧
          generalInflection a b + 3 * generalDepressedQ a b c d / generalDepressedP a b c ≠
            generalInflection a b - 3 * generalDepressedQ a b c d /
              (2 * generalDepressedP a b c) ∧
          {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
            {generalInflection a b + 3 * generalDepressedQ a b c d / generalDepressedP a b c,
              generalInflection a b -
                3 * generalDepressedQ a b c d / (2 * generalDepressedP a b c)} ∧
          RealCubicTwoRoots a b c d) ∧
      (generalDelta a b c d < 0 →
        3 * a * c < b ^ 2 ∧
          generalTrigRoot a b c d 1 < generalTrigRoot a b c d 2 ∧
          generalTrigRoot a b c d 2 < generalTrigRoot a b c d 0 ∧
          {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
            {generalTrigRoot a b c d 1, generalTrigRoot a b c d 2, generalTrigRoot a b c d 0} ∧
          RealCubicThreeRoots a b c d) := by
  classical
  set x₀ := generalInflection a b
  set p := generalDepressedP a b c
  set q := generalDepressedQ a b c d
  have hdep := depressedCubic_trichotomy_rootSet p q
  refine ⟨?_, ?_, ?_⟩
  · rintro (hb | hΔ)
    · have hp : p = 0 := (generalDepressedP_eq_zero_iff ha.ne' b c).mp hb
      have hset_g := hdep.1 (Or.inl hp)
      have hset_f : {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
          {x₀ + cardanoUPos p q + cardanoUNeg p q} := by
        rw [generalCubic_rootSet_eq_image ha.ne' b c d, hset_g]
        ext x
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨z, rfl, rfl⟩; ring
        · rintro rfl; exact ⟨cardanoUPos p q + cardanoUNeg p q, rfl, by ring⟩
      have hncard : {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 1 := by
        have hset' : {x : ℝ | (cubicPoly a b c d).IsRoot x} =
            {x₀ + cardanoUPos p q + cardanoUNeg p q} := by
          simpa only [IsRoot, eval_cubicPoly, evalCubic_apply] using hset_f
        rw [hset', Set.ncard_singleton]
      exact ⟨hset_f, (realCubic_ncard_isRoot_eq_one_iff ha.ne').mp hncard⟩
    · have hΔ' : 0 < depressedDelta p q := by simpa [generalDelta_eq_depressedDelta] using hΔ
      have hset_g := hdep.1 (Or.inr hΔ')
      have hset_f : {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
          {x₀ + cardanoUPos p q + cardanoUNeg p q} := by
        rw [generalCubic_rootSet_eq_image ha.ne' b c d, hset_g]
        ext x
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨z, rfl, rfl⟩; ring
        · rintro rfl; exact ⟨cardanoUPos p q + cardanoUNeg p q, rfl, by ring⟩
      have hncard : {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 1 := by
        have hset' : {x : ℝ | (cubicPoly a b c d).IsRoot x} =
            {x₀ + cardanoUPos p q + cardanoUNeg p q} := by
          simpa only [IsRoot, eval_cubicPoly, evalCubic_apply] using hset_f
        rw [hset', Set.ncard_singleton]
      exact ⟨hset_f, (realCubic_ncard_isRoot_eq_one_iff ha.ne').mp hncard⟩
  · rintro ⟨hb, hΔ⟩
    rcases generalCubic_case1b ha hb hΔ with
      ⟨h1, _, h2, _, hne, _, _, _, hset_f, _⟩
    have hncard : {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 2 := by
      have hset' : {x : ℝ | (cubicPoly a b c d).IsRoot x} =
          ({x₀ + 3 * q / p, x₀ - 3 * q / (2 * p)} : Finset ℝ) := by
        rw [show {x : ℝ | (cubicPoly a b c d).IsRoot x} =
            {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} by
          simp only [IsRoot, eval_cubicPoly, evalCubic_apply]]
        rw [hset_f]
        ext x
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        rfl
      rw [hset', Set.ncard_coe_finset, Finset.card_pair hne]
    exact ⟨h1, h2, hne, hset_f, (realCubic_ncard_isRoot_eq_two_iff ha.ne').mp hncard⟩
  · intro hΔ
    have hΔ' : depressedDelta p q < 0 := by simpa [generalDelta_eq_depressedDelta] using hΔ
    rcases hdep.2.2 hΔ' with ⟨hp, _, _, _⟩
    have hb : 3 * a * c < b ^ 2 := (generalDepressedP_neg_iff ha b c).mpr hp
    rcases generalCubic_case1c ha hb hΔ with
      ⟨_, hr1_lt, hx1_lt, hr2_lt, hx2_lt, _, _, _, _, _, _, _, _, _, hset_f, _⟩
    have h12 : generalTrigRoot a b c d 1 < generalTrigRoot a b c d 2 := hr1_lt.trans hx1_lt
    have h20 : generalTrigRoot a b c d 2 < generalTrigRoot a b c d 0 := hr2_lt.trans hx2_lt
    have h10 : generalTrigRoot a b c d 1 < generalTrigRoot a b c d 0 := h12.trans h20
    have hncard : {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 3 := by
      have hset' : {x : ℝ | (cubicPoly a b c d).IsRoot x} =
          ({generalTrigRoot a b c d 1, generalTrigRoot a b c d 2,
              generalTrigRoot a b c d 0} : Finset ℝ) := by
        rw [show {x : ℝ | (cubicPoly a b c d).IsRoot x} =
            {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} by
          simp only [IsRoot, eval_cubicPoly, evalCubic_apply]]
        rw [hset_f]
        ext x
        simp
      rw [hset', Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_pair h20.ne]
      simp [h12.ne, h10.ne]
    exact ⟨hb, h12, h20, hset_f, (realCubic_ncard_isRoot_eq_three_iff ha.ne').mp hncard⟩

/-! ### Non-vacuity examples across all regimes (`a > 0`, `b ≠ 0`) -/

/-- Non-vacuity example for Case 2 (`b^2 = 3*a*c`, `q = 0`, triple root):
for `2*x^3 - 6*x^2 + 6*x - 2 = 2*(x - 1)^3`, `x₀ = 1` is a triple root. -/
example :
    ((0 : ℝ) < 2 ∧ (-6 : ℝ) ^ 2 = 3 * 2 * 6) ∧
      {x : ℝ | (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 6 * x + (-2) = 0} = {1} ∧
      IsTripleRoot (cubicPoly (2 : ℝ) (-6) 6 (-2)) 1 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (-6 : ℝ) ^ 2 = 3 * 2 * 6 := by norm_num
  have hx0 : generalInflection 2 (-6) = 1 := by rw [generalInflection_def]; norm_num
  have hq : generalDepressedQ 2 (-6) 6 (-2) = 0 := by rw [generalDepressedQ_def]; norm_num
  have hcase := generalCubic_case2 ha hb (-2)
  have htrip := (hcase.2.2.2.2.1 hq).1
  have hroot := hcase.2.2.2.1
  have hr : generalInflection 2 (-6) + Real.signedCbrt (-generalDepressedQ 2 (-6) 6 (-2)) = 1 := by
    rw [hx0, hq, neg_zero, Real.signedCbrt_zero, add_zero]
  refine ⟨⟨ha, hb⟩, ?_, ?_⟩
  · ext x
    rw [Set.mem_ofPred_eq, hroot x, hr, Set.mem_singleton_iff]
  · rwa [hr] at htrip

/-- Non-vacuity example for Case 2 (`b^2 = 3*a*c`, `q ≠ 0`, simple root + conjugate pair):
for `2*x^3 - 6*x^2 + 6*x - 18 = 2*((x - 1)^3 - 8)`, `x = 3` is the unique simple real root. -/
example :
    ((-6 : ℝ) ^ 2 = 3 * 2 * 6 ∨ 0 < generalDelta 2 (-6) 6 (-18)) ∧
      {x : ℝ | (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 6 * x + (-18) = 0} = {3} ∧
      IsSimpleRoot (cubicPoly (2 : ℝ) (-6) 6 (-18)) 3 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (-6 : ℝ) ^ 2 = 3 * 2 * 6 := by norm_num
  have hx0 : generalInflection 2 (-6) = 1 := by rw [generalInflection_def]; norm_num
  have hq : generalDepressedQ 2 (-6) 6 (-18) = -8 := by rw [generalDepressedQ_def]; norm_num
  have hcase := generalCubic_case2 ha hb (-18)
  have hsimple := (hcase.2.2.2.2.2 (by rw [hq]; norm_num)).1
  have hroot := hcase.2.2.2.1
  have hr : generalInflection 2 (-6) + Real.signedCbrt (-generalDepressedQ 2 (-6) 6 (-18)) = 3 := by
    rw [hx0, hq, show -(-8 : ℝ) = 2 ^ 3 by norm_num, Real.signedCbrt_cube]
    norm_num
  refine ⟨Or.inl hb, ?_, ?_⟩
  · ext x
    rw [Set.mem_ofPred_eq, hroot x, hr, Set.mem_singleton_iff]
  · rwa [hr] at hsimple

/-- Non-vacuity example for Case 1(a) (`b^2 > 3*a*c` and `0 < Δ`):
for `2*x^3 - 6*x^2 - 4 = 2*((x - 1)^3 - 3*(x - 1) - 4)`, `Δ = 3 > 0` and
`1 + u₊ + u₋` is the unique simple real root. -/
example :
    (3 * (2 : ℝ) * 0 < (-6) ^ 2 ∧ 0 < generalDelta 2 (-6) 0 (-4)) ∧
      {x : ℝ | (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 0 * x + (-4) = 0} =
        {1 + cardanoUPos (-3) (-4) + cardanoUNeg (-3) (-4)} ∧
      RealCubicOneRoot 2 (-6) 0 (-4) := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : 3 * (2 : ℝ) * 0 < (-6) ^ 2 := by norm_num
  have hx0 : generalInflection 2 (-6) = 1 := by rw [generalInflection_def]; norm_num
  have hp : generalDepressedP 2 (-6) 0 = -3 := by rw [generalDepressedP_def]; norm_num
  have hq : generalDepressedQ 2 (-6) 0 (-4) = -4 := by rw [generalDepressedQ_def]; norm_num
  have hΔ : 0 < generalDelta 2 (-6) 0 (-4) := by
    rw [generalDelta_def, hp, hq]
    norm_num
  obtain ⟨hset, h1⟩ := (generalCubic_trichotomy_rootSet ha (-6) 0 (-4)).1 (Or.inr hΔ)
  rw [hx0, hp, hq] at hset
  exact ⟨⟨hb, hΔ⟩, hset, h1⟩

/-- Non-vacuity example for Case 3 (`b^2 < 3*a*c`, so `0 < p` and `0 < Δ`):
for `2*x^3 - 6*x^2 + 12*x - 16 = 2*((x - 1)^3 + 3*(x - 1) - 4)`, `f` is strictly increasing
with unique simple real root `1 + cardanoUPos 3 (-4) + cardanoUNeg 3 (-4)`. -/
example :
    ((-6 : ℝ) ^ 2 < 3 * (2 : ℝ) * 12 ∧ 0 < generalDelta 2 (-6) 12 (-16)) ∧
      StrictMono (fun x : ℝ ↦ (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 12 * x + (-16)) ∧
      {x : ℝ | (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 12 * x + (-16) = 0} =
        {1 + cardanoUPos 3 (-4) + cardanoUNeg 3 (-4)} := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (-6 : ℝ) ^ 2 < 3 * (2 : ℝ) * 12 := by norm_num
  have hx0 : generalInflection 2 (-6) = 1 := by rw [generalInflection_def]; norm_num
  have hp : generalDepressedP 2 (-6) 12 = 3 := by rw [generalDepressedP_def]; norm_num
  have hq : generalDepressedQ 2 (-6) 12 (-16) = -4 := by rw [generalDepressedQ_def]; norm_num
  have hcase := generalCubic_case3 ha hb (-16)
  have hΔ := hcase.2.2.2.1
  have hmono := hcase.2.2.1
  obtain ⟨hset, _⟩ := (generalCubic_trichotomy_rootSet ha (-6) 12 (-16)).1 (Or.inr hΔ)
  rw [hx0, hp, hq] at hset
  exact ⟨⟨hb, hΔ⟩, hmono, hset⟩

/-- Non-vacuity example for Case 1(b) (`b^2 > 3*a*c` and `Δ = 0`):
for `2*x^3 - 6*x^2 + 8 = 2*(x + 1)*(x - 2)^2`, `Δ = 0`, `-1` is a simple root, and `2` is a
double root. -/
example :
    ((3 * (2 : ℝ) * 0 < (-6) ^ 2 ∧ generalDelta 2 (-6) 0 8 = 0) ∧
      {x : ℝ | (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 0 * x + 8 = 0} = {-1, 2}) ∧
      IsSimpleRoot (cubicPoly (2 : ℝ) (-6) 0 8) (-1) ∧
      IsDoubleRoot (cubicPoly (2 : ℝ) (-6) 0 8) 2 ∧
      RealCubicTwoRoots 2 (-6) 0 8 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : 3 * (2 : ℝ) * 0 < (-6) ^ 2 := by norm_num
  have hx0 : generalInflection 2 (-6) = 1 := by rw [generalInflection_def]; norm_num
  have hp : generalDepressedP 2 (-6) 0 = -3 := by rw [generalDepressedP_def]; norm_num
  have hq : generalDepressedQ 2 (-6) 0 8 = 2 := by rw [generalDepressedQ_def]; norm_num
  have hΔ : generalDelta 2 (-6) 0 8 = 0 := by rw [generalDelta_def, hp, hq]; norm_num
  have hcase := generalCubic_case1b ha hb hΔ
  have hset := hcase.2.2.2.2.2.2.2.2.1
  have hsimp := hcase.2.2.2.2.2.1
  have hdbl := hcase.2.2.2.2.2.2.2.1
  have h1 : generalInflection 2 (-6) +
      3 * generalDepressedQ 2 (-6) 0 8 / generalDepressedP 2 (-6) 0 = -1 := by
    rw [hx0, hp, hq]; norm_num
  have h2 : generalInflection 2 (-6) -
      3 * generalDepressedQ 2 (-6) 0 8 / (2 * generalDepressedP 2 (-6) 0) = 2 := by
    rw [hx0, hp, hq]; norm_num
  rw [h1] at hset hsimp
  rw [h2] at hset hdbl
  have htwo := ((generalCubic_trichotomy_rootSet ha (-6) 0 8).2.1 ⟨hb, hΔ⟩).2.2.2.2
  exact ⟨⟨⟨hb, hΔ⟩, hset⟩, hsimp, hdbl, htwo⟩

/-- Non-vacuity example for Case 1(c) (`Δ < 0`):
for `2*x^3 - 6*x^2 + 4 = 2*((x - 1)^3 - 3*(x - 1))`, `Δ = -1 < 0` and the exact real root set
is `{1 - √3, 1, 1 + √3}`. -/
example :
    generalDelta 2 (-6) 0 4 < 0 ∧
      {x : ℝ | (2 : ℝ) * x ^ 3 + (-6) * x ^ 2 + 0 * x + 4 = 0} = {1 - √3, 1, 1 + √3} ∧
      RealCubicThreeRoots 2 (-6) 0 4 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hx0 : generalInflection 2 (-6) = 1 := by rw [generalInflection_def]; norm_num
  have hp : generalDepressedP 2 (-6) 0 = -3 := by rw [generalDepressedP_def]; norm_num
  have hq : generalDepressedQ 2 (-6) 0 4 = 0 := by rw [generalDepressedQ_def]; norm_num
  have hΔ : generalDelta 2 (-6) 0 4 < 0 := by rw [generalDelta_def, hp, hq]; norm_num
  have hθ : depressedTrigAngle (-3) 0 = Real.pi / 2 := by
    rw [depressedTrigAngle_def]
    simp
  have hr1 : generalTrigRoot 2 (-6) 0 4 1 = 1 - √3 := by
    rw [generalTrigRoot_def, hx0, hp, hq, depressedTrigRoot_def, hθ, show -(-3 : ℝ) / 3 = 1 by
        norm_num, Real.one_rpow]
    have hang : (Real.pi / 2 + 2 * (1 : ℕ) * Real.pi) / 3 = Real.pi - Real.pi / 6 := by
      push_cast; ring
    rw [hang, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  have hr2 : generalTrigRoot 2 (-6) 0 4 2 = 1 := by
    rw [generalTrigRoot_def, hx0, hp, hq, depressedTrigRoot_def, hθ, show -(-3 : ℝ) / 3 = 1 by
        norm_num, Real.one_rpow]
    have hang : (Real.pi / 2 + 2 * (2 : ℕ) * Real.pi) / 3 = Real.pi / 2 + Real.pi := by
      push_cast; ring
    rw [hang, Real.cos_add_pi, Real.cos_pi_div_two]; ring
  have hr0 : generalTrigRoot 2 (-6) 0 4 0 = 1 + √3 := by
    rw [generalTrigRoot_def, hx0, hp, hq, depressedTrigRoot_def, hθ, show -(-3 : ℝ) / 3 = 1 by
        norm_num, Real.one_rpow]
    have hang : (Real.pi / 2 + 2 * (0 : ℕ) * Real.pi) / 3 = Real.pi / 6 := by
      push_cast; ring
    rw [hang, Real.cos_pi_div_six]; ring
  obtain ⟨_, _, _, hset, hthree⟩ := (generalCubic_trichotomy_rootSet ha (-6) 0 4).2.2 hΔ
  rw [hr1, hr2, hr0] at hset
  exact ⟨hΔ, hset, hthree⟩

end Papers.arxiv_2302_10731

end
