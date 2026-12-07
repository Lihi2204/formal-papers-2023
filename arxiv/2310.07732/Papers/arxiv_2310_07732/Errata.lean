module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, Mark Curiel, "The tropical
   polytope is the set of all weighted tropical Fermat-Weber points", arXiv:2310.07732v2,
   https://arxiv.org/abs/2310.07732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Hypersurface.CayleySubdivision
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Papers.arxiv_2310_07732.Defs
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Formalization Notes on Statement Formulas in `arXiv:2310.07732v2`

Genuine-carrier counterexamples (under standard Lean axioms) for three compiled-formula
discrepancies in Shelby Cox and Mark Curiel, *The tropical polytope is the set of all weighted
tropical Fermat–Weber points* (`arXiv:2310.07732v2`):

1. **`defn:f-V-w` vs. `prop:trop-sig`**: `defn:f-V-w` displays $\bigoplus_i f_{v_i}^{\odot w_i}$
   (`literalOplusFWSignomialFun`) instead of $\bigodot_i f_{v_i}^{\odot w_i}$
   (`weightedFWSignomialFun`), refuting minimizer equivalence on `runningExData`.
2. **`ex:running-ex` and `fig:tropVf`**: the six-term display prints $x_1^{2/3} x_3^{1/3}$ and
   $\frac{2}{3}\odot x_2^{2/3}x_3^{2/3}$; `literalRunningExSixTermPoly` fails homogeneity and
   disagrees with `weightedFWSignomialFun` on $H_0$ at $(-6,3,3)$ and $(2,-3,1)$.
3. **`thm:cayley-trick`**: the statement writes $\bigodot_i f_i$ instead of
   $\bigodot_i f_i^{\odot w_i}$, yielding disjoint Newton polytopes and distinct dual subdivisions
   even after uniform $1/2$ rescaling.

## Main declarations
- `Papers.arxiv_2310_07732.literalOplusFWSignomialFun`,
  `Papers.arxiv_2310_07732.erratum_defn_fVw_oplus_refutes_prop_trop_sig`,
  `Papers.arxiv_2310_07732.erratum_fermatWeberSet_ne_literalOplus_minimizers`
- `Papers.arxiv_2310_07732.literalRunningExSixTermFun`,
  `Papers.arxiv_2310_07732.literalRunningExSixTermPoly`,
  `Papers.arxiv_2310_07732.erratum_runningEx_not_isHomogeneous_one`,
  `Papers.arxiv_2310_07732.erratum_runningEx_six_term_ne_on_zeroSumHyperplane`
- `Papers.arxiv_2310_07732.runningExLinearForms`,
  `Papers.arxiv_2310_07732.erratum_cayley_trick_unweighted_disjoint`,
  `Papers.arxiv_2310_07732.erratum_cayley_trick_uniform_rescaled_ne`

## Source correspondence
- `defn:f-V-w` (`main.tex` line 123), `prop:trop-sig` (`main.tex` lines 126–148),
  `ex:running-ex` (`main.tex` line 167), `fig:tropVf` (`main.tex` line 214),
  `thm:cayley-trick` (`main.tex` line 268).

## Formalization Notes
Formalizes counterexamples for the three discrepancies above; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_07732

open TropicalPolynomial

/-! ### 1. Tropical sum vs. tropical product in `defn:f-V-w` and `prop:trop-sig` -/

/-- Literal tropical-sum expression $\bigoplus_{i=1}^m f_{v_i}^{\odot w_i}(x)$ printed in
`defn:f-V-w`. -/
noncomputable def literalOplusFWSignomialFun {m n : ℕ} (hm : 0 < m)
    (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun i ↦ ((tropLinearForm (V i)).rpow (w i)).eval x

/-- Defining formula for `literalOplusFWSignomialFun`. -/
lemma literalOplusFWSignomialFun_def {m n : ℕ} (hm : 0 < m)
    (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ) :
    literalOplusFWSignomialFun hm V w = fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun i ↦ ((tropLinearForm (V i)).rpow (w i)).eval x := by rfl

/-- Evaluation formula for `literalOplusFWSignomialFun`. -/
@[simp, grind =] lemma literalOplusFWSignomialFun_apply {m n : ℕ} (hm : 0 < m)
    (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (x : Fin n → ℝ) :
    literalOplusFWSignomialFun hm V w x = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun i ↦ ((tropLinearForm (V i)).rpow (w i)).eval x := by rfl

/-- For $w_i \ge 0$, `literalOplusFWSignomialFun` equals $\max_i w_i f_{v_i}(x)$. -/
theorem literalOplusFWSignomialFun_eq_sup'_mul {m n : ℕ} (hm : 0 < m)
    (V : Fin m → Fin n → ℝ) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    literalOplusFWSignomialFun hm V w x =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ w i * (tropLinearForm (V i)).eval x :=
  Finset.sup'_congr ⟨⟨0, hm⟩, Finset.mem_univ _⟩ rfl fun i _ ↦
    (tropLinearForm (V i)).eval_rpow_of_nonneg (hw i) x

private lemma literalOplus_runningEx_eq (x : Fin 3 → ℝ) :
    literalOplusFWSignomialFun (by decide) runningExData runningExWeights x =
      max ((1 / 3 : ℝ) * max (x 0) (max (x 1) (x 2)))
        ((2 / 3 : ℝ) * max (x 0 - 1) (max (x 1 + 1) (x 2))) := by
  have sup2 (f : Fin 2 → ℝ) :
      Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ f = max (f 0) (f 1) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  have sup3 (f : Fin 3 → ℝ) :
      Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ f = max (f 0) (max (f 1) (f 2)) :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0))
        (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2))))
  obtain ⟨hw_pos, _⟩ := isWeightVector_iff.mp isWeightVector_runningExWeights
  rw [literalOplusFWSignomialFun_eq_sup'_mul (by decide) runningExData (fun i ↦ (hw_pos i).le) x,
    sup2]
  simp only [eval_tropLinearForm (by decide : 0 < 3), sup3, runningExData_def,
    runningExWeights_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero, sub_neg_eq_add]

/-- Counterexample for `defn:f-V-w` vs. `prop:trop-sig`: on `runningExData` and `runningExWeights`,
$(1, -1, 0) \in H_0$ projects to a Fermat–Weber point with minimum `weightedFWSignomialFun` value
$1/3$ over $H_0$, yet $(3/5, -3/5, 0) \in H_0$ achieves `literalOplusFWSignomialFun` value
$4/15 < 1/3$. -/
theorem erratum_defn_fVw_oplus_refutes_prop_trop_sig :
    (∀ i, runningExData i ∈ Convexity.zeroSumHyperplane (Fin 3)) ∧
      IsWeightVector runningExWeights ∧
      (![1, -1, 0] : Fin 3 → ℝ) ∈ Convexity.zeroSumHyperplane (Fin 3) ∧
      toTropProjTorus 3 (![1, -1, 0] : Fin 3 → ℝ) ∈
        fermatWeberSet (fun i ↦ toTropProjTorus 3 (runningExData i)) runningExWeights ∧
      weightedFWSignomialFun runningExData runningExWeights ![1, -1, 0] = 1 / 3 ∧
      (∀ z ∈ Convexity.zeroSumHyperplane (Fin 3),
        1 / 3 ≤ weightedFWSignomialFun runningExData runningExWeights z) ∧
      (![3 / 5, -3 / 5, 0] : Fin 3 → ℝ) ∈ Convexity.zeroSumHyperplane (Fin 3) ∧
      literalOplusFWSignomialFun (by decide) runningExData runningExWeights ![1, -1, 0] = 1 / 3 ∧
      literalOplusFWSignomialFun (by decide) runningExData runningExWeights ![3 / 5, -3 / 5, 0] =
        4 / 15 ∧
      literalOplusFWSignomialFun (by decide) runningExData runningExWeights ![3 / 5, -3 / 5, 0] <
        literalOplusFWSignomialFun (by decide) runningExData runningExWeights ![1, -1, 0] := by
  have hx0 : (![1, -1, 0] : Fin 3 → ℝ) ∈ Convexity.zeroSumHyperplane (Fin 3) := by
    rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num
  have hy0 : (![3 / 5, -3 / 5, 0] : Fin 3 → ℝ) ∈ Convexity.zeroSumHyperplane (Fin 3) := by
    rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num
  have hval_x0 : weightedFWSignomialFun runningExData runningExWeights ![1, -1, 0] = 1 / 3 := by
    rw [weightedFWSignomialFun_runningEx]; norm_num
  have hmin (z : Fin 3 → ℝ) (hz : z ∈ Convexity.zeroSumHyperplane (Fin 3)) :
      1 / 3 ≤ weightedFWSignomialFun runningExData runningExWeights z := by
    have hsum : z 0 + z 1 + z 2 = 0 := by
      simpa [Fin.sum_univ_three] using Convexity.mem_zeroSumHyperplane.mp hz
    have ht2 : (2 / 3 : ℝ) + (1 / 3 : ℝ) * z 0 + (2 / 3 : ℝ) * z 1 ≤
        weightedFWSignomialFun runningExData runningExWeights z := by
      rw [weightedFWSignomialFun_runningEx]; exact le_max_of_le_right (le_max_left _ _)
    have ht3 : (1 / 3 : ℝ) * z 0 + (2 / 3 : ℝ) * z 2 ≤
        weightedFWSignomialFun runningExData runningExWeights z := by
      rw [weightedFWSignomialFun_runningEx]
      exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    linarith
  have hfw := (prop_trop_sig (by decide) (by decide)
    (fun i ↦ ⟨runningExData i, runningExData_mem_zeroSumHyperplane i⟩)
    runningExWeights hx0).mpr fun z hz ↦ hval_x0.le.trans (hmin z hz)
  have hop_x0 : literalOplusFWSignomialFun (by decide) runningExData runningExWeights ![1, -1, 0] =
      1 / 3 := by rw [literalOplus_runningEx_eq]; norm_num
  have hop_y0 : literalOplusFWSignomialFun (by decide) runningExData runningExWeights
      ![3 / 5, -3 / 5, 0] = 4 / 15 := by rw [literalOplus_runningEx_eq]; norm_num
  exact ⟨runningExData_mem_zeroSumHyperplane, isWeightVector_runningExWeights, hx0, hfw, hval_x0,
    hmin, hy0, hop_x0, hop_y0, by rw [hop_y0, hop_x0]; norm_num⟩

/-- The zero-sum representatives of `fermatWeberSet` for `runningExData` and `runningExWeights`
do not coincide with the minimizers of `literalOplusFWSignomialFun` over
`Convexity.zeroSumHyperplane (Fin 3)`. -/
theorem erratum_fermatWeberSet_ne_literalOplus_minimizers :
    {x : Fin 3 → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin 3) ∧ toTropProjTorus 3 x ∈
      fermatWeberSet (fun i ↦ toTropProjTorus 3 (runningExData i)) runningExWeights} ≠
      {x : Fin 3 → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin 3) ∧
        ∀ y ∈ Convexity.zeroSumHyperplane (Fin 3),
          literalOplusFWSignomialFun (by decide) runningExData runningExWeights x ≤
            literalOplusFWSignomialFun (by decide) runningExData runningExWeights y} := by
  obtain ⟨_, _, hx0, hfw, _, _, hy0, _, _, hlt⟩ := erratum_defn_fVw_oplus_refutes_prop_trop_sig
  intro heq
  exact not_le_of_gt hlt (((Set.ext_iff.mp heq ![1, -1, 0]).mp ⟨hx0, hfw⟩).2 _ hy0)

/-! ### 2. Exponent swaps in the simplified six-term formula of `ex:running-ex` and `fig:tropVf` -/

/-- Literal six-term max-plus formula printed at the end of `ex:running-ex` and in `fig:tropVf`. -/
noncomputable def literalRunningExSixTermFun (x : Fin 3 → ℝ) : ℝ :=
  max (-(2 / 3 : ℝ) + x 0) (max ((2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1)
    (max ((2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 2) (max ((2 / 3 : ℝ) + x 1)
      (max ((2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (2 / 3 : ℝ) * x 2) (x 2)))))

/-- Defining formula for `literalRunningExSixTermFun`. -/
lemma literalRunningExSixTermFun_def :
    literalRunningExSixTermFun = fun x ↦
      max (-(2 / 3 : ℝ) + x 0) (max ((2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1)
        (max ((2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 2) (max ((2 / 3 : ℝ) + x 1)
          (max ((2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (2 / 3 : ℝ) * x 2) (x 2))))) := by rfl

/-- Evaluation formula for `literalRunningExSixTermFun`. -/
@[simp, grind =] lemma literalRunningExSixTermFun_apply (x : Fin 3 → ℝ) :
    literalRunningExSixTermFun x =
      max (-(2 / 3 : ℝ) + x 0) (max ((2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1)
        (max ((2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 2) (max ((2 / 3 : ℝ) + x 1)
          (max ((2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (2 / 3 : ℝ) * x 2) (x 2))))) := by rfl

private noncomputable def literalRunningExExps : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0] | 1 => ![1 / 3, 2 / 3, 0] | 2 => ![2 / 3, 0, 1 / 3]
  | 3 => ![0, 1, 0] | 4 => ![0, 2 / 3, 2 / 3] | 5 => ![0, 0, 1]

private noncomputable def literalRunningExCoeffs : Fin 6 → ℝ
  | 0 => -(2 / 3) | 1 => 2 / 3 | 2 => 0 | 3 => 2 / 3 | 4 => 2 / 3 | 5 => 0

/-- Support-indexed `TropicalPolynomial 3` with the exact six exponent vectors and coefficients
printed in the simplified display of `ex:running-ex` and `fig:tropVf`. -/
noncomputable def literalRunningExSixTermPoly : TropicalPolynomial 3 where
  support := by classical exact Finset.univ.image literalRunningExExps
  coeff w := by
    classical exact if h : ∃ i : Fin 6, literalRunningExExps i = w
      then literalRunningExCoeffs (Classical.choose h) else 0

private lemma coeff_literalRunningExSixTermPoly (i : Fin 6) :
    literalRunningExSixTermPoly.coeff (literalRunningExExps i) = literalRunningExCoeffs i := by
  classical
  have hinj : Function.Injective literalRunningExExps := fun a b h ↦ by
    have h01 := (⟨congrFun h 0, congrFun h 1⟩ :
      literalRunningExExps a 0 = _ ∧ literalRunningExExps a 1 = _)
    fin_cases a <;> fin_cases b
    all_goals first | rfl |
      (simp only [literalRunningExExps, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01; norm_num at h01)
  have hex : ∃ k : Fin 6, literalRunningExExps k = literalRunningExExps i := ⟨i, rfl⟩
  simp only [literalRunningExSixTermPoly, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg literalRunningExCoeffs (hinj (Classical.choose_spec hex))

/-- Explicit support set of `literalRunningExSixTermPoly`. -/
theorem support_literalRunningExSixTermPoly :
    (literalRunningExSixTermPoly.support : Set (Fin 3 → ℝ)) =
      {![1, 0, 0], ![1 / 3, 2 / 3, 0], ![2 / 3, 0, 1 / 3],
       ![0, 1, 0], ![0, 2 / 3, 2 / 3], ![0, 0, 1]} := by
  classical ext a
  simp only [literalRunningExSixTermPoly, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
    true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [literalRunningExExps], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- Tropical evaluation of `literalRunningExSixTermPoly` agrees pointwise with
`literalRunningExSixTermFun`. -/
theorem eval_literalRunningExSixTermPoly (x : Fin 3 → ℝ) :
    literalRunningExSixTermPoly.eval x = literalRunningExSixTermFun x := by
  classical
  have hne : literalRunningExSixTermPoly.support.Nonempty :=
    ⟨literalRunningExExps 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [eval_eq_sup' hne, literalRunningExSixTermFun_apply]
  set S := literalRunningExSixTermPoly.support.sup' hne
    fun w ↦ literalRunningExSixTermPoly.coeff w + dotProduct x w
  refine le_antisymm (Finset.sup'_le hne _ fun w hw ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw; rw [coeff_literalRunningExSixTermPoly]
    fin_cases i <;>
      { simp only [literalRunningExCoeffs, literalRunningExExps, dotProduct, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, le_max_iff]
        first | left; linarith | right; left; linarith | right; right; left; linarith |
          right; right; right; left; linarith | right; right; right; right; left; linarith |
          right; right; right; right; right; linarith }
  · have hle (i : Fin 6) : literalRunningExCoeffs i + dotProduct x (literalRunningExExps i) ≤ S :=
      coeff_literalRunningExSixTermPoly i ▸ Finset.le_sup'
        (fun w ↦ literalRunningExSixTermPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    simp only [literalRunningExCoeffs, literalRunningExExps, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2 h3 h4 h5
    simp only [max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `literalRunningExSixTermPoly` is not homogeneous of any degree $d \in \mathbb{R}$. -/
theorem erratum_runningEx_not_isHomogeneous (d : ℝ) :
    ¬ literalRunningExSixTermPoly.IsHomogeneous d := by
  rw [isHomogeneous_iff]; intro h
  have h0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ literalRunningExSixTermPoly.support := by
    rw [← Finset.mem_coe, support_literalRunningExSixTermPoly]; simp
  have h4 : (![0, 2 / 3, 2 / 3] : Fin 3 → ℝ) ∈ literalRunningExSixTermPoly.support := by
    rw [← Finset.mem_coe, support_literalRunningExSixTermPoly]; simp
  have hs0 := h ![1, 0, 0] h0; have hs4 := h ![0, 2 / 3, 2 / 3] h4
  rw [Fin.sum_univ_three] at hs0 hs4; norm_num at hs0 hs4; linarith

/-- `literalRunningExSixTermPoly` is not homogeneous of degree $1$. -/
theorem erratum_runningEx_not_isHomogeneous_one :
    ¬ literalRunningExSixTermPoly.IsHomogeneous 1 :=
  erratum_runningEx_not_isHomogeneous 1

/-- On `Convexity.zeroSumHyperplane (Fin 3)`, `literalRunningExSixTermFun` disagrees with
`weightedFWSignomialFun runningExData runningExWeights` at $(-6, 3, 3)$ ($14/3 \ne 11/3$) and at
$(2, -3, 1)$ ($5/3 \ne 4/3$). -/
theorem erratum_runningEx_six_term_ne_on_zeroSumHyperplane :
    (![-6, 3, 3] : Fin 3 → ℝ) ∈ Convexity.zeroSumHyperplane (Fin 3) ∧
      literalRunningExSixTermFun ![-6, 3, 3] = 14 / 3 ∧
      weightedFWSignomialFun runningExData runningExWeights ![-6, 3, 3] = 11 / 3 ∧
      literalRunningExSixTermFun ![-6, 3, 3] ≠
        weightedFWSignomialFun runningExData runningExWeights ![-6, 3, 3] ∧
      (![2, -3, 1] : Fin 3 → ℝ) ∈ Convexity.zeroSumHyperplane (Fin 3) ∧
      literalRunningExSixTermFun ![2, -3, 1] = 5 / 3 ∧
      weightedFWSignomialFun runningExData runningExWeights ![2, -3, 1] = 4 / 3 ∧
      literalRunningExSixTermFun ![2, -3, 1] ≠
        weightedFWSignomialFun runningExData runningExWeights ![2, -3, 1] := by
  have hl1 : literalRunningExSixTermFun ![-6, 3, 3] = 14 / 3 := by
    rw [literalRunningExSixTermFun_apply]; norm_num
  have hw1 : weightedFWSignomialFun runningExData runningExWeights ![-6, 3, 3] = 11 / 3 := by
    rw [weightedFWSignomialFun_runningEx]; norm_num
  have hl2 : literalRunningExSixTermFun ![2, -3, 1] = 5 / 3 := by
    rw [literalRunningExSixTermFun_apply]; norm_num
  have hw2 : weightedFWSignomialFun runningExData runningExWeights ![2, -3, 1] = 4 / 3 := by
    rw [weightedFWSignomialFun_runningEx]; norm_num
  refine ⟨by rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num, hl1, hw1,
    by rw [hl1, hw1]; norm_num,
    by rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num,
    hl2, hw2, by rw [hl2, hw2]; norm_num⟩

/-! ### 3. Unweighted vs. weighted tropical product in `thm:cayley-trick` -/

/-- Pair of integer-exponent, degree-$1$ homogeneous tropical linear forms for `runningExData`. -/
noncomputable def runningExLinearForms : Fin 2 → TropicalPolynomial 3 :=
  fun i ↦ tropLinearForm (runningExData i)

/-- Defining formula for `runningExLinearForms`. -/
lemma runningExLinearForms_def :
    runningExLinearForms = fun i ↦ tropLinearForm (runningExData i) := by rfl

/-- Evaluation formula for `runningExLinearForms`. -/
@[simp, grind =] lemma runningExLinearForms_apply (i : Fin 2) :
    runningExLinearForms i = tropLinearForm (runningExData i) := by rfl

/-- Each factor of `runningExLinearForms` has nonempty nonnegative integer-vector support and is
homogeneous of degree $1$. -/
theorem isHomogeneous_and_intSupport_runningExLinearForms :
    (∀ i, (runningExLinearForms i).support.Nonempty) ∧
      (∀ i, (runningExLinearForms i).IsHomogeneous 1) ∧
      (∀ i, ∀ a ∈ (runningExLinearForms i).support,
        ∃ u : Fin 3 → ℤ, (∀ j, 0 ≤ u j) ∧ intVecToReal u = a) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i a ha ↦ ?_⟩
  · rw [runningExLinearForms_apply]
    exact ⟨Pi.single 0 1, (mem_support_tropLinearForm_iff _ _).mpr ⟨0, rfl⟩⟩
  · rw [runningExLinearForms_apply, isHomogeneous_iff]
    rintro a ha; obtain ⟨j, rfl⟩ := (mem_support_tropLinearForm_iff _ _).mp ha; simp
  · rw [runningExLinearForms_apply, mem_support_tropLinearForm_iff] at ha; obtain ⟨j, rfl⟩ := ha
    refine ⟨Pi.single j 1, fun k ↦ by by_cases h : k = j <;> simp [h], ?_⟩
    ext k; rw [intVecToReal_apply]; by_cases h : k = j <;> simp [h]

/-- Counterexample to the literal unweighted product in `thm:cayley-trick`: on
`runningExLinearForms` and `runningExWeights`, the unweighted Newton polytope (coordinate sum $2$)
is disjoint from the $w$-section of the Cayley Newton polytope (coordinate sum $1$), and the
corresponding dual subdivisions do not coincide. -/
theorem erratum_cayley_trick_unweighted_disjoint :
    (weightedProd runningExLinearForms (fun _ ↦ 1)).newtonPolytope ∩
        {u : Fin 3 → ℝ | cayleyVec (runningExWeights, u) ∈
          (cayleyPoly runningExLinearForms).newtonPolytope} = ∅ ∧
      Set.range (weightedProd runningExLinearForms (fun _ ↦ 1)).dualCellPolytope ≠
        Set.range (fun x ↦ {u : Fin 3 → ℝ | cayleyVec (runningExWeights, u) ∈
          (cayleyPoly runningExLinearForms).dualCellPolytope
            (cayleyLiftVec runningExLinearForms x)}) := by
  obtain ⟨hw_pos, hw_sum⟩ := isWeightVector_iff.mp isWeightVector_runningExWeights
  have hsum_mem (q : Fin 2 → Fin 3 → ℝ)
      (hq : ∀ i, q i ∈ (runningExLinearForms i).newtonPolytope) (i : Fin 2) :
      ∑ j : Fin 3, q i j = 1 := by
    have hi := hq i; rw [runningExLinearForms_apply, newtonPolytope_tropLinearForm_eq_simplex] at hi
    exact (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hi).2
  have hdisj : (weightedProd runningExLinearForms (fun _ ↦ 1)).newtonPolytope ∩
      {u : Fin 3 → ℝ | cayleyVec (runningExWeights, u) ∈
        (cayleyPoly runningExLinearForms).newtonPolytope} = ∅ := by
    rw [cayleySection_newtonPolytope runningExLinearForms hw_pos hw_sum]
    ext u; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu2 hu1; rw [newtonPolytope_weightedProd] at hu2 hu1
    obtain ⟨q, hq, rfl⟩ := hu2; obtain ⟨p, hp, hp_eq⟩ := hu1
    have hsum2 : ∑ j : Fin 3, (∑ i : Fin 2, (1 : ℝ) • q i) j = 2 := by
      simp only [one_smul, Fin.sum_univ_two, Pi.add_apply, Finset.sum_add_distrib, hsum_mem q hq]
      norm_num
    have hsum1 : ∑ j : Fin 3, (∑ i : Fin 2, runningExWeights i • p i) j = 1 := by
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mem p hp, mul_one]
      simpa [Fin.sum_univ_two] using hw_sum
    rw [hp_eq] at hsum1; linarith
  refine ⟨hdisj, fun hrange ↦ ?_⟩
  obtain ⟨u₀, hu₀_act⟩ := (weightedProd runningExLinearForms (fun _ ↦ 1)).activeMonomials_nonempty
    (support_weightedProd_nonempty isHomogeneous_and_intSupport_runningExLinearForms.1) 0
  have hu₀_cell : u₀ ∈ (weightedProd runningExLinearForms (fun _ ↦ 1)).dualCellPolytope 0 :=
    (dualCellPolytope_eq _ 0).symm ▸ subset_convexHull ℝ _ hu₀_act
  obtain ⟨x, hx⟩ : (weightedProd runningExLinearForms (fun _ ↦ 1)).dualCellPolytope 0 ∈
      Set.range (fun x ↦ {u : Fin 3 → ℝ | cayleyVec (runningExWeights, u) ∈
        (cayleyPoly runningExLinearForms).dualCellPolytope
          (cayleyLiftVec runningExLinearForms x)}) := hrange ▸ ⟨0, rfl⟩
  dsimp only at hx; rw [cayleySection_dualCellPolytope runningExLinearForms hw_pos hw_sum x] at hx
  have hu₀_newt2 := dualCellPolytope_subset_newtonPolytope _ 0 hu₀_cell
  have hu₀_newt1 := dualCellPolytope_subset_newtonPolytope _ x (hx ▸ hu₀_cell)
  rw [← cayleySection_newtonPolytope runningExLinearForms hw_pos hw_sum] at hu₀_newt1
  exact Set.notMem_empty u₀ (hdisj ▸ ⟨hu₀_newt2, hu₀_newt1⟩)

private lemma activeMonomials_runningExLinearForms_at_witness :
    (runningExLinearForms 0).activeMonomials ![1, 0, -2] = {Pi.single 0 (1 : ℝ)} ∧
      (runningExLinearForms 1).activeMonomials ![1, 0, -2] = {Pi.single 1 (1 : ℝ)} := by
  have hval (i : Fin 2) (k : Fin 3) :
      (tropLinearForm (runningExData i)).coeff (Pi.single k 1) +
        dotProduct (![1, 0, -2] : Fin 3 → ℝ) (Pi.single k 1) =
        ![1, 0, -2] k - runningExData i k := by
    rw [coeff_tropLinearForm_single]; simp [dotProduct, Pi.single_apply]; ring
  have hmem (i : Fin 2) (k : Fin 3) :
      Pi.single k (1 : ℝ) ∈ (tropLinearForm (runningExData i)).support :=
    (mem_support_tropLinearForm_iff _ _).mpr ⟨k, rfl⟩
  refine ⟨?_, ?_⟩ <;> ext a <;>
    rw [runningExLinearForms_apply, mem_activeMonomials, mem_support_tropLinearForm_iff,
      Finset.mem_singleton]
  · refine ⟨fun ⟨⟨j, hj⟩, hmax⟩ ↦ ?_, fun ha ↦ ?_⟩
    · subst hj; fin_cases j <;> dsimp at hmax ⊢ <;>
        { have h := hmax _ (hmem 0 0); rw [hval, hval, runningExData_def] at h; norm_num at h }
    · subst ha; refine ⟨⟨0, rfl⟩, fun w hw ↦ ?_⟩
      obtain ⟨k, rfl⟩ := (mem_support_tropLinearForm_iff _ _).mp hw
      rw [hval, hval, runningExData_def]; fin_cases k <;> norm_num
  · refine ⟨fun ⟨⟨j, hj⟩, hmax⟩ ↦ ?_, fun ha ↦ ?_⟩
    · subst hj; fin_cases j <;> dsimp at hmax ⊢ <;>
        { have h := hmax _ (hmem 1 1); rw [hval, hval, runningExData_def] at h; norm_num at h }
    · subst ha; refine ⟨⟨1, rfl⟩, fun w hw ↦ ?_⟩
      obtain ⟨k, rfl⟩ := (mem_support_tropLinearForm_iff _ _).mp hw
      rw [hval, hval, runningExData_def]; fin_cases k <;> norm_num

/-- Even after uniform $1/2$ rescaling, the dual subdivision of
$\bigodot_{i=1}^2 f_i^{\odot 1/2}$ does not coincide with the $(1/3, 2/3)$-weighted Cayley section:
at $x = (1, 0, -2)$, its dual cell is $\{(1/2, 1/2, 0)\}$, which never arises as a dual cell of
`weightedProd runningExLinearForms runningExWeights`. -/
theorem erratum_cayley_trick_uniform_rescaled_ne :
    (weightedProd runningExLinearForms ![1 / 2, 1 / 2]).dualCellPolytope
        ![1, 0, -2] = {![1 / 2, 1 / 2, 0]} ∧
      (∀ y : Fin 3 → ℝ,
        (weightedProd runningExLinearForms runningExWeights).dualCellPolytope y ≠
          {![1 / 2, 1 / 2, 0]}) ∧
      Set.range (weightedProd runningExLinearForms ![1 / 2, 1 / 2]).dualCellPolytope ≠
        Set.range (fun x ↦ {u : Fin 3 → ℝ | cayleyVec (runningExWeights, u) ∈
          (cayleyPoly runningExLinearForms).dualCellPolytope
            (cayleyLiftVec runningExLinearForms x)}) := by
  obtain ⟨hw_pos, hw_sum⟩ := isWeightVector_iff.mp isWeightVector_runningExWeights
  have hunif_pos (i : Fin 2) : (0 : ℝ) < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
    fin_cases i <;> norm_num
  have hcell_unif : (weightedProd runningExLinearForms ![1 / 2, 1 / 2]).dualCellPolytope
      ![1, 0, -2] = {![1 / 2, 1 / 2, 0]} := by
    obtain ⟨hact0, hact1⟩ := activeMonomials_runningExLinearForms_at_witness
    have hact_prod : (weightedProd runningExLinearForms ![1 / 2, 1 / 2]).activeMonomials
        ![1, 0, -2] = {![1 / 2, 1 / 2, 0]} := by
      ext u; rw [mem_activeMonomials_weightedProd_iff hunif_pos, Finset.mem_singleton]
      refine ⟨?_, fun hu ↦ ?_⟩
      · rintro ⟨a, ha, rfl⟩
        have ha0 : a 0 = Pi.single 0 (1 : ℝ) := Finset.mem_singleton.mp (hact0 ▸ ha 0)
        have ha1 : a 1 = Pi.single 1 (1 : ℝ) := Finset.mem_singleton.mp (hact1 ▸ ha 1)
        ext j; rw [Fin.sum_univ_two, ha0, ha1]; fin_cases j <;> norm_num [Pi.single_apply]
      · subst hu; refine ⟨![Pi.single 0 1, Pi.single 1 1], fun i ↦ ?_, ?_⟩
        · fin_cases i
          · dsimp; rw [hact0]; exact Finset.mem_singleton_self _
          · dsimp; rw [hact1]; exact Finset.mem_singleton_self _
        · ext j; rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [Pi.single_apply]
    rw [dualCellPolytope_eq, hact_prod, Finset.coe_singleton, convexHull_singleton]
  have hne_cell (y : Fin 3 → ℝ)
      (hy : (weightedProd runningExLinearForms runningExWeights).dualCellPolytope y =
        {![1 / 2, 1 / 2, 0]}) : False := by
    obtain ⟨v, hv_act⟩ :=
      (weightedProd runningExLinearForms runningExWeights).activeMonomials_nonempty
        (support_weightedProd_nonempty isHomogeneous_and_intSupport_runningExLinearForms.1) y
    have hv_cell : v ∈ (weightedProd runningExLinearForms runningExWeights).dualCellPolytope y :=
      (dualCellPolytope_eq _ y).symm ▸ subset_convexHull ℝ _ hv_act
    have hv_eq : v = ![1 / 2, 1 / 2, 0] := Set.mem_singleton_iff.mp (hy ▸ hv_cell)
    obtain ⟨a, ha_supp, ha_sum⟩ := mem_support_weightedProd_iff.mp
      (hv_eq ▸ (weightedProd runningExLinearForms runningExWeights).activeMonomials_subset_support
        y hv_act)
    have ha0 := ha_supp 0; have ha1 := ha_supp 1
    rw [runningExLinearForms_apply, mem_support_tropLinearForm_iff] at ha0 ha1
    obtain ⟨j0, hj0⟩ := ha0; obtain ⟨j1, hj1⟩ := ha1
    have hcoord0 := congrFun ha_sum 0
    rw [Fin.sum_univ_two, ← hj0, ← hj1, runningExWeights_def] at hcoord0
    fin_cases j0 <;> fin_cases j1 <;>
      { simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hcoord0
        norm_num at hcoord0 }
  refine ⟨hcell_unif, hne_cell, fun hrange ↦ ?_⟩
  obtain ⟨y, hy⟩ : ({![1 / 2, 1 / 2, 0]} : Set (Fin 3 → ℝ)) ∈
      Set.range (fun x ↦ {u : Fin 3 → ℝ | cayleyVec (runningExWeights, u) ∈
        (cayleyPoly runningExLinearForms).dualCellPolytope
          (cayleyLiftVec runningExLinearForms x)}) := hrange ▸ ⟨![1, 0, -2], hcell_unif⟩
  dsimp only at hy; rw [cayleySection_dualCellPolytope runningExLinearForms hw_pos hw_sum y] at hy
  exact hne_cell y hy

end Papers.arxiv_2310_07732
