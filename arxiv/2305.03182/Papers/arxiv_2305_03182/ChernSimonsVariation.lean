module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03182.HigherChernSimons
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# General `(2n + 1)`-Dimensional Chern-Simons First Variation

General-`(2n + 1)` first variation of `CS_{2n+1}(\boldsymbol{A})` and `\mathcal{A}^{CS}_{2n+1}`
on an arbitrary real normed space `E` (Section 2, lines 360–361 and `\eqref{eq:CSaction}`,
line 369; Section 4, lines 464–481), complementing `Papers.arxiv_2305_03182.HigherChernSimons`.
-/

public section

namespace Papers.arxiv_2305_03182

open ContinuousAlternatingMap
open scoped ContDiff Manifold

private lemma fin_cast_comp {E : Type*} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (h₃ : a = c)
    (v : Fin c → E) : (v ∘ Fin.cast h₂) ∘ Fin.cast h₁ = v ∘ Fin.cast h₃ := rfl

section BoundaryForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

private lemma bdy_deg (k : ℕ) (j : Fin (k + 1)) :
    1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) := by have := j.isLt; omega
private lemma bdy_dMat_deg (k : ℕ) (j : Fin (k + 1)) :
    1 + (2 * j.1 + (1 + 2 * (k - j.1))) + 1 = 2 * (k + 1) + 1 := by have := j.isLt; omega
private lemma var_deg (k : ℕ) (j : Fin (k + 1)) :
    1 + (2 * j.1 + (2 + 2 * (k - j.1))) = 2 * (k + 1) + 1 := by have := j.isLt; omega
private lemma rev_deg (k : ℕ) (j : Fin (k + 1)) :
    1 + (2 * (k - j.1) + (2 + 2 * j.1)) = 2 * (k + 1) + 1 := by have := j.isLt; omega

private noncomputable def bdyTerm (A δA : MatrixDiffForm E m 1) (lam : ℝ) (a b : ℕ) :
    MatrixDiffForm E m (1 + (2 * a + (1 + 2 * b))) :=
  wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) a)
    (wedgeMat δA (wedgePowMat (deformedCurvature A lam) b)))

/-- The `(2n)`-form boundary term `\Theta_{2n}(\boldsymbol{A}, \delta\boldsymbol{A})` in
`\delta CS_{2n+1}(\boldsymbol{A})`. -/
noncomputable def chernSimonsBoundaryForm (n : ℕ) (A δA : MatrixDiffForm E m 1) :
    E → E [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  match n with
  | 0 => 0
  | k + 1 => fun x ↦ -((k + 2 : ℝ)) • ∫ lam in (0 : ℝ)..1, lam • ∑ j : Fin (k + 1),
      castDiffForm (bdy_deg k j)
        (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
          (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x

/-- For `n = 0`, the boundary form `chernSimonsBoundaryForm 0 A δA` vanishes. -/
@[simp] theorem chernSimonsBoundaryForm_zero (A δA : MatrixDiffForm E m 1) :
    chernSimonsBoundaryForm 0 A δA = 0 := by rfl

/-- Unfolding formula for `chernSimonsBoundaryForm` at successor degree `k + 1`. -/
theorem chernSimonsBoundaryForm_succ (k : ℕ) (A δA : MatrixDiffForm E m 1) :
    chernSimonsBoundaryForm (k + 1) A δA =
      fun x ↦ -((k + 2 : ℝ)) • ∫ lam in (0 : ℝ)..1, lam • ∑ j : Fin (k + 1),
        castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by
            have := j.isLt; omega)
          (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
            (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x := by rfl

/-- In dimension `3` (`n = 1`),
`\Theta_2(\boldsymbol{A}, \delta\boldsymbol{A}) = -\mathrm{Tr}(\boldsymbol{A}\wedge\delta A)`. -/
theorem chernSimonsBoundaryForm_one (A δA : MatrixDiffForm E m 1) :
    chernSimonsBoundaryForm 1 A δA = -trForm (wedgeMat A δA) := by
  ext x v
  have hfun : (fun lam : ℝ ↦ lam • ∑ j : Fin 1, castDiffForm (bdy_deg 0 j)
      (trForm (bdyTerm A δA lam j.1 (0 - j.1))) x) = fun lam ↦ lam • trForm (wedgeMat A δA) x :=
    funext fun lam ↦ by ext w; simp [bdyTerm, oneMat_wedgeMat, trForm_apply]
  change (-((0 : ℕ) + 2 : ℝ) • ∫ lam in (0 : ℝ)..1, lam • ∑ j : Fin 1,
    castDiffForm (bdy_deg 0 j) (trForm (bdyTerm A δA lam j.1 (0 - j.1))) x) v = _
  rw [hfun, intervalIntegral.integral_smul_const, (by simp : (∫ l in (0 : ℝ)..1, l) = 1 / 2)]
  simp only [Nat.cast_zero, zero_add, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

end BoundaryForm

section DecompositionHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

private theorem extDeriv_finset_sum {ι : Type*} {k : ℕ} (s : Finset ι)
    (φ : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) (hφ : ∀ i ∈ s, Differentiable ℝ (φ i)) (x : E) :
    extDeriv (fun y ↦ ∑ i ∈ s, φ i y) x = ∑ i ∈ s, extDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, φ i y) = φ a + fun y ↦ ∑ i ∈ s, φ i y from
        funext fun _ ↦ Finset.sum_insert ha, extDeriv_add (hφ a (Finset.mem_insert_self a s) x)
      (DifferentiableAt.fun_sum fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi) x),
      Finset.sum_insert ha, ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → ℝ → F) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [continuous_const.intervalIntegrable a b], by simp⟩
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact ⟨(funext fun _ ↦ Finset.sum_insert hi : (fun x ↦ ∑ j ∈ insert i s, f j x) =
        fun x ↦ f i x + ∑ j ∈ s, f j x) ▸ hfi.add hs_int,
      by simp only [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hfi hs_int, hs_eq]⟩

private lemma integral_sum_smul {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (c : ι → ℝ → ℝ) (hc : ∀ s, Continuous (c s))
    (v : ι → F) :
    (∫ lam in (0 : ℝ)..1, ∑ s, c s lam • v s) = ∑ s, (∫ lam in (0 : ℝ)..1, c s lam) • v s := by
  rw [(intervalIntegral_finset_sum Finset.univ (fun s lam ↦ c s lam • v s) 0 1
    fun s _ ↦ ((hc s).smul continuous_const).intervalIntegrable 0 1).2]
  exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_smul_const (c s) (v s)

private lemma deformedCurvature_add_smul {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (t lam : ℝ) :
    deformedCurvature (A + t • δA) lam = lam • dMat A + (lam ^ 2) • wedgeMat A A +
      (t * lam) • dMat δA + (t * lam ^ 2) • (wedgeMat A δA + wedgeMat δA A) +
      (t ^ 2 * lam ^ 2) • wedgeMat δA δA := by
  ext i j x v; simp [deformedCurvature_def, dMat_add hA (hδA.smul t), smul_eq_mul]; ring

private lemma wedgePowMat_deformedCurvature_add_smul_decomp {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (pt : ι → ℝ → ℝ) (pt' : ι → ℝ) (plam : ι → ℝ → ℝ)
      (M : ι → MatrixDiffForm E m (2 * k)), (∀ s, HasDerivAt (pt s) (pt' s) 0) ∧
      (∀ s, Continuous (plam s)) ∧ (∀ s, IsSmoothMatrixForm (M s)) ∧ (∀ t lam : ℝ,
        wedgePowMat (deformedCurvature (A + t • δA) lam) k = ∑ s, (pt s t * plam s lam) • M s) := by
  let qt : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, id, id, fun t ↦ t ^ 2]
  let qt' : Fin 5 → ℝ := ![0, 0, 1, 1, 0]
  let qlam : Fin 5 → ℝ → ℝ := ![id, fun l ↦ l ^ 2, id, fun l ↦ l ^ 2, fun l ↦ l ^ 2]
  let B : Fin 5 → MatrixDiffForm E m 2 :=
    ![dMat A, wedgeMat A A, dMat δA, wedgeMat A δA + wedgeMat δA A, wedgeMat δA δA]
  have hqt : ∀ a, HasDerivAt (qt a) (qt' a) 0 := fun
    | 0 | 1 => hasDerivAt_const 0 1 | 2 | 3 => hasDerivAt_id 0
    | 4 => by simpa [qt, qt'] using hasDerivAt_pow 2 (0 : ℝ)
  have hqlam : ∀ a, Continuous (qlam a) := fun
    | 0 | 2 => continuous_id | 1 | 3 | 4 => continuous_pow 2
  have hB : ∀ a, IsSmoothMatrixForm (B a) := fun
    | 0 => hA.dMat | 1 => hA.wedgeMat hA | 2 => hδA.dMat
    | 3 => (hA.wedgeMat hδA).add (hδA.wedgeMat hA) | 4 => hδA.wedgeMat hδA
  induction k with
  | zero => exact ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ oneMat,
      fun _ ↦ hasDerivAt_const 0 1, fun _ ↦ continuous_const, fun _ ↦ IsSmoothMatrixForm.oneMat,
      fun _ _ ↦ by simp⟩
  | succ k ih =>
    rcases ih with ⟨ι, instFin, pt, pt', plam, M, hpt, hplam, hM, heq⟩; let _ := instFin
    refine ⟨ι × Fin 5, inferInstance, fun p t ↦ pt p.1 t * qt p.2 t,
      fun p ↦ pt' p.1 * qt p.2 0 + pt p.1 0 * qt' p.2, fun p lam ↦ plam p.1 lam * qlam p.2 lam,
      fun p ↦ wedgeMat (M p.1) (B p.2), fun p ↦ (hpt p.1).mul (hqt p.2),
      fun p ↦ (hplam p.1).mul (hqlam p.2), fun p ↦ (hM p.1).wedgeMat (hB p.2), fun t lam ↦ ?_⟩
    have hF : deformedCurvature (A + t • δA) lam = ∑ a : Fin 5, (qt a t * qlam a lam) • B a := by
      rw [deformedCurvature_add_smul hA hδA t lam, Fin.sum_univ_five]; simp [qt, qlam, B, add_assoc]
    rw [wedgePowMat_succ, heq t lam, hF, wedgeMat_sum_left, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [wedgeMat_sum_right]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [wedgeMat_smul_left, wedgeMat_smul_right, smul_smul]; congr 1; ring

private lemma chernSimonsForm_add_smul_decomp {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (n : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (pt : κ → ℝ → ℝ) (pt' : κ → ℝ) (plam : κ → ℝ → ℝ)
      (formFam : κ → E → E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ), (∀ s, HasDerivAt (pt s) (pt' s) 0) ∧
      (∀ s, Continuous (plam s)) ∧ (∀ s, ContDiff ℝ ∞ (formFam s)) ∧
      (∀ t lam x, castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega) (trForm (wedgeMat (A + t • δA)
        (wedgePowMat (deformedCurvature (A + t • δA) lam) n))) x =
        ∑ s, (pt s t * plam s lam) • formFam s x) ∧ (∀ t x, chernSimonsForm n (A + t • δA) x =
        ((n + 1 : ℝ)) • ∑ s, pt s t • ((∫ lam in (0 : ℝ)..1, plam s lam) • formFam s x)) := by
  rcases wedgePowMat_deformedCurvature_add_smul_decomp hA hδA n with
    ⟨ι, instFin, pt, pt', plam, M, hpt, hplam, hM, heq⟩; let _ := instFin
  let formFam : ι ⊕ ι → E → E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ := Sum.elim
    (fun s ↦ castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega) (trForm (wedgeMat A (M s))))
    (fun s ↦ castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega) (trForm (wedgeMat δA (M s))))
  have hdecomp (t lam : ℝ) (x : E) : castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat (A + t • δA) (wedgePowMat (deformedCurvature (A + t • δA) lam) n))) x =
      ∑ p : ι ⊕ ι, (Sum.elim pt (fun s u ↦ u * pt s u) p t * Sum.elim plam plam p lam) •
        formFam p x := by
    rw [heq t lam, wedgeMat_add_left, wedgeMat_smul_left, wedgeMat_sum_right, wedgeMat_sum_right,
      Fintype.sum_sum_type, trForm_add, trForm_smul, trForm_sum, trForm_sum]; ext v
    simp only [formFam, Sum.elim_inl, Sum.elim_inr, castDiffForm_apply, wedgeMat_smul_right,
      trForm_smul, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum,
      smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring
  refine ⟨ι ⊕ ι, inferInstance, Sum.elim pt (fun s t ↦ t * pt s t),
    Sum.elim pt' (fun s ↦ pt s 0), Sum.elim plam plam, formFam, ?_, ?_, ?_, hdecomp, fun t x ↦ ?_⟩
  · rintro (s | s)
    exacts [hpt s, by convert (hasDerivAt_id (0 : ℝ)).mul (hpt s) using 1 <;> [rfl; simp]]
  · rintro (s | s); exacts [hplam s, hplam s]
  · rintro (s | s) <;> simp only [formFam, Sum.elim_inl, Sum.elim_inr, castDiffForm_trForm]
    exacts [((hA.wedgeMat (hM s)).cast _).contDiff_trForm,
      ((hδA.wedgeMat (hM s)).cast _).contDiff_trForm]
  · rw [chernSimonsForm_def]; refine congrArg (((n + 1 : ℝ)) • ·) ?_; simp_rw [hdecomp t _ x]
    rw [integral_sum_smul _ (by rintro (s | s) <;> exact continuous_const.mul (hplam s))]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [intervalIntegral.integral_const_mul, mul_smul]

private lemma chernSimonsBoundaryForm_decomp {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (k : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℝ → ℝ)
      (formFam : κ → E → E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ), (∀ s, Continuous (c s)) ∧
      (∀ s, ContDiff ℝ ∞ (formFam s)) ∧ (∀ lam x, lam • ∑ j : Fin (k + 1),
        castDiffForm (bdy_deg k j) (trForm (bdyTerm A δA lam j.1 (k - j.1))) x =
        ∑ s, c s lam • formFam s x) ∧ (chernSimonsBoundaryForm (k + 1) A δA =
        fun x ↦ -((k + 2 : ℝ)) • ∑ s, (∫ lam in (0 : ℝ)..1, c s lam) • formFam s x) := by
  have hterm (j : Fin (k + 1)) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ → ℝ)
      (F : ι → E → E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ), (∀ s, Continuous (c s)) ∧
      (∀ s, ContDiff ℝ ∞ (F s)) ∧ (∀ lam x, lam • castDiffForm (bdy_deg k j)
        (trForm (bdyTerm A δA lam j.1 (k - j.1))) x = ∑ s, c s lam • F s x) := by
    rcases wedgePowMat_deformedCurvature_add_smul_decomp hA hδA j.1 with
      ⟨ι₁, inst₁, pt₁, _, pl₁, M₁, _, hpl₁, hM₁, h1⟩; let _ := inst₁
    rcases wedgePowMat_deformedCurvature_add_smul_decomp hA hδA (k - j.1) with
      ⟨ι₂, inst₂, pt₂, _, pl₂, M₂, _, hpl₂, hM₂, h2⟩; let _ := inst₂
    refine ⟨ι₁ × ι₂, inferInstance,
      fun p lam ↦ lam * (pt₁ p.1 0 * pl₁ p.1 lam * (pt₂ p.2 0 * pl₂ p.2 lam)),
      fun p ↦ castDiffForm (bdy_deg k j)
        (trForm (wedgeMat A (wedgeMat (M₁ p.1) (wedgeMat δA (M₂ p.2))))),
      fun p ↦ continuous_id.mul ((continuous_const.mul (hpl₁ p.1)).mul
        (continuous_const.mul (hpl₂ p.2))), fun p ↦ ?_, fun lam x ↦ ?_⟩
    · dsimp only; rw [castDiffForm_trForm]
      exact ((hA.wedgeMat ((hM₁ p.1).wedgeMat (hδA.wedgeMat (hM₂ p.2)))).cast _).contDiff_trForm
    · rw [bdyTerm, (by simpa using h1 0 lam :
        wedgePowMat (deformedCurvature A lam) j.1 = ∑ s, (pt₁ s 0 * pl₁ s lam) • M₁ s),
        (by simpa using h2 0 lam :
        wedgePowMat (deformedCurvature A lam) (k - j.1) = ∑ s, (pt₂ s 0 * pl₂ s lam) • M₂ s),
        Fintype.sum_prod_type_right]; ext v
      simp only [castDiffForm_apply, wedgeMat_sum_right, wedgeMat_sum_left, trForm_sum,
        wedgeMat_smul_right, wedgeMat_smul_left, trForm_smul, Pi.smul_apply, Finset.smul_sum,
        Finset.mul_sum, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ by ring
  choose ι instFin c formFam hc hform heq using hterm; let _ := instFin
  have hsum_lam (lam : ℝ) (x : E) : lam • ∑ j : Fin (k + 1), castDiffForm (bdy_deg k j)
      (trForm (bdyTerm A δA lam j.1 (k - j.1))) x =
      ∑ p : Σ j : Fin (k + 1), ι j, c p.1 p.2 lam • formFam p.1 p.2 x := by
    rw [Finset.smul_sum, Fintype.sum_sigma]; exact Finset.sum_congr rfl fun j _ ↦ heq j lam x
  refine ⟨Σ j : Fin (k + 1), ι j, inferInstance, fun p lam ↦ c p.1 p.2 lam,
    fun p ↦ formFam p.1 p.2, fun p ↦ hc p.1 p.2, fun p ↦ hform p.1 p.2, hsum_lam, ?_⟩
  rw [chernSimonsBoundaryForm_succ]; ext x v
  have hi := integral_sum_smul (fun (p : Σ j : Fin (k + 1), ι j) lam ↦ c p.1 p.2 lam)
    (fun p ↦ hc p.1 p.2) (fun p ↦ formFam p.1 p.2 x)
  simp_rw [← hsum_lam _ x] at hi; exact congrArg (fun φ ↦ (-((k + 2 : ℝ)) • φ) v) hi

/-- For all smooth matrix `1`-forms `\boldsymbol{A}, \delta\boldsymbol{A}` and every `n \ge 0`,
`chernSimonsBoundaryForm n A δA` is `C^\infty` on `E`. -/
theorem IsSmoothMatrixForm.contDiff_chernSimonsBoundaryForm {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (n : ℕ) :
    ContDiff ℝ ∞ (chernSimonsBoundaryForm n A δA) := by
  cases n with
  | zero => rw [chernSimonsBoundaryForm_zero]; exact contDiff_const
  | succ k =>
    rcases chernSimonsBoundaryForm_decomp hA hδA k with ⟨κ, instFin, _, formFam, _, hform, _, hbd⟩
    let _ := instFin; rw [hbd]; exact (ContDiff.sum fun s _ ↦ (hform s).const_smul _).const_smul _

end DecompositionHelpers

section DerivativeHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

private lemma hasDerivAt_quad {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ v₁ v₂ : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v₀ + s • v₁ + (s ^ 2) • v₂) (v₁ + (2 * t) • v₂) t := by
  convert (((hasDerivAt_const t v₀).add ((hasDerivAt_id t).smul_const v₁)).add
    ((hasDerivAt_pow 2 t).smul_const v₂)) using 1 <;> [ (ext s; rfl); simp ]

private lemma hasDerivAt_castDiffForm {k₁ k₂ : ℕ} (h : k₁ = k₂)
    {f : ℝ → E → E [⋀^Fin k₁]→L[ℝ] ℝ} {d : E [⋀^Fin k₁]→L[ℝ] ℝ} {t : ℝ} {x : E}
    (hf : HasDerivAt (fun s ↦ f s x) d t) :
    HasDerivAt (fun s ↦ castDiffForm h (f s) x) (castDiffForm h (fun _ ↦ d) x) t := by
  subst h; simpa using hf

private lemma hasDerivAt_wedgeMat_curve {k l : ℕ} (A : ℝ → MatrixDiffForm E m k)
    (B : ℝ → MatrixDiffForm E m l) (A' : MatrixDiffForm E m k) (B' : MatrixDiffForm E m l)
    (t : ℝ) (x : E) (hA : ∀ i r, HasDerivAt (fun s ↦ A s i r x) (A' i r x) t)
    (hB : ∀ r j, HasDerivAt (fun s ↦ B s r j x) (B' r j x) t) (i j : Fin m) :
    HasDerivAt (fun s ↦ wedgeMat (A s) (B s) i j x)
      ((wedgeMat A' (B t) + wedgeMat (A t) B') i j x) t := by
  simp only [wedgeMat_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun r _ ↦ ?_
  let W := pairedWedgeCLM (E := E) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ) (k := k) (l := l)
    (ContinuousLinearMap.mul ℝ ℝ)
  simpa only [W, Function.comp_def, wedge_def, pairedWedgeCLM_apply] using
    (W.hasFDerivAt.comp_hasDerivAt t (hA i r)).clm_apply (hB r j)

private noncomputable def wedgePowMatDeriv (G₀ G₁ : MatrixDiffForm E m 2) :
    (n : ℕ) → MatrixDiffForm E m (2 * n)
  | 0 => 0
  | k + 1 => ∑ j : Fin (k + 1),
      castMatrixForm (show 2 * j.1 + (2 + 2 * (k - j.1)) = 2 * (k + 1) by omega)
        (wedgeMat (wedgePowMat G₀ j.1) (wedgeMat G₁ (wedgePowMat G₀ (k - j.1))))

private lemma wedgePowMatDeriv_succ_eq (G₀ G₁ : MatrixDiffForm E m 2) (n : ℕ) :
    wedgeMat (wedgePowMatDeriv G₀ G₁ n) G₀ + wedgeMat (wedgePowMat G₀ n) G₁ =
      wedgePowMatDeriv G₀ G₁ (n + 1) := by
  cases n with
  | zero => ext i j x v; simp [wedgePowMatDeriv, oneMat_wedgeMat]
  | succ k =>
    ext i j x v; conv_lhs => rw [wedgePowMatDeriv, wedgeMat_sum_left]
    conv_rhs => rw [wedgePowMatDeriv, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Matrix.add_apply, Matrix.sum_apply, Pi.add_apply,
      Finset.sum_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      castMatrixForm_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_
    · rw [wedgeMat_castMatrixForm_left, castMatrixForm_apply, wedgeMat_assoc, castMatrixForm_apply,
        wedgeMat_assoc, ← wedgePowMat_succ,
        wedgePowMat_cast G₀ (show k - r.1 + 1 = k + 1 - r.1 by omega)]
      simp only [wedgeMat_castMatrixForm_right, castMatrixForm_apply]; rfl
    · rw [wedgePowMat_cast G₀ (Nat.sub_self (k + 1)), wedgePowMat_zero]
      simp only [wedgeMat_oneMat, wedgeMat_castMatrixForm_right, castMatrixForm_apply]; rfl

private lemma hasDerivAt_wedgePowMat_curve {G : ℝ → MatrixDiffForm E m 2}
    {G₀ G₁ : MatrixDiffForm E m 2} {t : ℝ} {x : E} (n : ℕ) (hG0 : G t = G₀)
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j x) (G₁ i j x) t) (i j : Fin m) :
    HasDerivAt (fun s ↦ wedgePowMat (G s) n i j x) (wedgePowMatDeriv G₀ G₁ n i j x) t := by
  induction n generalizing i j with
  | zero => simpa [wedgePowMatDeriv] using hasDerivAt_const t _
  | succ n ih =>
    simpa only [wedgePowMat_succ, hG0, wedgePowMatDeriv_succ_eq] using
      hasDerivAt_wedgeMat_curve (fun s ↦ wedgePowMat (G s) n) G
        (wedgePowMatDeriv G₀ G₁ n) G₁ t x ih hG i j

private lemma hasDerivAt_trForm_wedgeMat_left_curve (X : ℝ → MatrixDiffForm E m 1)
    (G : ℝ → MatrixDiffForm E m 2) {X₀ X₁ : MatrixDiffForm E m 1} {G₀ G₁ : MatrixDiffForm E m 2}
    {t : ℝ} {x : E} (n : ℕ) (hX0 : X t = X₀) (hG0 : G t = G₀)
    (hX : ∀ i j, HasDerivAt (fun s ↦ X s i j x) (X₁ i j x) t)
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j x) (G₁ i j x) t) :
    HasDerivAt (fun s ↦ trForm (wedgeMat (X s) (wedgePowMat (G s) n)) x)
      (trForm (wedgeMat X₁ (wedgePowMat G₀ n)) x +
        trForm (wedgeMat X₀ (wedgePowMatDeriv G₀ G₁ n)) x) t := by
  simpa only [trForm_apply, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib, hX0, hG0] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_wedgeMat_curve X (fun s ↦ wedgePowMat (G s) n) X₁
        (wedgePowMatDeriv G₀ G₁ n) t x hX (hasDerivAt_wedgePowMat_curve n hG0 hG) i i

end DerivativeHelpers

section TransgressionVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

private lemma trForm_castMatrixForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω : MatrixDiffForm E m k₁)
    (x : E) (v : Fin k₂ → E) : trForm (castMatrixForm h Ω) x v = trForm Ω x (v ∘ Fin.cast h) := by
  rw [← castDiffForm_trForm, castDiffForm_apply]
private lemma extDeriv_castDiffForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ : E → E [⋀^Fin k₁]→L[ℝ] ℝ)
    (x : E) : extDeriv (castDiffForm h φ) x =
      castDiffForm (by omega : k₁ + 1 = k₂ + 1) (extDeriv φ) x := by subst h; simp
private lemma wedgeMat_assoc_symm {k l p : ℕ} (A : MatrixDiffForm E m k)
    (B : MatrixDiffForm E m l) (C : MatrixDiffForm E m p) : wedgeMat A (wedgeMat B C) =
      castMatrixForm (Nat.add_assoc k l p) (wedgeMat (wedgeMat A B) C) := by
  rw [wedgeMat_assoc, castMatrixForm_trans, castMatrixForm_rfl]
private lemma dMat_bdy_deg₁ (k l : ℕ) :
    1 + (2 * l + (2 + 2 * k)) = 1 + (2 * k + (1 + 2 * l)) + 1 := by omega
private lemma dMat_bdy_deg₂ (k l : ℕ) :
    1 + (2 * k + (2 + 2 * l)) = 1 + (2 * k + (1 + 2 * l)) + 1 := by omega

private lemma trForm_4_cycle13 {k l : ℕ} (P : MatrixDiffForm E m 2)
    (Fk : MatrixDiffForm E m (2 * k)) (δA : MatrixDiffForm E m 1)
    (Fl : MatrixDiffForm E m (2 * l)) (x : E) (v : Fin (2 + (2 * k + (1 + 2 * l))) → E) :
    trForm (wedgeMat P (wedgeMat Fk (wedgeMat δA Fl))) x v =
      trForm (wedgeMat δA (wedgeMat Fl (wedgeMat P Fk))) x (v ∘ Fin.cast (by omega)) := by
  have hev : (-1 : ℝ) ^ ((2 + 2 * k) * (1 + 2 * l)) = 1 := by
    rw [Even.neg_pow ⟨(1 + k) * (1 + 2 * l), by ring⟩ (1 : ℝ), one_pow]
  have h1 : trForm (wedgeMat (wedgeMat P Fk) (wedgeMat δA Fl)) x
      (v ∘ Fin.cast (Nat.add_assoc 2 (2 * k) (1 + 2 * l))) =
      trForm (wedgeMat P (wedgeMat Fk (wedgeMat δA Fl))) x v := by rw [trForm_wedgeMat_assoc]; rfl
  rw [← h1, trForm_wedgeMat_comm (wedgeMat P Fk) (wedgeMat δA Fl) x _, hev, one_smul,
    trForm_wedgeMat_assoc]; rfl

private lemma trForm_5_cycle_AA {k l : ℕ} (A : MatrixDiffForm E m 1)
    (Fk : MatrixDiffForm E m (2 * k)) (δA : MatrixDiffForm E m 1)
    (Fl : MatrixDiffForm E m (2 * l)) (x : E) (v : Fin (1 + (1 + 2 * k + (1 + 2 * l))) → E) :
    trForm (wedgeMat A (wedgeMat (wedgeMat A Fk) (wedgeMat δA Fl))) x v =
      trForm (wedgeMat δA (wedgeMat Fl (wedgeMat (wedgeMat A A) Fk))) x
        (v ∘ Fin.cast (by omega)) := by
  have h1 : trForm (wedgeMat (wedgeMat A A) (wedgeMat Fk (wedgeMat δA Fl))) x
      (v ∘ Fin.cast (by omega)) =
      trForm (wedgeMat A (wedgeMat (wedgeMat A Fk) (wedgeMat δA Fl))) x v := by
    rw [trForm_wedgeMat_assoc, wedgeMat_assoc_symm A Fk (wedgeMat δA Fl),
      wedgeMat_castMatrixForm_right, trForm_castMatrixForm]; rfl
  rw [← h1, trForm_4_cycle13 (wedgeMat A A) Fk δA Fl x _]; rfl

private lemma trForm_5_cycle_end {k l : ℕ} (A : MatrixDiffForm E m 1)
    (Fk : MatrixDiffForm E m (2 * k)) (δA : MatrixDiffForm E m 1)
    (Fl : MatrixDiffForm E m (2 * l)) (x : E) (v : Fin (1 + (2 * k + (1 + (2 * l + 1)))) → E) :
    trForm (wedgeMat A (wedgeMat Fk (wedgeMat δA (wedgeMat Fl A)))) x v =
      trForm (wedgeMat δA (wedgeMat Fl (wedgeMat (wedgeMat A A) Fk))) x
        (v ∘ Fin.cast (by omega)) := by
  have hev : (-1 : ℝ) ^ ((1 + (2 * k + (1 + 2 * l))) * 1) = 1 := by
    rw [mul_one, Even.neg_pow ⟨1 + k + l, by omega⟩ (1 : ℝ), one_pow]
  have hL : trForm (wedgeMat (wedgeMat A (wedgeMat Fk (wedgeMat δA Fl))) A) x
      (v ∘ Fin.cast (by omega)) =
      trForm (wedgeMat A (wedgeMat Fk (wedgeMat δA (wedgeMat Fl A)))) x v := by
    simp only [wedgeMat_assoc, wedgeMat_castMatrixForm_right, trForm_castMatrixForm]; rfl
  have hR : trForm (wedgeMat A (wedgeMat A (wedgeMat Fk (wedgeMat δA Fl)))) x
      ((v ∘ Fin.cast (by omega)) ∘ Fin.cast (Nat.add_comm 1 _)) =
      trForm (wedgeMat A (wedgeMat (wedgeMat A Fk) (wedgeMat δA Fl))) x
        (v ∘ Fin.cast (by omega)) := by
    rw [wedgeMat_assoc_symm A Fk (wedgeMat δA Fl), wedgeMat_castMatrixForm_right,
      trForm_castMatrixForm]; rfl
  rw [← hL, trForm_wedgeMat_comm _ A x _, hev, one_smul, hR, trForm_5_cycle_AA]; rfl

private lemma trForm_dMat_bdyTerm {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (lam : ℝ) (k l : ℕ)
    (x : E) (v : Fin (1 + (2 * k + (1 + 2 * l)) + 1) → E) :
    trForm (dMat (bdyTerm A δA lam k l)) x v =
      trForm (wedgeMat δA (wedgeMat (wedgePowMat (deformedCurvature A lam) l)
        (wedgeMat (dMat A + (2 * lam) • wedgeMat A A)
          (wedgePowMat (deformedCurvature A lam) k)))) x (v ∘ Fin.cast (dMat_bdy_deg₁ k l)) -
      trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) k)
        (wedgeMat (dMat δA + lam • (wedgeMat A δA + wedgeMat δA A))
          (wedgePowMat (deformedCurvature A lam) l)))) x (v ∘ Fin.cast (dMat_bdy_deg₂ k l)) := by
  set F := deformedCurvature A lam; have hF := hA.deformedCurvature lam
  have hev : (-1 : ℝ) ^ (2 * k) = 1 := by rw [Even.neg_pow ⟨k, two_mul k⟩ (1 : ℝ), one_pow]
  have ha2 (u : Fin (1 + (2 * k + 1 + (1 + 2 * l))) → E) : trForm (wedgeMat A (wedgeMat
      (wedgeMat (wedgePowMat F k) A) (wedgeMat δA (wedgePowMat F l)))) x u = trForm (wedgeMat A
      (wedgeMat (wedgePowMat F k) (wedgeMat (wedgeMat A δA) (wedgePowMat F l)))) x
      (u ∘ Fin.cast (by omega)) := by
    rw [wedgeMat_assoc, wedgeMat_castMatrixForm_right, trForm_castMatrixForm,
      wedgeMat_assoc_symm A δA (wedgePowMat F l), wedgeMat_castMatrixForm_right,
      wedgeMat_castMatrixForm_right, trForm_castMatrixForm]; rfl
  have ha4 (u : Fin (1 + (2 * k + (1 + (1 + 2 * l)))) → E) : trForm (wedgeMat A (wedgeMat
      (wedgePowMat F k) (wedgeMat δA (wedgeMat A (wedgePowMat F l))))) x u = trForm (wedgeMat A
      (wedgeMat (wedgePowMat F k) (wedgeMat (wedgeMat δA A) (wedgePowMat F l)))) x
      (u ∘ Fin.cast (by omega)) := by
    rw [wedgeMat_assoc_symm δA A (wedgePowMat F l), wedgeMat_castMatrixForm_right,
      wedgeMat_castMatrixForm_right, trForm_castMatrixForm]
  rw [bdyTerm, dMat_wedgeMat hA ((hF.wedgePowMat k).wedgeMat (hδA.wedgeMat (hF.wedgePowMat l))),
    dMat_wedgeMat (hF.wedgePowMat k) (hδA.wedgeMat (hF.wedgePowMat l)),
    dMat_wedgeMat hδA (hF.wedgePowMat l), dMat_wedgePowMat_deformedCurvature hA lam k,
    dMat_wedgePowMat_deformedCurvature hA lam l]
  simp only [pow_one, hev, one_smul, neg_one_smul, ← sub_eq_add_neg, wedgeMat_add_left,
    wedgeMat_add_right, wedgeMat_sub_left, wedgeMat_sub_right, wedgeMat_smul_left,
    wedgeMat_smul_right, wedgeMat_castMatrixForm_left, wedgeMat_castMatrixForm_right,
    castMatrixForm_add, castMatrixForm_sub, castMatrixForm_smul, castMatrixForm_trans, trForm_add,
    trForm_sub, trForm_smul, trForm_castMatrixForm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [trForm_4_cycle13 (dMat A) (wedgePowMat F k) δA (wedgePowMat F l) x _, ha2 _,
    trForm_5_cycle_AA A (wedgePowMat F k) δA (wedgePowMat F l) x _,
    trForm_5_cycle_end A (wedgePowMat F k) δA (wedgePowMat F l) x _, ha4 _,
    fin_cast_comp _ _ (dMat_bdy_deg₁ k l), fin_cast_comp _ _ (dMat_bdy_deg₂ k l),
    fin_cast_comp _ _ (dMat_bdy_deg₁ k l), fin_cast_comp _ _ (dMat_bdy_deg₁ k l),
    fin_cast_comp _ _ (dMat_bdy_deg₂ k l)]; ring

private lemma sum_fin_rev_trForm (A' : MatrixDiffForm E m 2) (δA : MatrixDiffForm E m 1)
    (F : MatrixDiffForm E m 2) (k : ℕ) (x : E) (v : Fin (2 * (k + 1) + 1) → E) :
    (∑ j : Fin (k + 1), trForm (wedgeMat δA (wedgeMat (wedgePowMat F (k - j.1))
        (wedgeMat A' (wedgePowMat F j.1)))) x (v ∘ Fin.cast (rev_deg k j))) =
    ∑ j : Fin (k + 1), trForm (wedgeMat δA (wedgeMat (wedgePowMat F j.1)
        (wedgeMat A' (wedgePowMat F (k - j.1))))) x (v ∘ Fin.cast (var_deg k j)) := by
  rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.isLt
  have h1 : (Fin.revPerm j).1 = k - j.1 := by simp [Fin.revPerm, Fin.val_rev]
  have h2 : k - (Fin.revPerm j).1 = j.1 := by rw [h1]; omega
  rw [wedgePowMat_cast F h2, wedgePowMat_cast F h1, wedgeMat_castMatrixForm_right,
    wedgeMat_castMatrixForm_right, wedgeMat_castMatrixForm_left, wedgeMat_castMatrixForm_right,
    wedgeMat_castMatrixForm_right, trForm_castMatrixForm, trForm_castMatrixForm]; rfl

private lemma chernSimonsBoundaryForm_extDeriv_eq {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (k : ℕ) (x : E) :
    IntervalIntegrable (fun lam : ℝ ↦ lam • ∑ j : Fin (k + 1),
      castDiffForm (bdy_dMat_deg k j) (trForm (dMat (bdyTerm A δA lam j.1 (k - j.1)))) x)
      MeasureTheory.volume 0 1 ∧
    extDeriv (chernSimonsBoundaryForm (k + 1) A δA) x =
      -((k + 2 : ℝ)) • ∫ lam in (0 : ℝ)..1, lam • ∑ j : Fin (k + 1),
        castDiffForm (bdy_dMat_deg k j) (trForm (dMat (bdyTerm A δA lam j.1 (k - j.1)))) x := by
  rcases chernSimonsBoundaryForm_decomp hA hδA k with
    ⟨κ, instFin, c, formFam, hc, hform, hdecomp, hbd⟩; let _ := instFin
  have hdiff : ∀ s, Differentiable ℝ (formFam s) := fun s ↦ (hform s).differentiable (by simp)
  have hfun_ed : (fun lam : ℝ ↦ lam • ∑ j : Fin (k + 1),
      castDiffForm (bdy_dMat_deg k j) (trForm (dMat (bdyTerm A δA lam j.1 (k - j.1)))) x) =
      fun lam : ℝ ↦ ∑ s, c s lam • extDeriv (formFam s) x := funext fun lam ↦ by
    have hsm (j : Fin (k + 1)) : IsSmoothMatrixForm (bdyTerm A δA lam j.1 (k - j.1)) :=
      have hF := hA.deformedCurvature lam
      hA.wedgeMat ((hF.wedgePowMat j.1).wedgeMat (hδA.wedgeMat (hF.wedgePowMat (k - j.1))))
    have h1 := congrArg (fun φ ↦ extDeriv φ x) (funext fun y ↦ by
      simpa only [Pi.smul_apply] using (hdecomp lam y).symm :
      (fun y ↦ ∑ s, (c s lam • formFam s) y) = lam • fun y ↦ ∑ j : Fin (k + 1),
        castDiffForm (bdy_deg k j) (trForm (bdyTerm A δA lam j.1 (k - j.1))) y)
    rw [extDeriv_finset_sum Finset.univ _ fun s _ ↦ (hdiff s).const_smul (c s lam)] at h1
    simp_rw [extDeriv_smul] at h1; rw [h1, extDeriv_finset_sum Finset.univ]
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [extDeriv_castDiffForm, extDeriv_trForm (hsm j)]
    · intro j _; rw [castDiffForm_trForm]
      exact ((hsm j).cast (bdy_deg k j)).contDiff_trForm.differentiable (by simp)
  obtain ⟨hint_ed, hsum_ed⟩ := intervalIntegral_finset_sum Finset.univ
    (fun s lam ↦ c s lam • extDeriv (formFam s) x) 0 1
    fun s _ ↦ ((hc s).smul continuous_const).intervalIntegrable 0 1
  refine ⟨by rwa [hfun_ed], ?_⟩; rw [hbd, hfun_ed, hsum_ed]
  change extDeriv (-((k + 2 : ℝ)) • fun x ↦ ∑ s, ((∫ lam in (0 : ℝ)..1, c s lam) • formFam s) x)
    x = _
  rw [extDeriv_smul, extDeriv_finset_sum Finset.univ _
    fun s _ ↦ (hdiff s).const_smul (∫ lam in (0 : ℝ)..1, c s lam)]
  exact congrArg (-((k + 2 : ℝ)) • ·) (Finset.sum_congr rfl fun s _ ↦ by
    rw [extDeriv_smul, intervalIntegral.integral_smul_const])

end TransgressionVariation

section VariationTheorems
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

private lemma variation_bdy_alg {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (k : ℕ) (lam : ℝ) (x : E) :
    lam • ∑ j : Fin (k + 1), castDiffForm (bdy_dMat_deg k j)
      (trForm (dMat (bdyTerm A δA lam j.1 (k - j.1)))) x =
    lam • ∑ j : Fin (k + 1), castDiffForm (var_deg k j)
      (trForm (wedgeMat δA (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
        (wedgeMat (dMat A + (2 * lam) • wedgeMat A A)
          (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x -
    ∑ j : Fin (k + 1), castDiffForm (var_deg k j)
      (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
        (wedgeMat (lam • dMat δA + (lam ^ 2) • (wedgeMat A δA + wedgeMat δA A))
          (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x := by
  set F := deformedCurvature A lam; set F' := dMat A + (2 * lam) • wedgeMat A A
  set dF₁ := lam • dMat δA + (lam ^ 2) • (wedgeMat A δA + wedgeMat δA A)
  ext v; simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, castDiffForm_apply, smul_eq_mul]
  rw [← sum_fin_rev_trForm F' δA F k x v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trForm_dMat_bdyTerm hA hδA lam j.1 (k - j.1) x _, mul_sub,
    fin_cast_comp _ _ (rev_deg k j), fin_cast_comp _ _ (var_deg k j)]
  congr 1; rw [← show lam • (dMat δA + lam • (wedgeMat A δA + wedgeMat δA A)) = dF₁ by
    simp [dF₁, smul_add, smul_smul, sq], wedgeMat_smul_left, wedgeMat_smul_right,
    wedgeMat_smul_right, trForm_smul]; rfl

private lemma trForm_wedgeMat_wedgePowMatDeriv {k : ℕ} (X : MatrixDiffForm E m 1)
    (G₀ G₁ : MatrixDiffForm E m 2) (x : E) (v : Fin (2 * (k + 1) + 1) → E) :
    castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
        (trForm (wedgeMat X (wedgePowMatDeriv G₀ G₁ (k + 1)))) x v =
      (∑ j : Fin (k + 1), castDiffForm (var_deg k j)
        (trForm (wedgeMat X (wedgeMat (wedgePowMat G₀ j.1)
          (wedgeMat G₁ (wedgePowMat G₀ (k - j.1)))))) x) v := by
  simp only [castDiffForm_apply, ContinuousAlternatingMap.sum_apply, wedgePowMatDeriv,
    wedgeMat_sum_right, trForm_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [wedgeMat_castMatrixForm_right, trForm_castMatrixForm]; rfl

/-- Pointwise first variation of `CS_{2n+1}(\boldsymbol{A})` along `\boldsymbol{A} + t\,\delta
\boldsymbol{A}`: `(n + 1)\,\mathrm{Tr}(\delta\boldsymbol{A} \wedge \boldsymbol{F}^{\wedge n}) +
\mathrm{d}\Theta_{2n}(\boldsymbol{A}, \delta\boldsymbol{A})`. -/
theorem variation_chernSimonsForm (n : ℕ) {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (x : E) :
    HasDerivAt (fun t : ℝ ↦ chernSimonsForm n (A + t • δA) x)
      (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (((n + 1 : ℝ)) • trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n))) x +
        extDeriv (chernSimonsBoundaryForm n A δA) x) 0 := by
  cases n with
  | zero =>
    have hfun : (fun t : ℝ ↦ chernSimonsForm 0 (A + t • δA) x) =
        fun t : ℝ ↦ trForm A x + t • trForm δA x := by
      ext t v; simp [chernSimonsForm_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    have he0 : extDeriv (0 : E → E [⋀^Fin 0]→L[ℝ] ℝ) x = 0 := by
      ext w; rw [show (0 : E → E [⋀^Fin 0]→L[ℝ] ℝ) = fun _ ↦ 0 from rfl,
        extDeriv_apply (differentiableAt_const _)]; simp
    simpa [hfun, chernSimonsBoundaryForm_zero, he0] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (trForm δA x)).const_add (trForm A x)
  | succ k =>
    rcases chernSimonsForm_add_smul_decomp hA hδA (k + 1) with
      ⟨κ, instFin, pt, pt', plam, formFam, hpt, hplam, _, hdecomp, hcs⟩; let _ := instFin
    have hd_cs : HasDerivAt (fun t : ℝ ↦ chernSimonsForm (k + 1) (A + t • δA) x)
        ((((k + 1 : ℕ) + 1 : ℝ)) • ∑ s,
          pt' s • ((∫ lam in (0 : ℝ)..1, plam s lam) • formFam s x)) 0 := by
      simp_rw [hcs]; exact (HasDerivAt.fun_sum fun s _ ↦ (hpt s).smul_const
        ((∫ lam in (0 : ℝ)..1, plam s lam) • formFam s x)).const_smul (((k + 1 : ℕ) + 1 : ℝ))
    obtain ⟨hint_t, hsum_t⟩ := intervalIntegral_finset_sum Finset.univ
      (fun s lam ↦ (pt' s * plam s lam) • formFam s x) 0 1
      fun s _ ↦ ((continuous_const.mul (hplam s)).smul continuous_const).intervalIntegrable 0 1
    have hcomm_t : (∑ s, pt' s • ((∫ lam in (0 : ℝ)..1, plam s lam) • formFam s x)) =
        ∫ lam in (0 : ℝ)..1, ∑ s, (pt' s * plam s lam) • formFam s x := by
      rw [hsum_t]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_smul]
        simp_rw [smul_smul]
    have ht_pt (lam : ℝ) : ∑ s, (pt' s * plam s lam) • formFam s x =
        castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
          (trForm (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k + 1)))) x +
        ∑ j : Fin (k + 1), castDiffForm (var_deg k j)
          (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
            (wedgeMat (lam • dMat δA + (lam ^ 2) • (wedgeMat A δA + wedgeMat δA A))
              (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by
          omega) (trForm (wedgeMat (A + t • δA)
            (wedgePowMat (deformedCurvature (A + t • δA) lam) (k + 1)))) x)
          (∑ s, (pt' s * plam s lam) • formFam s x) 0 := by
        simp_rw [hdecomp _ lam x]
        exact HasDerivAt.fun_sum fun s _ ↦ ((hpt s).mul_const (plam s lam)).smul_const _
      let G₁ := lam • dMat δA + (lam ^ 2) • (wedgeMat A δA + wedgeMat δA A)
      have hG : ∀ i j, HasDerivAt (fun s : ℝ ↦ deformedCurvature (A + s • δA) lam i j x)
          (G₁ i j x) 0 := fun i j ↦ by
        rw [show (fun s : ℝ ↦ deformedCurvature (A + s • δA) lam i j x) = fun s : ℝ ↦
            (lam • dMat A + (lam ^ 2) • wedgeMat A A) i j x + s • G₁ i j x +
              (s ^ 2) • ((lam ^ 2) • wedgeMat δA δA) i j x from
          funext fun s ↦ by ext v; rw [deformedCurvature_add_smul hA hδA s lam]; simp [G₁]; ring]
        simpa using hasDerivAt_quad ((lam • dMat A + (lam ^ 2) • wedgeMat A A) i j x)
          (G₁ i j x) (((lam ^ 2) • wedgeMat δA δA) i j x) 0
      have h2 := hasDerivAt_castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
        (hasDerivAt_trForm_wedgeMat_left_curve (fun s ↦ A + s • δA)
          (fun s ↦ deformedCurvature (A + s • δA) lam) (X₀ := A) (X₁ := δA)
          (G₀ := deformedCurvature A lam) (G₁ := G₁) (t := (0 : ℝ)) (k + 1) (by simp) (by simp)
          (fun i j ↦ by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δA i j x)).const_add (A i j x)) hG)
      rw [h1.unique h2]; ext v; simp only [castDiffForm_apply, ContinuousAlternatingMap.add_apply]
      simpa only [castDiffForm_apply] using
        congrArg (_ + ·) (trForm_wedgeMat_wedgePowMatDeriv A (deformedCurvature A lam) G₁ x v)
    obtain ⟨hint_bdy, hbd_ed⟩ := chernSimonsBoundaryForm_extDeriv_eq hA hδA k x
    let g_sum : ℝ → E [⋀^Fin (2 * (k + 1) + 1)]→L[ℝ] ℝ := fun lam ↦
      (∑ s, (pt' s * plam s lam) • formFam s x) + lam • ∑ j : Fin (k + 1),
        castDiffForm (bdy_dMat_deg k j) (trForm (dMat (bdyTerm A δA lam j.1 (k - j.1)))) x
    have hderiv_ftc : ∀ lam ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ s • castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
          (trForm (wedgeMat δA (wedgePowMat (deformedCurvature A s) (k + 1)))) x)
          (g_sum lam) lam := fun lam _ ↦ by
      let F' := dMat A + (2 * lam) • wedgeMat A A
      have hG : ∀ i j, HasDerivAt (fun s ↦ deformedCurvature A s i j x) (F' i j x) lam :=
        fun i j ↦ by
          rw [show (fun s : ℝ ↦ deformedCurvature A s i j x) = fun s : ℝ ↦
              0 + s • dMat A i j x + (s ^ 2) • wedgeMat A A i j x from
            funext fun s ↦ by ext v; simp [deformedCurvature_def]]
          simpa [F'] using hasDerivAt_quad (0 : E [⋀^Fin 2]→L[ℝ] ℝ) (dMat A i j x)
            (wedgeMat A A i j x) lam
      have htr := hasDerivAt_castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
        (hasDerivAt_trForm_wedgeMat_left_curve (fun _ ↦ δA) (deformedCurvature A) (X₀ := δA)
          (X₁ := 0) (G₀ := deformedCurvature A lam) (G₁ := F') (k + 1) rfl rfl
          (fun i j ↦ hasDerivAt_const lam (δA i j x)) hG)
      refine ((hasDerivAt_id' lam).smul htr).congr_deriv ?_
      rw [show g_sum lam = castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
          (trForm (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k + 1)))) x +
          lam • ∑ j : Fin (k + 1), castDiffForm (var_deg k j)
            (trForm (wedgeMat δA (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
              (wedgeMat F' (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x by
        dsimp only [g_sum]; rw [ht_pt lam, variation_bdy_alg hA hδA k lam x]; abel]
      ext v; simp only [wedgeMat_zero_left, trForm_zero, Pi.zero_apply, zero_add, one_smul,
        castDiffForm_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, smul_eq_mul]; rw [add_comm]
      exact congrArg (_ + lam * ·) (by simpa only [castDiffForm_apply,
        ContinuousAlternatingMap.sum_apply] using
          trForm_wedgeMat_wedgePowMatDeriv δA (deformedCurvature A lam) F' x v)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ftc (hint_t.add hint_bdy)
    simp only [one_smul, deformedCurvature_one, zero_smul, sub_zero] at hftc
    dsimp only [g_sum] at hftc; rw [intervalIntegral.integral_add hint_t hint_bdy] at hftc
    convert hd_cs using 1; symm
    rw [hcomm_t, hbd_ed, eq_sub_of_add_eq hftc, smul_sub, castDiffForm_smul, Pi.smul_apply,
      show (k + 2 : ℝ) = ((k + 1 : ℕ) + 1 : ℝ) by push_cast; ring, neg_smul, sub_eq_add_neg]

private lemma isSmoothForm_of_contDiff {k : ℕ} {φ : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hφ : ContDiff ℝ ∞ φ) : TauCeti.IsSmoothForm 𝓘(ℝ, E) 0 φ :=
  TauCeti.isSmoothForm_modelSpace_iff.mpr (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ ∞))

private lemma chainIntegral_finset_sum {ι : Type*} {k : ℕ}
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, E) E k →₀ ℝ) (S : Finset ι)
    (ψ : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) (hψ : ∀ s ∈ S, ContDiff ℝ ∞ (ψ s)) (a : ι → ℝ) :
    TauCeti.chainIntegral c (fun x ↦ ∑ s ∈ S, a s • ψ s x) =
      ∑ s ∈ S, a s * TauCeti.chainIntegral c (ψ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact TauCeti.chainIntegral_zero_form c
  | @insert i S hi ih =>
    let φ₁ : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ k := a i • ψ i
    let φ₂ : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ k := fun x ↦ ∑ s ∈ S, a s • ψ s x
    have h1 := isSmoothForm_of_contDiff ((hψ i (Finset.mem_insert_self i S)).const_smul (a i))
    have h2 := isSmoothForm_of_contDiff
      (ContDiff.sum fun s hs ↦ (hψ s (Finset.mem_insert_of_mem hs)).const_smul (a s))
    rw [Finset.sum_insert hi, ← ih fun s hs ↦ hψ s (Finset.mem_insert_of_mem hs)]
    exact (congrArg (TauCeti.chainIntegral c) (funext fun x ↦ Finset.sum_insert hi :
        (fun x ↦ ∑ s ∈ insert i S, a s • ψ s x : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ k) = φ₁ + φ₂)).trans
      ((TauCeti.chainIntegral_add_form c h1 h2).trans
        (congrArg (· + TauCeti.chainIntegral c φ₂) (TauCeti.chainIntegral_smul_form c _ _)))

/-- First variation of `\mathcal{A}^{CS}_{2n+1}` over a smooth singular `(2n + 1)`-chain `c`. -/
theorem variation_chernSimonsAction (n : ℕ) {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, E) E (2 * n + 1) →₀ ℝ) :
    HasDerivAt (fun t : ℝ ↦ chernSimonsAction n (A + t • δA) c)
      ((n + 1 : ℝ) * TauCeti.chainIntegral c
          (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
            (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n)))) +
        TauCeti.chainIntegral c (extDeriv (chernSimonsBoundaryForm n A δA))) 0 := by
  rcases chernSimonsForm_add_smul_decomp hA hδA n with
    ⟨κ, instFin, pt, pt', plam, formFam, hpt, _, hform, _, hcs⟩; let _ := instFin
  let a : κ → ℝ := fun s ↦ (n + 1 : ℝ) * ∫ lam in (0 : ℝ)..1, plam s lam
  have hcs_eq (t : ℝ) :
      chernSimonsForm n (A + t • δA) = fun x ↦ ∑ s, (pt s t * a s) • formFam s x := by
    ext x v; rw [hcs t x]
    simp only [a, Finset.smul_sum, coe_smul, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  let bulk : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * n + 1) := castDiffForm
    (show 1 + 2 * n = 2 * n + 1 by omega) (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n)))
  let bdy : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * n + 1) := extDeriv (chernSimonsBoundaryForm n A δA)
  have hsum_pt' : (fun x ↦ ∑ s, (pt' s * a s) • formFam s x) = ((n + 1 : ℝ)) • castDiffForm
      (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n))) +
      extDeriv (chernSimonsBoundaryForm n A δA) := by
    ext x v
    have h1 : HasDerivAt (fun t : ℝ ↦ chernSimonsForm n (A + t • δA) x)
        (∑ s, (pt' s * a s) • formFam s x) 0 := by
      simp_rw [hcs_eq]; exact HasDerivAt.fun_sum fun s _ ↦ ((hpt s).mul_const (a s)).smul_const _
    simpa [castDiffForm_smul] using
      congrArg (fun φ ↦ φ v) (h1.unique (variation_chernSimonsForm n hA hδA x))
  have hbulk_cd : ContDiff ℝ ∞ (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n)))) := by
    rw [castDiffForm_trForm]
    exact ((hδA.wedgeMat (hA.curvatureForm.wedgePowMat n)).cast _).contDiff_trForm
  have hder_eq : (∑ s, (pt' s * a s) * TauCeti.chainIntegral c (formFam s)) =
      (n + 1 : ℝ) * TauCeti.chainIntegral c bulk + TauCeti.chainIntegral c bdy :=
    (chainIntegral_finset_sum c Finset.univ formFam (fun s _ ↦ hform s)
        (fun s ↦ pt' s * a s)).symm.trans
      ((congrArg (TauCeti.chainIntegral c) (hsum_pt' :
        (fun x ↦ ∑ s, (pt' s * a s) • formFam s x : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * n + 1)) =
        ((n + 1 : ℝ)) • bulk + bdy)).trans
      ((TauCeti.chainIntegral_add_form c
        (isSmoothForm_of_contDiff (hbulk_cd.const_smul ((n + 1 : ℝ)))) (isSmoothForm_of_contDiff
          (TauCeti.contDiff_extDeriv (hA.contDiff_chernSimonsBoundaryForm hδA n) (by simp)))).trans
      (congrArg (· + TauCeti.chainIntegral c bdy)
        ((TauCeti.chainIntegral_smul_form c ((n + 1 : ℝ)) bulk).trans (smul_eq_mul _ _)))))
  rw [show (fun t : ℝ ↦ chernSimonsAction n (A + t • δA) c) =
      fun t : ℝ ↦ ∑ s, (pt s t * a s) * TauCeti.chainIntegral c (formFam s) from funext fun t ↦ by
    rw [chernSimonsAction_def, hcs_eq t]
    exact chainIntegral_finset_sum c Finset.univ formFam (fun s _ ↦ hform s) (fun s ↦ pt s t * a s),
    ← hder_eq]
  exact HasDerivAt.fun_sum fun s _ ↦ ((hpt s).mul_const (a s)).mul_const _

end VariationTheorems

section CycleVariations

/-- Over any closed smooth singular `(2n + 1)`-cycle `c'` (`\partial c' = 0`), Stokes' theorem
eliminates `\mathrm{d}\Theta_{2n}` from `\delta CS_{2n+1}`, leaving
`(n + 1)\int_{c'} \mathrm{Tr}(\delta\boldsymbol{A} \wedge \boldsymbol{F}^{\wedge n})`. -/
theorem variation_chernSimonsIntegration_of_cycle {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (n : ℕ) {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA)
    {c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X (2 * n + 1)}
    (hc' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d (2 * n + 1) (2 * n)).hom c' = 0) :
    HasDerivAt
      (fun t : ℝ ↦ (TauCeti.integrationCochain (chernSimonsForm n (A + t • δA))).hom c')
      ((n + 1 : ℝ) * (TauCeti.integrationCochain (castDiffForm
        (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n))))).hom c') 0 := by
  let c :=
    (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainsLinearEquivFinsupp ℝ (2 * n + 1) c'
  have hcoch (φ : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * n + 1)) :
      (TauCeti.integrationCochain φ).hom c' = TauCeti.chainIntegral c φ :=
    TauCeti.integrationCochain_apply φ c'
  let ψ : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * n) := chernSimonsBoundaryForm n A δA
  have hψ : TauCeti.IsSmoothForm 𝓘(ℝ, E) 1 ψ := TauCeti.isSmoothForm_modelSpace_iff.mpr
    ((hA.contDiff_chernSimonsBoundaryForm hδA n).of_le (by simp))
  have hstokes : TauCeti.chainIntegral c (extDeriv (chernSimonsBoundaryForm n A δA)) = 0 :=
    (hcoch _).symm.trans ((congrArg (fun (η : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * n + 1)) ↦
      (TauCeti.integrationCochain η).hom c') (funext fun x ↦
        (TauCeti.mextDeriv_eq_extDeriv ψ x).symm)).trans
      (TauCeti.integrationCochain_mextDeriv_apply_eq_zero hψ hc'))
  have hfun : (fun t : ℝ ↦
      (TauCeti.integrationCochain (chernSimonsForm n (A + t • δA))).hom c') =
      fun t : ℝ ↦ chernSimonsAction n (A + t • δA) c := funext fun t ↦
    (hcoch (chernSimonsForm n (A + t • δA))).trans (chernSimonsAction_def n (A + t • δA) c).symm
  have hder : (n + 1 : ℝ) * TauCeti.chainIntegral c (castDiffForm
        (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n)))) +
      TauCeti.chainIntegral c (extDeriv (chernSimonsBoundaryForm n A δA)) =
      (n + 1 : ℝ) * (TauCeti.integrationCochain (castDiffForm
        (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) n))))).hom c' := by
    rw [hstokes, add_zero]; exact congrArg ((n + 1 : ℝ) * ·) (hcoch _).symm
  exact hfun ▸ hder ▸ variation_chernSimonsAction n hA hδA c

/-- For `n \ge 1`, every flat connection (`\boldsymbol{F}(\boldsymbol{A}) = 0`) is a critical
point of `\mathcal{A}^{CS}_{2n+1}` integrated over any closed smooth singular `(2n + 1)`-cycle. -/
theorem variation_chernSimonsIntegration_of_curvature_eq_zero {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (n : ℕ) (hn : 1 ≤ n) {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (hF : curvatureForm A = 0)
    {c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X (2 * n + 1)}
    (hc' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d (2 * n + 1) (2 * n)).hom c' = 0) :
    HasDerivAt
      (fun t : ℝ ↦ (TauCeti.integrationCochain (chernSimonsForm n (A + t • δA))).hom c') 0 0 := by
  cases n with
  | zero => omega
  | succ k =>
    let η : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ (2 * (k + 1) + 1) :=
      castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
        (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) (k + 1))))
    have h0_eq : η = 0 := by
      change castDiffForm (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
        (trForm (wedgeMat δA (wedgePowMat (curvatureForm A) (k + 1)))) =
        (0 : E → E [⋀^Fin (2 * (k + 1) + 1)]→L[ℝ] ℝ)
      rw [hF, wedgePowMat_succ, wedgeMat_zero_right, wedgeMat_zero_right, trForm_zero,
        castDiffForm_zero]
    have hder0 : (((k + 1 : ℕ) + 1 : ℝ)) * (TauCeti.integrationCochain η).hom c' = 0 := by
      rw [h0_eq, TauCeti.integrationCochain_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
        mul_zero]
    exact hder0 ▸ variation_chernSimonsIntegration_of_cycle (k + 1) hA hδA hc'

end CycleVariations

end Papers.arxiv_2305_03182
