module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, "Normed spaces using
   intrinsically Lipschitz sections and Extension Theorem for the intrinsically H\"older
   sections", arXiv:2301.01735 (v1), https://arxiv.org/abs/2301.01735. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01735.IntrinsicHolder
public import Papers.arxiv_2301_01735.LevelSetExtension
public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic

/-!
# Errata Counterexamples for Level-Set Extensions (`arXiv:2301.01735v1`, Section 4)

Explicit counterexamples and impossibility theorems for Section 4 (`Normed.tex`, lines 575–648) of
Daniela Di Donato, *Normed spaces using intrinsically Lipschitz sections and Extension Theorem for
the intrinsically H\"older sections* (`arXiv:2301.01735v1`), proved under standard Lean axioms and
stated directly on `fiberStepMap` from `Papers.«arxiv-2301.01735».LevelSetExtension`.

## Main declarations

* `erratum_missing_k_factor_counterexample` and `erratum_missing_k_factor_linear_section`:
  counterexamples on the Euclidean plane showing that the unscaled supremum ansatz
  `sup_{x₀} f_{x₀}` with step parameter `α := k * L + 1` yields `f_{x₀}(xBar) = 13 / 3 > 0`,
  violating `φ(Y') ⊆ f⁻¹(0)` when `ρ` is `k`-bi-Lipschitz equivalent to `dist` with `k = 3`.
* `erratum_delta_lipschitz_domain_counterexample`: warped geodesic plane (`WarpedPlane`) on which
  `δ` is `1`-Lipschitz on `{x | |τ x| ≤ δ x}`, yet `f_{x₀}` fails both `2k(Lk + 2)`-Lipschitz and
  `2k(Lk^2 + 2)`-Lipschitz global bounds when `δ` is not `k`-Lipschitz on the full middle strip
  `{x | |τ x - τ x₀| ≤ 2 * α * δ x}`.
* `twoCoordVec`, `erratum_codim_two_domain_incompatibility_of_surjective`, and
  `erratum_codim_two_domain_incompatibility`: impossibility of covering coordinate level sets
  `τ_i⁻¹(t₀)` by sections defined only on coordinate-axis slices of `Y × (Fin s → ℝ)` for `s ≥ 2`
  and nonempty `Y`.
* `erratum_codim_two_noninjective_without_fiber_constancy`: counterexample on
  `ℝ × EuclideanSpace ℝ (Fin 2)` showing that fiber-varying `δ₁, δ₂` destroy fiberwise injectivity
  and antilipschitzness of `f = (f₁, f₂)` on `π ⁻¹' {0}`.

## Source correspondence

* Theorem 4.1 proof ansatz, eq. (11) (`arXiv:2301.01735v1`, `Normed.tex`, lines 610–618, 638):
  `erratum_missing_k_factor_counterexample` and `erratum_missing_k_factor_linear_section`.
* Theorem 4.1, Hypothesis (2) (`arXiv:2301.01735v1`, `Normed.tex`, lines 582, 612, 625):
  `erratum_delta_lipschitz_domain_counterexample`.
* Theorem 4.1, Hypothesis (1) (`arXiv:2301.01735v1`, `Normed.tex`, line 581):
  `twoCoordVec`, `twoCoordVec_not_mem_axis`, `no_mem_range_section_axis`,
  `erratum_codim_two_domain_incompatibility_of_surjective`, and
  `erratum_codim_two_domain_incompatibility`.
* Theorem 4.1, Step 2 (`arXiv:2301.01735v1`, `Normed.tex`, lines 627, 646):
  `erratum_codim_two_noninjective_without_fiber_constancy`.
-/

public section

namespace Papers.arxiv_2301_01735

open scoped NNReal


section SharedHelpers

private lemma min_sub_min_bounds {a₁ a₂ b₁ b₂ c d : ℝ}
    (ha₁ : c ≤ a₁ - a₂) (ha₂ : a₁ - a₂ ≤ d) (hb₁ : c ≤ b₁ - b₂) (hb₂ : b₁ - b₂ ≤ d) :
    c ≤ min a₁ b₁ - min a₂ b₂ ∧ min a₁ b₁ - min a₂ b₂ ≤ d := by
  refine ⟨le_sub_iff_add_le.mpr (le_min (by linarith [min_le_left a₂ b₂])
    (by linarith [min_le_right a₂ b₂])), ?_⟩
  rcases le_total a₂ b₂ with h | h
  · rw [min_eq_left h]; linarith [min_le_left a₁ b₁]
  · rw [min_eq_right h]; linarith [min_le_right a₁ b₁]

private lemma max_sub_max_bounds {a₁ a₂ b₁ b₂ c d : ℝ}
    (ha₁ : c ≤ a₁ - a₂) (ha₂ : a₁ - a₂ ≤ d) (hb₁ : c ≤ b₁ - b₂) (hb₂ : b₁ - b₂ ≤ d) :
    c ≤ max a₁ b₁ - max a₂ b₂ ∧ max a₁ b₁ - max a₂ b₂ ≤ d := by
  refine ⟨?_, sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left a₂ b₂])
    (by linarith [le_max_right a₂ b₂]))⟩
  rcases le_total a₂ b₂ with h | h
  · rw [max_eq_right h]; linarith [le_max_right a₁ b₁]
  · rw [max_eq_left h]; linarith [le_max_left a₁ b₁]

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| :=
  abs_le.mpr (min_sub_min_bounds (by linarith [neg_le_abs (a - b)]) (le_abs_self _)
    (by simp [abs_nonneg]) (by simp [abs_nonneg]))

private lemma abs_max_sub_max_le (a b c : ℝ) : |max c a - max c b| ≤ |a - b| :=
  abs_le.mpr (max_sub_max_bounds (by simp [abs_nonneg]) (by simp [abs_nonneg])
    (by linarith [neg_le_abs (a - b)]) (le_abs_self _))

private abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)
private def euc2Vec (a b : ℝ) : Euc2 := WithLp.toLp 2 ![a, b]
private lemma euc2Vec_zero (a b : ℝ) : (euc2Vec a b) 0 = a := rfl
private lemma euc2Vec_one (a b : ℝ) : (euc2Vec a b) 1 = b := rfl

private lemma euc2_dist_sq (x y : Euc2) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]

private lemma abs_sub_apply_le_dist (x y : Euc2) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - y) i)

end SharedHelpers

section MissingKFactorCounterexample

private def mkProj (x : Euc2) : Unit × ℝ := ((), x 0)
private def mkTau (x : Euc2) : ℝ := 3 * x 1
private noncomputable def mkRho (p : Euc2 × Euc2) : ℝ := (1 / 3 : ℝ) * dist p.1 p.2
private noncomputable def mkPsi (t₀ : ℝ) (q : Unit × ℝ) : Euc2 := euc2Vec q.2 (t₀ / 3)
private noncomputable def mkClamp (t : ℝ) : ℝ := (3 / 2 : ℝ) * max 0 (min t 1)
private noncomputable def mkPhi (q : Unit × ℝ) : Euc2 := euc2Vec q.2 (mkClamp q.2)
private noncomputable def mkPhiLin (q : Unit × ℝ) : Euc2 := euc2Vec q.2 ((3 / 2 : ℝ) * q.2)

private lemma isOpenQuotientMap_mkProj : IsOpenQuotientMap mkProj where
  surjective q := ⟨euc2Vec q.2 0, by ext; rfl⟩
  continuous := Continuous.prodMk continuous_const
    (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0)
  isOpenMap U hU := by
    rw [isOpen_iff_forall_mem_open]; rintro ⟨⟨⟩, y₀⟩ ⟨x₀, hx₀, hEq⟩
    have hy₀ : x₀ 0 = y₀ := congrArg Prod.snd hEq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    refine ⟨Prod.snd ⁻¹' Metric.ball y₀ r, ?_, Metric.isOpen_ball.preimage continuous_snd,
      by simp [Metric.mem_ball, hr]⟩
    rintro ⟨⟨⟩, y⟩ hy; refine ⟨euc2Vec y (x₀ 1), hball ?_, by ext; rfl⟩
    rw [Metric.mem_ball, euc2_dist_sq, euc2Vec_zero, euc2Vec_one, hy₀, sub_self,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    simpa [Metric.mem_ball, Real.dist_eq] using hy

private lemma infDist_mkProj_eq (x : Euc2) (q : Unit × ℝ) :
    Metric.infDist x (mkProj ⁻¹' {q}) = |x 0 - q.2| := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨euc2Vec q.2 0, by ext; rfl⟩).mpr fun z hz ↦ ?_)
  · have hle := Metric.infDist_le_dist_of_mem (x := x)
      (show euc2Vec q.2 (x 1) ∈ mkProj ⁻¹' {q} from by ext; rfl)
    have hd : dist x (euc2Vec q.2 (x 1)) = |x 0 - q.2| := by
      rw [euc2_dist_sq, euc2Vec_zero, euc2Vec_one, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, Real.sqrt_sq_eq_abs]
    rwa [hd] at hle
  · simpa [show z 0 = q.2 from congrArg Prod.snd hz] using abs_sub_apply_le_dist x z 0

private lemma isIntrinsicLipschitz_mkPhi_aux (g : ℝ → ℝ)
    (hglip : ∀ a b, |g a - g b| ≤ (3 / 2 : ℝ) * |a - b|) :
    IsIntrinsicLipschitzSection mkProj 2 (fun q : Unit × ℝ ↦ euc2Vec q.2 (g q.2)) := by
  rw [isIntrinsicLipschitzSection_iff]; refine ⟨fun q ↦ by ext; rfl, fun q₁ q₂ ↦ ?_⟩
  rw [infDist_mkProj_eq, euc2Vec_zero, euc2_dist_sq, euc2Vec_zero, euc2Vec_zero, euc2Vec_one,
    euc2Vec_one]
  have hc := abs_le.mp (hglip q₁.2 q₂.2)
  have hsq1 : (g q₁.2 - g q₂.2) ^ 2 ≤ ((3 / 2 : ℝ) * |q₁.2 - q₂.2|) ^ 2 := sq_le_sq' hc.1 hc.2
  rw [mul_pow, sq_abs] at hsq1
  calc √((q₁.2 - q₂.2) ^ 2 + (g q₁.2 - g q₂.2) ^ 2)
      ≤ √(4 * (q₁.2 - q₂.2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (q₁.2 - q₂.2)])
    _ = √((2 * |q₁.2 - q₂.2|) ^ 2) := by rw [mul_pow, sq_abs]; norm_num
    _ = 2 * |q₁.2 - q₂.2| := Real.sqrt_sq (by positivity)

/-- Counterexample to the unscaled supremum extension ansatz with `α := k * L + 1`: when `ρ` is
`k`-bi-Lipschitz equivalent to `dist` with `k = 3` (`ρ = (1 / 3) * dist`), on the Euclidean
geodesic plane with `Y = Unit`, `π(x₁, x₂) = ((), x₁)`, `τ(x₁, x₂) = 3 * x₂`, and `L = 2`, all
standing hypotheses hold, yet `fiberStepMap` at `α = 7` evaluates to `13 / 3 > 0` on the graph,
breaking `Set.range φ ⊆ f ⁻¹' {0}`. -/
theorem erratum_missing_k_factor_counterexample :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : TauCeti.IsGeodesicSpace X) (_ : TopologicalSpace Y)
      (π : X → Y × ℝ) (τ : X → ℝ) (ρ : X × X → ℝ) (ψ₀ : ℝ → (Y × ℝ) → X)
      (φ : (Y × ℝ) → X) (x₀ xBar : X),
      let k : ℝ := 3
      let L : ℝ := 2
      let α : ℝ := k * L + 1
      let fStep := fun (z x : X) ↦ fiberStepMap α (τ z) (ρ (z, ψ₀ (τ z) (π x))) (τ x)
      let f := fun (x : X) ↦ ⨆ z : Set.range φ, fStep z.1 x
      IsOpenQuotientMap π ∧ LipschitzWith 3 τ ∧
      (∀ q : Y × ℝ, ∀ x₁ ∈ π ⁻¹' {q}, ∀ x₂ ∈ π ⁻¹' {q},
        k⁻¹ * dist x₁ x₂ ≤ |τ x₁ - τ x₂| ∧ |τ x₁ - τ x₂| ≤ k * dist x₁ x₂) ∧
      (∀ a b : X, k⁻¹ * dist a b ≤ ρ (a, b) ∧ ρ (a, b) ≤ k * dist a b) ∧
      (∀ t₀ : ℝ, IsIntrinsicLipschitzSection π k (ψ₀ t₀) ∧ Set.range (ψ₀ t₀) = τ ⁻¹' {t₀}) ∧
      (∀ t₀ : ℝ, ∀ z ∈ τ ⁻¹' {t₀}, LipschitzWith 3 (fun x ↦ ρ (z, ψ₀ t₀ (π x)))) ∧
      IsIntrinsicLipschitzSection π L φ ∧ x₀ ∈ Set.range φ ∧ xBar ∈ Set.range φ ∧
      fStep x₀ xBar = 13 / 3 ∧
      (∀ x : X, BddAbove (Set.range fun z : Set.range φ ↦ fStep z.1 x)) ∧
      0 < f xBar ∧ ¬ (Set.range φ ⊆ f ⁻¹' {0}) := by
  have heval : fiberStepMap ((3 : ℝ) * 2 + 1) (mkTau (mkPhi ((), 0)))
      (mkRho (mkPhi ((), 0), mkPsi (mkTau (mkPhi ((), 0))) (mkProj (mkPhi ((), 1)))))
      (mkTau (mkPhi ((), 1))) = 13 / 3 := by
    have hx₀ : mkTau (mkPhi ((), 0)) = 0 := by
      simp only [mkTau, mkPhi, mkClamp, euc2Vec_one]; norm_num
    have hxBar : mkTau (mkPhi ((), 1)) = 9 / 2 := by
      simp only [mkTau, mkPhi, mkClamp, euc2Vec_one]; norm_num
    have hd : mkRho (mkPhi ((), 0), mkPsi 0 (mkProj (mkPhi ((), 1)))) = 1 / 3 := by
      simp only [mkRho, zero_div, mkPsi, mkProj, mkPhi, mkClamp]
      rw [euc2_dist_sq, euc2Vec_zero, euc2Vec_zero, euc2Vec_zero, euc2Vec_one, euc2Vec_one]
      norm_num
    rw [hx₀, hxBar, hd, fiberStepMap_of_abs_le] <;> norm_num
  have hbdd : ∀ x : Euc2, BddAbove (Set.range fun z : Set.range mkPhi ↦
      fiberStepMap ((3 : ℝ) * 2 + 1) (mkTau z.1)
        (mkRho (z.1, mkPsi (mkTau z.1) (mkProj x))) (mkTau x)) := fun x ↦ by
    refine ⟨3 * (|mkTau x| + 9 / 2), ?_⟩; rintro _ ⟨⟨_, q, rfl⟩, rfl⟩
    have hle := fiberStepMap_le_three_mul_abs (α := (3 : ℝ) * 2 + 1) (τ₀ := mkTau (mkPhi q))
      (δ := mkRho (mkPhi q, mkPsi (mkTau (mkPhi q)) (mkProj x))) (τx := mkTau x)
      (by norm_num) (by simp only [mkRho]; positivity)
    have hq : |mkTau (mkPhi q)| ≤ 9 / 2 := by
      have h0 : 0 ≤ mkClamp q.2 := mul_nonneg (by norm_num) (le_max_left 0 _)
      have h1 : mkClamp q.2 ≤ 3 / 2 :=
        mul_le_of_le_one_right (by norm_num) (max_le (by norm_num) (min_le_right q.2 1))
      simp only [mkTau, mkPhi, euc2Vec_one]; rw [abs_of_nonneg (by linarith)]; linarith
    exact hle.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by norm_num))
  have hsup : (13 / 3 : ℝ) ≤ ⨆ z : Set.range mkPhi,
      fiberStepMap ((3 : ℝ) * 2 + 1) (mkTau z.1)
        (mkRho (z.1, mkPsi (mkTau z.1) (mkProj (mkPhi ((), 1))))) (mkTau (mkPhi ((), 1))) :=
    heval ▸ le_ciSup (hbdd (mkPhi ((), 1))) ⟨mkPhi ((), 0), ⟨((), 0), rfl⟩⟩
  have hφ : IsIntrinsicLipschitzSection mkProj 2 mkPhi := by
    refine isIntrinsicLipschitz_mkPhi_aux mkClamp fun a b ↦ ?_
    simp only [mkClamp, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le _ _ 0).trans (abs_min_sub_min_le a b 1))
      (by norm_num)
  refine ⟨Euc2, Unit, inferInstance, inferInstance, inferInstance,
    mkProj, mkTau, mkRho, mkPsi, mkPhi, mkPhi ((), 0), mkPhi ((), 1),
    isOpenQuotientMap_mkProj, ?_, ?_, ?_, ?_, ?_, hφ, ⟨((), 0), rfl⟩, ⟨((), 1), rfl⟩,
    heval, hbdd, lt_of_lt_of_le (by norm_num) hsup, fun hsub ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := abs_sub_apply_le_dist x y 1
    simp only [mkTau, Real.dist_eq, NNReal.coe_ofNat, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  · intro q x₁ hx₁ x₂ hx₂
    have h10 : x₁ 0 = q.2 := congrArg Prod.snd hx₁
    have h20 : x₂ 0 = q.2 := congrArg Prod.snd hx₂
    have hdist : dist x₁ x₂ = |x₁ 1 - x₂ 1| := by
      rw [euc2_dist_sq, h10, h20, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add,
        Real.sqrt_sq_eq_abs]
    simp only [mkTau, hdist, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    constructor <;> linarith [abs_nonneg (x₁ 1 - x₂ 1)]
  · intro a b; simp only [mkRho]; constructor <;> linarith [dist_nonneg (x := a) (y := b)]
  · intro t₀; refine ⟨?_, ?_⟩
    · rw [isIntrinsicLipschitzSection_iff]; refine ⟨fun q ↦ by ext; rfl, fun q₁ q₂ ↦ ?_⟩
      rw [infDist_mkProj_eq, euc2_dist_sq]
      simp only [mkPsi, euc2Vec_zero, euc2Vec_one, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, Real.sqrt_sq_eq_abs]; linarith [abs_nonneg (q₁.2 - q₂.2)]
    · ext x; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun ⟨q, hq⟩ ↦ by rw [← hq]; simp [mkTau, mkPsi, euc2Vec_one]; ring, fun hx ↦ ?_⟩
      refine ⟨((), x 0), ?_⟩; ext i; fin_cases i
      · rfl
      · change t₀ / 3 = x 1; have hx' : 3 * x 1 = t₀ := hx; linarith
  · intro t₀ z hz; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hz1 : t₀ / 3 = z 1 := by have hz' : 3 * z 1 = t₀ := hz; linarith
    have hd : ∀ w : Euc2, dist z (mkPsi t₀ (mkProj w)) = |z 0 - w 0| := fun w ↦ by
      rw [euc2_dist_sq, mkPsi, mkProj, euc2Vec_zero, euc2Vec_one, hz1, sub_self,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    simp only [mkRho, Real.dist_eq, hd, NNReal.coe_ofNat, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have htri : |(|z 0 - x 0| - |z 0 - y 0|)| ≤ |x 0 - y 0| := by
      rw [abs_sub_comm (x 0) (y 0)]
      simpa [sub_sub_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (z 0 - x 0) (z 0 - y 0)
    linarith [htri.trans (abs_sub_apply_le_dist x y 0), dist_nonneg (x := x) (y := y)]
  · have hzero : (⨆ z : Set.range mkPhi,
        fiberStepMap ((3 : ℝ) * 2 + 1) (mkTau z.1)
          (mkRho (z.1, mkPsi (mkTau z.1) (mkProj (mkPhi ((), 1)))))
          (mkTau (mkPhi ((), 1)))) = 0 := hsub ⟨((), 1), rfl⟩
    rw [hzero] at hsup; norm_num at hsup

/-- Companion witness using the unbounded linear section `φ((), x₁) = (x₁, (3 / 2) * x₁)`, where
the `α = 7` step family is bounded above on `[0, 1]` with supremum at least `13 / 3` and
unbounded above over `Unit × ℝ`. -/
theorem erratum_missing_k_factor_linear_section :
    let X := EuclideanSpace ℝ (Fin 2)
    let π : X → Unit × ℝ := fun x ↦ ((), x 0)
    let τ : X → ℝ := fun x ↦ 3 * x 1
    let ρ : X × X → ℝ := fun p ↦ (1 / 3 : ℝ) * dist p.1 p.2
    let ψ₀ : ℝ → (Unit × ℝ) → X := fun t₀ q ↦ WithLp.toLp 2 ![q.2, t₀ / 3]
    let φ : (Unit × ℝ) → X := fun q ↦ WithLp.toLp 2 ![q.2, (3 / 2 : ℝ) * q.2]
    let fStep := fun (z x : X) ↦ fiberStepMap 7 (τ z) (ρ (z, ψ₀ (τ z) (π x))) (τ x)
    let S : Set (Unit × ℝ) := {q | q.2 ∈ Set.Icc (0 : ℝ) 1}
    IsIntrinsicLipschitzSection π 2 φ ∧ fStep (φ ((), 0)) (φ ((), 1)) = 13 / 3 ∧
    BddAbove (Set.range fun q : S ↦ fStep (φ q.1) (φ ((), 1))) ∧
    (13 / 3 : ℝ) ≤ (⨆ q : S, fStep (φ q.1) (φ ((), 1))) ∧
    ¬ BddAbove (Set.range fun q : Unit × ℝ ↦ fStep (φ q) (φ ((), 1))) := by
  let s : ℝ → ℝ := fun t ↦ fiberStepMap 7 (mkTau (mkPhiLin ((), t)))
    (mkRho (mkPhiLin ((), t), mkPsi (mkTau (mkPhiLin ((), t))) (mkProj (mkPhiLin ((), 1)))))
    (mkTau (mkPhiLin ((), 1)))
  have hstep : ∀ t : ℝ, s t = fiberStepMap 7 (9 / 2 * t) (|t - 1| / 3) (9 / 2) := fun t ↦ by
    have hd :
        mkRho (mkPhiLin ((), t), mkPsi (mkTau (mkPhiLin ((), t))) (mkProj (mkPhiLin ((), 1)))) =
          |t - 1| / 3 := by
      simp only [mkRho, mkPsi, mkProj, mkPhiLin, mkTau, euc2Vec_zero, euc2Vec_one]
      rw [show 3 * ((3 / 2 : ℝ) * t) / 3 = (3 / 2 : ℝ) * t by ring, euc2_dist_sq,
        euc2Vec_zero, euc2Vec_zero, euc2Vec_one, euc2Vec_one, sub_self,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; ring
    have ht0 : mkTau (mkPhiLin ((), t)) = 9 / 2 * t := by
      simp only [mkTau, mkPhiLin, euc2Vec_one]; ring
    have ht1 : mkTau (mkPhiLin ((), 1)) = 9 / 2 := by
      simp only [mkTau, mkPhiLin, euc2Vec_one]; norm_num
    change fiberStepMap 7 _ _ _ = _; rw [hd, ht0, ht1]
  have hφ : IsIntrinsicLipschitzSection mkProj 2 mkPhiLin :=
    isIntrinsicLipschitz_mkPhi_aux (fun t ↦ (3 / 2 : ℝ) * t) fun a b ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
  have hstep0 : s 0 = 13 / 3 := by rw [hstep 0, fiberStepMap_of_abs_le] <;> norm_num
  have hbdd :
      BddAbove (Set.range fun q : {q : Unit × ℝ | q.2 ∈ Set.Icc (0 : ℝ) 1} ↦ s q.1.2) := by
    refine ⟨27, ?_⟩; rintro _ ⟨⟨⟨⟨⟩, t⟩, ht⟩, rfl⟩
    have hle := (hstep t).symm ▸ fiberStepMap_le_three_mul_abs (α := (7 : ℝ))
      (τ₀ := 9 / 2 * t) (δ := |t - 1| / 3) (τx := 9 / 2) (by norm_num) (by positivity)
    rw [show (9 / 2 : ℝ) - 9 / 2 * t = 9 / 2 * (1 - t) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2), abs_of_nonneg (by linarith [ht.1, ht.2])]
      at hle
    linarith [ht.1, ht.2]
  refine ⟨hφ, hstep0, hbdd, hstep0 ▸ le_ciSup hbdd ⟨((), 0), ⟨le_refl 0, zero_le_one⟩⟩, ?_⟩
  rintro ⟨M, hM⟩
  have hval : ∀ t : ℝ, t ≤ 0 → s t = (13 / 3 : ℝ) * (1 - t) := fun t ht ↦ by
    rw [hstep t, abs_of_nonpos (by linarith), fiberStepMap_of_abs_le]
    · ring
    · rw [show (9 / 2 : ℝ) - 9 / 2 * t = 9 / 2 * (1 - t) by ring,
        abs_of_nonneg (by linarith)]; linarith
  have hbound : s (-(|M| + 1)) ≤ M := hM (Set.mem_range_self ((), -(|M| + 1)))
  rw [hval (-(|M| + 1)) (by linarith [abs_nonneg M])] at hbound
  linarith [le_abs_self M, abs_nonneg M]

end MissingKFactorCounterexample

section DeltaLipschitzDomainCounterexample

private noncomputable def warpBump (y : ℝ) : ℝ :=
  max 0 (min ((9 / 10 : ℝ) * (y - 1)) ((3 / 10 : ℝ) * (5 - y)))

private noncomputable def warpX (y t : ℝ) : ℝ := y - min (warpBump y) (max 0 (t - y))

private lemma warpX_eq_of_abs_le {y t : ℝ} (h : |t| ≤ |y|) : warpX y t = y := by
  by_cases hy : y ≤ 0
  · have hb : warpBump y = 0 := max_eq_left (min_le_of_left_le (by linarith))
    simp only [warpX, hb]; rw [min_eq_left (le_max_left 0 _), sub_zero]
  · push Not at hy
    have hty : t ≤ y := (le_abs_self t).trans (h.trans_eq (abs_of_pos hy))
    simp only [warpX, warpBump]
    rw [max_eq_left (sub_nonpos.mpr hty), min_eq_right (le_max_left 0 _), sub_zero]

private lemma warpX_slope_y {y₁ y₂ t : ℝ} (hy : y₂ ≤ y₁) :
    (1 / 10 : ℝ) * (y₁ - y₂) ≤ warpX y₁ t - warpX y₂ t ∧
      warpX y₁ t - warpX y₂ t ≤ 2 * (y₁ - y₂) := by
  have hm := min_sub_min_bounds (c := -(3 / 10 : ℝ) * (y₁ - y₂)) (d := (9 / 10 : ℝ) * (y₁ - y₂))
    (a₁ := (9 / 10 : ℝ) * (y₁ - 1)) (a₂ := (9 / 10 : ℝ) * (y₂ - 1))
    (b₁ := (3 / 10 : ℝ) * (5 - y₁)) (b₂ := (3 / 10 : ℝ) * (5 - y₂))
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hb := max_sub_max_bounds (c := -(3 / 10 : ℝ) * (y₁ - y₂)) (d := (9 / 10 : ℝ) * (y₁ - y₂))
    (a₁ := 0) (a₂ := 0) (by linarith) (by linarith) hm.1 hm.2
  change -(3 / 10 : ℝ) * (y₁ - y₂) ≤ warpBump y₁ - warpBump y₂ ∧
    warpBump y₁ - warpBump y₂ ≤ (9 / 10 : ℝ) * (y₁ - y₂) at hb
  have hx : ∀ y : ℝ, warpX y t = max (y - warpBump y) (min y (2 * y - t)) := fun y ↦ by
    simp only [warpX]
    rcases le_total (warpBump y) (max 0 (t - y)) with h1 | h1 <;>
        rcases le_total 0 (t - y) with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2] at *
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_left h2] at h1
      rw [max_eq_left h2, min_eq_left h1, min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_right h2] at h1; rw [max_eq_right h2, min_eq_right h1]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left h2] at h1
      rw [max_eq_left h2, min_eq_right h1, min_eq_left (by linarith), max_eq_right (by linarith),
        sub_zero]
  have hq := min_sub_min_bounds (c := (1 / 10 : ℝ) * (y₁ - y₂)) (d := 2 * (y₁ - y₂))
    (a₁ := y₁) (a₂ := y₂) (b₁ := 2 * y₁ - t) (b₂ := 2 * y₂ - t)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hx y₁, hx y₂]
  exact max_sub_max_bounds (c := (1 / 10 : ℝ) * (y₁ - y₂)) (d := 2 * (y₁ - y₂))
    (by linarith [hb.1]) (by linarith [hb.2]) hq.1 hq.2

private lemma warpX_lipschitz_t (y t₁ t₂ : ℝ) : |warpX y t₁ - warpX y t₂| ≤ |t₁ - t₂| := by
  simp only [warpX]
  rw [show (y - min (warpBump y) (max 0 (t₁ - y))) - (y - min (warpBump y) (max 0 (t₂ - y))) =
    min (max 0 (t₂ - y)) (warpBump y) - min (max 0 (t₁ - y)) (warpBump y) by
    rw [min_comm (warpBump y), min_comm (warpBump y)]; ring]
  refine (abs_min_sub_min_le _ _ _).trans ((abs_max_sub_max_le _ _ 0).trans_eq ?_)
  rw [sub_sub_sub_cancel_right, abs_sub_comm]

private lemma continuous_warpX : Continuous (fun p : ℝ × ℝ ↦ warpX p.1 p.2) := by
  simp only [warpX, warpBump]; fun_prop

private lemma warpProd_bijective :
    Function.Bijective (fun p : ℝ × ℝ ↦ (warpX p.1 p.2, p.2)) := by
  refine ⟨fun p q h ↦ ?_, fun ⟨u, t⟩ ↦ ?_⟩
  · obtain ⟨hfst, hsnd⟩ := Prod.mk.inj h; refine Prod.ext ?_ hsnd; rw [hsnd] at hfst
    rcases le_total p.1 q.1 with hpq | hqp
    · have := (warpX_slope_y (t := q.2) hpq).1; linarith
    · have := (warpX_slope_y (t := q.2) hqp).1; linarith
  · have hb1 : warpBump (min 1 u) = 0 :=
      max_eq_left (min_le_of_left_le (by linarith [min_le_left (1 : ℝ) u]))
    have hb5 : warpBump (max 5 u) = 0 :=
      max_eq_left (min_le_of_right_le (by linarith [le_max_left (5 : ℝ) u]))
    have h1 : warpX (min 1 u) t = min 1 u := by
      simp only [warpX, hb1]; rw [min_eq_left (le_max_left 0 _), sub_zero]
    have h5 : warpX (max 5 u) t = max 5 u := by
      simp only [warpX, hb5]; rw [min_eq_left (le_max_left 0 _), sub_zero]
    have hu : u ∈ Set.Icc (warpX (min 1 u) t) (warpX (max 5 u) t) := by
      rw [h1, h5]; exact ⟨min_le_right 1 u, le_max_right 5 u⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc
      ((min_le_left 1 u).trans (by linarith [le_max_left 5 u]))
      (continuous_warpX.comp (Continuous.prodMk_left t)).continuousOn hu
    exact ⟨(y, t), Prod.ext hy rfl⟩

private lemma warpProd_fst_dist_le (p q : ℝ × ℝ) :
    |p.1 - q.1| ≤ 20 * dist (warpX p.1 p.2, p.2) (warpX q.1 q.2, q.2) := by
  have ht : |p.2 - q.2| ≤ dist (warpX p.1 p.2, p.2) (warpX q.1 q.2, q.2) := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hu : |warpX p.1 p.2 - warpX q.1 q.2| ≤ dist (warpX p.1 p.2, p.2) (warpX q.1 q.2, q.2) := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : (1 / 10 : ℝ) * |p.1 - q.1| ≤ |warpX p.1 p.2 - warpX q.1 p.2| := by
    rcases le_total p.1 q.1 with hpq | hqp
    · have h1 := (warpX_slope_y (t := p.2) hpq).1
      rw [abs_of_nonpos (sub_nonpos.mpr hpq), abs_of_nonpos (by linarith)]; linarith
    · have h1 := (warpX_slope_y (t := p.2) hqp).1
      rw [abs_of_nonneg (sub_nonneg.mpr hqp), abs_of_nonneg (by linarith)]; linarith
  have hlt := warpX_lipschitz_t q.1 q.2 p.2; rw [abs_sub_comm q.2 p.2] at hlt
  linarith [abs_sub_le (warpX p.1 p.2) (warpX q.1 q.2) (warpX q.1 p.2)]

private noncomputable def warpPsi : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toEquiv := Equiv.ofBijective (fun p : ℝ × ℝ ↦ (warpX p.1 p.2, p.2)) warpProd_bijective
  continuous_toFun := continuous_warpX.prodMk continuous_snd
  continuous_invFun := by
    let e := Equiv.ofBijective (fun p : ℝ × ℝ ↦ (warpX p.1 p.2, p.2)) warpProd_bijective
    refine LipschitzWith.continuous (K := 20) (LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_)
    have he : ∀ q, (warpX (e.symm q).1 (e.symm q).2, (e.symm q).2) = q := e.apply_symm_apply
    have h1 : |(e.symm q₁).1 - (e.symm q₂).1| ≤ 20 * dist q₁ q₂ := by
      simpa [he q₁, he q₂] using warpProd_fst_dist_le (e.symm q₁) (e.symm q₂)
    have h2 : |(e.symm q₁).2 - (e.symm q₂).2| ≤ dist q₁ q₂ := by
      rw [congrArg Prod.snd (he q₁), congrArg Prod.snd (he q₂), Prod.dist_eq]
      exact le_max_right _ _
    change dist (e.symm q₁) (e.symm q₂) ≤ ↑(20 : ℝ≥0) * dist q₁ q₂
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    exact max_le h1 (by linarith [dist_nonneg (x := q₁) (y := q₂)])

private structure WarpedPlane : Type where (fst : ℝ) (snd : ℝ)

private noncomputable def warpEquiv : WarpedPlane ≃ ℝ × ℝ :=
  { toFun := fun p ↦ warpPsi (p.fst, p.snd)
    invFun := fun q ↦ let p := warpPsi.symm q; ⟨p.1, p.2⟩
    left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun _ ↦ by simp }

private noncomputable instance instMetricSpaceWarpedPlane : MetricSpace WarpedPlane :=
  MetricSpace.induced warpEquiv warpEquiv.injective inferInstance

private noncomputable def warpIsometryEquiv : WarpedPlane ≃ᵢ ℝ × ℝ := ⟨warpEquiv, fun _ _ ↦ rfl⟩

private instance instIsGeodesicSpaceWarpedPlane : TauCeti.IsGeodesicSpace WarpedPlane :=
  TauCeti.IsGeodesicSpace.of_isometryEquiv warpIsometryEquiv.symm

private lemma warpedPlane_dist_eq (p q : WarpedPlane) :
    dist p q = max |warpX p.fst p.snd - warpX q.fst q.snd| |p.snd - q.snd| := by
  have hw : ∀ a b, warpPsi (a, b) = (warpX a b, b) := fun _ _ ↦ rfl
  change dist (warpPsi (p.fst, p.snd)) (warpPsi (q.fst, q.snd)) = _
  rw [hw, hw, Prod.dist_eq, Real.dist_eq, Real.dist_eq]

/-- Counterexample showing that `k`-Lipschitzness of `δ(x) = ρ(x₀, ψ₀(τ x₀)(π x))` on the narrow
cone `{x | |τ x| ≤ δ(x)}` does not imply global Lipschitzness of `fiberStepMap`: on a warped
geodesic plane (`k = 2`, `L = 1`, `τ x₀ = 0`), `δ` is `1`-Lipschitz (hence `2`-Lipschitz) on
`{x | |τ x| ≤ δ x}`, yet `x ↦ fiberStepMap 5 (τ x₀) (δ x) (τ x)` fails both `16`-Lipschitz and
`24`-Lipschitz bounds globally. -/
theorem erratum_delta_lipschitz_domain_counterexample :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : TauCeti.IsGeodesicSpace X) (_ : TopologicalSpace Y)
      (π : X → Y) (τ : X → ℝ) (ρ : X × X → ℝ) (ψ₀ : ℝ → Y → X) (x₀ : X),
      let k : ℝ := 2
      let L : ℝ := 1
      let α : ℝ := k ^ 2 * L + 1
      let δ := fun x ↦ ρ (x₀, ψ₀ (τ x₀) (π x))
      let f₀ := fun x ↦ fiberStepMap α (τ x₀) (δ x) (τ x)
      IsOpenQuotientMap π ∧ LipschitzWith 1 τ ∧
      (∀ y : Y, ∀ x₁ ∈ π ⁻¹' {y}, ∀ x₂ ∈ π ⁻¹' {y},
        k⁻¹ * dist x₁ x₂ ≤ |τ x₁ - τ x₂| ∧ |τ x₁ - τ x₂| ≤ k * dist x₁ x₂) ∧
      (∀ a b : X, ρ (a, b) = dist a b) ∧
      (∀ t₀ : ℝ, IsIntrinsicLipschitzSection π k (ψ₀ t₀) ∧ Set.range (ψ₀ t₀) = τ ⁻¹' {t₀}) ∧
      τ x₀ = 0 ∧ LipschitzOnWith 2 δ {x : X | |τ x| ≤ δ x} ∧
      ¬ LipschitzWith (2 * k * (L * k + 2)).toNNReal f₀ ∧
      ¬ LipschitzWith (2 * k * (L * k ^ 2 + 2)).toNNReal f₀ := by
  have hπ : IsOpenQuotientMap (fun p : WarpedPlane ↦ p.fst) := by
    have h : (fun p : WarpedPlane ↦ p.fst) =
        Prod.fst ∘ warpPsi.symm ∘ warpIsometryEquiv.toHomeomorph := by
      ext p; change p.fst = (warpPsi.symm (warpPsi (p.fst, p.snd))).1; simp
    rw [h]; exact isOpenQuotientMap_fst.comp
      (warpPsi.symm.isOpenQuotientMap.comp warpIsometryEquiv.toHomeomorph.isOpenQuotientMap)
  have hδ_eq : ∀ x : WarpedPlane, dist (⟨0, 0⟩ : WarpedPlane) ⟨x.fst, 0⟩ = |x.fst| := fun x ↦ by
    rw [warpedPlane_dist_eq, warpX_eq_of_abs_le (by simp), warpX_eq_of_abs_le (by simp)]; simp
  have hf₁ : fiberStepMap ((2 : ℝ) ^ 2 * 1 + 1) 0 (dist (⟨0, 0⟩ : WarpedPlane) ⟨1, 0⟩) 5 =
      0 := by rw [hδ_eq ⟨1, 5⟩, fiberStepMap_of_abs_le] <;> norm_num
  have hf₂ : fiberStepMap ((2 : ℝ) ^ 2 * 1 + 1) 0 (dist (⟨0, 0⟩ : WarpedPlane) ⟨2, 0⟩) 5 =
      -10 := by rw [hδ_eq ⟨2, 5⟩, fiberStepMap_of_abs_le] <;> norm_num
  have hdist : dist (⟨1, 5⟩ : WarpedPlane) ⟨2, 5⟩ = 1 / 10 := by
    have hu₁ : warpX 1 5 = 1 := by
      have hb : warpBump 1 = 0 := max_eq_left (min_le_of_left_le (by norm_num))
      simp only [warpX, hb]; rw [min_eq_left (le_max_left 0 _), sub_zero]
    have hu₂ : warpX 2 5 = 11 / 10 := by simp only [warpX, warpBump]; norm_num
    rw [warpedPlane_dist_eq]; change max |warpX 1 5 - warpX 2 5| |(5 : ℝ) - 5| = 1 / 10
    rw [hu₁, hu₂]; norm_num
  refine ⟨WarpedPlane, ℝ, inferInstance, inferInstance, inferInstance,
    WarpedPlane.fst, WarpedPlane.snd, fun p ↦ dist p.1 p.2, fun t₀ y ↦ ⟨y, t₀⟩, ⟨0, 0⟩,
    hπ, ?_, ?_, fun _ _ ↦ rfl, ?_, rfl, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul, warpedPlane_dist_eq]; exact le_max_right _ _
  · intro y x₁ hx₁ x₂ hx₂
    have hy₁ : x₁.fst = y := hx₁; have hy₂ : x₂.fst = y := hx₂
    rw [warpedPlane_dist_eq, hy₁, hy₂, max_eq_right (warpX_lipschitz_t y x₁.snd x₂.snd)]
    constructor <;> linarith [abs_nonneg (x₁.snd - x₂.snd)]
  · intro t₀; refine ⟨?_, ?_⟩
    · rw [isIntrinsicLipschitzSection_iff]; refine ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
      have hdist_y : dist (⟨y₁, t₀⟩ : WarpedPlane) ⟨y₂, t₀⟩ = |warpX y₁ t₀ - warpX y₂ t₀| := by
        rw [warpedPlane_dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      have hinf : (1 / 2 : ℝ) * |warpX y₁ t₀ - warpX y₂ t₀| ≤
          Metric.infDist (⟨y₁, t₀⟩ : WarpedPlane) ((fun p : WarpedPlane ↦ p.fst) ⁻¹' {y₂}) := by
        refine (Metric.le_infDist ⟨⟨y₂, 0⟩, rfl⟩).mpr fun z hz ↦ ?_
        have hlt : |warpX z.fst z.snd - warpX y₂ t₀| ≤ |t₀ - z.snd| := by
          rw [show z.fst = y₂ from hz, abs_sub_comm]; exact warpX_lipschitz_t y₂ t₀ z.snd
        have hu : |warpX y₁ t₀ - warpX z.fst z.snd| ≤ dist (⟨y₁, t₀⟩ : WarpedPlane) z := by
          rw [warpedPlane_dist_eq]; exact le_max_left _ _
        have ht : |t₀ - z.snd| ≤ dist (⟨y₁, t₀⟩ : WarpedPlane) z := by
          rw [warpedPlane_dist_eq]; exact le_max_right _ _
        linarith [abs_sub_le (warpX y₁ t₀) (warpX z.fst z.snd) (warpX y₂ t₀)]
      rw [hdist_y]; linarith
    · ext ⟨y, t⟩; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨y', h⟩ ↦ (congrArg WarpedPlane.snd h).symm, fun h ↦ ⟨y, by cases h; rfl⟩⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have hx₁' : |x₁.snd| ≤ |x₁.fst| := by simpa [hδ_eq] using hx₁
    have hx₂' : |x₂.snd| ≤ |x₂.fst| := by simpa [hδ_eq] using hx₂
    have hd : |(|x₁.fst| - |x₂.fst|)| ≤ dist x₁ x₂ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        rw [← warpX_eq_of_abs_le hx₁', ← warpX_eq_of_abs_le hx₂', warpedPlane_dist_eq]
        exact le_max_left _ _)
    simp only [Real.dist_eq, hδ_eq, NNReal.coe_ofNat]; linarith [dist_nonneg (x := x₁) (y := x₂)]
  · intro hlip; have hle := hlip.dist_le_mul ⟨1, 5⟩ ⟨2, 5⟩
    have hK : ((2 * (2 : ℝ) * (1 * 2 + 2)).toNNReal : ℝ) = 16 := by norm_num
    dsimp only at hle; rw [Real.dist_eq, hf₁, hf₂, hdist, hK] at hle; norm_num at hle
  · intro hlip; have hle := hlip.dist_le_mul ⟨1, 5⟩ ⟨2, 5⟩
    have hK : ((2 * (2 : ℝ) * (1 * 2 ^ 2 + 2)).toNNReal : ℝ) = 24 := by norm_num
    dsimp only at hle; rw [Real.dist_eq, hf₁, hf₂, hdist, hK] at hle; norm_num at hle

end DeltaLipschitzDomainCounterexample

section CodimTwoDomainIncompatibility

/-- Indicator vector `(1, 1, 0, ...)` in `Fin s → ℝ`, equal to `1` on indices `< 2` and `0`
elsewhere. -/
def twoCoordVec {s : ℕ} : Fin s → ℝ :=
  fun j ↦ if (j : ℕ) < 2 then 1 else 0

/-- Definitional equality for `twoCoordVec`. -/
theorem twoCoordVec_def {s : ℕ} :
    twoCoordVec (s := s) = fun j : Fin s ↦ if (j : ℕ) < 2 then (1 : ℝ) else 0 := by rfl

/-- Coordinate evaluation of `twoCoordVec`. -/
@[simp, grind =]
theorem twoCoordVec_apply {s : ℕ} (j : Fin s) :
    twoCoordVec j = if (j : ℕ) < 2 then (1 : ℝ) else 0 := by rfl

/-- For `2 ≤ s` and `k < 2`, `twoCoordVec` does not lie in the `k`-th coordinate axis
`{p | ∀ j ≠ k, p j = 0}`. -/
theorem twoCoordVec_not_mem_axis {s : ℕ} (hs : 2 ≤ s) (k : ℕ) (hk : k < 2) :
    ¬ ∀ j : Fin s, (j : ℕ) ≠ k → twoCoordVec j = 0 := by
  intro h; have hj := h ⟨1 - k, by omega⟩ (by simp; omega)
  simp only [twoCoordVec_apply] at hj; split_ifs at hj
  · norm_num at hj
  · omega

/-- For `2 ≤ s` and `k < 2`, no point in the range of a section defined on
`Y × {p | ∀ j ≠ k, p j = 0}` projects to `(y₀, twoCoordVec)`. -/
theorem no_mem_range_section_axis {X Y : Type*} {s : ℕ} (hs : 2 ≤ s) (k : ℕ) (hk : k < 2)
    (π : X → Y × (Fin s → ℝ))
    (φ : (Y × {p : Fin s → ℝ // ∀ j : Fin s, (j : ℕ) ≠ k → p j = 0}) → X)
    (hsec : ∀ q, π (φ q) = (q.1, q.2.1)) (y₀ : Y) (x : X) (hx : π x = (y₀, twoCoordVec)) :
    x ∉ Set.range φ := by
  rintro ⟨⟨y, ⟨p, hp⟩⟩, rfl⟩
  have hp_eq : p = twoCoordVec := congrArg Prod.snd ((hsec (y, ⟨p, hp⟩)).symm.trans hx)
  exact twoCoordVec_not_mem_axis hs k hk (hp_eq ▸ hp)

/-- For any nonempty `Y`, `2 ≤ s`, surjective `π : X → Y × (Fin s → ℝ)`, and
`τ : X → (Fin s → ℝ)`, neither the first nor the second coordinate level sets
`(fun x ↦ τ x i) ⁻¹' {t₀}` (`t₀ : ℝ`) can all be realized as ranges of sections defined only on
the corresponding coordinate-axis slice. -/
theorem erratum_codim_two_domain_incompatibility_of_surjective
    {X Y : Type*} {s : ℕ} (hs : 2 ≤ s) [Nonempty Y]
    (π : X → Y × (Fin s → ℝ)) (hπ : Function.Surjective π) (τ : X → (Fin s → ℝ)) :
    (¬ ∃ φ₁ : ℝ → (Y × {p : Fin s → ℝ // ∀ j : Fin s, (j : ℕ) ≠ 0 → p j = 0}) → X,
        (∀ t₀ q, π (φ₁ t₀ q) = (q.1, q.2.1)) ∧
        (∀ t₀ : ℝ, Set.range (φ₁ t₀) = (fun x ↦ τ x ⟨0, by omega⟩) ⁻¹' {t₀})) ∧
    (¬ ∃ φ₂ : ℝ → (Y × {p : Fin s → ℝ // ∀ j : Fin s, (j : ℕ) ≠ 1 → p j = 0}) → X,
        (∀ t₀ q, π (φ₂ t₀ q) = (q.1, q.2.1)) ∧
        (∀ t₀ : ℝ, Set.range (φ₂ t₀) = (fun x ↦ τ x ⟨1, by omega⟩) ⁻¹' {t₀})) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›; obtain ⟨x, hx⟩ := hπ (y₀, twoCoordVec)
  refine ⟨?_, ?_⟩
  · rintro ⟨φ₁, hsec₁, hrange₁⟩
    exact no_mem_range_section_axis hs 0 (by omega) π _ (hsec₁ _) y₀ x hx (by rw [hrange₁]; rfl)
  · rintro ⟨φ₂, hsec₂, hrange₂⟩
    exact no_mem_range_section_axis hs 1 (by omega) π _ (hsec₂ _) y₀ x hx (by rw [hrange₂]; rfl)

/-- Specialization of `erratum_codim_two_domain_incompatibility_of_surjective` to any open
quotient map `π : X → Y × (Fin s → ℝ)` with `2 ≤ s` and nonempty `Y`. -/
theorem erratum_codim_two_domain_incompatibility
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : ℕ} (hs : 2 ≤ s) [Nonempty Y]
    (π : X → Y × (Fin s → ℝ)) (hπ : IsOpenQuotientMap π) (τ : X → (Fin s → ℝ)) :
    (¬ ∃ φ₁ : ℝ → (Y × {p : Fin s → ℝ // ∀ j : Fin s, (j : ℕ) ≠ 0 → p j = 0}) → X,
        (∀ t₀ q, π (φ₁ t₀ q) = (q.1, q.2.1)) ∧
        (∀ t₀ : ℝ, Set.range (φ₁ t₀) = (fun x ↦ τ x ⟨0, by omega⟩) ⁻¹' {t₀})) ∧
    (¬ ∃ φ₂ : ℝ → (Y × {p : Fin s → ℝ // ∀ j : Fin s, (j : ℕ) ≠ 1 → p j = 0}) → X,
        (∀ t₀ q, π (φ₂ t₀ q) = (q.1, q.2.1)) ∧
        (∀ t₀ : ℝ, Set.range (φ₂ t₀) = (fun x ↦ τ x ⟨1, by omega⟩) ⁻¹' {t₀})) :=
  erratum_codim_two_domain_incompatibility_of_surjective hs π hπ.surjective τ

end CodimTwoDomainIncompatibility

section CodimTwoNoninjectiveCounterexample

private lemma abs_coord_half_lipschitz (i : Fin 2) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ × Euc2 ↦ |x.2 i| / 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
  have hd : |x.2 i - y.2 i| ≤ dist x y :=
    (abs_sub_apply_le_dist x.2 y.2 i).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
  linarith [abs_abs_sub_abs_le_abs_sub (x.2 i) (y.2 i)]

/-- Fiber-constancy sharpness in codimension `2`: on `X = ℝ × EuclideanSpace ℝ (Fin 2)` with
`π = Prod.fst` and `τ = Prod.snd`, taking fiber-varying `δ₁(t₁, t₂) = |t₂| / 2` and
`δ₂(t₁, t₂) = |t₁| / 2` at `α = 5` makes `f = (f₁, f₂)` send both `(0, (10, 0))` and
`(0, (230 / 21, 50 / 21))` to `(10, -50)`, destroying injectivity and antilipschitzness on the
fiber `π ⁻¹' {0}`. -/
theorem erratum_codim_two_noninjective_without_fiber_constancy :
    let X := ℝ × EuclideanSpace ℝ (Fin 2)
    let π : X → ℝ := Prod.fst
    let τ : X → EuclideanSpace ℝ (Fin 2) := Prod.snd
    let δ₁ : X → ℝ := fun x ↦ |x.2 1| / 2
    let δ₂ : X → ℝ := fun x ↦ |x.2 0| / 2
    let f : X → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 ![fiberStepMap 5 0 (δ₁ x) (x.2 0), fiberStepMap 5 0 (δ₂ x) (x.2 1)]
    let p₁ : X := (0, WithLp.toLp 2 ![10, 0])
    let p₂ : X := (0, WithLp.toLp 2 ![230 / 21, 50 / 21])
    TauCeti.IsGeodesicSpace X ∧ IsOpenQuotientMap π ∧ LipschitzWith 1 τ ∧
    (∀ y : ℝ, ∀ x₁ ∈ π ⁻¹' {y}, ∀ x₂ ∈ π ⁻¹' {y}, dist x₁ x₂ = dist (τ x₁) (τ x₂)) ∧
    LipschitzWith (1 / 2 : ℝ≥0) δ₁ ∧ LipschitzWith (1 / 2 : ℝ≥0) δ₂ ∧
    p₁ ∈ π ⁻¹' {(0 : ℝ)} ∧ p₂ ∈ π ⁻¹' {(0 : ℝ)} ∧ p₁ ≠ p₂ ∧
    f p₁ = WithLp.toLp 2 ![10, -50] ∧ f p₂ = WithLp.toLp 2 ![10, -50] ∧
    ¬ (π ⁻¹' {(0 : ℝ)}).InjOn f ∧
    ¬ ∃ K : ℝ, ∀ x₁ ∈ π ⁻¹' {(0 : ℝ)}, ∀ x₂ ∈ π ⁻¹' {(0 : ℝ)},
      dist x₁ x₂ ≤ K * dist (f x₁) (f x₂) := by
  let f : ℝ × Euc2 → Euc2 := fun x ↦
    euc2Vec (fiberStepMap 5 0 (|x.2 1| / 2) (x.2 0)) (fiberStepMap 5 0 (|x.2 0| / 2) (x.2 1))
  have hp1 : f (0, euc2Vec 10 0) = euc2Vec 10 (-50) := by
    ext i; fin_cases i
    · change fiberStepMap 5 0 (|(0 : ℝ)| / 2) 10 = 10
      rw [abs_zero, zero_div, fiberStepMap_of_gt (by norm_num)]; norm_num
    · change fiberStepMap 5 0 (|(10 : ℝ)| / 2) 0 = -50
      rw [fiberStepMap_of_abs_le] <;> norm_num
  have hp2 : f (0, euc2Vec (230 / 21) (50 / 21)) = euc2Vec 10 (-50) := by
    ext i; fin_cases i
    · change fiberStepMap 5 0 (|(50 / 21 : ℝ)| / 2) (230 / 21) = 10
      rw [fiberStepMap_of_abs_le] <;> norm_num
    · change fiberStepMap 5 0 (|(230 / 21 : ℝ)| / 2) (50 / 21) = -50
      rw [fiberStepMap_of_abs_le] <;> norm_num
  have hne : ((0 : ℝ), euc2Vec 10 0) ≠ (0, euc2Vec (230 / 21) (50 / 21)) := by
    intro h; have h0 := congrArg (fun p : ℝ × Euc2 ↦ p.2 0) h
    rw [euc2Vec_zero, euc2Vec_zero] at h0; norm_num at h0
  refine ⟨inferInstance, isOpenQuotientMap_fst, ?_, ?_, abs_coord_half_lipschitz 1,
    abs_coord_half_lipschitz 0, rfl, rfl, hne, hp1, hp2,
    fun hinj ↦ hne (hinj rfl rfl (hp1.trans hp2.symm)), ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_right _ _
  · intro y x₁ hx₁ x₂ hx₂
    have hy₁ : x₁.1 = y := hx₁; have hy₂ : x₂.1 = y := hx₂
    rw [Prod.dist_eq, Real.dist_eq, hy₁, hy₂, sub_self, abs_zero]; exact max_eq_right dist_nonneg
  · rintro ⟨K, hK⟩
    have hle := hK ((0 : ℝ), euc2Vec 10 0) rfl (0, euc2Vec (230 / 21) (50 / 21)) rfl
    change dist ((0 : ℝ), euc2Vec 10 0) (0, euc2Vec (230 / 21) (50 / 21)) ≤
      K * dist (f (0, euc2Vec 10 0)) (f (0, euc2Vec (230 / 21) (50 / 21))) at hle
    rw [hp1, hp2, dist_self, mul_zero] at hle; exact hne (dist_le_zero.mp hle)

end CodimTwoNoninjectiveCounterexample

end Papers.arxiv_2301_01735
