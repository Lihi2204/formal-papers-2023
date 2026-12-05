module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad Nazarian Sarkooh, Azam Ehsani,
Zeynal Pashaei, and Roghayeh Abdi, "Variational principle for neutralized Bowen topological
entropy on subsets of non-autonomous dynamical systems", arXiv:2303.10132 (v1),
https://arxiv.org/abs/2303.10132. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2303_10132.Defs

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Dynamical Frostman's Lemma for Neutralized Weighted Bowen Premeasures

For a non-autonomous discrete-time dynamical system `f : ℕ → X → X` of continuous maps on a compact
metric space `X` and a compact subset `Z ⊆ X` with strictly positive neutralized weighted Bowen
premeasure `0 < neutralizedWeightedPremeasure f n α ε Z`, this module establishes the dynamical
Frostman's lemma via the Howroyd and Feng–Huang sublinear-functional method:

1. **Sublinearity and finiteness of the neutralized weighted Bowen functional**: positive
   homogeneity `neutralizedWeightedPremeasureFun_const_mul` and subadditivity
   `neutralizedWeightedPremeasureFun_add_le` on arbitrary pseudometric spaces, together
   with compact-subset finiteness `neutralizedWeightedPremeasure_lt_top_of_isCompact` under
   continuous maps.
2. **Hahn–Banach and Riesz–Markov–Kakutani construction**: normalizing
   `g ↦ neutralizedWeightedPremeasureFun f n α ε (Z.indicator g)` on `C(X, ℝ)` by
   `c = (neutralizedWeightedPremeasure f n α ε Z).toReal > 0`, extending `t • 1 ↦ t` via
   `exists_extension_of_le_sublinear`, and representing the resulting positive linear functional via
   `RealRMK.rieszMeasure` yields a Borel probability measure `μ` supported on `Z` (`μ Z = 1`) whose
   neutralized Bowen ball masses satisfy
   `μ (neutralizedBowenBall f m x ε) ≤ (neutralizedWeightedPremeasure f n α ε Z)⁻¹ * exp (-α * m)`
   for all `x : X` and `m ≥ n`.

## Main declarations

- `neutralizedWeightedPremeasureFun_const_mul`: positive homogeneity of
  `neutralizedWeightedPremeasureFun` for `0 < t`.
- `neutralizedWeightedPremeasureFun_add_le`: subadditivity of
  `neutralizedWeightedPremeasureFun`.
- `neutralizedWeightedPremeasure_lt_top_of_isCompact`: finiteness of
  `neutralizedWeightedPremeasure` on compact subsets under continuous maps.
- `exists_probabilityMeasure_neutralizedBowenBall_le_of_weightedPremeasure_pos`: dynamical
  Frostman's lemma in `ℝ≥0∞` producing a Borel probability measure `μ` with `μ Z = 1` and upper
  bounds on `μ (neutralizedBowenBall f m x ε)` for all `x : X` and `m ≥ n`.
- `exists_probabilityMeasure_neutralizedBowenBall_le_div_toReal`: real-constant companion
  with `c = (neutralizedWeightedPremeasure f n α ε Z).toReal > 0` and upper bound
  `ENNReal.ofReal ((1 / c) * Real.exp (-α * (m : ℝ)))`.

## Source correspondence

- `arXiv:2303.10132v1`, Section 3 (`\label{lemmajjj}`, lines 359–366):
  `neutralizedWeightedPremeasureFun_const_mul`,
  `neutralizedWeightedPremeasureFun_add_le`,
  `neutralizedWeightedPremeasure_lt_top_of_isCompact`,
  `exists_probabilityMeasure_neutralizedBowenBall_le_of_weightedPremeasure_pos`, and
  `exists_probabilityMeasure_neutralizedBowenBall_le_div_toReal`.

## Formalization Notes

- In `\label{lemmajjj}` (`main.tex` line 362), compactness of $Z$ and continuity of each $f_k$
  ensure $c = \mathcal{W}_{f_{1,\infty}}(n, \alpha, \varepsilon, Z) < \infty$
  (`neutralizedWeightedPremeasure_lt_top_of_isCompact`), so $1 / c$ is a positive real
  constant. Moreover, $Z \neq \emptyset$ follows automatically from
  $0 < \mathcal{W}_{f_{1,\infty}}(n, \alpha, \varepsilon, Z)$, and because
  $\exp(-m \varepsilon) > 0$ for every $\varepsilon \in \mathbb{R}$, the result holds for all
  $\varepsilon \in \mathbb{R}$ without separate $Z \neq \emptyset$ or $\varepsilon > 0$ hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2303_10132

open Dynamics Set Filter Topology ENNReal MeasureTheory
open scoped NNReal ENNReal CompactlySupported

/-! ### Sublinearity and Compact Finiteness of the Weighted Premeasure Functional -/

section WeightedFunctional

variable {X : Type*} [PseudoMetricSpace X]

private lemma neutralizedWeightedPremeasureFun_const_mul_le (f : ℕ → X → X) (n : ℕ) (α ε : ℝ)
    {t : ℝ} (ht : 0 < t) (g : X → ℝ) :
    neutralizedWeightedPremeasureFun f n α ε (fun y ↦ t * g y) ≤
      ENNReal.ofReal t * neutralizedWeightedPremeasureFun f n α ε g := by
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  rw [mul_comm, ← ENNReal.div_le_iff ht0 ENNReal.ofReal_ne_top]
  nth_rw 2 [neutralizedWeightedPremeasureFun_def]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcond ↦ le_iInf fun hcov ↦ ?_
  rw [ENNReal.div_le_iff ht0 ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.tsum_mul_left]
  have : Countable I := hI.to_subtype
  refine (neutralizedWeightedPremeasureFun_le_tsum
    (fun q : I ↦ q.1.2.1) (fun q : I ↦ q.1.2.2.1) (fun q : I ↦ t * q.1.2.2.2)
    (fun q ↦ mul_pos ht (hcond q.1 q.2).1) (fun q ↦ (hcond q.1 q.2).2) (fun y ↦ ?_)).trans_eq ?_
  · calc ENNReal.ofReal (t * g y)
        = ENNReal.ofReal t * ENNReal.ofReal (g y) := ENNReal.ofReal_mul ht.le
      _ ≤ ENNReal.ofReal t * ∑' q : I, ENNReal.ofReal q.1.2.2.2 *
            (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y :=
          mul_le_mul_right (hcov y) _
      _ = ∑' q : I, ENNReal.ofReal t * (ENNReal.ofReal q.1.2.2.2 *
            (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y) :=
          ENNReal.tsum_mul_left.symm
      _ = ∑' q : I, ENNReal.ofReal (t * q.1.2.2.2) *
            (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y :=
          tsum_congr fun q ↦ by rw [ENNReal.ofReal_mul ht.le, mul_assoc]
  · exact tsum_congr fun q ↦ by rw [ENNReal.ofReal_mul ht.le, mul_assoc]

/-- Positive homogeneity of `neutralizedWeightedPremeasureFun`: for `0 < t`, scaling `g` by
`t` multiplies the weighted premeasure functional by `ENNReal.ofReal t`. -/
theorem neutralizedWeightedPremeasureFun_const_mul (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) {t : ℝ}
    (ht : 0 < t) (g : X → ℝ) :
    neutralizedWeightedPremeasureFun f n α ε (fun y ↦ t * g y) =
      ENNReal.ofReal t * neutralizedWeightedPremeasureFun f n α ε g := by
  apply le_antisymm (neutralizedWeightedPremeasureFun_const_mul_le f n α ε ht g)
  calc ENNReal.ofReal t * neutralizedWeightedPremeasureFun f n α ε g
      = ENNReal.ofReal t *
          neutralizedWeightedPremeasureFun f n α ε (fun y ↦ t⁻¹ * (t * g y)) := by
        congr 2
        ext y
        exact (inv_mul_cancel_left₀ ht.ne' (g y)).symm
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ *
          neutralizedWeightedPremeasureFun f n α ε (fun y ↦ t * g y)) :=
        mul_le_mul_right (neutralizedWeightedPremeasureFun_const_mul_le f n α ε (inv_pos.mpr ht) _)
          _
    _ = (ENNReal.ofReal t * ENNReal.ofReal t⁻¹) *
          neutralizedWeightedPremeasureFun f n α ε (fun y ↦ t * g y) := (mul_assoc _ _ _).symm
    _ = neutralizedWeightedPremeasureFun f n α ε (fun y ↦ t * g y) := by
        rw [← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]

/-- Subadditivity of `neutralizedWeightedPremeasureFun` on pairs of functions `X → ℝ`. -/
theorem neutralizedWeightedPremeasureFun_add_le (f : ℕ → X → X) (n : ℕ) (α ε : ℝ)
    (g₁ g₂ : X → ℝ) :
    neutralizedWeightedPremeasureFun f n α ε (g₁ + g₂) ≤
      neutralizedWeightedPremeasureFun f n α ε g₁ +
        neutralizedWeightedPremeasureFun f n α ε g₂ := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin ↦ ?_
  have hfin₁ : neutralizedWeightedPremeasureFun f n α ε g₁ ≠ ⊤ :=
    ((le_self_add).trans_lt hfin).ne
  have hfin₂ : neutralizedWeightedPremeasureFun f n α ε g₂ ≠ ⊤ :=
    ((le_add_self).trans_lt hfin).ne
  have hδ2_ne : ((δ : ℝ≥0∞) / 2) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨(ENNReal.coe_pos.mpr hδ).ne', by simp⟩
  have hlt₁ : neutralizedWeightedPremeasureFun f n α ε g₁ <
      neutralizedWeightedPremeasureFun f n α ε g₁ + (δ : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hfin₁ hδ2_ne
  have hlt₂ : neutralizedWeightedPremeasureFun f n α ε g₂ <
      neutralizedWeightedPremeasureFun f n α ε g₂ + (δ : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hfin₂ hδ2_ne
  nth_rw 1 [neutralizedWeightedPremeasureFun_def] at hlt₁ hlt₂
  simp only [iInf_lt_iff] at hlt₁ hlt₂
  obtain ⟨I₁, hI₁, hcond₁, hcov₁, hsum₁⟩ := hlt₁
  obtain ⟨I₂, hI₂, hcond₂, hcov₂, hsum₂⟩ := hlt₂
  have : Countable I₁ := hI₁.to_subtype
  have : Countable I₂ := hI₂.to_subtype
  let xS : I₁ ⊕ I₂ → X := Sum.elim (fun q ↦ q.1.2.1) (fun q ↦ q.1.2.1)
  let mS : I₁ ⊕ I₂ → ℕ := Sum.elim (fun q ↦ q.1.2.2.1) (fun q ↦ q.1.2.2.1)
  let cS : I₁ ⊕ I₂ → ℝ := Sum.elim (fun q ↦ q.1.2.2.2) (fun q ↦ q.1.2.2.2)
  have hcS : ∀ s, 0 < cS s := fun | .inl q => (hcond₁ q.1 q.2).1 | .inr q => (hcond₂ q.1 q.2).1
  have hmS : ∀ s, n ≤ mS s := fun | .inl q => (hcond₁ q.1 q.2).2 | .inr q => (hcond₂ q.1 q.2).2
  have hcovS : ∀ y : X, ENNReal.ofReal ((g₁ + g₂) y) ≤
      ∑' s : I₁ ⊕ I₂,
        ENNReal.ofReal (cS s) * (neutralizedBowenBall f (mS s) (xS s) ε).indicator 1 y := fun y ↦ by
    rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    exact ENNReal.ofReal_add_le.trans (add_le_add (hcov₁ y) (hcov₂ y))
  calc neutralizedWeightedPremeasureFun f n α ε (g₁ + g₂)
      ≤ ∑' s : I₁ ⊕ I₂,
          ENNReal.ofReal (cS s) * ENNReal.ofReal (Real.exp (-α * (mS s : ℝ))) :=
        neutralizedWeightedPremeasureFun_le_tsum xS mS cS hcS hmS hcovS
    _ = (∑' q : I₁, ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ)))) +
        (∑' q : I₂, ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ)))) :=
        CompleteLattice.summable.tsum_sum CompleteLattice.summable
    _ ≤ (neutralizedWeightedPremeasureFun f n α ε g₁ + (δ : ℝ≥0∞) / 2) +
        (neutralizedWeightedPremeasureFun f n α ε g₂ + (δ : ℝ≥0∞) / 2) :=
        add_le_add hsum₁.le hsum₂.le
    _ = neutralizedWeightedPremeasureFun f n α ε g₁ +
          neutralizedWeightedPremeasureFun f n α ε g₂ + δ := by
        calc (neutralizedWeightedPremeasureFun f n α ε g₁ + (δ : ℝ≥0∞) / 2) +
              (neutralizedWeightedPremeasureFun f n α ε g₂ + (δ : ℝ≥0∞) / 2)
            = neutralizedWeightedPremeasureFun f n α ε g₁ +
                neutralizedWeightedPremeasureFun f n α ε g₂ +
                ((δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2) := by ac_rfl
          _ = neutralizedWeightedPremeasureFun f n α ε g₁ +
                neutralizedWeightedPremeasureFun f n α ε g₂ + δ := by
              rw [ENNReal.add_halves]

/-- On any pseudometric space under continuous maps `f k`, every compact subset `Z` has finite
neutralized weighted Bowen premeasure `neutralizedWeightedPremeasure f n α ε Z < ⊤` at every
minimal horizon `n`, exponent `α`, and scale `ε`. -/
theorem neutralizedWeightedPremeasure_lt_top_of_isCompact {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z) (n : ℕ) (α ε : ℝ) :
    neutralizedWeightedPremeasure f n α ε Z < ⊤ := by
  obtain ⟨s, hs⟩ := hZ.elim_finite_subcover (fun x : X ↦ neutralizedBowenBall f n x ε)
    (fun x ↦ isOpen_neutralizedBowenBall hf n x ε)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, self_mem_neutralizedBowenBall f n x ε⟩)
  have hcov : ∀ y ∈ Z, (1 : ℝ≥0∞) ≤
      ∑' x : s, ENNReal.ofReal (1 : ℝ) *
        (neutralizedBowenBall f n x.1 ε).indicator 1 y := fun y hy ↦ by
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
    refine le_trans ?_
      (le_tsum
        (fun i : s ↦ ENNReal.ofReal (1 : ℝ) * (neutralizedBowenBall f n i.1 ε).indicator 1 y)
        ⟨x, hxs⟩)
    simp [Set.indicator_of_mem hyx]
  calc neutralizedWeightedPremeasure f n α ε Z
      ≤ ∑' _x : s, ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal (Real.exp (-α * (n : ℝ))) :=
        neutralizedWeightedPremeasure_le_tsum (fun x : s ↦ x.1) (fun _ : s ↦ n)
          (fun _ : s ↦ (1 : ℝ)) (fun _ ↦ one_pos) (fun _ ↦ le_rfl) hcov
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-α * (n : ℝ))) := by
        rw [tsum_fintype]
        simp
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top s.card) ENNReal.ofReal_lt_top

private lemma neutralizedWeightedPremeasureFun_indicator_lt_top {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z) (n : ℕ) (α ε : ℝ)
    (g : C(X, ℝ)) :
    neutralizedWeightedPremeasureFun f n α ε (Z.indicator g) < ⊤ := by
  obtain ⟨C, hC⟩ := (hZ.image_of_continuousOn g.continuous.continuousOn).bddAbove
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hle : ∀ y : X, Z.indicator g y ≤ M * Z.indicator (1 : X → ℝ) y := fun y ↦ by
    by_cases hy : y ∈ Z
    · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      exact (hC (Set.mem_image_of_mem g hy)).trans (le_max_left C 1)
    · simp [Set.indicator_of_notMem hy]
  calc neutralizedWeightedPremeasureFun f n α ε (Z.indicator g)
      ≤ neutralizedWeightedPremeasureFun f n α ε (fun y ↦ M * Z.indicator 1 y) :=
        neutralizedWeightedPremeasureFun_mono_fun hle
    _ = ENNReal.ofReal M * neutralizedWeightedPremeasureFun f n α ε (Z.indicator 1) :=
        neutralizedWeightedPremeasureFun_const_mul f n α ε hM_pos (Z.indicator 1)
    _ = ENNReal.ofReal M * neutralizedWeightedPremeasure f n α ε Z := by
        rw [← neutralizedWeightedPremeasure_def]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (neutralizedWeightedPremeasure_lt_top_of_isCompact hf hZ n α ε)

private lemma neutralizedWeightedPremeasure_le_one_of_zero [Nonempty X] (f : ℕ → X → X)
    (α ε : ℝ) (Z : Set X) :
    neutralizedWeightedPremeasure f 0 α ε Z ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine (neutralizedWeightedPremeasure_le_tsum (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ 0)
    (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ one_pos) (fun _ ↦ le_rfl) (fun y _ ↦ ?_)).trans_eq ?_
  · rw [tsum_fintype]
    simp
  · rw [tsum_fintype]
    simp

end WeightedFunctional

/-! ### Dynamical Frostman's Lemma on Compact Metric Spaces -/

section DynamicalFrostman

private lemma rieszMeasure_compl_eq_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ) {Z : Set X}
    (hZ : IsCompact Z) (hZ_ne : Z.Nonempty)
    (hvanish : ∀ φ : C(X, ℝ), (∀ y ∈ Z, φ y ≤ 0) →
      Λ ⟨φ, HasCompactSupport.of_compactSpace φ⟩ ≤ 0) :
    RealRMK.rieszMeasure Λ Zᶜ = 0 := by
  let K : ℕ → Set X := fun k ↦ {x : X | 1 / ((k : ℝ) + 1) ≤ Metric.infDist x Z}
  have hK_closed : ∀ k : ℕ, IsClosed (K k) := fun k ↦
    isClosed_le continuous_const (Metric.continuous_infDist_pt Z)
  have hμK : ∀ k : ℕ, RealRMK.rieszMeasure Λ (K k) = 0 := fun k ↦ by
    have hdisj : Disjoint Z (K k) := Set.disjoint_left.mpr fun x hxZ hxK ↦ by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h0 : Metric.infDist x Z = 0 := Metric.infDist_zero_of_mem hxZ
      linarith [show 1 / ((k : ℝ) + 1) ≤ Metric.infDist x Z from hxK]
    obtain ⟨φ, hφ0, hφ1, hφ01⟩ :=
      exists_continuous_zero_one_of_isClosed hZ.isClosed (hK_closed k) hdisj
    let φc : C_c(X, ℝ) := ⟨φ, HasCompactSupport.of_compactSpace φ⟩
    have hΛ_le : Λ φc ≤ 0 := hvanish φ fun y hy ↦ (hφ0 hy).le
    have hle := RealRMK.rieszMeasure_le_of_eq_one Λ (f := φc)
      (fun x ↦ (hφ01 x).1) (hK_closed k).isCompact hφ1
    rw [ENNReal.ofReal_of_nonpos hΛ_le] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hZc_sub : Zᶜ ⊆ ⋃ k : ℕ, K k := fun x hx ↦ by
    have hpos : 0 < Metric.infDist x Z := (hZ.isClosed.notMem_iff_infDist_pos hZ_ne).mp hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨k, hk.le⟩
  exact measure_mono_null hZc_sub (measure_iUnion_null hμK)

private lemma rieszMeasure_neutralizedBowenBall_le_of_pos_horizon {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ) {Z : Set X} {n m : ℕ}
    (hnm : n ≤ m) (hm1 : 1 ≤ m) {α ε c : ℝ} (hc_pos : 0 < c) {W₀ : ℝ≥0∞} (hW₀_lt : W₀ < ⊤)
    (hc_eq : W₀.toReal = c)
    (hΛ_le : ∀ g : C(X, ℝ), Λ ⟨g, HasCompactSupport.of_compactSpace g⟩ ≤
      c⁻¹ * (neutralizedWeightedPremeasureFun f n α ε (Z.indicator g)).toReal)
    (x : X) :
    RealRMK.rieszMeasure Λ (neutralizedBowenBall f m x ε) ≤
      W₀⁻¹ * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
  set B : Set X := neutralizedBowenBall f m x ε
  set r : ℝ := Real.exp (-(m : ℝ) * ε)
  let K : ℕ → Set X := fun l ↦
    {y : X | ∀ j < m, dist (nonautonIter f 0 j x) (nonautonIter f 0 j y) ≤ r - 1 / ((l : ℝ) + 1)}
  have hK_closed : ∀ l : ℕ, IsClosed (K l) := fun l ↦ by
    have heq : K l = ⋂ (j : ℕ) (_ : j < m),
        (fun y ↦ dist (nonautonIter f 0 j x) (nonautonIter f 0 j y)) ⁻¹'
          Set.Iic (r - 1 / ((l : ℝ) + 1)) := by
      ext y; simp [K]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_Iic.preimage (continuous_const.dist (continuous_nonautonIter hf 0 j))
  have hKB : ∀ l : ℕ, K l ⊆ B := fun l y hy j hj ↦ by
    have hpos : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    linarith [hy j hj]
  have hmono : Monotone K := fun l₁ l₂ hl y hy j hj ↦
    (hy j hj).trans <| sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)) r
  have hunion : (⋃ l : ℕ, K l) = B := by
    apply Subset.antisymm (Set.iUnion_subset hKB)
    intro y hy
    have hdist_lt : nonautonBowenDist f 0 m x y < r := by
      rw [← mem_nonautonBowenBall_iff_nonautonBowenDist_lt hm1]
      rwa [← neutralizedBowenBallAt_def, ← neutralizedBowenBall_def]
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.mpr hdist_lt)
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    exact (nonautonBowenDist_le_iff hm1).mp (by linarith)
  have hμK : ∀ l : ℕ, RealRMK.rieszMeasure Λ (K l) ≤
      W₀⁻¹ * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := fun l ↦ by
    have hBc_closed : IsClosed Bᶜ := (isOpen_neutralizedBowenBall hf m x ε).isClosed_compl
    have hdisj : Disjoint Bᶜ (K l) :=
      Set.disjoint_left.mpr fun y hyBc hyK ↦ hyBc (hKB l hyK)
    obtain ⟨ψ, hψ0, hψ1, hψ01⟩ :=
      exists_continuous_zero_one_of_isClosed hBc_closed (hK_closed l) hdisj
    let ψc : C_c(X, ℝ) := ⟨ψ, HasCompactSupport.of_compactSpace ψ⟩
    have hP_le : neutralizedWeightedPremeasureFun f n α ε (Z.indicator ψ) ≤
        ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
      refine (neutralizedWeightedPremeasureFun_le_tsum (fun _ : Unit ↦ x) (fun _ : Unit ↦ m)
        (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ one_pos) (fun _ ↦ hnm) (fun y ↦ ?_)).trans_eq ?_
      · rw [tsum_fintype]
        simp only [Fintype.univ_punit, Finset.sum_singleton, ENNReal.ofReal_one, one_mul]
        by_cases hyB : y ∈ B
        · simp only [B, Set.indicator_of_mem hyB, Pi.one_apply]
          have hle1 : Z.indicator ψ y ≤ 1 := by
            by_cases hyZ : y ∈ Z
            · simpa [Set.indicator_of_mem hyZ] using (hψ01 y).2
            · simp [Set.indicator_of_notMem hyZ]
          simpa using ENNReal.ofReal_le_ofReal hle1
        · have h0 : Z.indicator ψ y = 0 := by
            by_cases hyZ : y ∈ Z
            · simpa [Set.indicator_of_mem hyZ] using hψ0 hyB
            · simp [Set.indicator_of_notMem hyZ]
          simp [h0]
      · rw [tsum_fintype]
        simp
    have htoReal_le : (neutralizedWeightedPremeasureFun f n α ε (Z.indicator ψ)).toReal ≤
        Real.exp (-α * (m : ℝ)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_nonneg _))
    have hΛψ : Λ ψc ≤ c⁻¹ * Real.exp (-α * (m : ℝ)) :=
      (hΛ_le ψ).trans (mul_le_mul_of_nonneg_left htoReal_le (inv_nonneg.mpr hc_pos.le))
    calc RealRMK.rieszMeasure Λ (K l)
        ≤ ENNReal.ofReal (Λ ψc) :=
          RealRMK.rieszMeasure_le_of_eq_one Λ (fun y ↦ (hψ01 y).1) (hK_closed l).isCompact hψ1
      _ ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-α * (m : ℝ))) := ENNReal.ofReal_le_ofReal hΛψ
      _ = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)
      _ = W₀⁻¹ * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
          rw [ENNReal.ofReal_inv_of_pos hc_pos, ← hc_eq, ENNReal.ofReal_toReal hW₀_lt.ne]
  rw [← hunion, hmono.measure_iUnion]
  exact iSup_le hμK

/-- **Dynamical Frostman's lemma** (`ℝ≥0∞` form): on a compact metric space `X` equipped with its
Borel `σ`-algebra under continuous maps `f k`, if `Z ⊆ X` is compact and
`0 < neutralizedWeightedPremeasure f n α ε Z`, then there exists a Borel probability measure `μ` on
`X` with `μ Z = 1` such that for every `x : X` and `m ≥ n`,
`μ (neutralizedBowenBall f m x ε) ≤
  (neutralizedWeightedPremeasure f n α ε Z)⁻¹ * ENNReal.ofReal (Real.exp (-α * (m : ℝ)))`. -/
theorem exists_probabilityMeasure_neutralizedBowenBall_le_of_weightedPremeasure_pos
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z)
    {n : ℕ} {α ε : ℝ} (hc : 0 < neutralizedWeightedPremeasure f n α ε Z) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Z = 1 ∧
      ∀ x : X, ∀ m ≥ n,
        μ (neutralizedBowenBall f m x ε) ≤
          (neutralizedWeightedPremeasure f n α ε Z)⁻¹ *
            ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
  have hZ_ne : Z.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, neutralizedWeightedPremeasure_empty] at hc
    exact lt_irrefl 0 hc
  have ⟨z₀, _⟩ := hZ_ne
  have : Nonempty X := ⟨z₀⟩
  set W₀ : ℝ≥0∞ := neutralizedWeightedPremeasure f n α ε Z
  have hW₀_lt : W₀ < ⊤ := neutralizedWeightedPremeasure_lt_top_of_isCompact hf hZ n α ε
  set c : ℝ := W₀.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hc.ne' hW₀_lt.ne
  let P_enn : C(X, ℝ) → ℝ≥0∞ := fun g ↦
    neutralizedWeightedPremeasureFun f n α ε (Z.indicator g)
  let p : C(X, ℝ) → ℝ := fun g ↦ c⁻¹ * (P_enn g).toReal
  have hP_lt : ∀ g : C(X, ℝ), P_enn g < ⊤ :=
    neutralizedWeightedPremeasureFun_indicator_lt_top hf hZ n α ε
  have hp_nonpos : ∀ g : C(X, ℝ), (∀ y ∈ Z, g y ≤ 0) → p g = 0 := fun g hg ↦ by
    have hP0 : P_enn g = 0 := neutralizedWeightedPremeasureFun_eq_zero_of_nonpos fun y ↦ by
      by_cases hy : y ∈ Z
      · simpa [Set.indicator_of_mem hy] using hg y hy
      · simp [Set.indicator_of_notMem hy]
    simp [p, hP0]
  have hp_one : p 1 = 1 := by
    have hP1 : P_enn 1 = W₀ := by
      change neutralizedWeightedPremeasureFun f n α ε (Z.indicator ⇑(1 : C(X, ℝ))) =
        neutralizedWeightedPremeasure f n α ε Z
      rw [neutralizedWeightedPremeasure_def]
      rfl
    simp only [p, hP1]
    exact inv_mul_cancel₀ hc_pos.ne'
  have hp_hom : ∀ t : ℝ, 0 < t → ∀ g : C(X, ℝ), p (t • g) = t * p g := fun t ht g ↦ by
    have hind : Z.indicator ⇑(t • g) = fun y ↦ t * Z.indicator g y := by
      ext y
      by_cases hy : y ∈ Z <;> simp [hy]
    have hP_smul : P_enn (t • g) = ENNReal.ofReal t * P_enn g := by
      change neutralizedWeightedPremeasureFun f n α ε (Z.indicator ⇑(t • g)) = _
      rw [hind]
      exact neutralizedWeightedPremeasureFun_const_mul f n α ε ht (Z.indicator g)
    simp only [p, hP_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
    ring
  have hp_add : ∀ g₁ g₂ : C(X, ℝ), p (g₁ + g₂) ≤ p g₁ + p g₂ := fun g₁ g₂ ↦ by
    have hind : Z.indicator ⇑(g₁ + g₂) = Z.indicator ⇑g₁ + Z.indicator ⇑g₂ :=
      Set.indicator_add Z ⇑g₁ ⇑g₂
    have hP_add : P_enn (g₁ + g₂) ≤ P_enn g₁ + P_enn g₂ := by
      change neutralizedWeightedPremeasureFun f n α ε (Z.indicator ⇑(g₁ + g₂)) ≤ _
      rw [hind]
      exact neutralizedWeightedPremeasureFun_add_le f n α ε (Z.indicator g₁) (Z.indicator g₂)
    have htoReal : (P_enn (g₁ + g₂)).toReal ≤ (P_enn g₁).toReal + (P_enn g₂).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hP_lt g₁, hP_lt g₂⟩).ne hP_add).trans
        ENNReal.toReal_add_le
    calc c⁻¹ * (P_enn (g₁ + g₂)).toReal
        ≤ c⁻¹ * ((P_enn g₁).toReal + (P_enn g₂).toReal) :=
          mul_le_mul_of_nonneg_left htoReal (inv_nonneg.mpr hc_pos.le)
      _ = p g₁ + p g₂ := by simp only [p]; ring
  have hone_ne : (1 : C(X, ℝ)) ≠ 0 := fun h ↦ one_ne_zero (DFunLike.congr_fun h z₀)
  let f₀ : C(X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (1 : C(X, ℝ)) (1 : ℝ) hone_ne
  let oneDom : f₀.domain := ⟨1, Submodule.mem_span_singleton_self 1⟩
  have hf₀_one : f₀ oneDom = 1 := LinearPMap.mkSpanSingleton_apply ℝ ℝ hone_ne 1
  have hf₀_le : ∀ u : f₀.domain, f₀ u ≤ p u := fun u ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp u.2
    have hu_eq : u = t • oneDom := Subtype.ext ht.symm
    rw [hu_eq, f₀.map_smul, hf₀_one, smul_eq_mul, mul_one, Submodule.coe_smul]
    change t ≤ p (t • (1 : C(X, ℝ)))
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · rw [hp_nonpos _ fun _ _ ↦ by simp [ht_neg.le]]
      exact ht_neg.le
    · rw [zero_smul, hp_nonpos 0 fun _ _ ↦ le_rfl]
    · rw [hp_hom t ht_pos 1, hp_one, mul_one]
  obtain ⟨L, hL_ext, hL_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add hf₀_le
  have hL_one : L 1 = 1 := (hL_ext oneDom).trans hf₀_one
  have hL_nonneg : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ L g := fun g hg ↦ by
    have hneg : L (-g) ≤ 0 :=
      (hL_le (-g)).trans_eq (hp_nonpos (-g) fun y _ ↦ neg_nonpos.mpr (hg y))
    linarith [map_neg L g]
  let toCont : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (L.comp toCont) fun g hg ↦ hL_nonneg g.toContinuousMap hg
  have hΛ_apply : ∀ g : C(X, ℝ), Λ ⟨g, HasCompactSupport.of_compactSpace g⟩ = L g :=
    fun _ ↦ rfl
  let μ : Measure X := RealRMK.rieszMeasure Λ
  have hμ_univ : μ Set.univ = 1 := by
    let oneCc : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace (1 : C(X, ℝ))⟩
    have hΛ1 : Λ oneCc = 1 := (hΛ_apply 1).trans hL_one
    apply le_antisymm
    · simpa [μ, hΛ1] using RealRMK.rieszMeasure_le_of_eq_one Λ (f := oneCc)
        (fun _ ↦ zero_le_one) isCompact_univ (fun _ _ ↦ rfl)
    · simpa [μ, hΛ1] using RealRMK.le_rieszMeasure_tsupport_subset Λ (f := oneCc)
        (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (Set.subset_univ _)
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμZc : μ Zᶜ = 0 :=
    rieszMeasure_compl_eq_zero Λ hZ hZ_ne fun φ hφ ↦ by
      rw [hΛ_apply]
      exact (hL_le φ).trans_eq (hp_nonpos φ hφ)
  have hμZ : μ Z = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hZ.isClosed.measurableSet
    rwa [hμZc, add_zero, hμ_univ] at hadd
  refine ⟨μ, hprob, hμZ, fun x m hnm ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn0
    rw [neutralizedBowenBall_zero, hμ_univ, Nat.cast_zero, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one]
    have hW₀_le_one : W₀ ≤ 1 := neutralizedWeightedPremeasure_le_one_of_zero f α ε Z
    simpa using ENNReal.inv_le_inv.mpr hW₀_le_one
  · exact rieszMeasure_neutralizedBowenBall_le_of_pos_horizon hf Λ hnm hm_pos hc_pos hW₀_lt rfl
      (fun g ↦ (hΛ_apply g).trans_le (hL_le g)) x

/-- **Dynamical Frostman's lemma** (real-constant companion): under the hypotheses of
`exists_probabilityMeasure_neutralizedBowenBall_le_of_weightedPremeasure_pos`, setting
`c := (neutralizedWeightedPremeasure f n α ε Z).toReal` gives `0 < c` and a Borel probability
measure `μ` on `X` with `μ Z = 1` and
`μ (neutralizedBowenBall f m x ε) ≤ ENNReal.ofReal ((1 / c) * Real.exp (-α * (m : ℝ)))` for every
`x : X` and `m ≥ n`. -/
theorem exists_probabilityMeasure_neutralizedBowenBall_le_div_toReal
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z)
    {n : ℕ} {α ε : ℝ} (hc : 0 < neutralizedWeightedPremeasure f n α ε Z) :
    let c : ℝ := (neutralizedWeightedPremeasure f n α ε Z).toReal
    0 < c ∧ ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Z = 1 ∧
      ∀ x : X, ∀ m ≥ n,
        μ (neutralizedBowenBall f m x ε) ≤
          ENNReal.ofReal ((1 / c) * Real.exp (-α * (m : ℝ))) := by
  set W₀ : ℝ≥0∞ := neutralizedWeightedPremeasure f n α ε Z
  have hW₀_lt : W₀ < ⊤ := neutralizedWeightedPremeasure_lt_top_of_isCompact hf hZ n α ε
  have hc_pos : 0 < W₀.toReal := ENNReal.toReal_pos hc.ne' hW₀_lt.ne
  obtain ⟨μ, hprob, hμZ, hball⟩ :=
    exists_probabilityMeasure_neutralizedBowenBall_le_of_weightedPremeasure_pos hf hZ hc
  refine ⟨hc_pos, μ, hprob, hμZ, fun x m hnm ↦ (hball x m hnm).trans_eq ?_⟩
  rw [one_div, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
    ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal hW₀_lt.ne]

end DynamicalFrostman

end Papers.arxiv_2303_10132
