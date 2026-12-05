module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11657.PairwiseInfluence

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Broadcasting with Random Matrices: Down-Up Distribution and Down Coupling

Formalization of Sections 6–7 and Appendix C of Efthymiou and Zampetakis,
*"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`).

## Main declarations

- `Papers.arxiv_2302_11657.downUpRootLaw`, `Papers.arxiv_2302_11657.downUpTV`: root spin law
  $\mu_{\downarrow\uparrow}^s$ and its total variation distance (`\eqref{eq:downupis}`).
- `Papers.arxiv_2302_11657.spinGlassCondSphereLaw_real_singleton_eq_bayes`,
  `Papers.arxiv_2302_11657.downUpTV_eq_expected_sq`,
  `Papers.arxiv_2302_11657.sphereTV_le_sqrt_downUpTV`: Appendix C Bayes identities and
  Lemma `lem:UpDwnUpperBound`.
- `Papers.arxiv_2302_11657.IsSphereCoupling`,
  `Papers.arxiv_2302_11657.downUpTV_le_coupling_integral`,
  `Papers.arxiv_2302_11657.interpolatingSeq`,
  `Papers.arxiv_2302_11657.downUpTV_le_interpolatingSeq`,
  `Papers.arxiv_2302_11657.downUpTV_le_hamming_mul_worstCase`: Section 7 coupling and hybrid
  interpolation bounds (`lem:NoClue`, `lemma:UpDownBoundInterpol`,
  `pro:HammingPlusWorstCaseBoundUPDown`).
- `Papers.arxiv_2302_11657.treeParent`, `Papers.arxiv_2302_11657.edgeMaxCoupling`,
  `Papers.arxiv_2302_11657.downCouplingWeight`, `Papers.arxiv_2302_11657.downCoupling`,
  `Papers.arxiv_2302_11657.downSphereCoupling`,
  `Papers.arxiv_2302_11657.downUpTV_le_sum_prod_sq`: explicit tree Down Coupling and
  Proposition `prop:UpDownDistance`.

## Source correspondence

- Section 6 (`lem:UpDwnUpperBound`, `prop:UpDownDistance`): `downUpRootLaw`, `downUpTV`,
  `sphereTV_le_sqrt_downUpTV`, `downUpTV_le_sum_prod_sq`.
- Section 7 (`lem:NoClue`, `pro:HammingPlusWorstCaseBoundUPDown`, `lemma:UpDownBoundInterpol`):
  `IsSphereCoupling`, `downUpTV_le_coupling_sum`, `downUpTV_le_coupling_integral`,
  `interpolatingSeq`, `downUpTV_le_interpolatingSeq`, `downUpTV_le_hamming_mul_worstCase`,
  `ciSup_condVertexLaw_sub_le`, `downCoupling`, `downSphereCoupling`,
  `downSphereCoupling_real_disagree_eq`.
- Appendix C (`\eqref{eq:doingBayes}`–`\eqref{eq:zori}`):
  `spinGlassCondSphereLaw_real_singleton_eq_bayes`, `spinGlassSphereTV_eq_sum_pinnedEvent`,
  `sum_pinnedEvent_mul_condVertexLaw_sq_true_eq_false`, `downUpTV_eq_expected_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_11657

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Down-up root distribution (`\mu_{\downarrow\uparrow}^s`, Sec 6) -/

section DownUpLaw

private lemma prob_bool_add (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {true} + μ.real {false} = 1 := by
  have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
  rw [← measureReal_union (by simp) (measurableSet_singleton false), huniv, probReal_univ]

private lemma tsum_singleton_eq_univ {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) : (∑' x : α, μ {x}) = μ Set.univ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [tsum_fintype, show (Set.univ : Set α) = ⋃ x ∈ (Finset.univ : Finset α), ({x} : Set α)
    from by ext x; simp,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ measurableSet_singleton x)]

/-- Root spin distribution `μ_{↓↑}^s` induced by sampling `τ` on the `h`-sphere from
`spinGlassCondSphereLaw G J β r h s` and resampling the root spin from `condVertexLaw` (Sec 6). -/
noncomputable def downUpRootLaw {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) (s : Bool) : Measure Bool :=
  Measure.sum fun τ : spinGlassSphereFinset G r h → Bool ↦
    spinGlassCondSphereLaw G J β r h s {τ} • condVertexLaw G J β (spinGlassSphereFinset G r h) τ r

/-- Definitional unfolding of `downUpRootLaw`. -/
theorem downUpRootLaw_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) (s : Bool) : downUpRootLaw G J β r h s =
      Measure.sum fun τ : spinGlassSphereFinset G r h → Bool ↦
        spinGlassCondSphereLaw G J β r h s {τ} •
          condVertexLaw G J β (spinGlassSphereFinset G r h) τ r := by rfl

/-- `downUpRootLaw G J β r h s` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureDownUpRootLaw {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) (s : Bool) :
    IsProbabilityMeasure (downUpRootLaw G J β r h s) where
  measure_univ := by
    rw [downUpRootLaw_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_singleton_eq_univ]

/-- Law of total probability for `downUpRootLaw` (`\eqref{eq:downupis}`). -/
theorem downUpRootLaw_real_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) (s t : Bool) [Fintype (spinGlassSphereFinset G r h → Bool)] :
    (downUpRootLaw G J β r h s).real {t} = ∑ τ : spinGlassSphereFinset G r h → Bool,
      (spinGlassCondSphereLaw G J β r h s).real {τ} *
        (condVertexLaw G J β (spinGlassSphereFinset G r h) τ r).real {t} := by
  rw [downUpRootLaw_def, measureReal_def, Measure.sum_apply _ (measurableSet_singleton t),
    tsum_fintype, ENNReal.toReal_sum (fun τ _ ↦ by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun τ _ ↦ by
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def]

/-- Total variation distance `‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV` at the root (Section 6). -/
noncomputable def downUpTV {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) : ℝ :=
  |(downUpRootLaw G J β r h true).real {true} - (downUpRootLaw G J β r h false).real {true}|

/-- Definitional unfolding of `downUpTV`. -/
theorem downUpTV_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) : downUpTV G J β r h =
      |(downUpRootLaw G J β r h true).real {true} -
        (downUpRootLaw G J β r h false).real {true}| := by rfl

/-- Nonnegativity of `downUpTV`. -/
theorem downUpTV_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) : 0 ≤ downUpTV G J β r h := abs_nonneg _

/-- Half-`ℓ¹` sum representation of `downUpTV`. -/
theorem downUpTV_eq_half_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) :
    (1 / 2 : ℝ) * ∑ b : Bool,
      |(downUpRootLaw G J β r h true).real {b} - (downUpRootLaw G J β r h false).real {b}| =
      downUpTV G J β r h := by
  have h1 := prob_bool_add (downUpRootLaw G J β r h true)
  have h2 := prob_bool_add (downUpRootLaw G J β r h false)
  rw [downUpTV_def, Fintype.sum_bool,
    show (downUpRootLaw G J β r h true).real {false} -
        (downUpRootLaw G J β r h false).real {false} =
      -((downUpRootLaw G J β r h true).real {true} -
        (downUpRootLaw G J β r h false).real {true}) by linarith, abs_neg]
  ring

end DownUpLaw

/-! ### 2. Appendix C Bayes identities and Lemma `lem:UpDwnUpperBound` -/

section UpDownUpperBound

private lemma mem_pinnedEvent_iff {V : Type*} {K : Finset V} {τ : K → Bool} {σ : V → Bool} :
    σ ∈ pinnedEvent K τ ↔ ∀ v : K, σ v.1 = τ v := Iff.rfl

private lemma pinnedEvent_mul_condVertexLaw_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (τ : K → Bool) (r : V) (s : Bool) :
    (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) * (condVertexLaw G J β K τ r).real {s} =
      (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ ∩ {σ : V → Bool | σ r = s}) := by
  have hpos := (spinGlassGibbsMeasure_pinnedEvent_pos G J β K τ).ne'
  have htop := measure_ne_top (spinGlassGibbsMeasure G J β) (pinnedEvent K τ)
  rw [condVertexLaw_real_singleton, condPinnedSpinGlassMeasure_def]
  simp only [measureReal_def, cond_apply (measurableSet_pinnedEvent K τ),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hpos htop).ne', one_mul]

/-- Bayes' rule on the `h`-sphere (`\eqref{eq:doingBayes}`). -/
theorem spinGlassCondSphereLaw_real_singleton_eq_bayes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) (s : Bool)
    (τ : spinGlassSphereFinset G r h → Bool) :
    (spinGlassCondSphereLaw G J β r h s).real {τ} =
      2 * (spinGlassGibbsMeasure G J β).real (pinnedEvent (spinGlassSphereFinset G r h) τ) *
        (condVertexLaw G J β (spinGlassSphereFinset G r h) τ r).real {s} := by
  rw [mul_assoc, pinnedEvent_mul_condVertexLaw_real, spinGlassCondSphereLaw_real_singleton]
  congr 2; ext σ; simp [mem_pinnedEvent_iff, and_comm]

/-- Sphere total variation via Bayes' rule and spin symmetry (`\eqref{eq:doing+-half}`). -/
theorem spinGlassSphereTV_eq_sum_pinnedEvent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) [Fintype (spinGlassSphereFinset G r h → Bool)] :
    spinGlassSphereTV G J β r h = ∑ τ : spinGlassSphereFinset G r h → Bool,
      (spinGlassGibbsMeasure G J β).real (pinnedEvent (spinGlassSphereFinset G r h) τ) *
        |(condVertexLaw G J β (spinGlassSphereFinset G r h) τ r).real {true} -
          (condVertexLaw G J β (spinGlassSphereFinset G r h) τ r).real {false}| := by
  rw [spinGlassSphereTV_eq_half_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [spinGlassCondSphereLaw_real_singleton_eq_bayes G J β r h true τ,
    spinGlassCondSphereLaw_real_singleton_eq_bayes G J β r h false τ,
    ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two measureReal_nonneg)]; ring

private lemma sum_pinnedEvent_inter_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) [Fintype (K → Bool)]
    {E : Set (V → Bool)} (hE : MeasurableSet E) :
    (∑ τ : K → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ ∩ E)) =
      (spinGlassGibbsMeasure G J β).real E := by
  have hset : E = ⋃ τ ∈ (Finset.univ : Finset (K → Bool)), (pinnedEvent K τ ∩ E) := by
    ext σ; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, mem_pinnedEvent_iff,
      exists_true_left]
    exact ⟨fun hs ↦ ⟨fun v ↦ σ v.1, fun _ ↦ rfl, hs⟩, fun ⟨_, _, hs⟩ ↦ hs⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (K → Bool)) : Set (K → Bool))
      (fun τ ↦ pinnedEvent K τ ∩ E) :=
    fun τ₁ _ τ₂ _ hne ↦ Set.disjoint_left.mpr fun σ h1 h2 ↦ hne <| funext fun v ↦
      (mem_pinnedEvent_iff.mp h1.1 v).symm.trans (mem_pinnedEvent_iff.mp h2.1 v)
  rw [← measureReal_biUnion_finset hdisj (fun τ _ ↦ (measurableSet_pinnedEvent K τ).inter hE),
    ← hset]

/-- Partition-of-unity identity `∑ τ, μ(pinnedEvent K τ) = 1`. -/
theorem sum_spinGlassGibbsMeasure_pinnedEvent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) [Fintype (K → Bool)] :
    (∑ τ : K → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ)) = 1 := by
  simpa only [Set.inter_univ, probReal_univ] using
    sum_pinnedEvent_inter_real G J β K MeasurableSet.univ

/-- Law of total probability `∑ τ, μ(pinnedEvent K τ) * μ_r^{K, τ}(s) = 1 / 2`. -/
theorem sum_pinnedEvent_mul_condVertexLaw {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (r : V) (s : Bool) [Fintype (K → Bool)] :
    (∑ τ : K → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) *
        (condVertexLaw G J β K τ r).real {s}) = 1 / 2 := by
  simp_rw [pinnedEvent_mul_condVertexLaw_real]
  rw [sum_pinnedEvent_inter_real G J β K (E := {σ : V → Bool | σ r = s})
    (@measurable_pi_apply V (fun _ ↦ Bool) _ r {s} (measurableSet_singleton s)),
    spinGlassGibbsMeasure_real_eval_eq_half]

/-- Second-moment root symmetry (`\eqref{eq:apodw}`). -/
theorem sum_pinnedEvent_mul_condVertexLaw_sq_true_eq_false {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (K : Finset V) (r : V) [Fintype (K → Bool)] :
    (∑ τ : K → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) *
        (condVertexLaw G J β K τ r).real {true} ^ 2) =
      ∑ τ : K → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) *
        (condVertexLaw G J β K τ r).real {false} ^ 2 := by
  have hpt (τ : K → Bool) :
      (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) *
          (condVertexLaw G J β K τ r).real {true} ^ 2 =
        (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) -
          2 * ((spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) *
            (condVertexLaw G J β K τ r).real {false}) +
          (spinGlassGibbsMeasure G J β).real (pinnedEvent K τ) *
            (condVertexLaw G J β K τ r).real {false} ^ 2 := by
    have hsum := prob_bool_add (condVertexLaw G J β K τ r)
    rw [show (condVertexLaw G J β K τ r).real {true} =
      1 - (condVertexLaw G J β K τ r).real {false} by linarith]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_spinGlassGibbsMeasure_pinnedEvent G J β K,
    sum_pinnedEvent_mul_condVertexLaw G J β K r false]; ring

/-- Exact expected-squared-bias formula for `downUpTV` (`\eqref{eq:zori}`). -/
theorem downUpTV_eq_expected_sq {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) [Fintype (spinGlassSphereFinset G r h → Bool)] :
    downUpTV G J β r h = ∑ τ : spinGlassSphereFinset G r h → Bool,
      (spinGlassGibbsMeasure G J β).real (pinnedEvent (spinGlassSphereFinset G r h) τ) *
        ((condVertexLaw G J β (spinGlassSphereFinset G r h) τ r).real {true} -
          (condVertexLaw G J β (spinGlassSphereFinset G r h) τ r).real {false}) ^ 2 := by
  let Λ := spinGlassSphereFinset G r h
  have hdiff : (downUpRootLaw G J β r h true).real {true} -
      (downUpRootLaw G J β r h false).real {true} = ∑ τ : Λ → Bool,
        (spinGlassGibbsMeasure G J β).real (pinnedEvent Λ τ) *
          ((condVertexLaw G J β Λ τ r).real {true} -
            (condVertexLaw G J β Λ τ r).real {false}) ^ 2 := by
    rw [downUpRootLaw_real_singleton G J β r h true true,
      downUpRootLaw_real_singleton G J β r h false true]
    simp_rw [spinGlassCondSphereLaw_real_singleton_eq_bayes]
    have h1 : (∑ τ : Λ → Bool, 2 * (spinGlassGibbsMeasure G J β).real (pinnedEvent Λ τ) *
          (condVertexLaw G J β Λ τ r).real {true} * (condVertexLaw G J β Λ τ r).real {true}) =
        (∑ τ : Λ → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent Λ τ) *
          (condVertexLaw G J β Λ τ r).real {true} ^ 2) +
        (∑ τ : Λ → Bool, (spinGlassGibbsMeasure G J β).real (pinnedEvent Λ τ) *
          (condVertexLaw G J β Λ τ r).real {false} ^ 2) := by
      rw [← sum_pinnedEvent_mul_condVertexLaw_sq_true_eq_false G J β Λ r, ← two_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [downUpTV_def, hdiff]
  exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- Squared sphere TV bound `(spinGlassSphereTV T J β r h) ^ 2 ≤ downUpTV T J β r h`. -/
theorem sphereTV_sq_le_downUpTV {V : Type*} [Fintype V] (T : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) : spinGlassSphereTV T J β r h ^ 2 ≤ downUpTV T J β r h := by
  classical
  let Λ := spinGlassSphereFinset T r h
  let w (τ : Λ → Bool) : ℝ := (spinGlassGibbsMeasure T J β).real (pinnedEvent Λ τ)
  let d (τ : Λ → Bool) : ℝ :=
    |(condVertexLaw T J β Λ τ r).real {true} - (condVertexLaw T J β Λ τ r).real {false}|
  have hw_nn (τ : Λ → Bool) : 0 ≤ w τ := measureReal_nonneg
  have htv : spinGlassSphereTV T J β r h =
      ∑ τ : Λ → Bool, Real.sqrt (w τ) * (Real.sqrt (w τ) * d τ) := by
    rw [spinGlassSphereTV_eq_sum_pinnedEvent T J β r h]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn τ)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Λ → Bool))
    (fun τ ↦ Real.sqrt (w τ)) (fun τ ↦ Real.sqrt (w τ) * d τ)
  have hsum1 : (∑ τ : Λ → Bool, Real.sqrt (w τ) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hw_nn _)]; exact sum_spinGlassGibbsMeasure_pinnedEvent T J β Λ
  have hsum2 : (∑ τ : Λ → Bool, (Real.sqrt (w τ) * d τ) ^ 2) = downUpTV T J β r h := by
    rw [downUpTV_eq_expected_sq T J β r h]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn τ), sq_abs]
  rw [htv]; rw [hsum1, hsum2, one_mul] at hcs; exact hcs

/-- **Lemma `lem:UpDwnUpperBound` (`\eqref{eq:lem:UpDwnUpperBound}`)**:
`‖μ_h^+ - μ_h^-‖_TV ≤ √‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV`. -/
theorem sphereTV_le_sqrt_downUpTV {V : Type*} [Fintype V] (T : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) : spinGlassSphereTV T J β r h ≤ Real.sqrt (downUpTV T J β r h) :=
  Real.le_sqrt_of_sq_le (sphereTV_sq_le_downUpTV T J β r h)

end UpDownUpperBound

/-! ### 3. Couplings, `lem:NoClue`, `lemma:UpDownBoundInterpol`, and
`pro:HammingPlusWorstCaseBoundUPDown` -/

section CouplingAndInterpolation

/-- Predicate stating that `ν` is a coupling of `spinGlassCondSphereLaw G J β r h true` and
`spinGlassCondSphereLaw G J β r h false` on `(Λ → Bool) × (Λ → Bool)` (Section 7). -/
def IsSphereCoupling {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V)
    (h : ℕ) (ν : Measure ((spinGlassSphereFinset G r h → Bool) ×
      (spinGlassSphereFinset G r h → Bool))) : Prop :=
  ν.map Prod.fst = spinGlassCondSphereLaw G J β r h true ∧
    ν.map Prod.snd = spinGlassCondSphereLaw G J β r h false

/-- Definitional unfolding of `IsSphereCoupling`. -/
theorem isSphereCoupling_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ)
    (r : V) (h : ℕ) (ν : Measure ((spinGlassSphereFinset G r h → Bool) ×
      (spinGlassSphereFinset G r h → Bool))) : IsSphereCoupling G J β r h ν =
      (ν.map Prod.fst = spinGlassCondSphereLaw G J β r h true ∧
        ν.map Prod.snd = spinGlassCondSphereLaw G J β r h false) := by rfl

/-- Every `IsSphereCoupling` is a probability measure. -/
theorem IsSphereCoupling.isProbabilityMeasure {V : Type*} [Fintype V] {G : SimpleGraph V}
    {J : Sym2 V → ℝ} {β : ℝ} {r : V} {h : ℕ}
    {ν : Measure ((spinGlassSphereFinset G r h → Bool) × (spinGlassSphereFinset G r h → Bool))}
    (hν : IsSphereCoupling G J β r h ν) : IsProbabilityMeasure ν where
  measure_univ := by
    rw [show ν Set.univ = (ν.map Prod.fst) Set.univ from by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ],
      hν.1, measure_univ]

/-- **Lemma `lem:NoClue` (integral form, `\eqref{eq:BasicIneqlem:NoClue}`)**:
`‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV ≤ 𝔼_{(σ, τ) ~ ν}[‖μ_r^{Λ, σ} - μ_r^{Λ, τ}‖_TV]`. -/
theorem downUpTV_le_coupling_integral {V : Type*} [Fintype V] (T : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) {ν : Measure ((spinGlassSphereFinset T r h → Bool) ×
      (spinGlassSphereFinset T r h → Bool))} (hν : IsSphereCoupling T J β r h ν) :
    downUpTV T J β r h ≤ ∫ p, |(condVertexLaw T J β (spinGlassSphereFinset T r h) p.1 r).real {true}
      - (condVertexLaw T J β (spinGlassSphereFinset T r h) p.2 r).real {true}| ∂ν := by
  classical
  have := hν.isProbabilityMeasure
  let Λ := spinGlassSphereFinset T r h
  let f (σ : Λ → Bool) : ℝ := (condVertexLaw T J β Λ σ r).real {true}
  have hf_int (s : Bool) : Integrable f (spinGlassCondSphereLaw T J β r h s) := Integrable.of_finite
  have hroot (s : Bool) :
      (downUpRootLaw T J β r h s).real {true} = ∫ τ, f τ ∂spinGlassCondSphereLaw T J β r h s := by
    rw [downUpRootLaw_real_singleton T J β r h s true, integral_fintype (hf_int s)]
    simp only [smul_eq_mul, f, Λ]
  have h1 : ∫ τ, f τ ∂spinGlassCondSphereLaw T J β r h true = ∫ p, f p.1 ∂ν := by
    rw [← hν.1, integral_map measurable_fst.aemeasurable (hν.1 ▸ hf_int true).aestronglyMeasurable]
  have h2 : ∫ τ, f τ ∂spinGlassCondSphereLaw T J β r h false = ∫ p, f p.2 ∂ν := by
    rw [← hν.2, integral_map measurable_snd.aemeasurable (hν.2 ▸ hf_int false).aestronglyMeasurable]
  rw [downUpTV_def, hroot true, hroot false, h1, h2,
    ← integral_sub Integrable.of_finite Integrable.of_finite, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))

/-- **Lemma `lem:NoClue` (finite-sum form, Section 7)**:
`‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV ≤ ∑_{p} ν(p) * ‖μ_r^{Λ, p.1} - μ_r^{Λ, p.2}‖_TV`. -/
theorem downUpTV_le_coupling_sum {V : Type*} [Fintype V] (T : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) [Fintype (spinGlassSphereFinset T r h → Bool)]
    {ν : Measure ((spinGlassSphereFinset T r h → Bool) × (spinGlassSphereFinset T r h → Bool))}
    (hν : IsSphereCoupling T J β r h ν) : downUpTV T J β r h ≤
      ∑ p : (spinGlassSphereFinset T r h → Bool) × (spinGlassSphereFinset T r h → Bool),
        ν.real {p} * |(condVertexLaw T J β (spinGlassSphereFinset T r h) p.1 r).real {true} -
          (condVertexLaw T J β (spinGlassSphereFinset T r h) p.2 r).real {true}| := by
  have := hν.isProbabilityMeasure
  refine (downUpTV_le_coupling_integral T J β r h hν).trans_eq ?_
  rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]

/-- Hybrid interpolating sequence `ℐ(σ, τ) = {ξ_i}_{i = 0}^ℓ` between `σ, τ : α → Bool` along
`e : Fin ℓ ≃ α` (Subsection 7.1): `τ(w)` on indices `< i`, and `σ(w)` on indices `≥ i`. -/
def interpolatingSeq {α : Type*} {ℓ : ℕ} (e : Fin ℓ ≃ α) (σ τ : α → Bool)
    (i : Fin (ℓ + 1)) (w : α) : Bool :=
  if (e.symm w).1 < i.1 then τ w else σ w

/-- Definitional unfolding of `interpolatingSeq`. -/
theorem interpolatingSeq_def {α : Type*} {ℓ : ℕ} (e : Fin ℓ ≃ α) (σ τ : α → Bool)
    (i : Fin (ℓ + 1)) (w : α) :
    interpolatingSeq e σ τ i w = if (e.symm w).1 < i.1 then τ w else σ w := by rfl

/-- At `i = 0`, `interpolatingSeq` starts at `σ`. -/
@[simp, grind =]
theorem interpolatingSeq_zero {α : Type*} {ℓ : ℕ} (e : Fin ℓ ≃ α) (σ τ : α → Bool) :
    interpolatingSeq e σ τ 0 = σ := by ext w; simp [interpolatingSeq]

/-- At `i = Fin.last ℓ`, `interpolatingSeq` ends at `τ`. -/
@[simp, grind =]
theorem interpolatingSeq_last {α : Type*} {ℓ : ℕ} (e : Fin ℓ ≃ α) (σ τ : α → Bool) :
    interpolatingSeq e σ τ (Fin.last ℓ) = τ := by ext w; simp [interpolatingSeq, (e.symm w).isLt]

private lemma interpolatingSeq_apply_of_ne {α : Type*} {ℓ : ℕ} (e : Fin ℓ ≃ α)
    (σ τ : α → Bool) (i : Fin ℓ) {w : α} (hw : w ≠ e i) :
    interpolatingSeq e σ τ i.succ w = interpolatingSeq e σ τ i.castSucc w := by
  have hidx : (e.symm w).1 ≠ i.1 := fun h ↦ hw (by simpa using congrArg e (Fin.ext h))
  have hlt_iff : (e.symm w).1 < i.1 + 1 ↔ (e.symm w).1 < i.1 := by omega
  simp [interpolatingSeq, hlt_iff]

private lemma interpolatingSeq_castSucc_ne_succ_iff {α : Type*} {ℓ : ℕ} (e : Fin ℓ ≃ α)
    (σ τ : α → Bool) (i : Fin ℓ) :
    interpolatingSeq e σ τ i.castSucc ≠ interpolatingSeq e σ τ i.succ ↔ σ (e i) ≠ τ (e i) := by
  refine ⟨fun hne heq ↦ hne ?_, fun hne heq ↦ hne ?_⟩
  · ext w
    by_cases hw : w = e i
    · subst hw; simp [interpolatingSeq, heq]
    · exact (interpolatingSeq_apply_of_ne e σ τ i hw).symm
  · simpa [interpolatingSeq] using congrFun heq (e i)

private lemma interpolatingSeq_succ_eq_update_of_ne {α : Type*} [DecidableEq α] {ℓ : ℕ}
    (e : Fin ℓ ≃ α) (σ τ : α → Bool) (i : Fin ℓ) (hne : σ (e i) ≠ τ (e i)) :
    interpolatingSeq e σ τ i.succ =
      Function.update (interpolatingSeq e σ τ i.castSucc) (e i)
        (!(interpolatingSeq e σ τ i.castSucc (e i))) := by
  ext w
  by_cases hw : w = e i
  · subst hw; rw [Function.update_self]; simp only [interpolatingSeq, ↓reduceIte, Fin.val_succ,
      lt_add_iff_pos_right, zero_lt_one, Equiv.symm_apply_apply]
    cases hσ : σ (e i) <;> cases hτ : τ (e i) <;> simp_all
  · rw [Function.update_of_ne hw, interpolatingSeq_apply_of_ne e σ τ i hw]

private lemma fin_telescope_sub {ℓ : ℕ} (g : Fin (ℓ + 1) → ℝ) :
    g 0 - g (Fin.last ℓ) = ∑ i : Fin ℓ, (g i.castSucc - g i.succ) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.succ_last]
    have h := ih (fun j ↦ g j.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at h
    linarith

/-- **Lemma `lemma:UpDownBoundInterpol` (Subsection 7.1)**:
`‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV ≤ ∑_{i = 1}^ℓ 𝔼[1{ξ_{i-1} ≠ ξ_i} * ‖μ_r^{Λ, ξ_{i-1}} - μ_r^{Λ, ξ_i}‖_TV]`.
-/
theorem downUpTV_le_interpolatingSeq {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) {ℓ : ℕ}
    (e : Fin ℓ ≃ spinGlassSphereFinset T r h)
    {ν : Measure ((spinGlassSphereFinset T r h → Bool) ×
      (spinGlassSphereFinset T r h → Bool))}
    (hν : IsSphereCoupling T J β r h ν) :
    let Λ := spinGlassSphereFinset T r h
    downUpTV T J β r h ≤
      ∑ i : Fin ℓ, ∫ p,
        (@ite ℝ (interpolatingSeq e p.1 p.2 i.castSucc ≠ interpolatingSeq e p.1 p.2 i.succ)
          (Classical.propDecidable _) 1 0) *
          |(condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 i.castSucc) r).real {true} -
            (condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 i.succ) r).real {true}| ∂ν := by
  intro Λ; classical
  have := hν.isProbabilityMeasure
  let term : Fin ℓ → ((Λ → Bool) × (Λ → Bool)) → ℝ := fun i p ↦
    (@ite ℝ (interpolatingSeq e p.1 p.2 i.castSucc ≠ interpolatingSeq e p.1 p.2 i.succ)
      (Classical.propDecidable _) 1 0) *
      |(condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 i.castSucc) r).real {true} -
        (condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 i.succ) r).real {true}|
  have hpt : ∀ p : (Λ → Bool) × (Λ → Bool),
      |(condVertexLaw T J β Λ p.1 r).real {true} -
        (condVertexLaw T J β Λ p.2 r).real {true}| ≤ ∑ i : Fin ℓ, term i p := fun p ↦ by
    let g : Fin (ℓ + 1) → ℝ := fun k ↦
      (condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 k) r).real {true}
    rw [show (condVertexLaw T J β Λ p.1 r).real {true} = g 0 by simp [g],
      show (condVertexLaw T J β Λ p.2 r).real {true} = g (Fin.last ℓ) by simp [g],
      fin_telescope_sub g]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    dsimp only [term, g]
    by_cases hne : interpolatingSeq e p.1 p.2 i.castSucc ≠ interpolatingSeq e p.1 p.2 i.succ
    · rw [ite_eq_left hne, one_mul]
    · push Not at hne; rw [hne, sub_self, abs_zero, mul_zero]
  exact (downUpTV_le_coupling_integral T J β r h hν).trans <|
    (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
      (integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite)

/-- **Proposition `pro:HammingPlusWorstCaseBoundUPDown` (Section 7)**:
`‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV ≤ ∑_{u ∈ Λ} ν{σ(u) ≠ τ(u)} * sup_{η} ‖μ_r^{Λ, η} - μ_r^{Λ, η_u}‖_TV`. -/
theorem downUpTV_le_hamming_mul_worstCase {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    {ν : Measure ((spinGlassSphereFinset T r h → Bool) × (spinGlassSphereFinset T r h → Bool))}
    (hν : IsSphereCoupling T J β r h ν) :
    let Λ := spinGlassSphereFinset T r h
    downUpTV T J β r h ≤ ∑ u : Λ, ν.real {p | p.1 u ≠ p.2 u} * ⨆ η : Λ → Bool,
      |(condVertexLaw T J β Λ η r).real {true} -
        (condVertexLaw T J β Λ (Function.update η u (!η u)) r).real {true}| := by
  intro Λ; have := hν.isProbabilityMeasure
  let ℓ := Fintype.card Λ
  let e : Fin ℓ ≃ Λ := (Fintype.equivFin Λ).symm
  let g (u : Λ) (η : Λ → Bool) : ℝ := |(condVertexLaw T J β Λ η r).real {true} -
    (condVertexLaw T J β Λ (Function.update η u (!η u)) r).real {true}|
  let W (u : Λ) : ℝ := ⨆ η : Λ → Bool, g u η
  refine (downUpTV_le_interpolatingSeq T J β r h e hν).trans ?_
  rw [← Fintype.sum_equiv e (fun i : Fin ℓ ↦ ν.real {p | p.1 (e i) ≠ p.2 (e i)} * W (e i))
    (fun u : Λ ↦ ν.real {p | p.1 u ≠ p.2 u} * W u) (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpt (p : (Λ → Bool) × (Λ → Bool)) :
      (@ite ℝ (interpolatingSeq e p.1 p.2 i.castSucc ≠ interpolatingSeq e p.1 p.2 i.succ)
        (Classical.propDecidable _) 1 0) *
        |(condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 i.castSucc) r).real {true} -
          (condVertexLaw T J β Λ (interpolatingSeq e p.1 p.2 i.succ) r).real {true}| ≤
        Set.indicator {q : (Λ → Bool) × (Λ → Bool) | q.1 (e i) ≠ q.2 (e i)}
          (fun _ ↦ W (e i)) p := by
    by_cases hne : p.1 (e i) ≠ p.2 (e i)
    · rw [ite_eq_left ((interpolatingSeq_castSucc_ne_succ_iff e p.1 p.2 i).mpr hne), one_mul,
        Set.indicator_of_mem hne, interpolatingSeq_succ_eq_update_of_ne e p.1 p.2 i hne]
      exact le_ciSup (Set.finite_range (g (e i))).bddAbove (interpolatingSeq e p.1 p.2 i.castSucc)
    · rw [ite_eq_right (mt (interpolatingSeq_castSucc_ne_succ_iff e p.1 p.2 i).mp hne), zero_mul,
        Set.indicator_of_notMem hne]
  have hm : MeasurableSet {q : (Λ → Bool) × (Λ → Bool) | q.1 (e i) ≠ q.2 (e i)} :=
    (Set.toFinite _).measurableSet
  rw [show ν.real {p | p.1 (e i) ≠ p.2 (e i)} * W (e i) =
    ∫ p, Set.indicator {q : (Λ → Bool) × (Λ → Bool) | q.1 (e i) ≠ q.2 (e i)}
      (fun _ ↦ W (e i)) p ∂ν by rw [integral_indicator hm, setIntegral_const, smul_eq_mul]]
  exact integral_mono Integrable.of_finite Integrable.of_finite hpt

end CouplingAndInterpolation

/-! ### 4. Explicit Down Coupling on finite trees and Proposition `prop:UpDownDistance` -/

section DownCoupling

private lemma condVertexLaw_eq_of_pinnedEvent_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) {K₁ K₂ : Finset V} {τ₁ : K₁ → Bool} {τ₂ : K₂ → Bool}
    (heq : pinnedEvent K₁ τ₁ = pinnedEvent K₂ τ₂) (w : V) :
    condVertexLaw G J β K₁ τ₁ w = condVertexLaw G J β K₂ τ₂ w := by
  rw [condVertexLaw_def, condVertexLaw_def, condPinnedSpinGlassMeasure_def,
    condPinnedSpinGlassMeasure_def, heq]

/-- Worst-case single-spin flip bound on the `h`-sphere (`\eqref{eq:FirstBound4prop:UpDownDistance}`
): for `0 < h` and `u : spinGlassSphereFinset T r h`, flipping `η` at `u` changes the conditional
root law by at most `∏_{e ∈ path(r, u)} Γ_e`. -/
theorem ciSup_condVertexLaw_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V)
    {h : ℕ} (hh : 0 < h) (u : spinGlassSphereFinset T r h) :
    let Λ := spinGlassSphereFinset T r h
    (⨆ η : Λ → Bool,
      |(condVertexLaw T J β Λ η r).real {true} -
        (condVertexLaw T J β Λ (Function.update η u (!η u)) r).real {true}|) ≤
      ∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e) := by
  intro Λ
  have hrΛ : r ∉ Λ := by
    rw [mem_spinGlassSphereFinset, SimpleGraph.edist_self]
    exact fun heq ↦ hh.ne (Nat.cast_injective heq)
  let M : Finset V := Λ.erase u.1
  have huM : u.1 ∉ M := Finset.notMem_erase u.1 Λ
  have hrM : r ∉ M := fun hm ↦ hrΛ (Finset.mem_of_mem_erase hm)
  refine ciSup_le fun η ↦ ?_
  let τ₀ : M → Bool := fun a ↦ η ⟨a.1, Finset.mem_of_mem_erase a.2⟩
  have hpin : ∀ η' : Λ → Bool, (∀ a : M, η' ⟨a.1, Finset.mem_of_mem_erase a.2⟩ = τ₀ a) →
      pinnedEvent Λ η' = pinnedEvent (insert u.1 M) (extendPinning u.1 M huM τ₀ (η' u)) := by
    intro η' hη'; ext σ; rw [mem_pinnedEvent_iff, mem_pinnedEvent_iff, forall_extendPinning_iff]
    refine ⟨fun hσ ↦ ⟨fun a ↦ (hσ ⟨a.1, Finset.mem_of_mem_erase a.2⟩).trans (hη' a), hσ u⟩,
      fun ⟨hM, hu_eq⟩ ⟨v, hv⟩ ↦ ?_⟩
    by_cases hvu : v = u.1
    · subst v; exact hu_eq
    · exact (hM ⟨v, Finset.mem_erase.mpr ⟨hvu, hv⟩⟩).trans
        (hη' ⟨v, Finset.mem_erase.mpr ⟨hvu, hv⟩⟩).symm
  have hflip_M : ∀ a : M,
      Function.update η u (!η u) ⟨a.1, Finset.mem_of_mem_erase a.2⟩ = τ₀ a := fun a ↦
    Function.update_of_ne (fun heq ↦ (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val heq)) _ _
  rw [condVertexLaw_eq_of_pinnedEvent_eq T J β (hpin η fun _ ↦ rfl) r,
    condVertexLaw_eq_of_pinnedEvent_eq T J β (hpin _ hflip_M) r, Function.update_self,
    ← treePathEdges_symm T hT u.1 r]
  have hbound := (condVertexLaw_tv_eq_abs_sub T J β _ _ _ _ r).symm.trans_le
    (pairwiseInfluenceBound T hT J β u.1 r M huM hrM τ₀)
  cases hs : η u
  · rw [Bool.not_false, abs_sub_comm]; exact hbound
  · rw [Bool.not_true]; exact hbound

/-- Parent of vertex `w` in a tree `T` rooted at `r` (mapping `r` to `r`). -/
noncomputable def treeParent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r w : V) : V :=
  (Classical.choose (hT.existsUnique_path w r)).snd

/-- Definitional unfolding of `treeParent`. -/
theorem treeParent_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r w : V) :
    treeParent T hT r w = (Classical.choose (hT.existsUnique_path w r)).snd := by rfl

private lemma treeParent_adj {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    {w : V} (hw : w ≠ r) : T.Adj (treeParent T hT r w) w :=
  ((Classical.choose (hT.existsUnique_path w r)).adj_snd
    (SimpleGraph.Walk.not_nil_of_ne hw)).symm

private lemma treePathEdges_insert_treeParent {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) {w : V} (hw : w ≠ r) :
    treePathEdges T r w =
        insert s(treeParent T hT r w, w) (treePathEdges T r (treeParent T hT r w)) ∧
      s(treeParent T hT r w, w) ∉ treePathEdges T r (treeParent T hT r w) := by
  let p := Classical.choose (hT.existsUnique_path w r)
  have hp : p.IsPath := (Classical.choose_spec (hT.existsUnique_path w r)).1
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hw
  have hcons : p = SimpleGraph.Walk.cons (p.adj_snd hnil) p.tail := (p.cons_tail_eq hnil).symm
  have hp' : (SimpleGraph.Walk.cons (p.adj_snd hnil) p.tail).IsPath := hcons ▸ hp
  have htail : (p.tail : T.Walk (treeParent T hT r w) r).IsPath := hp'.of_cons
  have htail_eq : treePathEdges T (treeParent T hT r w) r = p.tail.edges.toFinset :=
    treePathEdges_eq_edges_toFinset T hT htail
  have hnd : s(w, treeParent T hT r w) ∉ p.tail.edges := (List.nodup_cons.mp hp'.edges_nodup).1
  rw [Sym2.eq_swap] at hnd
  rw [treePathEdges_symm T hT r w, treePathEdges_symm T hT r (treeParent T hT r w),
    treePathEdges_eq_edges_toFinset T hT hp, htail_eq]
  have hedges : p.edges = s(w, treeParent T hT r w) :: p.tail.edges := by
    conv_lhs => rw [hcons]
    rfl
  rw [hedges, List.toFinset_cons, List.mem_toFinset, Sym2.eq_swap]
  exact ⟨rfl, hnd⟩

private lemma card_treePathEdges_treeParent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) {w : V} (hw : w ≠ r) :
    (treePathEdges T r (treeParent T hT r w)).card + 1 = (treePathEdges T r w).card := by
  classical
  obtain ⟨heq, hnm⟩ := treePathEdges_insert_treeParent T hT r hw
  rw [heq, Finset.card_insert_of_notMem hnm]

private lemma prod_edgeFinset_eq_prod_erase_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) [Fintype T.edgeSet] (r : V) (g : Sym2 V → ℝ) :
    (∏ e ∈ T.edgeFinset, g e) =
      ∏ w ∈ (Finset.univ : Finset V).erase r, g s(treeParent T hT r w, w) := by
  let f : V → Sym2 V := fun w ↦ s(treeParent T hT r w, w)
  have hinj : Set.InjOn f ((Finset.univ : Finset V).erase r) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · have hc₁ := card_treePathEdges_treeParent T hT r (Finset.ne_of_mem_erase hw₁)
      have hc₂ := card_treePathEdges_treeParent T hT r (Finset.ne_of_mem_erase hw₂)
      rw [h1, h2] at hc₁; omega
  have hsub : ((Finset.univ : Finset V).erase r).image f ⊆ T.edgeFinset := by
    intro e he; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact T.mem_edgeFinset.mpr (treeParent_adj T hT r (Finset.ne_of_mem_erase hw))
  have hcard : T.edgeFinset.card ≤ (((Finset.univ : Finset V).erase r).image f).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
    have htree := hT.card_edgeFinset
    omega
  rw [← Finset.eq_of_subset_of_card_le hsub hcard, Finset.prod_image hinj]

private lemma condRootGibbs_real_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s : Bool)
    (σ : V → Bool) :
    ((spinGlassGibbsMeasure T J β)[|{η : V → Bool | η r = s}]).real {σ} =
      if σ r = s then ∏ w ∈ (Finset.univ : Finset V).erase r,
        spinGlassMatrix β (J s(treeParent T hT r w, w)) (σ (treeParent T hT r w)) (σ w) else 0 := by
  classical
  have hmr : MeasurableSet {η : V → Bool | η r = s} :=
    @measurable_pi_apply V (fun _ ↦ Bool) _ r {s} (measurableSet_singleton s)
  rw [measureReal_def, cond_apply hmr, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, spinGlassGibbsMeasure_real_eval_eq_half]
  by_cases hσr : σ r = s
  · have hinter : {η : V → Bool | η r = s} ∩ {σ} = {σ} := by ext η; simp [eq_comm, hσr]
    rw [hinter, ite_eq_left hσr, spinGlassGibbsMeasure_real_singleton,
      spinGlassIndPartition_tree T hT J β, spinGlassIndWeight_def,
      spinGlassIndEnergy_eq_sum_edgeFinset, Finset.mul_sum, Real.exp_sum,
      prod_edgeFinset_eq_prod_erase_root T hT r
        (fun e ↦ Real.exp (β * Sym2.lift ⟨fun u v ↦ if σ u = σ v then J s(u, v) else 0,
          fun u v ↦ by by_cases huv : σ u = σ v <;> simp [huv, Sym2.eq_swap, eq_comm]⟩ e)),
      prod_edgeFinset_eq_prod_erase_root T hT r (fun e ↦ Real.exp (β * J e) + 1)]
    have hden : (∏ w ∈ (Finset.univ : Finset V).erase r,
        (Real.exp (β * J s(treeParent T hT r w, w)) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    rw [show (1 / 2 : ℝ)⁻¹ * ((∏ w ∈ (Finset.univ : Finset V).erase r,
          Real.exp (β * Sym2.lift ⟨fun u v ↦ if σ u = σ v then J s(u, v) else 0, _⟩
            s(treeParent T hT r w, w))) / (2 * ∏ w ∈ (Finset.univ : Finset V).erase r,
            (Real.exp (β * J s(treeParent T hT r w, w)) + 1))) =
        (∏ w ∈ (Finset.univ : Finset V).erase r, Real.exp (β * if σ (treeParent T hT r w) = σ w
          then J s(treeParent T hT r w, w) else 0)) / (∏ w ∈ (Finset.univ : Finset V).erase r,
          (Real.exp (β * J s(treeParent T hT r w, w)) + 1)) by
      dsimp only [Sym2.lift_mk]; field_simp [hden], ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [spinGlassMatrix_apply]; split_ifs <;> simp
  · have hinter : {η : V → Bool | η r = s} ∩ {σ} = ∅ := by
      ext η; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, rfl⟩; exact hσr h1
    rw [hinter, ite_eq_right hσr, measureReal_empty, mul_zero]

/-- Single-edge maximal coupling kernel on `Bool × Bool` for spin-glass transition rows
`spinGlassMatrix β J_e s₁` and `spinGlassMatrix β J_e s₂` (Section 7, Down Coupling). -/
noncomputable def edgeMaxCoupling (β J_e : ℝ) (s₁ s₂ b₁ b₂ : Bool) : ℝ :=
  if s₁ = s₂ then if b₁ = b₂ then spinGlassMatrix β J_e s₁ b₁ else 0
  else
    let a := spinGlassMatrix β J_e s₁ true
    if b₁ = b₂ then min a (1 - a) else if b₁ then max (a - (1 - a)) 0 else max ((1 - a) - a) 0

/-- Definitional unfolding of `edgeMaxCoupling`. -/
theorem edgeMaxCoupling_def (β J_e : ℝ) (s₁ s₂ b₁ b₂ : Bool) :
    edgeMaxCoupling β J_e s₁ s₂ b₁ b₂ =
      if s₁ = s₂ then if b₁ = b₂ then spinGlassMatrix β J_e s₁ b₁ else 0
      else
        let a := spinGlassMatrix β J_e s₁ true
        if b₁ = b₂ then min a (1 - a)
        else if b₁ then max (a - (1 - a)) 0 else max ((1 - a) - a) 0 := by rfl

private lemma spinGlassMatrix_pos_and_le_one (β J_e : ℝ) (s b : Bool) :
    0 < spinGlassMatrix β J_e s b ∧ spinGlassMatrix β J_e s b ≤ 1 := by
  rw [spinGlassMatrix_apply]
  have hpos : 0 < Real.exp (β * J_e) + 1 := by positivity
  refine ⟨by split_ifs <;> positivity, ?_⟩
  split_ifs <;> exact (div_le_one hpos).mpr (by linarith [Real.exp_pos (β * J_e)])

/-- Nonnegativity of `edgeMaxCoupling`. -/
theorem edgeMaxCoupling_nonneg (β J_e : ℝ) (s₁ s₂ b₁ b₂ : Bool) :
    0 ≤ edgeMaxCoupling β J_e s₁ s₂ b₁ b₂ := by
  rw [edgeMaxCoupling_def]
  obtain ⟨ha0, ha1⟩ := spinGlassMatrix_pos_and_le_one β J_e s₁ true
  obtain ⟨hb0, _⟩ := spinGlassMatrix_pos_and_le_one β J_e s₁ b₁
  dsimp only; split_ifs
  · exact hb0.le
  · exact le_rfl
  · exact le_min ha0.le (by linarith)
  · exact le_max_right _ _
  · exact le_max_right _ _

private lemma edgeMaxCoupling_swap (β J_e : ℝ) (s₁ s₂ b₁ b₂ : Bool) :
    edgeMaxCoupling β J_e s₂ s₁ b₂ b₁ = edgeMaxCoupling β J_e s₁ s₂ b₁ b₂ := by
  have hrow1 := spinGlassMatrix_row_sum β J_e true; simp only [Fintype.sum_bool] at hrow1
  have hflip : spinGlassMatrix β J_e false true = 1 - spinGlassMatrix β J_e true true := by
    have : spinGlassMatrix β J_e false true = spinGlassMatrix β J_e true false := by
      simp [spinGlassMatrix_apply]
    linarith
  cases s₁ <;> cases s₂ <;> cases b₁ <;> cases b₂ <;>
    simp only [edgeMaxCoupling_def, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, hflip,
      sub_sub_cancel, min_comm]

/-- First marginal of `edgeMaxCoupling`: summing over `b₂` recovers `spinGlassMatrix β J_e s₁ b₁`.
-/
theorem sum_edgeMaxCoupling_snd (β J_e : ℝ) (s₁ s₂ b₁ : Bool) :
    (∑ b₂ : Bool, edgeMaxCoupling β J_e s₁ s₂ b₁ b₂) = spinGlassMatrix β J_e s₁ b₁ := by
  have hrow := spinGlassMatrix_row_sum β J_e s₁; simp only [Fintype.sum_bool] at hrow ⊢
  by_cases hs : s₁ = s₂
  · subst hs; cases b₁ <;> simp [edgeMaxCoupling]
  · let a := spinGlassMatrix β J_e s₁ true
    rcases le_total a (1 - a) with hle | hle
    · have h1 : min a (1 - a) = a := min_eq_left hle
      have h2 : max (a - (1 - a)) 0 = 0 := max_eq_right (by linarith)
      have h3 : max ((1 - a) - a) 0 = 1 - a - a := max_eq_left (by linarith)
      cases b₁ <;> simp only [edgeMaxCoupling, hs, ↓reduceIte, Bool.true_eq_false,
        Bool.false_eq_true, a, h1, h2, h3] <;> linarith
    · have h1 : min a (1 - a) = 1 - a := min_eq_right hle
      have h2 : max (a - (1 - a)) 0 = a - (1 - a) := max_eq_left (by linarith)
      have h3 : max ((1 - a) - a) 0 = 0 := max_eq_right (by linarith)
      cases b₁ <;> simp only [edgeMaxCoupling, hs, ↓reduceIte, Bool.true_eq_false,
        Bool.false_eq_true, a, h1, h2, h3] <;> linarith

/-- Second marginal of `edgeMaxCoupling`: summing over `b₁` recovers `spinGlassMatrix β J_e s₂ b₂`.
-/
theorem sum_edgeMaxCoupling_fst (β J_e : ℝ) (s₁ s₂ b₂ : Bool) :
    (∑ b₁ : Bool, edgeMaxCoupling β J_e s₁ s₂ b₁ b₂) = spinGlassMatrix β J_e s₂ b₂ := by
  rw [Fintype.sum_bool, edgeMaxCoupling_swap β J_e s₂ s₁ b₂ true,
    edgeMaxCoupling_swap β J_e s₂ s₁ b₂ false, ← Fintype.sum_bool]
  exact sum_edgeMaxCoupling_snd β J_e s₂ s₁ b₂

/-- Disagreement probability under `edgeMaxCoupling` equals `edgeInfluence β J_e` when `s₁ ≠ s₂`. -/
theorem sum_edgeMaxCoupling_ne (β J_e : ℝ) (s₁ s₂ : Bool) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, if b₁ ≠ b₂ then edgeMaxCoupling β J_e s₁ s₂ b₁ b₂ else 0) =
      if s₁ = s₂ then 0 else edgeInfluence β J_e := by
  by_cases hs : s₁ = s₂
  · subst hs; simp [edgeMaxCoupling]
  · rw [ite_eq_right hs]
    simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, not_false_eq_true, zero_add, add_zero, edgeMaxCoupling, hs]
    let a := spinGlassMatrix β J_e s₁ true
    have hmax : max (a - (1 - a)) 0 + max ((1 - a) - a) 0 = |2 * a - 1| := by
      rcases le_total a (1 - a) with hle | hle
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
    change max (a - (1 - a)) 0 + max ((1 - a) - a) 0 = edgeInfluence β J_e
    rw [hmax, edgeInfluence_def]
    have hden : 0 < Real.exp (β * J_e) + 1 := by positivity
    cases s₁
    · have ha : 2 * a - 1 = (1 - Real.exp (β * J_e)) / (Real.exp (β * J_e) + 1) := by
        dsimp only [a]; rw [spinGlassMatrix_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
        field_simp [hden.ne']; ring
      rw [ha, abs_div, abs_of_pos hden, add_comm 1]
    · have ha : 2 * a - 1 = -(1 - Real.exp (β * J_e)) / (Real.exp (β * J_e) + 1) := by
        dsimp only [a]; rw [spinGlassMatrix_apply]; simp only [↓reduceIte]
        field_simp [hden.ne']; ring
      rw [ha, abs_div, abs_neg, abs_of_pos hden, add_comm 1]

private def IsAncestorClosed {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    (S : Finset V) : Prop := r ∈ S ∧ ∀ w ∈ S, w ≠ r → treeParent T hT r w ∈ S

private lemma exists_max_depth_leaf {V : Type*} [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) {S : Finset V} (hS : IsAncestorClosed T hT r S) (hne : (S \ {r}).Nonempty) :
    ∃ l ∈ S, l ≠ r ∧ IsAncestorClosed T hT r (S.erase l) ∧ treeParent T hT r l ∈ S.erase l ∧
      ∀ w ∈ (S.erase l).erase r, treeParent T hT r w ≠ l := by
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image (S \ {r})
    (fun w ↦ (treePathEdges T r w).card) hne
  obtain ⟨hlS, hlr'⟩ := Finset.mem_sdiff.mp hl_mem
  have hlr : l ≠ r := Finset.notMem_singleton.mp hlr'
  have hno : ∀ w ∈ S, w ≠ l → w ≠ r → treeParent T hT r w ≠ l := fun w hwS _ hwr hpar ↦ by
    have hle := hl_max w (Finset.mem_sdiff.mpr ⟨hwS, Finset.notMem_singleton.mpr hwr⟩)
    have hc := card_treePathEdges_treeParent T hT r hwr; rw [hpar] at hc; omega
  refine ⟨l, hlS, hlr, ⟨Finset.mem_erase.mpr ⟨hlr.symm, hS.1⟩, fun w hw hwr ↦ ?_⟩,
    Finset.mem_erase.mpr ⟨fun heq ↦ by
      have hc := card_treePathEdges_treeParent T hT r hlr; rw [heq] at hc; omega, hS.2 l hlS hlr⟩,
    fun w hw ↦ ?_⟩
  · obtain ⟨hwl, hwS⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_erase.mpr ⟨hno w hwS hwl hwr, hS.2 w hwS hwr⟩
  · obtain ⟨hwr, hw'⟩ := Finset.mem_erase.mp hw; obtain ⟨hwl, hwS⟩ := Finset.mem_erase.mp hw'
    exact hno w hwS hwl hwr

private noncomputable def treeMarkovWeightOn {V A : Type*} [DecidableEq V] [DecidableEq A]
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (a₀ : A) (K : V → A → A → ℝ)
    (S : Finset V) (ω : V → A) : ℝ :=
  if ω r = a₀ then ∏ w ∈ S.erase r, K w (ω (treeParent T hT r w)) (ω w) else 0

private def cfgOnA {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (dflt : A) (S : Finset V) : Finset (V → A) :=
  Finset.univ.filter fun ω ↦ ∀ x, x ∉ S → ω x = dflt

private lemma sum_cfgOnA_insert {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq A] (dflt : A) {S : Finset V} {l : V} (hl : l ∉ S) (F : (V → A) → ℝ) :
    (∑ ω ∈ cfgOnA dflt (insert l S), F ω) =
      ∑ ω₀ ∈ cfgOnA dflt S, ∑ b : A, F (Function.update ω₀ l b) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ Function.update p.1 l p.2)
    (fun ⟨ω₀, b⟩ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
      rw [Finset.mem_insert, not_or] at hx
      rw [Function.update_of_ne hx.1,
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 x hx.2]⟩)
    (fun ⟨ω₁, b₁⟩ hp₁ ⟨ω₂, b₂⟩ hp₂ heq ↦ ?_) (fun ω hω ↦ ?_) (fun _ _ ↦ rfl)
  · have hb : b₁ = b₂ := by simpa using congrFun heq l
    subst hb; refine Prod.ext (funext fun x ↦ ?_) rfl
    by_cases hxl : x = l
    · subst hxl; rw [(Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2 x hl,
        (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2 x hl]
    · have h := congrFun heq x; rwa [Function.update_of_ne hxl, Function.update_of_ne hxl] at h
  · have hω' := (Finset.mem_filter.mp hω).2
    let ω₀ : V → A := Function.update ω l dflt
    have hω₀ : ω₀ ∈ cfgOnA dflt S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
      by_cases hxl : x = l
      · subst hxl; simp [ω₀]
      · rw [show ω₀ x = ω x from Function.update_of_ne hxl _ _]; exact hω' x (by simp [hxl, hx])⟩
    refine ⟨(ω₀, ω l), Finset.mem_product.mpr ⟨hω₀, Finset.mem_univ _⟩, ?_⟩
    ext x; by_cases hxl : x = l
    · subst hxl; simp [ω₀]
    · simp [ω₀, hxl]

private lemma sum_treeMarkovWeightOn_eigen {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (dflt : A) (T : SimpleGraph V) (hT : T.IsTree) (r : V) (a₀ : A)
    (K : V → A → A → ℝ) (hK1 : ∀ w a, (∑ b : A, K w a b) = 1) (g : A → ℝ) (γ : Sym2 V → ℝ)
    (heig : ∀ w, w ≠ r → ∀ a : A, (∑ b : A, K w a b * g b) = γ s(treeParent T hT r w, w) * g a)
    {S : Finset V} (hS : IsAncestorClosed T hT r S) {u : V} (hu : u ∈ S) :
    (∑ ω ∈ cfgOnA dflt S, g (ω u) * treeMarkovWeightOn T hT r a₀ K S ω) =
      g a₀ * ∏ e ∈ treePathEdges T r u, γ e := by
  induction hn : S.card using Nat.strong_induction_on generalizing S u with
  | ind n ih =>
    by_cases hne : (S \ {r}).Nonempty
    · obtain ⟨l, hlS, hlr, hS', hpar_mem, hno_child⟩ := exists_max_depth_leaf T hT r hS hne
      let S' := S.erase l
      have hl_not : l ∉ S' := Finset.notMem_erase l S
      have hins : insert l S' = S := Finset.insert_erase hlS
      have hcard : S'.card < n := hn ▸ Finset.card_erase_lt_of_mem hlS
      have herase : (insert l S').erase r = insert l (S'.erase r) := by
        ext x; by_cases hxl : x = l
        · subst hxl; simp [hlr]
        · simp [hxl]
      have hl_er : l ∉ S'.erase r := fun hm ↦ hl_not (Finset.mem_of_mem_erase hm)
      have hpl_ne : treeParent T hT r l ≠ l := fun heq ↦ hl_not (heq ▸ hpar_mem)
      have hwt_ins (ω₀ : V → A) (b : A) :
          treeMarkovWeightOn T hT r a₀ K (insert l S') (Function.update ω₀ l b) =
            treeMarkovWeightOn T hT r a₀ K S' ω₀ * K l (ω₀ (treeParent T hT r l)) b := by
        simp only [treeMarkovWeightOn, Function.update_of_ne hlr.symm]; split_ifs
        · rw [herase, Finset.prod_insert hl_er, Function.update_self,
            Function.update_of_ne hpl_ne, mul_comm]
          congr 1; refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hwl : w ≠ l := fun heq ↦ hl_er (heq ▸ hw)
          rw [Function.update_of_ne hwl, Function.update_of_ne (hno_child w hw)]
        · rw [zero_mul]
      rw [← hins, sum_cfgOnA_insert dflt hl_not]
      by_cases hul : u = l
      · subst u
        have hstep : ∀ ω₀ ∈ cfgOnA dflt S',
            (∑ b : A, g (Function.update ω₀ l b l) *
              treeMarkovWeightOn T hT r a₀ K (insert l S') (Function.update ω₀ l b)) =
            γ s(treeParent T hT r l, l) *
              (g (ω₀ (treeParent T hT r l)) * treeMarkovWeightOn T hT r a₀ K S' ω₀) := by
          intro ω₀ _; simp_rw [Function.update_self, hwt_ins ω₀]
          have hcomm (b : A) :
              g b * (treeMarkovWeightOn T hT r a₀ K S' ω₀ * K l (ω₀ (treeParent T hT r l)) b) =
              treeMarkovWeightOn T hT r a₀ K S' ω₀ *
                (K l (ω₀ (treeParent T hT r l)) b * g b) := by ring
          simp_rw [hcomm, ← Finset.mul_sum, heig l hlr]; ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih S'.card hcard hS' hpar_mem rfl]
        obtain ⟨hedges, hnm⟩ := treePathEdges_insert_treeParent T hT r hlr
        rw [hedges, Finset.prod_insert hnm]; ring
      · have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hul, hu⟩
        have hstep : ∀ ω₀ ∈ cfgOnA dflt S',
            (∑ b : A, g (Function.update ω₀ l b u) *
              treeMarkovWeightOn T hT r a₀ K (insert l S') (Function.update ω₀ l b)) =
            g (ω₀ u) * treeMarkovWeightOn T hT r a₀ K S' ω₀ := fun ω₀ _ ↦ by
          simp_rw [Function.update_of_ne hul, hwt_ins ω₀, ← mul_assoc, ← Finset.mul_sum, hK1,
            mul_one]
        rw [Finset.sum_congr rfl hstep]; exact ih S'.card hcard hS' huS' rfl
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hSr : S = {r} := Finset.Subset.antisymm hne (Finset.singleton_subset_iff.mpr hS.1)
      subst S; have hur : u = r := Finset.mem_singleton.mp hu; subst u
      rw [treePathEdges_self T hT r, Finset.prod_empty, mul_one]
      let ω_r : V → A := Function.update (fun _ ↦ dflt) r a₀
      have hmem : ω_r ∈ cfgOnA dflt {r} := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
        simp [ω_r, Finset.notMem_singleton.mp hx]⟩
      rw [Finset.sum_eq_single ω_r (fun ω hω hne_ω ↦ by
          simp only [treeMarkovWeightOn, Finset.erase_singleton, Finset.prod_empty]
          by_cases hωr : ω r = a₀
          · exfalso; apply hne_ω; ext x; by_cases hxr : x = r
            · subst x; simp [ω_r, hωr]
            · simp [ω_r, hxr, (Finset.mem_filter.mp hω).2 x (Finset.notMem_singleton.mpr hxr)]
          · simp [hωr])
        (fun hnm ↦ (hnm hmem).elim)]
      simp [ω_r, treeMarkovWeightOn]

/-- Explicit joint probability weight of `(σ, τ)` under the tree **Down Coupling** (Section 7). -/
noncomputable def downCouplingWeight {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s₁ s₂ : Bool) (σ τ : V → Bool) : ℝ :=
  let _ := Classical.decEq V
  if σ r = s₁ ∧ τ r = s₂ then ∏ w ∈ (Finset.univ : Finset V).erase r,
    edgeMaxCoupling β (J s(treeParent T hT r w, w))
      (σ (treeParent T hT r w)) (τ (treeParent T hT r w)) (σ w) (τ w) else 0

/-- Definitional unfolding of `downCouplingWeight`. -/
theorem downCouplingWeight_def {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s₁ s₂ : Bool) (σ τ : V → Bool) :
    downCouplingWeight T hT J β r s₁ s₂ σ τ =
      let _ := Classical.decEq V
      if σ r = s₁ ∧ τ r = s₂ then ∏ w ∈ (Finset.univ : Finset V).erase r,
        edgeMaxCoupling β (J s(treeParent T hT r w, w))
          (σ (treeParent T hT r w)) (τ (treeParent T hT r w)) (σ w) (τ w) else 0 := by rfl

private lemma downCouplingWeight_nonneg {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s₁ s₂ : Bool) (σ τ : V → Bool) :
    0 ≤ downCouplingWeight T hT J β r s₁ s₂ σ τ := by
  dsimp only [downCouplingWeight]; split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ edgeMaxCoupling_nonneg _ _ _ _ _ _
  · exact le_rfl

private lemma downCouplingWeight_swap {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s₁ s₂ : Bool) (σ τ : V → Bool) :
    downCouplingWeight T hT J β r s₂ s₁ τ σ = downCouplingWeight T hT J β r s₁ s₂ σ τ := by
  let _ := Classical.decEq V; dsimp only [downCouplingWeight]
  by_cases h : σ r = s₁ ∧ τ r = s₂
  · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
    exact Finset.prod_congr rfl fun _ _ ↦ edgeMaxCoupling_swap _ _ _ _ _ _
  · rw [ite_eq_right (fun hc ↦ h ⟨hc.2, hc.1⟩), ite_eq_right h]

private lemma sum_downCouplingWeight_snd {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s₁ s₂ : Bool)
    (σ : V → Bool) :
    (∑ τ : V → Bool, downCouplingWeight T hT J β r s₁ s₂ σ τ) =
      ((spinGlassGibbsMeasure T J β)[|{η : V → Bool | η r = s₁}]).real {σ} := by
  rw [condRootGibbs_real_singleton T hT J β r s₁ σ]
  by_cases hσr : σ r = s₁
  · rw [ite_eq_left hσr]
    let M (w : V) : ℝ :=
      spinGlassMatrix β (J s(treeParent T hT r w, w)) (σ (treeParent T hT r w)) (σ w)
    have hM_ne (w : V) : M w ≠ 0 := (spinGlassMatrix_pos_and_le_one β
      (J s(treeParent T hT r w, w)) (σ (treeParent T hT r w)) (σ w)).1.ne'
    let K_σ (w : V) (s b : Bool) : ℝ :=
      edgeMaxCoupling β (J s(treeParent T hT r w, w)) (σ (treeParent T hT r w)) s (σ w) b / M w
    have hK1 (w : V) (s : Bool) : (∑ b : Bool, K_σ w s b) = 1 := by
      dsimp only [K_σ]; rw [← Finset.sum_div, sum_edgeMaxCoupling_snd, div_self (hM_ne w)]
    have h1 := sum_treeMarkovWeightOn_eigen false T hT r s₂ K_σ hK1 (fun _ ↦ 1) (fun _ ↦ 1)
      (fun w _ s ↦ by simp only [mul_one, hK1 w s])
      ⟨Finset.mem_univ r, fun _ _ _ ↦ Finset.mem_univ _⟩ (Finset.mem_univ r)
    have hcfg : cfgOnA false (Finset.univ : Finset V) = Finset.univ := by ext; simp [cfgOnA]
    rw [hcfg, treePathEdges_self T hT r, Finset.prod_empty, mul_one] at h1
    have hpt (τ : V → Bool) : downCouplingWeight T hT J β r s₁ s₂ σ τ =
        (∏ w ∈ (Finset.univ : Finset V).erase r, M w) *
          (1 * treeMarkovWeightOn T hT r s₂ K_σ Finset.univ τ) := by
      have hdec : downCouplingWeight T hT J β r s₁ s₂ σ τ = if σ r = s₁ ∧ τ r = s₂ then
          ∏ w ∈ (Finset.univ : Finset V).erase r, edgeMaxCoupling β (J s(treeParent T hT r w, w))
            (σ (treeParent T hT r w)) (τ (treeParent T hT r w)) (σ w) (τ w) else 0 := by
        dsimp only [downCouplingWeight]
        by_cases hc : σ r = s₁ ∧ τ r = s₂
        · rw [ite_eq_left hc, ite_eq_left hc]; exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
        · rw [ite_eq_right hc, ite_eq_right hc]
      rw [hdec]; simp only [treeMarkovWeightOn, hσr, true_and, one_mul]; split_ifs
      · rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ ↦ (mul_div_cancel₀ _ (hM_ne w)).symm
      · rw [mul_zero]
    rw [Finset.sum_congr rfl (fun τ _ ↦ hpt τ), ← Finset.mul_sum, h1, mul_one]
  · rw [ite_eq_right hσr]
    exact Finset.sum_eq_zero fun τ _ ↦ by
      dsimp only [downCouplingWeight]; exact ite_eq_right fun hc ↦ hσr hc.1

/-- Explicit **Down Coupling** probability measure on `(V → Bool) × (V → Bool)` (Section 7). -/
noncomputable def downCoupling {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) : Measure ((V → Bool) × (V → Bool)) :=
  Measure.sum fun p : (V → Bool) × (V → Bool) ↦
    ENNReal.ofReal (downCouplingWeight T hT J β r true false p.1 p.2) • Measure.dirac p

/-- Definitional unfolding of `downCoupling`. -/
theorem downCoupling_def {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) : downCoupling T hT J β r =
      Measure.sum fun p : (V → Bool) × (V → Bool) ↦
        ENNReal.ofReal (downCouplingWeight T hT J β r true false p.1 p.2) •
          Measure.dirac p := by rfl

private lemma downCoupling_singleton {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (p : (V → Bool) × (V → Bool)) :
    downCoupling T hT J β r {p} =
      ENNReal.ofReal (downCouplingWeight T hT J β r true false p.1 p.2) := by
  rw [downCoupling_def, Measure.sum_apply _ (measurableSet_singleton p),
    tsum_eq_single p (fun q hq ↦ by simp [Ne.symm hq])]; simp

private lemma map_eq_of_sum_singleton {α β : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β] [DecidableEq β]
    [MeasurableSingletonClass β] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {f : α → β}
    (hf : Measurable f) (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hμ : ∀ a, μ {a} = ENNReal.ofReal (w a))
    (hsum : ∀ b, (∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), w a) = ν.real {b}) :
    μ.map f = ν := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton b),
    show (f ⁻¹' ({b} : Set β)) = ⋃ a ∈ Finset.univ.filter (fun a ↦ f a = b), ({a} : Set α)
      from by ext a; simp,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun a _ ↦ measurableSet_singleton a)]
  simp_rw [hμ]; rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw0 a), hsum b, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top ν {b})]

/-- First marginal of `downCoupling` equals `(spinGlassGibbsMeasure T J β)[|{σ | σ r = true}]`. -/
theorem downCoupling_map_fst {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) :
    (downCoupling T hT J β r).map Prod.fst =
      (spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ r = true}] := by
  classical
  refine map_eq_of_sum_singleton measurable_fst
    (fun p ↦ downCouplingWeight T hT J β r true false p.1 p.2)
    (fun p ↦ downCouplingWeight_nonneg T hT J β r true false p.1 p.2)
    (downCoupling_singleton T hT J β r) fun σ ↦ ?_
  rw [show Finset.univ.filter (fun p : (V → Bool) × (V → Bool) ↦ p.1 = σ) =
      Finset.univ.image (fun τ : V → Bool ↦ (σ, τ)) by ext ⟨a, b⟩; simp [eq_comm],
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
    sum_downCouplingWeight_snd T hT J β r true false σ]

/-- Second marginal of `downCoupling` equals `(spinGlassGibbsMeasure T J β)[|{σ | σ r = false}]`. -/
theorem downCoupling_map_snd {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) :
    (downCoupling T hT J β r).map Prod.snd =
      (spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ r = false}] := by
  classical
  refine map_eq_of_sum_singleton measurable_snd
    (fun p ↦ downCouplingWeight T hT J β r true false p.1 p.2)
    (fun p ↦ downCouplingWeight_nonneg T hT J β r true false p.1 p.2)
    (downCoupling_singleton T hT J β r) fun τ ↦ ?_
  rw [show Finset.univ.filter (fun p : (V → Bool) × (V → Bool) ↦ p.2 = τ) =
      Finset.univ.image (fun σ : V → Bool ↦ (σ, τ)) by ext ⟨a, b⟩; simp [eq_comm],
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  simp_rw [← downCouplingWeight_swap T hT J β r true false]
  exact sum_downCouplingWeight_snd T hT J β r false true τ

/-- `downCoupling T hT J β r` is a probability measure. -/
instance instIsProbabilityMeasureDownCoupling {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) :
    IsProbabilityMeasure (downCoupling T hT J β r) where
  measure_univ := by
    have _ : IsProbabilityMeasure
        ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ r = true}]) :=
      cond_isProbabilityMeasure (by simp)
    rw [show downCoupling T hT J β r Set.univ =
        ((downCoupling T hT J β r).map Prod.fst) Set.univ from by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ],
      downCoupling_map_fst, measure_univ]

/-- Exact disagreement probability under `downCoupling`:
`Pr_{(σ, τ) ~ downCoupling}[σ(u) ≠ τ(u)] = ∏_{e ∈ path(r, u)} Γ_e`. -/
theorem downCoupling_real_disagree_eq {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r u : V) :
    (downCoupling T hT J β r).real {p : (V → Bool) × (V → Bool) | p.1 u ≠ p.2 u} =
      ∏ e ∈ treePathEdges T r u, edgeInfluence β (J e) := by
  classical
  let K (w : V) (p q : Bool × Bool) : ℝ :=
    edgeMaxCoupling β (J s(treeParent T hT r w, w)) p.1 p.2 q.1 q.2
  have hK1 (w : V) (p : Bool × Bool) : (∑ q : Bool × Bool, K w p q) = 1 := by
    dsimp only [K]; rw [Fintype.sum_prod_type]
    simp_rw [sum_edgeMaxCoupling_snd]; exact spinGlassMatrix_row_sum _ _ _
  let g (p : Bool × Bool) : ℝ := if p.1 ≠ p.2 then 1 else 0
  have heig (w : V) (_ : w ≠ r) (p : Bool × Bool) :
      (∑ q : Bool × Bool, K w p q * g q) =
        edgeInfluence β (J s(treeParent T hT r w, w)) * g p := by
    dsimp only [K, g]; rw [Fintype.sum_prod_type]
    have hpt (b₁ b₂ : Bool) : edgeMaxCoupling β (J s(treeParent T hT r w, w)) p.1 p.2 b₁ b₂ *
        (if b₁ ≠ b₂ then (1 : ℝ) else 0) =
        if b₁ ≠ b₂ then edgeMaxCoupling β (J s(treeParent T hT r w, w)) p.1 p.2 b₁ b₂ else 0 := by
      split_ifs <;> ring
    simp_rw [hpt]; rw [sum_edgeMaxCoupling_ne]; by_cases hp : p.1 = p.2 <;> simp [hp]
  have hmain := sum_treeMarkovWeightOn_eigen (false, false) T hT r (true, false) K hK1 g
    (fun e ↦ edgeInfluence β (J e)) heig
    ⟨Finset.mem_univ r, fun _ _ _ ↦ Finset.mem_univ _⟩ (Finset.mem_univ u)
  have hcfg : cfgOnA (false, false) (Finset.univ : Finset V) = Finset.univ := by ext; simp [cfgOnA]
  have hg0 : g (true, false) = 1 := by simp [g]
  rw [hcfg, hg0, one_mul] at hmain; rw [← hmain]
  have hset : {p : (V → Bool) × (V → Bool) | p.1 u ≠ p.2 u} =
      ⋃ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))).filter (fun q ↦ q.1 u ≠ q.2 u),
        {p} := by ext p; simp
  rw [hset, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun p _ ↦ measurableSet_singleton p)]
  simp_rw [measureReal_def, downCoupling_singleton,
    ENNReal.toReal_ofReal (downCouplingWeight_nonneg _ _ _ _ _ _ _ _ _)]; rw [Finset.sum_filter]
  let equiv : ((V → Bool) × (V → Bool)) ≃ (V → Bool × Bool) :=
    { toFun := fun p x ↦ (p.1 x, p.2 x), invFun := fun ω ↦ (fun x ↦ (ω x).1, fun x ↦ (ω x).2),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv equiv _ _ fun ⟨σ, τ⟩ ↦ ?_
  dsimp only [equiv, Equiv.coe_fn_mk, g, treeMarkovWeightOn, downCouplingWeight, K]
  by_cases h1 : σ u ≠ τ u
  · rw [ite_eq_left h1, ite_eq_left h1, one_mul]; simp only [Prod.mk.injEq]
  · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]

/-- Pushforward of `downCoupling T hT J β r` onto the `h`-sphere `(Λ → Bool) × (Λ → Bool)`. -/
noncomputable def downSphereCoupling {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) :
    Measure ((spinGlassSphereFinset T r h → Bool) × (spinGlassSphereFinset T r h → Bool)) :=
  (downCoupling T hT J β r).map
    (Prod.map (fun (σ : V → Bool) (v : spinGlassSphereFinset T r h) ↦ σ v.1)
      (fun (τ : V → Bool) (v : spinGlassSphereFinset T r h) ↦ τ v.1))

/-- Definitional unfolding of `downSphereCoupling`. -/
theorem downSphereCoupling_def {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) : downSphereCoupling T hT J β r h =
      (downCoupling T hT J β r).map
        (Prod.map (fun (σ : V → Bool) (v : spinGlassSphereFinset T r h) ↦ σ v.1)
          (fun (τ : V → Bool) (v : spinGlassSphereFinset T r h) ↦ τ v.1)) := by rfl

/-- `downSphereCoupling` is a valid coupling of `spinGlassCondSphereLaw ... true` and `false`. -/
theorem isSphereCoupling_downSphereCoupling {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) :
    IsSphereCoupling T J β r h (downSphereCoupling T hT J β r h) := by
  let res : (V → Bool) → (spinGlassSphereFinset T r h → Bool) := fun σ v ↦ σ v.1
  have hm_res : Measurable res := measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.1
  have hm_prod : Measurable (Prod.map res res) := hm_res.prodMap hm_res
  rw [isSphereCoupling_def, downSphereCoupling_def]
  exact ⟨by rw [Measure.map_map measurable_fst hm_prod,
      show Prod.fst ∘ Prod.map res res = res ∘ Prod.fst from rfl,
      ← Measure.map_map hm_res measurable_fst, downCoupling_map_fst, spinGlassCondSphereLaw_def],
    by rw [Measure.map_map measurable_snd hm_prod,
      show Prod.snd ∘ Prod.map res res = res ∘ Prod.snd from rfl,
      ← Measure.map_map hm_res measurable_snd, downCoupling_map_snd, spinGlassCondSphereLaw_def]⟩

/-- Exact disagreement probability on the `h`-sphere under `downSphereCoupling`. -/
theorem downSphereCoupling_real_disagree_eq {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (u : spinGlassSphereFinset T r h) :
    (downSphereCoupling T hT J β r h).real {p | p.1 u ≠ p.2 u} =
      ∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e) := by
  let res : (V → Bool) → (spinGlassSphereFinset T r h → Bool) := fun σ v ↦ σ v.1
  have hm_res : Measurable res := measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.1
  rw [downSphereCoupling_def, measureReal_def,
    Measure.map_apply (hm_res.prodMap hm_res) (Set.toFinite _).measurableSet, ← measureReal_def]
  exact downCoupling_real_disagree_eq T hT J β r u.1

/-- Disagreement bound `\eqref{eq:SecondBound4prop:UpDownDistance}` on `downSphereCoupling`. -/
theorem downSphereCoupling_real_disagree_le {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (u : spinGlassSphereFinset T r h) :
    (downSphereCoupling T hT J β r h).real {p | p.1 u ≠ p.2 u} ≤
      ∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e) :=
  (downSphereCoupling_real_disagree_eq T hT J β r h u).le

/-- **Proposition `prop:UpDownDistance` (`\eqref{eq:prop:UpDownDistance}`)**:
`‖μ_{↓↑}^+ - μ_{↓↑}^-‖_TV ≤ ∑_{v ∈ Λ} ∏_{e ∈ path(r, v)} Γ_e^2` for `h > 0`. -/
theorem downUpTV_le_sum_prod_sq {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) {h : ℕ} (hh : 0 < h) :
    downUpTV T J β r h ≤ ∑ v ∈ spinGlassSphereFinset T r h,
      ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2 := by
  classical
  let Λ := spinGlassSphereFinset T r h
  refine (downUpTV_le_hamming_mul_worstCase T J β r h
    (isSphereCoupling_downSphereCoupling T hT J β r h)).trans ?_
  rw [← Finset.sum_coe_sort Λ (fun v ↦ ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2)]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [downSphereCoupling_real_disagree_eq T hT J β r h u,
    show (∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e) ^ 2) =
      (∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e)) *
        (∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e)) from by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ sq _]
  exact mul_le_mul_of_nonneg_left (ciSup_condVertexLaw_sub_le T hT J β r hh u)
    (Finset.prod_nonneg fun e _ ↦ edgeInfluence_nonneg β (J e))

end DownCoupling

end Papers.arxiv_2302_11657
