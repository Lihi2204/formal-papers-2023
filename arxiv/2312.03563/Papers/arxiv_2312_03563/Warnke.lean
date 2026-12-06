module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Azuma

/-!
# Warnke's Typical Bounded Differences Inequality

This module formalizes Warnke's typical bounded differences concentration inequality in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), corresponding to Theorem 10 in
`main.tex` (Section 3.3, lines 665–674).

## Main declarations

- `hasBoundedDifferences_of_typical`, `memLp_of_typical_bounded_differences`,
  `integrable_of_typical_bounded_differences`: global bounded-differences, `Lᵖ` membership, and
  integrability for observables satisfying typical bounded differences on a product of
  probability spaces.
- `warnke_typical_bounded_differences_fin`: inductive `Fin n` version of Warnke's typical
  bounded differences inequality.
- `warnke_typical_bounded_differences`: Warnke's typical bounded differences inequality over an
  arbitrary finite index type `ι`.
- `warnke_typical_bounded_differences_of_integral_le`,
  `warnke_typical_bounded_differences_lower`: shifted-expectation and lower-tail variants.
- `not_warnke_without_c_le_d`, `not_warnke_without_t_nonneg`: counterexamples showing necessity of
  the hypotheses `c ≤ d` and `0 ≤ t`.
- `exists_nontrivial_warnke_witness`: nontrivial heterogeneous witness on `BoolRealCoord` with
  `c < d`, `0 < Pr(X ∉ Γ) < 1`, and a strictly nontrivial probability bound `< 1`.
-/

public section

namespace Papers.arxiv_2312_03563

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

section TypicalBoundedDifferences

/-- Any observable satisfying typical bounded differences with `c k ≤ d k` globally satisfies
`HasBoundedDifferences f d`. -/
theorem hasBoundedDifferences_of_typical {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Γ : Set (∀ i, α i)} [DecidablePred (· ∈ Γ)] {c d : ι → ℝ}
    (hcd : ∀ i, c i ≤ d i)
    (hdiff : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k) :
    HasBoundedDifferences f d := by
  rw [hasBoundedDifferences_iff]; intro k x x' hxx'
  refine (hdiff k x x' hxx').trans ?_
  split_ifs <;> [exact hcd k; exact le_rfl]

/-- Any measurable observable satisfying typical bounded differences on a finite product of
probability spaces belongs to `Lᵖ(Measure.pi μ)` for every `p : ℝ≥0∞`. -/
theorem memLp_of_typical_bounded_differences {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {Γ : Set (∀ i, α i)} [DecidablePred (· ∈ Γ)]
    {c d : ι → ℝ} (hcd : ∀ i, c i ≤ d i)
    (hdiff : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k)
    (p : ℝ≥0∞) :
    MemLp f p (Measure.pi μ) :=
  (hasBoundedDifferences_of_typical hcd hdiff).memLp μ hf p

/-- Any measurable observable satisfying typical bounded differences on a finite product of
probability spaces is integrable under `Measure.pi μ`. -/
theorem integrable_of_typical_bounded_differences {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {Γ : Set (∀ i, α i)} [DecidablePred (· ∈ Γ)]
    {c d : ι → ℝ} (hcd : ∀ i, c i ≤ d i)
    (hdiff : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k) :
    Integrable f (Measure.pi μ) :=
  (hasBoundedDifferences_of_typical hcd hdiff).integrable μ hf

end TypicalBoundedDifferences

section InductionHelpers

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g ν :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all ν fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

private lemma abs_exp_mul_le {t x C : ℝ} (hx : |x| ≤ C) :
    |Real.exp (t * x)| ≤ Real.exp (|t| * C) := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul t x).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))

private lemma integrable_exp_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (t : ℝ) : Integrable (fun x ↦ Real.exp (t * g x)) ν :=
  integrable_of_abs_le ν (hg.const_mul t).exp fun x ↦ abs_exp_mul_le (hC x)

private lemma abs_integral_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {g : Ω → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂ν| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C)
    (ae_of_all ν fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)).trans_eq ?_
  rw [probReal_univ, mul_one]

private lemma piFinSuccAbove_zero_symm_same {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv α 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j))
    (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv α 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private lemma measureReal_eq_integral_indicator_one {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) :
    ν.real E = ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]

private lemma measureReal_prod_eq_integral {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {E : Set (Ω₁ × Ω₂)} (hE : MeasurableSet E) :
    (ν₁.prod ν₂).real E = ∫ a, ν₂.real {w | (a, w) ∈ E} ∂ν₁ := by
  have hint : Integrable (fun p : Ω₁ × Ω₂ ↦ E.indicator (fun _ ↦ (1 : ℝ)) p) (ν₁.prod ν₂) :=
    integrable_of_abs_le (ν₁.prod ν₂) (measurable_const.indicator hE) (C := 1) fun p ↦ by
      by_cases hp : p ∈ E <;> simp [hp]
  rw [measureReal_eq_integral_indicator_one (ν₁.prod ν₂) hE, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all ν₁ fun a ↦ ?_)
  dsimp only
  have hEa : MeasurableSet {w : Ω₂ | (a, w) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [measureReal_eq_integral_indicator_one ν₂ hEa]; rfl

private lemma measurable_integral_section {P Ω : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] {g : P × Ω → ℝ} (hg : Measurable g) :
    Measurable (fun p : P ↦ ∫ x : Ω, g (p, x) ∂ν) := by
  have hswap : StronglyMeasurable (Function.uncurry fun (x : Ω) (p : P) ↦ g (p, x)) :=
    (hg.comp measurable_swap).stronglyMeasurable
  exact hswap.integral_prod_left.measurable

private lemma measurable_measureReal_section {P Ω : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {E : Set (P × Ω)} (hE : MeasurableSet E) :
    Measurable (fun p : P ↦ ν.real {x : Ω | (p, x) ∈ E}) := by
  have heq : (fun p : P ↦ ν.real {x : Ω | (p, x) ∈ E}) =
      fun p : P ↦ ∫ x : Ω, E.indicator (fun _ ↦ (1 : ℝ)) (p, x) ∂ν := by
    funext p
    have hEp : MeasurableSet {x : Ω | (p, x) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [measureReal_eq_integral_indicator_one ν hEp]; rfl
  rw [heq]; exact measurable_integral_section ν (measurable_const.indicator hE)

private lemma integrable_measureReal_section {P Ω : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    (ν₁ : Measure P) [IsFiniteMeasure ν₁] (ν₂ : Measure Ω) [IsProbabilityMeasure ν₂]
    {E : Set (P × Ω)} (hE : MeasurableSet E) :
    Integrable (fun p : P ↦ ν₂.real {x : Ω | (p, x) ∈ E}) ν₁ :=
  integrable_of_abs_le ν₁ (measurable_measureReal_section ν₂ hE) (C := 1) fun _ ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma exists_warnke_stopped_param.{u} :
    ∀ (n : ℕ) {P : Type u} (_ : MeasurableSpace P) {α : Fin n → Type u}
      (_ : ∀ i, MeasurableSpace (α i)) (μ : ∀ i, Measure (α i))
      (_ : ∀ i, IsProbabilityMeasure (μ i)) {f : P × (∀ i, α i) → ℝ} (_ : Measurable f)
      {Γ : Set (P × (∀ i, α i))} (_ : MeasurableSet Γ) {c d γ : Fin n → ℝ}
      (_ : ∀ i, 0 ≤ c i) (_ : ∀ i, c i ≤ d i) (_ : ∀ i, 0 < γ i)
      (_ : ∀ (p : P) (k : Fin n) (x x' : ∀ j, α j),
        (∀ j, j ≠ k → x j = x' j) → (p, x) ∈ Γ → |f (p, x) - f (p, x')| ≤ c k)
      (_ : ∀ (p : P) (k : Fin n) (x x' : ∀ j, α j),
        (∀ j, j ≠ k → x j = x' j) → (p, x) ∉ Γ → |f (p, x) - f (p, x')| ≤ d k),
      ∃ (B : Set (P × (∀ i, α i))) (S : P × (∀ i, α i) → ℝ),
        MeasurableSet B ∧ Measurable S ∧
        (∀ p, (Measure.pi μ).real {x | (p, x) ∈ B} ≤
          (Measure.pi μ).real {x | (p, x) ∉ Γ} * ∑ i, (γ i)⁻¹) ∧
        (∀ p x, (p, x) ∉ B → S (p, x) = f (p, x) - ∫ y, f (p, y) ∂Measure.pi μ) ∧
        (∀ p x, |S (p, x)| ≤ ∑ i, (c i + γ i * (d i - c i))) ∧
        (∀ p (t_mgf : ℝ),
          ∫ x, Real.exp (t_mgf * S (p, x)) ∂Measure.pi μ ≤
            Real.exp (t_mgf ^ 2 / 2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2))
  | 0, P, _, α, _, μ, _, f, _, Γ, _, c, d, γ, _, _, _, _, _ => by
      refine ⟨∅, fun _ ↦ 0, MeasurableSet.empty, measurable_const, fun _ ↦ by simp,
        fun p x _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      have hconst : (fun y : ∀ i : Fin 0, α i ↦ f (p, y)) = fun _ ↦ f (p, x) :=
        funext fun y ↦ congrArg (fun z ↦ f (p, z)) (Subsingleton.elim y x)
      rw [hconst]; simp
  | n + 1, P, mP, α, mα, μ, hμ, f, hf, Γ, hΓ, c, d, γ, hc, hcd, hγ, hdiff_in, hdiff_out => by
      classical
      have hne_pi : Nonempty (∀ i, α i) :=
        ⟨fun i ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ i))⟩
      let e := MeasurableEquiv.piFinSuccAbove α 0
      let μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
      let π' : Measure (∀ j : Fin n, α (Fin.succAbove 0 j)) := Measure.pi μ'
      let φ : (P × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j)) ≃ᵐ
          P × (∀ i : Fin (n + 1), α i) :=
        { toFun := fun z ↦ (z.1.1, e.symm (z.1.2, z.2))
          invFun := fun z ↦ ((z.1, (e z.2).1), (e z.2).2)
          left_inv := fun ((_, _), _) ↦ by simp only [e.apply_symm_apply]
          right_inv := fun (_, _) ↦ by simp only [e.symm_apply_apply]
          measurable_toFun := (measurable_fst.comp measurable_fst).prodMk
            (e.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          measurable_invFun :=
            (measurable_fst.prodMk (measurable_fst.comp (e.measurable.comp measurable_snd))).prodMk
              (measurable_snd.comp (e.measurable.comp measurable_snd)) }
      let f' : (P × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := f ∘ φ
      let Γ' : Set ((P × α 0) × (∀ j : Fin n, α (Fin.succAbove 0 j))) := φ ⁻¹' Γ
      let c' : Fin n → ℝ := fun j ↦ c (Fin.succAbove 0 j)
      let d' : Fin n → ℝ := fun j ↦ d (Fin.succAbove 0 j)
      let γ' : Fin n → ℝ := fun j ↦ γ (Fin.succAbove 0 j)
      have hφ_symm (p : P) (x : ∀ i : Fin (n + 1), α i) :
          φ.symm (p, x) = ((p, (e x).1), (e x).2) := rfl
      have hagree (a : α 0) (k : Fin n) {w w' : ∀ j : Fin n, α (Fin.succAbove 0 j)}
          (hww' : ∀ j, j ≠ k → w j = w' j) (m : Fin (n + 1)) (hm : m ≠ Fin.succAbove 0 k) :
          e.symm (a, w) m = e.symm (a, w') m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [piFinSuccAbove_zero_symm_same, piFinSuccAbove_zero_symm_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm0
          rw [piFinSuccAbove_zero_symm_succAbove, piFinSuccAbove_zero_symm_succAbove,
            hww' j fun h ↦ hm (congrArg (Fin.succAbove 0) h)]
      obtain ⟨B', S', hB'_meas, hS'_meas, hB'_prob, hS'_eq, hS'_bd, hS'_mgf⟩ :=
        exists_warnke_stopped_param n (P := P × α 0) inferInstance
          (fun j ↦ mα (Fin.succAbove 0 j)) μ' (fun j ↦ hμ (Fin.succAbove 0 j))
          (hf.comp φ.measurable) (hΓ.preimage φ.measurable) (c := c') (d := d') (γ := γ')
          (fun j ↦ hc _) (fun j ↦ hcd _) (fun j ↦ hγ _)
          (fun ⟨p, a⟩ k _ _ hww' hmem ↦ hdiff_in p (Fin.succAbove 0 k) _ _ (hagree a k hww') hmem)
          (fun ⟨p, a⟩ k _ _ hww' hmem ↦ hdiff_out p (Fin.succAbove 0 k) _ _ (hagree a k hww') hmem)
      let q₀ : P → ℝ := fun p ↦ (Measure.pi μ).real {x | (p, x) ∉ Γ}
      let M₀ : P → ℝ := fun p ↦ ∫ x, f (p, x) ∂Measure.pi μ
      let M₁ : P × α 0 → ℝ := fun pa ↦ ∫ w, f' (pa, w) ∂π'
      have hq₀_meas : Measurable q₀ := measurable_measureReal_section (Measure.pi μ) hΓ.compl
      have hM₁_meas : Measurable M₁ := measurable_integral_section π' (hf.comp φ.measurable)
      let B : Set (P × (∀ i, α i)) := {z | γ 0 < q₀ z.1 ∨ φ.symm z ∈ B'}
      let S : P × (∀ i, α i) → ℝ :=
        fun z ↦ if γ 0 < q₀ z.1 then 0 else S' (φ.symm z) + (M₁ (z.1, (e z.2).1) - M₀ z.1)
      have hB_meas : MeasurableSet B :=
        ((hq₀_meas.comp measurable_fst) measurableSet_Ioi).union
          (hB'_meas.preimage φ.symm.measurable)
      have hS_meas : Measurable S :=
        Measurable.ite ((hq₀_meas.comp measurable_fst) measurableSet_Ioi) measurable_const
          ((hS'_meas.comp φ.symm.measurable).add
            ((hM₁_meas.comp (measurable_fst.prodMk (measurable_fst.comp
              (e.measurable.comp measurable_snd)))).sub
                ((measurable_integral_section (Measure.pi μ) hf).comp measurable_fst)))
      have he_nonneg (i : Fin (n + 1)) : 0 ≤ c i + γ i * (d i - c i) :=
        add_nonneg (hc i) (mul_nonneg (hγ i).le (sub_nonneg.mpr (hcd i)))
      have hS_eval {p : P} (hq : ¬ γ 0 < q₀ p) (x : ∀ i, α i) :
          S (p, x) = S' ((p, (e x).1), (e x).2) + (M₁ (p, (e x).1) - M₀ p) := by
        dsimp only [S]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, hφ_symm]
      have hMf (p : P) : ∃ Mf : ℝ, ∀ x : ∀ i, α i, |f (p, x)| ≤ Mf := by
        have hf_bd : HasBoundedDifferences (fun x : ∀ i, α i ↦ f (p, x)) d := by
          rw [hasBoundedDifferences_iff]; intro k x x' hxx'
          by_cases hx : (p, x) ∈ Γ <;>
            [exact (hdiff_in p k x x' hxx' hx).trans (hcd k); exact hdiff_out p k x x' hxx' hx]
        let x₀ : ∀ i, α i := Classical.choice hne_pi
        exact ⟨(∑ i, d i) + |f (p, x₀)|, fun x ↦ hf_bd.abs_le_sum_add_abs x₀ x⟩
      have hf'_prod (p : P) : Measurable (fun aw : α 0 × _ ↦ f' ((p, aw.1), aw.2)) :=
        (hf.comp φ.measurable).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have mp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod π') :=
        measurePreserving_piFinSuccAbove μ 0
      have hΓ'_set (p : P) : MeasurableSet {aw : α 0 × _ | ((p, aw.1), aw.2) ∉ Γ'} :=
        (hΓ.preimage φ.measurable).compl.preimage
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hΓ_eq (p : P) : {x : ∀ i, α i | (p, x) ∉ Γ} =
          e ⁻¹' {aw : α 0 × _ | ((p, aw.1), aw.2) ∉ Γ'} := by
        ext x; change (p, x) ∉ Γ ↔ (p, e.symm (e x)) ∉ Γ; rw [e.symm_apply_apply]
      have hM_avg (p : P) : M₀ p = ∫ a', M₁ (p, a') ∂μ 0 := by
        obtain ⟨Mf, hMf_p⟩ := hMf p
        dsimp only [M₀]
        rw [TauCeti.integral_pi_succ μ (fun x ↦ f (p, x))]
        change ∫ aw : α 0 × _, f' ((p, aw.1), aw.2) ∂((μ 0).prod π') = _
        rw [integral_prod _ (integrable_of_abs_le ((μ 0).prod π') (hf'_prod p)
          fun aw ↦ hMf_p (e.symm aw))]
      have hM_diff {p : P} (hq : q₀ p ≤ γ 0) (a : α 0) :
          |M₁ (p, a) - M₀ p| ≤ c 0 + γ 0 * (d 0 - c 0) := by
        obtain ⟨Mf, hMf_p⟩ := hMf p
        have hsec_int (a' : α 0) : Integrable (fun w ↦ f' ((p, a'), w)) π' :=
          integrable_of_abs_le π' ((hf'_prod p).comp (measurable_const.prodMk measurable_id))
            fun w ↦ hMf_p (e.symm (a', w))
        have hM₁_p_int : Integrable (fun a' : α 0 ↦ M₁ (p, a')) (μ 0) :=
          integrable_of_abs_le (μ 0) (hM₁_meas.comp (measurable_const.prodMk measurable_id))
            fun a' ↦ abs_integral_le_of_abs_le π' fun w ↦ hMf_p (e.symm (a', w))
        have hdiff_prod_int : Integrable
            (fun aw : α 0 × _ ↦ f' ((p, a), aw.2) - f' ((p, aw.1), aw.2)) ((μ 0).prod π') :=
          integrable_of_abs_le ((μ 0).prod π')
            (((hf'_prod p).comp (measurable_const.prodMk measurable_snd)).sub (hf'_prod p))
            (C := Mf + Mf) fun aw ↦ (abs_sub _ _).trans (add_le_add (hMf_p _) (hMf_p _))
        have hsub_eq : M₁ (p, a) - M₀ p =
            ∫ aw : α 0 × _, (f' ((p, a), aw.2) - f' ((p, aw.1), aw.2)) ∂((μ 0).prod π') := by
          have hc_int : (∫ _ : α 0, M₁ (p, a) ∂μ 0) = M₁ (p, a) := by simp
          rw [hM_avg p, ← hc_int, ← integral_sub (integrable_const _) hM₁_p_int,
            show (fun a' : α 0 ↦ M₁ (p, a) - M₁ (p, a')) =
              fun a' ↦ ∫ w, (f' ((p, a), w) - f' ((p, a'), w)) ∂π' from
              funext fun a' ↦ (integral_sub (hsec_int a) (hsec_int a')).symm,
            ← integral_prod _ hdiff_prod_int]
        have hpt (aw : α 0 × _) : |f' ((p, a), aw.2) - f' ((p, aw.1), aw.2)| ≤
            c 0 + (d 0 - c 0) * ({z : α 0 × _ | ((p, z.1), z.2) ∉ Γ'}).indicator
              (fun _ ↦ (1 : ℝ)) aw := by
          rcases aw with ⟨a', w⟩
          have hagree0 : ∀ j : Fin (n + 1), j ≠ 0 → e.symm (a', w) j = e.symm (a, w) j := by
            intro j hj; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            rw [piFinSuccAbove_zero_symm_succAbove, piFinSuccAbove_zero_symm_succAbove]
          change |f (p, e.symm (a, w)) - f (p, e.symm (a', w))| ≤ _
          by_cases hmem : ((p, a'), w) ∈ Γ'
          · have h0 := hdiff_in p 0 (e.symm (a', w)) (e.symm (a, w)) hagree0 hmem
            rw [abs_sub_comm] at h0
            rw [Set.indicator_of_notMem (show (a', w) ∉ {z : α 0 × _ | ((p, z.1), z.2) ∉ Γ'} from
              fun (h : ((p, a'), w) ∉ Γ') ↦ h hmem), mul_zero, add_zero]; exact h0
          · have h0 := hdiff_out p 0 (e.symm (a', w)) (e.symm (a, w)) hagree0 hmem
            rw [abs_sub_comm] at h0
            rw [Set.indicator_of_mem (show (a', w) ∈ {z : α 0 × _ | ((p, z.1), z.2) ∉ Γ'} from
              hmem), mul_one, add_sub_cancel]; exact h0
        calc |M₁ (p, a) - M₀ p|
          _ = ‖∫ aw : α 0 × _, (f' ((p, a), aw.2) - f' ((p, aw.1), aw.2)) ∂((μ 0).prod π')‖ := by
              rw [hsub_eq, Real.norm_eq_abs]
          _ ≤ ∫ aw : α 0 × _, |f' ((p, a), aw.2) - f' ((p, aw.1), aw.2)| ∂((μ 0).prod π') :=
              (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
          _ ≤ ∫ aw : α 0 × _, (c 0 + (d 0 - c 0) * ({z : α 0 × _ | ((p, z.1), z.2) ∉ Γ'}).indicator
                (fun _ ↦ (1 : ℝ)) aw) ∂((μ 0).prod π') :=
              integral_mono hdiff_prod_int.norm ((integrable_const (c 0)).add
                (((integrable_const (1 : ℝ)).indicator (hΓ'_set p)).const_mul (d 0 - c 0))) hpt
          _ = c 0 + (d 0 - c 0) * ((μ 0).prod π').real {z | ((p, z.1), z.2) ∉ Γ'} := by
              rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator
                (hΓ'_set p)).const_mul _), integral_const, probReal_univ, one_smul,
                integral_const_mul, measureReal_eq_integral_indicator_one _ (hΓ'_set p)]
          _ = c 0 + (d 0 - c 0) * q₀ p := by
              rw [← mp.measureReal_preimage (hΓ'_set p).nullMeasurableSet, ← hΓ_eq]
          _ ≤ c 0 + (d 0 - c 0) * γ 0 := by gcongr; exact sub_nonneg.mpr (hcd 0)
          _ = c 0 + γ 0 * (d 0 - c 0) := by ring
      have hS_bd_all (p : P) (x : ∀ i, α i) : |S (p, x)| ≤ ∑ i, (c i + γ i * (d i - c i)) := by
        by_cases hq : γ 0 < q₀ p
        · have hS0 : S (p, x) = 0 := by simp [S, hq]
          rw [hS0, abs_zero]; exact Finset.sum_nonneg fun i _ ↦ he_nonneg i
        · rw [hS_eval hq x]
          calc |S' ((p, (e x).1), (e x).2) + (M₁ (p, (e x).1) - M₀ p)|
            _ ≤ |S' ((p, (e x).1), (e x).2)| + |M₁ (p, (e x).1) - M₀ p| := abs_add_le _ _
            _ ≤ (∑ j : Fin n, (c' j + γ' j * (d' j - c' j))) + (c 0 + γ 0 * (d 0 - c 0)) :=
                add_le_add (hS'_bd _ _) (hM_diff (not_lt.mp hq) (e x).1)
            _ = ∑ i : Fin (n + 1), (c i + γ i * (d i - c i)) := by
                rw [Fin.sum_univ_succAbove (fun i ↦ c i + γ i * (d i - c i)) 0, add_comm]
      refine ⟨B, S, hB_meas, hS_meas, ?_, ?_, hS_bd_all, ?_⟩
      · intro p
        by_cases hq : γ 0 < q₀ p
        · rw [show {x : ∀ i, α i | (p, x) ∈ B} = Set.univ from by ext x; simp [B, hq],
            probReal_univ]
          have h1 : 1 < q₀ p * (γ 0)⁻¹ := by rw [← div_eq_mul_inv, one_lt_div (hγ 0)]; exact hq
          have hsum_ge : (γ 0)⁻¹ ≤ ∑ i, (γ i)⁻¹ := by
            rw [Fin.sum_univ_succAbove (fun i ↦ (γ i)⁻¹) 0]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hγ _).le)
          exact h1.le.trans (mul_le_mul_of_nonneg_left hsum_ge measureReal_nonneg)
        · have hB_eq : {x : ∀ i, α i | (p, x) ∈ B} =
              e ⁻¹' {aw : α 0 × _ | ((p, aw.1), aw.2) ∈ B'} := by
            ext x; change (γ 0 < q₀ p ∨ φ.symm (p, x) ∈ B') ↔ ((p, (e x).1), (e x).2) ∈ B'
            rw [hφ_symm]; simp [hq]
          have hB'_set : MeasurableSet {aw : α 0 × _ | ((p, aw.1), aw.2) ∈ B'} :=
            hB'_meas.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
          let S_tail : ℝ := ∑ j : Fin n, (γ' j)⁻¹
          calc (Measure.pi μ).real {x | (p, x) ∈ B}
            _ = ((μ 0).prod π').real {aw : α 0 × _ | ((p, aw.1), aw.2) ∈ B'} := by
                rw [hB_eq, mp.measureReal_preimage hB'_set.nullMeasurableSet]
            _ = ∫ a, π'.real {w | ((p, a), w) ∈ B'} ∂μ 0 :=
                measureReal_prod_eq_integral (μ 0) π' hB'_set
            _ ≤ ∫ a, π'.real {w | ((p, a), w) ∉ Γ'} * S_tail ∂μ 0 :=
                integral_mono (integrable_measureReal_section (μ 0) π' hB'_set)
                  ((integrable_measureReal_section (μ 0) π' (hΓ'_set p)).mul_const S_tail)
                  fun a ↦ hB'_prob (p, a)
            _ = ((μ 0).prod π').real {aw : α 0 × _ | ((p, aw.1), aw.2) ∉ Γ'} * S_tail := by
                rw [integral_mul_const, measureReal_prod_eq_integral (μ 0) π' (hΓ'_set p)]; rfl
            _ = (Measure.pi μ).real {x | (p, x) ∉ Γ} * S_tail := by
                rw [hΓ_eq, mp.measureReal_preimage (hΓ'_set p).nullMeasurableSet]
            _ ≤ (Measure.pi μ).real {x | (p, x) ∉ Γ} * ∑ i, (γ i)⁻¹ := by
                refine mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
                  (inv_nonneg.mpr (hγ 0).le)).trans_eq ?_) measureReal_nonneg
                rw [Fin.sum_univ_succAbove (fun i ↦ (γ i)⁻¹) 0]
      · intro p x hx
        have hq : ¬ γ 0 < q₀ p := fun h ↦ hx (Or.inl h)
        have hx' : ((p, (e x).1), (e x).2) ∉ B' := fun h ↦ hx (Or.inr h)
        rw [hS_eval hq x, hS'_eq (p, (e x).1) (e x).2 hx']
        change (f (p, e.symm (e x)) - M₁ (p, (e x).1)) + (M₁ (p, (e x).1) - M₀ p) =
          f (p, x) - M₀ p
        rw [e.symm_apply_apply]; ring
      · intro p t_mgf
        by_cases hq : γ 0 < q₀ p
        · have hS0 : (fun x : ∀ i, α i ↦ Real.exp (t_mgf * S (p, x))) = fun _ ↦ 1 :=
            funext fun x ↦ by simp [S, hq]
          rw [hS0, integral_const, probReal_univ, one_smul, Real.one_le_exp_iff]
          exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
            (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        · let e₀ : ℝ := c 0 + γ 0 * (d 0 - c 0)
          let V' : ℝ := ∑ j : Fin n, (c' j + γ' j * (d' j - c' j)) ^ 2
          have hL_int : Integrable (fun a : α 0 ↦
              ∫ w, Real.exp (t_mgf * S (p, e.symm (a, w))) ∂π') (μ 0) :=
            integrable_of_abs_le (μ 0) (measurable_integral_section π'
              (((hS_meas.comp (measurable_const.prodMk e.symm.measurable)).const_mul t_mgf).exp))
              (C := Real.exp (|t_mgf| * ∑ i : Fin (n + 1), (c i + γ i * (d i - c i)))) fun a ↦
                abs_integral_le_of_abs_le π' fun w ↦ abs_exp_mul_le (hS_bd_all p _)
          let g : α 0 → ℝ := fun a ↦ M₁ (p, a)
          have hg_meas : Measurable g := hM₁_meas.comp (measurable_const.prodMk measurable_id)
          have hg_bd : ∀ a : α 0, |g a - M₀ p| ≤ e₀ := hM_diff (not_lt.mp hq)
          have hg_osc (a a' : α 0) : |g a - g a'| ≤ 2 * e₀ :=
            (abs_sub_le _ (M₀ p) _).trans
              (by rw [abs_sub_comm (M₀ p)]; linarith [hg_bd a, hg_bd a'])
          have hpoint (a : α 0) : (∫ w, Real.exp (t_mgf * S (p, e.symm (a, w))) ∂π') ≤
              Real.exp (t_mgf * (g a - M₀ p)) * Real.exp (t_mgf ^ 2 / 2 * V') := by
            have hin (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
                Real.exp (t_mgf * S (p, e.symm (a, w))) =
                  Real.exp (t_mgf * (g a - M₀ p)) * Real.exp (t_mgf * S' ((p, a), w)) := by
              rw [hS_eval hq (e.symm (a, w))]; simp only [e, MeasurableEquiv.apply_symm_apply]
              rw [← Real.exp_add]; congr 1; ring
            simp_rw [hin]; rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hS'_mgf (p, a) t_mgf) (Real.exp_pos _).le
          calc ∫ x, Real.exp (t_mgf * S (p, x)) ∂Measure.pi μ
            _ = ∫ a, ∫ w, Real.exp (t_mgf * S (p, e.symm (a, w))) ∂π' ∂μ 0 := by
                rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t_mgf * S (p, x)))]
                change ∫ aw : α 0 × _, Real.exp (t_mgf * S (p, e.symm aw)) ∂((μ 0).prod π') = _
                rw [integral_prod _ (integrable_exp_mul_of_abs_le ((μ 0).prod π')
                  (g := fun aw ↦ S (p, e.symm aw))
                  (hS_meas.comp (measurable_const.prodMk e.symm.measurable))
                  (fun aw ↦ hS_bd_all p (e.symm aw)) t_mgf)]
            _ ≤ ∫ a, Real.exp (t_mgf * (g a - M₀ p)) * Real.exp (t_mgf ^ 2 / 2 * V') ∂μ 0 :=
                integral_mono hL_int ((integrable_exp_mul_of_abs_le (μ 0)
                  (hg_meas.sub_const (M₀ p)) hg_bd t_mgf).mul_const _) hpoint
            _ = (∫ a, Real.exp (t_mgf * (g a - M₀ p)) ∂μ 0) * Real.exp (t_mgf ^ 2 / 2 * V') :=
                integral_mul_const _ _
            _ ≤ Real.exp (t_mgf ^ 2 / 2 * e₀ ^ 2) * Real.exp (t_mgf ^ 2 / 2 * V') := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                rw [hM_avg p]
                exact ((μ 0).integral_exp_mul_sub_integral_le_of_abs_sub_le
                  hg_meas.aemeasurable hg_osc t_mgf).trans_eq (by congr 1; ring)
            _ = Real.exp (t_mgf ^ 2 / 2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2) := by
                rw [← Real.exp_add]; congr 1
                rw [Fin.sum_univ_succAbove (fun i ↦ (c i + γ i * (d i - c i)) ^ 2) 0]
                dsimp only [e₀, V', c', d', γ']; ring

end InductionHelpers

section MainTheorems

/-- **Warnke's typical bounded differences inequality** on `Fin n`-indexed heterogeneous products
of probability spaces. -/
theorem warnke_typical_bounded_differences_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) [DecidablePred (· ∈ Γ)]
    {c d γ : Fin n → ℝ} (hcd : ∀ i, c i ≤ d i) (hγ : ∀ i, 0 < γ i)
    (hdiff : ∀ (k : Fin n) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ≤
      Real.exp (-(t ^ 2) / (2 * ∑ k : Fin n, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : Fin n, (γ k)⁻¹ := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · by_cases hγ1 : ∃ k : Fin n, γ k ≤ 1
    · obtain ⟨k, hk⟩ := hγ1
      have hsum : 1 ≤ ∑ j : Fin n, (γ j)⁻¹ := ((one_le_inv₀ (hγ k)).mpr hk).trans
        (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hγ j).le) (Finset.mem_univ k))
      calc (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x}
        _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        _ = (Measure.pi μ).real (∅ : Set (∀ i, α i))ᶜ * 1 := by simp
        _ ≤ (Measure.pi μ).real (∅ : Set (∀ i, α i))ᶜ * ∑ j : Fin n, (γ j)⁻¹ := by gcongr
        _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le
    · push Not at hγ1
      have hbd_e : HasBoundedDifferences f (fun k ↦ c k + γ k * (d k - c k)) :=
        (hasBoundedDifferences_of_typical hcd hdiff).mono fun k ↦ by
          linarith [mul_nonneg (sub_pos.mpr (hγ1 k)).le (sub_nonneg.mpr (hcd k))]
      have hset : {x : ∀ i, α i | ∫ y, f y ∂Measure.pi μ + t ≤ f x} =
          {x : ∀ i, α i | t ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
        ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hset]
      refine (hbd_e.measureReal_sub_integral_ge_le μ hf ht).trans ?_
      have hexp : Real.exp (-2 * t ^ 2 / ∑ k, (c k + γ k * (d k - c k)) ^ 2) ≤
          Real.exp (-(t ^ 2) / (2 * ∑ k, (c k + γ k * (d k - c k)) ^ 2)) := by
        rw [Real.exp_le_exp]
        set S : ℝ := ∑ k, (c k + γ k * (d k - c k)) ^ 2
        have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        rcases hS.eq_or_lt with hS0 | hSpos
        · simp [← hS0]
        · rw [div_le_div_iff₀ hSpos (by positivity)]; nlinarith [sq_nonneg t]
      exact hexp.trans (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg
        (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hγ k).le)))
  · have hc : ∀ k, 0 ≤ c k := fun k ↦ by simpa [hx₀] using hdiff k x₀ x₀ fun _ _ ↦ rfl
    obtain ⟨B, S, _, hS_meas, hB_prob, hS_eq, hS_bd, hS_mgf⟩ :=
      exists_warnke_stopped_param n (P := PUnit) inferInstance inferInstance μ inferInstance
        (hf.comp measurable_snd) (hΓ.preimage measurable_snd) hc hcd hγ
        (fun _ k x x' hxx' hx ↦ by
          have h := hdiff k x x' hxx'
          rwa [ite_eq_left_iff.mpr fun hnx ↦ absurd (show x ∈ Γ from hx) hnx] at h)
        (fun _ k x x' hxx' hx ↦ by
          have h := hdiff k x x' hxx'
          rwa [ite_eq_right_iff.mpr fun hx' ↦ absurd hx' (show x ∉ Γ from hx)] at h)
    let B₀ : Set (∀ i, α i) := {x | (PUnit.unit, x) ∈ B}
    let S₀ : (∀ i, α i) → ℝ := fun x ↦ S (PUnit.unit, x)
    let V : ℝ := ∑ k, (c k + γ k * (d k - c k)) ^ 2
    have hV : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hsub : HasSubgaussianMGF S₀ V.toNNReal (Measure.pi μ) :=
      ⟨fun t_mgf ↦ integrable_exp_mul_of_abs_le (Measure.pi μ)
          (hS_meas.comp (measurable_const.prodMk measurable_id)) (hS_bd PUnit.unit) t_mgf,
        fun t_mgf ↦ by
          rw [mgf, Real.coe_toNNReal V hV]
          exact (hS_mgf PUnit.unit t_mgf).trans_eq (by congr 1; ring)⟩
    have htail : (Measure.pi μ).real {x | t ≤ S₀ x} ≤ Real.exp (-(t ^ 2) / (2 * V)) := by
      have h := hsub.measure_ge_le ht; rw [Real.coe_toNNReal V hV] at h; simpa [neg_div] using h
    have hincl : {x : ∀ i, α i | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ⊆ {x | t ≤ S₀ x} ∪ B₀ := by
      intro x hx
      by_cases hxB : x ∈ B₀
      · exact Or.inr hxB
      · left; have heq := hS_eq PUnit.unit x hxB
        change S₀ x = f x - ∫ y, f y ∂Measure.pi μ at heq
        rw [Set.mem_ofPred_eq] at hx ⊢; linarith
    calc (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x}
      _ ≤ (Measure.pi μ).real ({x | t ≤ S₀ x} ∪ B₀) := measureReal_mono hincl
      _ ≤ (Measure.pi μ).real {x | t ≤ S₀ x} + (Measure.pi μ).real B₀ := measureReal_union_le _ _
      _ ≤ Real.exp (-(t ^ 2) / (2 * V)) + (Measure.pi μ).real Γᶜ * ∑ k, (γ k)⁻¹ :=
          add_le_add htail (hB_prob PUnit.unit)

/-- **Warnke's typical bounded differences inequality** for a measurable observable on a finite
heterogeneous product of probability spaces (`main.tex` Theorem 10, lines 665–674). -/
theorem warnke_typical_bounded_differences {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) [DecidablePred (· ∈ Γ)]
    {c d γ : ι → ℝ} (hcd : ∀ i, c i ≤ d i) (hγ : ∀ i, 0 < γ i)
    (hdiff : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ≤
      Real.exp (-(t ^ 2) / (2 * ∑ k : ι, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : ι, (γ k)⁻¹ := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have mp : MeasurePreserving φ (Measure.pi fun k ↦ μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hdiff' : ∀ (k : Fin (Fintype.card ι)) (w w' : ∀ j, α (e j)),
      (∀ j, j ≠ k → w j = w' j) →
      |f (φ w) - f (φ w')| ≤ if w ∈ φ ⁻¹' Γ then c (e k) else d (e k) := by
    intro k w w' hww'
    have h0 := hdiff (e k) (φ w) (φ w') fun i hi ↦ by
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa [φ, MeasurableEquiv.piCongrLeft_apply_apply] using hww' j fun h ↦ hi (congrArg e h)
    by_cases hw : φ w ∈ Γ
    · have hw' : w ∈ φ ⁻¹' Γ := hw; simpa [hw, hw'] using h0
    · have hw' : w ∉ φ ⁻¹' Γ := hw; simpa [hw, hw'] using h0
  have key := warnke_typical_bounded_differences_fin (fun k ↦ μ (e k))
    (hf.comp φ.measurable) (hΓ.preimage φ.measurable)
    (fun k ↦ hcd (e k)) (fun k ↦ hγ (e k)) hdiff' ht
  have hS_pre : φ ⁻¹' {x : ∀ i, α i | ∫ y, f y ∂Measure.pi μ + t ≤ f x} =
      {w : ∀ k, α (e k) | ∫ w', f (φ w') ∂Measure.pi (fun k ↦ μ (e k)) + t ≤ f (φ w)} := by
    ext w; simp [(mp.integral_comp' f).symm]
  rw [← mp.measureReal_preimage (measurableSet_le measurable_const hf).nullMeasurableSet, hS_pre,
    ← mp.measureReal_preimage hΓ.compl.nullMeasurableSet]
  change (Measure.pi fun k ↦ μ (e k)).real _ ≤ _
  rw [e.sum_comp (fun i ↦ (c i + γ i * (d i - c i)) ^ 2), e.sum_comp (fun i ↦ (γ i)⁻¹)] at key
  exact key

/-- Shifted-expectation variant of Warnke's typical bounded differences inequality: if
`∫ y, f y ∂Measure.pi μ ≤ m`, then `Pr(f ≥ m + t)` obeys the same upper bound. -/
theorem warnke_typical_bounded_differences_of_integral_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) [DecidablePred (· ∈ Γ)]
    {c d γ : ι → ℝ} (hcd : ∀ i, c i ≤ d i) (hγ : ∀ i, 0 < γ i)
    (hdiff : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k)
    {m t : ℝ} (hm : ∫ y, f y ∂Measure.pi μ ≤ m) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | m + t ≤ f x} ≤
      Real.exp (-(t ^ 2) / (2 * ∑ k : ι, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : ι, (γ k)⁻¹ := by
  have hsub : {x : ∀ i, α i | m + t ≤ f x} ⊆
      {x : ∀ i, α i | ∫ y, f y ∂Measure.pi μ + t ≤ f x} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢; linarith
  exact (measureReal_mono hsub).trans (warnke_typical_bounded_differences μ hf hΓ hcd hγ hdiff ht)

/-- Lower-tail counterpart of Warnke's typical bounded differences inequality, obtained by
applying `warnke_typical_bounded_differences` to `-f`. -/
theorem warnke_typical_bounded_differences_lower {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {Γ : Set (∀ i, α i)} (hΓ : MeasurableSet Γ) [DecidablePred (· ∈ Γ)]
    {c d γ : ι → ℝ} (hcd : ∀ i, c i ≤ d i) (hγ : ∀ i, 0 < γ i)
    (hdiff : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ ∫ y, f y ∂Measure.pi μ - t} ≤
      Real.exp (-(t ^ 2) / (2 * ∑ k : ι, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : ι, (γ k)⁻¹ := by
  have hdiff_neg : ∀ (k : ι) (x x' : ∀ j, α j), (∀ j, j ≠ k → x j = x' j) →
      |(-f) x - (-f) x'| ≤ if x ∈ Γ then c k else d k := fun k x x' hxx' ↦ by
    simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hdiff k x x' hxx'
  have hset : {x : ∀ i, α i | f x ≤ ∫ y, f y ∂Measure.pi μ - t} =
      {x : ∀ i, α i | ∫ y, (-f) y ∂Measure.pi μ + t ≤ (-f) x} := by
    ext x; simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact warnke_typical_bounded_differences μ hf.neg hΓ hcd hγ hdiff_neg ht

end MainTheorems

section CounterexamplesAndWitnesses

private lemma exp_le_neg_one_lt_half {x : ℝ} (hx : x ≤ -1) : Real.exp x < 1 / 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have h1 : Real.exp x ≤ (Real.exp 1)⁻¹ := by simpa [Real.exp_neg] using Real.exp_le_exp.mpr hx
  rw [one_div]
  exact h1.trans_lt ((inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr hexp1)

/-- Necessity of `c ≤ d`: without `∀ i, c i ≤ d i`, Warnke's inequality fails on `Fin 1 → Bool`
with fair Bernoulli marginal, `Γ = Set.univ`, `c = ![10]`, `d = ![0]`, `γ = ![99 / 100]`,
and `t = 5`. -/
theorem not_warnke_without_c_le_d :
    ¬ (∀ (μ : Fin 1 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin 1 → Bool) → ℝ) (_ : Measurable f)
      (Γ : Set (Fin 1 → Bool)) (_ : MeasurableSet Γ) [DecidablePred (· ∈ Γ)]
      (c d γ : Fin 1 → ℝ),
      (∀ i, 0 < γ i) →
      (∀ (k : Fin 1) (x x' : Fin 1 → Bool), (∀ j, j ≠ k → x j = x' j) →
        |f x - f x'| ≤ if x ∈ Γ then c k else d k) →
      ∀ t : ℝ, 0 ≤ t →
        (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ≤
          Real.exp (-(t ^ 2) / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) +
            (Measure.pi μ).real Γᶜ * ∑ k : Fin 1, (γ k)⁻¹) := by
  intro hall
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Fin 1 → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 10 else 0
  let c : Fin 1 → ℝ := ![10]
  let d : Fin 1 → ℝ := ![0]
  let γ : Fin 1 → ℝ := ![99 / 100]
  have hdiff : ∀ (k : Fin 1) (x x' : Fin 1 → Bool), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ (Set.univ : Set (Fin 1 → Bool)) then c k else d k := by
    intro k x x' _; fin_cases k; simp only [Set.mem_univ, ↓reduceIte, f, c]
    cases x 0 <;> cases x' 0 <;> norm_num
  have hineq := hall μ f (measurable_of_finite f) Set.univ MeasurableSet.univ c d γ
    (fun i ↦ by fin_cases i; norm_num [γ]) hdiff 5 (by norm_num)
  have mp := measurePreserving_eval μ 0
  let g : Bool → ℝ := fun b ↦ if b then 10 else 0
  have hI : ∫ y, f y ∂Measure.pi μ = 5 := by
    change ∫ y, g (Function.eval 0 y) ∂Measure.pi μ = 5
    rw [← integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable, mp.map_eq]
    change ∫ b, g b ∂bernoulliMeasure true false p = 5
    rw [integral_bernoulliMeasure]; simp [g, p]; norm_num
  have hLHS : (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + 5 ≤ f x} = 1 / 2 := by
    have hpre : {x : Fin 1 → Bool | ∫ y, f y ∂Measure.pi μ + 5 ≤ f x} =
        Function.eval (0 : Fin 1) ⁻¹' ({true} : Set Bool) := by
      ext x; rw [Set.mem_ofPred_eq, hI, Set.mem_preimage, Set.mem_singleton_iff]
      simp only [f]; cases hx : x 0 <;> simp [hx]; norm_num
    rw [hpre, mp.measureReal_preimage (MeasurableSet.singleton true).nullMeasurableSet]
    change (bernoulliMeasure true false p).real {true} = 1 / 2
    rw [Measure.real, bernoulliMeasure_apply p (MeasurableSet.singleton true)]; simp [p]
  rw [hLHS, show Real.exp (-((5 : ℝ) ^ 2) / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) +
      (Measure.pi μ).real (Set.univ : Set (Fin 1 → Bool))ᶜ * ∑ k : Fin 1, (γ k)⁻¹ =
      Real.exp (-1250) from by simp [c, d, γ]; norm_num] at hineq
  linarith [exp_le_neg_one_lt_half (by norm_num : (-1250 : ℝ) ≤ -1)]

/-- Necessity of `0 ≤ t`: without `0 ≤ t`, Warnke's inequality fails on `Fin 1 → Bool` with
`Γ = Set.univ`, `f = 0`, `c = d = ![1]`, `γ = ![1]`, and `t = -1`. -/
theorem not_warnke_without_t_nonneg :
    ¬ (∀ (μ : Fin 1 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin 1 → Bool) → ℝ) (_ : Measurable f)
      (Γ : Set (Fin 1 → Bool)) (_ : MeasurableSet Γ) [DecidablePred (· ∈ Γ)]
      (c d γ : Fin 1 → ℝ),
      (∀ i, c i ≤ d i) → (∀ i, 0 < γ i) →
      (∀ (k : Fin 1) (x x' : Fin 1 → Bool), (∀ j, j ≠ k → x j = x' j) →
        |f x - f x'| ≤ if x ∈ Γ then c k else d k) →
      ∀ t : ℝ,
        (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ≤
          Real.exp (-(t ^ 2) / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) +
            (Measure.pi μ).real Γᶜ * ∑ k : Fin 1, (γ k)⁻¹) := by
  intro hall
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Fin 1 → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let c : Fin 1 → ℝ := ![1]
  let d : Fin 1 → ℝ := ![1]
  let γ : Fin 1 → ℝ := ![1]
  have hineq := hall μ 0 measurable_const Set.univ MeasurableSet.univ c d γ
    (fun i ↦ by fin_cases i; norm_num [c, d]) (fun i ↦ by fin_cases i; norm_num [γ])
    (fun k _ _ _ ↦ by fin_cases k; simp [c]) (-1)
  have hLHS : (Measure.pi μ).real {x : Fin 1 → Bool |
      ∫ y, (0 : (Fin 1 → Bool) → ℝ) y ∂Measure.pi μ + (-1) ≤ (0 : (Fin 1 → Bool) → ℝ) x} = 1 := by
    rw [show {x : Fin 1 → Bool | ∫ y, (0 : (Fin 1 → Bool) → ℝ) y ∂Measure.pi μ + (-1) ≤
      (0 : (Fin 1 → Bool) → ℝ) x} = Set.univ from by ext x; simp, probReal_univ]
  rw [hLHS, show Real.exp (-((-1 : ℝ) ^ 2) / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) +
      (Measure.pi μ).real (Set.univ : Set (Fin 1 → Bool))ᶜ * ∑ k : Fin 1, (γ k)⁻¹ =
      Real.exp (-1 / 2) from by simp [c, d, γ]] at hineq
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)]

/-- Nontrivial heterogeneous witness on `BoolRealCoord` (`Bool` at coordinate `0` with
`Ber(1 / 1000)` and `ℝ` at coordinate `1` with `N(0, 1)`), satisfying `c < d` on every
coordinate, `0 < Pr(X ∉ Γ) < 1`, and a strictly nontrivial Warnke tail bound `< 1`. -/
theorem exists_nontrivial_warnke_witness :
    ∃ (μ : ∀ i : Fin 2, Measure (BoolRealCoord i))
      (_ : ∀ i, IsProbabilityMeasure (μ i))
      (f : (∀ i, BoolRealCoord i) → ℝ) (_ : Measurable f)
      (Γ : Set (∀ i, BoolRealCoord i)) (_ : MeasurableSet Γ)
      (hdec : DecidablePred (· ∈ Γ))
      (c d γ : Fin 2 → ℝ),
      (∀ i, c i < d i) ∧ (∀ i, 0 < γ i) ∧
      0 < (Measure.pi μ).real Γᶜ ∧ (Measure.pi μ).real Γᶜ < 1 ∧
      (∀ (k : Fin 2) (x x' : ∀ j, BoolRealCoord j), (∀ j, j ≠ k → x j = x' j) →
        |f x - f x'| ≤ @ite ℝ (x ∈ Γ) (hdec x) (c k) (d k)) ∧
      ∃ t : ℝ, 0 ≤ t ∧
        (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ≤
          Real.exp (-(t ^ 2) / (2 * ∑ k : Fin 2, (c k + γ k * (d k - c k)) ^ 2)) +
            (Measure.pi μ).real Γᶜ * ∑ k : Fin 2, (γ k)⁻¹ ∧
        Real.exp (-(t ^ 2) / (2 * ∑ k : Fin 2, (c k + γ k * (d k - c k)) ^ 2)) +
          (Measure.pi μ).real Γᶜ * ∑ k : Fin 2, (γ k)⁻¹ < 1 := by
  classical
  let p : unitInterval := ⟨1 / 1000, by norm_num, by norm_num⟩
  let μ : ∀ i : Fin 2, Measure (BoolRealCoord i) := boolRealMeasure p 0 1
  let f : (∀ i, BoolRealCoord i) → ℝ :=
    fun x ↦ Bool.rec (0 : ℝ) 20 (x 0) + Bool.rec (1 : ℝ) 10 (x 0) * Real.sin (x 1)
  let Γ : Set (∀ i, BoolRealCoord i) := {x | (x 0 : Bool) = false}
  let c : Fin 2 → ℝ := ![29, 2]
  let d : Fin 2 → ℝ := ![30, 20]
  let γ : Fin 2 → ℝ := ![1, 1 / 2]
  have h0_meas : Measurable (fun x : ∀ i, BoolRealCoord i ↦ (x 0 : Bool)) := measurable_pi_apply 0
  have h1_meas : Measurable (fun x : ∀ i, BoolRealCoord i ↦ (x 1 : ℝ)) := measurable_pi_apply 1
  have hb1 : Measurable (Bool.rec (0 : ℝ) 20 : Bool → ℝ) := measurable_of_finite _
  have hb2 : Measurable (Bool.rec (1 : ℝ) 10 : Bool → ℝ) := measurable_of_finite _
  have hf : Measurable f :=
    (hb1.comp h0_meas).add ((hb2.comp h0_meas).mul (Real.continuous_sin.measurable.comp h1_meas))
  have hΓ : MeasurableSet Γ := (MeasurableSet.singleton false).preimage h0_meas
  have hcd_lt : ∀ i : Fin 2, c i < d i := fun i ↦ by fin_cases i <;> norm_num [c, d]
  have hγ : ∀ i : Fin 2, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hprob : (Measure.pi μ).real Γᶜ = 1 / 1000 := by
    have mp := measurePreserving_eval μ 0
    have hpre : Γᶜ = Function.eval (0 : Fin 2) ⁻¹' ({true} : Set Bool) := by
      ext x; exact (by decide : ∀ b : Bool, (¬ b = false ↔ b = true)) (x 0 : Bool)
    rw [hpre, mp.measureReal_preimage (MeasurableSet.singleton true).nullMeasurableSet]
    change (bernoulliMeasure true false p).real {true} = 1 / 1000
    rw [Measure.real, bernoulliMeasure_apply p (MeasurableSet.singleton true)]; simp [p]
  have hdiff : ∀ (k : Fin 2) (x x' : ∀ j, BoolRealCoord j), (∀ j, j ≠ k → x j = x' j) →
      |f x - f x'| ≤ if x ∈ Γ then c k else d k := by
    intro k x x' hxx'
    fin_cases k
    · have h1 : (x 1 : ℝ) = (x' 1 : ℝ) := hxx' 1 (by decide)
      refine le_trans ?_ (by split_ifs <;> [exact le_rfl; exact (hcd_lt 0).le])
      simp only [f, h1, c]
      have htri : |20 + 9 * Real.sin (x' 1)| ≤ 29 := by
        have h := abs_add_le (20 : ℝ) (9 * Real.sin (x' 1))
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 9)] at h
        linarith [Real.abs_sin_le_one (x' 1)]
      cases (x 0 : Bool) <;> cases (x' 0 : Bool)
      · simp
      · rw [show (0 + 1 * Real.sin (x' 1) - (20 + 10 * Real.sin (x' 1))) =
          -(20 + 9 * Real.sin (x' 1)) by ring, abs_neg]; exact htri
      · rw [show (20 + 10 * Real.sin (x' 1) - (0 + 1 * Real.sin (x' 1))) =
          20 + 9 * Real.sin (x' 1) by ring]; exact htri
      · simp
    · have h0 : (x 0 : Bool) = (x' 0 : Bool) := hxx' 0 (by decide)
      have hsin : |Real.sin (x 1) - Real.sin (x' 1)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (x 1), Real.abs_sin_le_one (x' 1)])
      by_cases hmem : x ∈ Γ
      · have hxf : (x 0 : Bool) = false := hmem
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn]
        simp only [f, hxf, h0.symm.trans hxf, c, zero_add, one_mul]; exact hsin
      · have hxt : (x 0 : Bool) = true := Bool.eq_true_of_not_eq_false hmem
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hmem]; change _ ≤ (20 : ℝ)
        simp only [f, hxt, h0.symm.trans hxt, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        linarith
  have hbound := warnke_typical_bounded_differences μ hf hΓ
    (fun i ↦ (hcd_lt i).le) hγ hdiff (t := 100) (by norm_num)
  have hRHS_lt :
      Real.exp (-((100 : ℝ) ^ 2) / (2 * ∑ k : Fin 2, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : Fin 2, (γ k)⁻¹ < 1 := by
    rw [hprob, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [c, d, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num; linarith [exp_le_neg_one_lt_half (by norm_num : (-5000 / 1021 : ℝ) ≤ -1)]
  refine ⟨μ, inferInstance, f, hf, Γ, hΓ, Classical.decPred _, c, d, γ, hcd_lt, hγ, ?_, ?_,
    hdiff, 100, by norm_num, hbound, hRHS_lt⟩ <;> [rw [hprob]; rw [hprob]] <;> norm_num

end CounterexamplesAndWitnesses

end Papers.arxiv_2312_03563
