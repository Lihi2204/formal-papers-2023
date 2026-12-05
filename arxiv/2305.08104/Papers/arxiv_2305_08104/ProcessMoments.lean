module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08104.MixingAndProcess
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step-`k` Process Decomposition and $L^2$-Integrability for QFedTD

Prefix representation, measurability, step-`k` product measure factorization, step-`k`
quantizer/erasure conditioning identities, and $L^2(\mathbb{P})$ integrability for the iterates and
update directions of `QFedTD` (`arXiv:2305.08104v1`).

## Main declarations

- `qfedTDPrefixIter`, `qfedTDIterate_eq_qfedTDPrefixIter`, `measurable_qfedTDIterate`.
- `QFedTDPrefixSpace`, `qfedTDStepSplit`, `qfedTDPrefixMeasure`, `qfedTDMeasure_map_stepSplit`,
  `qfedTDMeasure_map_stepSplit_fst`.
- `integral_step_quant_inner_eq_zero`, `integral_step_quant_norm_sq_le`,
  `integral_erasure_mul_pref_eq`, `integral_erasure_mul_erasure_mul_pref_eq`.
- `MemLp.integrable_inner`, `memLp_qfedTDIterate`, `memLp_localTDAt`, `memLp_steadyTDDir_comp`,
  `memLp_steadyFedDirAt`, `memLp_aggDirAt`.

## Source correspondence

Corresponds to `ExtendedTechnicalReport.tex` (`arXiv:2305.08104v1`,
Section 4 conditioning and square-integrability steps).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_08104

/-! ### 1. Prefix Representation and Measurability of `qfedTDIterate` -/

section PrefixAndMeasurability

variable {S : Type*}

/-- Finite-horizon prefix evaluation of `qfedTDIterate` at step `k`, depending only on the
states up to time `k` (`Fin (k + 1)`) and the quantization and erasure realizations strictly
before time `k` (`Fin k`). -/
noncomputable def qfedTDPrefixIter {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ)
    (rμ : S → ℝ) (γ : ℝ) (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    (k : ℕ) → (Fin N → Fin (k + 1) → S) → (Fin k → Fin N → Ωq) →
      (Fin k → Fin N → Bool) → EuclideanSpace ℝ (Fin m)
  | 0, _, _, _ => θ₀
  | k + 1, sPre, qPre, bPre =>
    let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun i t ↦ sPre i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ qPre ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ bPre ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
    let vk := ((N : ℝ)⁻¹) • ∑ i : Fin N,
      erasureIndicator (bPre (Fin.last k) i) •
        Q (tdDir Φ γ θk (sPre i ⟨k, by omega⟩,
          rμ (sPre i ⟨k, by omega⟩), sPre i (Fin.last (k + 1))))
          (qPre (Fin.last k) i)
    θk + α • vk

/-- `qfedTDIterate` agrees pointwise with `qfedTDPrefixIter` evaluated on the prefix restrictions
of `ω`. -/
theorem qfedTDIterate_eq_qfedTDPrefixIter {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ)
    (rμ : S → ℝ) (γ : ℝ) (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    qfedTDIterate Φ rμ γ Q θ₀ α k ω =
      qfedTDPrefixIter Φ rμ γ Q θ₀ α k
        (fun i t ↦ ω.1 i t.1) (fun t ↦ ω.2.1 t.1) (fun t ↦ ω.2.2 t.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qfedTDIterate_succ, ih]
    rfl

/-- Joint measurability of `tdDir Φ γ θ (s, rμ s, s')` in `(θ, (s, s'))`. -/
lemma measurable_tdDir_eval [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {m : ℕ} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
      tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2)) := by
  refine measurable_from_prod_countable_left fun p ↦ ?_
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
      tdDir Φ γ θ (p.1, rμ p.1, p.2)) := by
    rw [funext fun θ ↦ tdDir_def Φ γ θ _]
    fun_prop
  exact hcont.measurable

private lemma measurable_prefixRestrict (N k : ℕ) {Ωq : Type*} [MeasurableSpace S]
    [MeasurableSpace Ωq] :
    Measurable (fun p : (Fin N → Fin (k + 2) → S) × (Fin k → Fin N → Ωq) ×
      (Fin k → Fin N → Bool) ↦
        ((fun i (t : Fin (k + 1)) ↦ p.1 i ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
         (fun (t : Fin k) ↦ p.2.1 t),
         (fun (t : Fin k) ↦ p.2.2 t))) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact Measurable.of_eval fun t ↦
      (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  · exact Measurable.of_eval fun t ↦
      (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)

/-- Joint measurability of `qfedTDPrefixIter` in the finite-horizon state, quantizer, and
erasure prefixes. -/
theorem measurable_qfedTDPrefixIter [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq] (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    (hQ : Measurable (Function.uncurry Q)) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    Measurable (fun p : (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) ×
      (Fin k → Fin N → Bool) ↦ qfedTDPrefixIter Φ rμ γ Q θ₀ α k p.1 p.2.1 p.2.2) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hrest : Measurable (fun p : (Fin N → Fin (k + 2) → S) × (Fin (k + 1) → Fin N → Ωq) ×
        (Fin (k + 1) → Fin N → Bool) ↦
          ((fun i (t : Fin (k + 1)) ↦ p.1 i ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
           (fun (t : Fin k) ↦ p.2.1 ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
           (fun (t : Fin k) ↦ p.2.2 ⟨t.1, Nat.lt_succ_of_lt t.2⟩))) := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
          (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
      · exact Measurable.of_eval fun t ↦
          (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
      · exact Measurable.of_eval fun t ↦
          (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have hθk := ih.comp hrest
    have hterm (i : Fin N) : Measurable (fun p : (Fin N → Fin (k + 2) → S) ×
        (Fin (k + 1) → Fin N → Ωq) × (Fin (k + 1) → Fin N → Bool) ↦
        erasureIndicator (p.2.2 (Fin.last k) i) •
          Q (tdDir Φ γ (qfedTDPrefixIter Φ rμ γ Q θ₀ α k
            (fun j t ↦ p.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
            (fun t ↦ p.2.1 ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
            (fun t ↦ p.2.2 ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
            (p.1 i ⟨k, by omega⟩, rμ (p.1 i ⟨k, by omega⟩),
              p.1 i (Fin.last (k + 1))))
            (p.2.1 (Fin.last k) i)) := by
      have hb : Measurable (fun p : (Fin N → Fin (k + 2) → S) ×
          (Fin (k + 1) → Fin N → Ωq) × (Fin (k + 1) → Fin N → Bool) ↦
          erasureIndicator (p.2.2 (Fin.last k) i)) :=
        (measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last k)).comp
            (measurable_snd.comp measurable_snd)))
      have hs1 : Measurable (fun p : (Fin N → Fin (k + 2) → S) ×
          (Fin (k + 1) → Fin N → Ωq) × (Fin (k + 1) → Fin N → Bool) ↦
          p.1 i ⟨k, by omega⟩) :=
        (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
      have hs2 : Measurable (fun p : (Fin N → Fin (k + 2) → S) ×
          (Fin (k + 1) → Fin N → Ωq) × (Fin (k + 1) → Fin N → Bool) ↦
          p.1 i (Fin.last (k + 1))) :=
        (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
      have hg := (measurable_tdDir_eval Φ rμ γ).comp (hθk.prodMk (hs1.prodMk hs2))
      have hu : Measurable (fun p : (Fin N → Fin (k + 2) → S) ×
          (Fin (k + 1) → Fin N → Ωq) × (Fin (k + 1) → Fin N → Bool) ↦
          p.2.1 (Fin.last k) i) :=
        (measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last k)).comp
          (measurable_fst.comp measurable_snd))
      exact hb.smul (hQ.comp (hg.prodMk hu))
    exact hθk.add (((Finset.measurable_sum Finset.univ fun i _ ↦ hterm i).const_smul
      ((N : ℝ)⁻¹)).const_smul α)

/-- Measurability of `qfedTDIterate Φ rμ γ Q θ₀ α k` on `QFedTDProbSpace N S Ωq`. -/
theorem measurable_qfedTDIterate [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq] (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    (hQ : Measurable (Function.uncurry Q)) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    Measurable (qfedTDIterate (N := N) Φ rμ γ Q θ₀ α k) := by
  have heq : qfedTDIterate (N := N) Φ rμ γ Q θ₀ α k =
      (fun p : (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) ×
        (Fin k → Fin N → Bool) ↦ qfedTDPrefixIter Φ rμ γ Q θ₀ α k p.1 p.2.1 p.2.2) ∘
      (fun ω : QFedTDProbSpace N S Ωq ↦
        ((fun i t ↦ ω.1 i t.1), (fun t ↦ ω.2.1 t.1), (fun t ↦ ω.2.2 t.1))) := by
    funext ω
    exact qfedTDIterate_eq_qfedTDPrefixIter Φ rμ γ Q θ₀ α k ω
  rw [heq]
  refine (measurable_qfedTDPrefixIter Φ rμ γ hQ θ₀ α k).comp ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
      (measurable_pi_apply t.1).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact Measurable.of_eval fun t ↦
      (measurable_pi_apply t.1).comp (measurable_fst.comp measurable_snd)
  · exact Measurable.of_eval fun t ↦
      (measurable_pi_apply t.1).comp (measurable_snd.comp measurable_snd)

end PrefixAndMeasurability

/-! ### 2. Step-`k` Product Splitting and Conditioning Identities -/

section StepSplitting

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Pre-step-`k` observable space carrying trajectories up to step `k + 1` together with
quantizer and erasure histories strictly before step `k`. -/
abbrev QFedTDPrefixSpace (N : ℕ) (S Ωq : Type*) (k : ℕ) : Type _ :=
  (Fin N → Fin (k + 2) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool)

/-- Splitting map extracting the step-`k` prefix together with the fresh step-`k` quantization
noise `ω.2.1 k` and step-`k` erasure vector `ω.2.2 k`. -/
def qfedTDStepSplit (N : ℕ) {Ωq : Type*} (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) :=
  (((fun i t ↦ ω.1 i t.1), (fun t ↦ ω.2.1 t.1), (fun t ↦ ω.2.2 t.1)), ω.2.1 k, ω.2.2 k)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `qfedTDStepSplit`. -/
lemma qfedTDStepSplit_def (N : ℕ) {Ωq : Type*} (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    qfedTDStepSplit N k ω =
      (((fun i t ↦ ω.1 i t.1), (fun t ↦ ω.2.1 t.1), (fun t ↦ ω.2.2 t.1)), ω.2.1 k, ω.2.2 k) :=
  rfl

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Measurability of `qfedTDStepSplit N k`. -/
lemma measurable_qfedTDStepSplit (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (k : ℕ) :
    Measurable (qfedTDStepSplit N (S := S) (Ωq := Ωq) k) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
        (measurable_pi_apply t.1).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact Measurable.of_eval fun t ↦
        (measurable_pi_apply t.1).comp (measurable_fst.comp measurable_snd)
    · exact Measurable.of_eval fun t ↦
        (measurable_pi_apply t.1).comp (measurable_snd.comp measurable_snd)
  · exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

/-- Law of the pre-step-`k` prefix under `qfedTDMeasure`. -/
noncomputable def qfedTDPrefixMeasure (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (k : ℕ) : Measure (QFedTDPrefixSpace N S Ωq k) :=
  ((jointTrajMeasure N Pμ hP s₀).map (fun s (i : Fin N) (t : Fin (k + 2)) ↦ s i t.1)).prod
    (((fullQuantMeasure N μq).map (fun q (t : Fin k) ↦ q t.1)).prod
      ((fullErasureMeasure N p hp0 hp1).map (fun b (t : Fin k) ↦ b t.1)))

/-- `qfedTDPrefixMeasure` is a probability measure. -/
instance instIsProbabilityMeasureQFedTDPrefixMeasure (N : ℕ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    [IsProbabilityMeasure μq] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    IsProbabilityMeasure (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
  have hm1 : Measurable (fun (s : Fin N → ℕ → S) (i : Fin N) (t : Fin (k + 2)) ↦ s i t.1) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
      (measurable_pi_apply t.1).comp (measurable_pi_apply i)
  have hm2 : Measurable (fun (q : ℕ → Fin N → Ωq) (t : Fin k) ↦ q t.1) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have hm3 : Measurable (fun (b : ℕ → Fin N → Bool) (t : Fin k) ↦ b t.1) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have : IsProbabilityMeasure ((jointTrajMeasure N Pμ hP s₀).map
      (fun s (i : Fin N) (t : Fin (k + 2)) ↦ s i t.1)) :=
    ⟨by rw [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((fullQuantMeasure N μq).map (fun q (t : Fin k) ↦ q t.1)) :=
    ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((fullErasureMeasure N p hp0 hp1).map (fun b (t : Fin k) ↦ b t.1)) :=
    ⟨by rw [Measure.map_apply hm3 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  dsimp [qfedTDPrefixMeasure]
  infer_instance

/-- Exact product factorization of `qfedTDMeasure` at step `k`: the prefix `(s_{≤ k+1}, u_{< k},
b_{< k})`, the step-`k` quantizer noise `u_k`, and the step-`k` erasure bits `b_k` are mutually
independent with laws `qfedTDPrefixMeasure`, `agentQuantMeasure N μq`, and
`agentErasureMeasure N p hp0 hp1`. -/
theorem qfedTDMeasure_map_stepSplit (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) [IsProbabilityMeasure μq]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1).map (qfedTDStepSplit N k) =
      (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k).prod
        ((agentQuantMeasure N μq).prod (agentErasureMeasure N p hp0 hp1)) := by
  let fS : (Fin N → ℕ → S) → (Fin N → Fin (k + 2) → S) := fun s i t ↦ s i t.1
  let fQ : (ℕ → Fin N → Ωq) → (Fin k → Fin N → Ωq) × (Fin N → Ωq) :=
    fun q ↦ ((fun t ↦ q t.1), q k)
  let fB : (ℕ → Fin N → Bool) → (Fin k → Fin N → Bool) × (Fin N → Bool) :=
    fun b ↦ ((fun t ↦ b t.1), b k)
  have hfS : Measurable fS :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
      (measurable_pi_apply t.1).comp (measurable_pi_apply i)
  have hfQ : Measurable fQ :=
    (Measurable.of_eval fun t ↦ measurable_pi_apply t.1).prodMk (measurable_pi_apply k)
  have hfB : Measurable fB :=
    (Measurable.of_eval fun t ↦ measurable_pi_apply t.1).prodMk (measurable_pi_apply k)
  let gAssoc : (Fin N → Fin (k + 2) → S) ×
      (((Fin k → Fin N → Ωq) × (Fin N → Ωq)) × ((Fin k → Fin N → Bool) × (Fin N → Bool))) →
      QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) :=
    fun x ↦ ((x.1, x.2.1.1, x.2.2.1), x.2.1.2, x.2.2.2)
  have hgAssoc : Measurable gAssoc := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact measurable_fst.prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · exact measurable_snd.comp (measurable_fst.comp measurable_snd)
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hcomp : qfedTDStepSplit N (S := S) (Ωq := Ωq) k =
      gAssoc ∘ Prod.map fS (Prod.map fQ fB) := by
    ext ω <;> rfl
  have : IsProbabilityMeasure ((jointTrajMeasure N Pμ hP s₀).map fS) :=
    ⟨by rw [Measure.map_apply hfS MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((fullQuantMeasure N μq).map fQ) :=
    ⟨by rw [Measure.map_apply hfQ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((fullErasureMeasure N p hp0 hp1).map fB) :=
    ⟨by rw [Measure.map_apply hfB MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmapProd :
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1).map (Prod.map fS (Prod.map fQ fB)) =
        ((jointTrajMeasure N Pμ hP s₀).map fS).prod
          (((fullQuantMeasure N μq).map fQ).prod ((fullErasureMeasure N p hp0 hp1).map fB)) := by
    rw [qfedTDMeasure_def, ← Measure.map_prod_map _ _ hfS (hfQ.prodMap hfB),
      ← Measure.map_prod_map _ _ hfQ hfB]
  rw [hcomp, ← Measure.map_map hgAssoc (hfS.prodMap (hfQ.prodMap hfB)), hmapProd]
  rw [fullQuantMeasure_def, infinitePi_map_prefix_eval,
    fullErasureMeasure_def, infinitePi_map_prefix_eval]
  let hm2 : Measurable (fun (q : ℕ → Fin N → Ωq) (t : Fin k) ↦ q t.1) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  let hm4 : Measurable (fun (b : ℕ → Fin N → Bool) (t : Fin k) ↦ b t.1) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have : IsProbabilityMeasure ((fullQuantMeasure N μq).map (fun q (t : Fin k) ↦ q t.1)) :=
    ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((fullErasureMeasure N p hp0 hp1).map (fun b (t : Fin k) ↦ b t.1)) :=
    ⟨by rw [Measure.map_apply hm4 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let μ1 := (jointTrajMeasure N Pμ hP s₀).map fS
  let μ2 := (fullQuantMeasure N μq).map (fun q (t : Fin k) ↦ q t.1)
  let μ3 := agentQuantMeasure N μq
  let μ4 := (fullErasureMeasure N p hp0 hp1).map (fun b (t : Fin k) ↦ b t.1)
  let μ5 := agentErasureMeasure N p hp0 hp1
  change ((μ1.prod ((μ2.prod μ3).prod (μ4.prod μ5))).map gAssoc) =
    (μ1.prod (μ2.prod μ4)).prod (μ3.prod μ5)
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hfst_eq (μ : Measure (QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool)))
      {u : Set (QFedTDPrefixSpace N S Ωq k)} (hu : MeasurableSet u) :
      (μ.restrict (Set.univ ×ˢ t)).fst u = μ (u ×ˢ t) := by
    rw [Measure.fst_apply hu, ← Set.prod_univ,
      Measure.restrict_apply (hu.prod MeasurableSet.univ),
      Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  rw [← hfst_eq _ hs, ← hfst_eq _ hs]
  congr 1
  refine Measure.ext_prod fun {sS sQB} hsS hsQB ↦ ?_
  have hsnd1_eq (μ : Measure (QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool)))
      {v : Set ((Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool))} (hv : MeasurableSet v) :
      ((μ.restrict (Set.univ ×ˢ t)).fst.restrict (sS ×ˢ Set.univ)).snd v =
        μ ((sS ×ˢ v) ×ˢ t) := by
    rw [Measure.snd_apply hv, ← Set.univ_prod,
      Measure.restrict_apply (MeasurableSet.univ.prod hv),
      Measure.fst_apply ((MeasurableSet.univ.prod hv).inter (hsS.prod MeasurableSet.univ)),
      ← Set.prod_univ,
      Measure.restrict_apply
        (((MeasurableSet.univ.prod hv).inter (hsS.prod MeasurableSet.univ)).prod
          MeasurableSet.univ)]
    congr 1
    ext ⟨⟨a, b⟩, c⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
    tauto
  rw [hfst_eq _ (hsS.prod hsQB), hfst_eq _ (hsS.prod hsQB),
    ← hsnd1_eq _ hsQB, ← hsnd1_eq _ hsQB]
  congr 1
  refine Measure.ext_prod fun {sQ sB} hsQ hsB ↦ ?_
  have hfix_t (μ : Measure (QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool)))
      {w : Set ((Fin N → Ωq) × (Fin N → Bool))} (hw : MeasurableSet w) :
      (μ.restrict (((sS ×ˢ (sQ ×ˢ sB)) ×ˢ Set.univ))).snd w =
        μ ((sS ×ˢ (sQ ×ˢ sB)) ×ˢ w) := by
    rw [Measure.snd_apply hw, ← Set.univ_prod,
      Measure.restrict_apply (MeasurableSet.univ.prod hw)]
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
    tauto
  rw [hsnd1_eq _ (hsQ.prod hsB), hsnd1_eq _ (hsQ.prod hsB),
    ← hfix_t _ ht, ← hfix_t _ ht]
  congr 1
  refine Measure.ext_prod fun {tQ tB} htQ htB ↦ ?_
  rw [hfix_t _ (htQ.prod htB), hfix_t _ (htQ.prod htB),
    Measure.map_apply hgAssoc (((hsS.prod (hsQ.prod hsB)).prod (htQ.prod htB))),
    Measure.prod_prod]
  have hpre : gAssoc ⁻¹' ((sS ×ˢ (sQ ×ˢ sB)) ×ˢ (tQ ×ˢ tB)) =
      sS ×ˢ ((sQ ×ˢ tQ) ×ˢ (sB ×ˢ tB)) := by
    ext x
    simp only [gAssoc, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  ring

/-- Marginal pushforward onto the pre-step-`k` prefix equals `qfedTDPrefixMeasure`. -/
lemma qfedTDMeasure_map_stepSplit_fst (N : ℕ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) [IsProbabilityMeasure μq]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1).map (fun ω ↦ (qfedTDStepSplit N k ω).1) =
      qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k := by
  have hcomp : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
      Prod.fst ∘ qfedTDStepSplit N k := rfl
  rw [hcomp, ← Measure.map_map measurable_fst
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k),
    qfedTDMeasure_map_stepSplit, Measure.map_fst_prod, measure_univ, one_smul]

/-- Step-`k` unbiasedness of quantization in inner products: if `F` and `g` depend only on
`(pre, b_k)` and the integrand is integrable on the step-`k` split space, its expectation under
`qfedTDMeasure` vanishes. -/
theorem integral_step_quant_inner_eq_zero {N m : ℕ} {Pμ : Matrix S S ℝ}
    {hP : IsStochasticMatrix Pμ} {s₀ : S} {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {k : ℕ}
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ)
    (F : QFedTDPrefixSpace N S Ωq k → (Fin N → Bool) → EuclideanSpace ℝ (Fin m))
    (g : QFedTDPrefixSpace N S Ωq k → Fin N → EuclideanSpace ℝ (Fin m))
    (hInt : Integrable
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ⟪F x.1 x.2.2, ∑ i : Fin N, erasureIndicator (x.2.2 i) •
          (Q (g x.1 i) (x.2.1 i) - g x.1 i)⟫_ℝ)
      ((qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k).prod
        ((agentQuantMeasure N μq).prod (agentErasureMeasure N p hp0 hp1)))) :
    ∫ ω, ⟪F (qfedTDStepSplit N k ω).1 (qfedTDStepSplit N k ω).2.2,
      ∑ i : Fin N, erasureIndicator ((qfedTDStepSplit N k ω).2.2 i) •
        (Q (g (qfedTDStepSplit N k ω).1 i) ((qfedTDStepSplit N k ω).2.1 i) -
          g (qfedTDStepSplit N k ω).1 i)⟫_ℝ
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 = 0 := by
  let H : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) → ℝ := fun x ↦
    ⟪F x.1 x.2.2, ∑ i : Fin N, erasureIndicator (x.2.2 i) •
      (Q (g x.1 i) (x.2.1 i) - g x.1 i)⟫_ℝ
  have hmap := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hInt.1)
  rw [qfedTDMeasure_map_stepSplit] at hmap
  change ∫ ω, H (qfedTDStepSplit N k ω) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 = 0
  rw [← hmap, integral_prod H hInt]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hInt.prod_right_ae] with pre hpre
  rw [integral_prod_symm _ hpre]
  refine integral_eq_zero_of_ae (ae_of_all _ fun b ↦ ?_)
  exact integral_inner_sum_erasure_quant_sub_eq_zero hQ b (g pre) (F pre b)

/-- Step-`k` quantization variance bound on `qfedTDMeasure`. -/
theorem integral_step_quant_norm_sq_le {N m : ℕ} {Pμ : Matrix S S ℝ}
    {hP : IsStochasticMatrix Pμ} {s₀ : S} {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {k : ℕ}
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ)
    (g : QFedTDPrefixSpace N S Ωq k → Fin N → EuclideanSpace ℝ (Fin m))
    (hIntL : Integrable
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ‖∑ i : Fin N, erasureIndicator (x.2.2 i) • (Q (g x.1 i) (x.2.1 i) - g x.1 i)‖ ^ 2)
      ((qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k).prod
        ((agentQuantMeasure N μq).prod (agentErasureMeasure N p hp0 hp1))))
    (hIntR : Integrable
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ζ * ∑ i : Fin N, erasureIndicator (x.2.2 i) ^ 2 * ‖g x.1 i‖ ^ 2)
      ((qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k).prod
        ((agentQuantMeasure N μq).prod (agentErasureMeasure N p hp0 hp1)))) :
    ∫ ω, ‖∑ i : Fin N, erasureIndicator ((qfedTDStepSplit N k ω).2.2 i) •
      (Q (g (qfedTDStepSplit N k ω).1 i) ((qfedTDStepSplit N k ω).2.1 i) -
        g (qfedTDStepSplit N k ω).1 i)‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 ≤
    ζ * ∫ ω, ∑ i : Fin N, erasureIndicator (ω.2.2 k i) ^ 2 *
      ‖g (qfedTDStepSplit N k ω).1 i‖ ^ 2 ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
  let HL : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) → ℝ := fun x ↦
    ‖∑ i : Fin N, erasureIndicator (x.2.2 i) • (Q (g x.1 i) (x.2.1 i) - g x.1 i)‖ ^ 2
  let HR : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) → ℝ := fun x ↦
    ζ * ∑ i : Fin N, erasureIndicator (x.2.2 i) ^ 2 * ‖g x.1 i‖ ^ 2
  have hmapL := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hIntL.1)
  have hmapR := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hIntR.1)
  rw [qfedTDMeasure_map_stepSplit] at hmapL hmapR
  have hstep :
      (∫ ω, HL (qfedTDStepSplit N k ω) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
        ∫ ω, HR (qfedTDStepSplit N k ω) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
    rw [← hmapL, ← hmapR, integral_prod HL hIntL, integral_prod HR hIntR]
    refine integral_mono_ae (Integrable.integral_prod_left hIntL)
      (Integrable.integral_prod_left hIntR) ?_
    filter_upwards [hIntL.prod_right_ae, hIntR.prod_right_ae] with pre hLpre hRpre
    rw [integral_prod_symm _ hLpre, integral_prod_symm _ hRpre]
    refine integral_mono_ae
      (Integrable.integral_prod_right (f := fun ub : (Fin N → Ωq) × (Fin N → Bool) ↦
        HL (pre, ub.1, ub.2)) hLpre)
      (Integrable.integral_prod_right (f := fun ub : (Fin N → Ωq) × (Fin N → Bool) ↦
        HR (pre, ub.1, ub.2)) hRpre)
      (ae_of_all _ fun b ↦ ?_)
    dsimp only [HL, HR]
    rw [integral_const, probReal_univ, one_smul]
    exact integral_norm_sum_erasure_quant_sub_sq_le hQ b (g pre)
  calc
    (∫ ω, HL (qfedTDStepSplit N k ω) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
        ≤ ∫ ω, HR (qfedTDStepSplit N k ω) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := hstep
    _ = ζ * ∫ ω, ∑ i : Fin N, erasureIndicator (ω.2.2 k i) ^ 2 *
          ‖g (qfedTDStepSplit N k ω).1 i‖ ^ 2 ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
        dsimp [HR, qfedTDStepSplit]
        rw [integral_const_mul]

/-- Step-`k` single-agent erasure expectation for pre-step-`k` functions. -/
theorem integral_erasure_mul_pref_eq {N : ℕ} {Pμ : Matrix S S ℝ} {hP : IsStochasticMatrix Pμ}
    {s₀ : S} {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {k : ℕ} (i : Fin N)
    {f : QFedTDPrefixSpace N S Ωq k → ℝ}
    (hf : Integrable f (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k)) :
    ∫ ω, erasureIndicator (ω.2.2 k i) * f ((qfedTDStepSplit N k ω).1)
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 =
    p * ∫ ω, f ((qfedTDStepSplit N k ω).1) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
  let μPre := qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k
  let μQ := agentQuantMeasure N μq
  let μB := agentErasureMeasure N p hp0 hp1
  let hb : (Fin N → Bool) → ℝ := fun b ↦ erasureIndicator (b i)
  have hhb : Integrable hb μB := by
    refine Integrable.of_bound ((measurable_of_countable erasureIndicator).comp
      (measurable_pi_apply i)).aestronglyMeasurable 1 (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (erasureIndicator_nonneg _)]
    exact erasureIndicator_le_one _
  have hInt1 : Integrable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
      hb x.2.2 * f x.1) (μPre.prod (μQ.prod μB)) := by
    have hprod := hf.mul_prod ((integrable_const (μ := μQ) (1 : ℝ)).mul_prod hhb)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hprod
  have hInt0 : Integrable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
      f x.1) (μPre.prod (μQ.prod μB)) := by
    have hprod := hf.mul_prod
      ((integrable_const (μ := μQ) (1 : ℝ)).mul_prod (integrable_const (μ := μB) (1 : ℝ)))
    simpa using hprod
  have hmap1 := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hInt1.1)
  have hmap0 := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hInt0.1)
  rw [qfedTDMeasure_map_stepSplit] at hmap1 hmap0
  change ∫ ω, hb (qfedTDStepSplit N k ω).2.2 * f (qfedTDStepSplit N k ω).1
    ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 = _
  rw [← hmap1, ← hmap0, integral_prod _ hInt1, integral_prod _ hInt0]
  have hL :
      (∫ pre, ∫ ub : (Fin N → Ωq) × (Fin N → Bool), hb ub.2 * f pre ∂μQ.prod μB ∂μPre) =
        p * ∫ pre, f pre ∂μPre := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hInt1.prod_right_ae] with pre hpre
    rw [integral_prod_symm _ hpre]
    dsimp only
    simp_rw [integral_const (μ := μQ), probReal_univ, one_smul]
    rw [integral_mul_const (f pre),
      integral_erasureIndicator_agentErasureMeasure p hp0 hp1 i]
  have hR :
      (∫ pre, ∫ _ : (Fin N → Ωq) × (Fin N → Bool), f pre ∂μQ.prod μB ∂μPre) =
        ∫ pre, f pre ∂μPre := by
    simp [integral_const, probReal_univ]
  rw [hL, hR]

/-- Step-`k` pairwise erasure expectation for pre-step-`k` functions. -/
theorem integral_erasure_mul_erasure_mul_pref_eq {N : ℕ} {Pμ : Matrix S S ℝ}
    {hP : IsStochasticMatrix Pμ} {s₀ : S} {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {k : ℕ} (i j : Fin N)
    {f : QFedTDPrefixSpace N S Ωq k → ℝ}
    (hf : Integrable f (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k)) :
    ∫ ω, erasureIndicator (ω.2.2 k i) * erasureIndicator (ω.2.2 k j) *
      f ((qfedTDStepSplit N k ω).1) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 =
    (if i = j then p else p ^ 2) *
      ∫ ω, f ((qfedTDStepSplit N k ω).1) ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
  let μPre := qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k
  let μQ := agentQuantMeasure N μq
  let μB := agentErasureMeasure N p hp0 hp1
  let hb : (Fin N → Bool) → ℝ := fun b ↦ erasureIndicator (b i) * erasureIndicator (b j)
  have hhb : Integrable hb μB := by
    refine Integrable.of_bound
      (((measurable_of_countable erasureIndicator).comp (measurable_pi_apply i)).mul
        ((measurable_of_countable erasureIndicator).comp (measurable_pi_apply j))
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (erasureIndicator_nonneg _) (erasureIndicator_nonneg _))]
    nlinarith [erasureIndicator_nonneg (b i), erasureIndicator_le_one (b i),
      erasureIndicator_nonneg (b j), erasureIndicator_le_one (b j)]
  have hInt1 : Integrable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
      hb x.2.2 * f x.1) (μPre.prod (μQ.prod μB)) := by
    have hprod := hf.mul_prod ((integrable_const (μ := μQ) (1 : ℝ)).mul_prod hhb)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hprod
  have hInt0 : Integrable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
      f x.1) (μPre.prod (μQ.prod μB)) := by
    have hprod := hf.mul_prod
      ((integrable_const (μ := μQ) (1 : ℝ)).mul_prod (integrable_const (μ := μB) (1 : ℝ)))
    simpa using hprod
  have hmap1 := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hInt1.1)
  have hmap0 := integral_map (μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable
    (by rw [qfedTDMeasure_map_stepSplit]; exact hInt0.1)
  rw [qfedTDMeasure_map_stepSplit] at hmap1 hmap0
  change ∫ ω, hb (qfedTDStepSplit N k ω).2.2 * f (qfedTDStepSplit N k ω).1
    ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 = _
  rw [← hmap1, ← hmap0, integral_prod _ hInt1, integral_prod _ hInt0]
  have hL :
      (∫ pre, ∫ ub : (Fin N → Ωq) × (Fin N → Bool), hb ub.2 * f pre ∂μQ.prod μB ∂μPre) =
        (if i = j then p else p ^ 2) * ∫ pre, f pre ∂μPre := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hInt1.prod_right_ae] with pre hpre
    rw [integral_prod_symm _ hpre]
    dsimp only
    simp_rw [integral_const (μ := μQ), probReal_univ, one_smul]
    rw [integral_mul_const (f pre),
      integral_erasureIndicator_mul_agentErasureMeasure p hp0 hp1 i j]
  have hR :
      (∫ pre, ∫ _ : (Fin N → Ωq) × (Fin N → Bool), f pre ∂μQ.prod μB ∂μPre) =
        ∫ pre, f pre ∂μPre := by
    simp [integral_const, probReal_univ]
  rw [hL, hR]

end StepSplitting

/-! ### 3. Square-Integrability (`MemLp 2`) of Iterates and Operators -/

section SquareIntegrability

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma memLp_of_le_linear_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {m : ℕ} {f g : α → EuclideanSpace ℝ (Fin m)}
    (hf_meas : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ ‖g x‖ + C) : MemLp f 2 μ := by
  have hsum : MemLp (fun x ↦ ‖g x‖ + C) 2 μ := hg.norm.add (memLp_const C)
  exact hsum.mono' hf_meas (ae_of_all _ hbound)

/-- Inner product of two $L^2(\mathbb{P})$ vector-valued random variables is integrable. -/
theorem MemLp.integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℕ} {F G : α → EuclideanSpace ℝ (Fin m)} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun ω ↦ ⟪F ω, G ω⟫_ℝ) μ := by
  have hsum : (fun ω ↦ ⟪F ω, G ω⟫_ℝ) = fun ω ↦ ∑ r : Fin m, G ω r * F ω r := by
    ext ω
    simp [PiLp.inner_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hG).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hF)

omit [Fintype S] [DecidableEq S] in
/-- Measurability of the prefix-evaluated local TD direction `gPre` on `QFedTDPrefixSpace`. -/
lemma measurable_prefixLocalTD [Finite S] {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    (hQ : Measurable (Function.uncurry Q)) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (k : ℕ) (i : Fin N) :
    Measurable (fun pre : QFedTDPrefixSpace N S Ωq k ↦
      tdDir Φ γ
        (qfedTDPrefixIter Φ rμ γ Q θ₀ α k
          (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
          (fun t ↦ pre.2.1 t)
          (fun t ↦ pre.2.2 t))
        (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩),
          pre.1 i (Fin.last (k + 1)))) := by
  have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ θ₀ α k).comp (measurable_prefixRestrict N k)
  have hs1 : Measurable (fun pre : QFedTDPrefixSpace N S Ωq k ↦
      pre.1 i ⟨k, by omega⟩) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hs2 : Measurable (fun pre : QFedTDPrefixSpace N S Ωq k ↦
      pre.1 i (Fin.last (k + 1))) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  exact (measurable_tdDir_eval Φ rμ γ).comp (hθ.prodMk (hs1.prodMk hs2))

/-- For any $L^2$ prefix function `gPre` on `QFedTDPrefixSpace`, the step-`k` quantization residual
`erasureIndicator (b i) • (Q (gPre pre) (u i) - gPre pre)` is in $L^2$ under the split product
measure. -/
theorem memLp_stepSplit_quant_sub {N m : ℕ} {Pμ : Matrix S S ℝ} {hP : IsStochasticMatrix Pμ}
    {s₀ : S} {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {k : ℕ}
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) {gPre : QFedTDPrefixSpace N S Ωq k → EuclideanSpace ℝ (Fin m)}
    (hg_meas : Measurable gPre)
    (hg_memLp : MemLp gPre 2 (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k)) (i : Fin N) :
    MemLp (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        erasureIndicator (x.2.2 i) • (Q (gPre x.1) (x.2.1 i) - gPre x.1)) 2
      ((qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k).prod
        ((agentQuantMeasure N μq).prod (agentErasureMeasure N p hp0 hp1))) := by
  let μPre := qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k
  let μQ := agentQuantMeasure N μq
  let μB := agentErasureMeasure N p hp0 hp1
  let ψ : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) →
      EuclideanSpace ℝ (Fin m) := fun x ↦
    erasureIndicator (x.2.2 i) • (Q (gPre x.1) (x.2.1 i) - gPre x.1)
  have hψ_meas : Measurable ψ := by
    have hb : Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        erasureIndicator (x.2.2 i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hu : Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        x.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    exact hb.smul
      ((hQ.measurable_uncurry.comp ((hg_meas.comp measurable_fst).prodMk hu)).sub
        (hg_meas.comp measurable_fst))
  refine (memLp_two_iff_integrable_sq_norm hψ_meas.aestronglyMeasurable).mpr
    ⟨(hψ_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have heq_enorm : (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
      ENNReal.ofReal (‖ψ x‖ ^ 2)) = fun x ↦ ‖ψ x‖ₑ ^ 2 := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq_enorm]
  have h_est :
      ∫⁻ x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool),
        ‖ψ x‖ₑ ^ 2 ∂μPre.prod (μQ.prod μB) ≤
      ENNReal.ofReal ζ * ∫⁻ pre : QFedTDPrefixSpace N S Ωq k, ‖gPre pre‖ₑ ^ 2 ∂μPre := by
    rw [lintegral_prod, ← lintegral_const_mul _ (hg_meas.eNorm.pow_const 2)]
    · refine lintegral_mono fun pre ↦ ?_
      rw [lintegral_prod_symm]
      · have h_in (b : Fin N → Bool) :
            ∫⁻ u : Fin N → Ωq, ‖ψ (pre, u, b)‖ₑ ^ 2 ∂μQ ≤
              ENNReal.ofReal ζ * ‖gPre pre‖ₑ ^ 2 := by
          have hmap_u := lintegral_map (μ := μQ)
            (f := fun w : Ωq ↦ ‖Q (gPre pre) w - gPre pre‖ₑ ^ 2)
            (((hQ.measurable_apply (gPre pre)).sub measurable_const).eNorm.pow_const 2)
            (measurable_pi_apply i)
          rw [agentQuantMeasure_map_eval] at hmap_u
          have hle_pt (u : Fin N → Ωq) :
              ‖ψ (pre, u, b)‖ₑ ^ 2 ≤ ‖Q (gPre pre) (u i) - gPre pre‖ₑ ^ 2 := by
            dsimp [ψ]
            rw [eNorm_smul, mul_pow]
            have hb_le : ‖erasureIndicator (b i)‖ₑ ^ 2 ≤ 1 := by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (erasureIndicator_nonneg _)]
              have h1 : ENNReal.ofReal (erasureIndicator (b i)) ≤ 1 :=
                ENNReal.ofReal_le_one.mpr (erasureIndicator_le_one _)
              calc
                ENNReal.ofReal (erasureIndicator (b i)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left' h1 2
                _ = 1 := one_pow 2
            exact mul_le_of_le_one_left zero_le hb_le
          calc
            ∫⁻ u : Fin N → Ωq, ‖ψ (pre, u, b)‖ₑ ^ 2 ∂μQ
                ≤ ∫⁻ u : Fin N → Ωq, ‖Q (gPre pre) (u i) - gPre pre‖ₑ ^ 2 ∂μQ :=
                  lintegral_mono hle_pt
            _ = ∫⁻ w : Ωq, ‖Q (gPre pre) w - gPre pre‖ₑ ^ 2 ∂μq := hmap_u.symm
            _ ≤ ENNReal.ofReal ζ * ‖gPre pre‖ₑ ^ 2 := by
                  have hv := hQ.variance_bound (gPre pre)
                  have hint_sq := hQ.integrable_sq_sub (gPre pre)
                  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
                    hint_sq.1] at hv
                  have hconv : ∫⁻ w : Ωq, ‖Q (gPre pre) w - gPre pre‖ₑ ^ 2 ∂μq =
                      ENNReal.ofReal (∫⁻ w : Ωq,
                        ENNReal.ofReal (‖Q (gPre pre) w - gPre pre‖ ^ 2) ∂μq).toReal := by
                    rw [ENNReal.ofReal_toReal]
                    · refine lintegral_congr fun w ↦ ?_
                      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
                    · simpa [HasFiniteIntegral] using hint_sq.2.ne
                  rw [hconv]
                  calc
                    ENNReal.ofReal
                        (∫⁻ w, ENNReal.ofReal (‖Q (gPre pre) w - gPre pre‖ ^ 2) ∂μq).toReal
                        ≤ ENNReal.ofReal (ζ * ‖gPre pre‖ ^ 2) := ENNReal.ofReal_le_ofReal hv
                    _ = ENNReal.ofReal ζ * ‖gPre pre‖ₑ ^ 2 := by
                        rw [ENNReal.ofReal_mul hQ.zeta_nonneg,
                          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        calc
          ∫⁻ b : Fin N → Bool, ∫⁻ u : Fin N → Ωq, ‖ψ (pre, u, b)‖ₑ ^ 2 ∂μQ ∂μB
              ≤ ∫⁻ _ : Fin N → Bool, ENNReal.ofReal ζ * ‖gPre pre‖ₑ ^ 2 ∂μB :=
                lintegral_mono h_in
          _ = ENNReal.ofReal ζ * ‖gPre pre‖ₑ ^ 2 := by
                rw [lintegral_const, measure_univ, mul_one]
      · exact (by fun_prop : Measurable fun ub : (Fin N → Ωq) × (Fin N → Bool) ↦
          ‖ψ (pre, ub.1, ub.2)‖ₑ ^ 2).aemeasurable
    · exact (by fun_prop : Measurable fun x :
        QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ‖ψ x‖ₑ ^ 2).aemeasurable
  have hfin : (∫⁻ pre : QFedTDPrefixSpace N S Ωq k, ‖gPre pre‖ₑ ^ 2 ∂μPre) < ⊤ := by
    have hsq := hg_memLp.norm.integrable_sq.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)] at hsq
    have heq_g : (fun pre : QFedTDPrefixSpace N S Ωq k ↦ ENNReal.ofReal (‖gPre pre‖ ^ 2)) =
        fun pre ↦ ‖gPre pre‖ₑ ^ 2 := by
      funext pre
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rwa [heq_g] at hsq
  exact lt_of_le_of_lt h_est (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

private lemma memLp_stepSplit_erasure_quant_sub {N m : ℕ} (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ)
    (i : Fin N) (gPre : QFedTDPrefixSpace N S Ωq k → EuclideanSpace ℝ (Fin m))
    (hg_meas : Measurable gPre)
    (g : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m))
    (hg_eq : ∀ ω, g ω = gPre (qfedTDStepSplit N k ω).1)
    (hg_memLp : MemLp g 2 (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1)) :
    MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
        erasureIndicator (ω.2.2 k i) • (Q (g ω) (ω.2.1 k i) - g ω)) 2
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  have hgPre_memLp : MemLp gPre 2 (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
    have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
        Prod.fst ∘ qfedTDStepSplit N k := rfl
    rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
    refine (memLp_map_measure_iff (by
      rw [← hfst, qfedTDMeasure_map_stepSplit_fst]; exact hg_meas.aestronglyMeasurable)
      (measurable_fst.comp (measurable_qfedTDStepSplit N k)).aemeasurable).mpr ?_
    have hfun : gPre ∘ (Prod.fst ∘ qfedTDStepSplit N k) = g :=
      funext fun ω ↦ (hg_eq ω).symm
    rw [hfun]
    exact hg_memLp
  have hq_split := memLp_stepSplit_quant_sub (Pμ := Pμ) (hP := hP) (s₀ := s₀)
    (hp0 := hp0) (hp1 := hp1) hQ hg_meas hgPre_memLp i
  have heq :
      (fun ω : QFedTDProbSpace N S Ωq ↦
        erasureIndicator (ω.2.2 k i) • (Q (g ω) (ω.2.1 k i) - g ω)) =
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        erasureIndicator (x.2.2 i) • (Q (gPre x.1) (x.2.1 i) - gPre x.1)) ∘
      qfedTDStepSplit N k := by
    funext ω
    dsimp only [Function.comp_apply]
    rw [hg_eq, qfedTDStepSplit_def]
  rw [heq]
  refine (memLp_map_measure_iff ?_
    (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable).mp ?_
  · rw [qfedTDMeasure_map_stepSplit]; exact hq_split.aestronglyMeasurable
  · rw [qfedTDMeasure_map_stepSplit]; exact hq_split

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Pointwise multiplication by the bounded indicator `erasureIndicator (ω.2.2 k i)` preserves
`MemLp f 2 μ`. -/
lemma memLp_erasureIndicator_smul {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μ : Measure (QFedTDProbSpace N S Ωq)}
    {f : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m)}
    (hf : MemLp f 2 μ) (k : ℕ) (i : Fin N) :
    MemLp (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i) • f ω) 2 μ := by
  have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
    (measurable_of_countable erasureIndicator).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
        (measurable_snd.comp measurable_snd)))
  refine hf.norm.mono' (hb_meas.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _)

private noncomputable def prefixLocalTD {N m : ℕ} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    {Ωq : Type*} (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (i : Fin N)
    (pre : QFedTDPrefixSpace N S Ωq k) : EuclideanSpace ℝ (Fin m) :=
  tdDir Φ γ
    (qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t)
      (fun t ↦ pre.2.2 t))
    (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩),
      pre.1 i (Fin.last (k + 1)))

/-- Every iterate `qfedTDIterate Φ rμ γ Q θ₀ α k` belongs to $L^2(\mathbb{P})$ under
`qfedTDMeasure`. -/
theorem memLp_qfedTDIterate {N m : ℕ} (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    MemLp (qfedTDIterate Φ rμ γ Q θ₀ α k) 2 (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let rbar : ℝ := (Finset.univ : Finset S).sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun s ↦ |rμ s|)
  have hr (s : S) : |rμ s| ≤ rbar :=
    Finset.le_sup' (fun s ↦ |rμ s|) (Finset.mem_univ s)
  let Φnorm : ℝ := (Finset.univ : Finset S).sup' ⟨s₀, Finset.mem_univ s₀⟩
    (fun s ↦ ‖featureRow Φ s‖)
  have hΦrow (s : S) : ‖featureRow Φ s‖ ≤ Φnorm :=
    Finset.le_sup' (fun s ↦ ‖featureRow Φ s‖) (Finset.mem_univ s)
  have hΦnorm_nn : 0 ≤ Φnorm := (norm_nonneg _).trans (hΦrow s₀)
  have hrbar_nn : 0 ≤ rbar := (abs_nonneg (rμ s₀)).trans (hr s₀)
  have htd_bound (θ : EuclideanSpace ℝ (Fin m)) (s s' : S) :
      ‖tdDir Φ γ θ (s, rμ s, s')‖ ≤ 2 * Φnorm ^ 2 * ‖θ‖ + rbar * Φnorm := by
    rw [tdDir_def, norm_smul, Real.norm_eq_abs]
    have h1 : |rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ| ≤
        rbar + 2 * Φnorm * ‖θ‖ := by
      have ha : |γ * ⟪θ, featureRow Φ s'⟫_ℝ| ≤ Φnorm * ‖θ‖ := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        calc
          γ * |⟪θ, featureRow Φ s'⟫_ℝ| ≤ 1 * (‖θ‖ * ‖featureRow Φ s'‖) :=
            mul_le_mul hγ₁ (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 * (‖θ‖ * Φnorm) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hΦrow s') (norm_nonneg _)) zero_le_one
          _ = Φnorm * ‖θ‖ := by ring
      have hb : |⟪θ, featureRow Φ s⟫_ℝ| ≤ Φnorm * ‖θ‖ := by
        calc
          |⟪θ, featureRow Φ s⟫_ℝ| ≤ ‖θ‖ * ‖featureRow Φ s‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖θ‖ * Φnorm := mul_le_mul_of_nonneg_left (hΦrow s) (norm_nonneg _)
          _ = Φnorm * ‖θ‖ := mul_comm _ _
      calc
        |rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ|
            ≤ |rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ| + |⟪θ, featureRow Φ s⟫_ℝ| := abs_sub _ _
        _ ≤ (|rμ s| + |γ * ⟪θ, featureRow Φ s'⟫_ℝ|) + |⟪θ, featureRow Φ s⟫_ℝ| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (rbar + Φnorm * ‖θ‖) + Φnorm * ‖θ‖ :=
            add_le_add (add_le_add (hr s) ha) hb
        _ = rbar + 2 * Φnorm * ‖θ‖ := by ring
    calc
      |rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ| * ‖featureRow Φ s‖
          ≤ (rbar + 2 * Φnorm * ‖θ‖) * Φnorm :=
            mul_le_mul h1 (hΦrow s) (norm_nonneg _) (by positivity)
      _ = 2 * Φnorm ^ 2 * ‖θ‖ + rbar * Φnorm := by ring
  induction k with
  | zero => exact memLp_const θ₀
  | succ k ih =>
    have hsucc : qfedTDIterate (N := N) Φ rμ γ Q θ₀ α (k + 1) =
        fun ω : QFedTDProbSpace N S Ωq ↦ qfedTDIterate Φ rμ γ Q θ₀ α k ω +
          α • aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) := rfl
    rw [hsucc]
    refine ih.add (MemLp.const_smul ?_ α)
    refine MemLp.const_smul ?_ ((N : ℝ)⁻¹)
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    have hg_eq (ω : QFedTDProbSpace N S Ωq) :
        tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) =
          prefixLocalTD Φ rμ γ Q θ₀ α k i (qfedTDStepSplit N k ω).1 := by
      rw [qfedTDIterate_eq_qfedTDPrefixIter]
      rfl
    have hg_meas_pre : Measurable (prefixLocalTD Φ rμ γ Q θ₀ α k i) :=
      measurable_prefixLocalTD Φ rμ γ hQ.measurable_uncurry θ₀ α k i
    have hg_memLp : MemLp (fun ω ↦ tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω)
        (obsAt rμ ω i k)) 2 μ := by
      have hmeas_g : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)) := by
        have heq_g : (fun ω : QFedTDProbSpace N S Ωq ↦
            tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)) =
            prefixLocalTD Φ rμ γ Q θ₀ α k i ∘ Prod.fst ∘ qfedTDStepSplit N k := funext hg_eq
        rw [heq_g]
        exact hg_meas_pre.comp (measurable_fst.comp (measurable_qfedTDStepSplit N k))
      refine memLp_of_le_linear_norm hmeas_g.aestronglyMeasurable
        (ih.const_smul (2 * Φnorm ^ 2 : ℝ)) (rbar * Φnorm) fun ω ↦ ?_
      rw [obsAt_def]
      simpa [Real.norm_eq_abs, norm_smul,
        abs_of_nonneg (show 0 ≤ 2 * Φnorm ^ 2 by positivity)] using
        htd_bound (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (ω.1 i k) (ω.1 i (k + 1))
    have hq_memLp := memLp_stepSplit_erasure_quant_sub Pμ hP s₀ hQ hp0 hp1 k i
      (prefixLocalTD Φ rμ γ Q θ₀ α k i) hg_meas_pre _ hg_eq hg_memLp
    have heq_tot :
        (fun ω ↦ erasureIndicator (ω.2.2 k i) •
          Q (tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)) (ω.2.1 k i)) =
        fun ω ↦ erasureIndicator (ω.2.2 k i) •
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) +
        erasureIndicator (ω.2.2 k i) •
          (Q (tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)) (ω.2.1 k i) -
            tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)) := by
      funext ω
      rw [← smul_add, add_sub_cancel]
    rw [heq_tot]
    exact MemLp.add (memLp_erasureIndicator_smul hg_memLp k i) hq_memLp

/-- Local TD direction `localTDAt Φ rμ γ Q θ₀ α ω i k` belongs to $L^2(\mathbb{P})$. -/
theorem memLp_localTDAt {N m : ℕ} {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (i : Fin N) :
    MemLp (fun ω ↦ localTDAt Φ rμ γ Q θ₀ α ω i k) 2
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  let rbar : ℝ := (Finset.univ : Finset S).sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun s ↦ |rμ s|)
  have hr (s : S) : |rμ s| ≤ rbar := Finset.le_sup' (fun s ↦ |rμ s|) (Finset.mem_univ s)
  have hθ := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hmeas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ localTDAt Φ rμ γ Q θ₀ α ω i k) := by
    have heq : (fun ω : QFedTDProbSpace N S Ωq ↦ localTDAt Φ rμ γ Q θ₀ α ω i k) =
        prefixLocalTD Φ rμ γ Q θ₀ α k i ∘ (fun ω ↦ (qfedTDStepSplit N k ω).1) := by
      funext ω
      dsimp only [Function.comp_apply, prefixLocalTD]
      rw [localTDAt_def, obsAt_def, qfedTDIterate_eq_qfedTDPrefixIter, qfedTDStepSplit_def]
      rfl
    rw [heq]
    exact (measurable_prefixLocalTD Φ rμ γ hQ.measurable_uncurry θ₀ α k i).comp
      (measurable_fst.comp (measurable_qfedTDStepSplit N k))
  refine memLp_of_le_linear_norm hmeas.aestronglyMeasurable
    (hθ.const_smul (2 : ℝ)) rbar fun ω ↦ ?_
  have hbd := norm_tdDir_le hΦ hγ₀ hγ₁ (qfedTDIterate Φ rμ γ Q θ₀ α k ω)
    (o := obsAt rμ ω i k) (hr (ω.1 i k))
  rw [localTDAt_def]
  simpa [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using hbd

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Composition of `steadyTDDir` with an $L^2$ iterate is in $L^2$. -/
theorem memLp_steadyTDDir_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {m : ℕ} {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (Pμ : Matrix S S ℝ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → ℝ)
    {θ : α → EuclideanSpace ℝ (Fin m)} (hθ : MemLp θ 2 μ) :
    MemLp (fun ω ↦ steadyTDDir Φ Pμ rμ γ π (θ ω)) 2 μ := by
  have hcont : Continuous (steadyTDDir Φ Pμ rμ γ π) := by
    have hfun : steadyTDDir Φ Pμ rμ γ π = fun θ ↦ ∑ s : S, π s • ∑ s' : S,
        Pμ s s' • ((rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ) •
          featureRow Φ s) := by
      funext θ
      rw [steadyTDDir_def]
      simp only [tdDir_def]
    rw [hfun]
    fun_prop
  let L : ℝ := ∑ s : S, |π s| * ∑ s' : S, |Pμ s s'| * 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun s' _ ↦ mul_nonneg (abs_nonneg _) zero_le_two)
  refine memLp_of_le_linear_norm (hcont.comp_aestronglyMeasurable hθ.aestronglyMeasurable)
    (hθ.const_smul (L : ℝ)) ‖steadyTDDir Φ Pμ rμ γ π 0‖ fun ω ↦ ?_
  have hsub : ‖steadyTDDir Φ Pμ rμ γ π (θ ω) - steadyTDDir Φ Pμ rμ γ π 0‖ ≤ L * ‖θ ω‖ := by
    rw [steadyTDDir_def, steadyTDDir_def, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ s : S, ‖π s • ∑ s' : S, Pμ s s' • tdDir Φ γ (θ ω) (s, rμ s, s') -
          π s • ∑ s' : S, Pμ s s' • tdDir Φ γ 0 (s, rμ s, s')‖
          = ∑ s : S, |π s| * ‖∑ s' : S, Pμ s s' •
              (tdDir Φ γ (θ ω) (s, rμ s, s') - tdDir Φ γ 0 (s, rμ s, s'))‖ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs]
            congr 2
            exact Finset.sum_congr rfl fun s' _ ↦ (smul_sub _ _ _).symm
      _ ≤ ∑ s : S, |π s| * ∑ s' : S, |Pμ s s'| * (2 * ‖θ ω‖) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
            have hlip := norm_tdDir_sub_le hΦ hγ₀ hγ₁ (θ ω) 0 (s, rμ s, s')
            rw [sub_zero] at hlip
            exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ = L * ‖θ ω‖ := by
            dsimp [L]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
  calc
    ‖steadyTDDir Φ Pμ rμ γ π (θ ω)‖
        = ‖(steadyTDDir Φ Pμ rμ γ π (θ ω) - steadyTDDir Φ Pμ rμ γ π 0) +
            steadyTDDir Φ Pμ rμ γ π 0‖ := by congr 1; abel
    _ ≤ ‖steadyTDDir Φ Pμ rμ γ π (θ ω) - steadyTDDir Φ Pμ rμ γ π 0‖ +
          ‖steadyTDDir Φ Pμ rμ γ π 0‖ := norm_add_le _ _
    _ ≤ L * ‖θ ω‖ + ‖steadyTDDir Φ Pμ rμ γ π 0‖ := add_le_add_left hsub _
    _ = ‖L • θ ω‖ + ‖steadyTDDir Φ Pμ rμ γ π 0‖ := by
          rw [norm_smul, Real.norm_of_nonneg hL_nn]

/-- Erasure-weighted steady-state direction `steadyFedDirAt` belongs to $L^2(\mathbb{P})$. -/
theorem memLp_steadyFedDirAt {N m : ℕ} {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    MemLp (fun ω ↦ steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k) 2
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  have hs := memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π
    (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
  refine MemLp.const_smul ?_ ((N : ℝ)⁻¹)
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  exact memLp_erasureIndicator_smul hs k i

/-- `MemLp 2` of the aggregated update direction `aggDirAt Φ rμ γ Q ω k (θ_k ω)` under
`qfedTDMeasure` (for any $\alpha \in \mathbb{R}$, including $\alpha = 0$). -/
theorem memLp_aggDirAt {N m : ℕ} {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    MemLp (fun ω ↦ aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)) 2
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  refine MemLp.const_smul ?_ ((N : ℝ)⁻¹)
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have hg_eq (ω : QFedTDProbSpace N S Ωq) :
      localTDAt Φ rμ γ Q θ₀ α ω i k =
        prefixLocalTD Φ rμ γ Q θ₀ α k i (qfedTDStepSplit N k ω).1 := by
    dsimp only [prefixLocalTD]
    rw [localTDAt_def, obsAt_def, qfedTDIterate_eq_qfedTDPrefixIter, qfedTDStepSplit_def]
    rfl
  have hloc := memLp_localTDAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i
  have hg_meas : Measurable (prefixLocalTD Φ rμ γ Q θ₀ α k i) :=
    measurable_prefixLocalTD Φ rμ γ hQ.measurable_uncurry θ₀ α k i
  have hq_memLp := memLp_stepSplit_erasure_quant_sub Pμ hP s₀ hQ hp0 hp1 k i
    (prefixLocalTD Φ rμ γ Q θ₀ α k i) hg_meas _ hg_eq hloc
  have heq :
      (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i) •
        Q (tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k)) (ω.2.1 k i)) =
      fun ω ↦ erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k +
        erasureIndicator (ω.2.2 k i) •
          (Q (localTDAt Φ rμ γ Q θ₀ α ω i k) (ω.2.1 k i) -
            localTDAt Φ rμ γ Q θ₀ α ω i k) := by
    funext ω
    rw [← localTDAt_def, ← smul_add, add_sub_cancel]
  rw [heq]
  exact MemLp.add (memLp_erasureIndicator_smul hloc k i) hq_memLp

end SquareIntegrability

end Papers.arxiv_2305_08104
