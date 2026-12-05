module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.OperatorCalculus
public import Papers.arxiv_2305_04144.IntervalBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Commutators and Trigonometric Commutativity Criteria (Propositions 1 and 2)

This module formalizes Propositions 1 and 2 from Section 3 (`\label{SecRepreBothLI}`) of Djinja,
Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms, together with
distinct-domain Fubini composition formulas and explicit $L^2(\mathbb{R})$ counterexamples showing
that Proposition 1 requires $Q_G$ rather than $Q_{G_A}$ and $Q_{G_B}$ when $G_A \neq G_B$.

## Main declarations

* `Papers.«arxiv-2305.04144».comp_distinct_domains`: distinct-domain Fubini composition formulas
  for `A ∘L B`, `B ∘L A`, and `A ∘L B - B ∘L A`.
* `Papers.«arxiv-2305.04144».prop1_repaired_pairingQ_G`,
  `Papers.«arxiv-2305.04144».prop1_same_domain`: repaired Proposition 1 with `pairingQ μ G` and
  its $G_A = G_B = G$ specialization (generalized to possibly zero operators).
* `Papers.«arxiv-2305.04144».prop1_counterexample_distinct_domains`: $L^2(\mathbb{R})$
  counterexamples to the printed `Q_{G_A}`, `Q_{G_B}` statements when $G_A \neq G_B$.
* `Papers.«arxiv-2305.04144».trigLeftFun`, `Papers.«arxiv-2305.04144».trigRightFun`,
  `Papers.«arxiv-2305.04144».trigFourOp`, `Papers.«arxiv-2305.04144».trigSigma1`,
  `Papers.«arxiv-2305.04144».trigSigma2`: four-term trigonometric integral operators and
  $\sigma_1, \sigma_2$ integrals.
* `Papers.«arxiv-2305.04144».pairingQ_trig_sin_sq`,
  `Papers.«arxiv-2305.04144».pairingQ_trig_cos_sq`,
  `Papers.«arxiv-2305.04144».pairingQ_trig_sin_cos_eq_zero`,
  `Papers.«arxiv-2305.04144».pairingQ_trig_sin_cos_eq_zero_iff`,
  `Papers.«arxiv-2305.04144».trigSigma1_nonneg`,
  `Papers.«arxiv-2305.04144».trigSigma2_nonneg`,
  `Papers.«arxiv-2305.04144».trigSigma2_pos`,
  `Papers.«arxiv-2305.04144».trigSigma1_pos`,
  `Papers.«arxiv-2305.04144».pairingQ_trigRight_trigLeft`: exact pairings, orthogonality
  equivalence, and positivity properties for the trigonometric basis on $[\alpha_1, \beta_1]$.
* `Papers.«arxiv-2305.04144».prop2_commutator_eq`,
  `Papers.«arxiv-2305.04144».prop2_commute_iff`: Proposition 2 commutator formula and parameter
  commutativity characterization (deriving $\sigma_2 > 0$ automatically from $\alpha_1 < \beta_1$
  via `trigSigma2_pos` and omitting the unused parameter $\delta$).

## Source correspondence

* Section 3 (`\label{PropSimilarthmBothIntOpGensepKernellsCommutativityCommutator}`):
  `comp_distinct_domains`, `prop1_repaired_pairingQ_G`, `prop1_same_domain`,
  `prop1_counterexample_distinct_domains`.
* Section 3 (`\label{PropositionCommutatorZeroFourSequenceCond}`):
  `trigFourOp`, `trigSigma1`, `trigSigma2`, `prop2_commutator_eq`, `prop2_commute_iff`.

## Formalization notes

* In Proposition 1 (`\label{PropSimilarthmBothIntOpGensepKernellsCommutativityCommutator}`), $A$ and
  $B$ integrate over $G = G_A \cap G_B$, yet items 1–3 write $Q_{G_A}(b_k, c_m)$ and
  $Q_{G_B}(e_k, a_{i_1})$ instead of $Q_G(b_k, c_m)$ and $Q_G(e_k, a_{i_1})$, failing on
  $L^2(\mathbb{R})$ when $G_A \neq G_B$ (`prop1_counterexample_distinct_domains`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

/-! ### Proposition 1: Distinct-domain composition and counterexamples -/

section PropositionOne

/-- Distinct-domain Fubini composition formulas for `A ∘L B`, `B ∘L A`, and `A ∘L B - B ∘L A`
when `A` integrates over `G_A` and `B` integrates over `G_B`. -/
theorem comp_distinct_domains {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (G_A G_B : Set X)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) (x : Lp ℝ p μ) :
    (((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      (fun t ↦ ∫ s in G_B,
        (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G_A (bB k) (cA m) * eB k s) * x s ∂μ) ∧
    (((sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      (fun t ↦ ∫ s in G_A,
        (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ s) * x s ∂μ) ∧
    ((((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB -
        sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun t ↦
        (∫ s in G_B,
          (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G_A (bB k) (cA m) * eB k s) * x s ∂μ) -
        (∫ s in G_A,
          (∑ k : ιB, ∑ i₁ : ιA,
            bB k t * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ s) * x s ∂μ)) := by
  have hAB : (((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun t ↦ ∫ s in G_B,
        (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G_A (bB k) (cA m) * eB k s) * x s ∂μ := by
    filter_upwards [coeFn_sepIntOp_comp haA hcA hbB heB x] with t ht
    rw [ht, pairingQ_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Finset.sum_comm]
    simp_rw [pairingQ_comm μ G_A (cA _) (bB _)]
  have hBA : (((sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun t ↦ ∫ s in G_A,
        (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ s) * x s ∂μ := by
    filter_upwards [coeFn_sepIntOp_comp hbB heB haA hcA x] with t ht
    rw [ht, pairingQ_def]
  have hsub : ((((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB -
      sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) x : Lp ℝ p μ) : X → ℝ)) =ᵐ[μ] fun t ↦
      (∫ s in G_B,
        (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G_A (bB k) (cA m) * eB k s) * x s ∂μ) -
      (∫ s in G_A,
        (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ s) * x s ∂μ) := by
    filter_upwards [Lp.coeFn_sub ((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB) x)
      ((sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) x), hAB, hBA] with t h1 h2 h3
    change ((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB) x -
      (sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) x : Lp ℝ p μ) t = _
    rw [h1, Pi.sub_apply, h2, h3]
  exact ⟨hAB, hBA, hsub⟩

/-- Repaired Proposition 1: when `A` and `B` integrate over `G`, the composition and commutator
formulas hold with `pairingQ μ G`. -/
theorem prop1_repaired_pairingQ_G {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (G : Set X)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    (((sepIntOp G haA hcA ∘L sepIntOp G hbB heB) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      (fun t ↦ ∫ s in G,
        (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m) * eB k s) * x s ∂μ) ∧
    (((sepIntOp G hbB heB ∘L sepIntOp G haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      (fun t ↦ ∫ s in G,
        (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G (eB k) (aA i₁) * cA i₁ s) * x s ∂μ) ∧
    ((((sepIntOp G haA hcA ∘L sepIntOp G hbB heB -
        sepIntOp G hbB heB ∘L sepIntOp G haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun t ↦ ∫ s in G,
        ((∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m) * eB k s) -
          (∑ k : ιB, ∑ i₁ : ιA,
            bB k t * pairingQ μ G (eB k) (aA i₁) * cA i₁ s)) * x s ∂μ) := by
  obtain ⟨hAB, hBA, hsub⟩ := comp_distinct_domains G G haA hcA hbB heB x
  refine ⟨hAB, hBA, hsub.mono fun t ht ↦ ?_⟩
  rw [ht]
  have hint1 : IntegrableOn
      (fun s ↦ (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m) * eB k s) * x s) G μ := by
    have hsw : (fun s ↦ (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m) * eB k s) * x s) =
        fun s ↦ ∑ k : ιB, (∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m)) * (eB k s * x s) := by
      ext s; simp_rw [Finset.sum_mul, mul_assoc]
    rw [hsw]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      (pairingQ_integrableOn_lp μ G (heB k) x).const_mul _
  have hint2 : IntegrableOn
      (fun s ↦ (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G (eB k) (aA i₁) * cA i₁ s) * x s)
      G μ := by
    have hsw : (fun s ↦ (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G (eB k) (aA i₁) * cA i₁ s) *
          x s) =
        fun s ↦ ∑ i₁ : ιA, (∑ k : ιB, bB k t * pairingQ μ G (eB k) (aA i₁)) *
          (cA i₁ s * x s) := by
      ext s; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
    rw [hsw]
    exact integrable_finsetSum Finset.univ fun i₁ _ ↦
      (pairingQ_integrableOn_lp μ G (hcA i₁) x).const_mul _
  have hsub_int := integral_sub hint1 hint2
  dsimp only at hsub_int ⊢
  rw [← hsub_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)

/-- Same-domain specialization of Proposition 1 (`G_A = G_B = G`), where
`Q_{G_A} = Q_{G_B} = Q_G`. -/
theorem prop1_same_domain {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (G : Set X)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    (((sepIntOp G haA hcA ∘L sepIntOp G hbB heB) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      (fun t ↦ ∫ s in G,
        (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m) * eB k s) * x s ∂μ) ∧
    (((sepIntOp G hbB heB ∘L sepIntOp G haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      (fun t ↦ ∫ s in G,
        (∑ k : ιB, ∑ i₁ : ιA, bB k t * pairingQ μ G (eB k) (aA i₁) * cA i₁ s) * x s ∂μ) ∧
    ((((sepIntOp G haA hcA ∘L sepIntOp G hbB heB -
        sepIntOp G hbB heB ∘L sepIntOp G haA hcA) x : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun t ↦ ∫ s in G,
        ((∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G (bB k) (cA m) * eB k s) -
          (∑ k : ιB, ∑ i₁ : ιA,
            bB k t * pairingQ μ G (eB k) (aA i₁) * cA i₁ s)) * x s ∂μ) :=
  prop1_repaired_pairingQ_G G haA hcA hbB heB x

private theorem pairingQ_Icc_ind_ind (a b c d : ℝ) (hac : max a c ≤ min b d) :
    pairingQ volume (Set.Icc a b)
      ((Set.Icc c d).indicator (fun _ ↦ (1 : ℝ)))
      ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) = min b d - max a c := by
  rw [pairingQ_def]
  have hfn : (fun t ↦ (Set.Icc c d).indicator (fun _ ↦ (1 : ℝ)) t *
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) t) =
      (Set.Icc (max a c) (min b d)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases h1 : t ∈ Set.Icc a b <;> by_cases h2 : t ∈ Set.Icc c d <;>
      simp_all [Set.mem_Icc, le_min_iff, max_le_iff]
  rw [hfn, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (le_max_left a c) (min_le_left b d)),
    setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hac), smul_eq_mul, mul_one]

private theorem ae_eq_zero_Icc_absurd {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ}
    (h0 : f =ᵐ[volume] 0) (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = c) : False := by
  have hnull : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun t ht ↦ by simp [h1 t ht, hc]) (ae_iff.mp h0)
  rw [Real.volume_Icc] at hnull
  exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hnull

private theorem int_Icc01_sub_eq {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (x : Lp ℝ 2 (volume : Measure ℝ))
    (hfx : ∫ s in Set.Icc (0 : ℝ) 1, f s * x s ∂volume = 1)
    (hgx : ∫ s in Set.Icc (0 : ℝ) 1, g s * x s ∂volume = 1) (α β : ℝ) :
    ∫ s in Set.Icc (0 : ℝ) 1, (α * f s - β * g s) * x s ∂volume = α - β := by
  have hfn : (fun s ↦ (α * f s - β * g s) * x s) =
      fun s ↦ α * (f s * x s) - β * (g s * x s) := by ext s; ring
  rw [hfn, integral_sub ((pairingQ_integrableOn_lp volume (Set.Icc 0 1) hf x).const_mul _)
    ((pairingQ_integrableOn_lp volume (Set.Icc 0 1) hg x).const_mul _),
    integral_const_mul, integral_const_mul, hfx, hgx, mul_one, mul_one]

/-- Counterexamples to Proposition 1 on `Lp ℝ 2 volume` when `G_A ≠ G_B`: with
`G_A = Set.Icc 0 2`, `G_B = Set.Icc 0 1`, `G = G_A ∩ G_B = Set.Icc 0 1` (and symmetrically
`G_A = Set.Icc 0 1`, `G_B = Set.Icc 0 2`), there exist nonzero operators `A, B` integrated over `G`
for which the `Q_{G_A}` and `Q_{G_B}` formulas fail. -/
theorem prop1_counterexample_distinct_domains :
    (∃ (a c b e : Unit → ℝ → ℝ)
        (ha : ∀ i, MemLp (a i) 2 volume)
        (hc : ∀ i, MemLp (c i) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (hb : ∀ j, MemLp (b j) 2 volume)
        (he : ∀ j, MemLp (e j) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))),
      let G_A := Set.Icc (0 : ℝ) 2
      let G_B := Set.Icc (0 : ℝ) 1
      let G := Set.Icc (0 : ℝ) 1
      let A := sepIntOp (q := 2) G ha hc
      let B := sepIntOp (q := 2) G hb he
      G = G_A ∩ G_B ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (¬ ∀ x : Lp ℝ 2 (volume : Measure ℝ),
        ((A ∘L B) x : ℝ → ℝ) =ᵐ[volume] fun t ↦ ∫ s in G,
          (∑ k : Unit, ∑ m : Unit,
            a m t * pairingQ volume G_A (b k) (c m) * e k s) * x s ∂volume) ∧
      (¬ ∀ x : Lp ℝ 2 (volume : Measure ℝ),
        (((A ∘L B - B ∘L A) x : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
          fun t ↦ ∫ s in G,
            ((∑ k : Unit, ∑ m : Unit,
                a m t * pairingQ volume G_A (b k) (c m) * e k s) -
              (∑ k : Unit, ∑ i₁ : Unit,
                b k t * pairingQ volume G_B (e k) (a i₁) * c i₁ s)) * x s ∂volume)) ∧
    (∃ (a c b e : Unit → ℝ → ℝ)
        (ha : ∀ i, MemLp (a i) 2 volume)
        (hc : ∀ i, MemLp (c i) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (hb : ∀ j, MemLp (b j) 2 volume)
        (he : ∀ j, MemLp (e j) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))),
      let G_A := Set.Icc (0 : ℝ) 1
      let G_B := Set.Icc (0 : ℝ) 2
      let G := Set.Icc (0 : ℝ) 1
      let A := sepIntOp (q := 2) G ha hc
      let B := sepIntOp (q := 2) G hb he
      G = G_A ∩ G_B ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (¬ ∀ x : Lp ℝ 2 (volume : Measure ℝ),
        ((B ∘L A) x : ℝ → ℝ) =ᵐ[volume] fun t ↦ ∫ s in G,
          (∑ k : Unit, ∑ i₁ : Unit,
            b k t * pairingQ volume G_B (e k) (a i₁) * c i₁ s) * x s ∂volume) ∧
      (¬ ∀ x : Lp ℝ 2 (volume : Measure ℝ),
        (((A ∘L B - B ∘L A) x : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
          fun t ↦ ∫ s in G,
            ((∑ k : Unit, ∑ m : Unit,
                a m t * pairingQ volume G_A (b k) (c m) * e k s) -
              (∑ k : Unit, ∑ i₁ : Unit,
                b k t * pairingQ volume G_B (e k) (a i₁) * c i₁ s)) * x s ∂volume)) := by
  let ind01 : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  let ind02 : ℝ → ℝ := (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ 1)
  have hmem01 : MemLp ind01 2 volume := memLp_indicator_of_continuousOn_Icc continuousOn_const 2
  have hmem02 : MemLp ind02 2 volume := memLp_indicator_of_continuousOn_Icc continuousOn_const 2
  have hμ01 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let x0 : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ01 (1 : ℝ)
  have hx0_ae : (x0 : ℝ → ℝ) =ᵐ[volume] ind01 := indicatorConstLp_coeFn
  have hq01_01 : pairingQ volume (Set.Icc 0 1) ind01 ind01 = 1 := by
    simpa using pairingQ_Icc_ind_ind 0 1 0 1 (by norm_num)
  have hq01_02 : pairingQ volume (Set.Icc 0 1) ind02 ind01 = 1 := by
    simpa using pairingQ_Icc_ind_ind 0 1 0 2 (by norm_num)
  have hq02_02 : pairingQ volume (Set.Icc 0 2) ind02 ind02 = 2 := by
    simpa using pairingQ_Icc_ind_ind 0 2 0 2 (by norm_num)
  have hq01_22 : pairingQ volume (Set.Icc 0 1) ind02 ind02 = 1 := by
    have hae : ind02 =ᵐ[volume.restrict (Set.Icc 0 1)] ind01 :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun s hs ↦ by
        simp [ind01, ind02, hs, Set.Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2) hs])
    rw [pairingQ_congr_ae_right volume (Set.Icc 0 1) ind02 hae]
    exact hq01_02
  have hint_x0 : ∀ f : ℝ → ℝ, (f = ind01 ∨ f = ind02) →
      ∫ s in Set.Icc (0 : ℝ) 1, f s * x0 s ∂volume = 1 := fun f hf ↦ by
    have hae : (fun s ↦ f s * x0 s) =ᵐ[volume.restrict (Set.Icc 0 1)] fun s ↦ f s * ind01 s :=
      (ae_restrict_of_ae hx0_ae).mono fun s hs ↦ by dsimp only; rw [hs]
    rw [integral_congr_ae hae, ← pairingQ_def]
    rcases hf with rfl | rfl <;> [exact hq01_01; exact hq01_02]
  have hop_ne : ∀ (a c : Unit → ℝ → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
      (hc : ∀ i, MemLp (c i) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))),
      (a () = ind01 ∨ a () = ind02) → (c () = ind01 ∨ c () = ind02) →
      sepIntOp (q := 2) (Set.Icc (0 : ℝ) 1) ha hc ≠ 0 := by
    intro a c ha hc ha_eq hc_eq hzero
    have hae : ((sepIntOp (q := 2) (Set.Icc (0 : ℝ) 1) ha hc x0 : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
        0 := by
      rw [hzero, zero_apply]; exact Lp.coeFn_zero ℝ 2 volume
    refine ae_eq_zero_Icc_absurd (f := a ()) one_ne_zero ?_ fun t ht ↦ ?_
    · filter_upwards [coeFn_sepIntOp_sum (q := 2) (Set.Icc (0 : ℝ) 1) ha hc x0, hae]
        with t ht hz
      rw [Fintype.sum_unique, pairingQ_def, hint_x0 (c default) hc_eq, mul_one] at ht
      exact ht.symm.trans hz
    · rcases ha_eq with h | h <;> rw [h]
      · simp [ind01, ht]
      · simp [ind02, Set.Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2) ht]
  have hinter1 : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 2 ∩ Set.Icc (0 : ℝ) 1 :=
    (Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right (by norm_num))).symm
  have hinter2 : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 2 :=
    (Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num))).symm
  refine ⟨⟨fun _ ↦ ind01, fun _ ↦ ind02, fun _ ↦ ind02, fun _ ↦ ind01,
    fun _ ↦ hmem01, fun _ ↦ hmem02.restrict _, fun _ ↦ hmem02, fun _ ↦ hmem01.restrict _, ?_⟩,
    ⟨fun _ ↦ ind02, fun _ ↦ ind01, fun _ ↦ ind01, fun _ ↦ ind02,
    fun _ ↦ hmem02, fun _ ↦ hmem01.restrict _, fun _ ↦ hmem01, fun _ ↦ hmem02.restrict _, ?_⟩⟩
  · dsimp only
    refine ⟨hinter1, hop_ne _ _ _ _ (Or.inl rfl) (Or.inr rfl),
      hop_ne _ _ _ _ (Or.inr rfl) (Or.inl rfl), fun hall ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨hAB, _, _⟩ := prop1_repaired_pairingQ_G (Set.Icc (0 : ℝ) 1)
        (fun _ : Unit ↦ hmem01) (fun _ : Unit ↦ hmem02.restrict _)
        (fun _ : Unit ↦ hmem02) (fun _ : Unit ↦ hmem01.restrict _) x0
      have hdiff : (fun t ↦ ind01 t - 2 * ind01 t) =ᵐ[volume] 0 := by
        filter_upwards [hAB, hall x0] with t ht1 ht2
        simp_rw [Fintype.sum_unique, hq01_22, mul_one, mul_assoc,
          integral_const_mul, hint_x0 ind01 (Or.inl rfl), mul_one] at ht1
        simp_rw [Fintype.sum_unique, hq02_02, mul_assoc,
          integral_const_mul, hint_x0 ind01 (Or.inl rfl), mul_one] at ht2
        have : ind01 t = ind01 t * 2 := ht1.symm.trans ht2
        simp only [Pi.zero_apply]; linarith
      exact ae_eq_zero_Icc_absurd (c := -1) (by norm_num) hdiff fun t ht ↦ by
        simp [ind01, ht]; ring
    · obtain ⟨_, _, hsub⟩ := prop1_repaired_pairingQ_G (Set.Icc (0 : ℝ) 1)
        (fun _ : Unit ↦ hmem01) (fun _ : Unit ↦ hmem02.restrict _)
        (fun _ : Unit ↦ hmem02) (fun _ : Unit ↦ hmem01.restrict _) x0
      have hdiff : (fun t ↦ -ind01 t) =ᵐ[volume] 0 := by
        filter_upwards [hsub, hall x0] with t ht1 ht2
        simp_rw [Fintype.sum_unique, hq01_22, hq01_01, mul_one] at ht1
        rw [int_Icc01_sub_eq (hmem01.restrict _) (hmem02.restrict _) x0
          (hint_x0 ind01 (Or.inl rfl)) (hint_x0 ind02 (Or.inr rfl))] at ht1
        simp_rw [Fintype.sum_unique, hq02_02, hq01_01, mul_one] at ht2
        have h2 : ∫ s in Set.Icc (0 : ℝ) 1,
            (ind01 t * 2 * ind01 s - ind02 t * ind02 s) * x0 s ∂volume =
            2 * ind01 t - ind02 t := by
          have hfn : (fun s ↦ (ind01 t * 2 * ind01 s - ind02 t * ind02 s) * x0 s) =
              fun s ↦ ((2 * ind01 t) * ind01 s - (1 * ind02 t) * ind02 s) * x0 s := by
            ext s; ring
          rw [hfn, int_Icc01_sub_eq (hmem01.restrict _) (hmem02.restrict _) x0
            (hint_x0 ind01 (Or.inl rfl)) (hint_x0 ind02 (Or.inr rfl))]; ring
        rw [h2] at ht2
        have : ind01 t - ind02 t = 2 * ind01 t - ind02 t := ht1.symm.trans ht2
        simp only [Pi.zero_apply]; linarith
      exact ae_eq_zero_Icc_absurd (c := -1) (by norm_num) hdiff fun t ht ↦ by simp [ind01, ht]
  · dsimp only
    refine ⟨hinter2, hop_ne _ _ _ _ (Or.inr rfl) (Or.inl rfl),
      hop_ne _ _ _ _ (Or.inl rfl) (Or.inr rfl), fun hall ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨_, hBA, _⟩ := prop1_repaired_pairingQ_G (Set.Icc (0 : ℝ) 1)
        (fun _ : Unit ↦ hmem02) (fun _ : Unit ↦ hmem01.restrict _)
        (fun _ : Unit ↦ hmem01) (fun _ : Unit ↦ hmem02.restrict _) x0
      have hdiff : (fun t ↦ ind01 t - 2 * ind01 t) =ᵐ[volume] 0 := by
        filter_upwards [hBA, hall x0] with t ht1 ht2
        simp_rw [Fintype.sum_unique, hq01_22, mul_one, mul_assoc,
          integral_const_mul, hint_x0 ind01 (Or.inl rfl), mul_one] at ht1
        simp_rw [Fintype.sum_unique, hq02_02, mul_assoc,
          integral_const_mul, hint_x0 ind01 (Or.inl rfl), mul_one] at ht2
        have : ind01 t = ind01 t * 2 := ht1.symm.trans ht2
        simp only [Pi.zero_apply]; linarith
      exact ae_eq_zero_Icc_absurd (c := -1) (by norm_num) hdiff fun t ht ↦ by
        simp [ind01, ht]; ring
    · obtain ⟨_, _, hsub⟩ := prop1_repaired_pairingQ_G (Set.Icc (0 : ℝ) 1)
        (fun _ : Unit ↦ hmem02) (fun _ : Unit ↦ hmem01.restrict _)
        (fun _ : Unit ↦ hmem01) (fun _ : Unit ↦ hmem02.restrict _) x0
      have hdiff : (fun t ↦ ind01 t) =ᵐ[volume] 0 := by
        filter_upwards [hsub, hall x0] with t ht1 ht2
        simp_rw [Fintype.sum_unique, hq01_01, hq01_22, mul_one] at ht1
        rw [int_Icc01_sub_eq (hmem02.restrict _) (hmem01.restrict _) x0
          (hint_x0 ind02 (Or.inr rfl)) (hint_x0 ind01 (Or.inl rfl))] at ht1
        simp_rw [Fintype.sum_unique, hq01_01, hq02_02, mul_one] at ht2
        have h2 : ∫ s in Set.Icc (0 : ℝ) 1,
            (ind02 t * ind02 s - ind01 t * 2 * ind01 s) * x0 s ∂volume =
            ind02 t - 2 * ind01 t := by
          have hfn : (fun s ↦ (ind02 t * ind02 s - ind01 t * 2 * ind01 s) * x0 s) =
              fun s ↦ ((1 * ind02 t) * ind02 s - (2 * ind01 t) * ind01 s) * x0 s := by
            ext s; ring
          rw [hfn, int_Icc01_sub_eq (hmem02.restrict _) (hmem01.restrict _) x0
            (hint_x0 ind02 (Or.inr rfl)) (hint_x0 ind01 (Or.inl rfl))]; ring
        rw [h2] at ht2
        have : ind02 t - ind01 t = ind02 t - 2 * ind01 t := ht1.symm.trans ht2
        simp only [Pi.zero_apply]; linarith
      exact ae_eq_zero_Icc_absurd one_ne_zero hdiff fun t ht ↦ by simp [ind01, ht]

end PropositionOne

/-! ### Proposition 2: 4-term trigonometric commutator and commutativity criterion -/

section PropositionTwo

/-- Left kernel factors for the four-term trigonometric operator on `[α, β]`. -/
def trigLeftFun (α β ω : ℝ) (θ : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t *
    (θ i * if i.1 % 2 = 0 then Real.sin (ω * t) else Real.cos (ω * t))

/-- Definitional unfolding lemma for `trigLeftFun`. -/
theorem trigLeftFun_def (α β ω : ℝ) (θ : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    trigLeftFun α β ω θ i t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        (θ i * if i.1 % 2 = 0 then Real.sin (ω * t) else Real.cos (ω * t)) := by
  rfl

/-- Right kernel factors for the four-term trigonometric operator. -/
def trigRightFun (ω : ℝ) (i : Fin 4) (s : ℝ) : ℝ :=
  if i.1 < 2 then Real.cos (ω * s) else Real.sin (ω * s)

/-- Definitional unfolding lemma for `trigRightFun`. -/
theorem trigRightFun_def (ω : ℝ) (i : Fin 4) (s : ℝ) :
    trigRightFun ω i s = if i.1 < 2 then Real.cos (ω * s) else Real.sin (ω * s) := by
  rfl

/-- `trigLeftFun α β ω θ i` belongs to `L^p(ℝ, volume)` for every exponent `p`. -/
theorem trigLeftFun_memLp (p : ℝ≥0∞) (α β ω : ℝ) (θ : Fin 4 → ℝ) (i : Fin 4) :
    MemLp (trigLeftFun α β ω θ i) p volume := by
  rw [funext (trigLeftFun_def α β ω θ i)]
  refine memLp_indicator_mul_of_continuousOn_Icc (Continuous.continuousOn ?_) p
  by_cases h : i.1 % 2 = 0
  · simp only [h, ite_true]; fun_prop
  · simp only [h, ite_false]; fun_prop

/-- `trigRightFun ω i` belongs to `L^q(volume.restrict [α₁, β₁])` for every exponent `q`. -/
theorem trigRightFun_memLp (q : ℝ≥0∞) (α₁ β₁ ω : ℝ) (i : Fin 4) :
    MemLp (trigRightFun ω i) q (volume.restrict (Set.Icc α₁ β₁)) := by
  rw [funext (trigRightFun_def ω i)]
  refine memLp_of_continuousOn_Icc (Continuous.continuousOn ?_) q
  by_cases h : i.1 < 2
  · simp only [h, ite_true]; fun_prop
  · simp only [h, ite_false]; fun_prop

/-- Four-term trigonometric separable integral operator on `Lp ℝ p volume`. -/
def trigFourOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ ω : ℝ) (θ : Fin 4 → ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp (Set.Icc α₁ β₁) (a := trigLeftFun α β ω θ) (c := trigRightFun ω)
    (trigLeftFun_memLp p α β ω θ) (trigRightFun_memLp q α₁ β₁ ω)

/-- Definitional unfolding lemma for `trigFourOp`. -/
theorem trigFourOp_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ ω : ℝ) (θ : Fin 4 → ℝ) :
    trigFourOp p q α β α₁ β₁ ω θ =
      sepIntOp (Set.Icc α₁ β₁) (a := trigLeftFun α β ω θ) (c := trigRightFun ω)
        (trigLeftFun_memLp p α β ω θ) (trigRightFun_memLp q α₁ β₁ ω) := by
  rfl

/-- Integral `∫ s in α₁..β₁, (sin (ω * s))^2 ds` in Proposition 2. -/
def trigSigma1 (α₁ β₁ ω : ℝ) : ℝ :=
  if ω = 0 then 0
  else (β₁ - α₁) / 2 - Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω)

/-- Integral `∫ s in α₁..β₁, (cos (ω * s))^2 ds` in Proposition 2. -/
def trigSigma2 (α₁ β₁ ω : ℝ) : ℝ :=
  if ω = 0 then β₁ - α₁
  else (β₁ - α₁) / 2 + Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω)

/-- Definitional unfolding lemma for `trigSigma1`. -/
theorem trigSigma1_def (α₁ β₁ ω : ℝ) :
    trigSigma1 α₁ β₁ ω =
      if ω = 0 then 0
      else (β₁ - α₁) / 2 - Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω) := by
  rfl

/-- Definitional unfolding lemma for `trigSigma2`. -/
theorem trigSigma2_def (α₁ β₁ ω : ℝ) :
    trigSigma2 α₁ β₁ ω =
      if ω = 0 then β₁ - α₁
      else (β₁ - α₁) / 2 + Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω) := by
  rfl

/-- Sum identity `trigSigma1 α₁ β₁ ω + trigSigma2 α₁ β₁ ω = β₁ - α₁`. -/
theorem trigSigma1_add_trigSigma2 (α₁ β₁ ω : ℝ) :
    trigSigma1 α₁ β₁ ω + trigSigma2 α₁ β₁ ω = β₁ - α₁ := by
  rw [trigSigma1_def, trigSigma2_def]; split_ifs <;> ring

/-- Evaluation of `pairingQ volume (Set.Icc α₁ β₁) (sin (ω * ·)) (sin (ω * ·))` for `α₁ ≤ β₁`. -/
theorem pairingQ_trig_sin_sq {α₁ β₁ : ℝ} (hαβ : α₁ ≤ β₁) (ω : ℝ) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) (fun s ↦ Real.sin (ω * s)) =
      trigSigma1 α₁ β₁ ω := by
  have hsin_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  by_cases hω : ω = 0
  · simp [pairingQ_def, trigSigma1_def, hω]
  · have hderiv : ∀ s : ℝ,
        HasDerivAt (fun x ↦ x / 2 - Real.sin (2 * ω * x) / (4 * ω))
          (Real.sin (ω * s) * Real.sin (ω * s)) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * ω)
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * ω * x) / (4 * ω))
          (Real.cos (2 * ω * s) * (2 * ω) / (4 * ω)) s :=
        ((Real.hasDerivAt_sin (2 * ω * s)).comp s h2).div_const (4 * ω)
      convert h1.sub h3 using 1
      have hcos : Real.cos (2 * ω * s) = 1 - 2 * Real.sin (ω * s) ^ 2 := by
        have h2m := Real.cos_two_mul (ω * s)
        have hsq := Real.sin_sq_add_cos_sq (ω * s)
        rw [show 2 * ω * s = 2 * (ω * s) by ring, h2m]; linarith
      rw [hcos]; field_simp; ring
    rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((hsin_cont.mul hsin_cont).intervalIntegrable α₁ β₁),
      trigSigma1_def]
    split_ifs
    have hsin : Real.sin (2 * ω * β₁) - Real.sin (2 * ω * α₁) =
        2 * Real.sin (ω * (β₁ - α₁)) * Real.cos (ω * (α₁ + β₁)) := by
      rw [Real.sin_sub_sin, show (2 * ω * β₁ - 2 * ω * α₁) / 2 = ω * (β₁ - α₁) by ring,
        show (2 * ω * β₁ + 2 * ω * α₁) / 2 = ω * (α₁ + β₁) by ring]
    calc β₁ / 2 - Real.sin (2 * ω * β₁) / (4 * ω) - (α₁ / 2 - Real.sin (2 * ω * α₁) / (4 * ω))
        = (β₁ - α₁) / 2 - (Real.sin (2 * ω * β₁) - Real.sin (2 * ω * α₁)) / (4 * ω) := by ring
      _ = (β₁ - α₁) / 2 -
            (2 * Real.sin (ω * (β₁ - α₁)) * Real.cos (ω * (α₁ + β₁))) / (4 * ω) := by rw [hsin]
      _ = (β₁ - α₁) / 2 - Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω) := by
            field_simp; ring

/-- Evaluation of `pairingQ volume (Set.Icc α₁ β₁) (cos (ω * ·)) (cos (ω * ·))` for `α₁ ≤ β₁`. -/
theorem pairingQ_trig_cos_sq {α₁ β₁ : ℝ} (hαβ : α₁ ≤ β₁) (ω : ℝ) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) (fun s ↦ Real.cos (ω * s)) =
      trigSigma2 α₁ β₁ ω := by
  have hsin_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos_cont : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.sin (ω * s) * Real.sin (ω * s))
      (Set.Icc α₁ β₁) volume :=
    (hsin_cont.mul hsin_cont).integrableOn_Icc
  have h2 : IntegrableOn (fun s : ℝ ↦ Real.cos (ω * s) * Real.cos (ω * s))
      (Set.Icc α₁ β₁) volume :=
    (hcos_cont.mul hcos_cont).integrableOn_Icc
  have hsum :
      pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) (fun s ↦ Real.sin (ω * s)) +
        pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) (fun s ↦ Real.cos (ω * s)) =
        β₁ - α₁ := by
    rw [pairingQ_def, pairingQ_def, ← integral_add h1 h2]
    have hone :
        (fun s ↦ Real.sin (ω * s) * Real.sin (ω * s) + Real.cos (ω * s) * Real.cos (ω * s)) =
          fun _ ↦ (1 : ℝ) := funext fun s ↦ by
      simpa [sq] using Real.sin_sq_add_cos_sq (ω * s)
    rw [hone, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ), smul_eq_mul, mul_one]
  linarith [pairingQ_trig_sin_sq hαβ ω, trigSigma1_add_trigSigma2 α₁ β₁ ω]

/-- Orthogonality of `sin (ω * ·)` and `cos (ω * ·)` on `[α₁, β₁]` when
`(ω / π) * (β₁ - α₁) ∈ ℤ` or `(ω / π) * (β₁ + α₁) ∈ ℤ`. -/
theorem pairingQ_trig_sin_cos_eq_zero (α₁ β₁ ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k)) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) (fun s ↦ Real.cos (ω * s)) = 0 := by
  have hsc_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s) * Real.cos (ω * s)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  by_cases hαβ : α₁ ≤ β₁
  · by_cases hω0 : ω = 0
    · simp [pairingQ_def, hω0]
    · have hderiv : ∀ s : ℝ,
          HasDerivAt (fun x ↦ -Real.cos (2 * ω * x) / (4 * ω))
            (Real.sin (ω * s) * Real.cos (ω * s)) s := by
        intro s
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * ω)
        have h3 : HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * ω * x) / (4 * ω))
            (-(-Real.sin (2 * ω * s) * (2 * ω)) / (4 * ω)) s :=
          ((Real.hasDerivAt_cos (2 * ω * s)).comp s h2).neg.div_const (4 * ω)
        convert h3 using 1
        have hsin : Real.sin (2 * ω * s) = 2 * Real.sin (ω * s) * Real.cos (ω * s) := by
          rw [show 2 * ω * s = 2 * (ω * s) by ring, Real.sin_two_mul]
        rw [hsin]; field_simp; ring
      rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hsc_cont.intervalIntegrable α₁ β₁)]
      have hcos : Real.cos (2 * ω * α₁) - Real.cos (2 * ω * β₁) =
          2 * Real.sin (ω * (β₁ + α₁)) * Real.sin (ω * (β₁ - α₁)) := by
        rw [Real.cos_sub_cos]
        have ha1 : (2 * ω * α₁ + 2 * ω * β₁) / 2 = ω * (β₁ + α₁) := by ring
        have ha2 : (2 * ω * α₁ - 2 * ω * β₁) / 2 = -(ω * (β₁ - α₁)) := by ring
        rw [ha1, ha2, Real.sin_neg]; ring
      have hprod0 : Real.sin (ω * (β₁ + α₁)) * Real.sin (ω * (β₁ - α₁)) = 0 := by
        rcases hω with ⟨k, hk⟩ | ⟨k, hk⟩
        · have harg : ω * (β₁ - α₁) = k * Real.pi := by
            field_simp [Real.pi_ne_zero] at hk ⊢; linarith
          rw [harg, Real.sin_int_mul_pi, mul_zero]
        · have harg : ω * (β₁ + α₁) = k * Real.pi := by
            field_simp [Real.pi_ne_zero] at hk ⊢; linarith
          rw [harg, Real.sin_int_mul_pi, zero_mul]
      calc -Real.cos (2 * ω * β₁) / (4 * ω) - -Real.cos (2 * ω * α₁) / (4 * ω)
          = (Real.cos (2 * ω * α₁) - Real.cos (2 * ω * β₁)) / (4 * ω) := by ring
        _ = (2 * (Real.sin (ω * (β₁ + α₁)) * Real.sin (ω * (β₁ - α₁)))) / (4 * ω) := by
              rw [hcos, mul_assoc]
        _ = 0 := by rw [hprod0, mul_zero, zero_div]
  · rw [pairingQ_def, Set.Icc_eq_empty_of_lt (not_le.mp hαβ), Measure.restrict_empty,
      integral_zero_measure]

/-- Exact orthogonality characterization on `[α₁, β₁]` (`α₁ < β₁`):
`∫ s in [α₁, β₁], sin (ω * s) * cos (ω * s) = 0` iff `(ω / π) * (β₁ - α₁) ∈ ℤ` or
`(ω / π) * (β₁ + α₁) ∈ ℤ`. -/
theorem pairingQ_trig_sin_cos_eq_zero_iff {α₁ β₁ : ℝ} (hαβ : α₁ < β₁) (ω : ℝ) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) (fun s ↦ Real.cos (ω * s)) = 0 ↔
      (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
        (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k) := by
  have hsc_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s) * Real.cos (ω * s)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  refine ⟨fun h0 ↦ ?_, pairingQ_trig_sin_cos_eq_zero α₁ β₁ ω⟩
  by_cases hω0 : ω = 0
  · exact Or.inl ⟨0, by simp [hω0]⟩
  · have hderiv : ∀ s : ℝ,
        HasDerivAt (fun x ↦ -Real.cos (2 * ω * x) / (4 * ω))
          (Real.sin (ω * s) * Real.cos (ω * s)) s := by
      intro s
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * ω)
      have h3 : HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * ω * x) / (4 * ω))
          (-(-Real.sin (2 * ω * s) * (2 * ω)) / (4 * ω)) s :=
        ((Real.hasDerivAt_cos (2 * ω * s)).comp s h2).neg.div_const (4 * ω)
      convert h3 using 1
      have hsin : Real.sin (2 * ω * s) = 2 * Real.sin (ω * s) * Real.cos (ω * s) := by
        rw [show 2 * ω * s = 2 * (ω * s) by ring, Real.sin_two_mul]
      rw [hsin]; field_simp; ring
    rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hsc_cont.intervalIntegrable α₁ β₁)] at h0
    have hcos : Real.cos (2 * ω * α₁) - Real.cos (2 * ω * β₁) =
        2 * Real.sin (ω * (β₁ + α₁)) * Real.sin (ω * (β₁ - α₁)) := by
      rw [Real.cos_sub_cos]
      have ha1 : (2 * ω * α₁ + 2 * ω * β₁) / 2 = ω * (β₁ + α₁) := by ring
      have ha2 : (2 * ω * α₁ - 2 * ω * β₁) / 2 = -(ω * (β₁ - α₁)) := by ring
      rw [ha1, ha2, Real.sin_neg]; ring
    have h4ω : 4 * ω ≠ 0 := mul_ne_zero (by norm_num) hω0
    have hdiff0 : Real.cos (2 * ω * α₁) - Real.cos (2 * ω * β₁) = 0 := by
      have h0' : (Real.cos (2 * ω * α₁) - Real.cos (2 * ω * β₁)) / (4 * ω) = 0 := by
        linear_combination h0
      exact (div_eq_zero_iff.mp h0').resolve_right h4ω
    rw [hcos] at hdiff0
    have hprod0 : Real.sin (ω * (β₁ + α₁)) * Real.sin (ω * (β₁ - α₁)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with hs_sum | hs_diff
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs_sum
      refine Or.inr ⟨k, ?_⟩
      field_simp [Real.pi_ne_zero]; linarith
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs_diff
      refine Or.inl ⟨k, ?_⟩
      field_simp [Real.pi_ne_zero]; linarith

/-- Nonnegativity of `trigSigma1 α₁ β₁ ω` when `α₁ ≤ β₁`. -/
theorem trigSigma1_nonneg {α₁ β₁ : ℝ} (hαβ : α₁ ≤ β₁) (ω : ℝ) :
    0 ≤ trigSigma1 α₁ β₁ ω := by
  rw [← pairingQ_trig_sin_sq hαβ ω, pairingQ_def]
  exact setIntegral_nonneg measurableSet_Icc fun s _ ↦ mul_self_nonneg _

/-- Nonnegativity of `trigSigma2 α₁ β₁ ω` when `α₁ ≤ β₁`. -/
theorem trigSigma2_nonneg {α₁ β₁ : ℝ} (hαβ : α₁ ≤ β₁) (ω : ℝ) :
    0 ≤ trigSigma2 α₁ β₁ ω := by
  rw [← pairingQ_trig_cos_sq hαβ ω, pairingQ_def]
  exact setIntegral_nonneg measurableSet_Icc fun s _ ↦ mul_self_nonneg _

/-- Strict positivity of `trigSigma2 α₁ β₁ ω` on any non-degenerate interval `α₁ < β₁` for all
`ω : ℝ`. -/
theorem trigSigma2_pos {α₁ β₁ : ℝ} (hαβ : α₁ < β₁) (ω : ℝ) :
    0 < trigSigma2 α₁ β₁ ω := by
  refine lt_of_le_of_ne (trigSigma2_nonneg hαβ.le ω) fun h0 ↦ ?_
  have hcos_cont : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint0 : ∫ s in Set.Icc α₁ β₁, Real.cos (ω * s) * Real.cos (ω * s) ∂volume = 0 := by
    rw [← pairingQ_def, pairingQ_trig_cos_sq hαβ.le ω, ← h0]
  have hae : (fun s ↦ Real.cos (ω * s) * Real.cos (ω * s)) =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ mul_self_nonneg _)
      (hcos_cont.mul hcos_cont).integrableOn_Icc).mp hint0
  have hpt := ae_eq_zero_of_continuousOn_Icc hαβ (hcos_cont.mul hcos_cont).continuousOn hae
  by_cases hω : ω = 0
  · have hα := hpt α₁ (Set.left_mem_Icc.mpr hαβ.le)
    simp [hω] at hα
  · have hcos_ae : (fun s ↦ 0 * Real.sin (ω * s) + 1 * Real.cos (ω * s))
        =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsq := mul_self_eq_zero.mp (hpt s hs)
      simp [hsq]
    exact one_ne_zero (eq_zero_of_ae_sin_cos_eq_zero_on_Icc hαβ hω hcos_ae).2

/-- Strict positivity of `trigSigma1 α₁ β₁ ω` on any non-degenerate interval `α₁ < β₁` whenever
`ω ≠ 0`. -/
theorem trigSigma1_pos {α₁ β₁ : ℝ} (hαβ : α₁ < β₁) {ω : ℝ} (hω : ω ≠ 0) :
    0 < trigSigma1 α₁ β₁ ω := by
  refine lt_of_le_of_ne (trigSigma1_nonneg hαβ.le ω) fun h0 ↦ ?_
  have hsin_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hint0 : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.sin (ω * s) ∂volume = 0 := by
    rw [← pairingQ_def, pairingQ_trig_sin_sq hαβ.le ω, ← h0]
  have hae : (fun s ↦ Real.sin (ω * s) * Real.sin (ω * s)) =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ mul_self_nonneg _)
      (hsin_cont.mul hsin_cont).integrableOn_Icc).mp hint0
  have hpt := ae_eq_zero_of_continuousOn_Icc hαβ (hsin_cont.mul hsin_cont).continuousOn hae
  have hsin_ae : (fun s ↦ 1 * Real.sin (ω * s) + 0 * Real.cos (ω * s))
      =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsq := mul_self_eq_zero.mp (hpt s hs)
    simp [hsq]
  exact one_ne_zero (eq_zero_of_ae_sin_cos_eq_zero_on_Icc hαβ hω hsin_ae).1

/-- Exact pairing `pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i) (trigLeftFun α β ω θ j)`
under orthogonality of `sin (ω * ·)` and `cos (ω * ·)` on `[α₁, β₁]`. -/
theorem pairingQ_trigRight_trigLeft {α β α₁ β₁ : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θ : Fin 4 → ℝ) (i j : Fin 4) :
    pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i) (trigLeftFun α β ω θ j) =
      if i.1 < 2 then
        if j.1 % 2 = 0 then 0 else θ j * trigSigma2 α₁ β₁ ω
      else
        if j.1 % 2 = 0 then θ j * trigSigma1 α₁ β₁ ω else 0 := by
  have hsub : Set.Icc α₁ β₁ ⊆ Set.Icc α β := Set.Icc_subset_Icc hα hβ
  have hae_right : trigLeftFun α β ω θ j =ᵐ[volume.restrict (Set.Icc α₁ β₁)]
      θ j • (fun s ↦ if j.1 % 2 = 0 then Real.sin (ω * s) else Real.cos (ω * s)) := by
    change ∀ᵐ s ∂(volume.restrict (Set.Icc α₁ β₁)), _
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun s hs ↦ by
      rw [trigLeftFun_def]; simp [hsub hs]
  rw [pairingQ_congr_ae_right volume (Set.Icc α₁ β₁) _ hae_right, pairingQ_smul_right,
    funext (trigRightFun_def ω i)]
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 % 2 = 0
  · simp only [hi, hj, ↓reduceIte]
    rw [pairingQ_comm, pairingQ_trig_sin_cos_eq_zero α₁ β₁ ω hω, mul_zero]
  · simp only [hi, hj, ↓reduceIte, pairingQ_trig_cos_sq hαβ ω]
  · simp only [hi, hj, ↓reduceIte, pairingQ_trig_sin_sq hαβ ω]
  · simp only [hi, hj, ↓reduceIte, pairingQ_trig_sin_cos_eq_zero α₁ β₁ ω hω, mul_zero]

/-- Exact commutator formula for `trigFourOp` operators in Proposition 2. -/
theorem prop2_commutator_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ) (x : Lp ℝ p volume) :
    (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
        trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
        Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          (((θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
              θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω) *
              Real.sin (ω * t) * Real.cos (ω * s)) +
            ((θB 0 * θA 3 - θA 0 * θB 3) * trigSigma1 α₁ β₁ ω *
              Real.cos (ω * t) * Real.cos (ω * s)) +
            ((θA 0 * θB 3 - θB 0 * θA 3) * trigSigma2 α₁ β₁ ω *
              Real.sin (ω * t) * Real.sin (ω * s)) +
            ((θA 3 * θB 2 * trigSigma1 α₁ β₁ ω - θB 3 * θA 2 * trigSigma1 α₁ β₁ ω +
              θA 1 * θB 3 * trigSigma2 α₁ β₁ ω - θB 1 * θA 3 * trigSigma2 α₁ β₁ ω) *
              Real.cos (ω * t) * Real.sin (ω * s))) *
          x s ∂volume := by
  rw [trigFourOp_def p q α β α₁ β₁ ω θA, trigFourOp_def p q α β α₁ β₁ ω θB]
  set A := sepIntOp (Set.Icc α₁ β₁) (trigLeftFun_memLp p α β ω θA) (trigRightFun_memLp q α₁ β₁ ω)
  set B := sepIntOp (Set.Icc α₁ β₁) (trigLeftFun_memLp p α β ω θB) (trigRightFun_memLp q α₁ β₁ ω)
  have hmem : ∀ (θ₁ θ₂ : Fin 4 → ℝ) (t : ℝ),
      MemLp (fun s ↦ ∑ i : Fin 4, ∑ j : Fin 4,
        trigLeftFun α β ω θ₁ i t *
          pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i) (trigLeftFun α β ω θ₂ j) *
          trigRightFun ω j s) q (volume.restrict (Set.Icc α₁ β₁)) := fun θ₁ θ₂ t ↦ by
    convert memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
      (trigRightFun_memLp q α₁ β₁ ω j).const_smul
        (trigLeftFun α β ω θ₁ i t *
          pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i) (trigLeftFun α β ω θ₂ j))
  filter_upwards [Lp.coeFn_sub ((A ∘L B) x) ((B ∘L A) x),
    coeFn_sepIntOp_comp (trigLeftFun_memLp p α β ω θA) (trigRightFun_memLp q α₁ β₁ ω)
      (trigLeftFun_memLp p α β ω θB) (trigRightFun_memLp q α₁ β₁ ω) x,
    coeFn_sepIntOp_comp (trigLeftFun_memLp p α β ω θB) (trigRightFun_memLp q α₁ β₁ ω)
      (trigLeftFun_memLp p α β ω θA) (trigRightFun_memLp q α₁ β₁ ω) x] with t hsub hAB hBA
  change ((A ∘L B) x - (B ∘L A) x : Lp ℝ p volume) t = _
  rw [hsub, Pi.sub_apply, hAB, hBA, ← pairingQ_sub_left volume (Set.Icc α₁ β₁)
    (pairingQ_integrableOn_lp volume (Set.Icc α₁ β₁) (hmem θA θB t) x)
    (pairingQ_integrableOn_lp volume (Set.Icc α₁ β₁) (hmem θB θA t) x), pairingQ_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.sub_apply, pairingQ_trigRight_trigLeft hα₁β₁.le hα hβ ω hω, Fin.sum_univ_four,
    trigLeftFun_def, trigRightFun_def, show (0 : Fin 4).1 = 0 from rfl,
    show (1 : Fin 4).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl,
    show (3 : Fin 4).1 = 3 from rfl]
  norm_num only [↓reduceIte]
  ring

/-- Commutativity characterization for `trigFourOp` operators when `σ₁ ≠ 0` (noting that `σ₂ > 0`
holds automatically for `α₁ < β₁` by `trigSigma2_pos`). -/
theorem prop2_commute_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0)
    (θA θB : Fin 4 → ℝ) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA ↔
      (θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω =
        θB 0 * θA 1 * trigSigma2 α₁ β₁ ω - θA 0 * θB 1 * trigSigma2 α₁ β₁ ω) ∧
      (θA 3 * θB 0 = θB 3 * θA 0) ∧
      (θA 3 * θB 2 * trigSigma1 α₁ β₁ ω - θB 3 * θA 2 * trigSigma1 α₁ β₁ ω =
        θB 1 * θA 3 * trigSigma2 α₁ β₁ ω - θA 1 * θB 3 * trigSigma2 α₁ β₁ ω) := by
  set A := trigFourOp p q α β α₁ β₁ ω θA
  set B := trigFourOp p q α β α₁ β₁ ω θB
  set σ₁ := trigSigma1 α₁ β₁ ω
  set σ₂ := trigSigma2 α₁ β₁ ω
  set c₁ := θA 2 * θB 0 * σ₁ - θB 2 * θA 0 * σ₁ + θA 0 * θB 1 * σ₂ - θB 0 * θA 1 * σ₂
  set c₂ := (θB 0 * θA 3 - θA 0 * θB 3) * σ₁
  set c₃ := (θA 0 * θB 3 - θB 0 * θA 3) * σ₂
  set c₄ := θA 3 * θB 2 * σ₁ - θB 3 * θA 2 * σ₁ + θA 1 * θB 3 * σ₂ - θB 1 * θA 3 * σ₂
  have hcos_cont : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos : MemLp (fun s ↦ Real.cos (ω * s)) q (volume.restrict (Set.Icc α₁ β₁)) :=
    memLp_of_continuousOn_Icc hcos_cont.continuousOn q
  have hsin : MemLp (fun s ↦ Real.sin (ω * s)) q (volume.restrict (Set.Icc α₁ β₁)) :=
    memLp_of_continuousOn_Icc hsin_cont.continuousOn q
  have hint_split : ∀ (t : ℝ) (x : Lp ℝ p volume),
      (∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          (c₁ * Real.sin (ω * t) * Real.cos (ω * s) + c₂ * Real.cos (ω * t) * Real.cos (ω * s) +
           c₃ * Real.sin (ω * t) * Real.sin (ω * s) + c₄ * Real.cos (ω * t) * Real.sin (ω * s)) *
          x s ∂volume) =
        ((Set.Icc α β).indicator (fun _ ↦ 1) t * (c₁ * Real.sin (ω * t) + c₂ * Real.cos (ω * t))) *
          pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) x +
        ((Set.Icc α β).indicator (fun _ ↦ 1) t * (c₃ * Real.sin (ω * t) + c₄ * Real.cos (ω * t))) *
          pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) x := by
    intro t x
    have hfn : (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
        (c₁ * Real.sin (ω * t) * Real.cos (ω * s) + c₂ * Real.cos (ω * t) * Real.cos (ω * s) +
         c₃ * Real.sin (ω * t) * Real.sin (ω * s) + c₄ * Real.cos (ω * t) * Real.sin (ω * s)) *
        x s) =
        fun s ↦
          ((Set.Icc α β).indicator (fun _ ↦ 1) t *
            (c₁ * Real.sin (ω * t) + c₂ * Real.cos (ω * t))) * (Real.cos (ω * s) * x s) +
          ((Set.Icc α β).indicator (fun _ ↦ 1) t *
            (c₃ * Real.sin (ω * t) + c₄ * Real.cos (ω * t))) * (Real.sin (ω * s) * x s) := by
      ext s; ring
    rw [hfn, integral_add
      ((pairingQ_integrableOn_lp volume (Set.Icc α₁ β₁) hcos x).const_mul _)
      ((pairingQ_integrableOn_lp volume (Set.Icc α₁ β₁) hsin x).const_mul _),
      integral_const_mul, integral_const_mul, ← pairingQ_def, ← pairingQ_def]
  refine ⟨fun hcomm ↦ ?_, fun ⟨heq1, heq2, heq3⟩ ↦ ?_⟩
  · have hc_zero : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
      have hsub0 : ∀ x : Lp ℝ p volume, ((A ∘L B - B ∘L A) x : ℝ → ℝ) =ᵐ[volume] 0 := fun x ↦ by
        rw [sub_eq_zero.mpr hcomm, zero_apply]; exact Lp.coeFn_zero ℝ p volume
      let Φ : Lp ℝ p volume → Fin 2 → ℝ := fun x m ↦
        if m = 0 then pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) x
        else pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) x
      let F₁ : ℝ → (Fin 2 → ℝ) → ℝ := fun t v ↦
        (Set.Icc α β).indicator (fun _ ↦ 1) t * (c₁ * Real.sin (ω * t) + c₂ * Real.cos (ω * t)) *
          v 0 +
        (Set.Icc α β).indicator (fun _ ↦ 1) t * (c₃ * Real.sin (ω * t) + c₄ * Real.cos (ω * t)) *
          v 1
      have hF₁_cont : ∀ t : ℝ, Continuous (F₁ t) := fun t ↦
        (continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))
      have hall_x : ∀ x : Lp ℝ p volume,
          ∀ᵐ t ∂volume, F₁ t (Φ x) = (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) (Φ x) := by
        intro x
        filter_upwards [prop2_commutator_eq (q := q) hα₁β₁ hα hβ ω hω θA θB x,
          hsub0 x] with t ht hz
        rw [hz, Pi.zero_apply, hint_split t x] at ht
        simpa [F₁, Φ] using ht.symm
      have hae_t := ae_forall_of_forall_ae_of_fin_coords (F := F₁)
        (G := fun _ _ ↦ (0 : ℝ)) (Φ := Φ) hF₁_cont (fun _ ↦ continuous_const) hall_x
      have hae_prod : ∀ᵐ t ∂volume, ∀ᵐ s ∂(volume.restrict (Set.Icc α₁ β₁)),
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
            (c₁ * Real.sin (ω * t) * Real.cos (ω * s) + c₂ * Real.cos (ω * t) * Real.cos (ω * s) +
             c₃ * Real.sin (ω * t) * Real.sin (ω * s) + c₄ * Real.cos (ω * t) * Real.sin (ω * s)) =
            0 := by
        filter_upwards [hae_t] with t ht
        have hmem_ker : MemLp (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
            (c₁ * Real.sin (ω * t) * Real.cos (ω * s) + c₂ * Real.cos (ω * t) * Real.cos (ω * s) +
             c₃ * Real.sin (ω * t) * Real.sin (ω * s) +
             c₄ * Real.cos (ω * t) * Real.sin (ω * s))) q (volume.restrict (Set.Icc α₁ β₁)) := by
          have hcont : Continuous (fun s : ℝ ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
              (c₁ * Real.sin (ω * t) * Real.cos (ω * s) + c₂ * Real.cos (ω * t) * Real.cos (ω * s) +
               c₃ * Real.sin (ω * t) * Real.sin (ω * s) +
               c₄ * Real.cos (ω * t) * Real.sin (ω * s))) :=
            continuous_const.mul ((((continuous_const.mul hcos_cont).add
              (continuous_const.mul hcos_cont)).add
              (continuous_const.mul hsin_cont)).add (continuous_const.mul hsin_cont))
          exact memLp_of_continuousOn_Icc hcont.continuousOn q
        refine (lemma_allowInfSetsEqLp_zero (p := p) (q := q) measurableSet_Icc
          hmem_ker).mp fun x ↦ ?_
        rw [pairingQ_def, hint_split t x]
        simpa [F₁, Φ] using ht x
      have hω_ne : ω ≠ 0 := by rintro rfl; exact hσ₁ (by simp [σ₁, trigSigma1_def])
      refine eq_zero_of_ae_prod_sin_cos_eq_zero_on_Icc hα₁β₁ hα₁β₁ hω_ne hω_ne ?_
      filter_upwards [ae_restrict_of_ae hae_prod, ae_restrict_mem measurableSet_Icc]
        with t ht htIcc
      have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
        Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc) _
      filter_upwards [ht] with s hs; simpa [hind] using hs
    rcases hc_zero with ⟨h1, h2, _, h4⟩
    refine ⟨by dsimp only [c₁] at h1; linarith, ?_, by dsimp only [c₄] at h4; linarith⟩
    have hdiff : θB 0 * θA 3 - θA 0 * θB 3 = 0 := (mul_eq_zero.mp h2).resolve_right hσ₁
    linarith
  · have h1 : c₁ = 0 := by dsimp only [c₁]; linarith
    have h2 : c₂ = 0 := by
      have hdiff : θB 0 * θA 3 - θA 0 * θB 3 = 0 := by linarith
      change (θB 0 * θA 3 - θA 0 * θB 3) * σ₁ = 0; rw [hdiff, zero_mul]
    have h3 : c₃ = 0 := by
      have hdiff : θA 0 * θB 3 - θB 0 * θA 3 = 0 := by linarith
      change (θA 0 * θB 3 - θB 0 * θA 3) * σ₂ = 0; rw [hdiff, zero_mul]
    have h4 : c₄ = 0 := by dsimp only [c₄]; linarith
    rw [← sub_eq_zero]; ext x
    filter_upwards [prop2_commutator_eq (q := q) hα₁β₁ hα hβ ω hω θA θB x,
      Lp.coeFn_zero ℝ p volume] with t ht hz
    rw [ht, zero_apply, hz, hint_split t x, h1, h2, h3, h4]; simp

end PropositionTwo

end Papers.arxiv_2305_04144
