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

import PaperLib.Data.EReal.ENNReal
import Mathlib.Probability.ProductMeasure

/-!
# Basic Properties, Metric Dependence, and Brin–Katok–Katok Inequality for Neutralized Entropies

This module establishes the foundational comparison, union-stability, metric-dependence, and
local-vs-covering entropy properties for neutralized topological and measure-theoretic entropies of
non-autonomous discrete-time dynamical systems `f : ℕ → X → X`:

1. **Classical versus neutralized Bowen topological entropy**:
   `nonautonBowenScaleEntropy_le_neutralizedBowenScaleEntropy`,
   `nonautonBowenEntropy_le_neutralizedBowenEntropy`, and the autonomous specialization
   `bowenTopEntropy_le_neutralizedBowenEntropy_const`.
2. **Countable and finite union properties**: countable subadditivity of
   `neutralizedBowenPremeasure` and `neutralizedBowenMeasure`, countable-union
   supremum stability `neutralizedBowenScaleEntropy_iUnion` at fixed scale `ε`, binary
   union stability `neutralizedBowenEntropy_union`, and finite-union stability
   `neutralizedBowenEntropy_biUnion_finset` and
   `neutralizedBowenEntropy_biUnion_finset_eq_iSup`.
3. **Bi-Hölder invariance and topological metric dependence**: sharp quantitative monotonicity
   `neutralizedBowenEntropy_le_of_holder_dist` under Hölder distance domination
   `dist₂ x y ≤ C * (dist₁ x y) ^ γ`, bi-Hölder and bi-Lipschitz invariance
   (`neutralizedBowenEntropy_eq_of_biHolder_dist`,
   `neutralizedBowenEntropy_eq_of_biLipschitz_dist`), and an explicit counterexample on the
   compact Cantor space `ℕ → Bool` under `fun _ ↦ id` comparing the compatible dyadic ultrametric
   `dyadicCantorMetric` (entropy `0`) with the compatible harmonic ultrametric
   `harmonicCantorMetric` (entropy `⊤`).
4. **Lower neutralized Brin–Katok versus neutralized Katok entropy**: scale inequality
   `lowerNeutralizedBrinKatokScaleEntropy_half_le_neutralizedKatokScaleEntropy`
   ($\underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon / 2) \le
   h_\mu^{NK}(f_{1,\infty}, \varepsilon)$) and scale-limit corollary
   `lowerNeutralizedBrinKatokEntropy_le_neutralizedKatokEntropy` for Borel probability
   measures under continuous non-autonomous systems.

## Main declarations

- `nonautonBowenScaleEntropy_le_neutralizedBowenScaleEntropy`,
  `nonautonBowenEntropy_le_neutralizedBowenEntropy`,
  `bowenTopEntropy_le_neutralizedBowenEntropy_const`: comparison between classical and
  neutralized Bowen topological entropies.
- `neutralizedBowenPremeasure_iUnion_le`, `neutralizedBowenMeasure_iUnion_le`,
  `neutralizedBowenScaleEntropy_iUnion`, `neutralizedBowenScaleEntropy_union`,
  `neutralizedBowenEntropy_union`,
  `neutralizedBowenEntropy_biUnion_finset_eq_iSup`,
  `neutralizedBowenEntropy_biUnion_finset`: countable and finite union laws.
- `neutralizedBowenEntropy_le_of_holder_dist`,
  `neutralizedBowenEntropy_eq_of_biHolder_dist`,
  `neutralizedBowenEntropy_eq_of_biLipschitz_dist`: Hölder monotonicity, bi-Hölder
  invariance, and bi-Lipschitz invariance of neutralized Bowen topological entropy.
- `dyadicCantorMetric`, `harmonicCantorDist`,
  `harmonicCantorDist_comm`, `harmonicCantorDist_triangle`,
  `eq_of_harmonicCantorDist_eq_zero`, `isOpen_iff_harmonicCantorDist`,
  `harmonicCantorMetric`, `dyadicCantorMetric_topology_eq`,
  `harmonicCantorMetric_topology_eq`,
  `neutralizedBowenEntropy_dyadicCantorMetric_id_univ`,
  `neutralizedBowenEntropy_harmonicCantorMetric_id_univ`,
  `compatible_metrics_neutralizedBowenEntropy_ne`,
  `not_forall_neutralizedBowenEntropy_eq_of_compatible_metrics`: compatible compact metrics
  on `ℕ → Bool` separating neutralized Bowen topological entropy (`0` versus `⊤`).
- `lowerNeutralizedBrinKatokScaleEntropy_half_le_neutralizedKatokScaleEntropy`,
  `lowerNeutralizedBrinKatokEntropy_le_neutralizedKatokEntropy`: lower neutralized
  Brin–Katok local entropy bounded above by neutralized Katok entropy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.10132v1`, Section 2):

- Subsection 2.1, Remark 2.2 (`main.tex` lines 192–195):
  `nonautonBowenScaleEntropy_le_neutralizedBowenScaleEntropy`,
  `nonautonBowenEntropy_le_neutralizedBowenEntropy`, and
  `bowenTopEntropy_le_neutralizedBowenEntropy_const`.
- Subsection 2.1, Proposition 2.3 (`main.tex` lines 199–214; note item 2 is
  `neutralizedBowenEntropy_mono_subset` in `Defs`):
  - Item 1 (bi-Hölder / bi-Lipschitz repair and compatible-metric counterexample):
    `neutralizedBowenEntropy_le_of_holder_dist`,
    `neutralizedBowenEntropy_eq_of_biHolder_dist`,
    `neutralizedBowenEntropy_eq_of_biLipschitz_dist`,
    `compatible_metrics_neutralizedBowenEntropy_ne`, and
    `not_forall_neutralizedBowenEntropy_eq_of_compatible_metrics`.
  - Item 3: `neutralizedBowenPremeasure_iUnion_le`,
    `neutralizedBowenMeasure_iUnion_le`, and
    `neutralizedBowenScaleEntropy_iUnion`.
  - Item 4: `neutralizedBowenEntropy_union`,
    `neutralizedBowenEntropy_biUnion_finset_eq_iSup`, and
    `neutralizedBowenEntropy_biUnion_finset`.
- Subsection 2.4, Proposition 2.6 (`main.tex` lines 293–311):
  `lowerNeutralizedBrinKatokScaleEntropy_half_le_neutralizedKatokScaleEntropy` and
  `lowerNeutralizedBrinKatokEntropy_le_neutralizedKatokEntropy`.
-/

@[expose] public section

namespace Papers.arxiv_2303_10132

open Dynamics Set Filter Topology ENNReal MeasureTheory
open scoped NNReal ENNReal

/-! ## Section 1: Classical Versus Neutralized Bowen Topological Entropy -/

section ClassicalVsNeutralized

variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_exp_neg_mul_le {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, Real.exp (-(m : ℝ) * δ) ≤ r := by
  refine ⟨Nat.ceil (r⁻¹ / δ), fun m hm ↦ ?_⟩
  have hle : r⁻¹ ≤ (m : ℝ) * δ :=
    (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  have hexp : r⁻¹ ≤ Real.exp ((m : ℝ) * δ) := by linarith [Real.add_one_le_exp ((m : ℝ) * δ)]
  rw [show -(m : ℝ) * δ = -((m : ℝ) * δ) by ring, Real.exp_neg]
  simpa using inv_anti₀ (inv_pos.mpr hr) hexp

/-- At every positive classical radius `r > 0` and every positive neutralized scale `δ > 0`,
classical non-autonomous Bowen scale entropy is bounded above by neutralized Bowen scale entropy. -/
theorem nonautonBowenScaleEntropy_le_neutralizedBowenScaleEntropy (f : ℕ → X → X) (Z : Set X)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    nonautonBowenScaleEntropy f r Z ≤ neutralizedBowenScaleEntropy f δ Z := by
  obtain ⟨N, hN⟩ := exists_exp_neg_mul_le hr hδ
  have hmeas : ∀ α : ℝ, nonautonBowenMeasure f α r Z ≤ neutralizedBowenMeasure f α δ Z := by
    intro α
    rw [nonautonBowenMeasure_def, neutralizedBowenMeasure_def]
    refine iSup_le fun n ↦ ?_
    refine le_trans ?_ (le_iSup (fun m ↦ neutralizedBowenPremeasure f m α δ Z) (max n N))
    rw [neutralizedBowenPremeasure_def]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hM ↦ le_iInf fun hcov ↦ ?_
    refine nonautonBowenPremeasure_le_tsum hI (fun p hp ↦ (le_max_left n N).trans (hM p hp)) ?_
    refine hcov.trans (iUnion₂_mono fun p hp ↦ ?_)
    rw [neutralizedBowenBall_def, neutralizedBowenBallAt_def]
    exact nonautonBowenBall_mono_radius (hN p.2 ((le_max_right n N).trans (hM p hp)))
  rw [nonautonBowenScaleEntropy_def, neutralizedBowenScaleEntropy_def]
  exact iInf_mono fun α ↦ iInf_mono' fun hα ↦
    ⟨nonpos_iff_eq_zero.mp ((hmeas (α : ℝ)).trans_eq hα), le_rfl⟩

/-- Classical non-autonomous Bowen topological entropy on any subset `Z` is bounded above by
neutralized Bowen topological entropy:
$h_{\mathrm{top}}^B(f_{1,\infty}, Z) \le h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z)$. -/
theorem nonautonBowenEntropy_le_neutralizedBowenEntropy (f : ℕ → X → X) (Z : Set X) :
    nonautonBowenEntropy f Z ≤ neutralizedBowenEntropy f Z := by
  rw [nonautonBowenEntropy_def, neutralizedBowenEntropy_def]
  exact iSup_le fun r ↦ le_iInf fun δ ↦
    nonautonBowenScaleEntropy_le_neutralizedBowenScaleEntropy f Z r.2 δ.2

/-- Autonomous specialization: Bowen–Pesin dimension topological entropy `bowenTopEntropy T Z` is
bounded above by `neutralizedBowenEntropy (fun _ ↦ T) Z`. -/
theorem bowenTopEntropy_le_neutralizedBowenEntropy_const (T : X → X) (Z : Set X) :
    bowenTopEntropy T Z ≤ neutralizedBowenEntropy (fun _ ↦ T) Z := by
  rw [← nonautonBowenEntropy_const]
  exact nonautonBowenEntropy_le_neutralizedBowenEntropy (fun _ ↦ T) Z

end ClassicalVsNeutralized

/-! ## Section 2: Countable and Finite Union Properties -/

section UnionProperties

variable {X ι : Type*} [PseudoMetricSpace X]

/-- Countable subadditivity of `neutralizedBowenPremeasure` over any countable index type
`ι`. -/
theorem neutralizedBowenPremeasure_iUnion_le [Countable ι] (f : ℕ → X → X) (n : ℕ) (α ε : ℝ)
    (Z : ι → Set X) :
    neutralizedBowenPremeasure f n α ε (⋃ i, Z i) ≤
      ∑' i, neutralizedBowenPremeasure f n α ε (Z i) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin ↦ ?_
  have hterm_lt : ∀ i : ι, neutralizedBowenPremeasure f n α ε (Z i) <
      neutralizedBowenPremeasure f n α ε (Z i) + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (e i + 1) :=
    fun i ↦ ENNReal.lt_add_right (ne_top_of_tsum_ne_top hfin.ne i)
      (mul_ne_zero (ENNReal.coe_pos.mpr hδ).ne' (ENNReal.pow_ne_zero (by simp) _))
  have hex : ∀ i : ι, ∃ I : Set (X × ℕ), I.Countable ∧ (∀ p ∈ I, n ≤ p.2) ∧
      (Z i ⊆ ⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε) ∧
      (∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ)))) <
        neutralizedBowenPremeasure f n α ε (Z i) + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (e i + 1) :=
    fun i ↦ by
      have hi := hterm_lt i
      nth_rw 1 [neutralizedBowenPremeasure_def] at hi
      simp only [iInf_lt_iff] at hi
      obtain ⟨I, hI_cnt, hI_n, hI_cov, hI_sum⟩ := hi
      exact ⟨I, hI_cnt, hI_n, hI_cov, hI_sum⟩
  choose I hI_cnt hI_n hI_cov hI_sum using hex
  have hU_cnt : (⋃ i, I i).Countable := Set.countable_iUnion hI_cnt
  have hU_n : ∀ p ∈ ⋃ i, I i, n ≤ p.2 := fun p hp ↦
    let ⟨i, hi⟩ := mem_iUnion.mp hp; hI_n i p hi
  have hU_cov : (⋃ i, Z i) ⊆ ⋃ p ∈ ⋃ i, I i, neutralizedBowenBall f p.2 p.1 ε :=
    iUnion_subset fun i _ hz ↦
      let ⟨p, hpi, hzp⟩ := mem_iUnion₂.mp (hI_cov i hz)
      mem_iUnion₂.mpr ⟨p, mem_iUnion_of_mem i hpi, hzp⟩
  have hhalf_sum : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
    calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)
        = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_congr fun k ↦ by rw [pow_succ, mul_comm]
      _ = (2⁻¹ : ℝ≥0∞) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = (2⁻¹ : ℝ≥0∞) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  have hgeom_le : (∑' i : ι, (2⁻¹ : ℝ≥0∞) ^ (e i + 1)) ≤ 1 :=
    (tsum_comp_le_tsum_of_injective he fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)).trans_eq hhalf_sum
  calc neutralizedBowenPremeasure f n α ε (⋃ i, Z i)
      ≤ ∑' p : ⋃ i, I i, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
        neutralizedBowenPremeasure_le_tsum hU_cnt hU_n hU_cov
    _ ≤ ∑' i : ι, ∑' p : I i, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
        tsum_iUnion_le_tsum (fun p : X × ℕ ↦ ENNReal.ofReal (Real.exp (-α * (p.2 : ℝ)))) I
    _ ≤ ∑' i : ι,
          (neutralizedBowenPremeasure f n α ε (Z i) + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (e i + 1)) :=
        tsum_le_tsum fun i ↦ (hI_sum i).le
    _ = (∑' i : ι, neutralizedBowenPremeasure f n α ε (Z i)) +
          (δ : ℝ≥0∞) * ∑' i : ι, (2⁻¹ : ℝ≥0∞) ^ (e i + 1) := by
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ (∑' i : ι, neutralizedBowenPremeasure f n α ε (Z i)) + δ := by
        simpa using add_le_add_right (mul_le_mul_right hgeom_le (δ : ℝ≥0∞)) _

/-- Countable subadditivity of `neutralizedBowenMeasure` over any countable index type
`ι`. -/
theorem neutralizedBowenMeasure_iUnion_le [Countable ι] (f : ℕ → X → X) (α ε : ℝ)
    (Z : ι → Set X) :
    neutralizedBowenMeasure f α ε (⋃ i, Z i) ≤ ∑' i, neutralizedBowenMeasure f α ε (Z i) := by
  rw [neutralizedBowenMeasure_def]
  refine iSup_le fun n ↦ (neutralizedBowenPremeasure_iUnion_le f n α ε Z).trans ?_
  exact tsum_le_tsum fun i ↦ by
    rw [neutralizedBowenMeasure_def]
    exact le_iSup (fun m ↦ neutralizedBowenPremeasure f m α ε (Z i)) n

/-- Countable-union stability of `neutralizedBowenScaleEntropy` at any scale `ε`:
$M_{f_{1,\infty}}(\varepsilon, \bigcup_i Z_i) = \sup_i M_{f_{1,\infty}}(\varepsilon, Z_i)$. -/
theorem neutralizedBowenScaleEntropy_iUnion [Countable ι] (f : ℕ → X → X) (ε : ℝ)
    (Z : ι → Set X) :
    neutralizedBowenScaleEntropy f ε (⋃ i, Z i) =
      ⨆ i, neutralizedBowenScaleEntropy f ε (Z i) := by
  refine le_antisymm ?_
    (iSup_le fun i ↦ neutralizedBowenScaleEntropy_mono_subset (subset_iUnion Z i) ε)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  lift c to ℝ≥0 using hc_fin.ne
  have hi0 : ∀ i : ι, neutralizedBowenMeasure f (c : ℝ) ε (Z i) = 0 := fun i ↦
    neutralizedBowenMeasure_eq_zero_of_lt
      ((le_iSup (fun j ↦ neutralizedBowenScaleEntropy f ε (Z j)) i).trans_lt hc)
  have hU0 : neutralizedBowenMeasure f (c : ℝ) ε (⋃ i, Z i) = 0 :=
    nonpos_iff_eq_zero.mp
      ((neutralizedBowenMeasure_iUnion_le f (c : ℝ) ε Z).trans_eq (by simp [hi0]))
  rw [neutralizedBowenScaleEntropy_def]
  exact iInf₂_le c hU0

/-- Binary union law for `neutralizedBowenScaleEntropy` at fixed scale `ε`. -/
theorem neutralizedBowenScaleEntropy_union (f : ℕ → X → X) (ε : ℝ) (Z₁ Z₂ : Set X) :
    neutralizedBowenScaleEntropy f ε (Z₁ ∪ Z₂) =
      max (neutralizedBowenScaleEntropy f ε Z₁) (neutralizedBowenScaleEntropy f ε Z₂) := by
  have hunion : Z₁ ∪ Z₂ = ⋃ b : Bool, bif b then Z₁ else Z₂ := by
    ext x; simp [Bool.exists_bool, or_comm]
  rw [hunion, neutralizedBowenScaleEntropy_iUnion, iSup_bool_eq]
  rfl

/-- Binary union stability of `neutralizedBowenEntropy`:
$h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z_1 \cup Z_2) =
\max(h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z_1), h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z_2))$. -/
theorem neutralizedBowenEntropy_union (f : ℕ → X → X) (Z₁ Z₂ : Set X) :
    neutralizedBowenEntropy f (Z₁ ∪ Z₂) =
      max (neutralizedBowenEntropy f Z₁) (neutralizedBowenEntropy f Z₂) := by
  refine le_antisymm ?_
    (max_le (neutralizedBowenEntropy_mono_subset subset_union_left)
      (neutralizedBowenEntropy_mono_subset subset_union_right))
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨hc₁, hc₂⟩ := max_lt_iff.mp hc
  rw [neutralizedBowenEntropy_def] at hc₁ hc₂
  obtain ⟨ε₁, hε₁⟩ := iInf_lt_iff.mp hc₁
  obtain ⟨ε₂, hε₂⟩ := iInf_lt_iff.mp hc₂
  let ε₀ : ℝ := min ε₁.1 ε₂.1
  have hε₀ : 0 < ε₀ := lt_min ε₁.2 ε₂.2
  calc neutralizedBowenEntropy f (Z₁ ∪ Z₂)
      ≤ neutralizedBowenScaleEntropy f ε₀ (Z₁ ∪ Z₂) :=
        neutralizedBowenEntropy_le_scaleEntropy f (Z₁ ∪ Z₂) hε₀
    _ = max (neutralizedBowenScaleEntropy f ε₀ Z₁) (neutralizedBowenScaleEntropy f ε₀ Z₂) :=
        neutralizedBowenScaleEntropy_union f ε₀ Z₁ Z₂
    _ ≤ c := max_le
        ((neutralizedBowenScaleEntropy_mono_eps f Z₁ (min_le_left _ _)).trans hε₁.le)
        ((neutralizedBowenScaleEntropy_mono_eps f Z₂ (min_le_right _ _)).trans hε₂.le)

/-- Finite-union supremum formula for `neutralizedBowenEntropy` over an arbitrary
`s : Finset ι` (vanishing when `s = ∅`). -/
theorem neutralizedBowenEntropy_biUnion_finset_eq_iSup (s : Finset ι) (f : ℕ → X → X)
    (Z : ι → Set X) :
    neutralizedBowenEntropy f (⋃ i ∈ s, Z i) = ⨆ i ∈ s, neutralizedBowenEntropy f (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert, neutralizedBowenEntropy_union, ih, Finset.iSup_insert]

/-- Finite-union maximum formula for `neutralizedBowenEntropy` over a nonempty
`s : Finset ι`:
$h_{\mathrm{top}}^{NB}(f_{1,\infty}, \bigcup_{i \in s} Z_i) =
\max_{i \in s} h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z_i)$. -/
theorem neutralizedBowenEntropy_biUnion_finset {s : Finset ι} (hs : s.Nonempty) (f : ℕ → X → X)
    (Z : ι → Set X) :
    neutralizedBowenEntropy f (⋃ i ∈ s, Z i) =
      s.sup' hs fun i ↦ neutralizedBowenEntropy f (Z i) := by
  rw [neutralizedBowenEntropy_biUnion_finset_eq_iSup, Finset.sup'_eq_sup, Finset.sup_eq_iSup]

end UnionProperties

/-! ## Section 3: Bi-Hölder Invariance and Compatible-Metric Counterexample -/

section MetricDependence

/-- Quantitative monotonicity of `neutralizedBowenEntropy` under Hölder domination of
pseudometrics: if `dist₂ x y ≤ C * (dist₁ x y) ^ γ` with `0 < C` and `0 < γ`, then
$h_{\mathrm{top}}^{NB}(f_{1,\infty}, d_2, Z) \le h_{\mathrm{top}}^{NB}(f_{1,\infty}, d_1, Z)$. -/
theorem neutralizedBowenEntropy_le_of_holder_dist {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (f : ℕ → X → X) (Z : Set X) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (hd : ∀ x y : X, @dist X m₂.toDist x y ≤ C * (@dist X m₁.toDist x y) ^ γ) :
    @neutralizedBowenEntropy X m₂ f Z ≤ @neutralizedBowenEntropy X m₁ f Z := by
  rw [@neutralizedBowenEntropy_def X m₁]
  refine le_iInf fun ⟨δ, hδ⟩ ↦ ?_
  let ε : ℝ := γ * δ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := exists_exp_neg_mul_le (inv_pos.mpr hC) hε
  have hCN : ∀ m ≥ N, C * Real.exp (-(m : ℝ) * ε) ≤ 1 := fun m hm ↦ by
    have hle := mul_le_mul_of_nonneg_left (hN m hm) hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at hle
  have hball : ∀ m ≥ N, ∀ x : X,
      @neutralizedBowenBall X m₁ f m x δ ⊆ @neutralizedBowenBall X m₂ f m x ε := by
    intro m hm x y hy
    rw [@mem_neutralizedBowenBall_iff X m₁] at hy
    rw [@mem_neutralizedBowenBall_iff X m₂]
    intro j hj
    have hd₁_nonneg : 0 ≤ @dist X m₁.toDist (nonautonIter f 0 j x) (nonautonIter f 0 j y) :=
      @dist_nonneg X m₁ _ _
    have hd₁_lt : @dist X m₁.toDist (nonautonIter f 0 j x) (nonautonIter f 0 j y) <
        Real.exp (-(m : ℝ) * δ) := hy j hj
    have hrpow : (@dist X m₁.toDist (nonautonIter f 0 j x) (nonautonIter f 0 j y)) ^ γ <
        (Real.exp (-(m : ℝ) * δ)) ^ γ :=
      Real.rpow_lt_rpow hd₁_nonneg hd₁_lt hγ
    have hexp_eq : C * (Real.exp (-(m : ℝ) * δ)) ^ γ =
        (C * Real.exp (-(m : ℝ) * ε)) * Real.exp (-(m : ℝ) * ε) := by
      rw [← Real.exp_mul, show -(m : ℝ) * δ * γ = -(m : ℝ) * ε + -(m : ℝ) * ε by
        dsimp only [ε]; ring, Real.exp_add, mul_assoc]
    calc @dist X m₂.toDist (nonautonIter f 0 j x) (nonautonIter f 0 j y)
        ≤ C * (@dist X m₁.toDist (nonautonIter f 0 j x) (nonautonIter f 0 j y)) ^ γ :=
          hd _ _
      _ < C * (Real.exp (-(m : ℝ) * δ)) ^ γ := mul_lt_mul_of_pos_left hrpow hC
      _ = (C * Real.exp (-(m : ℝ) * ε)) * Real.exp (-(m : ℝ) * ε) := hexp_eq
      _ ≤ 1 * Real.exp (-(m : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right (hCN m hm) (Real.exp_nonneg _)
      _ = Real.exp (-(m : ℝ) * ε) := one_mul _
  have hmeas : ∀ α : ℝ,
      @neutralizedBowenMeasure X m₂ f α ε Z ≤ @neutralizedBowenMeasure X m₁ f α δ Z := by
    intro α
    rw [@neutralizedBowenMeasure_def X m₂, @neutralizedBowenMeasure_def X m₁]
    refine iSup_le fun n ↦ ?_
    refine (@neutralizedBowenPremeasure_monotone_horizon X m₂ f α ε Z n (max n N)
      (le_max_left n N)).trans ?_
    refine le_trans ?_
      (le_iSup (fun k ↦ @neutralizedBowenPremeasure X m₁ f k α δ Z) (max n N))
    rw [@neutralizedBowenPremeasure_def X m₁]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hM ↦ le_iInf fun hcov ↦ ?_
    refine @neutralizedBowenPremeasure_le_tsum X m₂ f (max n N) α ε Z I hI hM ?_
    exact hcov.trans (iUnion₂_mono fun p hp ↦ hball p.2 ((le_max_right n N).trans (hM p hp)) p.1)
  have hscale : @neutralizedBowenScaleEntropy X m₂ f ε Z ≤
      @neutralizedBowenScaleEntropy X m₁ f δ Z := by
    rw [@neutralizedBowenScaleEntropy_def X m₂, @neutralizedBowenScaleEntropy_def X m₁]
    exact iInf_mono fun α ↦ iInf_mono' fun hα ↦
      ⟨nonpos_iff_eq_zero.mp ((hmeas (α : ℝ)).trans_eq hα), le_rfl⟩
  exact (@neutralizedBowenEntropy_le_scaleEntropy X m₂ f Z ε hε).trans hscale

/-- Bi-Hölder invariance of `neutralizedBowenEntropy`: two bi-Hölder equivalent metrics on
`X` assign the same neutralized Bowen topological entropy to every system `f` and subset `Z`. -/
theorem neutralizedBowenEntropy_eq_of_biHolder_dist {X : Type*} (m₁ m₂ : MetricSpace X)
    (f : ℕ → X → X) (Z : Set X) {C₁ C₂ γ₁ γ₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hd₁₂ : ∀ x y : X, @dist X m₂.toDist x y ≤ C₁ * (@dist X m₁.toDist x y) ^ γ₁)
    (hd₂₁ : ∀ x y : X, @dist X m₁.toDist x y ≤ C₂ * (@dist X m₂.toDist x y) ^ γ₂) :
    @neutralizedBowenEntropy X m₁.toPseudoMetricSpace f Z =
      @neutralizedBowenEntropy X m₂.toPseudoMetricSpace f Z :=
  le_antisymm
    (neutralizedBowenEntropy_le_of_holder_dist m₂.toPseudoMetricSpace m₁.toPseudoMetricSpace
      f Z hC₂ hγ₂ hd₂₁)
    (neutralizedBowenEntropy_le_of_holder_dist m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace
      f Z hC₁ hγ₁ hd₁₂)

/-- Bi-Lipschitz invariance of `neutralizedBowenEntropy`: two bi-Lipschitz equivalent
metrics on `X` assign the same neutralized Bowen topological entropy to every system `f` and subset
`Z`. -/
theorem neutralizedBowenEntropy_eq_of_biLipschitz_dist {X : Type*} (m₁ m₂ : MetricSpace X)
    (f : ℕ → X → X) (Z : Set X) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hd₁₂ : ∀ x y : X, @dist X m₂.toDist x y ≤ C₁ * @dist X m₁.toDist x y)
    (hd₂₁ : ∀ x y : X, @dist X m₁.toDist x y ≤ C₂ * @dist X m₂.toDist x y) :
    @neutralizedBowenEntropy X m₁.toPseudoMetricSpace f Z =
      @neutralizedBowenEntropy X m₂.toPseudoMetricSpace f Z :=
  neutralizedBowenEntropy_eq_of_biHolder_dist m₁ m₂ f Z hC₁ hC₂ zero_lt_one zero_lt_one
    (fun x y ↦ by simpa only [Real.rpow_one] using hd₁₂ x y)
    (fun x y ↦ by simpa only [Real.rpow_one] using hd₂₁ x y)

/-- Standard dyadic ultrametric on the Cantor space `ℕ → Bool`, assigning distance
`(1 / 2) ^ PiNat.firstDiff x y` to distinct sequences `x ≠ y` and inducing the product topology. -/
@[instance_reducible]
noncomputable def dyadicCantorMetric : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpace

theorem dyadicCantorMetric_def :
    dyadicCantorMetric = (PiNat.metricSpace : MetricSpace (ℕ → Bool)) := rfl

/-- `dyadicCantorMetric` induces the exact product topology on `ℕ → Bool`. -/
theorem dyadicCantorMetric_topology_eq :
    dyadicCantorMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → Bool)) := rfl

/-- Harmonic ultrametric distance on `ℕ → Bool`, equal to `1 / (PiNat.firstDiff x y + 1)` for
distinct sequences `x ≠ y` and `0` on the diagonal. -/
noncomputable def harmonicCantorDist (x y : ℕ → Bool) : ℝ :=
  let := Classical.propDecidable
  if x ≠ y then 1 / ((PiNat.firstDiff x y : ℝ) + 1) else 0

theorem harmonicCantorDist_def (x y : ℕ → Bool) :
    harmonicCantorDist x y =
      (let := Classical.propDecidable
       if x ≠ y then 1 / ((PiNat.firstDiff x y : ℝ) + 1) else 0) := rfl

@[simp, grind =] theorem harmonicCantorDist_self (x : ℕ → Bool) :
    harmonicCantorDist x x = 0 := by
  classical
  simp [harmonicCantorDist_def]

/-- Off-diagonal formula `harmonicCantorDist x y = 1 / (PiNat.firstDiff x y + 1)` for `x ≠ y`. -/
theorem harmonicCantorDist_eq_of_ne {x y : ℕ → Bool} (h : x ≠ y) :
    harmonicCantorDist x y = 1 / ((PiNat.firstDiff x y : ℝ) + 1) := by
  classical
  rw [harmonicCantorDist_def]
  exact ite_eq_left h

private lemma harmonicCantorDist_nonneg (x y : ℕ → Bool) : 0 ≤ harmonicCantorDist x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [harmonicCantorDist_eq_of_ne hne]; positivity

/-- Symmetry of `harmonicCantorDist`. -/
theorem harmonicCantorDist_comm (x y : ℕ → Bool) :
    harmonicCantorDist x y = harmonicCantorDist y x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · rw [harmonicCantorDist_eq_of_ne hne, harmonicCantorDist_eq_of_ne hne.symm,
      PiNat.firstDiff_comm]

/-- Triangle inequality for `harmonicCantorDist`. -/
theorem harmonicCantorDist_triangle (x y z : ℕ → Bool) :
    harmonicCantorDist x z ≤ harmonicCantorDist x y + harmonicCantorDist y z := by
  suffices hmax : harmonicCantorDist x z ≤
      max (harmonicCantorDist x y) (harmonicCantorDist y z) from
    hmax.trans (max_le_add_of_nonneg (harmonicCantorDist_nonneg x y)
      (harmonicCantorDist_nonneg y z))
  rcases eq_or_ne x z with rfl | hxz
  · simp [harmonicCantorDist_nonneg]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne y z with rfl | hyz
  · simp
  rw [harmonicCantorDist_eq_of_ne hxz, harmonicCantorDist_eq_of_ne hxy,
    harmonicCantorDist_eq_of_ne hyz, le_max_iff]
  rcases min_le_iff.mp (PiNat.min_firstDiff_le x y z hxz) with h1 | h2
  · exact Or.inl <| one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h1 1)
  · exact Or.inr <| one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h2 1)

/-- Separation of points by `harmonicCantorDist`. -/
theorem eq_of_harmonicCantorDist_eq_zero (x y : ℕ → Bool) (h : harmonicCantorDist x y = 0) :
    x = y := by
  by_contra hne
  rw [harmonicCantorDist_eq_of_ne hne] at h
  exact (by positivity : (0 : ℝ) < 1 / ((PiNat.firstDiff x y : ℝ) + 1)).ne' h

/-- Open sets in the product topology on `ℕ → Bool` coincide with open sets of
`harmonicCantorDist`. -/
theorem isOpen_iff_harmonicCantorDist (s : Set (ℕ → Bool)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, harmonicCantorDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨z, n, rfl⟩, hxz, hvs⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hx hs
    rw [← PiNat.mem_cylinder_iff_eq.mp hxz] at hvs
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy ↦ hvs fun i hi ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · rfl
    rw [harmonicCantorDist_eq_of_ne hne] at hy
    have hlt : (n : ℝ) + 1 < (PiNat.firstDiff x y : ℝ) + 1 :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hy
    have hn_lt : n < PiNat.firstDiff x y := by
      exact_mod_cast (by linarith : (n : ℝ) < PiNat.firstDiff x y)
    exact (PiNat.apply_eq_of_lt_firstDiff (hi.trans hn_lt)).symm
  · intro h
    refine (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hxε⟩ := h x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨PiNat.cylinder x (n + 1), ⟨x, n + 1, rfl⟩, PiNat.self_mem_cylinder x (n + 1),
      fun y hy ↦ hxε y ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · simpa using hε
    have hle : n + 1 ≤ PiNat.firstDiff x y := by
      rw [PiNat.firstDiff_comm]
      exact (PiNat.mem_cylinder_iff_le_firstDiff hne.symm (n + 1)).mp hy
    calc harmonicCantorDist x y
        = 1 / ((PiNat.firstDiff x y : ℝ) + 1) := harmonicCantorDist_eq_of_ne hne
      _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
          have hcast : (n : ℝ) + 1 ≤ PiNat.firstDiff x y := by exact_mod_cast hle
          linarith)
      _ < ε := hn

/-- Harmonic ultrametric `MetricSpace (ℕ → Bool)` with distance `1 / (PiNat.firstDiff x y + 1)` for
`x ≠ y`, inducing the exact product topology on `ℕ → Bool`. -/
@[instance_reducible]
noncomputable def harmonicCantorMetric : MetricSpace (ℕ → Bool) :=
  MetricSpace.ofDistTopology harmonicCantorDist harmonicCantorDist_self harmonicCantorDist_comm
    harmonicCantorDist_triangle isOpen_iff_harmonicCantorDist eq_of_harmonicCantorDist_eq_zero

theorem harmonicCantorMetric_def :
    harmonicCantorMetric =
      MetricSpace.ofDistTopology harmonicCantorDist harmonicCantorDist_self harmonicCantorDist_comm
        harmonicCantorDist_triangle isOpen_iff_harmonicCantorDist
        eq_of_harmonicCantorDist_eq_zero := rfl

/-- `harmonicCantorMetric` induces the exact product topology on `ℕ → Bool`. -/
theorem harmonicCantorMetric_topology_eq :
    harmonicCantorMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → Bool)) := rfl

/-- Under `dyadicCantorMetric`, the constant identity system `fun _ ↦ id` on `ℕ → Bool`
has zero neutralized Bowen topological entropy on `Set.univ`. -/
theorem neutralizedBowenEntropy_dyadicCantorMetric_id_univ :
    @neutralizedBowenEntropy (ℕ → Bool) dyadicCantorMetric.toPseudoMetricSpace (fun _ ↦ id)
      Set.univ = 0 := by
  classical
  let _ : MetricSpace (ℕ → Bool) := dyadicCantorMetric
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hscale_le : ∀ {ε : ℝ}, 0 < ε →
      neutralizedBowenScaleEntropy (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) ε Set.univ ≤
        ENNReal.ofReal (2 * ε) := by
    intro ε hε
    have hmeas_le : neutralizedBowenMeasure (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) ε ε
        Set.univ ≤ 2 := by
      rw [neutralizedBowenMeasure_def]
      refine iSup_le fun n ↦ ?_
      let L : ℕ := Nat.floor ((n : ℝ) * ε / Real.log 2)
      let K : ℕ := L + 1
      let rep : (Fin K → Bool) → ℕ → Bool := fun w i ↦ if hi : i < K then w ⟨i, hi⟩ else false
      let I : Finset ((ℕ → Bool) × ℕ) :=
        (Finset.univ : Finset (Fin K → Bool)).image fun w ↦ (rep w, n)
      have hnI : ∀ p ∈ I, n ≤ p.2 := fun _ hp ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; exact le_rfl
      have hcov : (Set.univ : Set (ℕ → Bool)) ⊆
          ⋃ p ∈ (I : Set ((ℕ → Bool) × ℕ)),
            neutralizedBowenBall (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) p.2 p.1 ε := by
        intro y _
        let w : Fin K → Bool := fun i ↦ y i.1
        refine mem_iUnion₂.mpr ⟨(rep w, n),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w)), ?_⟩
        rw [mem_neutralizedBowenBall_iff]
        intro j _
        rw [nonautonIter_const, Function.iterate_id, id_eq, id_eq]
        have hy_cyl : y ∈ PiNat.cylinder (rep w) K := fun i hi ↦ by simp [rep, w, hi]
        have hdist_le : dist (rep w) y ≤ (1 / 2 : ℝ) ^ K := by
          rw [dist_comm]; exact PiNat.mem_cylinder_iff_dist_le.mp hy_cyl
        have hmul_lt : (n : ℝ) * ε < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp
          (by simpa [K, L] using Nat.lt_floor_add_one ((n : ℝ) * ε / Real.log 2))
        have hexp_half : (1 / 2 : ℝ) ^ K = Real.exp (-(K : ℝ) * Real.log 2) := by
          rw [show -(K : ℝ) * Real.log 2 = (K : ℝ) * (-Real.log 2) by ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
        exact hdist_le.trans_lt (hexp_half ▸ Real.exp_lt_exp.mpr (by linarith))
      have hL_le : (L : ℝ) * Real.log 2 ≤ (n : ℝ) * ε :=
        (le_div_iff₀ hlog2).mp (Nat.floor_le (div_nonneg (mul_nonneg n.cast_nonneg hε.le) hlog2.le))
      have h2K_le : (2 : ℝ) ^ K * Real.exp (-ε * (n : ℝ)) ≤ 2 := by
        have h2L : (2 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
        calc (2 : ℝ) ^ K * Real.exp (-ε * (n : ℝ))
            = 2 * ((2 : ℝ) ^ L * Real.exp (-ε * (n : ℝ))) := by
              dsimp only [K]; rw [pow_succ']; ring
          _ = 2 * Real.exp ((L : ℝ) * Real.log 2 + -ε * (n : ℝ)) := by
              rw [h2L, ← Real.exp_add]
          _ ≤ 2 * Real.exp 0 := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith)) zero_le_two
          _ = 2 := by rw [Real.exp_zero, mul_one]
      have hcard_le : I.card ≤ 2 ^ K := by
        calc I.card ≤ (Finset.univ : Finset (Fin K → Bool)).card := Finset.card_image_le
          _ = 2 ^ K := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc neutralizedBowenPremeasure (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) n ε ε Set.univ
          ≤ ∑ p ∈ I, ENNReal.ofReal (Real.exp (-ε * (p.2 : ℝ))) :=
            neutralizedBowenPremeasure_le_finset_sum hnI hcov
        _ = ∑ _ ∈ I, ENNReal.ofReal (Real.exp (-ε * (n : ℝ))) :=
            Finset.sum_congr rfl fun p hp ↦ by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; rfl
        _ = (I.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-ε * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ K : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-ε * (n : ℝ))) :=
            mul_le_mul_left (Nat.cast_le.mpr hcard_le) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ K * Real.exp (-ε * (n : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal h2K_le
        _ = 2 := ENNReal.ofReal_ofNat 2
    have hzero : neutralizedBowenMeasure (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) (2 * ε) ε
        Set.univ = 0 :=
      neutralizedBowenMeasure_eq_zero_of_lt_top (by linarith : ε < 2 * ε)
        (hmeas_le.trans_lt (by norm_num))
    let α₀ : ℝ≥0 := ⟨2 * ε, by positivity⟩
    rw [neutralizedBowenScaleEntropy_def, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact iInf₂_le α₀ hzero
  refine nonpos_iff_eq_zero.mp <| le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc_fin.ne
  calc neutralizedBowenEntropy (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) Set.univ
      ≤ neutralizedBowenScaleEntropy (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool))
          (c.toReal / 2) Set.univ :=
        neutralizedBowenEntropy_le_scaleEntropy _ Set.univ (half_pos hc_pos)
    _ ≤ ENNReal.ofReal (2 * (c.toReal / 2)) := hscale_le (half_pos hc_pos)
    _ = c := by rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hc_fin.ne]

/-- Under `harmonicCantorMetric`, the constant identity system `fun _ ↦ id` on `ℕ → Bool`
has infinite neutralized Bowen topological entropy (`⊤`) on `Set.univ`. -/
theorem neutralizedBowenEntropy_harmonicCantorMetric_id_univ :
    @neutralizedBowenEntropy (ℕ → Bool) harmonicCantorMetric.toPseudoMetricSpace (fun _ ↦ id)
      Set.univ = ⊤ := by
  let _ : MetricSpace (ℕ → Bool) := harmonicCantorMetric
  let μ₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hμ₀_sing : ∀ b : Bool, μ₀ {b} = (1 / 2 : ℝ≥0∞) := fun b ↦ by cases b <;> simp [μ₀]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [neutralizedBowenEntropy_def, eq_top_iff]
  refine le_iInf fun ⟨ε, hε⟩ ↦ ?_
  rw [neutralizedBowenScaleEntropy_def]
  refine le_iInf₂ fun α hα0 ↦ ?_
  let N : ℕ := Nat.ceil (4 * (α : ℝ) / (Real.log 2 * ε ^ 2)) + 1
  have hball_meas : ∀ m ≥ N, ∀ x : ℕ → Bool,
      μ (neutralizedBowenBall (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) m x ε) ≤
        ENNReal.ofReal (Real.exp (-(α : ℝ) * (m : ℝ))) := by
    intro m hm x
    let K : ℕ := Nat.ceil (((α : ℝ) / Real.log 2) * (m : ℝ))
    have hm_pos : 1 ≤ m := by omega
    have hK_le_exp : (K : ℝ) ≤ Real.exp ((m : ℝ) * ε) := by
      have hceil_lt : (K : ℝ) ≤ ((α : ℝ) / Real.log 2) * (m : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (div_nonneg α.coe_nonneg hlog2.le) m.cast_nonneg)).le
      have hN_le : 4 * (α : ℝ) / (Real.log 2 * ε ^ 2) ≤ (m : ℝ) := by
        have h1 : 4 * (α : ℝ) / (Real.log 2 * ε ^ 2) ≤ (Nat.ceil (4 * (α : ℝ) /
            (Real.log 2 * ε ^ 2)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 * (α : ℝ) / (Real.log 2 * ε ^ 2)) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (4 * (α : ℝ) / (Real.log 2 * ε ^ 2)) ≤ m)
        exact h1.trans h2
      have hquad : ((α : ℝ) / Real.log 2) * (m : ℝ) ≤ ((m : ℝ) * ε) ^ 2 / 4 := by
        have hden : 0 < Real.log 2 * ε ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mp hN_le) m.cast_nonneg
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hlog2 (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hexp_sq : ((m : ℝ) * ε / 2 + 1) * ((m : ℝ) * ε / 2 + 1) ≤
          Real.exp ((m : ℝ) * ε) := by
        have hhalf := Real.add_one_le_exp ((m : ℝ) * ε / 2)
        have hnn : 0 ≤ (m : ℝ) * ε / 2 + 1 := by positivity
        calc ((m : ℝ) * ε / 2 + 1) * ((m : ℝ) * ε / 2 + 1)
            ≤ Real.exp ((m : ℝ) * ε / 2) * Real.exp ((m : ℝ) * ε / 2) :=
              mul_self_le_mul_self hnn hhalf
          _ = Real.exp ((m : ℝ) * ε) := by rw [← Real.exp_add]; ring_nf
      nlinarith
    have hsub : neutralizedBowenBall (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) m x ε ⊆
        Set.pi (Finset.range K : Set ℕ) (fun k ↦ ({x k} : Set Bool)) := by
      intro y hy k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hdist_lt : harmonicCantorDist x y < Real.exp (-(m : ℝ) * ε) := by
        have hy0 := (mem_neutralizedBowenBall_iff.mp hy) 0 hm_pos
        rw [nonautonIter_const, Function.iterate_id, id_eq, id_eq] at hy0
        exact hy0
      change y k = x k
      by_contra hne_k
      have hxy : x ≠ y := fun h ↦ hne_k (congrFun h k).symm
      have hfd_le : PiNat.firstDiff x y ≤ k := by
        by_contra hgt
        exact hne_k (PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_not_ge hgt)).symm
      have hfd1_le : (PiNat.firstDiff x y : ℝ) + 1 ≤ Real.exp ((m : ℝ) * ε) := by
        have hk1 : (PiNat.firstDiff x y : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast (by omega : PiNat.firstDiff x y + 1 ≤ K)
        exact hk1.trans hK_le_exp
      have hexp_le : Real.exp (-(m : ℝ) * ε) ≤ harmonicCantorDist x y := by
        rw [harmonicCantorDist_eq_of_ne hxy, show -(m : ℝ) * ε = -((m : ℝ) * ε) by ring,
          Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hfd1_le
      exact hdist_lt.not_ge hexp_le
    have hmeas_cyl : μ (Set.pi (Finset.range K : Set ℕ) (fun k ↦ ({x k} : Set Bool))) =
        (1 / 2 : ℝ≥0∞) ^ K := by
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ₀) (s := Finset.range K)
        (fun k _ ↦ measurableSet_singleton (x k))]
      simp [hμ₀_sing]
    have hpow_le : (1 / 2 : ℝ≥0∞) ^ K ≤ ENNReal.ofReal (Real.exp (-(α : ℝ) * (m : ℝ))) := by
      have hleK : ((α : ℝ) / Real.log 2) * (m : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      have hmul_le : (α : ℝ) * (m : ℝ) ≤ (K : ℝ) * Real.log 2 := by
        have h1 : (α : ℝ) * (m : ℝ) / Real.log 2 ≤ (K : ℝ) := by
          rwa [div_mul_eq_mul_div] at hleK
        exact (div_le_iff₀ hlog2).mp h1
      have hexp_half : (1 / 2 : ℝ) ^ K = Real.exp (-(K : ℝ) * Real.log 2) := by
        rw [show -(K : ℝ) * Real.log 2 = (K : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
      have hreal_le : (1 / 2 : ℝ) ^ K ≤ Real.exp (-(α : ℝ) * (m : ℝ)) := by
        rw [hexp_half]
        exact Real.exp_le_exp.mpr (by linarith)
      have henn_eq : (1 / 2 : ℝ≥0∞) ^ K = ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [henn_eq]
      exact ENNReal.ofReal_le_ofReal hreal_le
    exact (measure_mono hsub).trans (hmeas_cyl.trans_le hpow_le)
  have hone_le : 1 ≤ neutralizedBowenMeasure
      (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool)) (α : ℝ) ε Set.univ := by
    rw [neutralizedBowenMeasure_def]
    refine le_iSup_of_le N ?_
    rw [neutralizedBowenPremeasure_def]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
    have : Countable I := hI.to_subtype
    have hcov_sub : (Set.univ : Set (ℕ → Bool)) ⊆
        ⋃ p : I, neutralizedBowenBall (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool))
          p.1.2 p.1.1 ε := fun z hz ↦ by
      obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov hz)
      exact mem_iUnion.mpr ⟨⟨p, hpI⟩, hzp⟩
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ p : I, neutralizedBowenBall (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool))
            p.1.2 p.1.1 ε) := measure_mono hcov_sub
      _ ≤ ∑' p : I, μ (neutralizedBowenBall (fun _ : ℕ ↦ (id : (ℕ → Bool) → ℕ → Bool))
            p.1.2 p.1.1 ε) := measure_iUnion_le _
      _ ≤ ∑' p : I, ENNReal.ofReal (Real.exp (-(α : ℝ) * (p.1.2 : ℝ))) :=
          tsum_le_tsum fun p ↦ hball_meas p.1.2 (hN p.1 p.2) p.1.1
  rw [hα0] at hone_le
  exact absurd hone_le (not_le_of_gt zero_lt_one)

/-- Explicit witness of metric dependence among topologically compatible compact metrics:
`dyadicCantorMetric` and `harmonicCantorMetric` induce the same compact product topology on
`ℕ → Bool`, yet assign distinct neutralized Bowen topological entropies (`0` versus `⊤`) to
`fun _ ↦ id` on `Set.univ`. -/
theorem compatible_metrics_neutralizedBowenEntropy_ne :
    @neutralizedBowenEntropy (ℕ → Bool) dyadicCantorMetric.toPseudoMetricSpace (fun _ ↦ id)
      Set.univ ≠
    @neutralizedBowenEntropy (ℕ → Bool) harmonicCantorMetric.toPseudoMetricSpace (fun _ ↦ id)
      Set.univ := by
  rw [neutralizedBowenEntropy_dyadicCantorMetric_id_univ,
    neutralizedBowenEntropy_harmonicCantorMetric_id_univ]
  exact zero_ne_top

private lemma neutralizedBowenPremeasure_ulift_id_univ.{u} (m : PseudoMetricSpace (ℕ → Bool))
    (n : ℕ) (α ε : ℝ) :
    @neutralizedBowenPremeasure (ULift.{u} (ℕ → Bool))
        (PseudoMetricSpace.induced ULift.down m) (fun _ ↦ id) n α ε Set.univ =
      @neutralizedBowenPremeasure (ℕ → Bool) m (fun _ ↦ id) n α ε Set.univ := by
  let m' : PseudoMetricSpace (ULift.{u} (ℕ → Bool)) := PseudoMetricSpace.induced ULift.down m
  let φ : (ℕ → Bool) × ℕ → ULift.{u} (ℕ → Bool) × ℕ := fun p ↦ (ULift.up p.1, p.2)
  let ψ : ULift.{u} (ℕ → Bool) × ℕ → (ℕ → Bool) × ℕ := fun p ↦ (p.1.down, p.2)
  have hφ_inj : Function.Injective φ := fun p q h ↦ by
    have h' : p.1 = q.1 ∧ p.2 = q.2 := by simpa only [φ, Prod.mk.injEq, ULift.up.injEq] using h
    exact Prod.ext h'.1 h'.2
  have hψ_inj : Function.Injective ψ := fun p q h ↦ by
    have h' : p.1.down = q.1.down ∧ p.2 = q.2 := by simpa only [ψ, Prod.mk.injEq] using h
    exact Prod.ext (ULift.ext h'.1) h'.2
  apply le_antisymm
  · rw [@neutralizedBowenPremeasure_def (ℕ → Bool) m]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hn ↦ le_iInf fun hcov ↦ ?_
    let I' : Set (ULift.{u} (ℕ → Bool) × ℕ) := φ '' I
    have hI' : I'.Countable := hI.image φ
    have hn' : ∀ p ∈ I', n ≤ p.2 := by
      rintro _ ⟨p, hp, rfl⟩; exact hn p hp
    have hcov' : (Set.univ : Set (ULift.{u} (ℕ → Bool))) ⊆
        ⋃ p ∈ I', @neutralizedBowenBall (ULift.{u} (ℕ → Bool)) m' (fun _ ↦ id) p.2 p.1 ε := by
      intro x _
      obtain ⟨p, hpI, hxp⟩ := mem_iUnion₂.mp (hcov (mem_univ x.down))
      refine mem_iUnion₂.mpr ⟨φ p, ⟨p, hpI, rfl⟩, fun j hj ↦ ?_⟩
      have h := hxp j hj
      simp only [nonautonIter_const, Function.iterate_id, id_eq] at h ⊢
      exact h
    refine (@neutralizedBowenPremeasure_le_tsum (ULift.{u} (ℕ → Bool)) m' _ _ _ _ _ I' hI' hn'
      hcov').trans_eq ?_
    let eqv : I ≃ I' := Equiv.Set.imageOfInjOn φ I hφ_inj.injOn
    exact (eqv.tsum_eq fun q : I' ↦ ENNReal.ofReal (Real.exp (-α * (q.1.2 : ℝ)))).symm
  · rw [@neutralizedBowenPremeasure_def (ULift.{u} (ℕ → Bool)) m']
    refine le_iInf fun I' ↦ le_iInf fun hI' ↦ le_iInf fun hn' ↦ le_iInf fun hcov' ↦ ?_
    let I : Set ((ℕ → Bool) × ℕ) := ψ '' I'
    have hI : I.Countable := hI'.image ψ
    have hn : ∀ p ∈ I, n ≤ p.2 := by
      rintro _ ⟨p, hp, rfl⟩; exact hn' p hp
    have hcov : (Set.univ : Set (ℕ → Bool)) ⊆
        ⋃ p ∈ I, @neutralizedBowenBall (ℕ → Bool) m (fun _ ↦ id) p.2 p.1 ε := by
      intro x _
      obtain ⟨p, hpI', hxp⟩ := mem_iUnion₂.mp (hcov' (mem_univ (ULift.up x)))
      refine mem_iUnion₂.mpr ⟨ψ p, ⟨p, hpI', rfl⟩, fun j hj ↦ ?_⟩
      have h := hxp j hj
      simp only [nonautonIter_const, Function.iterate_id, id_eq] at h ⊢
      exact h
    refine (@neutralizedBowenPremeasure_le_tsum (ℕ → Bool) m _ _ _ _ _ I hI hn hcov).trans_eq ?_
    let eqv : I' ≃ I := Equiv.Set.imageOfInjOn ψ I' hψ_inj.injOn
    exact (eqv.tsum_eq fun q : I ↦ ENNReal.ofReal (Real.exp (-α * (q.1.2 : ℝ)))).symm

private lemma neutralizedBowenEntropy_ulift_id_univ.{u} (m : PseudoMetricSpace (ℕ → Bool)) :
    @neutralizedBowenEntropy (ULift.{u} (ℕ → Bool))
        (PseudoMetricSpace.induced ULift.down m) (fun _ ↦ id) Set.univ =
      @neutralizedBowenEntropy (ℕ → Bool) m (fun _ ↦ id) Set.univ := by
  simp only [@neutralizedBowenEntropy_def, @neutralizedBowenScaleEntropy_def,
    @neutralizedBowenMeasure_def, neutralizedBowenPremeasure_ulift_id_univ.{u} m]

/-- Refutation of topological metric invariance for `neutralizedBowenEntropy`: even on
compact spaces equipped with two metrics inducing the exact same topology, for continuous maps
`f k` and a nonempty compact forward-invariant subset `Z`, neutralized Bowen topological entropy
need not agree across the two metrics. -/
theorem not_forall_neutralizedBowenEntropy_eq_of_compatible_metrics.{u} :
    ¬ ∀ (X : Type u) (τ : TopologicalSpace X) (_ : @CompactSpace X τ)
        (m₁ m₂ : MetricSpace X),
        m₁.toUniformSpace.toTopologicalSpace = τ →
        m₂.toUniformSpace.toTopologicalSpace = τ →
        ∀ (f : ℕ → X → X), (∀ k, @Continuous X X τ τ (f k)) →
        ∀ (Z : Set X), Z.Nonempty → @IsCompact X τ Z → IsNonautonForwardInvariant f Z →
          @neutralizedBowenEntropy X m₁.toPseudoMetricSpace f Z =
            @neutralizedBowenEntropy X m₂.toPseudoMetricSpace f Z := by
  intro hall
  let X' := ULift.{u} (ℕ → Bool)
  let m₁' : MetricSpace X' :=
    @MetricSpace.induced X' (ℕ → Bool) ULift.down ULift.down_injective dyadicCantorMetric
  let m₂' : MetricSpace X' :=
    @MetricSpace.induced X' (ℕ → Bool) ULift.down ULift.down_injective harmonicCantorMetric
  have htop₁ : m₁'.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X') := rfl
  have htop₂ : m₂'.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X') := rfl
  have heq := hall X' inferInstance inferInstance m₁' m₂' htop₁ htop₂ (fun _ ↦ id)
    (fun _ ↦ continuous_id) Set.univ Set.univ_nonempty isCompact_univ
    (isNonautonForwardInvariant_iff.mpr fun _ ↦ mapsTo_id _)
  rw [neutralizedBowenEntropy_ulift_id_univ.{u} dyadicCantorMetric.toPseudoMetricSpace,
    neutralizedBowenEntropy_ulift_id_univ.{u} harmonicCantorMetric.toPseudoMetricSpace] at heq
  exact compatible_metrics_neutralizedBowenEntropy_ne heq

end MetricDependence

/-! ## Section 4: Lower Neutralized Brin–Katok Versus Neutralized Katok Entropy -/

section BrinKatokVsKatok

private lemma lt_exp_neg_mul_of_lt_neg_log_div {u : ℝ≥0∞} {α : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hα : 0 < α)
    (hlt : ENNReal.ofReal α < (-ENNReal.log u).toENNReal / (m : ℝ≥0∞)) :
    u < ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
  by_contra! hle
  have hlog : ((-α * (m : ℝ) : ℝ) : EReal) ≤ ENNReal.log u := by
    have h1 := ENNReal.log_monotone hle
    rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h1
  have hneg : -ENNReal.log u ≤ ((α * (m : ℝ) : ℝ) : EReal) := by
    have h1 := EReal.neg_le_neg_iff.mpr hlog
    rwa [← EReal.coe_neg, show -(-α * (m : ℝ)) = α * (m : ℝ) by ring] at h1
  have hcoe : ((α * (m : ℝ) : ℝ) : EReal) =
      ((ENNReal.ofReal α * (m : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hα.le, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hα.le m.cast_nonneg)]
  have hto : (-ENNReal.log u).toENNReal ≤ ENNReal.ofReal α * (m : ℝ≥0∞) :=
    EReal.toENNReal_le_iff.mpr (hneg.trans_eq hcoe)
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (-ENNReal.log u).toENNReal / (m : ℝ≥0∞) ≤ ENNReal.ofReal α := by
    simpa [ENNReal.mul_div_cancel_right hm0 (ENNReal.natCast_ne_top m)] using
      ENNReal.div_le_div_right hto (m : ℝ≥0∞)
  exact hlt.not_ge hdiv

private lemma measure_inter_ge_of_gt_one_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A U : Set X} (hU : MeasurableSet U) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hA : ENNReal.ofReal (2 * δ) = μ A) (hcov : ENNReal.ofReal (1 - δ) < μ U) :
    ENNReal.ofReal δ ≤ μ (A ∩ U) := by
  have hcompl : μ U + μ Uᶜ = 1 := by rw [measure_add_measure_compl hU, measure_univ]
  have hUc_le : μ Uᶜ ≤ ENNReal.ofReal δ := by
    by_contra! hgt
    have hsum : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ_pos.le, sub_add_cancel, ENNReal.ofReal_one]
    exact lt_irrefl (1 : ℝ≥0∞)
      (hsum.symm.trans_lt ((ENNReal.add_lt_add hcov hgt).trans_eq hcompl))
  have hsub : A ⊆ A ∩ U ∪ Uᶜ := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨hx, hxU⟩
    · exact Or.inr hxU
  have hadd : ENNReal.ofReal δ + ENNReal.ofReal δ ≤ μ (A ∩ U) + ENNReal.ofReal δ := by
    calc ENNReal.ofReal δ + ENNReal.ofReal δ
        = μ A := by
          rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, show δ + δ = 2 * δ by ring, hA]
      _ ≤ μ (A ∩ U ∪ Uᶜ) := measure_mono hsub
      _ ≤ μ (A ∩ U) + μ Uᶜ := measure_union_le _ _
      _ ≤ μ (A ∩ U) + ENNReal.ofReal δ := add_le_add_right hUc_le _
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For any non-autonomous system of continuous maps `f k`, Borel probability measure `μ`, and
positive scale `ε > 0`, the lower neutralized Brin–Katok scale entropy at `ε / 2` is bounded above
by the neutralized Katok scale entropy at `ε`:
$\underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon / 2) \le h_\mu^{NK}(f_{1,\infty}, \varepsilon)$.
-/
theorem lowerNeutralizedBrinKatokScaleEntropy_half_le_neutralizedKatokScaleEntropy
    {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) (μ : Measure X) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    lowerNeutralizedBrinKatokScaleEntropy f μ (ε / 2) ≤ neutralizedKatokScaleEntropy f μ ε := by
  classical
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_le
  have hc_top : c ≠ ⊤ := (hc.trans_le le_top).ne
  let α : ℝ := c.toReal
  have hα_pos : 0 < α := ENNReal.toReal_pos hc0 hc_top
  rw [← ENNReal.ofReal_toReal hc_top] at hc ⊢
  let S : Set X := {x : X | ENNReal.ofReal α < lowerNeutralizedBrinKatokPointwise f μ (ε / 2) x}
  have hμS_pos : 0 < μ S := by
    by_contra hnot
    have hμS0 : μ S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
    have hae : ∀ᵐ x ∂μ, lowerNeutralizedBrinKatokPointwise f μ (ε / 2) x ≤ ENNReal.ofReal α := by
      rw [ae_iff]; convert hμS0 using 2; ext x; simp [S]
    rw [lowerNeutralizedBrinKatokScaleEntropy_def] at hc
    exact hc.not_ge ((lintegral_mono_ae hae).trans_eq (by simp [α]))
  let E : ℕ → Set X := fun n ↦
    {x : X | ∀ m ≥ n,
      μ (neutralizedBowenBall f m x (ε / 2)) < ENNReal.ofReal (Real.exp (-α * (m : ℝ)))}
  have hE_mono : Monotone E := fun _ _ hmn _ hx m hm ↦ hx m (hmn.trans hm)
  have hS_sub : S ⊆ ⋃ n : ℕ, E n := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, lowerNeutralizedBrinKatokPointwise_def] at hx
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((eventually_lt_of_lt_liminf hx).and
      (eventually_ge_atTop 1))
    exact mem_iUnion.mpr ⟨n, fun m hm ↦
      lt_exp_neg_mul_of_lt_neg_log_div (hn m hm).2 hα_pos (hn m hm).1⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, 0 < μ (E k₁) := by
    by_contra! hall0
    have h0 : ∀ k, μ (E k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hall0 k)
    exact hμS_pos.not_ge ((measure_mono hS_sub).trans
      ((measure_iUnion_le E).trans_eq (by simp [h0])))
  let k₂ : ℕ := Nat.floor (4 / ε) + 1
  let n₀ : ℕ := max (max k₁ k₂) 1
  have hμE_pos : 0 < μ (E n₀) :=
    hk₁.trans_le (measure_mono (hE_mono ((le_max_left k₁ k₂).trans (le_max_left _ 1))))
  have hexp_gt_two : 2 < Real.exp ((n₀ : ℝ) * (ε / 2)) := by
    have hk₂_lt : 4 / ε < (n₀ : ℝ) := (Nat.lt_floor_add_one (4 / ε)).trans_le
      (by exact_mod_cast (le_max_right k₁ k₂).trans (le_max_left _ 1))
    have hmul : 2 < (n₀ : ℝ) * (ε / 2) := by have := (div_lt_iff₀ hε).mp hk₂_lt; linarith
    linarith [Real.add_one_le_exp ((n₀ : ℝ) * (ε / 2))]
  let δ₀ : ℝ := (μ (E n₀)).toReal / 2
  have hE_top : μ (E n₀) ≠ ⊤ := measure_ne_top μ _
  have hE_toReal_le_one : (μ (E n₀)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (subset_univ (E n₀))).trans_eq measure_univ)
  have hδ₀_pos : 0 < δ₀ := half_pos (ENNReal.toReal_pos hμE_pos.ne' hE_top)
  have hδ₀_lt_one : δ₀ < 1 := by dsimp only [δ₀]; linarith
  have hpre_ge : ENNReal.ofReal δ₀ ≤ neutralizedKatokPremeasure f n₀ α ε μ δ₀ := by
    rw [neutralizedKatokPremeasure_def]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hn ↦ le_iInf fun hcov ↦ ?_
    let U : Set X := ⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε
    have hinter_ge : ENNReal.ofReal δ₀ ≤ μ (E n₀ ∩ U) :=
      measure_inter_ge_of_gt_one_sub
        (isOpen_biUnion fun p _ ↦ isOpen_neutralizedBowenBall hf p.2 p.1 ε).measurableSet
        hδ₀_pos hδ₀_lt_one (by dsimp only [δ₀]; rw [mul_div_cancel₀ _ two_ne_zero,
          ENNReal.ofReal_toReal hE_top]) hcov
    let I₁ : Set (X × ℕ) := {p ∈ I | (E n₀ ∩ neutralizedBowenBall f p.2 p.1 ε).Nonempty}
    have hI₁_sub : I₁ ⊆ I := fun _ hp ↦ hp.1
    have : Countable I₁ := (hI.mono hI₁_sub).to_subtype
    have hEU_sub : E n₀ ∩ U ⊆
        ⋃ p : I₁, (E n₀ ∩ neutralizedBowenBall f p.1.2 p.1.1 ε) := fun z ⟨hzE, hzU⟩ ↦
      let ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp hzU
      mem_iUnion.mpr ⟨⟨p, hpI, ⟨z, hzE, hzp⟩⟩, ⟨hzE, hzp⟩⟩
    have hterm_le : ∀ p : I₁,
        μ (E n₀ ∩ neutralizedBowenBall f p.1.2 p.1.1 ε) ≤
          ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) := fun p ↦ by
      let y : X := p.2.2.some
      have hyE : y ∈ E n₀ := p.2.2.some_mem.1
      have hyB : y ∈ neutralizedBowenBall f p.1.2 p.1.1 ε := p.2.2.some_mem.2
      have hm_ge : n₀ ≤ p.1.2 := hn p.1 p.2.1
      have hrad_le : 2 * Real.exp (-(p.1.2 : ℝ) * ε) ≤ Real.exp (-(p.1.2 : ℝ) * (ε / 2)) := by
        have hexp_m : 2 ≤ Real.exp ((p.1.2 : ℝ) * (ε / 2)) :=
          hexp_gt_two.le.trans <| Real.exp_le_exp.mpr <|
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge) (half_pos hε).le
        calc 2 * Real.exp (-(p.1.2 : ℝ) * ε)
            ≤ Real.exp ((p.1.2 : ℝ) * (ε / 2)) * Real.exp (-(p.1.2 : ℝ) * ε) :=
              mul_le_mul_of_nonneg_right hexp_m (Real.exp_nonneg _)
          _ = Real.exp (-(p.1.2 : ℝ) * (ε / 2)) := by rw [← Real.exp_add]; ring_nf
      have hsub_half : E n₀ ∩ neutralizedBowenBall f p.1.2 p.1.1 ε ⊆
          neutralizedBowenBall f p.1.2 y (ε / 2) := by
        refine inter_subset_right.trans ((neutralizedBowenBall_subset_two_mul hyB).trans ?_)
        rw [neutralizedBowenBall_def, neutralizedBowenBallAt_def]
        exact nonautonBowenBall_mono_radius hrad_le
      exact (measure_mono hsub_half).trans (hyE p.1.2 hm_ge).le
    calc ENNReal.ofReal δ₀
        ≤ μ (E n₀ ∩ U) := hinter_ge
      _ ≤ μ (⋃ p : I₁, (E n₀ ∩ neutralizedBowenBall f p.1.2 p.1.1 ε)) := measure_mono hEU_sub
      _ ≤ ∑' p : I₁, μ (E n₀ ∩ neutralizedBowenBall f p.1.2 p.1.1 ε) := measure_iUnion_le _
      _ ≤ ∑' p : I₁, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) := tsum_le_tsum hterm_le
      _ ≤ ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
          tsum_comp_le_tsum_of_injective (Set.inclusion_injective hI₁_sub)
            (fun p : I ↦ ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))))
  have hmeas_pos : 0 < neutralizedKatokMeasure f α ε μ δ₀ := by
    rw [neutralizedKatokMeasure_def]
    exact (ENNReal.ofReal_pos.mpr hδ₀_pos).trans_le
      (hpre_ge.trans (le_iSup (fun n ↦ neutralizedKatokPremeasure f n α ε μ δ₀) n₀))
  have hdelta_ge : ENNReal.ofReal α ≤ neutralizedKatokDeltaEntropy f ε μ δ₀ := by
    let α₀ : ℝ≥0 := ⟨α, hα_pos.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hα_pos.le, neutralizedKatokDeltaEntropy_def]
    refine le_iInf₂ fun γ hγ0 ↦ ?_
    by_contra! hlt
    have hle : neutralizedKatokMeasure f α ε μ δ₀ ≤ neutralizedKatokMeasure f (γ : ℝ) ε μ δ₀ :=
      neutralizedKatokMeasure_anti_exp f ε μ δ₀
        (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hlt).le)
    rw [hγ0] at hle
    exact hmeas_pos.not_ge hle
  rw [neutralizedKatokScaleEntropy_def]
  exact hdelta_ge.trans
    (le_iSup (fun δ : {u : ℝ // 0 < u ∧ u < 1} ↦ neutralizedKatokDeltaEntropy f ε μ δ.1)
      ⟨δ₀, hδ₀_pos, hδ₀_lt_one⟩)

/-- Taking `ε → 0⁺`, the lower neutralized Brin–Katok local entropy of a Borel probability measure
`μ` under continuous maps `f k` is bounded above by its neutralized Katok entropy:
$\underline{h}_\mu^{NBK}(f_{1,\infty}) \le h_\mu^{NK}(f_{1,\infty})$. -/
theorem lowerNeutralizedBrinKatokEntropy_le_neutralizedKatokEntropy
    {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) (μ : Measure X) [IsProbabilityMeasure μ] :
    lowerNeutralizedBrinKatokEntropy f μ ≤ neutralizedKatokEntropy f μ := by
  rw [neutralizedKatokEntropy_def]
  refine le_iInf fun ⟨ε, hε⟩ ↦ ?_
  exact (lowerNeutralizedBrinKatokEntropy_le_scaleEntropy f μ (half_pos hε)).trans
    (lowerNeutralizedBrinKatokScaleEntropy_half_le_neutralizedKatokScaleEntropy hf μ hε)

end BrinKatokVsKatok

end Papers.arxiv_2303_10132
