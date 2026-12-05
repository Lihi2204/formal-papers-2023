module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.DiscreteHarmonicProof
public import PaperLib.Statistics.Dependence.OrderStatisticsAssociation

import PaperLib.MeasureTheory.Integral.OrderSimplex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Positive Association for the Discrete Harmonic Model (`s = 1/2`)

Formalization of the discrete case of Theorem 6.1 (`\label{ref}`, `\eqref{one}`) in Section 6 of
Carinci, Franceschini, Gabrielli, Giardinà, and Tsagkarogiannis, *Solvable stationary non
equilibrium states* (`arXiv:2307.02793v2`), proving under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) that $\mu_N^{\rho_A, \rho_B}$ is positively associated in the
sense of Esary–Proschan–Walkup.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## Section 1: Inhomogeneous Product Geometric Measure -/

/-- Success-probability parameter $p(m) = 1 / (1 + \max(m, 0)) \in (0, 1]$ for mean $m \ge 0$. -/
def geometricMeanParam (m : ℝ) : unitInterval :=
  ⟨1 / (1 + max m 0),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [le_max_right m 0]) (by positivity)⟩⟩

/-- Definitional characterization of `geometricMeanParam`. -/
theorem geometricMeanParam_def (m : ℝ) : geometricMeanParam m = ⟨1 / (1 + max m 0),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [le_max_right m 0]) (by positivity)⟩⟩ := by
  rw [geometricMeanParam]

/-- Coercion of `geometricMeanParam m` to `ℝ`. -/
@[simp] theorem geometricMeanParam_coe (m : ℝ) :
    (geometricMeanParam m : ℝ) = 1 / (1 + max m 0) := by rw [geometricMeanParam_def]

/-- For `0 ≤ m`, `(geometricMeanParam m : ℝ) = 1 / (1 + m)`. -/
theorem geometricMeanParam_coe_of_nonneg {m : ℝ} (hm : 0 ≤ m) :
    (geometricMeanParam m : ℝ) = 1 / (1 + m) := by rw [geometricMeanParam_coe, max_eq_left hm]

/-- `geometricMeanParam m` is strictly positive, hence nonzero, for all `m : ℝ`. -/
theorem geometricMeanParam_ne_zero (m : ℝ) : geometricMeanParam m ≠ 0 := fun h ↦ by
  have hval : (geometricMeanParam m : ℝ) = 0 := congr_arg Subtype.val h
  rw [geometricMeanParam_coe] at hval; linarith [show (0 : ℝ) < 1 / (1 + max m 0) by positivity]

/-- `geometricMeanParam` is antitone in the mean parameter. -/
theorem geometricMeanParam_anti {u v : ℝ} (huv : u ≤ v) :
    geometricMeanParam v ≤ geometricMeanParam u := by
  rw [← Subtype.coe_le_coe, geometricMeanParam_coe, geometricMeanParam_coe]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [max_le_max_right 0 huv])

private lemma geometricMeanWeight_eq_geometricMeasure_param {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    geometricMeanWeight m k =
      (ProbabilityTheory.geometricMeasure (geometricMeanParam m)).real {k} := by
  rw [geometricMeanWeight_eq_geometricMeasure_real hm k]; congr 2; ext
  simpa using (geometricMeanParam_coe_of_nonneg hm).symm

/-- Inhomogeneous product geometric measure $\mathcal{G}_{\underline m}$ on `Fin N → ℕ`. -/
def prodGeometricMeasure {N : ℕ} (m : Fin N → ℝ) : Measure (Fin N → ℕ) :=
  Measure.pi fun x ↦ ProbabilityTheory.geometricMeasure (geometricMeanParam (m x))

/-- Definitional characterization of `prodGeometricMeasure`. -/
theorem prodGeometricMeasure_def {N : ℕ} (m : Fin N → ℝ) : prodGeometricMeasure m =
    Measure.pi fun x ↦ ProbabilityTheory.geometricMeasure (geometricMeanParam (m x)) := by
  rw [prodGeometricMeasure]

/-- `prodGeometricMeasure m` is a probability measure on `Fin N → ℕ`. -/
theorem isProbabilityMeasure_prodGeometricMeasure {N : ℕ} (m : Fin N → ℝ) :
    IsProbabilityMeasure (prodGeometricMeasure m) := by
      rw [prodGeometricMeasure_def]; infer_instance

/-- Singleton mass of `prodGeometricMeasure m` equals `ENNReal.ofReal (prodGeometricWeight m η)`. -/
theorem prodGeometricMeasure_singleton {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 ≤ m x) (η : Fin N → ℕ) :
    prodGeometricMeasure m {η} = ENNReal.ofReal (prodGeometricWeight m η) := by
  have hsing : ({η} : Set (Fin N → ℕ)) = Set.univ.pi fun x ↦ {η x} := by ext ζ; simp [funext_iff]
  rw [prodGeometricMeasure_def, hsing, Measure.pi_pi, prodGeometricWeight_apply,
    ENNReal.ofReal_prod_of_nonneg fun x _ ↦ geometricMeanWeight_nonneg (hm x) (η x)]
  exact Finset.prod_congr rfl fun x _ ↦ by
    rw [geometricMeanWeight_eq_geometricMeasure_param (hm x) (η x),
      MeasureTheory.ofReal_measureReal]

/-- Real singleton mass of `prodGeometricMeasure m` equals `prodGeometricWeight m η`. -/
theorem prodGeometricMeasure_real_singleton {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 ≤ m x)
    (η : Fin N → ℕ) : (prodGeometricMeasure m).real {η} = prodGeometricWeight m η := by
  rw [measureReal_def, prodGeometricMeasure_singleton hm η,
    ENNReal.toReal_ofReal (prodGeometricWeight_nonneg hm η)]

private lemma memLp_two_of_bdd_discrete {N : ℕ} {μ : Measure (Fin N → ℕ)} [IsProbabilityMeasure μ]
    {g : (Fin N → ℕ) → ℝ} (hg : ∃ C : ℝ, ∀ η, |g η| ≤ C) : MemLp g 2 μ :=
  let ⟨C, hC⟩ := hg; MemLp.of_bound (measurable_of_countable g).aestronglyMeasurable C
    (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hC η)

private lemma integrable_of_bdd_discrete {N : ℕ} {μ : Measure (Fin N → ℕ)} [IsProbabilityMeasure μ]
    {g : (Fin N → ℕ) → ℝ} (hg : ∃ C : ℝ, ∀ η, |g η| ≤ C) : Integrable g μ :=
  (memLp_two_of_bdd_discrete hg).integrable one_le_two

/-- Expectation of a bounded observable under `prodGeometricMeasure m` as a weighted sum. -/
theorem integral_prodGeometricMeasure {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 ≤ m x)
    {g : (Fin N → ℕ) → ℝ} (hg : ∃ C : ℝ, ∀ η, |g η| ≤ C) :
    ∫ η, g η ∂prodGeometricMeasure m = ∑' η : Fin N → ℕ, g η * prodGeometricWeight m η := by
  have : IsProbabilityMeasure (prodGeometricMeasure m) :=
    isProbabilityMeasure_prodGeometricMeasure m
  rw [MeasureTheory.integral_countable (integrable_of_bdd_discrete hg)]
  exact tsum_congr fun η ↦ by rw [prodGeometricMeasure_real_singleton hm η, smul_eq_mul, mul_comm]

/-- Integrability under `discreteInvariantMeasure` is equivalent to absolute summability. -/
theorem integrable_discreteInvariantMeasure_iff {N : ℕ} {ρA ρB : ℝ} (hρA : 0 ≤ ρA)
    (g : (Fin N → ℕ) → ℝ) : Integrable g (discreteInvariantMeasure N ρA ρB) ↔
      Summable fun η : Fin N → ℕ ↦ |g η| * discreteInvariantWeight N ρA ρB η := by
  rw [discreteInvariantMeasure_def,
    MeasureTheory.integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact summable_congr fun η ↦ by
    rw [ENNReal.toReal_ofReal (discreteInvariantWeight_nonneg N hρA η), Real.norm_eq_abs, mul_comm]

/-- Expectation under `discreteInvariantMeasure N ρA ρB` as a weighted sum. -/
theorem integral_discreteInvariantMeasure {N : ℕ} {ρA : ℝ} (hρA : 0 ≤ ρA) (ρB : ℝ)
    (g : (Fin N → ℕ) → ℝ) : ∫ η, g η ∂discreteInvariantMeasure N ρA ρB =
      ∑' η : Fin N → ℕ, g η * discreteInvariantWeight N ρA ρB η := by
  rw [discreteInvariantMeasure_def,
    MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun η ↦ by
    rw [ENNReal.toReal_ofReal (discreteInvariantWeight_nonneg N hρA η), smul_eq_mul, mul_comm]

/-! ## Section 2: Step 1 — Positive Association of Product Geometric Measures -/

/-- **Step 1 (Esary–Proschan–Walkup, Theorem 2.1):** every product geometric measure
`prodGeometricMeasure m` on `Fin N → ℕ` is positively associated. -/
theorem prodGeometricMeasure_isAssociated {N : ℕ} (m : Fin N → ℝ) :
    ProbabilityTheory.IsAssociated (id : (Fin N → ℕ) → (Fin N → ℕ)) (prodGeometricMeasure m) := by
  rw [prodGeometricMeasure_def]; exact ProbabilityTheory.isAssociated_id_pi_of_linearOrder _

/-! ## Section 3: Step 2 — Monotonicity via Stochastic Domination and Continuity -/

private lemma geometricMeasure_Ici_eq_tsum {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    ProbabilityTheory.geometricMeasure (geometricMeanParam m) {k : ℕ | n ≤ k} =
      ∑' k : ℕ, if n ≤ k then ENNReal.ofReal (geometricMeanWeight m k) else 0 := by
  rw [ProbabilityTheory.geometricMeasure_eq (geometricMeanParam_ne_zero m),
    Measure.sum_apply _ MeasurableSet.of_discrete]
  exact tsum_congr fun k ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      ← ProbabilityTheory.geometricMeasure_singleton (geometricMeanParam_ne_zero m) k,
      ← MeasureTheory.ofReal_measureReal, ← geometricMeanWeight_eq_geometricMeasure_param hm k]
    by_cases hnk : n ≤ k <;> simp [Set.indicator, hnk]

private lemma sub_zero_eq_sum_range (f : ℕ → ℝ) :
    ∀ k : ℕ, f k - f 0 = ∑ j ∈ Finset.range k, (f (j + 1) - f j)
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, ← sub_zero_eq_sum_range f n]; ring

private lemma tsum_geometricMeanWeight_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f : ℕ → ℝ} (hf_mono : Monotone f) (hf_bdd : ∃ C : ℝ, ∀ k, |f k| ≤ C) :
    ∑' k : ℕ, f k * geometricMeanWeight u k ≤ ∑' k : ℕ, f k * geometricMeanWeight v k := by
  have hv : 0 ≤ v := hu.trans huv; rcases hf_bdd with ⟨C, hC⟩
  have hsum_sub : ∀ {m : ℝ}, 0 ≤ m → Summable fun k : ℕ ↦ (f k - f 0) * geometricMeanWeight m k :=
    fun hm ↦ Summable.of_norm_bounded
      ((hasSum_geometricMeanWeight hm).summable.mul_left (C + |f 0|)) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (geometricMeanWeight_nonneg hm k)]
        exact mul_le_mul_of_nonneg_right ((abs_sub (f k) (f 0)).trans (add_le_add (hC k) le_rfl))
          (geometricMeanWeight_nonneg hm k)
  have htail : ∀ {m : ℝ}, 0 ≤ m →
      ENNReal.ofReal (∑' k : ℕ, (f k - f 0) * geometricMeanWeight m k) = ∑' j : ℕ,
        ENNReal.ofReal (f (j + 1) - f j) *
          ProbabilityTheory.geometricMeasure (geometricMeanParam m) {k : ℕ | j + 1 ≤ k} := by
    intro m hm
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (sub_nonneg.mpr (hf_mono (Nat.zero_le k)))
      (geometricMeanWeight_nonneg hm k)) (hsum_sub hm)]
    simp_rw [show ∀ k : ℕ, ENNReal.ofReal ((f k - f 0) * geometricMeanWeight m k) =
        ∑' j : ℕ, if j < k then ENNReal.ofReal (f (j + 1) - f j) *
          ENNReal.ofReal (geometricMeanWeight m k) else 0 from fun k ↦ by
      rw [sub_zero_eq_sum_range f k, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (hf_mono (Nat.le_succ j))) (geometricMeanWeight_nonneg hm k),
        tsum_eq_sum (s := Finset.range k) (fun j hj ↦ by rw [Finset.mem_range] at hj; simp [hj])]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          ENNReal.ofReal_mul (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))]]
    rw [tsum_comm]
    exact tsum_congr fun j ↦ by
      rw [geometricMeasure_Ici_eq_tsum hm (j + 1), ← ENNReal.tsum_mul_left]
      exact tsum_congr fun k ↦ by by_cases hjk : j < k <;> simp [hjk]
  have hsdom := ProbabilityTheory.stochasticallyDominates_geometricMeasure
    (geometricMeanParam_ne_zero u) (geometricMeanParam_ne_zero v) (geometricMeanParam_anti huv)
  have hsub_le : (∑' k : ℕ, (f k - f 0) * geometricMeanWeight u k) ≤
      ∑' k : ℕ, (f k - f 0) * geometricMeanWeight v k :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun k ↦ mul_nonneg
      (sub_nonneg.mpr (hf_mono (Nat.zero_le k))) (geometricMeanWeight_nonneg hv k))).mp <| by
      rw [htail hu, htail hv]
      exact tsum_le_tsum fun j ↦
        mul_le_mul_of_nonneg_left (hsdom.measure_ge_le (j + 1)) (zero_le : (0 : ℝ≥0∞) ≤ _)
  have hdecomp : ∀ {m : ℝ}, 0 ≤ m → (∑' k : ℕ, f k * geometricMeanWeight m k) =
      f 0 + ∑' k : ℕ, (f k - f 0) * geometricMeanWeight m k := by
    intro m hm
    rw [show (∑' k : ℕ, f k * geometricMeanWeight m k) = (∑' k : ℕ, f 0 * geometricMeanWeight m k) +
        ∑' k : ℕ, (f k - f 0) * geometricMeanWeight m k by
      rw [← ((hasSum_geometricMeanWeight hm).summable.mul_left (f 0)).tsum_add (hsum_sub hm)]
      exact tsum_congr fun _ ↦ by ring, tsum_mul_left, tsum_geometricMeanWeight hm, mul_one]
  rw [hdecomp hu, hdecomp hv]; linarith

private lemma summable_bdd_mul_prodGeometricWeight {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x, 0 ≤ m x) {g : (Fin N → ℕ) → ℝ} (hg : ∃ C : ℝ, ∀ η, |g η| ≤ C) :
    Summable fun η : Fin N → ℕ ↦ g η * prodGeometricWeight m η :=
  let ⟨C, hC⟩ := hg
  Summable.of_norm_bounded ((hasSum_prodGeometricWeight hm).summable.mul_left C) fun η ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodGeometricWeight_nonneg hm η)]
    exact mul_le_mul_of_nonneg_right (hC η) (prodGeometricWeight_nonneg hm η)

private lemma tsum_prodGeometricWeight_mono {N : ℕ} {m m' : Fin N → ℝ}
    (hm : ∀ x, 0 ≤ m x) (hmm' : m ≤ m') {g : (Fin N → ℕ) → ℝ}
    (hg_mono : Monotone g) (hg_bdd : ∃ C : ℝ, ∀ η, |g η| ≤ C) :
    ∑' η : Fin N → ℕ, g η * prodGeometricWeight m η ≤
      ∑' η : Fin N → ℕ, g η * prodGeometricWeight m' η := by
  induction N with
  | zero => rw [Subsingleton.elim m m']
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    let mt : Fin n → ℝ := fun i ↦ m i.succ
    let mt' : Fin n → ℝ := fun i ↦ m' i.succ
    have hm0' : 0 ≤ m' 0 := (hm 0).trans (hmm' 0)
    have hmt : ∀ i, 0 ≤ mt i := fun i ↦ hm i.succ
    have hpt : ∀ (u : ℝ) (ut : Fin n → ℝ) (p : ℕ × (Fin n → ℕ)),
        g (e p) * prodGeometricWeight (Fin.cons u ut) (e p) =
          g (Fin.cons p.1 p.2) * (geometricMeanWeight u p.1 * prodGeometricWeight ut p.2) :=
      fun u ut ⟨_, _⟩ ↦ by
        dsimp only [e, Fin.consEquiv, Equiv.coe_fn_mk]
        rw [prodGeometricWeight_apply, Fin.prod_univ_succ, prodGeometricWeight_apply]; rfl
    have hsplit : ∀ u ut, (∑' η, g η * prodGeometricWeight (Fin.cons u ut) η) =
        ∑' p : ℕ × (Fin n → ℕ), g (Fin.cons p.1 p.2) *
          (geometricMeanWeight u p.1 * prodGeometricWeight ut p.2) :=
      fun u ut ↦ by rw [← e.tsum_eq]; exact tsum_congr (hpt u ut)
    have hsum : ∀ u ut, 0 ≤ u → (∀ i, 0 ≤ ut i) → Summable fun p : ℕ × (Fin n → ℕ) ↦
        g (Fin.cons p.1 p.2) * (geometricMeanWeight u p.1 * prodGeometricWeight ut p.2) :=
      fun u ut hu hut ↦ ((e.summable_iff).mpr
        (summable_bdd_mul_prodGeometricWeight (Fin.cases hu hut) hg_bdd)).congr (hpt u ut)
    rw [show m = Fin.cons (m 0) mt by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i,
      show m' = Fin.cons (m' 0) mt' by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i]
    refine le_trans (b := ∑' η, g η * prodGeometricWeight (Fin.cons (m' 0) mt) η) ?_ ?_
    · rw [hsplit (m 0) mt, hsplit (m' 0) mt]
      let sw : (Fin n → ℕ) × ℕ ≃ ℕ × (Fin n → ℕ) := Equiv.prodComm _ _
      rw [← sw.tsum_eq, ← sw.tsum_eq]
      have hs1 := (sw.summable_iff).mpr (hsum (m 0) mt (hm 0) hmt)
      have hs2 := (sw.summable_iff).mpr (hsum (m' 0) mt hm0' hmt)
      dsimp only [Function.comp_def] at hs1 hs2
      rw [hs1.tsum_prod, hs2.tsum_prod]
      refine Summable.tsum_le_tsum (fun η' ↦ ?_) hs1.prod hs2.prod
      dsimp only [sw, Equiv.prodComm_apply, Prod.swap]
      have hrew : ∀ u, (∑' k, g (Fin.cons k η') * (geometricMeanWeight u k *
          prodGeometricWeight mt η')) =
          (∑' k, g (Fin.cons k η') * geometricMeanWeight u k) * prodGeometricWeight mt η' :=
        fun u ↦ by rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
      rw [hrew (m 0), hrew (m' 0)]
      exact mul_le_mul_of_nonneg_right (tsum_geometricMeanWeight_mono (hm 0) (hmm' 0)
        (fun _ _ hk ↦ hg_mono fun i ↦ Fin.cases hk (fun _ ↦ le_rfl) i)
        (let ⟨C, hC⟩ := hg_bdd; ⟨C, fun _ ↦ hC _⟩)) (prodGeometricWeight_nonneg hmt η')
    · rw [hsplit (m' 0) mt, hsplit (m' 0) mt']
      have hs1 := hsum (m' 0) mt hm0' hmt
      have hs2 := hsum (m' 0) mt' hm0' fun i ↦ (hmt i).trans (hmm' i.succ)
      rw [hs1.tsum_prod, hs2.tsum_prod]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hs1.prod hs2.prod
      have hrew : ∀ ut, (∑' η', g (Fin.cons k η') *
          (geometricMeanWeight (m' 0) k * prodGeometricWeight ut η')) =
          geometricMeanWeight (m' 0) k * ∑' η', g (Fin.cons k η') * prodGeometricWeight ut η' :=
        fun ut ↦ by rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
      rw [hrew mt, hrew mt']
      exact mul_le_mul_of_nonneg_left (ih hmt (fun i ↦ hmm' i.succ)
        (fun _ _ hη ↦ hg_mono fun i ↦ Fin.cases le_rfl (fun j ↦ hη j) i)
        (let ⟨C, hC⟩ := hg_bdd; ⟨C, fun _ ↦ hC _⟩)) (geometricMeanWeight_nonneg hm0' k)

/-- **Step 2 (monotonicity via stochastic domination):** for bounded monotone `g` and nonnegative
mean vectors `m ≤ m'`, `∫ g ∂prodGeometricMeasure m ≤ ∫ g ∂prodGeometricMeasure m'`. -/
theorem integral_prodGeometricMeasure_mono {N : ℕ} {m m' : Fin N → ℝ}
    (hm : ∀ x, 0 ≤ m x) (hmm' : m ≤ m') {g : (Fin N → ℕ) → ℝ}
    (hg_mono : Monotone g) (hg_bdd : ∃ C : ℝ, ∀ η, |g η| ≤ C) :
    ∫ η, g η ∂prodGeometricMeasure m ≤ ∫ η, g η ∂prodGeometricMeasure m' := by
  rw [integral_prodGeometricMeasure hm hg_bdd,
    integral_prodGeometricMeasure (fun x ↦ (hm x).trans (hmm' x)) hg_bdd]
  exact tsum_prodGeometricWeight_mono hm hmm' hg_mono hg_bdd

private lemma summable_prod_pow_div {N : ℕ} {ρB : ℝ} (hρB : 0 ≤ ρB) :
    Summable fun η : Fin N → ℕ ↦ ∏ x : Fin N, (ρB / (1 + ρB)) ^ η x := by
  have h1B : 1 + ρB ≠ 0 := by linarith
  refine ((hasSum_prodGeometricWeight (fun _ : Fin N ↦ hρB)).summable.mul_left
    ((1 + ρB) ^ N)).congr fun η ↦ ?_
  rw [show (1 + ρB) ^ N = ∏ _ : Fin N, (1 + ρB) by simp, prodGeometricWeight_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [geometricMeanWeight_apply]; field_simp [h1B]

private lemma norm_mul_prodGeometricWeight_le {N : ℕ} {m : Fin N → ℝ} {ρB C : ℝ}
    (hm0 : ∀ x, 0 ≤ m x) (hmB : ∀ x, m x ≤ ρB) {g : (Fin N → ℕ) → ℝ} (hC : ∀ η, |g η| ≤ C)
    (η : Fin N → ℕ) : ‖g η * prodGeometricWeight m η‖ ≤ C * ∏ x : Fin N, (ρB / (1 + ρB)) ^ η x := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodGeometricWeight_nonneg hm0 η)]
  exact mul_le_mul (hC η) (prodGeometricWeight_le_prod_pow hm0 hmB η)
    (prodGeometricWeight_nonneg hm0 η) ((abs_nonneg (g 0)).trans (hC 0))

/-- Continuity of `m ↦ ∫ η, g η ∂prodGeometricMeasure m` on `[ρA, ρB]^N` for bounded `g`. -/
theorem continuousOn_integral_prodGeometricMeasure {N : ℕ} {ρA ρB : ℝ}
    (hρA : 0 ≤ ρA) (hρAB : ρA ≤ ρB) {g : (Fin N → ℕ) → ℝ} (hg_bdd : ∃ C : ℝ, ∀ η, |g η| ≤ C) :
    ContinuousOn (fun m : Fin N → ℝ ↦ ∫ η, g η ∂prodGeometricMeasure m)
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc ρA ρB) := by
  rcases hg_bdd with ⟨C, hC⟩
  exact (continuousOn_tsum (u := fun η : Fin N → ℕ ↦ C * ∏ x : Fin N, (ρB / (1 + ρB)) ^ η x)
    (fun η ↦ continuousOn_const.mul ((continuousOn_prodGeometricWeight η).mono fun _ hm x _ ↦
      hρA.trans (hm x (Set.mem_univ x)).1))
    ((summable_prod_pow_div (hρA.trans hρAB)).mul_left C) fun η _ hm ↦
      norm_mul_prodGeometricWeight_le (fun x ↦ hρA.trans (hm x (Set.mem_univ x)).1)
        (fun x ↦ (hm x (Set.mem_univ x)).2) hC η).congr fun _ hm ↦
    integral_prodGeometricMeasure (fun x ↦ hρA.trans (hm x (Set.mem_univ x)).1) ⟨C, hC⟩

/-! ## Section 4: Ordered-Simplex Mixture Formula -/

/-- Mixture expectation formula: for `0 ≤ ρA < ρB` and bounded `g`, the expectation of `g` under
`discreteInvariantMeasure N ρA ρB` equals the `orderSimplexUniform N ρA ρB`-average of
`∫ η, g η ∂prodGeometricMeasure m`. -/
theorem integral_discreteInvariantMeasure_eq_orderSimplexUniform {N : ℕ} {ρA ρB : ℝ}
    (hρA : 0 ≤ ρA) (hρAB : ρA < ρB) {g : (Fin N → ℕ) → ℝ} (hg_bdd : ∃ C : ℝ, ∀ η, |g η| ≤ C) :
    ∫ η, g η ∂discreteInvariantMeasure N ρA ρB =
      ∫ m, (∫ η, g η ∂prodGeometricMeasure m) ∂MeasureTheory.orderSimplexUniform N ρA ρB := by
  let Δ := MeasureTheory.orderSimplex N ρA ρB
  rcases hg_bdd with ⟨C, hC⟩
  have hF_int : ∀ η : Fin N → ℕ,
      Integrable (fun m ↦ g η * prodGeometricWeight m η) (volume.restrict Δ) :=
    fun η ↦ (integrableOn_prodGeometricWeight N hρA η).const_mul (g η)
  have hF_sum : Summable fun η : Fin N → ℕ ↦ ∫ m in Δ, ‖g η * prodGeometricWeight m η‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun η ↦ (setIntegral_mono_on (hF_int η).norm
        (integrableOn_const (hs := (isCompact_orderSimplex N ρA ρB).measure_lt_top.ne))
        (measurableSet_orderSimplex N ρA ρB) fun _ hm ↦ norm_mul_prodGeometricWeight_le
          (fun x ↦ hρA.trans (hm.2 x).1)
            (fun x ↦ (hm.2 x).2) hC η).trans_eq (by simp [smul_eq_mul]))
      (((summable_prod_pow_div (hρA.trans hρAB.le)).mul_left C).mul_left (volume.real Δ))
  rw [integral_discreteInvariantMeasure hρA ρB g, MeasureTheory.integral_orderSimplexUniform]
  simp_rw [show ∀ η : Fin N → ℕ, g η * discreteInvariantWeight N ρA ρB η =
      (volume.real Δ)⁻¹ * ∫ m in Δ, g η * prodGeometricWeight m η from
    fun η ↦ by rw [discreteInvariantWeight_def, integral_const_mul]; ring]
  rw [tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun η m ↦ g η * prodGeometricWeight m η) hF_int hF_sum]
  congr 1
  exact setIntegral_congr_fun (measurableSet_orderSimplex N ρA ρB) fun _ hm ↦
    (integral_prodGeometricMeasure (fun x ↦ hρA.trans (hm.2 x).1) ⟨C, hC⟩).symm

/-! ## Section 5: Step 3 and Theorem 6.1 (Discrete Association) -/

private def clampBox {N : ℕ} (ρA ρB : ℝ) (m : Fin N → ℝ) : Fin N → ℝ :=
    fun x ↦ max ρA (min ρB (m x))

private lemma clamped_tilde_props {N : ℕ} {ρA ρB : ℝ} (hρA : 0 ≤ ρA) (hρAB : ρA < ρB)
    {g : (Fin N → ℕ) → ℝ} (hg_mono : Monotone g) {C : ℝ} (hC : ∀ η, |g η| ≤ C) :
    let gt : (Fin N → ℝ) → ℝ := fun m ↦ ∫ η, g η ∂prodGeometricMeasure (clampBox ρA ρB m)
    Monotone gt ∧ Continuous gt ∧ MemLp gt 2 (MeasureTheory.orderSimplexUniform N ρA ρB) ∧
      ∫ m, gt m ∂MeasureTheory.orderSimplexUniform N ρA ρB =
        ∫ η, g η ∂discreteInvariantMeasure N ρA ρB := by
  have : IsProbabilityMeasure (MeasureTheory.orderSimplexUniform N ρA ρB) :=
    MeasureTheory.isProbabilityMeasure_orderSimplexUniform hρAB
  have hmem : ∀ m, clampBox ρA ρB m ∈ Set.univ.pi fun _ : Fin N ↦ Set.Icc ρA ρB :=
    fun _ _ _ ↦ ⟨le_max_left _ _, max_le hρAB.le (min_le_left _ _)⟩
  have hcont : Continuous (fun m ↦ ∫ η, g η ∂prodGeometricMeasure (clampBox ρA ρB m)) :=
    (continuousOn_integral_prodGeometricMeasure hρA hρAB.le ⟨C, hC⟩).comp_continuous
      (continuous_pi fun x ↦ continuous_const.max (continuous_const.min (continuous_apply x))) hmem
  refine ⟨fun m₁ _ hm ↦ integral_prodGeometricMeasure_mono (fun x ↦ hρA.trans (hmem m₁ x trivial).1)
      (fun x ↦ max_le_max_left ρA (min_le_min_left ρB (hm x))) hg_mono ⟨C, hC⟩, hcont,
    MemLp.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun m ↦ by
      have : IsProbabilityMeasure (prodGeometricMeasure (clampBox ρA ρB m)) :=
        isProbabilityMeasure_prodGeometricMeasure _
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono (integrable_of_bdd_discrete ⟨C, hC⟩).norm (integrable_const C)
          fun η ↦ by rw [Real.norm_eq_abs]; exact hC η).trans_eq (by simp))), ?_⟩
  rw [integral_discreteInvariantMeasure_eq_orderSimplexUniform hρA hρAB ⟨C, hC⟩,
    MeasureTheory.integral_orderSimplexUniform, MeasureTheory.integral_orderSimplexUniform]
  congr 1
  exact setIntegral_congr_fun (measurableSet_orderSimplex N ρA ρB) fun m hm ↦ by
    rw [show clampBox ρA ρB m = m from funext fun x ↦ by
      simp only [clampBox, min_eq_right (hm.2 x).2, max_eq_right (hm.2 x).1]]

/-- **Bounded discrete covariance inequality (Step 3):** for `0 ≤ ρA < ρB` and bounded monotone
observables `g, h`, `0 ≤ cov[g, h; discreteInvariantMeasure N ρA ρB]`. -/
theorem discreteInvariantMeasure_cov_nonneg_of_bdd {N : ℕ} {ρA ρB : ℝ}
    (hρA : 0 ≤ ρA) (hρAB : ρA < ρB) {g h : (Fin N → ℕ) → ℝ} (hg_mono : Monotone g)
    (hh_mono : Monotone h) (hg_bdd : ∃ C : ℝ, ∀ η, |g η| ≤ C) (hh_bdd : ∃ C : ℝ, ∀ η, |h η| ≤ C) :
    0 ≤ cov[g, h; discreteInvariantMeasure N ρA ρB] := by
  have : IsProbabilityMeasure (discreteInvariantMeasure N ρA ρB) :=
    isProbabilityMeasure_discreteInvariantMeasure N hρA hρAB
  have : IsProbabilityMeasure (MeasureTheory.orderSimplexUniform N ρA ρB) :=
    MeasureTheory.isProbabilityMeasure_orderSimplexUniform hρAB
  rcases hg_bdd with ⟨Cg, hCg⟩; rcases hh_bdd with ⟨Ch, hCh⟩
  have hgh_bdd : ∃ C : ℝ, ∀ η, |g η * h η| ≤ C := ⟨Cg * Ch, fun η ↦ by
    rw [abs_mul]; exact mul_le_mul (hCg η) (hCh η) (abs_nonneg _)
      ((abs_nonneg (g 0)).trans (hCg 0))⟩
  obtain ⟨hgt_m, hgt_c, hgt_l2, hgt_eq⟩ := clamped_tilde_props hρA hρAB hg_mono hCg
  obtain ⟨hht_m, hht_c, hht_l2, hht_eq⟩ := clamped_tilde_props hρA hρAB hh_mono hCh
  have hstep3 :=
    (ProbabilityTheory.isAssociated_orderSimplexUniform hρAB).integral_mul_ge_mul_integral
      hgt_m hht_m hgt_c.measurable hht_c.measurable (hgt_l2.integrable one_le_two)
      (hht_l2.integrable one_le_two) (hgt_l2.integrable_mul hht_l2)
  rw [ProbabilityTheory.covariance_eq_sub (memLp_two_of_bdd_discrete ⟨Cg, hCg⟩)
    (memLp_two_of_bdd_discrete ⟨Ch, hCh⟩), sub_nonneg]
  dsimp only [id_eq] at hstep3; rw [hgt_eq, hht_eq] at hstep3
  refine hstep3.trans ?_
  change _ ≤ ∫ η, g η * h η ∂discreteInvariantMeasure N ρA ρB
  rw [integral_discreteInvariantMeasure_eq_orderSimplexUniform hρA hρAB hgh_bdd,
    MeasureTheory.integral_orderSimplexUniform, MeasureTheory.integral_orderSimplexUniform]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((hgt_c.mul hht_c).continuousOn.integrableOn_compact (isCompact_orderSimplex N ρA ρB))
    (((continuousOn_integral_prodGeometricMeasure hρA hρAB.le hgh_bdd).mono
      fun _ (hm : _ ∈ orderSimplex N ρA ρB) x _ ↦ (mem_orderSimplex.mp hm).2 x).integrableOn_compact
      (isCompact_orderSimplex N ρA ρB))
    (measurableSet_orderSimplex N ρA ρB) fun m hm ↦ ?_) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have : IsProbabilityMeasure (prodGeometricMeasure m) :=
    isProbabilityMeasure_prodGeometricMeasure m
  rw [show clampBox ρA ρB m = m from funext fun x ↦ by
    simp only [clampBox, min_eq_right (hm.2 x).2, max_eq_right (hm.2 x).1]]
  exact (prodGeometricMeasure_isAssociated m).integral_mul_ge_mul_integral hg_mono hh_mono
    (measurable_of_countable g) (measurable_of_countable h) (integrable_of_bdd_discrete ⟨Cg, hCg⟩)
    (integrable_of_bdd_discrete ⟨Ch, hCh⟩) (integrable_of_bdd_discrete hgh_bdd)

private def clampReal (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma clampReal_props (n : ℕ) :
    Monotone (clampReal n) ∧ (∀ x, |clampReal n x| ≤ (n : ℝ)) ∧ (∀ x, |clampReal n x| ≤ |x|) :=
  ⟨fun _ _ h ↦ max_le_max_left _ (min_le_min_left _ h),
   fun _ ↦ abs_le.mpr ⟨le_max_left _ _,
     max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩,
   fun x ↦ abs_le.mpr ⟨le_max_iff.mpr (Or.inr (le_min
     (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x]) (neg_abs_le x))),
     max_le (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x])
       ((min_le_right _ _).trans (le_abs_self x))⟩⟩

/-- **Theorem 6.1 (discrete part):** for all `N : ℕ` and `0 ≤ ρA < ρB`, the
discrete invariant measure `discreteInvariantMeasure N ρA ρB` is positively associated. -/
theorem discreteInvariantMeasure_isAssociated_of_nonneg {N : ℕ} {ρA ρB : ℝ}
    (hρA : 0 ≤ ρA) (hρAB : ρA < ρB) : ProbabilityTheory.IsAssociated
      (id : (Fin N → ℕ) → (Fin N → ℕ)) (discreteInvariantMeasure N ρA ρB) := by
  have : IsProbabilityMeasure (discreteInvariantMeasure N ρA ρB) :=
    isProbabilityMeasure_discreteInvariantMeasure N hρA hρAB
  rw [ProbabilityTheory.isAssociated_iff]; intro f g hf_mono hg_mono _ _ hf_mem hg_mem
  let μ := discreteInvariantMeasure N ρA ρB
  change MemLp f 2 μ at hf_mem; change MemLp g 2 μ at hg_mem
  have htend : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ clampReal n x) atTop (𝓝 x) := fun x ↦
    tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ by
      have hb := abs_le.mp ((Nat.le_ceil |x|).trans (Nat.cast_le.mpr hn))
      simp only [clampReal, min_eq_right hb.2, max_eq_right hb.1]
  have hle_n : ∀ n : ℕ, (∫ η, clampReal n (f η) ∂μ) * (∫ η, clampReal n (g η) ∂μ) ≤
      ∫ η, clampReal n (f η) * clampReal n (g η) ∂μ := fun n ↦ by
    have hfb : ∃ C, ∀ η, |clampReal n (f η)| ≤ C := ⟨(n : ℝ), fun _ ↦ (clampReal_props n).2.1 _⟩
    have hgb : ∃ C, ∀ η, |clampReal n (g η)| ≤ C := ⟨(n : ℝ), fun _ ↦ (clampReal_props n).2.1 _⟩
    have hcov := discreteInvariantMeasure_cov_nonneg_of_bdd hρA hρAB
      ((clampReal_props n).1.comp hf_mono) ((clampReal_props n).1.comp hg_mono) hfb hgb
    change 0 ≤ cov[fun η ↦ clampReal n (f η), fun η ↦ clampReal n (g η); μ] at hcov
    rw [ProbabilityTheory.covariance_eq_sub (memLp_two_of_bdd_discrete hfb)
      (memLp_two_of_bdd_discrete hgb)] at hcov
    exact sub_nonneg.mp hcov
  have hlim : ∀ {φ : (Fin N → ℕ) → ℝ}, Integrable φ μ →
      Tendsto (fun n ↦ ∫ η, clampReal n (φ η) ∂μ) atTop (𝓝 (∫ η, φ η ∂μ)) := fun {φ} hφ ↦
    tendsto_integral_of_dominated_convergence (fun η ↦ ‖φ η‖)
      (fun n ↦ (measurable_of_countable fun η ↦ clampReal n (φ η)).aestronglyMeasurable) hφ.norm
      (fun n ↦ Eventually.of_forall fun η ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (clampReal_props n).2.2 (φ η))
      (Eventually.of_forall fun η ↦ htend (φ η))
  have hfg_lim : Tendsto (fun n ↦ ∫ η, clampReal n (f η) * clampReal n (g η) ∂μ) atTop
      (𝓝 (∫ η, f η * g η ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun η ↦ ‖f η * g η‖)
      (fun n ↦ (measurable_of_countable fun η ↦ clampReal n (f η) * clampReal n (g η)
        ).aestronglyMeasurable) (hf_mem.integrable_mul hg_mem).norm
      (fun n ↦ Eventually.of_forall fun η ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((clampReal_props n).2.2 (f η)) ((clampReal_props n).2.2 (g η))
          (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun η ↦ (htend (f η)).mul (htend (g η)))
  change 0 ≤ cov[f, g; μ]; rw [ProbabilityTheory.covariance_eq_sub hf_mem hg_mem, sub_nonneg]
  exact le_of_tendsto_of_tendsto ((hlim (hf_mem.integrable one_le_two)).mul
    (hlim (hg_mem.integrable one_le_two))) hfg_lim (Eventually.of_forall hle_n)

/-- **Theorem 6.1 (discrete part, reservoir parametrization):** for `N : ℕ` and `0 < βA < βB < 1`,
`discreteInvariantMeasure N (reservoirDensity βA) (reservoirDensity βB)` is positively
associated. -/
theorem discreteInvariantMeasure_isAssociated {N : ℕ} {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1) : ProbabilityTheory.IsAssociated
      (id : (Fin N → ℕ) → (Fin N → ℕ))
      (discreteInvariantMeasure N (reservoirDensity βA) (reservoirDensity βB)) :=
  discreteInvariantMeasure_isAssociated_of_nonneg
    (reservoirDensity_pos hβA0 (hβAB.trans hβB1)).le (reservoirDensity_lt_of_lt hβAB hβB1)

/-- **Equation `\eqref{one}` (integrable series form of Theorem 6.1):** for `0 ≤ ρA < ρB` and
monotone `g, h` with absolutely summable expectations and product expectation under
`discreteInvariantWeight N ρA ρB`, the product expectation is at least the product of expectations.
-/
theorem discreteInvariantWeight_tsum_mul_ge_mul_tsum {N : ℕ} {ρA ρB : ℝ}
    (hρA : 0 ≤ ρA) (hρAB : ρA < ρB) {g h : (Fin N → ℕ) → ℝ} (hg : Monotone g) (hh : Monotone h)
    (hg_sum : Summable fun η : Fin N → ℕ ↦ |g η| * discreteInvariantWeight N ρA ρB η)
    (hh_sum : Summable fun η : Fin N → ℕ ↦ |h η| * discreteInvariantWeight N ρA ρB η)
    (hgh_sum : Summable fun η : Fin N → ℕ ↦ |g η * h η| * discreteInvariantWeight N ρA ρB η) :
    (∑' η : Fin N → ℕ, g η * discreteInvariantWeight N ρA ρB η) *
        (∑' η : Fin N → ℕ, h η * discreteInvariantWeight N ρA ρB η) ≤
      ∑' η : Fin N → ℕ, (g η * h η) * discreteInvariantWeight N ρA ρB η := by
  have : IsProbabilityMeasure (discreteInvariantMeasure N ρA ρB) :=
    isProbabilityMeasure_discreteInvariantMeasure N hρA hρAB
  have hle :=
    (discreteInvariantMeasure_isAssociated_of_nonneg hρA hρAB).integral_mul_ge_mul_integral
      hg hh (measurable_of_countable g) (measurable_of_countable h)
      ((integrable_discreteInvariantMeasure_iff hρA g).mpr hg_sum)
      ((integrable_discreteInvariantMeasure_iff hρA h).mpr hh_sum)
      ((integrable_discreteInvariantMeasure_iff hρA (fun η ↦ g η * h η)).mpr hgh_sum)
  dsimp only [id_eq] at hle
  rw [integral_discreteInvariantMeasure hρA ρB g, integral_discreteInvariantMeasure hρA ρB h,
    integral_discreteInvariantMeasure hρA ρB (fun η ↦ g η * h η)] at hle; exact hle

/-! ## Section 6: Concrete Non-Vacuity Witness -/

private lemma discreteInvariantWeight_pos_of_pos {N : ℕ} {ρA ρB : ℝ}
    (hρA : 0 < ρA) (hρAB : ρA < ρB) (η : Fin N → ℕ) : 0 < discreteInvariantWeight N ρA ρB η := by
  rw [discreteInvariantWeight_def]
  have hvol : 0 < volume.real (MeasureTheory.orderSimplex N ρA ρB) := by
    rw [MeasureTheory.volume_real_orderSimplex N hρAB.le]
    exact div_pos (pow_pos (sub_pos.mpr hρAB) N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have h1A : 0 < 1 + ρA := by linarith
  have h1B : 0 < 1 + ρB := by linarith
  let c : ℝ := ∏ x : Fin N, (1 / (1 + ρB)) * (ρA / (1 + ρA)) ^ η x
  refine mul_pos (inv_pos.mpr hvol)
    ((mul_pos hvol (Finset.prod_pos fun _ _ ↦ by positivity : 0 < c)).trans_le ?_)
  rw [show volume.real (MeasureTheory.orderSimplex N ρA ρB) * c =
      ∫ _ in MeasureTheory.orderSimplex N ρA ρB, c by simp [smul_eq_mul]]
  refine setIntegral_mono_on
    (integrableOn_const (hs := (isCompact_orderSimplex N ρA ρB).measure_lt_top.ne))
    (integrableOn_prodGeometricWeight N hρA.le η) (measurableSet_orderSimplex N ρA ρB) fun m hm ↦ by
      rw [prodGeometricWeight_apply]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun x _ ↦ ?_
      rw [geometricMeanWeight_apply]
      have h1m : 0 < 1 + m x := by linarith [(hm.2 x).1]
      exact mul_le_mul (one_div_le_one_div_of_le h1m (by linarith [(hm.2 x).2]))
        (pow_le_pow_left₀ (by positivity)
          ((div_le_div_iff₀ h1A h1m).mpr (by nlinarith [(hm.2 x).1]))
          (η x)) (by positivity) (by positivity)

/-- Concrete non-vacuity witness at `N = 2`, `βA = 1/3`, `βB = 1/2`: `μ` is a positively
associated probability measure, monotone indicators `g, h` satisfy `0 ≤ cov[g, h; μ]`, and
`0 < cov[g, g; μ]`. -/
theorem discreteAssociation_witness :
    let μ := discreteInvariantMeasure 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))
    let g : (Fin 2 → ℕ) → ℝ := fun η ↦ if 1 ≤ η 0 then 1 else 0
    let h : (Fin 2 → ℕ) → ℝ := fun η ↦ if 1 ≤ η 1 then 1 else 0
    0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsAssociated (id : (Fin 2 → ℕ) → (Fin 2 → ℕ)) μ ∧
      0 ≤ cov[g, h; μ] ∧ 0 < cov[g, g; μ] := by
  dsimp only
  have hρA : 0 < reservoirDensity (1 / 3) := reservoirDensity_pos (by norm_num) (by norm_num)
  have hρAB : reservoirDensity (1 / 3) < reservoirDensity (1 / 2) :=
    reservoirDensity_lt_of_lt (by norm_num) (by norm_num)
  let μ := discreteInvariantMeasure 2 (reservoirDensity (1 / 3)) (reservoirDensity (1 / 2))
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_discreteInvariantMeasure 2 hρA.le hρAB
  have hassoc : ProbabilityTheory.IsAssociated (id : (Fin 2 → ℕ) → (Fin 2 → ℕ)) μ :=
    discreteInvariantMeasure_isAssociated (by norm_num) (by norm_num) (by norm_num)
  let g : (Fin 2 → ℕ) → ℝ := fun η ↦ if 1 ≤ η 0 then 1 else 0
  let h : (Fin 2 → ℕ) → ℝ := fun η ↦ if 1 ≤ η 1 then 1 else 0
  have hind_m : ∀ x : Fin 2, Monotone fun η : Fin 2 → ℕ ↦ if 1 ≤ η x then (1 : ℝ) else 0 :=
    fun x _ _ hη ↦ by
      dsimp only; split_ifs with h1 h2
      exacts [le_rfl, absurd (h1.trans (hη x)) h2, zero_le_one, le_rfl]
  have hg_b : ∃ C : ℝ, ∀ η, |g η| ≤ C := ⟨1, fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num⟩
  have hh_b : ∃ C : ℝ, ∀ η, |h η| ≤ C := ⟨1, fun _ ↦ by dsimp only [h]; split_ifs <;> norm_num⟩
  have hpos : ∀ {φ : (Fin 2 → ℕ) → ℝ} (η₀ : Fin 2 → ℕ), (∀ η, 0 ≤ φ η) → 0 < φ η₀ →
      (∃ C, ∀ η, |φ η| ≤ C) → 0 < ∫ η, φ η ∂μ := fun {φ} η₀ hφ0 hφp hφb ↦ by
    rw [integral_discreteInvariantMeasure hρA.le]
    have hs : Summable fun η ↦ φ η * discreteInvariantWeight 2 (reservoirDensity (1 / 3))
        (reservoirDensity (1 / 2)) η := ((integrable_discreteInvariantMeasure_iff hρA.le φ).mp
      (integrable_of_bdd_discrete hφb)).congr fun η ↦ by rw [abs_of_nonneg (hφ0 η)]
    exact (mul_pos hφp (discreteInvariantWeight_pos_of_pos hρA hρAB η₀)).trans_le
      (hs.le_tsum η₀ fun η _ ↦ mul_nonneg (hφ0 η) (discreteInvariantWeight_nonneg 2 hρA.le η))
  have hg_pos : 0 < ∫ η, g η ∂μ :=
    hpos (siteDelta 0) (fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num) (by simp [g]) hg_b
  have hdiff : 0 < ∫ η, (1 - g η) ∂μ := hpos 0 (fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num)
    (by simp [g]) ⟨1, fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num⟩
  rw [integral_sub (integrable_const 1) (integrable_of_bdd_discrete hg_b)] at hdiff
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hdiff
  refine ⟨by norm_num, by norm_num, by norm_num, hprob, hassoc, hassoc.covariance_comp_nonneg
    (hind_m 0) (hind_m 1) (measurable_of_countable g) (measurable_of_countable h)
    (memLp_two_of_bdd_discrete hg_b) (memLp_two_of_bdd_discrete hh_b), ?_⟩
  rw [ProbabilityTheory.covariance_eq_sub (memLp_two_of_bdd_discrete hg_b)
    (memLp_two_of_bdd_discrete hg_b),
    show g * g = g from funext fun η ↦ by simp only [Pi.mul_apply, g]; split_ifs <;> norm_num]
  nlinarith

end Papers.arxiv_2307_02793
