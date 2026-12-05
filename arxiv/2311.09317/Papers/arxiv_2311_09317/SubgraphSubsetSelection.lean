module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.IsolatedMoments
public import Papers.arxiv_2311_09317.Lemma3

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Superposition Monotonicity and Subsampling for `λ^* → -∞`

Monotonicity of connectivity under sub-superposition, a finite-population second-moment subset
selection lemma, and weak/moment/scaling subsampling to reduce the subcritical regime `λ^* → -∞`
to a fixed threshold `λ^* → -C`, all proved under standard Lean axioms:

1. **Connectivity monotonicity**: `superpositionGraphLaw_real_connected_mono`.
2. **Multivariate finite-population subset selection**: `exists_finset_subset_avg_abs_le`.
3. **Weak, logarithmic-moment, and `λ^*` subsampling**: `exists_subsample_lambdaStar_tendsto`.

## Source correspondence

Supports the `λ^*_{m,n} → -∞` regime of Theorem `\ref{Theorem_2}` (`(\ref{Theorem_2+})`) in
`main.tex` (`arXiv:2311.09317`) by reducing `λ^*_{m,n} → -∞` via
graph-superposition monotonicity and second-moment subsampling to the fixed-parameter limit
`λ^*_{m',n} → -C`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators BoundedContinuousFunction ENNReal Nat ProbabilityTheory Topology
open scoped unitInterval

/-! ### 1. Superposition connectivity monotonicity -/

section Monotonicity

/-- Connectivity probability is monotone under passing to a sub-family of community laws along
an embedding `e : Fin r ↪ Fin m`. -/
theorem superpositionGraphLaw_real_connected_mono (n r m : ℕ)
    (e : Fin r ↪ Fin m) (μ : Fin m → Measure (ℕ × unitInterval))
    [∀ i, IsProbabilityMeasure (μ i)] :
    (superpositionGraphLaw n r (fun j ↦ μ (e j))).real {G | G.Connected} ≤
      (superpositionGraphLaw n m μ).real {G | G.Connected} := by
  classical
  let ν : Fin m → Measure (SimpleGraph (Fin n)) := fun i ↦ randomCommunityLaw n (μ i)
  let proj : (Fin m → SimpleGraph (Fin n)) → (Fin r → SimpleGraph (Fin n)) :=
    fun G j ↦ G (e j)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)
  have hpi_map : (Measure.pi ν).map proj = Measure.pi (fun j ↦ ν (e j)) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    let T : Fin m → Set (SimpleGraph (Fin n)) :=
      fun i ↦ if h : ∃ j : Fin r, e j = i then s h.choose else Set.univ
    have hTe (j : Fin r) : T (e j) = s j := by
      have hex : ∃ j' : Fin r, e j' = e j := ⟨j, rfl⟩
      simp only [T, hex, ↓reduceDIte]
      rw [e.injective hex.choose_spec]
    have hTnot {i : Fin m} (hi : ¬ ∃ j : Fin r, e j = i) : T i = Set.univ := by simp [T, hi]
    have hpre : proj ⁻¹' (Set.univ.pi s) = Set.univ.pi T := by
      ext G
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj]
      refine ⟨fun h i ↦ ?_, fun h j ↦ (hTe j) ▸ h (e j)⟩
      by_cases hi : ∃ j : Fin r, e j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hTe j]
        exact h j
      · rw [hTnot hi]
        trivial
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    have hprod_eq : ∏ i : Fin m, ν i (T i) = ∏ i ∈ Finset.univ.image e, ν i (T i) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hno : ¬ ∃ j : Fin r, e j = i := fun ⟨j, hj⟩ ↦
        hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      rw [hTnot hno, measure_univ]
    rw [hprod_eq, Finset.prod_image (fun a _ b _ hab ↦ e.injective hab)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hTe j]
  have hlaw : superpositionGraphLaw n r (fun j ↦ μ (e j)) =
      (Measure.pi ν).map (superpositionGraph ∘ proj) := by
    rw [superpositionGraphLaw_def]
    change (Measure.pi (fun j ↦ ν (e j))).map superpositionGraph = _
    rw [← hpi_map, Measure.map_map (measurable_superpositionGraph n r) hproj_meas]
  have hsub : (superpositionGraph ∘ proj) ⁻¹' {G : SimpleGraph (Fin n) | G.Connected} ⊆
      superpositionGraph ⁻¹' {G : SimpleGraph (Fin n) | G.Connected} := by
    intro G hG
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at hG ⊢
    refine hG.mono fun u v huv ↦ ?_
    obtain ⟨j, hj⟩ := (superpositionGraph_adj (proj G) u v).mp huv
    exact (superpositionGraph_adj G u v).mpr ⟨e j, hj⟩
  rw [hlaw, superpositionGraphLaw_def]
  have hconn_meas : MeasurableSet {G : SimpleGraph (Fin n) | G.Connected} :=
    (Set.toFinite _).measurableSet
  rw [measureReal_def, measureReal_def,
    Measure.map_apply ((measurable_superpositionGraph n r).comp hproj_meas) hconn_meas,
    Measure.map_apply (measurable_superpositionGraph n m) hconn_meas]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

end Monotonicity

/-! ### 2. Finite-population subset selection -/

section SubsetSelection

private lemma sum_powersetCard_filter_mem {m m' : ℕ} (hm'1 : 1 ≤ m') (_hm'm : m' ≤ m)
    (i : Fin m) :
    (((Finset.univ : Finset (Fin m)).powersetCard m').filter (fun H ↦ i ∈ H)).card =
      (m - 1).choose (m' - 1) := by
  classical
  let s : Finset (Fin m) := (Finset.univ : Finset (Fin m)).erase i
  have hbij : ((Finset.univ : Finset (Fin m)).powersetCard m').filter (fun H ↦ i ∈ H) =
      (s.powersetCard (m' - 1)).image (fun K ↦ insert i K) := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hcard, hiH⟩
      refine ⟨H.erase i, ⟨Finset.erase_subset_erase i (Finset.subset_univ H), ?_⟩,
        Finset.insert_erase hiH⟩
      rw [Finset.card_erase_of_mem hiH, hcard]
    · rintro ⟨K, ⟨hKs, hKcard⟩, rfl⟩
      have hiK : i ∉ K := fun hi ↦ (Finset.mem_erase.mp (hKs hi)).1 rfl
      refine ⟨?_, Finset.mem_insert_self i K⟩
      rw [Finset.card_insert_of_notMem hiK, hKcard]
      omega
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  · intro K₁ hK₁ K₂ hK₂ hEq
    have hi₁ : i ∉ K₁ := fun hi ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hK₁).1 hi)).1 rfl
    have hi₂ : i ∉ K₂ := fun hi ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hK₂).1 hi)).1 rfl
    simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using
      congrArg (fun T ↦ Finset.erase T i) hEq

private lemma sum_powersetCard_filter_mem_pair {m m' : ℕ} (hm'2 : 2 ≤ m') (_hm'm : m' ≤ m)
    {i j : Fin m} (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin m)).powersetCard m').filter
        (fun H ↦ i ∈ H ∧ j ∈ H)).card =
      (m - 2).choose (m' - 2) := by
  classical
  let s : Finset (Fin m) := (Finset.univ : Finset (Fin m)) \ {i, j}
  have hbij : ((Finset.univ : Finset (Fin m)).powersetCard m').filter
        (fun H ↦ i ∈ H ∧ j ∈ H) =
      (s.powersetCard (m' - 2)).image (fun K ↦ insert i (insert j K)) := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hcard, hiH, hjH⟩
      have hjEr : j ∈ H.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjH⟩
      refine ⟨(H.erase i).erase j, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or, s] at hx ⊢
        exact ⟨hx.2.1, hx.1⟩
      · rw [Finset.card_erase_of_mem hjEr, Finset.card_erase_of_mem hiH, hcard]
        omega
      · rw [Finset.insert_erase hjEr, Finset.insert_erase hiH]
    · rintro ⟨K, ⟨hKs, hKcard⟩, rfl⟩
      have hiK : i ∉ K := fun hi ↦
        (Finset.mem_sdiff.mp (hKs hi)).2 (Finset.mem_insert_self i _)
      have hjK : j ∉ K := fun hj ↦
        (Finset.mem_sdiff.mp (hKs hj)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hiIns : i ∉ insert j K := by simp [Finset.mem_insert, hij, hiK]
      refine ⟨?_, Finset.mem_insert_self i _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
      rw [Finset.card_insert_of_notMem hiIns, Finset.card_insert_of_notMem hjK, hKcard]
      omega
  have hscard : s.card = m - 2 := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({i, j} : Finset (Fin m)))
    have hp : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
    change s.card + ({i, j} : Finset (Fin m)).card = (Finset.univ : Finset (Fin m)).card at hs
    rw [hp, Finset.card_univ, Fintype.card_fin] at hs
    omega
  rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard, hscard]
  intro K₁ hK₁ K₂ hK₂ hEq
  have hnot : ∀ K ∈ s.powersetCard (m' - 2), i ∉ K ∧ j ∉ K := fun K hK ↦
    ⟨fun hi ↦ (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hK).1 hi)).2
      (Finset.mem_insert_self i _),
     fun hj ↦ (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hK).1 hj)).2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
  obtain ⟨hi₁, hj₁⟩ := hnot K₁ hK₁; obtain ⟨hi₂, hj₂⟩ := hnot K₂ hK₂
  have h1 : i ∉ insert j K₁ := by simp [Finset.mem_insert, hij, hi₁]
  have h2 : i ∉ insert j K₂ := by simp [Finset.mem_insert, hij, hi₂]
  simpa [Finset.erase_insert h1, Finset.erase_insert h2,
    Finset.erase_insert hj₁, Finset.erase_insert hj₂] using
    congrArg (fun T ↦ (T.erase i).erase j) hEq

private lemma powersetCard_variance_le {m m' : ℕ} (hm'1 : 1 ≤ m') (hm'm : m' ≤ m)
    (g : Fin m → ℝ) :
    ((m.choose m' : ℝ)⁻¹ * ∑ H ∈ (Finset.univ : Finset (Fin m)).powersetCard m',
        ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i - (m : ℝ)⁻¹ * ∑ i : Fin m, g i) ^ 2) ≤
      (m' : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, (g i) ^ 2) := by
  classical
  let Ω : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard m'
  let μg : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, g i
  have hm1 : 1 ≤ m := hm'1.trans hm'm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
  have hch_pos : (0 : ℝ) < (m.choose m' : ℝ) := by exact_mod_cast Nat.choose_pos hm'm
  have hΩ_card : (Ω.card : ℝ) = (m.choose m' : ℝ) := by
    simp [Ω, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hnat1 : m * (m - 1).choose (m' - 1) = m' * m.choose m' := by
    have hs := Nat.add_one_mul_choose_eq (m - 1) (m' - 1)
    rw [show m - 1 + 1 = m by omega, show m' - 1 + 1 = m' by omega] at hs; linarith
  have hr1 : ((m - 1).choose (m' - 1) : ℝ) / (m.choose m' : ℝ) = (m' : ℝ) / (m : ℝ) := by
    rw [div_eq_div_iff hch_pos.ne' hm_pos.ne']
    exact_mod_cast (by linarith : (m - 1).choose (m' - 1) * m = m' * m.choose m')
  have hfirst : (m.choose m' : ℝ)⁻¹ * ∑ H ∈ Ω, ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i) = μg := by
    have hswap : ∑ H ∈ Ω, ∑ i ∈ H, g i =
        ((m - 1).choose (m' - 1) : ℝ) * ∑ i : Fin m, g i := by
      calc ∑ H ∈ Ω, ∑ i ∈ H, g i
          = ∑ H ∈ Ω, ∑ i : Fin m, (if i ∈ H then g i else 0) :=
            Finset.sum_congr rfl fun H _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin m, ∑ H ∈ Ω, (if i ∈ H then g i else 0) := Finset.sum_comm
        _ = ∑ i : Fin m, ((m - 1).choose (m' - 1) : ℝ) * g i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              sum_powersetCard_filter_mem hm'1 hm'm i]
        _ = ((m - 1).choose (m' - 1) : ℝ) * ∑ i : Fin m, g i := by rw [← Finset.mul_sum]
    have h1 : (m.choose m' : ℝ)⁻¹ * ((m - 1).choose (m' - 1) : ℝ) = (m' : ℝ) / (m : ℝ) := by
      rw [← div_eq_inv_mul, hr1]
    rw [← Finset.mul_sum, mul_left_comm (m.choose m' : ℝ)⁻¹ (m' : ℝ)⁻¹, hswap,
      ← mul_assoc (m.choose m' : ℝ)⁻¹, h1]
    dsimp only [μg]; field_simp [hm'_pos.ne', hm_pos.ne']
  have hvar_eq : (m.choose m' : ℝ)⁻¹ * ∑ H ∈ Ω, ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i - μg) ^ 2 =
      (m.choose m' : ℝ)⁻¹ * ∑ H ∈ Ω, ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i) ^ 2 - μg ^ 2 := by
    have hconst : (m.choose m' : ℝ)⁻¹ * ∑ _H ∈ Ω, μg ^ 2 = μg ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hΩ_card, inv_mul_cancel_left₀ hch_pos.ne']
    have hmid : ∑ H ∈ Ω, 2 * ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i) * μg =
        2 * μg * ∑ H ∈ Ω, ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid]
    rw [mul_add, mul_sub, ← mul_assoc, mul_comm (m.choose m' : ℝ)⁻¹ (2 * μg), mul_assoc,
      hfirst, hconst]; ring
  rw [hvar_eq]
  by_cases hm'_eq : m' = m
  · have hΩ_univ : Ω = {Finset.univ} := by
      ext H
      simp only [Ω, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card H (by simpa [hm'_eq] using h),
        fun h ↦ by simp [h, hm'_eq]⟩
    rw [hΩ_univ, Finset.sum_singleton, hm'_eq, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
    have hzero : ((m : ℝ)⁻¹ * ∑ i : Fin m, g i) ^ 2 - μg ^ 2 = 0 := by dsimp only [μg]; ring
    rw [hzero]; positivity
  have hm2 : 2 ≤ m := by omega
  by_cases hm'1_eq : m' = 1
  · have hΩ_one : Ω =
        (Finset.univ : Finset (Fin m)).image (fun i ↦ ({i} : Finset (Fin m))) := by
      ext H
      simp only [Ω, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
        Finset.mem_univ, Finset.card_eq_one, hm'1_eq]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    rw [hm'1_eq, Nat.choose_one_right, hΩ_one,
      Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
    simp only [Nat.cast_one, inv_one, one_mul, Finset.sum_singleton]; linarith [sq_nonneg μg]
  have hm'2 : 2 ≤ m' := by omega
  have hnat2 : (m - 1) * (m - 2).choose (m' - 2) = (m' - 1) * (m - 1).choose (m' - 1) := by
    have hs := Nat.add_one_mul_choose_eq (m - 2) (m' - 2)
    rw [show m - 2 + 1 = m - 1 by omega, show m' - 2 + 1 = m' - 1 by omega] at hs; linarith
  have hm_sub1 : (m : ℝ) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (by exact_mod_cast (by omega : 1 < m)))
  have hr2 : ((m - 2).choose (m' - 2) : ℝ) / (m.choose m' : ℝ) =
      ((m' : ℝ) * ((m' : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [div_eq_div_iff hch_pos.ne' (mul_ne_zero hm_pos.ne' hm_sub1)]
    have h12 : (m - 2).choose (m' - 2) * (m * (m - 1)) = m' * (m' - 1) * m.choose m' := by
      calc (m - 2).choose (m' - 2) * (m * (m - 1))
          = m * ((m - 1) * (m - 2).choose (m' - 2)) := by ring
        _ = (m' - 1) * (m * (m - 1).choose (m' - 1)) := by rw [hnat2]; ring
        _ = m' * (m' - 1) * m.choose m' := by rw [hnat1]; ring
    rw [← show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simp [Nat.cast_sub hm1],
      ← show ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 by simp [Nat.cast_sub hm'1]]
    exact_mod_cast h12
  have hswap2 : ∑ H ∈ Ω, (∑ i ∈ H, g i) ^ 2 =
      ((m - 1).choose (m' - 1) : ℝ) * ∑ i : Fin m, (g i) ^ 2 +
      ((m - 2).choose (m' - 2) : ℝ) *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g i * g j := by
    have hsq_split : ∀ H ∈ Ω, (∑ i ∈ H, g i) ^ 2 =
        (∑ i : Fin m, if i ∈ H then (g i) ^ 2 else 0) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          if i ∈ H ∧ j ∈ H then g i * g j else 0 := fun H _ ↦ by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hs1 : ∑ i ∈ H, ∑ j ∈ H, g i * g j =
          ∑ i ∈ H, (g i * g i + ∑ j ∈ H.erase i, g i * g j) :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.add_sum_erase H (fun j ↦ g i * g j) hi).symm
      rw [hs1, Finset.sum_add_distrib]
      congr 1
      · calc ∑ i ∈ H, g i * g i
            = ∑ i ∈ H, (g i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq (g i)).symm
          _ = ∑ i : Fin m, if i ∈ H then (g i) ^ 2 else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      · calc ∑ i ∈ H, ∑ j ∈ H.erase i, g i * g j
            = ∑ i ∈ H, ∑ j ∈ Finset.univ.erase i, (if j ∈ H then g i * g j else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase, and_comm]
          _ = ∑ i : Fin m, if i ∈ H then
                ∑ j ∈ Finset.univ.erase i, (if j ∈ H then g i * g j else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
                (if i ∈ H ∧ j ∈ H then g i * g j else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ H <;> simp [hi]
    rw [Finset.sum_congr rfl hsq_split, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have hterm : ∀ i : Fin m, (∑ H ∈ Ω, if i ∈ H then (g i) ^ 2 else 0) =
          ((m - 1).choose (m' - 1) : ℝ) * (g i) ^ 2 := fun i ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          sum_powersetCard_filter_mem hm'1 hm'm i]
      simp_rw [hterm, ← Finset.mul_sum]
    · rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Ω), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sum_powersetCard_filter_mem_pair hm'2 hm'm (Finset.mem_erase.mp hj).1.symm]
  have hoff : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g i * g j =
      (m : ℝ) ^ 2 * μg ^ 2 - ∑ i : Fin m, (g i) ^ 2 := by
    have hfull : (∑ i : Fin m, g i) ^ 2 =
        (∑ i : Fin m, (g i) ^ 2) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g i * g j := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hs1 : ∑ i : Fin m, ∑ j : Fin m, g i * g j =
          ∑ i : Fin m, (g i * g i + ∑ j ∈ Finset.univ.erase i, g i * g j) :=
        Finset.sum_congr rfl fun i _ ↦
          (Finset.add_sum_erase Finset.univ (fun j ↦ g i * g j) (Finset.mem_univ i)).symm
      rw [hs1, Finset.sum_add_distrib]; simp [sq]
    have hsum_eq : ∑ i : Fin m, g i = (m : ℝ) * μg := by
      dsimp only [μg]; field_simp [hm_pos.ne']
    rw [hsum_eq, mul_pow] at hfull; linarith
  have hvar_exact : (m.choose m' : ℝ)⁻¹ * ∑ H ∈ Ω, ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i) ^ 2 - μg ^ 2 =
      (((m : ℝ) - (m' : ℝ)) / ((m' : ℝ) * ((m : ℝ) - 1))) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m, (g i) ^ 2 - μg ^ 2) := by
    have hsq_avg : (m.choose m' : ℝ)⁻¹ * ∑ H ∈ Ω, ((m' : ℝ)⁻¹ * ∑ i ∈ H, g i) ^ 2 =
        ((m' : ℝ)⁻¹ ^ 2) * ((m.choose m' : ℝ)⁻¹ * ∑ H ∈ Ω, (∑ i ∈ H, g i) ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring
    rw [hsq_avg, hswap2, hoff, mul_add, ← mul_assoc, ← mul_assoc, ← div_eq_inv_mul, hr1,
      ← div_eq_inv_mul, hr2]
    field_simp [hm_pos.ne', hm'_pos.ne', hm_sub1]; ring
  have hvar_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (g i) ^ 2 - μg ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((m : ℝ)⁻¹))
    have heq : (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∑ i : Fin m, (g i) ^ 2) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, (g i) ^ 2 := by field_simp [hm_pos.ne']
    rw [show μg ^ 2 = (m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, g i) ^ 2 by dsimp only [μg]; ring]
    linarith
  have hcoef_le : ((m : ℝ) - (m' : ℝ)) / ((m' : ℝ) * ((m : ℝ) - 1)) ≤ (m' : ℝ)⁻¹ := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
    rw [div_le_iff₀ (mul_pos hm'_pos hm1_pos)]
    have h1m' : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'1
    have hdiv : (m' : ℝ) * ((m : ℝ) - 1) * (m' : ℝ)⁻¹ = (m : ℝ) - 1 := by
      field_simp [hm'_pos.ne']
    linarith
  rw [hvar_exact]
  exact (mul_le_mul_of_nonneg_right hcoef_le hvar_nn).trans
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg μg]) (inv_nonneg.mpr hm'_pos.le))

/-- Second-moment subset selection: if the sum of normalized sample-mean variances over `d`
coordinates is strictly less than `1`, there exists an `m'`-element subset `H ⊆ Fin m`
achieving every coordinate tolerance `ε l`. -/
theorem exists_finset_subset_avg_abs_le {m m' d : ℕ} (hm'1 : 1 ≤ m') (hm'm : m' ≤ m)
    (F : Fin d → Fin m → ℝ) (ε : Fin d → ℝ) (hε : ∀ l, 0 < ε l)
    (hsum : ∑ l : Fin d,
        ((m' : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, (F l i) ^ 2)) / (ε l) ^ 2 < 1) :
    ∃ H : Finset (Fin m), H.card = m' ∧
      ∀ l : Fin d,
        |(m' : ℝ)⁻¹ * ∑ i ∈ H, F l i - (m : ℝ)⁻¹ * ∑ i : Fin m, F l i| ≤ ε l := by
  let Ω : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard m'
  have hΩ_eq : (Ω.card : ℝ) = (m.choose m' : ℝ) := by
    simp [Ω, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hΩ_card_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_eq]
    exact_mod_cast Nat.choose_pos hm'm
  let score : Finset (Fin m) → ℝ := fun H ↦
    ∑ l : Fin d,
      ((m' : ℝ)⁻¹ * ∑ i ∈ H, F l i - (m : ℝ)⁻¹ * ∑ i : Fin m, F l i) ^ 2 / (ε l) ^ 2
  have havg_lt : (Ω.card : ℝ)⁻¹ * ∑ H ∈ Ω, score H < 1 := by
    have hsum_swap : (Ω.card : ℝ)⁻¹ * ∑ H ∈ Ω, score H =
        ∑ l : Fin d,
          ((Ω.card : ℝ)⁻¹ * ∑ H ∈ Ω,
            ((m' : ℝ)⁻¹ * ∑ i ∈ H, F l i - (m : ℝ)⁻¹ * ∑ i : Fin m, F l i) ^ 2) /
              (ε l) ^ 2 := by
      simp_rw [score]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_div, ← mul_div_assoc]
    rw [hsum_swap, hΩ_eq]
    refine lt_of_le_of_lt ?_ hsum
    exact Finset.sum_le_sum fun l _ ↦
      div_le_div_of_nonneg_right (powersetCard_variance_le hm'1 hm'm (F l)) (sq_nonneg _)
  have hsum_lt : ∑ H ∈ Ω, score H < ∑ _H ∈ Ω, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (inv_mul_lt_one₀ hΩ_card_pos).mp havg_lt
  obtain ⟨H, hHΩ, hHlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  refine ⟨H, (Finset.mem_powersetCard.mp hHΩ).2, fun l ↦ ?_⟩
  have hterm_le :
      ((m' : ℝ)⁻¹ * ∑ i ∈ H, F l i - (m : ℝ)⁻¹ * ∑ i : Fin m, F l i) ^ 2 / (ε l) ^ 2 ≤
        score H :=
    Finset.single_le_sum (f := fun l' ↦
      ((m' : ℝ)⁻¹ * ∑ i ∈ H, F l' i - (m : ℝ)⁻¹ * ∑ i : Fin m, F l' i) ^ 2 / (ε l') ^ 2)
      (fun l' _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ l)
  have hsq_lt :
      ((m' : ℝ)⁻¹ * ∑ i ∈ H, F l i - (m : ℝ)⁻¹ * ∑ i : Fin m, F l i) ^ 2 < (ε l) ^ 2 :=
    (div_lt_one (sq_pos_of_pos (hε l))).mp (hterm_le.trans_lt hHlt)
  exact (abs_lt_of_sq_lt_sq hsq_lt (hε l).le).le

end SubsetSelection

/-! ### 3. Dyadic tent partition of unity and BCF approximation -/

section DyadicTents

private noncomputable def wTent (k d : ℕ) (q : unitInterval) : ℝ :=
  max 0 (1 - ((2 ^ d : ℕ) : ℝ) * |(q : ℝ) - (k : ℝ) / ((2 ^ d : ℕ) : ℝ)|)

private lemma wTent_nonneg (k d : ℕ) (q : unitInterval) : 0 ≤ wTent k d q :=
  le_max_left _ _

private lemma wTent_le_one (k d : ℕ) (q : unitInterval) : wTent k d q ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))

private lemma continuous_wTent (k d : ℕ) : Continuous (wTent k d) := by
  change Continuous (fun q : unitInterval ↦
    max 0 (1 - ((2 ^ d : ℕ) : ℝ) * |(q : ℝ) - (k : ℝ) / ((2 ^ d : ℕ) : ℝ)|))
  fun_prop

private lemma dist_lt_of_wTent_ne_zero {k d : ℕ} {q : unitInterval} (hq : wTent k d q ≠ 0) :
    |(q : ℝ) - (k : ℝ) / ((2 ^ d : ℕ) : ℝ)| < ((2 ^ d : ℕ) : ℝ)⁻¹ := by
  have hpos : 0 < wTent k d q := lt_of_le_of_ne (wTent_nonneg k d q) hq.symm
  have hgt : 0 < 1 - ((2 ^ d : ℕ) : ℝ) * |(q : ℝ) - (k : ℝ) / ((2 ^ d : ℕ) : ℝ)| := by
    simpa [wTent] using hpos
  have hN : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  rw [← one_div, lt_div_iff₀' hN]
  linarith

private lemma sum_wTent (d : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.range (2 ^ d + 1), wTent k d q = 1 := by
  set N : ℕ := 2 ^ d
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set x : ℝ := (N : ℝ) * (q : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg hN_pos.le q.2.1
  have hxN : x ≤ (N : ℝ) := (mul_le_mul_of_nonneg_left q.2.2 hN_pos.le).trans_eq (mul_one _)
  have hrew : ∀ k : ℕ, wTent k d q = max 0 (1 - |x - (k : ℝ)|) := fun k ↦ by
    change max 0 (1 - ((N : ℝ) * |(q : ℝ) - (k : ℝ) / (N : ℝ)|)) = max 0 (1 - |x - (k : ℝ)|)
    congr 2
    conv_lhs => lhs; rw [← abs_of_pos hN_pos]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hN_pos.ne']
  simp_rw [hrew]
  let k₀ : ℕ := min (Nat.floor x) (N - 1)
  have hk₀_lt : k₀ < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN1 zero_lt_one)
  obtain ⟨hk₀_le, hx_le⟩ : (k₀ : ℝ) ≤ x ∧ x ≤ (k₀ : ℝ) + 1 := by
    rcases le_or_gt (Nat.floor x) (N - 1) with hfl | hfl
    · rw [show k₀ = Nat.floor x from min_eq_left hfl]
      exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
    · rw [show k₀ = N - 1 from min_eq_right hfl.le]
      have hNx : (N : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (by omega)
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN1
      exact ⟨by linarith, by linarith⟩
  have hval0 : max 0 (1 - |x - (k₀ : ℝ)|) = 1 - (x - (k₀ : ℝ)) := by
    rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
  have hval1 : max 0 (1 - |x - ((k₀ + 1 : ℕ) : ℝ)|) = x - (k₀ : ℝ) := by
    have hcast : ((k₀ + 1 : ℕ) : ℝ) = (k₀ : ℝ) + 1 := by push_cast; ring
    rw [hcast, abs_of_nonpos (by linarith)]; exact (max_eq_right (by linarith)).trans (by ring)
  have hzero : ∀ k ∈ Finset.range (N + 1), k ≠ k₀ → k ≠ k₀ + 1 →
      max 0 (1 - |x - (k : ℝ)|) = 0 := fun k _ hk0 hk1 ↦ by
    refine max_eq_left (sub_nonpos.mpr ?_)
    by_cases hlt : k < k₀
    · have : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ + 2 ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hk₀_mem : k₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hk1_mem : k₀ + 1 ∈ (Finset.range (N + 1)).erase k₀ :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hk₀_mem, ← Finset.add_sum_erase _ _ hk1_mem,
    Finset.sum_eq_zero (fun k hk ↦ by
      have hk1' := Finset.mem_erase.mp hk; have hk0' := Finset.mem_erase.mp hk1'.2
      exact hzero k hk0'.2 hk0'.1 hk1'.1),
    add_zero, hval0, hval1]
  ring

private noncomputable def basisFun (x₀ d k : ℕ) (p : ℕ × unitInterval) : ℝ :=
  if p.1 = x₀ then wTent k d p.2 else 0

private lemma continuous_basisFun (x₀ d k : ℕ) : Continuous (basisFun x₀ d k) := by
  refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
  by_cases hx : x = x₀
  · simp only [basisFun, hx, ↓reduceIte]; exact continuous_wTent k d
  · simp only [basisFun, hx, ↓reduceIte]; exact continuous_const

private lemma sum_basisFun_eq_ite (X₀ d : ℕ) (p : ℕ × unitInterval) :
    ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d + 1), basisFun x₀ d k p =
      if p.1 ≤ X₀ then (1 : ℝ) else 0 := by
  have hinner : ∀ x₀ : ℕ, ∑ k ∈ Finset.range (2 ^ d + 1), basisFun x₀ d k p =
      if p.1 = x₀ then (1 : ℝ) else 0 := fun x₀ ↦ by
    by_cases hx : p.1 = x₀ <;> simp only [basisFun, hx, ↓reduceIte, sum_wTent,
      Finset.sum_const_zero]
  simp_rw [hinner]
  by_cases hp : p.1 ≤ X₀
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single p.1]
    · simp only [↓reduceIte]
    · intro x₀ _ hne; simp only [hne.symm, ↓reduceIte]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun x₀ hx ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have := Finset.mem_range.mp hx; exact (by omega : False).elim

private noncomputable def dyadicPt (d k : ℕ) (hk : k ≤ 2 ^ d) : unitInterval :=
  ⟨(k : ℝ) / ((2 ^ d : ℕ) : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩

private lemma exists_dyadic_approx (f : (ℕ × unitInterval) →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ)
    (X₀ : ℕ) :
    ∃ (d₀ : ℕ) (c : ℕ → ℕ → ℝ),
      (∀ x₀ k, |c x₀ k| ≤ ‖f‖) ∧
      (∀ p : ℕ × unitInterval,
        |f p - ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
            c x₀ k * basisFun x₀ d₀ k p| ≤
          δ + ‖f‖ * (if X₀ < p.1 then (1 : ℝ) else 0)) := by
  classical
  have hf_unif : ∀ x : ℕ, UniformContinuous (fun q : unitInterval ↦ f (x, q)) := fun x ↦
    CompactSpace.uniformContinuous_of_continuous
      (f.continuous.comp (continuous_const.prodMk continuous_id))
  have hd_ex : ∀ x : ℕ, ∃ d : ℕ, ∀ q₁ q₂ : unitInterval,
      |(q₁ : ℝ) - (q₂ : ℝ)| < ((2 ^ d : ℕ) : ℝ)⁻¹ → |f (x, q₁) - f (x, q₂)| < δ := by
    intro x
    obtain ⟨ε, hε, huc⟩ := Metric.uniformContinuous_iff.mp (hf_unif x) δ hδ
    have hpow : Tendsto (fun d : ℕ ↦ ((2 ^ d : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨d, hd⟩ := ((tendsto_order.1 hpow).2 ε hε).exists
    refine ⟨d, fun q₁ q₂ hq ↦ ?_⟩
    have hdist : dist q₁ q₂ < ε := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hq.trans hd
    simpa only [Real.dist_eq] using huc hdist
  choose d_of hd_of using hd_ex
  let d₀ : ℕ := (Finset.range (X₀ + 1)).sup d_of
  let c : ℕ → ℕ → ℝ := fun x₀ k ↦ if hk : k ≤ 2 ^ d₀ then f (x₀, dyadicPt d₀ k hk) else 0
  refine ⟨d₀, c, fun x₀ k ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [c]; split_ifs
    · exact f.norm_coe_le_norm _
    · rw [abs_zero]; exact norm_nonneg f
  · by_cases hp : X₀ < p.1
    · simp only [hp, ↓reduceIte, mul_one]
      have hzero : ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
          c x₀ k * basisFun x₀ d₀ k p = 0 :=
        Finset.sum_eq_zero fun x₀ hx₀ ↦ Finset.sum_eq_zero fun k _ ↦ by
          have hlt : x₀ ≤ X₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₀)
          have hne : p.1 ≠ x₀ := by omega
          simp [basisFun, hne]
      rw [hzero, sub_zero, ← Real.norm_eq_abs]; linarith [f.norm_coe_le_norm p]
    · have hp_le : p.1 ≤ X₀ := Nat.le_of_not_lt hp
      simp only [hp, ↓reduceIte, mul_zero, add_zero]
      have houter : ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
          c x₀ k * basisFun x₀ d₀ k p =
          ∑ k ∈ Finset.range (2 ^ d₀ + 1), c p.1 k * wTent k d₀ p.2 := by
        rw [Finset.sum_eq_single p.1]
        · exact Finset.sum_congr rfl fun k _ ↦ by simp [basisFun]
        · intro x₀ _ hne; exact Finset.sum_eq_zero fun k _ ↦ by simp [basisFun, hne.symm]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      have hdiff : f p - ∑ k ∈ Finset.range (2 ^ d₀ + 1), c p.1 k * wTent k d₀ p.2 =
          ∑ k ∈ Finset.range (2 ^ d₀ + 1), (f p - c p.1 k) * wTent k d₀ p.2 := by
        conv_lhs => lhs; rw [show f p = ∑ k ∈ Finset.range (2 ^ d₀ + 1), f p * wTent k d₀ p.2 by
          rw [← Finset.mul_sum, sum_wTent, mul_one]]
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [houter, hdiff]
      calc |∑ k ∈ Finset.range (2 ^ d₀ + 1), (f p - c p.1 k) * wTent k d₀ p.2|
          ≤ ∑ k ∈ Finset.range (2 ^ d₀ + 1), |(f p - c p.1 k) * wTent k d₀ p.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (2 ^ d₀ + 1), |f p - c p.1 k| * wTent k d₀ p.2 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (wTent_nonneg k d₀ p.2)]
        _ ≤ ∑ k ∈ Finset.range (2 ^ d₀ + 1), δ * wTent k d₀ p.2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            by_cases hwt : wTent k d₀ p.2 = 0
            · simp [hwt]
            · have hk_le : k ≤ 2 ^ d₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hd_le : d_of p.1 ≤ d₀ :=
                Finset.le_sup (f := d_of) (Finset.mem_range.mpr (by omega))
              have hinv_le : ((2 ^ d₀ : ℕ) : ℝ)⁻¹ ≤ ((2 ^ d_of p.1 : ℕ) : ℝ)⁻¹ :=
                inv_anti₀ (by positivity)
                  (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd_le)
              have hpt_dist : |(p.2 : ℝ) - ((dyadicPt d₀ k hk_le : unitInterval) : ℝ)| <
                  ((2 ^ d_of p.1 : ℕ) : ℝ)⁻¹ := by
                simpa [dyadicPt] using (dist_lt_of_wTent_ne_zero hwt).trans_le hinv_le
              have hf_lt : |f p - c p.1 k| < δ := by
                rw [show c p.1 k = f (p.1, dyadicPt d₀ k hk_le) by dsimp only [c]; simp [hk_le]]
                exact hd_of p.1 p.2 (dyadicPt d₀ k hk_le) hpt_dist
              exact mul_le_mul_of_nonneg_right hf_lt.le (wTent_nonneg k d₀ p.2)
        _ = δ := by rw [← Finset.mul_sum, sum_wTent, mul_one]

end DyadicTents

/-! ### 4. Subsampling reduction for `λ^* → -∞` -/

section Subsampling

private lemma continuous_tailInd (X₀ : ℕ) :
    Continuous (fun p : ℕ × unitInterval ↦ if X₀ < p.1 then (1 : ℝ) else 0) :=
  (continuous_of_discreteTopology (f := fun x : ℕ ↦ if X₀ < x then (1 : ℝ) else 0)).comp
    continuous_fst

private noncomputable def tailIndBCF (X₀ : ℕ) : (ℕ × unitInterval) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ if X₀ < p.1 then (1 : ℝ) else 0, continuous_tailInd X₀⟩ 1 fun p q ↦ by
      change dist (if X₀ < p.1 then (1 : ℝ) else 0) (if X₀ < q.1 then (1 : ℝ) else 0) ≤ 1
      rw [Real.dist_eq, abs_le]; split_ifs <;> constructor <;> norm_num

private lemma tailIndBCF_apply (X₀ : ℕ) (p : ℕ × unitInterval) :
    tailIndBCF X₀ p = if X₀ < p.1 then (1 : ℝ) else 0 := rfl

private lemma exists_tail_integral_lt {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) : ∃ X₀ : ℕ, ∫ p, tailIndBCF X₀ p ∂P < δ := by
  have hlim : Tendsto (fun X₀ : ℕ ↦ ∫ p, tailIndBCF X₀ p ∂P) atTop (𝓝 (∫ _p, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun X₀ ↦ (tailIndBCF X₀).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun X₀ ↦ Filter.Eventually.of_forall fun p ↦ by
        rw [tailIndBCF_apply, Real.norm_eq_abs]; split_ifs <;> norm_num) ?_
    refine Filter.Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop p.1] with X₀ hX
    simp only [tailIndBCF_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  rw [integral_zero] at hlim
  exact ((tendsto_order.1 hlim).2 δ hδ).exists

private lemma integrable_basisFun_of_prob (x₀ d k : ℕ) (ν : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure ν] : Integrable (basisFun x₀ d k) ν := by
  refine Integrable.of_bound (continuous_basisFun x₀ d k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; dsimp only [basisFun]
  split_ifs
  · exact ⟨by linarith [wTent_nonneg k d p.2], wTent_le_one k d p.2⟩
  · constructor <;> norm_num

private lemma integral_basisFun_nonneg_le_one (x₀ d k : ℕ) (ν : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure ν] :
    0 ≤ ∫ p, basisFun x₀ d k p ∂ν ∧ ∫ p, basisFun x₀ d k p ∂ν ≤ 1 := by
  refine ⟨integral_nonneg fun p ↦ by dsimp only [basisFun]; split_ifs <;>
      first | exact wTent_nonneg k d p.2 | exact le_rfl, ?_⟩
  calc ∫ p, basisFun x₀ d k p ∂ν
      ≤ ∫ _p, (1 : ℝ) ∂ν := integral_mono (integrable_basisFun_of_prob x₀ d k ν)
          (integrable_const (1 : ℝ)) fun p ↦ by
            dsimp only [basisFun]; split_ifs <;>
              first | exact wTent_le_one k d p.2 | exact zero_le_one
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

private lemma integral_tailIndBCF_eq {X₀ d₀ : ℕ} {ν : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure ν] :
    ∫ p, tailIndBCF X₀ p ∂ν =
      1 - ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
        ∫ p, basisFun x₀ d₀ k p ∂ν := by
  have hint : ∀ x₀ ∈ Finset.range (X₀ + 1), ∀ k ∈ Finset.range (2 ^ d₀ + 1),
      Integrable (basisFun x₀ d₀ k) ν := fun x₀ _ k _ ↦ integrable_basisFun_of_prob x₀ d₀ k ν
  have hsum_int : Integrable (fun p : ℕ × unitInterval ↦
      ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
        basisFun x₀ d₀ k p) ν :=
    integrable_finsetSum _ fun x₀ hx₀ ↦ integrable_finsetSum _ fun k hk ↦ hint x₀ hx₀ k hk
  have hpt : (fun p : ℕ × unitInterval ↦ tailIndBCF X₀ p) =
      fun p ↦ 1 - ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
        basisFun x₀ d₀ k p := by
    funext p; rw [tailIndBCF_apply, sum_basisFun_eq_ite]
    by_cases hp : p.1 ≤ X₀
    · simp [hp, Nat.not_lt.mpr hp]
    · simp [hp, Nat.lt_of_not_le hp]
  rw [hpt, integral_sub (integrable_const (1 : ℝ)) hsum_int, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun x₀ hx₀ ↦ integrable_finsetSum _ fun k hk ↦
      hint x₀ hx₀ k hk]
  congr 1
  exact Finset.sum_congr rfl fun x₀ hx₀ ↦ integral_finsetSum _ fun k hk ↦ hint x₀ hx₀ k hk

private lemma integrable_sq_mul_degreeProb_here {n : ℕ} {ν : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure ν] (hsupp : ν {p | n < p.1} = 0) :
    Integrable
      (fun p : ℕ × unitInterval ↦ ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)) ν := by
  have hcont : Continuous (fun p : ℕ × unitInterval ↦
      ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)) :=
    ((continuous_of_discreteTopology.comp continuous_fst).pow 2).mul
      continuous_communityDegreeProb
  refine Integrable.of_bound hcont.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
  have hae : ∀ᵐ p ∂ν, p.1 ≤ n := by rw [ae_iff]; simpa only [not_le] using hsupp
  filter_upwards [hae] with p hp
  have hnn : 0 ≤ ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  rw [Real.norm_of_nonneg hnn]
  have hsq : (p.1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) 2
  exact (mul_le_mul hsq (communityDegreeProb_le_one _ p.2.2.2)
    (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (sq_nonneg _)).trans_eq (mul_one _)

private lemma integral_sizeDegLogWeight_sq_le {n : ℕ} {ν : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure ν] (hsupp : ν {p | n < p.1} = 0) :
    (∫ p, sizeDegLogWeight p ∂ν) ^ 2 ≤
      (Real.log ((n : ℝ) + 1)) ^ 2 *
        ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂ν := by
  have hcont_log : Continuous sizeDegLogWeight := by
    have heq : sizeDegLogWeight = fun p : ℕ × unitInterval ↦
        ((p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) * Real.log ((p.1 : ℝ) + 1) := by
      funext p; rw [sizeDegLogWeight_def, sizeDegWeight_def, communityDegreeProb_def]
    rw [heq]
    exact ((continuous_of_discreteTopology.comp continuous_fst).mul
      continuous_communityDegreeProb).mul
      ((continuous_of_discreteTopology (f := fun x : ℕ ↦ Real.log ((x : ℝ) + 1))).comp
        continuous_fst)
  have hf_int : Integrable sizeDegLogWeight ν := integrable_sizeDegLogWeight_of_supp ν hsupp
  have hae : ∀ᵐ p ∂ν, p.1 ≤ n := by rw [ae_iff]; simpa only [not_le] using hsupp
  have hf_sq_int : Integrable (fun p ↦ (sizeDegLogWeight p) ^ 2) ν := by
    refine Integrable.of_bound (hcont_log.pow 2).aestronglyMeasurable
      (((n : ℝ) * Real.log ((n : ℝ) + 1)) ^ 2) ?_
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : sizeDegLogWeight p ≤ (n : ℝ) * Real.log ((n : ℝ) + 1) := by
      rw [sizeDegLogWeight_def, sizeDegWeight_def, ← communityDegreeProb_def]
      have hw : (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) ≤ (n : ℝ) :=
        (mul_le_mul (by exact_mod_cast hp) (communityDegreeProb_le_one _ p.2.2.2)
          (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (Nat.cast_nonneg _)).trans_eq (mul_one _)
      have hl : Real.log ((p.1 : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hp 1)
      exact mul_le_mul hw hl (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.1]))
        (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (sizeDegLogWeight_nonneg p) h1 2
  let c : ℝ := ∫ p, sizeDegLogWeight p ∂ν
  have hvar_nn : 0 ≤ ∫ p, (sizeDegLogWeight p - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin : (fun p : ℕ × unitInterval ↦ (sizeDegLogWeight p - c) ^ 2) =
      fun p ↦ (sizeDegLogWeight p) ^ 2 - (2 * c) * sizeDegLogWeight p + c ^ 2 := by
    funext p; ring
  rw [hlin,
    integral_add (f := fun p ↦ (sizeDegLogWeight p) ^ 2 - (2 * c) * sizeDegLogWeight p)
      (g := fun _ ↦ c ^ 2) (hf_sq_int.sub (hf_int.const_mul (2 * c))) (integrable_const _),
    integral_sub (f := fun p ↦ (sizeDegLogWeight p) ^ 2)
      (g := fun p ↦ (2 * c) * sizeDegLogWeight p) hf_sq_int (hf_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
  have hcs : c ^ 2 ≤ ∫ p, (sizeDegLogWeight p) ^ 2 ∂ν := by linarith
  have hmono : ∫ p, (sizeDegLogWeight p) ^ 2 ∂ν ≤
      ∫ p, (Real.log ((n : ℝ) + 1)) ^ 2 *
        (((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)) ∂ν := by
    refine integral_mono_ae hf_sq_int
      ((integrable_sq_mul_degreeProb_here hsupp).const_mul ((Real.log ((n : ℝ) + 1)) ^ 2)) ?_
    filter_upwards [hae] with p hp
    rw [sizeDegLogWeight_def, sizeDegWeight_def, ← communityDegreeProb_def]
    have hd0 : 0 ≤ communityDegreeProb p.1 (p.2 : ℝ) :=
      communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2
    have hd1 : communityDegreeProb p.1 (p.2 : ℝ) ≤ 1 := communityDegreeProb_le_one _ p.2.2.2
    have hdsq : (communityDegreeProb p.1 (p.2 : ℝ)) ^ 2 ≤ communityDegreeProb p.1 (p.2 : ℝ) := by
      nlinarith
    have hl0 : 0 ≤ Real.log ((p.1 : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.1])
    have hlsq : (Real.log ((p.1 : ℝ) + 1)) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hl0
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hp 1)) 2
    calc ((p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) * Real.log ((p.1 : ℝ) + 1)) ^ 2
        = ((p.1 : ℝ) ^ 2 * (communityDegreeProb p.1 (p.2 : ℝ)) ^ 2) *
            (Real.log ((p.1 : ℝ) + 1)) ^ 2 := by ring
      _ ≤ ((p.1 : ℝ) ^ 2 * communityDegreeProb p.1 (p.2 : ℝ)) *
            (Real.log ((n : ℝ) + 1)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdsq (sq_nonneg _)) hlsq (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) hd0)
      _ = (Real.log ((n : ℝ) + 1)) ^ 2 *
            (((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)) := by ring
  rw [integral_const_mul] at hmono
  exact hcs.trans hmono

private def prefixLeFinsetSub (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  Finset.filter (fun r : ℕ ↦ f r ≤ n) (Finset.range (n + 1))

private lemma mem_prefixLeFinsetSub {f : ℕ → ℕ} {n r : ℕ} :
    r ∈ prefixLeFinsetSub f n ↔ r < n + 1 ∧ f r ≤ n := by
  simp [prefixLeFinsetSub]

private lemma weak_approx_step
    {P νsub νfull : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure νsub] [IsProbabilityMeasure νfull]
    (f : (ℕ × unitInterval) →ᵇ ℝ) {η D : ℝ} (hη : 0 < η) (hD_pos : 0 < D)
    {X₀ d₀ : ℕ} {c : ℕ → ℕ → ℝ} (hc_bd : ∀ x₀ k, |c x₀ k| ≤ ‖f‖)
    (hf_approx : ∀ p : ℕ × unitInterval,
      |f p - ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
          c x₀ k * basisFun x₀ d₀ k p| ≤
        η / 8 + ‖f‖ * (if X₀ < p.1 then (1 : ℝ) else 0))
    (hwt : ∫ p, tailIndBCF X₀ p ∂νfull < η / (8 * (‖f‖ + 1)))
    (hwf : |∫ p, f p ∂νfull - ∫ p, f p ∂P| < η / 8)
    (hDK : 2 * (‖f‖ + 1) * ((X₀ + 1 : ℝ) * ((2 ^ d₀ : ℕ) + 1 : ℝ)) / D < η / 4)
    (hbasis_bd : ∀ x₀ ≤ X₀, ∀ k ≤ 2 ^ d₀,
      |∫ p, basisFun x₀ d₀ k p ∂νsub - ∫ p, basisFun x₀ d₀ k p ∂νfull| ≤ D⁻¹) :
    dist (∫ p, f p ∂νsub) (∫ p, f p ∂P) < η := by
  let M : ℝ := ‖f‖ + 1
  let K : ℝ := (X₀ + 1 : ℝ) * ((2 ^ d₀ : ℕ) + 1 : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (by linarith [norm_nonneg f])
  have hf_le_M : ‖f‖ ≤ M := by linarith
  let g : ℕ × unitInterval → ℝ := fun p ↦
    ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1), c x₀ k * basisFun x₀ d₀ k p
  have hg_int : ∀ ν : Measure (ℕ × unitInterval), [IsProbabilityMeasure ν] → Integrable g ν :=
    fun ν _ ↦ integrable_finsetSum _ fun x₀ _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_basisFun_of_prob x₀ d₀ k ν).const_mul (c x₀ k)
  have hf_int : ∀ ν : Measure (ℕ × unitInterval), [IsProbabilityMeasure ν] → Integrable f ν :=
    fun ν _ ↦ Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun p ↦ f.norm_coe_le_norm p)
  have htail_int : ∀ ν : Measure (ℕ × unitInterval), [IsProbabilityMeasure ν] →
      Integrable (fun p ↦ tailIndBCF X₀ p) ν := fun ν _ ↦
    Integrable.of_bound (tailIndBCF X₀).continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [tailIndBCF_apply, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have htail_nn : ∀ ν : Measure (ℕ × unitInterval), 0 ≤ ∫ p, tailIndBCF X₀ p ∂ν := fun ν ↦
    integral_nonneg fun p ↦ by rw [tailIndBCF_apply]; split_ifs <;> norm_num
  have htail_sub_bd : ∫ p, tailIndBCF X₀ p ∂νsub ≤ η / (8 * M) + K / D := by
    have hdiff_tail : ∫ p, tailIndBCF X₀ p ∂νsub - ∫ p, tailIndBCF X₀ p ∂νfull =
        ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
          (∫ p, basisFun x₀ d₀ k p ∂νfull - ∫ p, basisFun x₀ d₀ k p ∂νsub) := by
      rw [integral_tailIndBCF_eq (d₀ := d₀) (ν := νsub),
        integral_tailIndBCF_eq (d₀ := d₀) (ν := νfull)]
      simp_rw [Finset.sum_sub_distrib]; ring
    have hdiff_abs : |∫ p, tailIndBCF X₀ p ∂νsub - ∫ p, tailIndBCF X₀ p ∂νfull| ≤ K / D := by
      rw [hdiff_tail]
      calc |∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
            (∫ p, basisFun x₀ d₀ k p ∂νfull - ∫ p, basisFun x₀ d₀ k p ∂νsub)|
          ≤ ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
              |∫ p, basisFun x₀ d₀ k p ∂νfull - ∫ p, basisFun x₀ d₀ k p ∂νsub| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _x₀ ∈ Finset.range (X₀ + 1), ∑ _k ∈ Finset.range (2 ^ d₀ + 1), D⁻¹ := by
            refine Finset.sum_le_sum fun x₀ hx₀ ↦ Finset.sum_le_sum fun k hk ↦ ?_
            rw [abs_sub_comm]
            exact hbasis_bd x₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₀)) k
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = K / D := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one, K]; ring
    linarith [(abs_le.mp hdiff_abs).2]
  have hfg_bound : ∀ ν : Measure (ℕ × unitInterval), [IsProbabilityMeasure ν] →
      |∫ p, f p ∂ν - ∫ p, g p ∂ν| ≤ η / 8 + ‖f‖ * ∫ p, tailIndBCF X₀ p ∂ν := fun ν _ ↦ by
    calc |∫ p, f p ∂ν - ∫ p, g p ∂ν|
        = |∫ p, (f p - g p) ∂ν| := by rw [← integral_sub (hf_int ν) (hg_int ν)]
      _ ≤ ∫ p, |f p - g p| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p ↦ f p - g p)
      _ ≤ ∫ p, (η / 8 + ‖f‖ * tailIndBCF X₀ p) ∂ν := by
          refine integral_mono ((hf_int ν).sub (hg_int ν)).abs
            ((integrable_const (η / 8)).add ((htail_int ν).const_mul ‖f‖)) fun p ↦ ?_
          simpa only [tailIndBCF_apply] using hf_approx p
      _ = η / 8 + ‖f‖ * ∫ p, tailIndBCF X₀ p ∂ν := by
          rw [integral_add (integrable_const _) ((htail_int ν).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have hfg_sub : |∫ p, f p ∂νsub - ∫ p, g p ∂νsub| ≤ η / 8 + η / 8 + M * K / D := by
    have h2 := mul_le_mul hf_le_M htail_sub_bd (htail_nn νsub) hM_pos.le
    have h3 : M * (η / (8 * M) + K / D) = η / 8 + M * K / D := by field_simp [hM_pos.ne']
    linarith [hfg_bound νsub]
  have hfg_full : |∫ p, f p ∂νfull - ∫ p, g p ∂νfull| ≤ η / 8 + η / 8 := by
    have h2 := mul_le_mul hf_le_M hwt.le (htail_nn νfull) hM_pos.le
    have h3 : M * (η / (8 * M)) = η / 8 := by field_simp [hM_pos.ne']
    linarith [hfg_bound νfull]
  have hg_diff : |∫ p, g p ∂νsub - ∫ p, g p ∂νfull| ≤ M * K / D := by
    have h_eq : ∀ ν : Measure (ℕ × unitInterval), [IsProbabilityMeasure ν] →
        ∫ p, g p ∂ν = ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
          c x₀ k * ∫ p, basisFun x₀ d₀ k p ∂ν := fun ν _ ↦ by
      dsimp only [g]
      rw [integral_finsetSum _ fun x₀ _ ↦ integrable_finsetSum _ fun k _ ↦
        (integrable_basisFun_of_prob x₀ d₀ k ν).const_mul (c x₀ k)]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦
        (integrable_basisFun_of_prob x₀ d₀ k ν).const_mul (c x₀ k)]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [h_eq νsub, h_eq νfull, ← Finset.sum_sub_distrib]
    calc |∑ x₀ ∈ Finset.range (X₀ + 1),
          (∑ k ∈ Finset.range (2 ^ d₀ + 1), c x₀ k * ∫ p, basisFun x₀ d₀ k p ∂νsub -
           ∑ k ∈ Finset.range (2 ^ d₀ + 1), c x₀ k * ∫ p, basisFun x₀ d₀ k p ∂νfull)|
        ≤ ∑ x₀ ∈ Finset.range (X₀ + 1),
            |∑ k ∈ Finset.range (2 ^ d₀ + 1),
              c x₀ k * (∫ p, basisFun x₀ d₀ k p ∂νsub - ∫ p, basisFun x₀ d₀ k p ∂νfull)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₀ _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact le_of_eq (congrArg abs (Finset.sum_congr rfl fun k _ ↦ by ring))
      _ ≤ ∑ x₀ ∈ Finset.range (X₀ + 1), ∑ k ∈ Finset.range (2 ^ d₀ + 1),
            |c x₀ k * (∫ p, basisFun x₀ d₀ k p ∂νsub - ∫ p, basisFun x₀ d₀ k p ∂νfull)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x₀ ∈ Finset.range (X₀ + 1), ∑ _k ∈ Finset.range (2 ^ d₀ + 1), M * D⁻¹ := by
          refine Finset.sum_le_sum fun x₀ hx₀ ↦ Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]
          exact mul_le_mul ((hc_bd x₀ k).trans hf_le_M)
            (hbasis_bd x₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₀)) k
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            (abs_nonneg _) hM_pos.le
      _ = M * K / D := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one, K]; ring
  rw [Real.dist_eq]
  have h1 := abs_sub_le (∫ p, f p ∂νsub) (∫ p, g p ∂νsub) (∫ p, f p ∂P)
  have h2 := abs_sub_le (∫ p, g p ∂νsub) (∫ p, g p ∂νfull) (∫ p, f p ∂P)
  have h3 := abs_sub_le (∫ p, g p ∂νfull) (∫ p, f p ∂νfull) (∫ p, f p ∂P)
  rw [abs_sub_comm (∫ p, g p ∂νfull) (∫ p, f p ∂νfull)] at h3
  have h2MK : 2 * M * K / D = M * K / D + M * K / D := by ring
  linarith

/-- Subsampling reduction for the subcritical regime `λ^* → -∞`: for any `C > 0`, one can select
`m'(n) ≤ m(n)` communities via embeddings `e n : Fin (m' n) ↪ Fin (m n)` so that `m'(n) → ∞`,
the empirical average law still converges weakly and in logarithmic moment to `P`, and the
centered scaling parameter `communityLambdaStar n (m' n)` converges to `-C`. -/
theorem exists_subsample_lambdaStar_tendsto
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop atBot)
    {C : ℝ} (hC : 0 < C) :
    ∃ (m' : ℕ → ℕ) (e : (n : ℕ) → Fin (m' n) ↪ Fin (m n)),
      Tendsto m' atTop atTop ∧
      (∀ f : (ℕ × unitInterval) →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (fun j ↦ μ n (e n j))))
          atTop (𝓝 (∫ p, f p ∂P))) ∧
      Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p
          ∂(communityAvgMeasure (fun j ↦ μ n (e n j))))
        atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) ∧
      Tendsto (fun n ↦ communityLambdaStar n (m' n) (fun j ↦ μ n (e n j)))
        atTop (𝓝 (-C)) := by
  classical
  have hκ_pos : 0 < communityKappa P := by
    have hint_w : Integrable
        (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
      (integrable_sizeDegWeight_of_integrable_logWeight hintP).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only; rw [sizeDegWeight_def, communityDegreeProb_def])
    exact communityKappa_pos_of_communityAlpha_pos hint_w hα
  let κ : ℝ := communityKappa P
  let κ_n : ℕ → ℝ := fun n ↦ communityKappa (communityAvgMeasure (μ n))
  have hκ_lim : Tendsto κ_n atTop (𝓝 κ) :=
    tendsto_communityKappa_avgMeasure hintP μ hsupp hweak hmom hm_top
  let rTarget : ℕ → ℝ := fun n ↦
    (n : ℝ) / max (κ_n n) (κ / 2) * (Real.log (n : ℝ) + C)
  let m' : ℕ → ℕ := fun n ↦ min (m n) (Nat.ceil (rTarget n))
  have hm'_le : ∀ n, m' n ≤ m n := fun n ↦ min_le_left _ _
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ_ev : ∀ᶠ n in atTop, κ / 2 ≤ κ_n n ∧ κ_n n ≤ 2 * κ :=
    (((tendsto_order.1 hκ_lim).1 (κ / 2) (half_lt_self hκ_pos)).and
      ((tendsto_order.1 hκ_lim).2 (2 * κ) (by linarith))).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  have hm'_top : Tendsto m' atTop atTop := by
    have hr_top : Tendsto (fun n ↦ Nat.ceil (rTarget n)) atTop atTop := by
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (C / (2 * κ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      have hdom : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (C / (2 * κ)) ≤ rTarget n := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hκ_ev] with n hn1 ⟨hlo, hhi⟩
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        have hmax : max (κ_n n) (κ / 2) = κ_n n := max_eq_left hlo
        have hκ_n_pos : 0 < κ_n n := lt_of_lt_of_le (half_pos hκ_pos) hlo
        dsimp only [rTarget]
        rw [hmax]
        calc (n : ℝ) * (C / (2 * κ))
            ≤ (n : ℝ) * ((Real.log (n : ℝ) + C) / κ_n n) := by gcongr; linarith
          _ = (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) := by ring
      have hrR : Tendsto rTarget atTop atTop := tendsto_atTop_mono' atTop hdom hlin
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hrR) (b : ℝ)
      exact ⟨N, fun n hn ↦ by exact_mod_cast (hN n hn).trans (Nat.le_ceil _)⟩
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hm_top) b
    obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hr_top) b
    exact ⟨max N₁ N₂, fun n hn ↦
      le_min (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))⟩
  have hm'_ev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧ 1 ≤ m' n ∧ m' n ≤ m n ∧
      κ / 2 ≤ κ_n n ∧ κ_n n ≤ 2 * κ ∧
      m' n = Nat.ceil ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C)) ∧
      (n : ℝ) * Real.log (n : ℝ) / (2 * κ) ≤ (m' n : ℝ) ∧
      ((m' n : ℝ) / (n : ℝ)) ≤ (2 / κ) * (Real.log (n : ℝ) + C) + 1 := by
    have hlam_ev : ∀ᶠ n in atTop, communityLambdaStar n (m n) (μ n) ≤ -C - 1 :=
      (tendsto_atBot.mp hlam) (-C - 1)
    have hn_big : ∀ᶠ n : ℕ in atTop, 2 * κ ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * κ)
    filter_upwards [eventually_ge_atTop (2 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ),
      hκ_ev, hlam_ev, hn_big, hm_top.eventually_ge_atTop (1 : ℕ)]
      with n hn2 hlog1 ⟨hlo, hhi⟩ hlam_bd hnκ _hm1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmax : max (κ_n n) (κ / 2) = κ_n n := max_eq_left hlo
    have hκn_pos : 0 < κ_n n := lt_of_lt_of_le (half_pos hκ_pos) hlo
    have hr_nn : 0 ≤ rTarget n := by dsimp only [rTarget]; rw [hmax]; positivity
    have hceil_le_m : Nat.ceil (rTarget n) ≤ m n := by
      rw [communityLambdaStar_def] at hlam_bd
      have h1 : Real.log (n : ℝ) + C + 1 ≤ ((m n : ℝ) / (n : ℝ)) * κ_n n := by linarith
      have h2 : (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + (n : ℝ) / κ_n n ≤ (m n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hnpos.le hκn_pos.le)
        calc (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + (n : ℝ) / κ_n n
            = (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C + 1) := by ring
          _ ≤ (n : ℝ) / κ_n n * (((m n : ℝ) / (n : ℝ)) * κ_n n) := hmul
          _ = (m n : ℝ) := by field_simp [hnpos.ne', hκn_pos.ne']
      have h3 : 1 ≤ (n : ℝ) / κ_n n := (one_le_div hκn_pos).mpr (hhi.trans hnκ)
      have h4 : (Nat.ceil (rTarget n) : ℝ) < (m n : ℝ) := by
        calc (Nat.ceil (rTarget n) : ℝ)
            < rTarget n + 1 := Nat.ceil_lt_add_one hr_nn
          _ = (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + 1 := by simp [rTarget, hmax]
          _ ≤ (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + (n : ℝ) / κ_n n := by linarith
          _ ≤ (m n : ℝ) := h2
      exact_mod_cast h4.le
    have hm'_eq : m' n = Nat.ceil ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C)) := by
      dsimp only [m', rTarget]
      rw [hmax, min_eq_right (by simpa [rTarget, hmax] using hceil_le_m)]
    have hr_pos : 0 < (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) := by positivity
    have hm'1 : 1 ≤ m' n := by rw [hm'_eq]; exact Nat.ceil_pos.mpr hr_pos
    have hm'_lo : (n : ℝ) * Real.log (n : ℝ) / (2 * κ) ≤ (m' n : ℝ) := by
      calc (n : ℝ) * Real.log (n : ℝ) / (2 * κ)
          ≤ (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) := by
            rw [show (n : ℝ) * Real.log (n : ℝ) / (2 * κ) =
              (n : ℝ) / (2 * κ) * Real.log (n : ℝ) by ring]
            refine mul_le_mul (div_le_div_of_nonneg_left hnpos.le hκn_pos hhi) (by linarith)
              (by linarith) (div_nonneg hnpos.le hκn_pos.le)
        _ ≤ (Nat.ceil ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C)) : ℝ) := Nat.le_ceil _
        _ = (m' n : ℝ) := by rw [hm'_eq]
    have hm'_hi : (m' n : ℝ) / (n : ℝ) ≤ (2 / κ) * (Real.log (n : ℝ) + C) + 1 := by
      have hceil_lt : (m' n : ℝ) < (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + 1 := by
        rw [hm'_eq]; exact Nat.ceil_lt_add_one (by positivity)
      have hdiv : (m' n : ℝ) / (n : ℝ) ≤
          ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right hceil_lt.le hnpos.le
      have hrew : ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + 1) / (n : ℝ) =
          (1 / κ_n n) * (Real.log (n : ℝ) + C) + 1 / (n : ℝ) := by
        field_simp [hnpos.ne', hκn_pos.ne']
      have h1κ : 1 / κ_n n ≤ 2 / κ := by rw [div_le_div_iff₀ hκn_pos hκ_pos]; linarith
      have h1n : 1 / (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hnpos.le
      calc (m' n : ℝ) / (n : ℝ)
          ≤ (1 / κ_n n) * (Real.log (n : ℝ) + C) + 1 / (n : ℝ) := hdiv.trans_eq hrew
        _ ≤ (2 / κ) * (Real.log (n : ℝ) + C) + 1 := by gcongr
    exact ⟨hn2, hlog1, hm'1, hm'_le n, hlo, hhi, hm'_eq, hm'_lo, hm'_hi⟩
  let W : ℕ → ℝ := fun n ↦
    ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(communityAvgMeasure (μ n))
  have hW_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) * W n) atTop (𝓝 0) :=
    tendsto_log_div_mul_integral_sq_weight_noniid hintP μ hsupp hweak hmom hm_top
  have hN_ex : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (2 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧ 1 ≤ m' n ∧ m' n ≤ m n ∧
      κ / 2 ≤ κ_n n ∧ κ_n n ≤ 2 * κ ∧
      m' n = Nat.ceil ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C)) ∧
      (n : ℝ) * Real.log (n : ℝ) / (2 * κ) ≤ (m' n : ℝ) ∧
      ((m' n : ℝ) / (n : ℝ)) ≤ (2 / κ) * (Real.log (n : ℝ) + C) + 1) ∧
      (((r + 2 : ℝ) * (r + 2 : ℝ) * ((2 ^ (r + 1) : ℕ) + 1 : ℝ)) * (r + 1 : ℝ) ^ 2 /
        (m' n : ℝ) < 1 / 2) ∧
      (((r + 1 : ℝ) ^ 2 * (10 * κ)) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) < 1 / 2) := by
    intro r
    let C₁ : ℝ := ((r + 2 : ℝ) * (r + 2 : ℝ) * ((2 ^ (r + 1) : ℕ) + 1 : ℝ)) * (r + 1 : ℝ) ^ 2
    let C₂ : ℝ := (r + 1 : ℝ) ^ 2 * (10 * κ)
    have h1 : ∀ᶠ n : ℕ in atTop, C₁ / (m' n : ℝ) < 1 / 2 :=
      ((tendsto_order.1 (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hm'_top))).2 (1 / 2) (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop, C₂ * ((Real.log (n : ℝ) / (n : ℝ)) * W n) < 1 / 2 := by
      have h0 : Tendsto (fun n : ℕ ↦ C₂ * ((Real.log (n : ℝ) / (n : ℝ)) * W n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hW_lim.const_mul C₂
      exact (tendsto_order.1 h0).2 (1 / 2) (by norm_num)
    exact Filter.eventually_atTop.mp (hm'_ev.and (h1.and h2))
  choose N_seq hN_seq using hN_ex
  let M_seq : ℕ → ℕ := Nat.rec (N_seq 0) (fun r prev ↦ max (prev + 1) (N_seq (r + 1)))
  have hM_strict : StrictMono M_seq :=
    strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le_M : ∀ r, N_seq r ≤ M_seq r := fun r ↦ by
    cases r with | zero => exact le_rfl | succ r => exact le_max_right _ _
  let D : ℕ → ℕ := fun n ↦ max 1 (prefixLeFinsetSub M_seq n).card
  have hD_top : Tendsto D atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨max (M_seq R) R, fun n hn ↦ ?_⟩
    have hsub : Finset.range R ⊆ prefixLeFinsetSub M_seq n := fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [mem_prefixLeFinsetSub]
      exact ⟨by omega, (hM_strict.monotone hr.le).trans ((le_max_left _ _).trans hn)⟩
    exact (by simpa [Finset.card_range] using Finset.card_le_card hsub :
      R ≤ (prefixLeFinsetSub M_seq n).card).trans (le_max_right _ _)
  have hD_prop : ∀ n ≥ M_seq 0, 1 ≤ D n ∧ N_seq (D n - 1) ≤ n := by
    intro n hn
    have h0mem : 0 ∈ prefixLeFinsetSub M_seq n :=
      mem_prefixLeFinsetSub.mpr ⟨Nat.succ_pos n, hn⟩
    have hD1 : 1 ≤ D n := le_max_left _ _
    have hDeq : D n = (prefixLeFinsetSub M_seq n).card :=
      max_eq_right (Finset.card_pos.mpr ⟨0, h0mem⟩)
    have hD_le : D n ≤ n + 1 := by
      rw [hDeq]
      exact (Finset.card_le_card fun r hr ↦
        Finset.mem_range.mpr (mem_prefixLeFinsetSub.mp hr).1).trans_eq
        (Finset.card_range (n + 1))
    refine ⟨hD1, ?_⟩
    have hmem : D n - 1 ∈ prefixLeFinsetSub M_seq n := by
      by_contra hnot
      have hsub : prefixLeFinsetSub M_seq n ⊆ Finset.range (D n - 1) := fun s hs ↦ by
        rw [Finset.mem_range]; by_contra hge
        have hs' := mem_prefixLeFinsetSub.mp hs
        exact hnot (mem_prefixLeFinsetSub.mpr
          ⟨by omega, (hM_strict.monotone (Nat.le_of_not_lt hge)).trans hs'.2⟩)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range, ← hDeq] at hcard; omega
    exact (hN_le_M (D n - 1)).trans (mem_prefixLeFinsetSub.mp hmem).2
  let ι : ℕ → Type := fun d ↦ (Fin (d + 1) × Fin (d + 1) × Fin (2 ^ d + 1)) ⊕ Bool
  let Fι : (n : ℕ) → ι (D n) → Fin (m n) → ℝ := fun n l i ↦ match l with
    | Sum.inl (x₀, d, k) => ∫ p, basisFun x₀.1 d.1 k.1 p ∂(μ n i)
    | Sum.inr true => ∫ p, sizeDegLogWeight p ∂(μ n i)
    | Sum.inr false => communityKappa (μ n i)
  let ει : (n : ℕ) → ι (D n) → ℝ := fun n l ↦ match l with
    | Sum.inl _ => (D n : ℝ)⁻¹
    | Sum.inr true => (D n : ℝ)⁻¹
    | Sum.inr false => (D n : ℝ)⁻¹ * (max (Real.log (n : ℝ)) 1)⁻¹
  have hH_ex : ∀ n : ℕ, M_seq 0 ≤ n → ∃ H : Finset (Fin (m n)), H.card = m' n ∧
      ∀ l : ι (D n),
        |(m' n : ℝ)⁻¹ * ∑ i ∈ H, Fι n l i - (m n : ℝ)⁻¹ * ∑ i : Fin (m n), Fι n l i| ≤
          ει n l := by
    intro n hn
    obtain ⟨hD1, hNn⟩ := hD_prop n hn
    have hDrw : ((D n - 1 : ℕ) : ℝ) + 1 = (D n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hD1
    have hD2rw : ((D n - 1 : ℕ) : ℝ) + 2 = (D n : ℝ) + 1 := by linarith
    have hDpow : D n - 1 + 1 = D n := Nat.sub_add_cancel hD1
    obtain ⟨⟨hn2, hlog1, hm'1, hm'm, _, _, _, hm'_lo, _⟩, hbd1, hbd2⟩ :=
      hN_seq (D n - 1) n hNn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hDpos : (0 : ℝ) < (D n : ℝ) := by exact_mod_cast hD1
    have hm'pos : (0 : ℝ) < (m' n : ℝ) := by exact_mod_cast hm'1
    have hmpos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (hm'1.trans hm'm)
    let eι : ι (D n) ≃ Fin (Fintype.card (ι (D n))) := Fintype.equivFin (ι (D n))
    let Ffin : Fin (Fintype.card (ι (D n))) → Fin (m n) → ℝ := fun k ↦ Fι n (eι.symm k)
    let εfin : Fin (Fintype.card (ι (D n))) → ℝ := fun k ↦ ει n (eι.symm k)
    have hεfin : ∀ k, 0 < εfin k := fun k ↦ by
      dsimp only [εfin]; rcases eι.symm k with ⟨x₀, d, j⟩ | ⟨b⟩
      · exact inv_pos.mpr hDpos
      · cases b
        · exact mul_pos (inv_pos.mpr hDpos)
            (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
        · exact inv_pos.mpr hDpos
    have hW_nn : 0 ≤ W n := integral_nonneg fun p ↦
      mul_nonneg (sq_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
    have hW_eq : (m n : ℝ)⁻¹ * ∑ i : Fin (m n),
        ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i) = W n := by
      dsimp only [W]
      rw [integral_communityAvgMeasure (μ n)
        fun i ↦ integrable_sq_mul_degreeProb_here (hsupp n i)]
    have hm'inv : (m' n : ℝ)⁻¹ ≤ (2 * κ) / ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [← one_div, div_le_div_iff₀ hm'pos (mul_pos hnpos (by linarith))]
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * κ)).mp hm'_lo]
    have hsum_fin : ∑ k : Fin (Fintype.card (ι (D n))),
        ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Ffin k i) ^ 2)) / (εfin k) ^ 2 < 1 := by
      rw [Fintype.sum_equiv eι.symm _ (fun l ↦
          ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n l i) ^ 2)) / (ει n l) ^ 2)
          (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_bool]
      have hinl : ∑ x : Fin (D n + 1) × Fin (D n + 1) × Fin (2 ^ D n + 1),
          ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inl x) i) ^ 2)) /
            (ει n (Sum.inl x)) ^ 2 < 1 / 2 := by
        have hterm : ∀ x : Fin (D n + 1) × Fin (D n + 1) × Fin (2 ^ D n + 1),
            ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inl x) i) ^ 2)) /
              (ει n (Sum.inl x)) ^ 2 ≤ (D n : ℝ) ^ 2 / (m' n : ℝ) := by
          rintro ⟨x₀, d, k⟩
          have hle1 : ∀ i : Fin (m n), (Fι n (Sum.inl (x₀, d, k)) i) ^ 2 ≤ 1 := fun i ↦ by
            have hb := integral_basisFun_nonneg_le_one x₀.1 d.1 k.1 (μ n i)
            dsimp only [Fι]; nlinarith
          have havg : (m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inl (x₀, d, k)) i) ^ 2 ≤ 1 := by
            calc (m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inl (x₀, d, k)) i) ^ 2
                ≤ (m n : ℝ)⁻¹ * ∑ _i : Fin (m n), (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle1 i)
                    (inv_nonneg.mpr hmpos.le)
              _ = 1 := by simp [hmpos.ne']
          have hεeq : (ει n (Sum.inl (x₀, d, k))) ^ 2 = ((D n : ℝ) ^ 2)⁻¹ := by
            dsimp only [ει]; ring
          rw [hεeq, div_inv_eq_mul]
          calc (m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inl (x₀, d, k)) i) ^ 2) *
                (D n : ℝ) ^ 2
              ≤ (m' n : ℝ)⁻¹ * 1 * (D n : ℝ) ^ 2 := by gcongr
            _ = (D n : ℝ) ^ 2 / (m' n : ℝ) := by ring
        calc ∑ x : Fin (D n + 1) × Fin (D n + 1) × Fin (2 ^ D n + 1),
              ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inl x) i) ^ 2)) /
                (ει n (Sum.inl x)) ^ 2
            ≤ ∑ _x : Fin (D n + 1) × Fin (D n + 1) × Fin (2 ^ D n + 1),
                (D n : ℝ) ^ 2 / (m' n : ℝ) := Finset.sum_le_sum fun x _ ↦ hterm x
          _ = (((D n + 1 : ℝ) * (D n + 1 : ℝ) * ((2 ^ D n : ℕ) + 1 : ℝ)) *
                (D n : ℝ) ^ 2 / (m' n : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; ring
          _ < 1 / 2 := by simpa only [hD2rw, hDrw, hDpow] using hbd1
      have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
        have hle_sq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
          nlinarith [show (2 : ℝ) ≤ (n : ℝ) from mod_cast hn2]
        have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) :=
          (Real.log_le_log (by positivity) hle_sq).trans_eq (by rw [Real.log_pow]; norm_num)
        calc (Real.log ((n : ℝ) + 1)) ^ 2
            ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith [hnpos])) hlog_le 2
          _ = 4 * (Real.log (n : ℝ)) ^ 2 := by ring
      have htrue : ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ *
            ∑ i : Fin (m n), (Fι n (Sum.inr true) i) ^ 2)) / (ει n (Sum.inr true)) ^ 2 ≤
          (D n : ℝ) ^ 2 * (8 * κ) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) := by
        have havg_i : (m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inr true) i) ^ 2 ≤
            4 * (Real.log (n : ℝ)) ^ 2 * W n := by
          have hsum_i : ∑ i : Fin (m n), (Fι n (Sum.inr true) i) ^ 2 ≤
              (Real.log ((n : ℝ) + 1)) ^ 2 * ∑ i : Fin (m n),
                ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ integral_sizeDegLogWeight_sq_le (hsupp n i)
          calc (m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inr true) i) ^ 2
              ≤ (m n : ℝ)⁻¹ * ((Real.log ((n : ℝ) + 1)) ^ 2 * ∑ i : Fin (m n),
                  ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i)) :=
                mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hmpos.le)
            _ = (Real.log ((n : ℝ) + 1)) ^ 2 * W n := by rw [← hW_eq]; ring
            _ ≤ 4 * (Real.log (n : ℝ)) ^ 2 * W n := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hlog_sq hW_nn
        have hεeq : (ει n (Sum.inr true)) ^ 2 = ((D n : ℝ) ^ 2)⁻¹ := by dsimp only [ει]; ring
        rw [hεeq, div_inv_eq_mul]
        calc (m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inr true) i) ^ 2) *
              (D n : ℝ) ^ 2
            ≤ ((2 * κ) / ((n : ℝ) * Real.log (n : ℝ))) *
                (4 * (Real.log (n : ℝ)) ^ 2 * W n) * (D n : ℝ) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hm'inv havg_i
                (mul_nonneg (inv_nonneg.mpr hmpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
                (by positivity)) (sq_nonneg _)
          _ = (D n : ℝ) ^ 2 * (8 * κ) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) := by
              have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
              field_simp [hnpos.ne', hlog_ne]; ring
      have hfalse : ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ *
            ∑ i : Fin (m n), (Fι n (Sum.inr false) i) ^ 2)) / (ει n (Sum.inr false)) ^ 2 ≤
          (D n : ℝ) ^ 2 * (2 * κ) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) := by
        have havg_i : (m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inr false) i) ^ 2 ≤ W n :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            communityKappa_sq_le_integral_sq_weight (hsupp n i))
            (inv_nonneg.mpr hmpos.le)).trans_eq hW_eq
        have hεeq : (ει n (Sum.inr false)) ^ 2 = ((D n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)⁻¹ := by
          dsimp only [ει]; rw [max_eq_left hlog1]; ring
        rw [hεeq, div_inv_eq_mul]
        calc (m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), (Fι n (Sum.inr false) i) ^ 2) *
              ((D n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)
            ≤ ((2 * κ) / ((n : ℝ) * Real.log (n : ℝ))) * W n *
                ((D n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hm'inv havg_i
                (mul_nonneg (inv_nonneg.mpr hmpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
                (by positivity)) (by positivity)
          _ = (D n : ℝ) ^ 2 * (2 * κ) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) := by
              have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
              field_simp [hnpos.ne', hlog_ne]
      have hinr : ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ *
            ∑ i : Fin (m n), (Fι n (Sum.inr true) i) ^ 2)) / (ει n (Sum.inr true)) ^ 2 +
          ((m' n : ℝ)⁻¹ * ((m n : ℝ)⁻¹ *
            ∑ i : Fin (m n), (Fι n (Sum.inr false) i) ^ 2)) / (ει n (Sum.inr false)) ^ 2 <
          1 / 2 := by
        calc _ ≤ (D n : ℝ) ^ 2 * (8 * κ) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) +
              (D n : ℝ) ^ 2 * (2 * κ) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) :=
            add_le_add htrue hfalse
          _ = ((D n : ℝ) ^ 2 * (10 * κ)) * ((Real.log (n : ℝ) / (n : ℝ)) * W n) := by ring
          _ < 1 / 2 := by simpa only [hDrw] using hbd2
      linarith
    obtain ⟨H, hHcard, hHbd⟩ :=
      exists_finset_subset_avg_abs_le hm'1 hm'm Ffin εfin hεfin hsum_fin
    exact ⟨H, hHcard, fun l ↦
      by simpa only [Ffin, εfin, Equiv.symm_apply_apply] using hHbd (eι l)⟩
  let e : (n : ℕ) → Fin (m' n) ↪ Fin (m n) := fun n ↦
    @dite _ (M_seq 0 ≤ n) (Nat.decLe (M_seq 0) n)
      (fun hn ↦ ((hH_ex n hn).choose.equivFinOfCardEq
        (hH_ex n hn).choose_spec.1).symm.toEmbedding.trans (Function.Embedding.subtype _))
      (fun _ ↦ Fin.castLEEmb (hm'_le n))
  have he_bd : ∀ n ≥ M_seq 0, ∀ l : ι (D n),
      |(m' n : ℝ)⁻¹ * ∑ j : Fin (m' n), Fι n l (e n j) -
        (m n : ℝ)⁻¹ * ∑ i : Fin (m n), Fι n l i| ≤ ει n l := by
    intro n hn l
    let H := (hH_ex n hn).choose
    let eqv : Fin (m' n) ≃ H := (H.equivFinOfCardEq (hH_ex n hn).choose_spec.1).symm
    have he_eq : ∀ j : Fin (m' n), e n j = (eqv j : Fin (m n)) := fun j ↦ by
      dsimp only [e, eqv]
      split_ifs with h
      · rfl
      · exact (h hn).elim
    have hsum_eq : ∑ j : Fin (m' n), Fι n l (e n j) = ∑ i ∈ H, Fι n l i := by
      calc ∑ j : Fin (m' n), Fι n l (e n j)
          = ∑ j : Fin (m' n), Fι n l (eqv j : Fin (m n)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [he_eq j]
        _ = ∑ x : H, Fι n l (x : Fin (m n)) :=
            Equiv.sum_comp eqv (fun x : H ↦ Fι n l (x : Fin (m n)))
        _ = ∑ i ∈ H, Fι n l i := Finset.sum_coe_sort H (Fι n l)
    rw [hsum_eq]; exact (hH_ex n hn).choose_spec.2 l
  refine ⟨m', e, hm'_top, ?_, ?_, ?_⟩
  · intro f
    rw [Metric.tendsto_atTop]
    intro η hη
    let M : ℝ := ‖f‖ + 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (by linarith [norm_nonneg f])
    obtain ⟨X₀, hX₀⟩ := exists_tail_integral_lt (P := P) (δ := η / (8 * M)) (by positivity)
    obtain ⟨d₀, c, hc_bd, hf_approx⟩ :=
      exists_dyadic_approx f (δ := η / 8) (by positivity) X₀
    have hweak_tail : ∀ᶠ n : ℕ in atTop,
        ∫ p, tailIndBCF X₀ p ∂(communityAvgMeasure (μ n)) < η / (8 * M) :=
      (tendsto_order.1 (hweak (tailIndBCF X₀))).2 (η / (8 * M)) hX₀
    have hweak_f : ∀ᶠ n : ℕ in atTop,
        |∫ p, f p ∂(communityAvgMeasure (μ n)) - ∫ p, f p ∂P| < η / 8 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hweak f) (η / 8)
        (by positivity))).mono fun _ hn ↦ by simpa only [Real.dist_eq] using hn
    let K : ℝ := (X₀ + 1 : ℝ) * ((2 ^ d₀ : ℕ) + 1 : ℝ)
    have hD_big : ∀ᶠ n : ℕ in atTop, max X₀ d₀ ≤ D n ∧ (2 * M * K) / (D n : ℝ) < η / 4 :=
      (hD_top.eventually_ge_atTop (max X₀ d₀)).and
        ((tendsto_order.1 (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp hD_top))).2 (η / 4) (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (eventually_ge_atTop (M_seq 0) |>.and (hm'_ev.and (hD_top.eventually_ge_atTop (1 : ℕ)
        |>.and (hweak_tail.and (hweak_f.and hD_big)))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hnM, ⟨_, _, hm'1, hm'm, _, _, _, _, _⟩, hD1, hwt, hwf, hDm, hDK⟩ := hN n hn
    have hX₀_le : X₀ ≤ D n := (le_max_left X₀ d₀).trans hDm
    have hd₀_le : d₀ ≤ D n := (le_max_right X₀ d₀).trans hDm
    have _ : IsProbabilityMeasure (communityAvgMeasure (fun j ↦ μ n (e n j))) :=
      isProbabilityMeasure_communityAvgMeasure (by omega) _
    have _ : IsProbabilityMeasure (communityAvgMeasure (μ n)) :=
      isProbabilityMeasure_communityAvgMeasure (by omega) _
    refine weak_approx_step f hη (by exact_mod_cast hD1) hc_bd hf_approx hwt hwf hDK ?_
    intro x₀ hx₀ k hk
    have hx₀_lt : x₀ < D n + 1 := by omega
    have hd₀_lt : d₀ < D n + 1 := by omega
    have hk_lt : k < 2 ^ D n + 1 :=
      Nat.lt_succ_of_le (hk.trans (Nat.pow_le_pow_right (by norm_num) hd₀_le))
    have hsub_eq : ∫ p, basisFun x₀ d₀ k p ∂(communityAvgMeasure (fun j ↦ μ n (e n j))) =
        (m' n : ℝ)⁻¹ * ∑ j : Fin (m' n),
          Fι n (Sum.inl (⟨x₀, hx₀_lt⟩, ⟨d₀, hd₀_lt⟩, ⟨k, hk_lt⟩)) (e n j) :=
      integral_communityAvgMeasure (fun j ↦ μ n (e n j))
        fun j ↦ integrable_basisFun_of_prob x₀ d₀ k (μ n (e n j))
    have hfull_eq : ∫ p, basisFun x₀ d₀ k p ∂(communityAvgMeasure (μ n)) =
        (m n : ℝ)⁻¹ * ∑ i : Fin (m n),
          Fι n (Sum.inl (⟨x₀, hx₀_lt⟩, ⟨d₀, hd₀_lt⟩, ⟨k, hk_lt⟩)) i :=
      integral_communityAvgMeasure (μ n) fun i ↦ integrable_basisFun_of_prob x₀ d₀ k (μ n i)
    rw [hsub_eq, hfull_eq]
    exact he_bd n hnM (Sum.inl (⟨x₀, hx₀_lt⟩, ⟨d₀, hd₀_lt⟩, ⟨k, hk_lt⟩))
  · have hdiff : Tendsto (fun n : ℕ ↦
        ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (fun j ↦ μ n (e n j))) -
          ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hD_top))
      filter_upwards [eventually_ge_atTop (M_seq 0)] with n hn
      rw [Real.norm_eq_abs,
        integral_communityAvgMeasure (fun j ↦ μ n (e n j))
          fun j ↦ integrable_sizeDegLogWeight_of_supp (μ n (e n j)) (hsupp n (e n j)),
        integral_communityAvgMeasure (μ n)
          fun i ↦ integrable_sizeDegLogWeight_of_supp (μ n i) (hsupp n i)]
      exact he_bd n hn (Sum.inr true)
    simpa only [zero_add, sub_add_cancel] using hdiff.add hmom
  · have hpiece1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - ((m' n : ℝ) / (n : ℝ)) * κ_n n + C)
        atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -(κ_n n / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (hκ_lim.div_atTop tendsto_natCast_atTop_atTop).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds ?_ ?_
      · filter_upwards [hm'_ev] with n ⟨hn2, _, _, _, hlo, _, hm'_eq, _, _⟩
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hκn_pos : 0 < κ_n n := lt_of_lt_of_le (half_pos hκ_pos) hlo
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hceil_lt : (m' n : ℝ) < (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + 1 := by
          rw [hm'_eq]; exact Nat.ceil_lt_add_one (by positivity)
        have hmul := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hceil_lt hnpos) hκn_pos
        have hrhs : (((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) + 1) / (n : ℝ)) * κ_n n =
            Real.log (n : ℝ) + C + κ_n n / (n : ℝ) := by field_simp [hnpos.ne', hκn_pos.ne']
        linarith
      · filter_upwards [hm'_ev] with n ⟨hn2, _, _, _, hlo, _, hm'_eq, _, _⟩
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hκn_pos : 0 < κ_n n := lt_of_lt_of_le (half_pos hκ_pos) hlo
        have hceil_ge : (n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) ≤ (m' n : ℝ) := by
          rw [hm'_eq]; exact Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hceil_ge hnpos.le) hκn_pos.le
        have hlhs : ((n : ℝ) / κ_n n * (Real.log (n : ℝ) + C) / (n : ℝ)) * κ_n n =
            Real.log (n : ℝ) + C := by field_simp [hnpos.ne', hκn_pos.ne']
        linarith
    have hpiece2 : Tendsto (fun n : ℕ ↦
        ((m' n : ℝ) / (n : ℝ)) *
          (κ_n n - communityKappa (communityAvgMeasure (fun j ↦ μ n (e n j)))))
        atTop (𝓝 0) := by
      let B : ℝ := (2 / κ) * (1 + C) + 1
      have hB_pos : 0 < B := by positivity
      have hinv : Tendsto (fun n : ℕ ↦ (D n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hD_top)
      have h0 : Tendsto (fun n : ℕ ↦ B * (D n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using hinv.const_mul B
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop (M_seq 0), hm'_ev] with n hnM
        ⟨hn2, hlog1, hm'1, hm'm, _, _, _, _, hm'_hi⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
      have hdiff_κ : |κ_n n - communityKappa (communityAvgMeasure (fun j ↦ μ n (e n j)))| ≤
          (D n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹ := by
        rw [abs_sub_comm,
          communityKappa_communityAvgMeasure_eq (fun j ↦ μ n (e n j))
            fun j ↦ integrable_sizeDegWeight_of_supp (μ n (e n j)) (hsupp n (e n j)),
          show κ_n n = (m n : ℝ)⁻¹ * ∑ i : Fin (m n), Fι n (Sum.inr false) i from
            communityKappa_communityAvgMeasure_eq (μ n)
              fun i ↦ integrable_sizeDegWeight_of_supp (μ n i) (hsupp n i)]
        simpa [ει, max_eq_left hlog1] using he_bd n hnM (Sum.inr false)
      have hm'_div_log : ((m' n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ))⁻¹ ≤ B := by
        calc ((m' n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ))⁻¹
            ≤ ((2 / κ) * (Real.log (n : ℝ) + C) + 1) * (Real.log (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hm'_hi (inv_nonneg.mpr hlog_pos.le)
          _ = (2 / κ) * (1 + C * (Real.log (n : ℝ))⁻¹) + (Real.log (n : ℝ))⁻¹ := by
              field_simp [hlog_pos.ne']
          _ ≤ (2 / κ) * (1 + C * 1) + 1 := by
              have hinv1 : (Real.log (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1; gcongr
          _ = B := by dsimp only [B]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc ((m' n : ℝ) / (n : ℝ)) *
            |κ_n n - communityKappa (communityAvgMeasure (fun j ↦ μ n (e n j)))|
          ≤ ((m' n : ℝ) / (n : ℝ)) * ((D n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hdiff_κ (by positivity)
        _ = (((m' n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ))⁻¹) * (D n : ℝ)⁻¹ := by ring
        _ ≤ B * (D n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hm'_div_log (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hsum : Tendsto (fun n : ℕ ↦
        (Real.log (n : ℝ) - ((m' n : ℝ) / (n : ℝ)) * κ_n n + C) +
          ((m' n : ℝ) / (n : ℝ)) *
            (κ_n n - communityKappa (communityAvgMeasure (fun j ↦ μ n (e n j)))) - C)
        atTop (𝓝 (0 + 0 - C)) := (hpiece1.add hpiece2).sub tendsto_const_nhds
    rw [zero_add, zero_sub] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [communityLambdaStar_def]
    ring

end Subsampling

end Papers.arxiv_2311_09317

end
