module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.DifferenceMatching
public import Papers.arxiv_2305_00246.InteriorProof

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference-Set Interior for Subcritical Homogeneous RIFSs

Completes the formalization of Theorem `\label{y48}` in the subcritical regime
`1 / 2 < H.simDim < 1` for a homogeneous RIFS `H` on `ℝ` (`arXiv:2305.00246`), building on
`Papers.arxiv_2305_00246.DifferenceMatching` and `Papers.arxiv_2305_00246.InteriorProof`.

Combining the interval version of Lemma 34 (`pair_lemma_34_interval`), initial degree-bounded
matchings via `exists_degCount_moment_bound`, and iterated conditional Cramér survival via
`exists_pairMatching_cramer_params`, we establish
`Papers.arxiv_2305_00246.ae_nonempty_interior_difference_of_subcritical_homogeneous`.

## Main declarations

- `Papers.arxiv_2305_00246.ae_nonempty_interior_difference_of_subcritical_homogeneous`:
  almost surely wrt `H.probMeasure.prod H.probMeasure`, `interior (H.attractor p.2 -
  H.attractor p.1)` is nonempty when `1 / 2 < H.simDim < 1`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2305_00246

section SubcriticalDifferenceProof

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact hB x)

private lemma pair_lemma_34_interval {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hεη : ε + η < epsGeom a (differenceRIFS H ha0 ha1 hr).t (differenceRIFS H ha0 ha1 hr).θ)
    {n : ℕ} {p : SampleSpace L × SampleSpace L}
    (hp₁ : p.1 ∈ goodPreSampleSet H n) (hp₂ : p.2 ∈ goodPreSampleSet H n) :
    let D := differenceRIFS H ha0 ha1 hr
    let T₀ := preTypeSpace a D.t D.θ
    let W := typeSpace a D.t D.θ (ε + η)
    let Npre := (volume.real W / (4 * volume.real T₀)) * ((L * L : ℕ) * a) ^ n
    ∃ u v : ℝ, u < v ∧ v - u = a ^ n * (ell1Min a D.t D.θ (ε + η) / 2) ∧ Icc u v ⊆ T₀ ∧
      ∀ x ∈ Icc u v, Npre < (landingPairBranchCount H a p n x W : ℝ) := by
  classical
  let D := differenceRIFS H ha0 ha1 hr
  let T₀ := preTypeSpace a D.t D.θ; let W := typeSpace a D.t D.θ (ε + η)
  let Npre := (volume.real W / (4 * volume.real T₀)) * ((L * L : ℕ) * a) ^ n
  have hDL : 0 < L * L := mul_pos hL hL
  have hθD : ∀ i, 0 < D.θ i := fun i ↦ (D.isDensity i).θ_pos
  have hεη0 : 0 < ε + η := add_pos hε0 hη0
  have hT₀_open : IsOpen T₀ := isOpen_preTypeSpace hDL ha0 ha1 D.t hθD
  have hT₀_vol_lt : volume T₀ < ⊤ := (measure_mono (preTypeSpace_subset_Ioo_tilde hDL ha0 ha1
    D.t hθD)).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hW_meas : MeasurableSet W := measurableSet_typeSpace hDL ha0 ha1 D.t hθD hεη0
  have hW_sub : W ⊆ T₀ := typeSpace_subset_preTypeSpace a D.t D.θ (ε + η)
  have hW_vol_pos : 0 < volume.real W :=
    volume_real_typeSpace_pos hDL ha0 ha1 D.t hθD hεη0 hεη
  have hT₀_vol_pos : 0 < volume.real T₀ := ENNReal.toReal_pos (lt_of_lt_of_le
    (ENNReal.toReal_pos_iff.1 hW_vol_pos).1 (measure_mono hW_sub)).ne' hT₀_vol_lt.ne
  have hNpre_pos : 0 < Npre := by positivity
  have hW_int : Integrable (W.indicator fun _ ↦ (1 : ℝ)) volume :=
    ((integrableOn_const hT₀_vol_lt.ne).mono_set hW_sub).integrable_indicator hW_meas
  have hterm : ∀ w : (Fin n → Fin L) × (Fin n → Fin L), ∫ x in T₀, W.indicator (fun _ ↦ (1 : ℝ))
      (pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x) = a ^ n * volume.real W := fun w ↦ by
    have hzero : ∀ x ∈ T₀ᶜ, W.indicator (fun _ ↦ (1 : ℝ))
        (pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x) = 0 := fun x hx ↦
      Set.indicator_of_notMem (fun hmem ↦ hx (by
        rw [← pairIterMap_pairIterInvMap H ha0 p (List.ofFn w.1) (List.ofFn w.2) x]
        exact pairIterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hp₁ hp₂ w.1 w.2 (hW_sub hmem))) _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp only [pairIterInvMap_def, List.length_ofFn]
    rw [integral_sub_right_eq_self (fun u ↦ W.indicator (fun _ ↦ (1 : ℝ)) (u / a ^ n)),
      Measure.integral_comp_div, abs_of_pos (pow_pos ha0 n), smul_eq_mul,
      integral_indicator hW_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hcount_eq : ∫ x in T₀, (landingPairBranchCount H a p n x W : ℝ) =
      ((L * L : ℕ) * a) ^ n * volume.real W := by
    have hsum_fn : (fun x : ℝ ↦ (landingPairBranchCount H a p n x W : ℝ)) = fun x ↦
        ∑ w : (Fin n → Fin L) × (Fin n → Fin L), W.indicator (fun _ ↦ (1 : ℝ))
          (pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x) := by
      ext x; rw [landingPairBranchCount_def, landingPairBranchSet_def, Finset.card_filter,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by
        by_cases h : pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ W <;> simp [h]
    rw [hsum_fn, integral_finsetSum _ fun w _ ↦ by
      refine Integrable.integrableOn ?_; simp only [pairIterInvMap_def, List.length_ofFn]
      exact (hW_int.comp_div (pow_pos ha0 n).ne').comp_sub_right _]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_pow]; ring
  have hint_count : IntegrableOn (fun x ↦ (landingPairBranchCount H a p n x W : ℝ)) T₀ volume :=
    IntegrableOn.of_bound hT₀_vol_lt
      (Measurable.aestronglyMeasurable ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_landingPairBranchCount_prod H a n hW_meas).comp
          (measurable_const.prodMk measurable_id)))) (L ^ (2 * n) : ℝ)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), landingPairBranchCount_def,
          landingPairBranchSet_def]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, ← pow_add,
          two_mul]))
  obtain ⟨x_max, _, hmax_gt⟩ : ∃ x_max ∈ T₀,
      2 * Npre < (landingPairBranchCount H a p n x_max W : ℝ) := by
    by_contra hnone; push Not at hnone
    have hle := setIntegral_mono_on hint_count (integrableOn_const hT₀_vol_lt.ne)
      hT₀_open.measurableSet fun x hx ↦ hnone x hx
    rw [setIntegral_const, smul_eq_mul, hcount_eq] at hle
    have heq4 : 4 * volume.real T₀ * Npre = ((L * L : ℕ) * a) ^ n * volume.real W := by
      dsimp [Npre]; field_simp [hT₀_vol_pos.ne']
    linarith [mul_pos hT₀_vol_pos hNpre_pos]
  let Gn := landingPairBranchSet H a p n x_max W
  let predL : (Fin n → Fin L) × (Fin n → Fin L) → Prop := fun w ↦
    ∃ i : Fin (preTypeCompCount a D.t D.θ),
      pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x_max ∈
        Icc (compLeft a D.t D.θ i + (ε + η)) (compRight a D.t D.θ i - (ε + η)) ∧
      (compLeft a D.t D.θ i + compRight a D.t D.θ i) / 2 ≤
        pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x_max
  let GnLeft := Gn.filter predL; let GnRight := Gn.filter fun w ↦ ¬ predL w
  have hhalf : Npre < (GnLeft.card : ℝ) ∨ Npre < (GnRight.card : ℝ) := by_contra fun hnot ↦ by
    push Not at hnot
    have : (Gn.card : ℝ) = (GnLeft.card : ℝ) + (GnRight.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not predL).symm
    change 2 * Npre < (Gn.card : ℝ) at hmax_gt; linarith
  let ell1 := ell1Min a D.t D.θ (ε + η)
  have hell1_pos := ell1Min_pos hDL ha0 ha1 D.t hθD hεη0 hεη
  have hcnt_pos := preTypeCompCount_pos hDL ha0 ha1 D.t hθD
  have han_pos : 0 < a ^ n := pow_pos ha0 n
  have finishSide : ∀ (G : Finset ((Fin n → Fin L) × (Fin n → Fin L))) (d₀ d₁ : ℝ),
      d₀ < d₁ → d₁ - d₀ = ell1 / 2 → Npre < (G.card : ℝ) →
      (∀ w ∈ G, ∃ i : Fin (preTypeCompCount a D.t D.θ),
        compLeft a D.t D.θ i + (ε + η) - d₀ ≤
          pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x_max ∧
        pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x_max ≤
          compRight a D.t D.θ i - (ε + η) - d₁) →
      ∃ u v : ℝ, u < v ∧ v - u = a ^ n * (ell1 / 2) ∧ Icc u v ⊆ T₀ ∧
        ∀ x ∈ Icc u v, Npre < (landingPairBranchCount H a p n x W : ℝ) := by
    intro G d₀ d₁ hd_lt hd_len hG hwin
    have hsub : ∀ x ∈ Icc (x_max + a ^ n * d₀) (x_max + a ^ n * d₁),
        G ⊆ landingPairBranchSet H a p n x W := fun x ⟨hx1, hx2⟩ w hw ↦ by
      obtain ⟨i, hL1, hR1⟩ := hwin w hw
      have hshift : pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x =
          pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x_max + (x - x_max) / a ^ n := by
        simp only [pairIterInvMap_def, List.length_ofFn]; field_simp [han_pos.ne']; ring
      have hlo_div : d₀ ≤ (x - x_max) / a ^ n := (le_div_iff₀ han_pos).2 (by linarith)
      have hhi_div : (x - x_max) / a ^ n ≤ d₁ := (div_le_iff₀ han_pos).2 (by linarith)
      rw [mem_landingPairBranchSet, hshift, show W = typeSpace a D.t D.θ (ε + η) from rfl,
        typeSpace_eq_iUnion_Icc hDL ha0 ha1 D.t hθD hεη0]
      exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 (by exact_mod_cast lt_trans hNpre_pos hG)
    refine ⟨x_max + a ^ n * d₀, x_max + a ^ n * d₁,
      (add_lt_add_iff_left x_max).2 (mul_lt_mul_of_pos_left hd_lt han_pos),
      by linear_combination a ^ n * hd_len, fun x hx ↦ ?_, fun x hx ↦
        lt_of_lt_of_le hG (by exact_mod_cast Finset.card_le_card (hsub x hx))⟩
    rw [← pairIterMap_pairIterInvMap H ha0 p (List.ofFn w₀.1) (List.ofFn w₀.2) x]
    exact pairIterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hp₁ hp₂ w₀.1 w₀.2
      (hW_sub (mem_landingPairBranchSet.1 (hsub x hx hw₀)))
  rcases hhalf with hGL | hGR
  · refine finishSide GnLeft (-(ell1 / 2)) 0 (by linarith) (by ring) hGL fun w hw ↦ ?_
    obtain ⟨i, hyi, hmid⟩ := (Finset.mem_filter.1 hw).2
    have := ell1Min_le a D.t D.θ (ε + η) hcnt_pos i
    exact ⟨i, by dsimp [ell1] at *; linarith, by linarith [hyi.2]⟩
  · refine finishSide GnRight 0 (ell1 / 2) (by linarith) (by ring) hGR fun w hw ↦ ?_
    have hw_mem := Finset.mem_filter.1 hw
    have hyW := mem_landingPairBranchSet.1 hw_mem.1
    rw [show W = typeSpace a D.t D.θ (ε + η) from rfl,
      typeSpace_eq_iUnion_Icc hDL ha0 ha1 D.t hθD hεη0] at hyW
    rcases mem_iUnion.1 hyW with ⟨i, hyi⟩
    have := by_contra fun hge : ¬ pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x_max <
        (compLeft a D.t D.θ i + compRight a D.t D.θ i) / 2 ↦ hw_mem.2 ⟨i, hyi, not_lt.1 hge⟩
    have := ell1Min_le a D.t D.θ (ε + η) hcnt_pos i
    exact ⟨i, by linarith [hyi.1], by dsimp [ell1] at *; linarith⟩

private lemma nat_add_one_le_two_pow' (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ']; omega

private lemma one_sub_sum_le_prod_one_sub' {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    ∀ m : ℕ, 1 - ∑ k ∈ Finset.range m, s k ≤ ∏ k ∈ Finset.range m, (1 - s k)
  | 0 => by simp
  | m + 1 => by
    have ih := mul_le_mul_of_nonneg_right (one_sub_sum_le_prod_one_sub' hs m)
      (by linarith [(hs m).2] : 0 ≤ 1 - s m)
    have hnn : 0 ≤ ∑ k ∈ Finset.range m, s k := Finset.sum_nonneg fun k _ ↦ (hs k).1
    rw [Finset.prod_range_succ, Finset.sum_range_succ]; nlinarith [mul_nonneg hnn (hs m).1]

private noncomputable def pairASeq (L n r N0 k : ℕ) : ℝ :=
  ((L * L : ℕ) : ℝ) ^ (n + k * r) * (cramerTau L r) ^ (2 ^ (k - 1) * N0)

private lemma exists_n2_pair_bounds {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (hLa : 1 < ((L * L : ℕ) : ℝ) * a) (r : ℕ) (η ell1 : ℝ) {ρ_init c_init ξ : ℝ}
    (hρ_gt : 1 < ρ_init) (hρ_lt : ρ_init < ((L * L : ℕ) : ℝ) * a) (hc : 0 < c_init)
    (hξ : 0 < ξ) :
    ∃ n2 : ℕ, ∀ n ≥ n2,
      let N0 := Nat.floor (c_init * ((((L * L : ℕ) : ℝ) * a) / ρ_init) ^ n)
      0 < N0 ∧ ell1 / (6 * η) + 1 ≤ (((L * L : ℕ) : ℝ) * a) ^ n ∧
      (∀ k : ℕ, 0 < pairASeq L n r N0 k ∧ pairASeq L n r N0 k < 1 / 2) ∧
      Summable (pairASeq L n r N0) ∧ ∑' k : ℕ, pairASeq L n r N0 k < ξ / 4 := by
  let τ := cramerTau L r
  let L2 : ℕ := L * L; have hL2 : 0 < L2 := mul_pos hL hL
  have hτ0 : 0 < τ := cramerTau_pos L r; have hτ1 : τ < 1 := cramerTau_lt_one hL r
  have hL2_1 : (1 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2
  obtain ⟨B, hB⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ0.le hτ1).eventually_lt_const
    (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (Nat.cast_pos.2 hL2))).exists
  let B' := max B 1; have hB'_pos : (0 : ℝ) < (B' : ℝ) := by exact_mod_cast (by omega : 0 < B')
  have hL2τB : (L2 : ℝ) * τ ^ B' < 1 / 2 := by
    rw [lt_div_iff₀' (Nat.cast_pos.2 hL2)] at hB
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hτ0.le hτ1.le (le_max_left B 1)) (Nat.cast_nonneg L2)) hB
  let q_base : ℝ := ((L2 : ℝ) * a) / ρ_init
  have hq_gt : 1 < q_base := (one_lt_div (by positivity)).2 hρ_lt
  obtain ⟨nA, hnA⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hq_gt).eventually_lt_const
      (div_pos hc (mul_pos two_pos hB'_pos)))
  obtain ⟨nB, hnB⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually_gt_atTop (2 / c_init))
  obtain ⟨nC, hnC⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hLa).eventually_ge_atTop (ell1 / (6 * η) + 1))
  obtain ⟨nD, hnD⟩ := Filter.eventually_atTop.1 ((by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).const_mul
      ((L2 : ℝ) ^ r) : Tendsto (fun n : ℕ ↦ (L2 : ℝ) ^ r * ((L2 : ℝ) * τ ^ B') ^ n) atTop
        (𝓝 0)).eventually_lt_const (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (div_pos hξ (by norm_num : (0 : ℝ) < 16))))
  refine ⟨max nA (max nB (max nC nD)), fun n hn ↦ ?_⟩
  let N0 := Nat.floor (c_init * q_base ^ n)
  have hN0_pos : 0 < N0 := Nat.floor_pos.2 (by
    have := hnB n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    nlinarith [(div_lt_iff₀' hc).1 ((by linarith : 2 / c_init < q_base ^ n))])
  have hBN0 : B' * n ≤ N0 := by
    have hdiv : (n : ℝ) / q_base ^ n < c_init / (2 * (B' : ℝ)) := by
      simpa using hnA n ((le_max_left _ _).trans hn)
    rw [div_lt_div_iff₀ (pow_pos (by positivity) n) (by positivity)] at hdiv
    have h2lt : 2 ≤ c_init * q_base ^ n := by
      have := hnB n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      nlinarith [(div_lt_iff₀' hc).1 this]
    have hfl : c_init * q_base ^ n - 1 < (N0 : ℝ) := by
      linarith [Nat.lt_floor_add_one (c_init * q_base ^ n)]
    have hhalf : c_init * q_base ^ n / 2 ≤ c_init * q_base ^ n - 1 := by linarith
    exact_mod_cast (by nlinarith : (B' : ℝ) * (n : ℝ) ≤ (N0 : ℝ))
  let q0 : ℝ := (L2 : ℝ) ^ r * ((L2 : ℝ) * τ ^ B') ^ n
  have hq0_lt : q0 < min (1 / 2) (ξ / 16) :=
    hnD n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hq0_half : q0 < 1 / 2 := hq0_lt.trans_le (min_le_left _ _)
  have hbase_le : (L2 : ℝ) ^ (n + r) * τ ^ N0 ≤ q0 := by
    have hτN0 : τ ^ N0 ≤ (τ ^ B') ^ n := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hτ0.le hτ1.le hBN0
    calc (L2 : ℝ) ^ (n + r) * τ ^ N0 = (L2 : ℝ) ^ r * ((L2 : ℝ) ^ n * τ ^ N0) := by
          rw [pow_add]; ring
      _ ≤ (L2 : ℝ) ^ r * ((L2 : ℝ) ^ n * (τ ^ B') ^ n) := by gcongr
      _ = q0 := by dsimp [q0]; rw [mul_pow]
  have hL2r_le : (L2 : ℝ) ^ r * τ ^ N0 ≤ q0 := (mul_le_mul_of_nonneg_right (by
    rw [pow_add]; exact le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg L2) r)
      (one_le_pow₀ hL2_1)) (pow_nonneg hτ0.le _)).trans hbase_le
  have ha0_le : pairASeq L n r N0 0 ≤ q0 := by
    rw [pairASeq, zero_mul, add_zero, Nat.zero_sub, pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_right (pow_right_mono₀ hL2_1 (Nat.le_add_right n r))
      (pow_nonneg hτ0.le _)).trans hbase_le
  have ha_succ_le : ∀ m : ℕ, pairASeq L n r N0 (m + 1) ≤ q0 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hτm : τ ^ (2 ^ m * N0) ≤ τ ^ ((m + 1) * N0) :=
      pow_le_pow_of_le_one hτ0.le hτ1.le (Nat.mul_le_mul_right N0 (nat_add_one_le_two_pow' m))
    calc pairASeq L n r N0 (m + 1)
        = (L2 : ℝ) ^ (n + (m + 1) * r) * τ ^ (2 ^ m * N0) := by simp [pairASeq, τ, L2]
      _ ≤ (L2 : ℝ) ^ (n + (m + 1) * r) * τ ^ ((m + 1) * N0) := by gcongr
      _ = ((L2 : ℝ) ^ (n + r) * τ ^ N0) * ((L2 : ℝ) ^ r * τ ^ N0) ^ m := by
          rw [Nat.add_mul m 1 r, Nat.add_mul m 1 N0, one_mul, one_mul, ← Nat.add_assoc]
          simp_rw [pow_add, mul_pow, ← pow_mul]; rw [mul_comm r m, mul_comm N0 m]; ring
      _ ≤ q0 * (1 / 2 : ℝ) ^ m := by gcongr; exact hL2r_le.trans hq0_half.le
  have hsum : Summable (pairASeq L n r N0) := (summable_nat_add_iff 1).1
    (Summable.of_nonneg_of_le (fun m ↦ by dsimp [pairASeq]; positivity) ha_succ_le
      (summable_geometric_two.mul_left q0))
  refine ⟨hN0_pos, hnC n ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hn))),
    fun k ↦ ⟨by dsimp [pairASeq]; positivity, ?_⟩, hsum, ?_⟩
  · cases k with
    | zero => exact ha0_le.trans_lt hq0_half
    | succ m => exact ((ha_succ_le m).trans (mul_le_of_le_one_right (by dsimp [q0]; positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hq0_half
  · rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have htail : ∑' m : ℕ, pairASeq L n r N0 (m + 1) ≤ 2 * q0 :=
      (((summable_nat_add_iff 1).2 hsum).tsum_le_tsum ha_succ_le
        (summable_geometric_two.mul_left q0)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_two]; ring)
    have hq0_ξ : q0 < ξ / 16 := hq0_lt.trans_le (min_le_right _ _); linarith

private lemma measureReal_biUnion_le_card_mul {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (A : ι → Set α) (B : ℝ)
    (hA : ∀ i ∈ S, μ.real (A i) ≤ B) :
    μ.real (⋃ i ∈ S, A i) ≤ (S.card : ℝ) * B := by
  refine (measureReal_biUnion_finset_le S A).trans ?_
  calc ∑ i ∈ S, μ.real (A i) ≤ ∑ _i ∈ S, B := Finset.sum_le_sum hA
    _ = (S.card : ℝ) * B := by simp [nsmul_eq_mul]

private lemma measureReal_inter_eq_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A B : Set α) (hB : μ Bᶜ = 0) :
    μ.real (A ∩ B) = μ.real A := by
  have heq : μ (A ∩ B) = μ A := le_antisymm (measure_mono inter_subset_left)
    ((measure_mono fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hx, hxB⟩
      · exact Or.inr hxB).trans ((measure_union_le (A ∩ B) Bᶜ).trans (by simp [hB])))
  simp only [Measure.real, heq]

private lemma pair_grid_survival_bound {L : ℕ} (hL : 0 < L)
    (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    {ε η : ℝ} {r n N0 : ℕ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hεη_geom : ε + η < epsGeom a (differenceRIFS H ha0 ha1 hr).t
      (differenceRIFS H ha0 ha1 hr).θ)
    (hN0_pos : 0 < N0)
    (hn_len : ell1Min a (differenceRIFS H ha0 ha1 hr).t
      (differenceRIFS H ha0 ha1 hr).θ (ε + η) / (6 * η) + 1 ≤
      (((L * L : ℕ) : ℝ) * a) ^ n)
    (hn_a : ∀ k : ℕ, 0 < pairASeq L n r N0 k ∧ pairASeq L n r N0 k < 1 / 2)
    (hn_sum : Summable (pairASeq L n r N0))
    (hcramer_step : ∀ {m N_prev : ℕ}, 0 < N_prev →
      ∀ {A : Set (SampleSpace L × SampleSpace L)}, MeasurableSet A →
        (∀ p₁ p₂ : SampleSpace L × SampleSpace L,
          (∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u) →
          (∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) →
          (p₁ ∈ A ↔ p₂ ∈ A)) →
        ∀ {x : ℝ}, (∀ p ∈ A, HasDisjointPairMatching H a p m x
          (typeSpace a (differenceRIFS H ha0 ha1 hr).t
            (differenceRIFS H ha0 ha1 hr).θ ε) N_prev) →
        (H.probMeasure.prod H.probMeasure).real
          (A ∩ {p | ¬ HasDisjointPairMatching H a p (m + r) x
            (typeSpace a (differenceRIFS H ha0 ha1 hr).t
              (differenceRIFS H ha0 ha1 hr).θ (ε + η)) (2 * N_prev)}) ≤
          (cramerTau L r) ^ N_prev * (H.probMeasure.prod H.probMeasure).real A)
    {Ω₀ : Set (SampleSpace L × SampleSpace L)} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_pref : ∀ {m : ℕ}, n ≤ m → ∀ {p₁ p₂ : SampleSpace L × SampleSpace L},
      (∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u) →
      (∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) →
      (p₁ ∈ Ω₀ ↔ p₂ ∈ Ω₀))
    (l : Fin (gridCount a (differenceRIFS H ha0 ha1 hr).t
      (differenceRIFS H ha0 ha1 hr).θ ε η n))
    (hΩ₀_sub : ∀ p ∈ Ω₀, ∀ x ∈ gridInterval a (differenceRIFS H ha0 ha1 hr).t
      (differenceRIFS H ha0 ha1 hr).θ ε η n l,
      HasDisjointPairMatching H a p n x
        (typeSpace a (differenceRIFS H ha0 ha1 hr).t
          (differenceRIFS H ha0 ha1 hr).θ (ε + η)) N0) :
    (1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j) *
        (H.probMeasure.prod H.probMeasure).real Ω₀ ≤
      (H.probMeasure.prod H.probMeasure).real (Ω₀ ∩ ⋂ M : ℕ,
        {p | ∀ x ∈ gridInterval a (differenceRIFS H ha0 ha1 hr).t
          (differenceRIFS H ha0 ha1 hr).θ ε η n l,
          HasDisjointPairMatching H a p (n + M * r) x
            (typeSpace a (differenceRIFS H ha0 ha1 hr).t
              (differenceRIFS H ha0 ha1 hr).θ ε) (2 ^ M * N0)}) := by
  let D := differenceRIFS H ha0 ha1 hr
  have hDL : 0 < L * L := mul_pos hL hL
  have hθD : ∀ k, 0 < D.θ k := fun k ↦ (D.isDensity k).θ_pos
  have hεη0 : 0 < ε + η := add_pos hε0 hη0
  let Tε := typeSpace a D.t D.θ ε; let W := typeSpace a D.t D.θ (ε + η)
  have hW_sub_Tε : W ⊆ Tε := typeSpace_subset_typeSpace_of_le hDL ha0 ha1 D.t hθD hε0 (by linarith)
  let J := gridInterval a D.t D.θ ε η n l
  let E : ℕ → Set (SampleSpace L × SampleSpace L) := fun M ↦
    {p | ∀ x ∈ J, HasDisjointPairMatching H a p (n + M * r) x Tε (2 ^ M * N0)}
  have hE_meas : ∀ M, MeasurableSet (E M) := fun M ↦
    measurableSet_forall_Icc_disjointPairMatching H hDL ha0 ha1 D.t hθD hε0 (n + M * r)
      (gridLeft a D.t D.θ ε η n l) (gridRight a D.t D.θ ε η n l) (2 ^ M * N0)
  have hE0_sub : Ω₀ ⊆ E 0 := fun p hp x hx ↦ by
    simpa [E] using hasDisjointPairMatching_mono_set hW_sub_Tε (hΩ₀_sub p hp x hx)
  let Ωpref : ℕ → Set (SampleSpace L × SampleSpace L) := fun M ↦
    Ω₀ ∩ ⋂ j ∈ Finset.range (M + 1), E j
  have hΩpref_meas : ∀ M, MeasurableSet (Ωpref M) := fun M ↦ hΩ₀_meas.inter
    (MeasurableSet.biInter (Finset.range (M + 1)).countable_toSet fun j _ ↦ hE_meas j)
  have hΩpref_inv : ∀ M, ∀ p₁ p₂ : SampleSpace L × SampleSpace L,
      (∀ u : List (Fin L), u.length < n + M * r → p₁.1 u = p₂.1 u) →
      (∀ u : List (Fin L), u.length < n + M * r → p₁.2 u = p₂.2 u) →
      (p₁ ∈ Ωpref M ↔ p₂ ∈ Ωpref M) := fun M p₁ p₂ h1 h2 ↦ by
    have hpE : (∀ j ∈ Finset.range (M + 1), p₁ ∈ E j) ↔
        (∀ j ∈ Finset.range (M + 1), p₂ ∈ E j) :=
      forall₂_congr fun j hj ↦ forall₂_congr fun x _ ↦
        hasDisjointPairMatching_prefix_invariant H a (by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj); nlinarith) h1 h2 x Tε _
    simpa only [Ωpref, mem_inter_iff, mem_iInter] using
      and_congr (hΩ₀_pref (Nat.le_add_right n (M * r)) h1 h2) hpE
  have hstep_prob : ∀ M : ℕ,
      (1 - pairASeq L n r N0 (M + 1)) *
        (H.probMeasure.prod H.probMeasure).real (Ωpref M) ≤
      (H.probMeasure.prod H.probMeasure).real (Ωpref (M + 1)) := fun M ↦ by
    let m := n + M * r; let N_prev := 2 ^ M * N0
    have hN_prev_pos : 0 < N_prev := mul_pos (pow_pos zero_lt_two M) hN0_pos
    let u := gridLeft a D.t D.θ ε η n l; let v := gridRight a D.t D.θ ε η n l
    let δ_mesh := η * a ^ (2 * n + (M + 1) * r)
    have hnet_X := exists_net_Icc
      (gridLeft_lt_gridRight hDL ha0 ha1 D.t hθD hεη0 hεη_geom n l).le
      (mul_pos hη0 (pow_pos ha0 (2 * n + (M + 1) * r)))
    let X := hnet_X.choose; have hX := hnet_X.choose_spec
    have hdense_mr : ∀ x ∈ J, ∃ x' ∈ X, |x - x'| ≤ η * a ^ (m + r) := fun x hx ↦ by
      obtain ⟨x', hx'X, hlo_x, hhi_x⟩ := hX.2.2 x hx
      have hexp : m + r ≤ 2 * n + (M + 1) * r := by
        dsimp [m]; rw [Nat.add_mul, one_mul]; omega
      exact ⟨x', hx'X, (abs_le.2 ⟨by linarith, by linarith⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1.le hexp) hη0.le)⟩
    have hX_card : X.card ≤ (L * L) ^ (n + (M + 1) * r) := by
      have ha_pos : 0 < a ^ (n + (M + 1) * r) := pow_pos ha0 _
      have han_pos := pow_pos ha0 n
      have h1 : (v - u) / δ_mesh ≤
          (ell1Min a D.t D.θ (ε + η) / (6 * η)) / a ^ (n + (M + 1) * r) := by
        rw [show δ_mesh = η * a ^ n * a ^ (n + (M + 1) * r) by
          dsimp [δ_mesh]; rw [mul_assoc, ← pow_add,
            show n + (n + (M + 1) * r) = 2 * n + (M + 1) * r by omega]]
        exact (div_le_div_of_nonneg_right
          (gridRight_sub_gridLeft_le hDL ha0 ha1 D.t hθD hεη0 hεη_geom n l)
          (by positivity)).trans_eq (by field_simp [han_pos.ne', hη0.ne', ha_pos.ne'])
      have h2 : (1 : ℝ) ≤ 1 / a ^ (n + (M + 1) * r) :=
        (one_le_div ha_pos).2 (pow_le_one₀ ha0.le ha1.le)
      have h3 : (X.card : ℝ) ≤
          (ell1Min a D.t D.θ (ε + η) / (6 * η) + 1) / a ^ (n + (M + 1) * r) := by
        rw [add_div]; linarith [hX.2.1]
      have h4 : ell1Min a D.t D.θ (ε + η) / (6 * η) + 1 ≤
          (((L * L : ℕ) : ℝ) * a) ^ (n + (M + 1) * r) :=
        hn_len.trans (le_trans (le_mul_of_one_le_right (pow_nonneg (by positivity) n)
          (one_le_pow₀ (by
            have : 0 < ell1Min a D.t D.θ (ε + η) / (6 * η) :=
              div_pos (ell1Min_pos hDL ha0 ha1 D.t hθD hεη0 hεη_geom) (by positivity)
            have hpow : (1 : ℝ) ≤ (((L * L : ℕ) : ℝ) * a) ^ n := by linarith
            by_contra hle; push Not at hle
            have := pow_le_one₀ (by positivity) hle.le (n := n); linarith)))
          (pow_add _ n ((M + 1) * r)).symm.le)
      have hX_le_r : (X.card : ℝ) ≤ (((L * L) ^ (n + (M + 1) * r) : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact h3.trans ((div_le_div_of_nonneg_right h4 ha_pos.le).trans_eq
          (by rw [mul_pow, mul_div_cancel_right₀ _ ha_pos.ne']))
      exact_mod_cast hX_le_r
    have hΩ_next : Ωpref (M + 1) = Ωpref M ∩ E (M + 1) := by
      ext p; simp only [Ωpref, mem_inter_iff, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun ⟨hp, hk⟩ ↦ ⟨⟨hp, fun j hjM ↦ hk j (Nat.le_succ_of_le hjM)⟩, hk (M + 1) le_rfl⟩,
        fun ⟨⟨hp, hk⟩, hM1⟩ ↦ ⟨hp, fun j hjM1 ↦
          (Nat.lt_or_eq_of_le hjM1).elim (fun h ↦ hk j (Nat.lt_succ_iff.1 h))
            (fun h ↦ h ▸ hM1)⟩⟩
    have hdiff_sub : Ωpref M \ E (M + 1) ⊆
        ⋃ x' ∈ X, Ωpref M ∩
          {p | ¬ HasDisjointPairMatching H a p (m + r) x' W (2 * N_prev)} := by
      rintro p ⟨hpA, hpnotE⟩; by_contra hnone; rw [mem_iUnion₂] at hnone; push Not at hnone
      exact hpnotE fun x hx ↦ by
        obtain ⟨x', hx'X, hdist⟩ := hdense_mr x hx
        have hx'_ok : HasDisjointPairMatching H a p (m + r) x' W (2 * N_prev) :=
          by_contra fun hnot ↦ hnone x' hx'X ⟨hpA, hnot⟩
        rw [show n + (M + 1) * r = m + r by dsimp [m]; ring,
          show 2 ^ (M + 1) * N0 = 2 * N_prev by dsimp [N_prev]; ring]
        exact hasDisjointPairMatching_shift H ha0 ha1 D.t hθD hDL hε0 hεη0 le_rfl p (m + r)
          (by rw [mul_comm]; exact hdist) hx'_ok
    have hstep_x' : ∀ x' ∈ X, (H.probMeasure.prod H.probMeasure).real (Ωpref M ∩
          {p | ¬ HasDisjointPairMatching H a p (m + r) x' W (2 * N_prev)}) ≤
        (cramerTau L r) ^ N_prev * (H.probMeasure.prod H.probMeasure).real (Ωpref M) :=
      fun x' hx' ↦ hcramer_step hN_prev_pos (hΩpref_meas M) (hΩpref_inv M)
        fun p hp ↦ (mem_iInter₂.1 hp.2 M (Finset.mem_range.2 (Nat.lt_succ_self M))) x'
          (hX.1 hx')
    have hdiff_le : (H.probMeasure.prod H.probMeasure).real (Ωpref M \ E (M + 1)) ≤
        pairASeq L n r N0 (M + 1) * (H.probMeasure.prod H.probMeasure).real (Ωpref M) := by
      have hsum := (measureReal_mono hdiff_sub (measure_ne_top _ _)).trans
        (measureReal_biUnion_le_card_mul (H.probMeasure.prod H.probMeasure) X _ _ hstep_x')
      have hX_real : (X.card : ℝ) ≤ ((L * L : ℕ) : ℝ) ^ (n + (M + 1) * r) := by
        exact_mod_cast hX_card
      rw [← mul_assoc] at hsum
      refine hsum.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      rw [show pairASeq L n r N0 (M + 1) =
          ((L * L : ℕ) : ℝ) ^ (n + (M + 1) * r) * (cramerTau L r) ^ N_prev by
        simp [pairASeq, N_prev]]
      exact mul_le_mul_of_nonneg_right hX_real (pow_nonneg (cramerTau_pos L r).le _)
    have hΩ_union : (H.probMeasure.prod H.probMeasure).real (Ωpref (M + 1)) +
        (H.probMeasure.prod H.probMeasure).real (Ωpref M \ E (M + 1)) =
        (H.probMeasure.prod H.probMeasure).real (Ωpref M) := by
      rw [← measureReal_union
          (by rw [hΩ_next, Set.disjoint_left]; exact fun _ h1 h2 ↦ h2.2 h1.2)
          ((hΩpref_meas M).diff (hE_meas (M + 1))),
        show Ωpref (M + 1) ∪ (Ωpref M \ E (M + 1)) = Ωpref M from by
          rw [hΩ_next]; ext p; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto]
    linarith
  have hΩpref0 : Ωpref 0 = Ω₀ := by
    ext p; simp only [Ωpref, zero_add, Finset.range_one, mem_inter_iff, Finset.mem_singleton,
      iInter_iInter_eq_left]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hE0_sub h⟩⟩
  have hprod_le : ∀ M : ℕ, (∏ j ∈ Finset.range M, (1 - pairASeq L n r N0 (j + 1))) *
      (H.probMeasure.prod H.probMeasure).real Ω₀ ≤
      (H.probMeasure.prod H.probMeasure).real (Ωpref M) := fun M ↦ by
    induction M with
    | zero => simp [hΩpref0]
    | succ M ih =>
      have h1s : 0 ≤ 1 - pairASeq L n r N0 (M + 1) := by linarith [(hn_a (M + 1)).2]
      rw [Finset.prod_range_succ, mul_assoc, mul_comm (1 - pairASeq L n r N0 (M + 1))]
      exact ((mul_le_mul_of_nonneg_left ih h1s).trans_eq' (by ring)).trans (hstep_prob M)
  have hsum_bd : ∀ M : ℕ, (1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j) *
      (H.probMeasure.prod H.probMeasure).real Ω₀ ≤
      (H.probMeasure.prod H.probMeasure).real (Ωpref M) := fun M ↦ by
    have hs : ∀ j, 0 ≤ pairASeq L n r N0 (j + 1) ∧ pairASeq L n r N0 (j + 1) ≤ 1 := fun j ↦
      ⟨(hn_a (j + 1)).1.le, by linarith [(hn_a (j + 1)).2]⟩
    have h1 := ((summable_nat_add_iff 1).2 hn_sum).sum_le_tsum (Finset.range M)
      fun j _ ↦ (hn_a (j + 1)).1.le
    have h2 : ∑' j : ℕ, pairASeq L n r N0 (j + 1) ≤ ∑' j : ℕ, pairASeq L n r N0 j := by
      rw [← hn_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]; linarith [(hn_a 0).1]
    have h3 : 0 ≤ ∑' j : ℕ, pairASeq L n r N0 j := tsum_nonneg fun j ↦ (hn_a j).1.le
    exact (mul_le_mul_of_nonneg_right ((by linarith :
      1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j ≤
        1 - ∑ j ∈ Finset.range M, pairASeq L n r N0 (j + 1)).trans
      (one_sub_sum_le_prod_one_sub' hs M)) measureReal_nonneg).trans (hprod_le M)
  have hanti : Antitone Ωpref := fun M₁ M₂ hM p ⟨h1, h2⟩ ↦ ⟨h1, by
    simp only [mem_iInter, Finset.mem_range] at h2 ⊢
    exact fun j hj ↦ h2 j (lt_of_lt_of_le hj (Nat.add_le_add_right hM 1))⟩
  have hInter_eq : (⋂ M : ℕ, Ωpref M) = Ω₀ ∩ ⋂ M : ℕ, E M := by
    ext p; simp only [Ωpref, mem_iInter, mem_inter_iff, Finset.mem_range]
    exact ⟨fun h ↦ ⟨(h 0).1, fun M ↦ (h M).2 M (Nat.lt_succ_self M)⟩,
      fun ⟨h1, h2⟩ M ↦ ⟨h1, fun _ _ ↦ h2 _⟩⟩
  by_cases hnn : 0 ≤ (1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j) *
      (H.probMeasure.prod H.probMeasure).real Ω₀
  · rw [← ENNReal.toReal_ofReal hnn]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← hInter_eq, hanti.measure_iInter (fun M ↦ (hΩpref_meas M).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun M ↦ (ENNReal.ofReal_le_ofReal (hsum_bd M)).trans_eq
      (by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  · exact le_trans (not_le.1 hnn).le measureReal_nonneg

/-- **Subcritical difference-set interior theorem**: for every homogeneous RIFS
`H` with `0 < L`, uniform contraction ratio `a ∈ (0, 1)`, and `1 / 2 < H.simDim < 1`, the
algebraic difference `H.attractor p.2 - H.attractor p.1` almost surely has nonempty interior with
respect to `H.probMeasure.prod H.probMeasure`. -/
theorem ae_nonempty_interior_difference_of_subcritical_homogeneous {L : ℕ} (hL : 0 < L)
    (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    (hlo : 1 / 2 < H.simDim) (hhi : H.simDim < 1) :
    ∀ᵐ p : SampleSpace L × SampleSpace L ∂(H.probMeasure.prod H.probMeasure),
      (interior (H.attractor p.2 - H.attractor p.1)).Nonempty := by
  classical
  let D := differenceRIFS H ha0 ha1 hr
  have hDL : 0 < L * L := mul_pos hL hL
  have hrD : ∀ k, D.r k = a := differenceRIFS_r H ha0 ha1 hr
  have hD_dim : 1 < D.simDim := by rw [differenceRIFS_simDim H hL ha0 ha1 hr]; linarith
  have hLa_D : 1 < ((L * L : ℕ) : ℝ) * a := by
    have hsum := (D.lt_simDim_iff hDL).1 hD_dim; simpa [hrD, abs_of_pos ha0] using hsum
  have hθD : ∀ k, 0 < D.θ k := fun k ↦ (D.isDensity k).θ_pos
  obtain ⟨ε, η, r, hε0, hη0, hεη_main, hr1, hcramer_step⟩ :=
    exists_pairMatching_cramer_params H hL ha0 ha1 hr hlo hhi
  have hεη0 : 0 < ε + η := add_pos hε0 hη0
  have hεη_geom := lt_trans hεη_main (epsMain_lt_epsGeom D hDL ha0 ha1)
  let T₀ := preTypeSpace a D.t D.θ
  let Tε := typeSpace a D.t D.θ ε; let W := typeSpace a D.t D.θ (ε + η)
  have hTε_meas := measurableSet_typeSpace hDL ha0 ha1 D.t hθD hε0
  have hW_meas := measurableSet_typeSpace hDL ha0 ha1 D.t hθD hεη0
  have hW_sub_Tε : W ⊆ Tε := typeSpace_subset_typeSpace_of_le hDL ha0 ha1 D.t hθD hε0 (by linarith)
  have hTε_sub_T₀ : Tε ⊆ T₀ := typeSpace_subset_preTypeSpace a D.t D.θ ε
  have hW_sub_T₀ : W ⊆ T₀ := typeSpace_subset_preTypeSpace a D.t D.θ (ε + η)
  have hW_vol_pos : 0 < volume.real W :=
    volume_real_typeSpace_pos hDL ha0 ha1 D.t hθD hεη0 hεη_geom
  have hT₀_vol_lt : volume T₀ < ⊤ := (measure_mono (preTypeSpace_subset_Ioo_tilde hDL ha0 ha1
    D.t hθD)).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hT₀_vol_pos : 0 < volume.real T₀ := ENNReal.toReal_pos (lt_of_lt_of_le
    (ENNReal.toReal_pos_iff.1 hW_vol_pos).1 (measure_mono hW_sub_T₀)).ne' hT₀_vol_lt.ne
  obtain ⟨B_H, _, hB_H⟩ := exists_uniform_TWord_bound H
  let α0 := tildeAlpha a D.t D.θ; let β0 := tildeBeta a D.t D.θ; let diam := β0 - α0
  have hdiam_pos : 0 < diam := by
    obtain ⟨x₀, hx₀⟩ := preTypeSpace_nonempty hDL ha0 ha1 D.t hθD
    have hIoo := preTypeSpace_subset_Ioo_tilde hDL ha0 ha1 D.t hθD hx₀
    dsimp [diam, α0, β0]; linarith [hIoo.1, hIoo.2]
  let B_D : ℝ := max |α0| |β0|
  let B_init : ℝ := B_H + B_D + |α0| + |β0| + 1
  have hB_init_pos : 0 < B_init := by positivity
  let ρ_init : ℝ := (1 + ((L * L : ℕ) : ℝ) * a) / 2
  have hρ_gt : 1 < ρ_init := by dsimp only [ρ_init]; linarith
  have hρ_lt : ρ_init < ((L * L : ℕ) : ℝ) * a := by dsimp only [ρ_init]; linarith
  obtain ⟨p₀, hp₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ_gt).eventually_gt_atTop
    (1 / a)).exists
  let p_init : ℕ := max p₀ 1
  have hp_init1 : 1 ≤ p_init := le_max_right _ _
  have h_ainv_lt : 1 / a < ρ_init ^ p_init :=
    lt_of_lt_of_le hp₀ (pow_le_pow_right₀ hρ_gt.le (le_max_left _ _))
  obtain ⟨C_p, _, hC_p⟩ := exists_degCount_moment_bound H hL ha0 ha1 hr hhi (by positivity) p_init
    (diam := 2 * diam)
  let c_pre : ℝ := volume.real W / (4 * volume.real T₀)
  have hc_pre_pos : 0 < c_pre := by positivity
  let c_init : ℝ := c_pre / 4; have hc_init_pos : 0 < c_init := by positivity
  let C_Y : ℝ := 2 * B_init / diam + 1; have hC_Y_pos : 0 < C_Y := by positivity
  have hprob_good :
      (H.probMeasure.prod H.probMeasure) (H.goodSampleSet ×ˢ H.goodSampleSet) = 1 := by
    rw [Measure.prod_prod, H.probMeasure_goodSampleSet_eq_one, one_mul]
  rw [ae_iff]
  have hbad_le : ∀ k_err : ℕ, (H.probMeasure.prod H.probMeasure)
      {p | ¬ (interior (H.attractor p.2 - H.attractor p.1)).Nonempty} ≤
      ENNReal.ofReal (1 / ((k_err : ℝ) + 1)) := fun k_err ↦ by
    let ξ : ℝ := 1 / ((k_err : ℝ) + 1); have hξ : 0 < ξ := by positivity
    let δ_deg : ℝ := (1 / a) / ρ_init ^ p_init
    have hδ_deg_lt : δ_deg < 1 := (div_lt_one (pow_pos (by positivity) _)).2 h_ainv_lt
    obtain ⟨n_deg, hn_deg⟩ := Filter.eventually_atTop.1 ((by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hδ_deg_lt).const_mul
        (C_Y * C_p) : Tendsto (fun m : ℕ ↦ (C_Y * C_p) * δ_deg ^ m) atTop (𝓝 0)).eventually_lt_const
      (div_pos hξ (by norm_num : (0 : ℝ) < 4)))
    obtain ⟨n2, hn2⟩ := exists_n2_pair_bounds hL ha0 hLa_D r η (ell1Min a D.t D.θ (ε + η))
      hρ_gt hρ_lt hc_init_pos hξ
    let n := max n_deg n2
    obtain ⟨hN0_pos, hn_len, hn_a, hn_sum, htsum⟩ := hn2 n (le_max_right _ _)
    let K_init := Nat.ceil (ρ_init ^ n)
    have hK_init1 : 1 ≤ K_init := Nat.ceil_pos.2 (pow_pos (by positivity) n)
    have hK_init_ge : ρ_init ^ n ≤ (K_init : ℝ) := Nat.le_ceil _
    have hK_init_le : (K_init : ℝ) ≤ 2 * ρ_init ^ n := by
      have h1 : (1 : ℝ) ≤ ρ_init ^ n := one_le_pow₀ hρ_gt.le
      linarith [Nat.ceil_lt_add_one (pow_nonneg (by positivity : 0 ≤ ρ_init) n)]
    let N0 := Nat.floor (c_init * ((((L * L : ℕ) : ℝ) * a) / ρ_init) ^ n)
    let Npre := c_pre * ((L * L : ℕ) * a) ^ n
    have hnet := exists_net_Icc (by linarith : -B_init ≤ B_init)
      (mul_pos (pow_pos ha0 n) hdiam_pos)
    let Y_n := hnet.choose
    have hYn_spec := hnet.choose_spec
    let DegBound : Set (SampleSpace L) :=
      {ω | ∀ y' ∈ Y_n, degCount H a (2 * diam) ω n y' ≤ K_init}
    have hDeg_meas : MeasurableSet DegBound := by
      rw [show DegBound = ⋂ y' ∈ Y_n,
          {ω | (degCount H a (2 * diam) ω n y' : ℝ) ≤ (K_init : ℝ)} by
        ext ω; simp only [DegBound, mem_iInter, mem_ofPred_eq, Nat.cast_le]]
      exact MeasurableSet.biInter (Finset.countable_toSet Y_n) fun y' _ ↦
        measurableSet_le (measurable_degCount H a (2 * diam) n y') measurable_const
    have hDeg_pref : ∀ {m : ℕ} (hnm : n ≤ m) {ω₁ ω₂ : SampleSpace L},
        (∀ u : List (Fin L), u.length < m → ω₁ u = ω₂ u) → (ω₁ ∈ DegBound ↔ ω₂ ∈ DegBound) :=
      fun hnm ω₁ ω₂ heq ↦ forall₂_congr fun y' _ ↦ by
        have heq_cnt : degCount H a (2 * diam) ω₁ n y' = degCount H a (2 * diam) ω₂ n y' := by
          rw [degCount_def, degCount_def]; congr 2; ext w
          simp only [tWord_eq_of_strictPrefixes H (List.ofFn w) fun u _ hu ↦
            heq u (lt_of_lt_of_le (by simpa using hu) hnm)]
        rw [heq_cnt]
    have hDeg_compl_le : H.probMeasure.real DegBoundᶜ ≤ ξ / 4 := by
      have hunion : DegBoundᶜ = ⋃ y' ∈ Y_n,
          {ω | (K_init : ℝ) < (degCount H a (2 * diam) ω n y' : ℝ)} := by
        ext ω; simp only [DegBound, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_forall, not_le,
          Nat.cast_lt]
      rw [hunion]
      have hmarkov : ∀ y' ∈ Y_n, H.probMeasure.real
          {ω | (K_init : ℝ) < (degCount H a (2 * diam) ω n y' : ℝ)} ≤
          C_p / (K_init : ℝ) ^ p_init := fun y' _ ↦ by
        let S := {ω | (K_init : ℝ) < (degCount H a (2 * diam) ω n y' : ℝ)}
        have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
          (measurable_degCount H a (2 * diam) n y')
        have hKp_pos : 0 < (K_init : ℝ) ^ p_init := pow_pos (by exact_mod_cast hK_init1) _
        have hpt : ∀ ω, S.indicator (fun _ ↦ (K_init : ℝ) ^ p_init) ω ≤
            (degCount H a (2 * diam) ω n y' : ℝ) ^ p_init := fun ω ↦ by
          by_cases hω : ω ∈ S
          · rw [Set.indicator_of_mem hω]
            exact pow_le_pow_left₀ (Nat.cast_nonneg K_init) (le_of_lt hω) p_init
          · rw [Set.indicator_of_notMem hω]; exact pow_nonneg (Nat.cast_nonneg _) _
        have hint_lhs : Integrable (S.indicator fun _ ↦ (K_init : ℝ) ^ p_init) H.probMeasure :=
          (integrable_const _).indicator hS_meas
        have hint_rhs : Integrable (fun ω ↦ (degCount H a (2 * diam) ω n y' : ℝ) ^ p_init)
            H.probMeasure := integrable_of_nonneg_le
          ((measurable_degCount H a (2 * diam) n y').pow_const p_init)
          (fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _) (B := ((L : ℝ) ^ n) ^ p_init)
          fun ω ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast degCount_le_pow H a (2 * diam) ω n y') p_init
        have hle := (integral_mono hint_lhs hint_rhs hpt).trans (hC_p n y')
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul] at hle
        exact (le_div_iff₀ hKp_pos).2 hle
      have hsum := (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hmarkov)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hYn_card : (Y_n.card : ℝ) ≤ C_Y * (1 / a) ^ n := by
        have h1 : (1 : ℝ) ≤ (1 / a) ^ n := one_le_pow₀ ((one_le_div ha0).2 ha1.le)
        calc (Y_n.card : ℝ) ≤ (B_init - -B_init) / (a ^ n * diam) + 1 := hYn_spec.2.1
          _ = (2 * B_init / diam) * (1 / a) ^ n + 1 := by
              rw [one_div, inv_pow, sub_neg_eq_add, div_mul_eq_div_div, div_eq_mul_inv]; ring
          _ ≤ (2 * B_init / diam) * (1 / a) ^ n + 1 * (1 / a) ^ n := by linarith
          _ = C_Y * (1 / a) ^ n := by dsimp [C_Y]; ring
      have hK_pow_ge : (ρ_init ^ p_init) ^ n ≤ (K_init : ℝ) ^ p_init := by
        rw [← pow_mul, mul_comm p_init n, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hK_init_ge p_init
      calc H.probMeasure.real (⋃ y' ∈ Y_n, _)
          ≤ (Y_n.card : ℝ) * (C_p / (K_init : ℝ) ^ p_init) := hsum
        _ ≤ (C_Y * (1 / a) ^ n) * (C_p / (ρ_init ^ p_init) ^ n) := by gcongr
        _ = C_Y * C_p * δ_deg ^ n := by dsimp [δ_deg]; rw [div_pow]; ring
        _ ≤ ξ / 4 := (hn_deg n (le_max_left _ _)).le
    let GoodInit1 := DegBound ∩ goodPreSampleSet H n
    let Init_n := GoodInit1 ×ˢ GoodInit1
    have hInit1_meas : MeasurableSet GoodInit1 :=
      hDeg_meas.inter (measurableSet_goodPreSampleSet H n)
    have hInit_meas : MeasurableSet Init_n := hInit1_meas.prod hInit1_meas
    have hInit_pref : ∀ {m : ℕ} (hnm : n ≤ m) {p₁ p₂ : SampleSpace L × SampleSpace L},
        (∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u) →
        (∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) → (p₁ ∈ Init_n ↔ p₂ ∈ Init_n) :=
      fun hnm p₁ p₂ h1 h2 ↦ by
        have hgp1 : p₁.1 ∈ goodPreSampleSet H n ↔ p₂.1 ∈ goodPreSampleSet H n :=
          forall₃_congr fun u hu i ↦ by rw [h1 u (lt_of_lt_of_le hu hnm)]
        have hgp2 : p₁.2 ∈ goodPreSampleSet H n ↔ p₂.2 ∈ goodPreSampleSet H n :=
          forall₃_congr fun u hu i ↦ by rw [h2 u (lt_of_lt_of_le hu hnm)]
        simp only [Init_n, mem_prod]
        exact and_congr (and_congr (hDeg_pref hnm h1) hgp1) (and_congr (hDeg_pref hnm h2) hgp2)
    have hGoodInit1_real : 1 - ξ / 4 ≤ H.probMeasure.real GoodInit1 := by
      have hgp_one : H.probMeasure (goodPreSampleSet H n) = 1 :=
        le_antisymm prob_le_one (H.probMeasure_goodSampleSet_eq_one.symm.trans_le
          (measure_mono (goodSampleSet_subset_goodPreSampleSet H n)))
      have hcompl0 : H.probMeasure (goodPreSampleSet H n)ᶜ = 0 := by
        rw [measure_compl (measurableSet_goodPreSampleSet H n) (measure_ne_top _ _),
          measure_univ, hgp_one, tsub_self]
      have heq_m := measureReal_inter_eq_of_compl_eq_zero H.probMeasure DegBound
        (goodPreSampleSet H n) hcompl0
      have hc := measureReal_add_measureReal_compl (μ := H.probMeasure) hDeg_meas
      have huniv : H.probMeasure.real Set.univ = 1 := by simp
      dsimp only [GoodInit1]; linarith
    have hInit_real : 1 - ξ / 2 ≤ (H.probMeasure.prod H.probMeasure).real Init_n := by
      have hξ_le1 : ξ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h1_nn : 0 ≤ 1 - ξ / 4 := by linarith
      have hsq : 1 - ξ / 2 ≤ (1 - ξ / 4) * (1 - ξ / 4) := by
        have hpos : 0 ≤ (ξ / 4) ^ 2 := sq_nonneg _
        linarith [show (1 - ξ / 4) * (1 - ξ / 4) = 1 - ξ / 2 + (ξ / 4) ^ 2 by ring]
      rw [show (H.probMeasure.prod H.probMeasure).real Init_n =
          H.probMeasure.real GoodInit1 * H.probMeasure.real GoodInit1 by
        simp [Init_n, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]]
      exact hsq.trans (mul_le_mul hGoodInit1_real hGoodInit1_real h1_nn (by linarith))
    have hDeg_matching : ∀ p ∈ Init_n, ∀ x ∈ T₀,
        Npre < (landingPairBranchCount H a p n x W : ℝ) →
        HasDisjointPairMatching H a p n x W N0 := fun p ⟨⟨hD1, hp1⟩, ⟨hD2, hp2⟩⟩ x hx hcnt ↦ by
      let E := landingPairBranchSet H a p n x W
      have hE_Ioo : ∀ e ∈ E, pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x ∈ W :=
        fun e he ↦ mem_landingPairBranchSet.1 he
      have hx_bdd : |x| ≤ B_D := by
        have hIoo := preTypeSpace_subset_Ioo_tilde hDL ha0 ha1 D.t hθD hx
        exact abs_le.2 ⟨by linarith [hIoo.1, neg_abs_le α0, le_max_left |α0| |β0|],
          by linarith [hIoo.2, le_abs_self β0, le_max_right |α0| |β0|]⟩
      have hleft : ∀ w₁ : Fin n → Fin L, (E.filter fun e ↦ e.1 = w₁).card ≤ K_init := fun w₁ ↦ by
        let y₁ := H.TWord p.1 (List.ofFn w₁) - x + a ^ n * α0
        have hT1 : |H.TWord p.1 (List.ofFn w₁)| ≤ B_H :=
          abs_TWord_le_of_mem_goodPreSampleSet H hB_H hp1 (by simp)
        have hy₁ : y₁ ∈ Icc (-B_init) B_init := by
          have ha_le1 : a ^ n ≤ 1 := pow_le_one₀ ha0.le ha1.le
          have ha_nn : 0 ≤ a ^ n := pow_nonneg ha0.le n
          have h1 : |a ^ n * α0| ≤ |α0| := by
            rw [abs_mul, abs_of_nonneg ha_nn]
            exact mul_le_of_le_one_left (abs_nonneg _) ha_le1
          have hy₁_abs : |y₁| ≤ B_init := by
            have hβ0_nn : 0 ≤ |β0| := abs_nonneg β0
            dsimp [y₁, B_init]
            linarith [abs_add_le (H.TWord p.1 (List.ofFn w₁) - x) (a ^ n * α0),
              abs_sub (H.TWord p.1 (List.ofFn w₁)) x, hT1, hx_bdd, h1, hβ0_nn]
          exact abs_le.1 hy₁_abs
        obtain ⟨y', hy'Y, hy'1, hy'2⟩ := hYn_spec.2.2 y₁ hy₁
        have hsub_deg : (E.filter fun e ↦ e.1 = w₁).card ≤ degCount H a (2 * diam) p.2 n y' := by
          rw [degCount_def]
          refine Finset.card_le_card_of_injOn Prod.snd (fun e he ↦ ?_) fun e₁ he₁ e₂ he₂ heq ↦ ?_
          · obtain ⟨heE, he1⟩ := Finset.mem_filter.1 he; subst he1
            have hmem := preTypeSpace_subset_Ioo_tilde hDL ha0 ha1 D.t hθD
              (hW_sub_T₀ (hE_Ioo e heE))
            rw [pairIterInvMap_def, pairTWord_def, List.length_ofFn, mem_Ioo,
              lt_div_iff₀ (pow_pos ha0 n), div_lt_iff₀ (pow_pos ha0 n)] at hmem
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
            dsimp only [diam, α0, β0] at *
            exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          · exact Prod.ext ((Finset.mem_filter.1 he₁).2.trans (Finset.mem_filter.1 he₂).2.symm) heq
        exact hsub_deg.trans (hD2 y' hy'Y)
      have hright : ∀ w₂ : Fin n → Fin L, (E.filter fun e ↦ e.2 = w₂).card ≤ K_init := fun w₂ ↦ by
        let y₂ := H.TWord p.2 (List.ofFn w₂) + x - a ^ n * β0
        have hT2 : |H.TWord p.2 (List.ofFn w₂)| ≤ B_H :=
          abs_TWord_le_of_mem_goodPreSampleSet H hB_H hp2 (by simp)
        have hy₂ : y₂ ∈ Icc (-B_init) B_init := by
          have ha_le1 : a ^ n ≤ 1 := pow_le_one₀ ha0.le ha1.le
          have ha_nn : 0 ≤ a ^ n := pow_nonneg ha0.le n
          have h2 : |a ^ n * β0| ≤ |β0| := by
            rw [abs_mul, abs_of_nonneg ha_nn]
            exact mul_le_of_le_one_left (abs_nonneg _) ha_le1
          have hy₂_abs : |y₂| ≤ B_init := by
            have hα0_nn : 0 ≤ |α0| := abs_nonneg α0
            dsimp [y₂, B_init]
            linarith [abs_sub (H.TWord p.2 (List.ofFn w₂) + x) (a ^ n * β0),
              abs_add_le (H.TWord p.2 (List.ofFn w₂)) x, hT2, hx_bdd, h2, hα0_nn]
          exact abs_le.1 hy₂_abs
        obtain ⟨y', hy'Y, hy'1, hy'2⟩ := hYn_spec.2.2 y₂ hy₂
        have hsub_deg : (E.filter fun e ↦ e.2 = w₂).card ≤ degCount H a (2 * diam) p.1 n y' := by
          rw [degCount_def]
          refine Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ ?_) fun e₁ he₁ e₂ he₂ heq ↦ ?_
          · obtain ⟨heE, he2⟩ := Finset.mem_filter.1 he; subst he2
            have hmem := preTypeSpace_subset_Ioo_tilde hDL ha0 ha1 D.t hθD
              (hW_sub_T₀ (hE_Ioo e heE))
            rw [pairIterInvMap_def, pairTWord_def, List.length_ofFn, mem_Ioo,
              lt_div_iff₀ (pow_pos ha0 n), div_lt_iff₀ (pow_pos ha0 n)] at hmem
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
            dsimp only [diam, α0, β0] at *
            exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          · exact Prod.ext heq ((Finset.mem_filter.1 he₁).2.trans (Finset.mem_filter.1 he₂).2.symm)
        exact hsub_deg.trans (hD1 y' hy'Y)
      obtain ⟨M, hM_sub, hM_disj, hM_card⟩ :=
        exists_greedy_bipartite_matching E hK_init1 hleft hright
      refine ⟨M, hM_sub, hM_disj, ?_⟩
      have hcard_real : (N0 : ℝ) ≤ (M.card : ℝ) := by
        have h1 : Npre < (2 * (K_init : ℝ)) * (M.card : ℝ) := by
          calc Npre < (E.card : ℝ) := hcnt
            _ ≤ (2 * (K_init : ℝ)) * (M.card : ℝ) := by exact_mod_cast hM_card
        have h2 : Npre / (2 * (K_init : ℝ)) < (M.card : ℝ) :=
          (div_lt_iff₀' (by positivity)).2 h1
        have h3 : c_init * ((((L * L : ℕ) : ℝ) * a) / ρ_init) ^ n ≤ Npre / (2 * (K_init : ℝ)) := by
          have : Npre / (2 * (2 * ρ_init ^ n)) ≤ Npre / (2 * (K_init : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          refine le_trans ?_ this
          dsimp [c_init, Npre]; rw [div_pow]
          field_simp [(by positivity : ρ_init ≠ 0)]; ring_nf; rfl
        have h4 : (N0 : ℝ) < ((M.card + 1 : ℕ) : ℝ) := by
          have : (N0 : ℝ) ≤ c_init * ((((L * L : ℕ) : ℝ) * a) / ρ_init) ^ n :=
            Nat.floor_le (by positivity)
          push_cast; linarith
        exact_mod_cast Nat.lt_succ_iff.1 (Nat.cast_lt (α := ℝ).1 h4)
      exact_mod_cast hcard_real
    let pairGridPred (l : Fin (gridCount a D.t D.θ ε η n))
        (p : SampleSpace L × SampleSpace L) : Prop :=
      ∀ x ∈ gridInterval a D.t D.θ ε η n l, HasDisjointPairMatching H a p n x W N0
    have hgrid_meas : ∀ l, MeasurableSet {p | pairGridPred l p} := fun l ↦
      measurableSet_forall_Icc_disjointPairMatching H hDL ha0 ha1 D.t hθD hεη0 n
        (gridLeft a D.t D.θ ε η n l) (gridRight a D.t D.θ ε η n l) N0
    let Ωp (l : Fin (gridCount a D.t D.θ ε η n)) : Set (SampleSpace L × SampleSpace L) :=
      {p ∈ Init_n | pairGridPred l p ∧ ∀ l' < l, ¬ pairGridPred l' p}
    have hΩp_meas : ∀ l, MeasurableSet (Ωp l) := fun l ↦ by
      rw [show Ωp l = Init_n ∩ ({p | pairGridPred l p} ∩
          ⋂ l', ⋂ _ : l' < l, {p | pairGridPred l' p}ᶜ) by
        ext p; simp only [Ωp, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]]
      exact hInit_meas.inter ((hgrid_meas l).inter
        (MeasurableSet.iInter fun l' ↦ MeasurableSet.iInter fun _ ↦ (hgrid_meas l').compl))
    have hΩp_disj : Pairwise (fun l₁ l₂ ↦ Disjoint (Ωp l₁) (Ωp l₂)) :=
      fun l₁ l₂ hne ↦ Set.disjoint_left.2 fun p h1 h2 ↦ by
        rcases lt_or_gt_of_ne hne with h | h
        · exact h2.2.2 l₁ h h1.2.1
        · exact h1.2.2 l₂ h h2.2.1
    have hΩp_union : (⋃ l, Ωp l) = Init_n := by
      refine Subset.antisymm (iUnion_subset fun _ _ h ↦ h.1) fun p hp ↦ ?_
      obtain ⟨u, v, huv, hlen, hsub, hcnt⟩ :=
        pair_lemma_34_interval H hL ha0 ha1 hr hε0 hη0 hεη_geom hp.1.2 hp.2.2
      obtain ⟨l₀, hl₀⟩ :=
        exists_gridInterval_subset_Icc hDL ha0 ha1 D.t hθD hεη0 hεη_geom n huv hlen hsub
      have hex : ∃ idx : ℕ, ∃ hidx : idx < gridCount a D.t D.θ ε η n,
          pairGridPred ⟨idx, hidx⟩ p :=
        ⟨l₀.1, l₀.2, fun x hx ↦ hDeg_matching p hp x (hsub (hl₀ hx)) (hcnt x (hl₀ hx))⟩
      let l := Nat.find hex; have hl_spec := Nat.find_spec hex
      exact mem_iUnion.2 ⟨⟨l, hl_spec.1⟩, hp, hl_spec.2,
        fun l' hl' hpred ↦ Nat.find_min hex hl' ⟨l'.2, hpred⟩⟩
    let E (l : Fin (gridCount a D.t D.θ ε η n)) (M : ℕ) : Set (SampleSpace L × SampleSpace L) :=
      {p | ∀ x ∈ gridInterval a D.t D.θ ε η n l,
        HasDisjointPairMatching H a p (n + M * r) x Tε (2 ^ M * N0)}
    have hstep_l : ∀ l : Fin (gridCount a D.t D.θ ε η n),
        (1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j) * (H.probMeasure.prod H.probMeasure).real (Ωp l) ≤
          (H.probMeasure.prod H.probMeasure).real (Ωp l ∩ ⋂ M : ℕ, E l M) := fun l ↦
      pair_grid_survival_bound hL H ha0 ha1 hr hε0 hη0 hεη_geom hN0_pos hn_len hn_a hn_sum
        hcramer_step (hΩp_meas l) (fun {m} hnm {p₁ p₂} h1 h2 ↦ by
          have hgp : ∀ l', pairGridPred l' p₁ ↔ pairGridPred l' p₂ := fun l' ↦
            forall₂_congr fun x _ ↦
              hasDisjointPairMatching_prefix_invariant H a hnm h1 h2 x W N0
          exact and_congr (hInit_pref hnm h1 h2)
            (and_congr (hgp l) (forall₂_congr fun l' _ ↦ not_congr (hgp l'))))
        l fun _ hp ↦ hp.2.1
    let G_l (l : Fin (gridCount a D.t D.θ ε η n)) : Set (SampleSpace L × SampleSpace L) :=
      (Ωp l ∩ ⋂ M : ℕ, E l M) ∩ (H.goodSampleSet ×ˢ H.goodSampleSet)
    have hGl_meas : ∀ l, MeasurableSet (G_l l) := fun l ↦
      ((hΩp_meas l).inter (MeasurableSet.iInter fun M ↦
        measurableSet_forall_Icc_disjointPairMatching H hDL ha0 ha1 D.t hθD hε0 (n + M * r)
          (gridLeft a D.t D.θ ε η n l) (gridRight a D.t D.θ ε η n l) (2 ^ M * N0))).inter
        ((measurableSet_goodSampleSet H).prod (measurableSet_goodSampleSet H))
    have hGl_disj : Pairwise (fun l₁ l₂ ↦ Disjoint (G_l l₁) (G_l l₂)) := fun l₁ l₂ hne ↦
      (hΩp_disj hne).mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left)
    let G : Set (SampleSpace L × SampleSpace L) := ⋃ l, G_l l
    have hG_meas : MeasurableSet G := MeasurableSet.iUnion hGl_meas
    have hG_sub : G ⊆ {p | (interior (H.attractor p.2 - H.attractor p.1)).Nonempty} := by
      rintro p ⟨_, ⟨l, rfl⟩, ⟨_, hE⟩, ⟨hp1, hp2⟩⟩
      let u := gridLeft a D.t D.θ ε η n l; let v := gridRight a D.t D.θ ε η n l
      have huv := gridLeft_lt_gridRight hDL ha0 ha1 D.t hθD hεη0 hεη_geom n l
      have hsub_diff : Icc u v ⊆ H.attractor p.1 - H.attractor p.2 := fun y hy ↦ by
        refine mem_attractor_sub_of_pairIterInvMap_seq H hL ha0 ha1 hr hp1 hp2
          (S := Tε) (B_S := max |α0| |β0|) (fun z hz ↦ by
            have hIoo := preTypeSpace_subset_Ioo_tilde hDL ha0 ha1 D.t hθD (hTε_sub_T₀ hz)
            exact abs_le.2 ⟨by linarith [hIoo.1, neg_abs_le α0, le_max_left |α0| |β0|],
              by linarith [hIoo.2, le_abs_self β0, le_max_right |α0| |β0|]⟩) fun M ↦ ?_
        obtain ⟨S, hS_sub, _, hS_card⟩ := (mem_iInter.1 hE M) y hy
        have hpos : 0 < S.card := lt_of_lt_of_le (mul_pos (pow_pos zero_lt_two M) hN0_pos) hS_card
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
        exact ⟨n + M * r, le_trans (Nat.le_mul_of_pos_right M hr1) (Nat.le_add_left _ n),
          w.1, w.2, mem_landingPairBranchSet.1 (hS_sub hw)⟩
      have hsub_neg : Ioo (-v) (-u) ⊆ H.attractor p.2 - H.attractor p.1 := fun y hy ↦ by
        have hny : -y ∈ Icc u v := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        obtain ⟨c1, hc1, c2, hc2, hce⟩ := hsub_diff hny
        exact ⟨c2, hc2, c1, hc1, by linarith⟩
      exact (nonempty_Ioo.2 (by linarith)).mono (isOpen_Ioo.subset_interior_iff.2 hsub_neg)
    have hGl_real : ∀ l, (H.probMeasure.prod H.probMeasure).real (G_l l) =
        (H.probMeasure.prod H.probMeasure).real (Ωp l ∩ ⋂ M : ℕ, E l M) := fun l ↦ by
      have hgc : (H.probMeasure.prod H.probMeasure) (H.goodSampleSet ×ˢ H.goodSampleSet)ᶜ = 0 := by
        rw [measure_compl ((measurableSet_goodSampleSet H).prod (measurableSet_goodSampleSet H))
          (measure_ne_top _ _), measure_univ, hprob_good, tsub_self]
      exact measureReal_inter_eq_of_compl_eq_zero _ _ _ hgc
    have hΩp_sum : ∑ l, (H.probMeasure.prod H.probMeasure).real (Ωp l) =
        (H.probMeasure.prod H.probMeasure).real Init_n := by
      rw [← measureReal_iUnion_fintype (f := Ωp) hΩp_disj hΩp_meas, hΩp_union]
    have hG_ge : 1 - ξ ≤ (H.probMeasure.prod H.probMeasure).real G := by
      have hξ_le1 : ξ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h1_2s_nn : 0 ≤ 1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j := by linarith
      have hsq : 1 - ξ ≤ (1 - ξ / 2) * (1 - ξ / 2) := by
        have hpos : 0 ≤ (ξ / 2) ^ 2 := sq_nonneg _
        linarith [show (1 - ξ / 2) * (1 - ξ / 2) = 1 - ξ + (ξ / 2) ^ 2 by ring]
      calc 1 - ξ ≤ (1 - ξ / 2) * (1 - ξ / 2) := hsq
        _ ≤ (1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j) *
            (H.probMeasure.prod H.probMeasure).real Init_n :=
            mul_le_mul (by linarith) hInit_real (by linarith) h1_2s_nn
        _ = ∑ l, (1 - 2 * ∑' j : ℕ, pairASeq L n r N0 j) *
            (H.probMeasure.prod H.probMeasure).real (Ωp l) := by
            rw [← Finset.mul_sum, hΩp_sum]
        _ ≤ ∑ l, (H.probMeasure.prod H.probMeasure).real (G_l l) :=
            Finset.sum_le_sum fun l _ ↦ (hstep_l l).trans_eq (hGl_real l).symm
        _ = (H.probMeasure.prod H.probMeasure).real G :=
            (measureReal_iUnion_fintype (f := G_l) hGl_disj hGl_meas).symm
    have hcompl_le : (H.probMeasure.prod H.probMeasure).real Gᶜ ≤ ξ := by
      have := measureReal_add_measureReal_compl (μ := H.probMeasure.prod H.probMeasure) hG_meas
      have huniv : (H.probMeasure.prod H.probMeasure).real Set.univ = 1 := by simp
      linarith
    calc (H.probMeasure.prod H.probMeasure)
          {p | ¬ (interior (H.attractor p.2 - H.attractor p.1)).Nonempty}
        ≤ (H.probMeasure.prod H.probMeasure) Gᶜ := measure_mono fun p hp hG ↦ hp (hG_sub hG)
      _ = ENNReal.ofReal ((H.probMeasure.prod H.probMeasure).real Gᶜ) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ξ := ENNReal.ofReal_le_ofReal hcompl_le
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  exact le_bot_iff.1 (ge_of_tendsto hlim (Eventually.of_forall hbad_le))

end SubcriticalDifferenceProof

end Papers.arxiv_2305_00246
