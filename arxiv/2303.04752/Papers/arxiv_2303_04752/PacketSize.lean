module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2303_04752.AdamInPacket
public import Papers.arxiv_2303_04752.DegreeDeviations
public import Papers.arxiv_2303_04752.StochasticDomination

/-!
# Size of the `ε`-Packet and Main Result (Proposition 3 and Theorem 1)

Formalization of Section 3.2 (`\label{sec:size}`, lines 596–675) and Section 1
(`Theorem 1`, `\label{theo:main_result}`, lines 203–206) of
`adam_BA.tex`:

- `prop_size_packet` (**Proposition 3**, `\label{prop:size_packet}`): for every `η ∈ (0, 1/8)` and
  all sufficiently small `ε > 0`,
  `baMeasure.real {ω | ∀ n ≥ 1, |(baTheoremPacket ε (baTree ω n))| ≤ ε^(-1 - η)} ≥ 1 - ε^(1 - η)`.
- `theo_main_result_baTheoremPacket` and `theo_main_result` (**Theorem 1**,
  `\label{theo:main_result}`): graph-isomorphism-invariant packet construction
  (`baTheoremPacket_map`) satisfying simultaneously
  `|(baTheoremPacket ε (baTree ω n))| ≤ ε^(-1 - η)` and `⟨0, _⟩ ∈ baTheoremPacket ε (baTree ω n)`
  for all `n ≥ 1` with probability at least `1 - ε^(1 - η)` for all sufficiently small `ε > 0`.
- `baTree_three_packet_witness`: intended-domain non-vacuity witness on the 3-vertex preferential
  attachment tree `baTree (fun _ ↦ 1) 3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology Function

/-! ### 1. Telescoping sum estimates for index weights -/

section TelescopingSums

private lemma sum_Icc_one_rpow_neg_half_le (I : ℕ) :
    (∑ i ∈ Finset.Icc 1 I, (1 : ℝ) / Real.sqrt i) ≤ 2 * Real.sqrt I := by
  induction I with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hico : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hm_nn : (0 : ℝ) ≤ Real.sqrt m := Real.sqrt_nonneg _
      have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.succ_pos m))
      have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt m := by
        have hdiff :
            (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m) = 1 := by
          calc (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m)
            _ = Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt m ^ 2 := by ring
            _ = ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by
                rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
            _ = 1 := by push_cast; ring
        have hsum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m ≤
            2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have hle : Real.sqrt m ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.2 (Nat.le_succ m))
          linarith
        rw [div_le_iff₀ hm1_pos]
        nlinarith
      linarith

private lemma rpow_neg_three_quarters_le_four_sub (b : ℕ) (hb : 2 ≤ b) :
    (b : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      4 * ((b : ℝ) ^ ((1 : ℝ) / 4) - ((b - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have hb1_nn : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  set y : ℝ := (b : ℝ) ^ ((1 : ℝ) / 4)
  set x : ℝ := ((b - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hb_pos _
  have hx_nn : 0 ≤ x := Real.rpow_nonneg hb1_nn _
  have hxy : x ≤ y := Real.rpow_le_rpow hb1_nn (Nat.cast_le.2 (Nat.sub_le b 1)) (by positivity)
  have hy4 : y ^ 4 = (b : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_natCast ((b : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hb_pos.le]
    norm_num
  have hx4 : x ^ 4 = ((b - 1 : ℕ) : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast (((b - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hb1_nn]
    norm_num
  have hdiff_one : y ^ 4 - x ^ 4 = 1 := by
    rw [hy4, hx4, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hpoly : y ^ 4 - x ^ 4 = (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := by ring
  have hcub : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 ≤ 4 * y ^ 3 := by
    have h1 : x ≤ y := hxy
    have h2 : x ^ 2 ≤ y ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hx_nn, abs_of_pos hy_pos])
    have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx_nn hxy 3
    nlinarith [sq_nonneg y]
  have hsub_nn : 0 ≤ y - x := sub_nonneg.2 hxy
  have h1 : 1 ≤ 4 * (y - x) * y ^ 3 := by
    calc (1 : ℝ) = (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := by rw [← hpoly, hdiff_one]
      _ ≤ (y - x) * (4 * y ^ 3) := mul_le_mul_of_nonneg_left hcub hsub_nn
      _ = 4 * (y - x) * y ^ 3 := by ring
  have hy3_eq : y ^ 3 = (b : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp [y]
    rw [← Real.rpow_natCast ((b : ℝ) ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hb_pos.le]
    norm_num
  rw [Real.rpow_neg hb_pos.le, ← hy3_eq, inv_le_iff_one_le_mul₀ (pow_pos hy_pos 3)]
  linarith

private lemma sum_Icc_rpow_neg_three_quarters_le (K M : ℕ) (hK : 2 ≤ K) :
    (∑ b ∈ Finset.Icc K M, (b : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
  by_cases hKM : M < K
  · have hemp : Finset.Icc K M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hKM
    have htel : ∀ r : ℕ,
        (∑ b ∈ Finset.Icc K (K + r), (b : ℝ) ^ (-(3 / 4 : ℝ))) ≤
          4 * ((K + r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      intro r
      induction r with
      | zero =>
        rw [add_zero, Finset.Icc_self, Finset.sum_singleton]
        have h1 := rpow_neg_three_quarters_le_four_sub K hK
        have hnn : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith
      | succ r ihr =>
        have hico : Finset.Icc K (K + (r + 1)) = insert (K + (r + 1)) (Finset.Icc K (K + r)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp)]
        have hst := rpow_neg_three_quarters_le_four_sub (K + (r + 1)) (by omega)
        have hsub : K + (r + 1) - 1 = K + r := by omega
        rw [hsub] at hst
        linarith
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hKM
    exact htel r

end TelescopingSums

/-! ### 2. Measurability and conditional expectation of packet edge indicators -/

section SequentialIndicators

private lemma stronglyMeasurable_baFiltration_of_depends_on_prefix (k : ℕ) (f : BAHistory → ℝ)
    (hdep : ∀ ω₁ ω₂ : BAHistory, (∀ j ≤ k, ω₁ j = ω₂ j) → f ω₁ = f ω₂) :
    StronglyMeasurable[baFiltration k] f := by
  let g : ((i : ↥(Finset.Iic k)) → ℕ) → ℝ := fun x ↦
    f (fun j ↦ if hj : j ≤ k then x ⟨j, Finset.mem_Iic.2 hj⟩ else 0)
  have hcomp : f = g ∘ Preorder.frestrictLe k := by
    ext ω
    simp only [Function.comp_apply, g]
    refine hdep ω _ fun j hj ↦ ?_
    simp [hj, Preorder.frestrictLe_apply]
  rw [hcomp, baFiltration_apply]
  let r : BAHistory → ((i : ↥(Finset.Iic k)) → ℕ) := Preorder.frestrictLe k
  exact ((measurable_of_countable g).comp (comap_measurable r)).stronglyMeasurable

private def packetEdgeCutoff (ε η' : ℝ) (b : ℕ) : ℕ :=
  min (b - 1) (Nat.floor (ε ^ (-1 - η') / Real.sqrt b))

private lemma packetEdgeIndic_eq_sum_indicator_of_valid {ε η' : ℝ} (hε0 : 0 < ε)
    {b : ℕ} (hb : 2 ≤ b) {ω : BAHistory} (hvalid : baHistoryValid ω) :
    packetEdgeIndic ε η' b ω =
      ∑ i ∈ Finset.Icc 1 (packetEdgeCutoff ε η' b),
        ({ω' : BAHistory | ω' (b - 1) = i}).indicator (1 : BAHistory → ℝ) ω := by
  have hb1 : 1 ≤ b - 1 := by omega
  have hrange := hvalid.2 (b - 1) hb1
  have hb_pos : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hcond_iff :
      (1 ≤ ω (b - 1) ∧ (ω (b - 1) : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η')) ↔
        ω (b - 1) ∈ Finset.Icc 1 (packetEdgeCutoff ε η' b) := by
    simp only [Finset.mem_Icc, packetEdgeCutoff, le_min_iff]
    constructor
    · intro h
      refine ⟨h.1, hrange.2, ?_⟩
      rw [Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hε0.le _) hb_pos.le), le_div_iff₀ hb_pos]
      exact h.2
    · rintro ⟨h1, _, hfl⟩
      refine ⟨h1, ?_⟩
      rw [Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hε0.le _) hb_pos.le),
        le_div_iff₀ hb_pos] at hfl
      exact hfl
  rw [packetEdgeIndic_def]
  by_cases hmem : ω (b - 1) ∈ Finset.Icc 1 (packetEdgeCutoff ε η' b)
  · have hcond : 1 ≤ ω (b - 1) ∧ (ω (b - 1) : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η') :=
      hcond_iff.2 hmem
    rw [ite_eq_left hcond,
      Finset.sum_eq_single (ω (b - 1))
        (fun i _ hne ↦ Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
        (fun hnot ↦ (hnot hmem).elim)]
    simp
  · have hnot : ¬ (1 ≤ ω (b - 1) ∧ (ω (b - 1) : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η')) :=
      fun h ↦ hmem (hcond_iff.1 h)
    rw [ite_eq_right hnot, Finset.sum_eq_zero]
    intro i hi
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq]
    intro heq
    exact hmem (heq ▸ hi)

private lemma condExp_finset_sum_ae {ι : Type*} (s : Finset ι) (f : ι → BAHistory → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) baMeasure) (m : MeasurableSpace BAHistory) :
    baMeasure[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[baMeasure]
      fun ω ↦ ∑ i ∈ s, baMeasure[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (fun _ : BAHistory ↦ (0 : ℝ)) = (0 : BAHistory → ℝ) := rfl
    rw [h0, condExp_zero]
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have hint_s : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) baMeasure := by
      have hf_s : ∀ i ∈ s, Integrable (f i) baMeasure :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      revert hf_s
      refine Finset.induction_on s (fun _ ↦ by simp) fun b t hb iht hf_bt ↦ ?_
      have hfun2 : (fun ω ↦ ∑ i ∈ insert b t, f i ω) =
          f b + fun ω ↦ ∑ i ∈ t, f i ω := by
        ext ω; exact Finset.sum_insert hb
      rw [hfun2]
      exact (hf_bt b (Finset.mem_insert_self b t)).add
        (iht fun i hi ↦ hf_bt i (Finset.mem_insert_of_mem hi))
    rw [hfun]
    filter_upwards [condExp_add (hf a (Finset.mem_insert_self a s)) hint_s m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hsum
    simp [Finset.sum_insert ha, hadd, hsum]

private lemma condExp_packetEdgeIndic_eq {ε η' : ℝ} (hε0 : 0 < ε) {j : ℕ} (hj : 1 ≤ j) :
    baMeasure[packetEdgeIndic ε η' (j + 2) | baFiltration j] =ᵐ[baMeasure]
      fun ω ↦ ∑ i ∈ Finset.Icc 1 (packetEdgeCutoff ε η' (j + 2)),
        (baDegree ω i (j + 1) : ℝ) / (2 * (j : ℝ)) := by
  have hb : 2 ≤ j + 2 := by omega
  have hsub : j + 2 - 1 = j + 1 := by omega
  have h_ae_eq :
      packetEdgeIndic ε η' (j + 2) =ᵐ[baMeasure]
        fun ω ↦ ∑ i ∈ Finset.Icc 1 (packetEdgeCutoff ε η' (j + 2)),
          ({ω' : BAHistory | ω' (j + 1) = i}).indicator (1 : BAHistory → ℝ) ω := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have h := packetEdgeIndic_eq_sum_indicator_of_valid (η' := η') hε0 hb hvalid
    rwa [hsub] at h
  have hint_term : ∀ i ∈ Finset.Icc 1 (packetEdgeCutoff ε η' (j + 2)),
      Integrable (({ω' : BAHistory | ω' (j + 1) = i}).indicator (1 : BAHistory → ℝ)) baMeasure := by
    intro i _
    have hs_meas : MeasurableSet {ω' : BAHistory | ω' (j + 1) = i} := by
      change MeasurableSet ((fun ω' : BAHistory ↦ ω' (j + 1)) ⁻¹' ({i} : Set ℕ))
      exact measurable_pi_apply (j + 1) (measurableSet_singleton i)
    exact (integrable_const (1 : ℝ)).indicator hs_meas
  have hsum_ce := condExp_finset_sum_ae (Finset.Icc 1 (packetEdgeCutoff ε η' (j + 2)))
    (fun i ↦ ({ω' : BAHistory | ω' (j + 1) = i}).indicator (1 : BAHistory → ℝ))
    hint_term (baFiltration j)
  refine (condExp_congr_ae h_ae_eq).trans (hsum_ce.trans ?_)
  have hterm_ae :
      ∀ i ∈ Finset.Icc 1 (packetEdgeCutoff ε η' (j + 2)),
        baMeasure[({ω' : BAHistory | ω' (j + 1) = i}).indicator (1 : BAHistory → ℝ) |
          baFiltration j] =ᵐ[baMeasure]
          fun ω ↦ (baDegree ω i (j + 1) : ℝ) / (2 * (j : ℝ)) := by
    intro i hi
    have hi_mem := Finset.mem_Icc.1 hi
    have hi_le : i ≤ j + 1 := by
      have hcut : packetEdgeCutoff ε η' (j + 2) ≤ j + 1 := by
        dsimp [packetEdgeCutoff]
        exact (min_le_left _ _).trans (by omega)
      exact hi_mem.2.trans hcut
    have hce := condExp_indicator_eval_eq (n := j + 1) (i := i) (by omega) hi_mem.1 hi_le
    simpa using hce
  have hall : ∀ᵐ ω ∂baMeasure,
      ∀ i ∈ Finset.Icc 1 (packetEdgeCutoff ε η' (j + 2)),
        baMeasure[({ω' : BAHistory | ω' (j + 1) = i}).indicator (1 : BAHistory → ℝ) |
          baFiltration j] ω =
          (baDegree ω i (j + 1) : ℝ) / (2 * (j : ℝ)) :=
    (ae_ball_iff (Finset.countable_toSet _)).2 hterm_ae
  filter_upwards [hall] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ hω i hi

private lemma condExp_packetEdgeIndic_le_of_good {ε η₁ : ℝ} (hε0 : 0 < ε)
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 128) {j : ℕ} (hj : 1 ≤ j) :
    let η' : ℝ := (15 * η₁ / 2) / (1 - 3 * η₁)
    let γ : ℝ := 1 / 2 + η' / 2 + 3 * η₁ + 3 * η₁ * η' / 2
    ∀ᵐ ω ∂baMeasure,
      (∀ i ∈ Finset.Icc 1 (j + 1), ∀ r ∈ Finset.Icc i (j + 1),
        baRenormDegree ω i r < ((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i) →
      baMeasure[packetEdgeIndic ε η' (j + 2) | baFiltration j] ω ≤
        12 * ε ^ (-γ) * ((j + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
  intro η' γ
  have hβ_pos : 0 < 1 - 3 * η₁ := by linarith
  have hη'0 : 0 < η' := by dsimp [η']; positivity
  filter_upwards [condExp_packetEdgeIndic_eq (η' := η') hε0 hj] with ω hce hgood
  rw [hce]
  have hb_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hb_ge1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  have hsqrt_b_ge1 : (1 : ℝ) ≤ Real.sqrt ((j + 2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_ge1
  have halpha_le : baAlpha (j + 1) ≤ 2 * Real.sqrt ((j + 2 : ℕ) : ℝ) := by
    calc baAlpha (j + 1)
      _ ≤ 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := baAlpha_le_two_sqrt (by omega)
      _ ≤ 2 * Real.sqrt ((j + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.2 (Nat.le_succ _)))
            (by norm_num)
  have hpi_le : Real.sqrt Real.pi ≤ 2 := by
    have h1 : Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_le_four
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h2j_ge : (2 / 3 : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.2 hj
    push_cast
    linarith
  have hpref_le :
      baAlpha (j + 1) * Real.sqrt Real.pi / (2 * (j : ℝ)) ≤
        6 / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
    have hnum_le : baAlpha (j + 1) * Real.sqrt Real.pi ≤ 4 * Real.sqrt ((j + 2 : ℕ) : ℝ) := by
      calc baAlpha (j + 1) * Real.sqrt Real.pi
        _ ≤ (2 * Real.sqrt ((j + 2 : ℕ) : ℝ)) * 2 :=
            mul_le_mul halpha_le hpi_le (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt ((j + 2 : ℕ) : ℝ) := by ring
    calc baAlpha (j + 1) * Real.sqrt Real.pi / (2 * (j : ℝ))
      _ ≤ (4 * Real.sqrt ((j + 2 : ℕ) : ℝ)) / ((2 / 3 : ℝ) * ((j + 2 : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) h2j_ge
      _ = 6 / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
          have hsq := Real.mul_self_sqrt hb_pos.le
          have hs_ne : Real.sqrt ((j + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hb_pos).ne'
          calc (4 * Real.sqrt ((j + 2 : ℕ) : ℝ)) / ((2 / 3 : ℝ) * ((j + 2 : ℕ) : ℝ))
            _ = (4 * Real.sqrt ((j + 2 : ℕ) : ℝ)) /
                  ((2 / 3 : ℝ) * (Real.sqrt ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ))) := by
                rw [hsq]
            _ = 6 / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
                field_simp [hs_ne]
                ring
  let I : ℕ := packetEdgeCutoff ε η' (j + 2)
  have hI_le : (I : ℝ) ≤ ε ^ (-1 - η') / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
    have h1 : (I : ℝ) ≤ (Nat.floor (ε ^ (-1 - η') / Real.sqrt ((j + 2 : ℕ) : ℝ)) : ℝ) :=
      Nat.cast_le.2 (min_le_right _ _)
    exact h1.trans (Nat.floor_le (by positivity))
  have hterm_le : ∀ i ∈ Finset.Icc 1 I,
      (baDegree ω i (j + 1) : ℝ) / (2 * (j : ℝ)) ≤
        (6 / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
          ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * (1 / Real.sqrt i) := by
    intro i hi
    have hi_mem := Finset.mem_Icc.1 hi
    have hi_le_j1 : i ≤ j + 1 := by
      have hcut : I ≤ j + 1 := (min_le_left _ _).trans (by omega)
      exact hi_mem.2.trans hcut
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 hi_mem.1
    have hD := hgood i (Finset.mem_Icc.2 ⟨hi_mem.1, hi_le_j1⟩) (j + 1)
      (Finset.mem_Icc.2 ⟨hi_le_j1, le_rfl⟩)
    rw [baRenormDegree_def] at hD
    have hden : 0 < baAlpha (j + 1) * Real.sqrt Real.pi :=
      mul_pos (baAlpha_pos _) (Real.sqrt_pos.2 Real.pi_pos)
    have hdeg_le : (baDegree ω i (j + 1) : ℝ) ≤
        (((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i) * (baAlpha (j + 1) * Real.sqrt Real.pi) :=
      ((div_lt_iff₀ hden).1 hD).le
    have hi_rpow_le : (i : ℝ) ^ (3 * η₁ / 2) ≤ ε ^ (-(1 + η') * (3 * η₁ / 2)) := by
      have hi_upper : (i : ℝ) ≤ ε ^ (-1 - η') := by
        calc (i : ℝ) ≤ (I : ℝ) := Nat.cast_le.2 hi_mem.2
          _ ≤ ε ^ (-1 - η') / Real.sqrt ((j + 2 : ℕ) : ℝ) := hI_le
          _ ≤ ε ^ (-1 - η') / 1 :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hε0.le _) (by norm_num) hsqrt_b_ge1
          _ = ε ^ (-1 - η') := div_one _
      calc (i : ℝ) ^ (3 * η₁ / 2)
        _ ≤ (ε ^ (-1 - η')) ^ (3 * η₁ / 2) :=
            Real.rpow_le_rpow hi_pos.le hi_upper (by positivity)
        _ = ε ^ (-(1 + η') * (3 * η₁ / 2)) := by
            rw [← Real.rpow_mul hε0.le]
            congr 1
            ring
    have hdiv_i : ((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i ≤
        ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * (1 / Real.sqrt i) := by
      rw [Real.div_rpow hi_pos.le hε0.le, div_div, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hε0.le, ← mul_assoc]
      calc (i : ℝ) ^ (3 * η₁ / 2) * ε ^ (-(3 * η₁ / 2)) * (Real.sqrt i)⁻¹
        _ ≤ ε ^ (-(1 + η') * (3 * η₁ / 2)) * ε ^ (-(3 * η₁ / 2)) * (Real.sqrt i)⁻¹ := by
            gcongr
        _ = ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * (1 / Real.sqrt i) := by
            rw [← Real.rpow_add hε0, one_div]
            congr 2
            ring
    calc (baDegree ω i (j + 1) : ℝ) / (2 * (j : ℝ))
      _ ≤ ((((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i) *
            (baAlpha (j + 1) * Real.sqrt Real.pi)) / (2 * (j : ℝ)) :=
          div_le_div_of_nonneg_right hdeg_le (by positivity)
      _ = (baAlpha (j + 1) * Real.sqrt Real.pi / (2 * (j : ℝ))) *
            (((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i) := by ring
      _ ≤ (6 / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
            (ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * (1 / Real.sqrt i)) :=
          mul_le_mul hpref_le hdiv_i (by positivity) (by positivity)
      _ = (6 / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
            ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * (1 / Real.sqrt i) := by ring
  have hsum_sqrt :
      2 * Real.sqrt I ≤ 2 * ε ^ (-(1 + η') / 2) * ((j + 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hsqrt_I :
        Real.sqrt I ≤ Real.sqrt (ε ^ (-1 - η') / Real.sqrt ((j + 2 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt hI_le
    have hsplit :
        Real.sqrt (ε ^ (-1 - η') / Real.sqrt ((j + 2 : ℕ) : ℝ)) =
          ε ^ (-(1 + η') / 2) * ((j + 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_div (Real.rpow_nonneg hε0.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le, ← Real.rpow_mul hb_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hb_pos.le]
      congr 1
      · congr 1; ring
      · congr 1; ring
    linarith
  calc ∑ i ∈ Finset.Icc 1 I, (baDegree ω i (j + 1) : ℝ) / (2 * (j : ℝ))
    _ ≤ ∑ i ∈ Finset.Icc 1 I,
          (6 / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
            ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * (1 / Real.sqrt i) :=
        Finset.sum_le_sum hterm_le
    _ = (6 / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
          ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) *
          ∑ i ∈ Finset.Icc 1 I, (1 / Real.sqrt i) := by rw [← Finset.mul_sum]
    _ ≤ (6 / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
          ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) *
          (2 * ε ^ (-(1 + η') / 2) * ((j + 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((sum_Icc_one_rpow_neg_half_le I).trans hsum_sqrt) (by positivity)
    _ = 12 * (ε ^ (-(3 * η₁ / 2) - (1 + η') * (3 * η₁ / 2)) * ε ^ (-(1 + η') / 2)) *
          (((j + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((j + 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hb_pos.le]
        ring
    _ = 12 * ε ^ (-γ) * ((j + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hε0, ← Real.rpow_add hb_pos]
        congr 2
        · congr 1; dsimp [γ]; ring
        · ring

end SequentialIndicators

/-! ### 3. Proposition 3 (`\label{prop:size_packet}`) and Theorem 1 (`\label{theo:main_result}`) -/

section MainTheorems

/-- **Proposition 3 (`\label{prop:size_packet}`)**: for every `η ∈ (0, 1/8)` and all
sufficiently small `ε > 0`,
`baMeasure.real {ω | ∀ n ≥ 1, |(baTheoremPacket ε (baTree ω n))| ≤ ε^(-1 - η)} ≥ 1 - ε^(1 - η)`. -/
theorem prop_size_packet {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 8) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      1 - ε ^ (1 - η) ≤
        baMeasure.real
          {ω : BAHistory | ∀ n : ℕ, (hn : 1 ≤ n) →
            ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η)} := by
  obtain ⟨ε₁, hε₁, hgood_compl⟩ := measureReal_baDegreeGoodSet_compl_le hη0 hη1
  let η₁ : ℝ := η / 16
  have hη₁0 : 0 < η₁ := by dsimp [η₁]; linarith
  have hη₁1 : η₁ < 1 / 128 := by dsimp [η₁]; linarith
  let η' : ℝ := (15 * η₁ / 2) / (1 - 3 * η₁)
  have hβ_pos : 0 < 1 - 3 * η₁ := by linarith
  have hη'0 : 0 < η' := by dsimp [η']; positivity
  have hη'_lt : η' < η / 2 := by
    dsimp [η']
    rw [div_lt_iff₀ hβ_pos]
    dsimp [η₁]
    nlinarith
  let γ : ℝ := 1 / 2 + η' / 2 + 3 * η₁ + 3 * η₁ * η' / 2
  let δ : ℝ := η - (γ - 1 / 2 + η' / 2)
  have hδ0 : 0 < δ := by
    dsimp [δ, γ, η₁]
    nlinarith
  let c₀ : ℝ := 2 * Real.log 2 - 1
  have hc₀ : 0 < c₀ := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
        linarith
      have h2 : Real.exp (1 / 2) < 2 := by
        have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
        rw [hneg, Real.exp_neg] at h1
        have hinv := (inv_lt_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)).2 h1
        simpa using hinv
      have h3 := Real.log_lt_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    dsimp [c₀]
    linarith
  let N_ben : ℕ := Nat.ceil (2 / (η + 1)) + 2
  have hN_ben : (2 : ℝ) ≤ (N_ben : ℝ) * (η + 1) := by
    have h1 : 2 / (η + 1) ≤ (N_ben : ℝ) := by
      have hc : 2 / (η + 1) ≤ (Nat.ceil (2 / (η + 1)) : ℝ) := Nat.le_ceil _
      dsimp [N_ben]; push_cast; linarith
    exact (div_le_iff₀ (by linarith)).1 h1
  let C_ben : ℝ := 2 * (N_ben.factorial : ℝ) * (6 / c₀) ^ N_ben
  have hC_ben : 0 < C_ben := by dsimp [C_ben]; positivity
  let ε_bound : ℝ :=
    min (min (min 1 ε₁) (min ((1 / 576 : ℝ) ^ (1 / δ)) ((1 / 12 : ℝ) ^ (6 / (1 + 6 * η)))))
      ((1 / C_ben) ^ (1 / (1 - η)))
  refine ⟨ε_bound, by positivity, fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε < 1 :=
    lt_of_lt_of_le hε (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hε_eps1 : ε < ε₁ :=
    lt_of_lt_of_le hε (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε_delta : 96 * ε ^ δ ≤ 1 / 6 := by
    have hlt : ε < (1 / 576 : ℝ) ^ (1 / δ) :=
      lt_of_lt_of_le hε (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hpow : ε ^ δ ≤ ((1 / 576 : ℝ) ^ (1 / δ)) ^ δ :=
      Real.rpow_le_rpow hε0.le hlt.le hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at hpow
    linarith
  have hge2 : (2 : ℝ) ≤ ε ^ (-(5 / 6 : ℝ)) := by
    have hlt : ε < (1 / 12 : ℝ) ^ (6 / (1 + 6 * η)) :=
      lt_of_lt_of_le hε
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hlt12 : ε ≤ 1 / 12 := by
      have hexp_ge1 : (1 : ℝ) ≤ 6 / (1 + 6 * η) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hpow12 : (1 / 12 : ℝ) ^ (6 / (1 + 6 * η)) ≤ (1 / 12 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hexp_ge1
      rw [Real.rpow_one] at hpow12
      linarith
    have hpow56 : ε ^ (5 / 6 : ℝ) ≤ (1 / 12 : ℝ) ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow hε0.le hlt12 (by positivity)
    have h12_56 : (1 / 12 : ℝ) ^ (5 / 6 : ℝ) ≤ 1 / 2 := by
      have h6 : ((1 / 12 : ℝ) ^ (5 / 6 : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast ((1 / 12 : ℝ) ^ (5 / 6 : ℝ)) 6, ← Real.rpow_mul (by positivity)]
        norm_num
      have hnonneg : 0 ≤ (1 / 12 : ℝ) ^ (5 / 6 : ℝ) := by positivity
      by_contra hgt
      push Not at hgt
      have hstrict := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 6 ≠ 0)
      linarith
    rw [Real.rpow_neg hε0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hε0 _)]
    linarith
  have hε_small_b : 2 * ε ^ (-(5 / 6 : ℝ)) + 4 ≤ (1 / 3 : ℝ) * ε ^ (-1 - η) := by
    have hlt : ε < (1 / 12 : ℝ) ^ (6 / (1 + 6 * η)) :=
      lt_of_lt_of_le hε
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hexp_pos : 0 < (1 + 6 * η) / 6 := by positivity
    have hpow : ε ^ ((1 + 6 * η) / 6) ≤ 1 / 12 := by
      calc ε ^ ((1 + 6 * η) / 6)
        _ ≤ ((1 / 12 : ℝ) ^ (6 / (1 + 6 * η))) ^ ((1 + 6 * η) / 6) :=
            Real.rpow_le_rpow hε0.le hlt.le hexp_pos.le
        _ = 1 / 12 := by
            rw [← Real.rpow_mul (by positivity)]
            have hexp1 : (6 / (1 + 6 * η)) * ((1 + 6 * η) / 6) = 1 := by
              field_simp [(by positivity : 1 + 6 * η ≠ 0)]
            rw [hexp1, Real.rpow_one]
    have h1 : 4 * ε ^ ((1 + 6 * η) / 6) ≤ 1 / 3 := by linarith
    have hpos_m : 0 < ε ^ (-1 - η) := Real.rpow_pos_of_pos hε0 _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos_m.le
    rw [mul_assoc, ← Real.rpow_add hε0] at hmul
    have hexp_s : (1 + 6 * η) / 6 + (-1 - η) = -(5 / 6 : ℝ) := by ring
    rw [hexp_s] at hmul
    linarith
  have hε_ben : Real.exp (-((1 / 6 : ℝ) * ε ^ (-1 - η) * c₀)) ≤ (1 / 2 : ℝ) * ε ^ (1 - η) := by
    have hlt : ε < (1 / C_ben) ^ (1 / (1 - η)) := lt_of_lt_of_le hε (min_le_right _ _)
    have h1η : 0 < 1 - η := by linarith
    have hpow : ε ^ (1 - η) ≤ 1 / C_ben := by
      calc ε ^ (1 - η)
        _ ≤ ((1 / C_ben) ^ (1 / (1 - η))) ^ (1 - η) :=
            Real.rpow_le_rpow hε0.le hlt.le h1η.le
        _ = 1 / C_ben := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1η.ne', Real.rpow_one]
    have hC_bound : C_ben * ε ^ (1 - η) ≤ 1 := by
      calc C_ben * ε ^ (1 - η) ≤ C_ben * (1 / C_ben) := mul_le_mul_of_nonneg_left hpow hC_ben.le
        _ = 1 := mul_one_div_cancel hC_ben.ne'
    let u : ℝ := (1 / 6 : ℝ) * ε ^ (-1 - η) * c₀
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hexp_b : Real.exp (-u) ≤ (N_ben.factorial : ℝ) / u ^ N_ben := by
      have hsum_le := Real.sum_le_exp_of_nonneg hu_pos.le (N_ben + 1)
      have htermN : u ^ N_ben / (N_ben.factorial : ℝ) ≤ Real.exp u :=
        (Finset.single_le_sum (fun _ _ ↦ by positivity)
          (Finset.mem_range.2 (Nat.lt_succ_self N_ben))).trans hsum_le
      rw [Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos N_ben), one_mul]
      have hfac_pos : (0 : ℝ) < (N_ben.factorial : ℝ) :=
        Nat.cast_pos.2 (Nat.factorial_pos N_ben)
      have h1 := (div_le_iff₀ hfac_pos).1 htermN
      linarith [mul_comm (Real.exp u) (N_ben.factorial : ℝ)]
    have huN_ge : (c₀ / 6) ^ N_ben * ε ^ (-2 : ℝ) ≤ u ^ N_ben := by
      dsimp [u]
      have hrew : (1 / 6 : ℝ) * ε ^ (-1 - η) * c₀ = (c₀ / 6) * ε ^ (-1 - η) := by ring
      rw [hrew, mul_pow, ← Real.rpow_natCast (ε ^ (-1 - η)) N_ben, ← Real.rpow_mul hε0.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le ?_
      have hneg : (-1 - η) * (N_ben : ℝ) = -((N_ben : ℝ) * (η + 1)) := by ring
      rw [hneg]
      linarith
    have hquot_le :
        (N_ben.factorial : ℝ) / u ^ N_ben ≤ (1 / 2 : ℝ) * C_ben * ε ^ 2 := by
      have hpos_den : 0 < (c₀ / 6) ^ N_ben * ε ^ (-2 : ℝ) := by positivity
      calc (N_ben.factorial : ℝ) / u ^ N_ben
        _ ≤ (N_ben.factorial : ℝ) / ((c₀ / 6) ^ N_ben * ε ^ (-2 : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_den huN_ge
        _ = (1 / 2 : ℝ) * C_ben * ε ^ 2 := by
            dsimp [C_ben]
            rw [div_pow, Real.rpow_neg hε0.le, Real.rpow_two]
            field_simp [hc₀.ne', hε0.ne']
            rw [← mul_pow, mul_div_cancel₀ _ hc₀.ne']
    have hε2_split : ε ^ 2 = ε ^ (1 - η) * ε ^ (1 + η) := by
      have h1 : ε ^ (1 - η) * ε ^ (1 + η) = ε ^ (2 : ℝ) := by
        rw [← Real.rpow_add hε0]
        congr 1
        ring
      rw [h1, Real.rpow_two]
    have hε_mono : ε ^ (1 + η) ≤ ε ^ (1 - η) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)
    calc Real.exp (-u)
      _ ≤ (1 / 2 : ℝ) * C_ben * ε ^ 2 := hexp_b.trans hquot_le
      _ = (1 / 2 : ℝ) * ((C_ben * ε ^ (1 - η)) * ε ^ (1 + η)) := by rw [hε2_split]; ring
      _ ≤ (1 / 2 : ℝ) * (1 * ε ^ (1 - η)) := by
          have h1 : (C_ben * ε ^ (1 - η)) * ε ^ (1 + η) ≤ 1 * ε ^ (1 - η) :=
            mul_le_mul hC_bound hε_mono (Real.rpow_nonneg hε0.le _) zero_le_one
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1 / 2 : ℝ) * ε ^ (1 - η) := by ring
  let M : ℕ := Nat.floor (ε ^ (-2 - 2 * η')) + 1
  let K₀ : ℕ := Nat.floor (ε ^ (-(5 / 6 : ℝ))) + 1
  have hK₀_ge3 : 3 ≤ K₀ := by
    have hfl2 : 2 ≤ Nat.floor (ε ^ (-(5 / 6 : ℝ))) := Nat.le_floor hge2
    dsimp [K₀]; omega
  let ℋ : ℕ → MeasurableSpace BAHistory := fun j ↦ baFiltration j
  let A : ℕ → Set BAHistory := fun m ↦
    match m with
    | 0 => Set.univ
    | j + 1 =>
      {ω : BAHistory |
        ∀ i ∈ Finset.Icc 1 (j + 1), ∀ r ∈ Finset.Icc i (j + 1),
          baRenormDegree ω i r < ((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i}
  let J : ℕ → BAHistory → ℝ := fun j ω ↦
    if K₀ ≤ j + 2 then packetEdgeIndic ε η' (j + 2) ω else 0
  let p : ℕ → ℝ := fun j ↦
    if K₀ ≤ j + 2 then 12 * ε ^ (-γ) * ((j + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) else 0
  have hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1) := fun j ↦ baFiltration.mono (Nat.le_succ j)
  have hℋ_le : ∀ j, ℋ j ≤ MeasurableSpace.pi := fun j ↦ baFiltration.le j
  have hA0 : A 0 = Set.univ := rfl
  have hA_anti : ∀ j, A (j + 1) ⊆ A j := by
    intro j
    cases j with
    | zero => exact Set.subset_univ _
    | succ j =>
      intro ω hω
      simp only [A, Set.mem_ofPred_eq, Finset.mem_Icc] at hω ⊢
      exact fun i hi r hr ↦ hω i ⟨hi.1, by omega⟩ r ⟨hr.1, by omega⟩
  have hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)) := by
    intro j
    have heq :
        A (j + 1) =
          ⋂ i ∈ Finset.Icc 1 (j + 1), ⋂ r ∈ Finset.Icc i (j + 1),
            {ω : BAHistory |
              baRenormDegree ω i r < ((i : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt i} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_iInter]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun i hi ↦
      Finset.measurableSet_biInter _ fun r hr ↦ ?_
    have hi_mem := Finset.mem_Icc.1 hi
    have hr_mem := Finset.mem_Icc.1 hr
    have hm_r : StronglyMeasurable[ℋ j] (fun ω ↦ baRenormDegree ω i r) :=
      (stronglyMeasurable_baRenormDegree i r (by omega)).mono
        (baFiltration.mono (by omega : r - 1 ≤ j))
    exact measurableSet_lt hm_r.measurable measurable_const
  have hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j) := by
    intro j
    refine stronglyMeasurable_baFiltration_of_depends_on_prefix (j + 1) (J j) fun ω₁ ω₂ hagree ↦ ?_
    have h_eq : ∀ ω : BAHistory,
        J j ω =
          if K₀ ≤ j + 2 then
            if 1 ≤ ω (j + 1) ∧ (ω (j + 1) : ℝ) * Real.sqrt (j + 2) ≤ ε ^ (-1 - η') then 1 else 0
          else 0 := by
      intro ω
      simp [J, packetEdgeIndic_def]
    rw [h_eq ω₁, h_eq ω₂, hagree (j + 1) le_rfl]
  have hJ01 : ∀ j, ∀ᵐ ω ∂baMeasure, J j ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp [J]
    rw [packetEdgeIndic_def]
    split_ifs <;> simp
  have hp : ∀ j, 0 ≤ p j := fun j ↦ by dsimp [p]; split_ifs <;> positivity
  have hcond : ∀ j < M, ∀ᵐ ω ∂baMeasure, ω ∈ A (j + 1) → baMeasure[J j | ℋ j] ω ≤ p j := by
    intro j _
    by_cases hK : K₀ ≤ j + 2
    · have hj1 : 1 ≤ j := by omega
      have hJ_eq : J j = packetEdgeIndic ε η' (j + 2) := by
        ext ω; simp [J, hK]
      rw [hJ_eq]
      filter_upwards [condExp_packetEdgeIndic_le_of_good hε0 hη₁0 hη₁1 hj1] with ω hle hωA
      simp only [p, hK, ↓reduceIte]
      exact hle hωA
    · have hJ_eq : J j = 0 := by ext ω; simp [J, hK]
      rw [hJ_eq, condExp_zero]
      exact Eventually.of_forall fun _ _ ↦ hp j
  let Λ : ℝ := (1 / 6 : ℝ) * ε ^ (-1 - η)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hΛ_sum : ∑ j ∈ Finset.range M, p j ≤ Λ := by
    have hshift :
        ∑ j ∈ Finset.range M, p j =
          ∑ b ∈ Finset.Icc K₀ (M + 1), 12 * ε ^ (-γ) * (b : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have h1 :
          ∑ j ∈ Finset.range M, p j =
            ∑ b ∈ Finset.Icc 2 (M + 1),
              if K₀ ≤ b then 12 * ε ^ (-γ) * (b : ℝ) ^ (-(3 / 4 : ℝ)) else 0 := by
        refine Finset.sum_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro j₁ _ j₂ _ h
          omega
        · intro b hb
          rw [Finset.mem_Icc] at hb
          refine ⟨b - 2, Finset.mem_range.2 (by omega), by omega⟩
        · intro j _
          rfl
      rw [h1, ← Finset.sum_filter]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * ε ^ (-2 - 2 * η') := by
      have hfl_le : (Nat.floor (ε ^ (-2 - 2 * η')) : ℝ) ≤ ε ^ (-2 - 2 * η') :=
        Nat.floor_le (by positivity)
      have hge2_M : (2 : ℝ) ≤ ε ^ (-2 - 2 * η') :=
        hge2.trans (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith))
      dsimp [M]
      push_cast
      linarith
    have hM_rpow : ((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * ε ^ (-(1 + η') / 2) := by
      calc ((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
        _ ≤ (2 * ε ^ (-2 - 2 * η')) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hM1_le (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (ε ^ (-2 - 2 * η')) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ε ^ (-(1 + η') / 2) := by
            have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
              have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (by norm_num : (1 : ℝ) / 4 ≤ 1)
              rwa [Real.rpow_one] at h
            rw [← Real.rpow_mul hε0.le]
            have hexp_m : (-2 - 2 * η') * ((1 : ℝ) / 4) = -(1 + η') / 2 := by ring
            rw [hexp_m]
            exact mul_le_mul_of_nonneg_right h2_le (by positivity)
    rw [hshift, ← Finset.mul_sum]
    calc 12 * ε ^ (-γ) * ∑ b ∈ Finset.Icc K₀ (M + 1), (b : ℝ) ^ (-(3 / 4 : ℝ))
      _ ≤ 12 * ε ^ (-γ) * (4 * ((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_three_quarters_le K₀ (M + 1) (by omega))
            (by positivity)
      _ ≤ 12 * ε ^ (-γ) * (4 * (2 * ε ^ (-(1 + η') / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM_rpow (by norm_num)) (by positivity)
      _ = (96 * ε ^ δ) * ε ^ (-1 - η) := by
          have hmul_rpow : ε ^ (-γ) * ε ^ (-(1 + η') / 2) = ε ^ δ * ε ^ (-1 - η) := by
            rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
            congr 1
            dsimp [δ]
            ring
          calc 12 * ε ^ (-γ) * (4 * (2 * ε ^ (-(1 + η') / 2)))
            _ = 96 * (ε ^ (-γ) * ε ^ (-(1 + η') / 2)) := by ring
            _ = (96 * ε ^ δ) * ε ^ (-1 - η) := by rw [hmul_rpow]; ring
      _ ≤ (1 / 6 : ℝ) * ε ^ (-1 - η) :=
          mul_le_mul_of_nonneg_right hε_delta (by positivity)
  have hben :=
    measureReal_inter_sum_range_ge_le_exp_bennett_two
      hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01 hp hΛ_sum hcond
  have hben_bound :
      baMeasure.real (A M ∩ {ω : BAHistory | 2 * Λ ≤ ∑ j ∈ Finset.range M, J j ω}) ≤
        (1 / 2 : ℝ) * ε ^ (1 - η) := by
    have heq : -Λ * (2 * Real.log 2 - 1) = -((1 / 6 : ℝ) * ε ^ (-1 - η) * c₀) := by
      dsimp [Λ, c₀]; ring
    rw [heq] at hben
    exact hben.trans hε_ben
  let GoodSize : Set BAHistory :=
    {ω : BAHistory | ∀ n : ℕ, (hn : 1 ≤ n) →
      ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η)}
  have hGoodSize_meas : MeasurableSet GoodSize := by
    have heq : GoodSize =
        ⋂ n : ℕ, ⋂ hn : 1 ≤ n,
          {ω : BAHistory | ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η)} := by
      ext ω; simp [GoodSize]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
    let f : BAHistory → ℝ := fun ω ↦ ((baTheoremPacket ε (baTree ω n)).card : ℝ)
    have hf : StronglyMeasurable[baFiltration (n - 1)] f :=
      stronglyMeasurable_baFiltration_of_depends_on_prefix (n - 1) f fun ω₁ ω₂ hagree ↦ by
        have htree : baTree ω₁ n = baTree ω₂ n := by
          ext u v
          simp only [baTree_def]
          rw [hagree v.1 (by omega), hagree u.1 (by omega)]
        simp [f, htree]
    exact measurableSet_le (hf.mono (baFiltration.le (n - 1))).measurable measurable_const
  have hcompl_sub :
      GoodSizeᶜ ⊆
        (baDegreeGoodSet ε η₁)ᶜ ∪
          (A M ∩ {ω : BAHistory | 2 * Λ ≤ ∑ j ∈ Finset.range M, J j ω}) ∪
          {ω : BAHistory | ¬ baHistoryValid ω} := by
    intro ω hnot_good_size
    by_cases hvalid : baHistoryValid ω
    · by_cases hgood : ω ∈ baDegreeGoodSet ε η₁
      · refine Or.inl (Or.inr ⟨?_, ?_⟩)
        · cases M with
          | zero => trivial
          | succ m =>
            simp only [A, Set.mem_ofPred_eq, Finset.mem_Icc]
            exact fun i hi r hr ↦ hgood i hi.1 r hr.1
        · by_contra hsum_lt
          simp only [Set.mem_ofPred_eq, not_le] at hsum_lt
          apply hnot_good_size
          intro n hn
          have hcard := packet_card_le_two_plus_two_sum_of_good hε0 hη₁0 hη₁1 hgood hvalid hn
          have hsum_split :
              (∑ b ∈ Finset.Icc 2 M, packetEdgeIndic ε η' b ω) ≤
                (K₀ : ℝ) + ∑ j ∈ Finset.range M, J j ω := by
            have hshift2 :
                (∑ b ∈ Finset.Icc 2 M, packetEdgeIndic ε η' b ω) =
                  ∑ j ∈ Finset.range (M - 1), packetEdgeIndic ε η' (j + 2) ω := by
              refine Finset.sum_bij (fun b _ ↦ b - 2) ?_ ?_ ?_ ?_
              · intro b hb
                rw [Finset.mem_Icc] at hb
                rw [Finset.mem_range]
                omega
              · intro b₁ hb₁ b₂ hb₂ h
                rw [Finset.mem_Icc] at hb₁ hb₂
                omega
              · intro j hj
                rw [Finset.mem_range] at hj
                refine ⟨j + 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
              · intro b hb
                rw [Finset.mem_Icc] at hb
                have hadd : b - 2 + 2 = b := by omega
                rw [hadd]
            rw [hshift2]
            have hle_M :
                (∑ j ∈ Finset.range (M - 1), packetEdgeIndic ε η' (j + 2) ω) ≤
                  ∑ j ∈ Finset.range M, packetEdgeIndic ε η' (j + 2) ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M 1))
                fun _ _ _ ↦ by rw [packetEdgeIndic_def]; split_ifs <;> norm_num
            have hterm_le : ∀ j ∈ Finset.range M,
                packetEdgeIndic ε η' (j + 2) ω ≤ (if j + 2 < K₀ then 1 else 0) + J j ω := by
              intro j _
              dsimp [J]
              split_ifs with h1 h2
              · omega
              · have hle1 : packetEdgeIndic ε η' (j + 2) ω ≤ 1 := by
                  rw [packetEdgeIndic_def]; split_ifs <;> norm_num
                linarith
              · linarith
              · omega
            have hK_sum :
                (∑ j ∈ Finset.range M, (if j + 2 < K₀ then (1 : ℝ) else 0)) ≤ (K₀ : ℝ) := by
              rw [Finset.sum_boole]
              have hsub_card :
                  ((Finset.range M).filter (fun j ↦ j + 2 < K₀)).card ≤ K₀ := by
                calc ((Finset.range M).filter (fun j ↦ j + 2 < K₀)).card
                  _ ≤ (Finset.range K₀).card :=
                      Finset.card_le_card fun x hx ↦ by
                        rw [Finset.mem_filter] at hx
                        exact Finset.mem_range.2 (by omega)
                  _ = K₀ := Finset.card_range K₀
              exact_mod_cast hsub_card
            calc (∑ j ∈ Finset.range (M - 1), packetEdgeIndic ε η' (j + 2) ω)
              _ ≤ ∑ j ∈ Finset.range M, packetEdgeIndic ε η' (j + 2) ω := hle_M
              _ ≤ ∑ j ∈ Finset.range M, ((if j + 2 < K₀ then 1 else 0) + J j ω) :=
                  Finset.sum_le_sum hterm_le
              _ = (∑ j ∈ Finset.range M, (if j + 2 < K₀ then 1 else 0)) +
                    ∑ j ∈ Finset.range M, J j ω := Finset.sum_add_distrib
              _ ≤ (K₀ : ℝ) + ∑ j ∈ Finset.range M, J j ω := by linarith
          have hK0_le : (K₀ : ℝ) ≤ ε ^ (-(5 / 6 : ℝ)) + 1 := by
            have hfl := Nat.floor_le (Real.rpow_nonneg hε0.le (-(5 / 6 : ℝ)))
            dsimp [K₀]; push_cast; linarith
          have hΛ2 : 2 * Λ = (1 / 3 : ℝ) * ε ^ (-1 - η) := by dsimp [Λ]; ring
          calc ((baTheoremPacket ε (baTree ω n)).card : ℝ)
            _ ≤ 2 + 2 * ((K₀ : ℝ) + ∑ j ∈ Finset.range M, J j ω) := by linarith
            _ ≤ 2 + 2 * ((ε ^ (-(5 / 6 : ℝ)) + 1) + 2 * Λ) := by linarith
            _ = (2 * ε ^ (-(5 / 6 : ℝ)) + 4) + (2 / 3 : ℝ) * ε ^ (-1 - η) := by linarith
            _ ≤ (1 / 3 : ℝ) * ε ^ (-1 - η) + (2 / 3 : ℝ) * ε ^ (-1 - η) := by linarith
            _ = ε ^ (-1 - η) := by ring
      · exact Or.inl (Or.inl hgood)
    · exact Or.inr hvalid
  have hnull_invalid : baMeasure.real {ω : BAHistory | ¬ baHistoryValid ω} = 0 := by
    rw [measureReal_def, ae_iff.1 ae_baHistoryValid, ENNReal.toReal_zero]
  have hbad_le : baMeasure.real GoodSizeᶜ ≤ ε ^ (1 - η) := by
    calc baMeasure.real GoodSizeᶜ
      _ ≤ baMeasure.real
            ((baDegreeGoodSet ε η₁)ᶜ ∪
              (A M ∩ {ω : BAHistory | 2 * Λ ≤ ∑ j ∈ Finset.range M, J j ω}) ∪
              {ω : BAHistory | ¬ baHistoryValid ω}) := measureReal_mono hcompl_sub
      _ ≤ baMeasure.real
            ((baDegreeGoodSet ε η₁)ᶜ ∪
              (A M ∩ {ω : BAHistory | 2 * Λ ≤ ∑ j ∈ Finset.range M, J j ω})) +
            baMeasure.real {ω : BAHistory | ¬ baHistoryValid ω} := measureReal_union_le _ _
      _ ≤ (baMeasure.real (baDegreeGoodSet ε η₁)ᶜ +
            baMeasure.real (A M ∩ {ω : BAHistory | 2 * Λ ≤ ∑ j ∈ Finset.range M, J j ω})) +
            baMeasure.real {ω : BAHistory | ¬ baHistoryValid ω} := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ ((1 / 2 : ℝ) * ε ^ (1 - η) + (1 / 2 : ℝ) * ε ^ (1 - η)) + 0 := by
          have hgc := hgood_compl ε hε0 hε_eps1
          linarith
      _ = ε ^ (1 - η) := by ring
  have hprob_compl : baMeasure.real GoodSize + baMeasure.real GoodSizeᶜ = 1 :=
    probReal_add_probReal_compl hGoodSize_meas
  linarith

/-- **Theorem 1 (`\label{theo:main_result}`)** instantiated on the explicit graph-invariant packet
`baTheoremPacket`: for every `η ∈ (0, 1/8)` and all sufficiently small `ε > 0`, with probability at
least `1 - ε^(1 - η)` under `baMeasure`, for every `n ≥ 1`,
`|(baTheoremPacket ε (baTree ω n))| ≤ ε^(-1 - η)` and Adam (`⟨0, _⟩ : Fin n`) belongs to
`baTheoremPacket ε (baTree ω n)`. -/
theorem theo_main_result_baTheoremPacket {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 8) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      1 - ε ^ (1 - η) ≤
        baMeasure.real
          {ω : BAHistory |
            (∀ n : ℕ, (hn : 1 ≤ n) →
              ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η)) ∧
            (∀ n : ℕ, (hn : 1 ≤ n) →
              (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n))} := by
  obtain ⟨ε₁, hε₁, hsize⟩ := prop_size_packet (η := η / 2) (by linarith) (by linarith)
  obtain ⟨ε₂, hε₂, hadam⟩ := prop_adam_in_the_packet (η := η / 2) (by linarith) (by linarith)
  refine ⟨min (min 1 (min ε₁ ε₂)) ((1 / 2 : ℝ) ^ (2 / η)), by positivity, fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε < 1 :=
    lt_of_lt_of_le hε (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_eps1 : ε < ε₁ :=
    lt_of_lt_of_le hε (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_eps2 : ε < ε₂ :=
    lt_of_lt_of_le hε (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have h2_bound : 2 * ε ^ (η / 2) ≤ 1 := by
    have hlt : ε < (1 / 2 : ℝ) ^ (2 / η) := lt_of_lt_of_le hε (min_le_right _ _)
    have hpow : ε ^ (η / 2) ≤ ((1 / 2 : ℝ) ^ (2 / η)) ^ (η / 2) :=
      Real.rpow_le_rpow hε0.le hlt.le (by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp1 : (2 / η) * (η / 2) = 1 := by field_simp [hη0.ne']
    rw [hexp1, Real.rpow_one] at hpow
    linarith
  have hpow_size : ε ^ (-1 - η / 2) ≤ ε ^ (-1 - η) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)
  have hpow_prob : 2 * ε ^ (1 - η / 2) ≤ ε ^ (1 - η) := by
    have hsplit : ε ^ (1 - η / 2) = ε ^ (η / 2) * ε ^ (1 - η) := by
      rw [← Real.rpow_add hε0]
      congr 1
      ring
    calc 2 * ε ^ (1 - η / 2)
      _ = (2 * ε ^ (η / 2)) * ε ^ (1 - η) := by rw [hsplit]; ring
      _ ≤ 1 * ε ^ (1 - η) := mul_le_mul_of_nonneg_right h2_bound (Real.rpow_nonneg hε0.le _)
      _ = ε ^ (1 - η) := one_mul _
  let E₁ : Set BAHistory :=
    {ω : BAHistory | ∀ n : ℕ, (hn : 1 ≤ n) →
      ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η / 2)}
  let E₂ : Set BAHistory :=
    {ω : BAHistory | ∀ n : ℕ, (hn : 1 ≤ n) →
      (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)}
  let E : Set BAHistory :=
    {ω : BAHistory |
      (∀ n : ℕ, (hn : 1 ≤ n) →
        ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η)) ∧
      (∀ n : ℕ, (hn : 1 ≤ n) →
        (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n))}
  have hsub : E₁ ∩ E₂ ⊆ E := fun ω ⟨h1, h2⟩ ↦
    ⟨fun n hn ↦ (h1 n hn).trans hpow_size, h2⟩
  have hE₁_meas : MeasurableSet E₁ := by
    have heq : E₁ =
        ⋂ n : ℕ, ⋂ hn : 1 ≤ n,
          {ω : BAHistory | ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η / 2)} := by
      ext ω; simp [E₁]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
    let f : BAHistory → ℝ := fun ω ↦ ((baTheoremPacket ε (baTree ω n)).card : ℝ)
    have hf : StronglyMeasurable[baFiltration (n - 1)] f :=
      stronglyMeasurable_baFiltration_of_depends_on_prefix (n - 1) f fun ω₁ ω₂ hagree ↦ by
        have htree : baTree ω₁ n = baTree ω₂ n := by
          ext u v
          simp only [baTree_def]
          rw [hagree v.1 (by omega), hagree u.1 (by omega)]
        simp [f, htree]
    exact measurableSet_le (hf.mono (baFiltration.le (n - 1))).measurable measurable_const
  have hE₂_meas : MeasurableSet E₂ := by
    have heq : E₂ =
        ⋂ n : ℕ, ⋂ hn : 1 ≤ n,
          {ω : BAHistory | (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)} := by
      ext ω; simp [E₂]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
    let f : BAHistory → ℝ := fun ω ↦
      if (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n) then 1 else 0
    have hf : StronglyMeasurable[baFiltration (n - 1)] f :=
      stronglyMeasurable_baFiltration_of_depends_on_prefix (n - 1) f fun ω₁ ω₂ hagree ↦ by
        have htree : baTree ω₁ n = baTree ω₂ n := by
          ext u v
          simp only [baTree_def]
          rw [hagree v.1 (by omega), hagree u.1 (by omega)]
        simp [f, htree]
    have hset :
        {ω : BAHistory | (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)} =
          f ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, f]
      split_ifs with hm <;> simp [hm]
      norm_num
    rw [hset]
    exact (hf.mono (baFiltration.le (n - 1))).measurable measurableSet_Ioi
  have hcompl1 : baMeasure.real E₁ᶜ ≤ ε ^ (1 - η / 2) := by
    have hc := probReal_add_probReal_compl (μ := baMeasure) hE₁_meas
    have hs := hsize ε hε0 hε_eps1
    linarith
  have hcompl2 : baMeasure.real E₂ᶜ ≤ ε ^ (1 - η / 2) := by
    have hc := probReal_add_probReal_compl (μ := baMeasure) hE₂_meas
    have ha := hadam ε hε0 hε_eps2
    linarith
  have hcompl_inter : baMeasure.real (E₁ ∩ E₂)ᶜ ≤ 2 * ε ^ (1 - η / 2) := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hE_ge : 1 - 2 * ε ^ (1 - η / 2) ≤ baMeasure.real (E₁ ∩ E₂) := by
    have hc := probReal_add_probReal_compl (μ := baMeasure) (hE₁_meas.inter hE₂_meas)
    linarith
  exact (by linarith : 1 - ε ^ (1 - η) ≤ 1 - 2 * ε ^ (1 - η / 2)).trans
    (hE_ge.trans (measureReal_mono hsub))

/-- **Theorem 1 (`\label{theo:main_result}`)**: for every `η ∈ (0, 1/8)`, there exists a
graph-isomorphism-invariant packet construction `P` on finite graphs such that for all
sufficiently small `ε > 0`, with probability at least `1 - ε^(1 - η)` under `baMeasure`,
`|(P ε (baTree ω n))| ≤ ε^(-1 - η)` and Adam (`⟨0, _⟩ : Fin n`) belongs to `P ε (baTree ω n)`
for every `n ≥ 1`. -/
theorem theo_main_result {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 8) :
    ∃ P : ℝ → ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Finset V,
      (∀ (ε : ℝ) {V W : Type} [Fintype V] [Fintype W]
          {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
          (φ : G ≃g G'),
        (P ε G).map φ.toEquiv.toEmbedding = P ε G') ∧
      (∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        1 - ε ^ (1 - η) ≤
          baMeasure.real
            {ω : BAHistory |
              (∀ n : ℕ, (hn : 1 ≤ n) → ((P ε (baTree ω n)).card : ℝ) ≤ ε ^ (-1 - η)) ∧
              (∀ n : ℕ, (hn : 1 ≤ n) → (⟨0, by omega⟩ : Fin n) ∈ P ε (baTree ω n))}) :=
  ⟨@baTheoremPacket,
   fun ε {_ _} _ _ {_ _} _ _ φ ↦ baTheoremPacket_map ε φ,
   theo_main_result_baTheoremPacket hη0 hη1⟩

/-! ### 4. Intended-domain non-vacuity witness -/

/-- Non-vacuity witness on the 3-vertex preferential attachment star history
`ω₀ = fun k ↦ if k = 0 then 0 else 1`: `ω₀` is a valid history, `baTree ω₀ 3` is a tree, and
Adam (`⟨0, _⟩ : Fin 3`) belongs to `baTheoremPacket (1 / 64) (baTree ω₀ 3)`. -/
theorem baTree_three_packet_witness :
    let ω₀ : BAHistory := fun k ↦ if k = 0 then 0 else 1
    baHistoryValid ω₀ ∧
      (baTree ω₀ 3).IsTree ∧
      (⟨0, by omega⟩ : Fin 3) ∈ baTheoremPacket (1 / 64) (baTree ω₀ 3) := by
  intro ω₀
  have hvalid : baHistoryValid ω₀ := ⟨rfl, fun k hk ↦ by simp [ω₀, Nat.ne_of_gt hk, hk]⟩
  refine ⟨hvalid, isTree_baTree hvalid (by omega), ?_⟩
  rw [baTheoremPacket_eq_baPacket_of_two_le (1 / 64) (baTree ω₀ 3) (by simp),
    mem_baPacket_baTree_iff hvalid]
  refine ⟨⟨1, by omega⟩, ?_, Or.inl ?_⟩
  · simp [ω₀]
  · have hd2 : baDegree ω₀ 2 3 = 1 := by
      rw [baDegree_of_le (by omega) (by omega)]
      simp [ω₀]
    have hd1 : baDegree ω₀ 1 3 = 2 := by
      have hsum := sum_baDegree_eq hvalid (n := 3) (by omega)
      have hd3 : baDegree ω₀ 3 3 = 1 := by
        rw [baDegree_of_le (by omega) (by omega)]
        simp [ω₀]
      have hico : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hico] at hsum
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert,
        Finset.sum_singleton] at hsum
      omega
    have ha3 : baAlpha 3 = 3 / 2 := by
      rw [baAlpha_succ (by norm_num), baAlpha_two]
      norm_num
    rw [baRenormDegree_def, baRenormDegree_def, hd1, hd2, ha3]
    push_cast
    have hpi_le : Real.sqrt Real.pi ≤ 2 := by
      have h1 : Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_le_four
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hden_pos : 0 < (3 / 2 * Real.sqrt Real.pi) * (3 / 2 * Real.sqrt Real.pi) ^ 2 := by
      positivity
    rw [div_pow, div_mul_div_comm, gt_iff_lt, lt_div_iff₀ hden_pos]
    nlinarith [sq_pos_of_pos hpi_pos]

end MainTheorems

end Papers.arxiv_2303_04752

end
