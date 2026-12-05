module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "Operating-Envelopes-Aware Decentralized Welfare Maximization for
   Energy Communities", arXiv:2310.07157 (v1), https://arxiv.org/abs/2310.07157, DOI:
   https://doi.org/10.1109/Allerton58177.2023.10313459. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07157.Mechanism

/-!
# Optimal Community Member Decisions (Lemma 1)

This module formalizes Lemma 1 (`lem:OptSchedule`) from Section III-C and Appendix A
(`appendixAV2/MemberLemV2.tex`, `appendixAV2/IndRatV2.tex`) of `arXiv:2310.07157v1`: the
two-threshold optimal device consumption policy, shadow prices, net consumption, member surplus
formulas, global optimality, and monotonicity with respect to renewable generation.

## Main declarations

- `Papers.«arxiv-2310.07157».memberOptTheta1`, `Papers.«arxiv-2310.07157».memberOptTheta2`:
  member generation thresholds `θ₁^i(p) ≤ θ₂^i(p)` (`eq:MemberThresholds`).
- `Papers.«arxiv-2310.07157».memberOptDemand`, `Papers.«arxiv-2310.07157».memberOptPrice`,
  `Papers.«arxiv-2310.07157».memberOptNetCons`, `Papers.«arxiv-2310.07157».memberOptSurplus`:
  optimal member schedule (`eq:MemberOptd`), effective shadow price, net consumption
  (`eq:MemberOptz`), and D-NEM member surplus.
- `Papers.«arxiv-2310.07157».memberOptDemand_lt`, `memberOptDemand_mem_Icc`,
  `memberOptDemand_gt`: explicit three-branch characterization of `memberOptDemand`.
- `Papers.«arxiv-2310.07157».memberOptDemand_feasible`, `memberOptDemand_optimal`,
  `memberOptSurplus_optimal`: feasibility and global optimality (Lemma 1).
- `Papers.«arxiv-2310.07157».memberOptDemand_dnem_mono_b`,
  `Papers.«arxiv-2310.07157».memberOptNetCons_dnem_antitone_single`: monotonicity of equilibrium
  member demand and antitonicity of own net consumption in renewable generation (`MktMech.tex:124`).
- `Papers.«arxiv-2310.07157».memberOptSurplus_piecewise`: three-region surplus formula
  (`eq:OptSurMember`).

## Source correspondence

- `MktMech.tex` (`eq:SurplusMemberOptRef`, `lem:OptSchedule`, `eq:MemberThresholds`,
  `eq:MemberOptd`, `eq:MemberOptz`, §III-C Fig. 3 monotonicity).
- `appendixAV2/MemberLemV2.tex` (`eq:ProofLem11`, `eq:ProofLem12`).
- `appendixAV2/IndRatV2.tex` (`eq:OptSurMember`).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

/-! ## Optimal Member Decisions (Lemma 1) -/

/-- Lower member generation threshold `θ₁^i(p) = m.clampedResponse p - m.zMax`. -/
noncomputable def memberOptTheta1 {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) : ℝ :=
  memberTheta1 m.dMin m.dMax (fun k ↦ (m.device k).invMarginal) p m.zMax

lemma memberOptTheta1_def {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    memberOptTheta1 m p =
      memberTheta1 m.dMin m.dMax (fun k ↦ (m.device k).invMarginal) p m.zMax := by rfl

lemma memberOptTheta1_eq {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    memberOptTheta1 m p = m.clampedResponse p - m.zMax := by
  rw [memberOptTheta1_def, memberTheta1_def, Prosumer.clampedResponse_def]

/-- Upper member generation threshold `θ₂^i(p) = m.clampedResponse p - m.zMin`. -/
noncomputable def memberOptTheta2 {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) : ℝ :=
  memberTheta2 m.dMin m.dMax (fun k ↦ (m.device k).invMarginal) p m.zMin

lemma memberOptTheta2_def {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    memberOptTheta2 m p =
      memberTheta2 m.dMin m.dMax (fun k ↦ (m.device k).invMarginal) p m.zMin := by rfl

lemma memberOptTheta2_eq {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    memberOptTheta2 m p = m.clampedResponse p - m.zMin := by
  rw [memberOptTheta2_def, memberTheta2_def, Prosumer.clampedResponse_def]

lemma memberOptTheta1_le_memberOptTheta2 {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    memberOptTheta1 m p ≤ memberOptTheta2 m p := by
  rw [memberOptTheta1_def, memberOptTheta2_def]
  exact memberTheta1_le_memberTheta2 _ _ _ p m.zMin_le_zMax

/-- Optimal two-threshold member consumption schedule facing uniform price `p` and generation `b`.
-/
noncomputable def memberOptDemand {κ : Type*} [Fintype κ]
    (m : Prosumer κ) (p b : ℝ) (k : κ) : ℝ :=
  twoThresholdDemand m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
    (m.satPriceLo p) (m.satPriceHi p) p m.zMin m.zMax b k

lemma memberOptDemand_def {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) (k : κ) :
    memberOptDemand m p b k =
      twoThresholdDemand m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
        (m.satPriceLo p) (m.satPriceHi p) p m.zMin m.zMax b k := by
  rfl

/-- Effective internal shadow price `μ*(b_i)` for member `m` facing uniform price `p`. -/
noncomputable def memberOptPrice {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) : ℝ :=
  twoThresholdPrice m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
    (m.satPriceLo p) (m.satPriceHi p) p m.zMin m.zMax b

lemma memberOptPrice_def {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) :
    memberOptPrice m p b =
      twoThresholdPrice m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
        (m.satPriceLo p) (m.satPriceHi p) p m.zMin m.zMax b := by
  rfl

/-- Optimal member net consumption `∑ k, memberOptDemand m p b k - b`. -/
noncomputable def memberOptNetCons {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) : ℝ :=
  m.netCons (memberOptDemand m p b) b

lemma memberOptNetCons_def {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) :
    memberOptNetCons m p b = m.netCons (memberOptDemand m p b) b := by rfl

/-- Optimal community member surplus `S_i^{*,DNEM}(b_i)` under the D-NEM mechanism. -/
noncomputable def memberOptSurplus {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) (b : ι → ℝ) : ℝ :=
  memberSurplus (dnemMechanism τ m) i (m i) b
    (memberOptDemand (m i) (dnemPrice τ m b) (b i))

lemma memberOptSurplus_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) (b : ι → ℝ) :
    memberOptSurplus τ m i b =
      memberSurplus (dnemMechanism τ m) i (m i) b
        (memberOptDemand (m i) (dnemPrice τ m b) (b i)) := by
  rfl

lemma memberOptDemand_eq_clamped {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) (k : κ) :
    memberOptDemand m p b k =
      clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal (memberOptPrice m p b) := by
  rw [memberOptDemand_def, memberOptPrice_def]
  exact twoThresholdDemand_eq_clamped _ _ _ _ _ _ _ _ _ _

lemma memberOptPrice_lt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hb : b < memberOptTheta1 m p) :
    memberOptPrice m p b =
      shadowPrice m.dMin m.dMax (fun j ↦ (m.device j).invMarginal) p (m.satPriceHi p)
        (m.zMax + b) := by
  rw [memberOptPrice_def]
  exact twoThresholdPrice_lt _ _ _ _ _ _ _ _ _ hb

lemma memberOptPrice_mem_Icc {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hb : b ∈ Icc (memberOptTheta1 m p) (memberOptTheta2 m p)) :
    memberOptPrice m p b = p := by
  rw [memberOptPrice_def]
  exact twoThresholdPrice_mem_Icc _ _ _ _ _ _ _ _ _ hb

lemma memberOptPrice_gt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hb : memberOptTheta2 m p < b) :
    memberOptPrice m p b =
      shadowPrice m.dMin m.dMax (fun j ↦ (m.device j).invMarginal) (m.satPriceLo p) p
        (m.zMin + b) := by
  rw [memberOptPrice_def]
  exact twoThresholdPrice_gt _ _ _ _ _ _ _ _ _ hb m.zMin_le_zMax

/-- Optimal member consumption in the import-envelope-binding region `b < memberOptTheta1 m p`. -/
lemma memberOptDemand_lt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) (k : κ)
    (hb : b < memberOptTheta1 m p) :
    memberOptDemand m p b k =
      clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal
        (shadowPrice m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
          p (m.satPriceHi p) (m.zMax + b)) := by
  rw [memberOptDemand_eq_clamped, memberOptPrice_lt m p b hb]

/-- Optimal member consumption in the interior region
`b ∈ [memberOptTheta1 m p, memberOptTheta2 m p]`. -/
lemma memberOptDemand_mem_Icc {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) (k : κ)
    (hb : b ∈ Icc (memberOptTheta1 m p) (memberOptTheta2 m p)) :
    memberOptDemand m p b k =
      clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal p := by
  rw [memberOptDemand_eq_clamped, memberOptPrice_mem_Icc m p b hb]

/-- Optimal member consumption in the export-envelope-binding region `memberOptTheta2 m p < b`. -/
lemma memberOptDemand_gt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ) (k : κ)
    (hb : memberOptTheta2 m p < b) :
    memberOptDemand m p b k =
      clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal
        (shadowPrice m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
          (m.satPriceLo p) p (m.zMin + b)) := by
  rw [memberOptDemand_eq_clamped, memberOptPrice_gt m p b hb]

private lemma memberOpt_dMin_le_dMax {κ : Type*} [Fintype κ] (m : Prosumer κ) (k : κ) :
    m.dMin k ≤ m.dMax k := by
  rw [Prosumer.dMin_def, Prosumer.dMax_def]
  exact (m.device k).dMin_le_dMax

private lemma memberOpt_satHi {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    aggClampedDemand m.dMin m.dMax (fun j ↦ (m.device j).invMarginal) (m.satPriceHi p) ≤
      ∑ k, m.dMin k := by
  rw [← Prosumer.clampedResponse_def, ← Prosumer.totalDMin_def]
  exact m.clampedResponse_satPriceHi p

private lemma memberOpt_satLo {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) :
    ∑ k, m.dMax k ≤
      aggClampedDemand m.dMin m.dMax (fun j ↦ (m.device j).invMarginal) (m.satPriceLo p) := by
  rw [← Prosumer.clampedResponse_def, ← Prosumer.totalDMax_def]
  exact m.clampedResponse_satPriceLo p

private lemma memberOpt_feas_bounds {κ : Type*} [Fintype κ] (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) :
    ∑ k, m.dMin k - b ≤ m.zMax ∧ m.zMin ≤ ∑ k, m.dMax k - b := by
  have hf := (Prosumer.isFeasibleGen_iff m b).mp hfeas
  rw [← Prosumer.totalDMin_def, ← Prosumer.totalDMax_def]
  exact hf

private lemma memberOpt_twoThreshold_aux {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) :
    (∀ k, memberOptDemand m p b k ∈ Icc (m.dMin k) (m.dMax k)) ∧
    ((∑ k, memberOptDemand m p b k) - b) ∈ Icc m.zMin m.zMax ∧
    (memberOptPrice m p b - p) * ((∑ k, memberOptDemand m p b k) - (m.zMax + b)) ≥ 0 ∧
    (memberOptPrice m p b - p) * ((∑ k, memberOptDemand m p b k) - (m.zMin + b)) ≥ 0 ∧
    (b < memberOptTheta1 m p →
      memberOptPrice m p b ∈ Icc p (m.satPriceHi p) ∧
        ∑ k, memberOptDemand m p b k = m.zMax + b) ∧
    (b ∈ Icc (memberOptTheta1 m p) (memberOptTheta2 m p) →
      memberOptPrice m p b = p ∧ ∑ k, memberOptDemand m p b k = m.clampedResponse p) ∧
    (memberOptTheta2 m p < b →
      memberOptPrice m p b ∈ Icc (m.satPriceLo p) p ∧
        ∑ k, memberOptDemand m p b k = m.zMin + b) := by
  have hf := memberOpt_feas_bounds m hfeas
  have hres := twoThresholdDemand_feasible_and_sum (memberOpt_dMin_le_dMax m)
    (fun k ↦ (m.device k).invMarginal_cont) (m.satPriceLo_le p) (m.le_satPriceHi p)
    m.zMin_le_zMax hf.1 hf.2 (memberOpt_satHi m p) (memberOpt_satLo m p)
  simpa only [← memberOptDemand_def, ← memberOptPrice_def, ← memberOptTheta1_def,
    ← memberOptTheta2_def, ← Prosumer.clampedResponse_def] using hres

lemma memberOptDemand_feasible {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) :
    m.IsFeasibleSchedule b (memberOptDemand m p b) := by
  have h := memberOpt_twoThreshold_aux m p b hfeas
  rw [Prosumer.isFeasibleSchedule_iff, Prosumer.isBoxFeasible_iff, Prosumer.netCons_def]
  exact ⟨h.1, h.2.1⟩

lemma memberOptPrice_mem_Icc_lt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) (hb : b < memberOptTheta1 m p) :
    memberOptPrice m p b ∈ Icc p (m.satPriceHi p) :=
  ((memberOpt_twoThreshold_aux m p b hfeas).2.2.2.2.1 hb).1

lemma memberOptPrice_mem_Icc_gt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) (hb : memberOptTheta2 m p < b) :
    memberOptPrice m p b ∈ Icc (m.satPriceLo p) p :=
  ((memberOpt_twoThreshold_aux m p b hfeas).2.2.2.2.2.2 hb).1

lemma memberOptDemand_sum_lt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) (hb : b < memberOptTheta1 m p) :
    ∑ k : κ, memberOptDemand m p b k = m.zMax + b :=
  ((memberOpt_twoThreshold_aux m p b hfeas).2.2.2.2.1 hb).2

lemma memberOptDemand_sum_mem_Icc {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hb : b ∈ Icc (memberOptTheta1 m p) (memberOptTheta2 m p)) :
    ∑ k : κ, memberOptDemand m p b k = m.clampedResponse p := by
  rw [Prosumer.clampedResponse_def, aggClampedDemand_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [memberOptDemand_eq_clamped, memberOptPrice_mem_Icc m p b hb]

lemma memberOptDemand_sum_gt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) (hb : memberOptTheta2 m p < b) :
    ∑ k : κ, memberOptDemand m p b k = m.zMin + b :=
  ((memberOpt_twoThreshold_aux m p b hfeas).2.2.2.2.2.2 hb).2

lemma memberOptDemand_sum_eq_clamp {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) :
    ∑ k : κ, memberOptDemand m p b k =
      max (m.zMin + b) (min (m.clampedResponse p) (m.zMax + b)) := by
  have hf := memberOpt_feas_bounds m hfeas
  have hsum := twoThresholdDemand_sum_eq_clamp (memberOpt_dMin_le_dMax m)
    (fun k ↦ (m.device k).invMarginal_cont) (m.satPriceLo_le p) (m.le_satPriceHi p)
    m.zMin_le_zMax hf.1 hf.2 (memberOpt_satHi m p) (memberOpt_satLo m p)
  simpa only [← memberOptDemand_def, ← Prosumer.clampedResponse_def] using hsum

lemma memberOptNetCons_eq_clamp {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) :
    memberOptNetCons m p b = max m.zMin (min (m.clampedResponse p - b) m.zMax) := by
  rw [memberOptNetCons_def, Prosumer.netCons_def, memberOptDemand_sum_eq_clamp m p b hfeas,
    ← max_sub_sub_right, ← min_sub_sub_right, add_sub_cancel_right, add_sub_cancel_right]

lemma memberOptNetCons_lt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) (hb : b < memberOptTheta1 m p) :
    memberOptNetCons m p b = m.zMax := by
  rw [memberOptNetCons_def, Prosumer.netCons_def, memberOptDemand_sum_lt m p b hfeas hb,
    add_sub_cancel_right]

lemma memberOptNetCons_mem_Icc {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hb : b ∈ Icc (memberOptTheta1 m p) (memberOptTheta2 m p)) :
    memberOptNetCons m p b = m.clampedResponse p - b := by
  rw [memberOptNetCons_def, Prosumer.netCons_def, memberOptDemand_sum_mem_Icc m p b hb]

lemma memberOptNetCons_gt {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) (hb : memberOptTheta2 m p < b) :
    memberOptNetCons m p b = m.zMin := by
  rw [memberOptNetCons_def, Prosumer.netCons_def, memberOptDemand_sum_gt m p b hfeas hb,
    add_sub_cancel_right]

/-- Global optimality of `memberOptDemand` for member surplus maximization under uniform price
`p`. -/
theorem memberOptDemand_optimal {κ : Type*} [Fintype κ] (m : Prosumer κ) (p b : ℝ)
    (hfeas : m.IsFeasibleGen b) {d : κ → ℝ} (hd : m.IsFeasibleSchedule b d) :
    m.utility d - p * m.netCons d b ≤
      m.utility (memberOptDemand m p b) - p * memberOptNetCons m p b := by
  have hf := memberOpt_feas_bounds m hfeas
  have hd' := (Prosumer.isFeasibleSchedule_iff m b d).mp hd
  have hd_box := (Prosumer.isBoxFeasible_iff m d).mp hd'.1
  have hopt := twoThresholdDemand_optimality (memberOpt_dMin_le_dMax m)
    (fun k ↦ (m.device k).invMarginal_cont)
    (fun k ↦ by rw [Prosumer.dMin_def, Prosumer.dMax_def]; exact (m.device k).util_concave)
    (fun k ↦ by rw [Prosumer.dMin_def, Prosumer.dMax_def]; exact (m.device k).hasDeriv)
    (fun k ↦ by rw [Prosumer.dMin_def, Prosumer.dMax_def]; exact (m.device k).invMarginal_spec)
    (m.satPriceLo_le p) (m.le_satPriceHi p) m.zMin_le_zMax hf.1 hf.2
    (memberOpt_satHi m p) (memberOpt_satLo m p) hd_box
    (by simpa only [Prosumer.netCons_def] using hd'.2)
  simpa only [← memberOptDemand_def, memberOptNetCons_def, Prosumer.utility_def,
    Prosumer.netCons_def] using hopt

/-- Optimality of `memberOptSurplus` for community member `i` under `dnemMechanism`. -/
theorem memberOptSurplus_optimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) (b : ι → ℝ)
    (hfeas : (m i).IsFeasibleGen (b i)) {d : κ → ℝ}
    (hd : (m i).IsFeasibleSchedule (b i) d) :
    memberSurplus (dnemMechanism τ m) i (m i) b d ≤ memberOptSurplus τ m i b := by
  rw [memberOptSurplus_def, memberSurplus_def, memberSurplus_def,
    dnemMechanism_payment, dnemMechanism_payment, ← memberOptNetCons_def]
  exact memberOptDemand_optimal (m i) (dnemPrice τ m b) (b i) hfeas hd

/-- Monotonicity of `memberOptDemand` in renewable generation `b` at fixed price `p`. -/
lemma memberOptDemand_mono_b {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (hf₁ : m.IsFeasibleGen b₁) (hf₂ : m.IsFeasibleGen b₂) (k : κ) :
    memberOptDemand m p b₁ k ≤ memberOptDemand m p b₂ k := by
  have h1 := memberOpt_feas_bounds m hf₁
  have h2 := memberOpt_feas_bounds m hf₂
  rw [memberOptDemand_def, memberOptDemand_def]
  exact twoThresholdDemand_mono_b (memberOpt_dMin_le_dMax m)
    (fun j ↦ (m.device j).invMarginal_cont) (fun j ↦ (m.device j).invMarginal_antitone)
    hb (m.satPriceLo_le p) (m.le_satPriceHi p) m.zMin_le_zMax h1.1 h1.2 h2.1 h2.2
    (memberOpt_satHi m p) (memberOpt_satLo m p) k

/-- Antitonicity of `memberOptNetCons` in renewable generation `b` at fixed price `p`. -/
lemma memberOptNetCons_antitone_b {κ : Type*} [Fintype κ] (m : Prosumer κ) (p : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (hf₁ : m.IsFeasibleGen b₁) (hf₂ : m.IsFeasibleGen b₂) :
    memberOptNetCons m p b₂ ≤ memberOptNetCons m p b₁ := by
  rw [memberOptNetCons_eq_clamp m p b₁ hf₁, memberOptNetCons_eq_clamp m p b₂ hf₂]
  exact max_le_max_left _ (min_le_min_right _ (sub_le_sub_left hb _))

/-- Componentwise antitonicity of `memberOptDemand` in price `p`. -/
lemma memberOptDemand_antitone_p {κ : Type*} [Fintype κ] (m : Prosumer κ) {p₁ p₂ b : ℝ}
    (hp : p₁ ≤ p₂) (hf : m.IsFeasibleGen b) (k : κ) :
    memberOptDemand m p₂ b k ≤ memberOptDemand m p₁ b k := by
  have hsum : aggClampedDemand m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
      (memberOptPrice m p₂ b) ≤
      aggClampedDemand m.dMin m.dMax (fun j ↦ (m.device j).invMarginal)
        (memberOptPrice m p₁ b) := by
    have h1 := memberOptDemand_sum_eq_clamp m p₁ b hf
    have h2 := memberOptDemand_sum_eq_clamp m p₂ b hf
    simp_rw [memberOptDemand_eq_clamped, ← aggClampedDemand_def] at h1 h2
    rw [h1, h2]
    exact max_le_max_left _ (min_le_min_right _ (m.clampedResponse_antitone hp))
  rw [memberOptDemand_eq_clamped, memberOptDemand_eq_clamped]
  exact clampedDemand_le_of_aggClampedDemand_le m.dMin m.dMax
    (fun j ↦ (m.device j).invMarginal_antitone) hsum k

/-- Monotonicity of a community member's optimal D-NEM consumption with respect to generation
profiles `b₁ ≤ b₂`, combining direct generation shift and clearing-price decrease. -/
theorem memberOptDemand_dnem_mono_b {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) {b₁ b₂ : ι → ℝ} (hb : ∀ j, b₁ j ≤ b₂ j)
    (hf₁ : (m i).IsFeasibleGen (b₁ i)) (hf₂ : (m i).IsFeasibleGen (b₂ i)) (k : κ) :
    memberOptDemand (m i) (dnemPrice τ m b₁) (b₁ i) k ≤
      memberOptDemand (m i) (dnemPrice τ m b₂) (b₂ i) k :=
  (memberOptDemand_mono_b (m i) (dnemPrice τ m b₁) (hb i) hf₁ hf₂ k).trans
    (memberOptDemand_antitone_p (m i) (dnemPrice_antitone τ m hb) hf₂ k)

/-- Antitonicity of a community member's optimal D-NEM net consumption when her own generation
`b i` increases while other members' generations remain fixed. -/
theorem memberOptNetCons_dnem_antitone_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) {b₁ b₂ : ι → ℝ}
    (hb : ∀ j, b₁ j ≤ b₂ j) (hother : ∀ j, j ≠ i → b₂ j = b₁ j)
    (hf₁ : ∀ j, (m j).IsFeasibleGen (b₁ j)) (hf₂ : ∀ j, (m j).IsFeasibleGen (b₂ j)) :
    memberOptNetCons (m i) (dnemPrice τ m b₂) (b₂ i) ≤
      memberOptNetCons (m i) (dnemPrice τ m b₁) (b₁ i) := by
  classical
  have hsum_eq : ∀ b : ι → ℝ, (∀ j, (m j).IsFeasibleGen (b j)) →
      ∑ j : ι, memberOptNetCons (m j) (dnemPrice τ m b) (b j) =
        dnemCommunityAgg m b (dnemPrice τ m b) - ∑ j : ι, b j := by
    intro b hf
    rw [dnemCommunityAgg_sub_sum_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact memberOptNetCons_eq_clamp (m j) (dnemPrice τ m b) (b j) (hf j)
  have hagg : dnemCommunityAgg m b₂ (dnemPrice τ m b₂) - ∑ j : ι, b₂ j ≤
      dnemCommunityAgg m b₁ (dnemPrice τ m b₁) - ∑ j : ι, b₁ j := by
    by_cases h1 : ∑ j : ι, b₁ j < dnemSigma1 τ m b₁
    · rw [dnemCommunityAgg_dnemPrice_lt τ m b₁ h1]
      by_cases h2 : ∑ j : ι, b₂ j < dnemSigma1 τ m b₂
      · rw [dnemCommunityAgg_dnemPrice_lt τ m b₂ h2, dnemSigma1_def, dnemSigma1_def]
        exact dnemCommunityAgg_sub_sum_antitone_b m hb τ.piPlus
      · push Not at h2
        have hpos : 0 < dnemSigma1 τ m b₁ - ∑ j : ι, b₁ j := sub_pos.mpr h1
        by_cases h2' : ∑ j : ι, b₂ j ≤ dnemSigma2 τ m b₂
        · rw [dnemCommunityAgg_dnemPrice_mem_Icc τ m b₂ ⟨h2, h2'⟩, sub_self]
          exact hpos.le
        · push Not at h2'
          rw [dnemCommunityAgg_dnemPrice_gt τ m b₂ h2']
          exact (sub_neg.mpr h2').le.trans hpos.le
    · push Not at h1
      have h1_sub : dnemSigma1 τ m b₂ ≤ ∑ j : ι, b₂ j := by
        have hle := dnemCommunityAgg_sub_sum_antitone_b m hb τ.piPlus
        rw [← dnemSigma1_def, ← dnemSigma1_def] at hle
        linarith
      by_cases h1' : ∑ j : ι, b₁ j ≤ dnemSigma2 τ m b₁
      · rw [dnemCommunityAgg_dnemPrice_mem_Icc τ m b₁ ⟨h1, h1'⟩, sub_self]
        by_cases h2' : ∑ j : ι, b₂ j ≤ dnemSigma2 τ m b₂
        · rw [dnemCommunityAgg_dnemPrice_mem_Icc τ m b₂ ⟨h1_sub, h2'⟩, sub_self]
        · push Not at h2'
          rw [dnemCommunityAgg_dnemPrice_gt τ m b₂ h2']
          exact sub_nonpos.mpr h2'.le
      · push Not at h1'
        have h2' : dnemSigma2 τ m b₂ < ∑ j : ι, b₂ j := by
          have hle := dnemCommunityAgg_sub_sum_antitone_b m hb τ.piMinus
          rw [← dnemSigma2_def, ← dnemSigma2_def] at hle
          linarith
        rw [dnemCommunityAgg_dnemPrice_gt τ m b₁ h1', dnemCommunityAgg_dnemPrice_gt τ m b₂ h2',
          dnemSigma2_def, dnemSigma2_def]
        exact dnemCommunityAgg_sub_sum_antitone_b m hb τ.piMinus
  have hsum_le : ∑ j : ι, memberOptNetCons (m j) (dnemPrice τ m b₂) (b₂ j) ≤
      ∑ j : ι, memberOptNetCons (m j) (dnemPrice τ m b₁) (b₁ j) := by
    rw [hsum_eq b₁ hf₁, hsum_eq b₂ hf₂]
    exact hagg
  have hother_le :
      ∑ j ∈ Finset.univ.erase i, memberOptNetCons (m j) (dnemPrice τ m b₁) (b₁ j) ≤
      ∑ j ∈ Finset.univ.erase i, memberOptNetCons (m j) (dnemPrice τ m b₂) (b₂ j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hother j hne, memberOptNetCons_eq_clamp (m j) _ _ (hf₁ j),
      memberOptNetCons_eq_clamp (m j) _ _ (by rw [← hother j hne]; exact hf₂ j)]
    exact max_le_max_left _ (min_le_min_right _
      (sub_le_sub_right ((m j).clampedResponse_antitone (dnemPrice_antitone τ m hb)) _))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_le
  linarith

/-- Piecewise characterization of optimal member surplus `memberOptSurplus τ m i b` across the
three operating-envelope generation regions. -/
theorem memberOptSurplus_piecewise {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) (b : ι → ℝ)
    (hfeas : (m i).IsFeasibleGen (b i)) :
    (b i < memberOptTheta1 (m i) (dnemPrice τ m b) →
      memberOptSurplus τ m i b =
        (m i).utility (memberOptDemand (m i) (dnemPrice τ m b) (b i)) -
          dnemPrice τ m b * (m i).zMax) ∧
    (b i ∈ Icc (memberOptTheta1 (m i) (dnemPrice τ m b))
        (memberOptTheta2 (m i) (dnemPrice τ m b)) →
      memberOptSurplus τ m i b =
        (m i).utility (fun k ↦ clampedDemand ((m i).dMin k) ((m i).dMax k)
          ((m i).device k).invMarginal (dnemPrice τ m b)) -
          dnemPrice τ m b * ((m i).clampedResponse (dnemPrice τ m b) - b i)) ∧
    (memberOptTheta2 (m i) (dnemPrice τ m b) < b i →
      memberOptSurplus τ m i b =
        (m i).utility (memberOptDemand (m i) (dnemPrice τ m b) (b i)) -
          dnemPrice τ m b * (m i).zMin) := by
  refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_, fun hgt ↦ ?_⟩
  · rw [memberOptSurplus_def, memberSurplus_def, dnemMechanism_payment, ← memberOptNetCons_def,
      memberOptNetCons_lt (m i) (dnemPrice τ m b) (b i) hfeas hlt]
  · have hdem : memberOptDemand (m i) (dnemPrice τ m b) (b i) = fun k ↦
        clampedDemand ((m i).dMin k) ((m i).dMax k)
          ((m i).device k).invMarginal (dnemPrice τ m b) :=
      funext fun k ↦ memberOptDemand_mem_Icc (m i) (dnemPrice τ m b) (b i) k hmem
    rw [memberOptSurplus_def, memberSurplus_def, dnemMechanism_payment, ← memberOptNetCons_def,
      memberOptNetCons_mem_Icc (m i) (dnemPrice τ m b) (b i) hmem, hdem]
  · rw [memberOptSurplus_def, memberSurplus_def, dnemMechanism_payment, ← memberOptNetCons_def,
      memberOptNetCons_gt (m i) (dnemPrice τ m b) (b i) hfeas hgt]

end Papers.arxiv_2310_07157
