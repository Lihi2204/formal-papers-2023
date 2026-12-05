module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13243.QuantizationAndNOMA

/-!
# Regional Partition and Pointwise SNR Loss Bounds

This module formalizes the exhaustive eight-way partition of the channel-gain domain into Super
Region I and Subregions II.A–II.D and III.A–III.C, the geometric containment bounds in
$(H_1, H_2, \eta)$, and the pointwise upper bounds on the normalized SNR loss $\Delta X$ and its
positive part $\Delta X^+ = \max(\Delta X, 0)$ across every subregion in Section IV and
Appendices A–C of Almasi and Jafarkhani (`arXiv:2301.13243v1`).

## Main declarations

* `Papers.arxiv_2301_13243.SuperRegionI`, `Papers.arxiv_2301_13243.SuperRegionII`,
  `Papers.arxiv_2301_13243.SuperRegionIII`: three coarse quantization regions.
* `Papers.arxiv_2301_13243.RegionIIA`–`RegionIIIC`: the seven active NOMA subregions.
* `Papers.arxiv_2301_13243.region_exhaustive`, `Papers.arxiv_2301_13243.region_partition`:
  exhaustiveness and uniqueness of the eight-region partition.
* `Papers.arxiv_2301_13243.snrLoss_eq_zero_of_superRegionI`,
  `Papers.arxiv_2301_13243.snrLossPos_eq_zero_of_superRegionI`: vanishing of SNR loss in Super
  Region I.
* `Papers.arxiv_2301_13243.regionIIA_bounds`–`regionIIIC_bounds`: geometric domain containment
  bounds in $(H_1, H_2, \eta)$.
* `Papers.arxiv_2301_13243.snrLoss_le_regionIIA`–`snrLossPos_le_regionIIIC`: pointwise upper
  bounds on $\Delta X$ and $\Delta X^+$ across Subregions II.A–II.D and III.A–III.C.

## Source correspondence

* `main.tex` (`fig:graphic` and Appendices A–C, lines 242–264
  and 361–464): `SuperRegionI`–`SuperRegionIII`, `RegionIIA`–`RegionIIIC`, `region_partition`,
  `regionIIA_bounds`–`regionIIIC_bounds`, and `snrLoss_le_regionIIA`–`snrLossPos_le_regionIIIC`.

## Formalization Notes

* `main.tex` (`arXiv:2301.13243v1`, Section IV, Eqs.
  `\eqref{eq_rateloss}`–`\eqref{eq_delta_x}`, lines 231–240): When quantized user ordering is
  inaccurate, the raw normalized SNR difference $\Delta X = X_i - X_{i,q}$ can be negative.
  Every pointwise regional bound in Appendices A–C remains valid for the positive part
  $\Delta X^+ = \max(\Delta X, 0)$ (`snrLossPos`) since each regional upper bound is non-negative.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Complex Real Set

private lemma delta_le_cap {B : ℕ} {δ : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) :
    δ ≤ (((2 : ℝ) ^ B) - 1) * δ := by
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  nlinarith

private lemma nomaFeasible_bounds {P eps H1 H2 qH1 qH2Q : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hfeas : nomaFeasible P eps H1 H2 qH1 qH2Q) :
    0 < qH1 ∧ 0 < qH2Q ∧ 0 ≤ H1 ∧ 0 ≤ H2 ∧
      eps ≤ P * qH1 ∧ eps ≤ P * qH2Q ∧
      (0 ≤ nomaPowerFactor P eps H1 ∧ nomaPowerFactor P eps H1 ≤ 1) ∧
      (0 ≤ nomaPowerFactor P eps H2 ∧ nomaPowerFactor P eps H2 ≤ 1) ∧
      (0 ≤ nomaPowerFactor P eps qH1 ∧ nomaPowerFactor P eps qH1 ≤ 1) ∧
      (0 ≤ nomaPowerFactor P eps qH2Q ∧ nomaPowerFactor P eps qH2Q ≤ 1) := by
  obtain ⟨hmin_q, hmin_H, hmin_q_eps⟩ := hfeas
  have hq1_pos : 0 < qH1 := (lt_min_iff.1 hmin_q).1
  have hq2_pos : 0 < qH2Q := (lt_min_iff.1 hmin_q).2
  have hH_nonneg : 0 ≤ min H1 H2 := nonneg_of_mul_nonneg_right (heps.trans hmin_H) hP
  have hH1 : 0 ≤ H1 := hH_nonneg.trans (min_le_left _ _)
  have hH2 : 0 ≤ H2 := hH_nonneg.trans (min_le_right _ _)
  have heps_H1 : eps ≤ P * H1 := hmin_H.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hP.le)
  have heps_H2 : eps ≤ P * H2 := hmin_H.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le)
  have heps_q1 : eps ≤ P * qH1 :=
    hmin_q_eps.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hP.le)
  have heps_q2 : eps ≤ P * qH2Q :=
    hmin_q_eps.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le)
  have hβH1 : 0 ≤ nomaPowerFactor P eps H1 ∧ nomaPowerFactor P eps H1 ≤ 1 := by
    by_cases h0 : H1 = 0
    · subst h0; simp [nomaPowerFactor_def]
    · exact nomaPowerFactor_mem_Icc hP heps (lt_of_le_of_ne hH1 (Ne.symm h0)) heps_H1
  have hβH2 : 0 ≤ nomaPowerFactor P eps H2 ∧ nomaPowerFactor P eps H2 ≤ 1 := by
    by_cases h0 : H2 = 0
    · subst h0; simp [nomaPowerFactor_def]
    · exact nomaPowerFactor_mem_Icc hP heps (lt_of_le_of_ne hH2 (Ne.symm h0)) heps_H2
  exact ⟨hq1_pos, hq2_pos, hH1, hH2, heps_q1, heps_q2, hβH1, hβH2,
    nomaPowerFactor_mem_Icc hP heps hq1_pos heps_q1,
    nomaPowerFactor_mem_Icc hP heps hq2_pos heps_q2⟩

/-! ### Regional Partition and Pointwise SNR Loss Bounds -/

/-- Super Region I: $q(H_1) = 0$ or $q(H_{2,Q}) = 0$, where quantized NOMA is infeasible. -/
def SuperRegionI (B : ℕ) (δ H1 _H2 H2Q : ℝ) : Prop :=
  uniformQuantizer B δ H1 = 0 ∨ uniformQuantizer B δ H2Q = 0

/-- Super Region II: main quantization partitions where $\delta \le q(H_1)$ and
$\delta \le q(H_{2,Q}) < (2^B - 1)\delta$. -/
def SuperRegionII (B : ℕ) (δ H1 _H2 H2Q : ℝ) : Prop :=
  δ ≤ uniformQuantizer B δ H1 ∧
    δ ≤ uniformQuantizer B δ H2Q ∧
    uniformQuantizer B δ H2Q < (((2 : ℝ) ^ B) - 1) * δ

/-- Super Region III: upper saturation partition where $\delta \le q(H_1)$ and
$q(H_{2,Q}) = (2^B - 1)\delta$. -/
def SuperRegionIII (B : ℕ) (δ H1 _H2 H2Q : ℝ) : Prop :=
  δ ≤ uniformQuantizer B δ H1 ∧
    uniformQuantizer B δ H2Q = (((2 : ℝ) ^ B) - 1) * δ

/-- Region II.A: Super Region II with $H_2 \le H_1$ (User 1 is strong, ordering is accurate). -/
def RegionIIA (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionII B δ H1 H2 H2Q ∧ H2 ≤ H1

/-- Region II.B: Super Region II with $H_1 < H_2$ and $H_{2,Q} \le H_1$ (User 2 is strong, but
RVQ reverses the apparent order so $q(H_{2,Q}) \le q(H_1)$). -/
def RegionIIB (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionII B δ H1 H2 H2Q ∧ H1 < H2 ∧ H2Q ≤ H1

/-- Region II.C: Super Region II with $H_1 < H_{2,Q}$ and $q(H_1) = q(H_{2,Q})$ (User 2 is strong,
RVQ preserves $H_1 < H_{2,Q}$, but uniform quantization merges them). -/
def RegionIIC (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionII B δ H1 H2 H2Q ∧ H1 < H2Q ∧ uniformQuantizer B δ H1 = uniformQuantizer B δ H2Q

/-- Region II.D: Super Region II with $H_1 < H_{2,Q}$ and $q(H_1) < q(H_{2,Q})$ (User 2 is strong
and quantized user ordering is accurate). -/
def RegionIID (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionII B δ H1 H2 H2Q ∧ H1 < H2Q ∧ uniformQuantizer B δ H1 < uniformQuantizer B δ H2Q

/-- Region III.A: Super Region III with $H_2 \le H_1$ (User 1 is strong and
$q(H_1) = q(H_{2,Q}) = (2^B - 1)\delta$, accurate ordering). -/
def RegionIIIA (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionIII B δ H1 H2 H2Q ∧ H2 ≤ H1

/-- Region III.B: Super Region III with $H_1 < H_2$ and $q(H_1) = (2^B - 1)\delta$ (User 2 is
strong, but both gains saturate to $(2^B - 1)\delta$). -/
def RegionIIIB (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionIII B δ H1 H2 H2Q ∧ H1 < H2 ∧
    uniformQuantizer B δ H1 = (((2 : ℝ) ^ B) - 1) * δ

/-- Region III.C: Super Region III with $H_1 < H_2$ and $q(H_1) < (2^B - 1)\delta$ (User 2 is
strong and $q(H_1) < q(H_{2,Q}) = (2^B - 1)\delta$, accurate ordering). -/
def RegionIIIC (B : ℕ) (δ H1 H2 H2Q : ℝ) : Prop :=
  SuperRegionIII B δ H1 H2 H2Q ∧ H1 < H2 ∧
    uniformQuantizer B δ H1 < (((2 : ℝ) ^ B) - 1) * δ

private lemma superRegion_cases {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hδ : 0 < δ) (hB : 1 ≤ B) :
    SuperRegionI B δ H1 H2 H2Q ∨ SuperRegionII B δ H1 H2 H2Q ∨ SuperRegionIII B δ H1 H2 H2Q := by
  by_cases hI : SuperRegionI B δ H1 H2 H2Q
  · exact Or.inl hI
  · right
    rw [SuperRegionI, not_or] at hI
    have hq1 : δ ≤ uniformQuantizer B δ H1 :=
      (delta_le_uniformQuantizer_iff hH1 hδ hB).2 (not_lt.1 fun h ↦
        hI.1 ((uniformQuantizer_eq_zero_iff hH1 hδ hB).2 h))
    have hq2 : δ ≤ uniformQuantizer B δ H2Q :=
      (delta_le_uniformQuantizer_iff hH2Q hδ hB).2 (not_lt.1 fun h ↦
        hI.2 ((uniformQuantizer_eq_zero_iff hH2Q hδ hB).2 h))
    rcases lt_or_eq_of_le (uniformQuantizer_le_cap hδ hB H2Q) with hlt | heq
    · exact Or.inl ⟨hq1, hq2, hlt⟩
    · exact Or.inr ⟨hq1, heq⟩

/-- Every valid gain triple $(H_1, H_2, H_{2,Q})$ belongs to at least one of the eight regions. -/
theorem region_exhaustive {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hδ : 0 < δ) (hB : 1 ≤ B) :
    SuperRegionI B δ H1 H2 H2Q ∨ RegionIIA B δ H1 H2 H2Q ∨ RegionIIB B δ H1 H2 H2Q ∨
      RegionIIC B δ H1 H2 H2Q ∨ RegionIID B δ H1 H2 H2Q ∨ RegionIIIA B δ H1 H2 H2Q ∨
      RegionIIIB B δ H1 H2 H2Q ∨ RegionIIIC B δ H1 H2 H2Q := by
  rcases superRegion_cases hH1 hH2Q hδ hB with hI | hII | hIII
  · exact Or.inl hI
  · by_cases h12 : H2 ≤ H1
    · exact Or.inr (Or.inl ⟨hII, h12⟩)
    · push Not at h12
      by_cases h2q1 : H2Q ≤ H1
      · exact Or.inr (Or.inr (Or.inl ⟨hII, h12, h2q1⟩))
      · push Not at h2q1
        rcases eq_or_lt_of_le (uniformQuantizer_mono hδ hB hH1 h2q1.le) with heq | hlt
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hII, h2q1, heq⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hII, h2q1, hlt⟩))))
  · by_cases h12 : H2 ≤ H1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hIII, h12⟩)))))
    · push Not at h12
      rcases eq_or_lt_of_le (uniformQuantizer_le_cap hδ hB H1) with heq | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hIII, h12, heq⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hIII, h12, hlt⟩))))))

private lemma regionVec_apply {B : ℕ} {δ H1 H2 H2Q : ℝ} (i : Fin 8) :
    (![SuperRegionI B δ H1 H2 H2Q, RegionIIA B δ H1 H2 H2Q, RegionIIB B δ H1 H2 H2Q,
      RegionIIC B δ H1 H2 H2Q, RegionIID B δ H1 H2 H2Q, RegionIIIA B δ H1 H2 H2Q,
      RegionIIIB B δ H1 H2 H2Q, RegionIIIC B δ H1 H2 H2Q] : Fin 8 → Prop) i =
      match i with
      | ⟨0, _⟩ => SuperRegionI B δ H1 H2 H2Q
      | ⟨1, _⟩ => RegionIIA B δ H1 H2 H2Q
      | ⟨2, _⟩ => RegionIIB B δ H1 H2 H2Q
      | ⟨3, _⟩ => RegionIIC B δ H1 H2 H2Q
      | ⟨4, _⟩ => RegionIID B δ H1 H2 H2Q
      | ⟨5, _⟩ => RegionIIIA B δ H1 H2 H2Q
      | ⟨6, _⟩ => RegionIIIB B δ H1 H2 H2Q
      | ⟨7, _⟩ => RegionIIIC B δ H1 H2 H2Q := by
  fin_cases i <;> rfl

/-- Every valid gain triple $(H_1, H_2, H_{2,Q})$ satisfies one and only one of `SuperRegionI`,
`RegionIIA`, `RegionIIB`, `RegionIIC`, `RegionIID`, `RegionIIIA`, `RegionIIIB`, `RegionIIIC`. -/
theorem region_partition {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃! i : Fin 8,
      (![SuperRegionI B δ H1 H2 H2Q, RegionIIA B δ H1 H2 H2Q, RegionIIB B δ H1 H2 H2Q,
        RegionIIC B δ H1 H2 H2Q, RegionIID B δ H1 H2 H2Q, RegionIIIA B δ H1 H2 H2Q,
        RegionIIIB B δ H1 H2 H2Q, RegionIIIC B δ H1 H2 H2Q] : Fin 8 → Prop) i := by
  have hcap_pos : 0 < (((2 : ℝ) ^ B) - 1) * δ :=
    lt_of_lt_of_le hδ (delta_le_cap hδ hB)
  have hex : ∃ i : Fin 8,
      (![SuperRegionI B δ H1 H2 H2Q, RegionIIA B δ H1 H2 H2Q, RegionIIB B δ H1 H2 H2Q,
        RegionIIC B δ H1 H2 H2Q, RegionIID B δ H1 H2 H2Q, RegionIIIA B δ H1 H2 H2Q,
        RegionIIIB B δ H1 H2 H2Q, RegionIIIC B δ H1 H2 H2Q] : Fin 8 → Prop) i := by
    rcases region_exhaustive hH1 hH2Q hδ hB with h | h | h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  rw [regionVec_apply] at hk hj
  fin_cases k <;> fin_cases j <;>
    dsimp only [SuperRegionI, SuperRegionII, SuperRegionIII,
      RegionIIA, RegionIIB, RegionIIC, RegionIID,
      RegionIIIA, RegionIIIB, RegionIIIC] at hk hj <;>
    first
    | rfl
    | exfalso; rcases hk with hk | hk <;> linarith
    | exfalso; rcases hj with hj | hj <;> linarith
    | exfalso; linarith

/-- In Super Region I, `snrLoss` vanishes identically. -/
theorem snrLoss_eq_zero_of_superRegionI (P eps : ℝ) {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hI : SuperRegionI B δ H1 H2 H2Q) :
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) = 0 := by
  rw [snrLoss_def, ite_eq_right]
  rintro ⟨hmin, _, _⟩
  rcases hI with h1 | h2
  · linarith [(min_le_left (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q)).trans_eq h1]
  · linarith [(min_le_right (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q)).trans_eq h2]

/-- In Super Region I, `snrLossPos` vanishes identically. -/
theorem snrLossPos_eq_zero_of_superRegionI (P eps : ℝ) {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hI : SuperRegionI B δ H1 H2 H2Q) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) = 0 := by
  rw [snrLossPos_def, snrLoss_eq_zero_of_superRegionI P eps hI, max_self]

private lemma superRegionII_eta_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hII : SuperRegionII B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ η * H2 = H2Q ∧ δ ≤ H1 ∧
      H2 ∈ Set.Icc (δ / η) ((((2 : ℝ) ^ B) - 1) * δ / η) := by
  obtain ⟨hq1, hq2, hq2_lt⟩ := hII
  have h1_ge : δ ≤ H1 := (delta_le_uniformQuantizer_iff hH1 hδ hB).1 hq1
  have h2q_ge : δ ≤ H2Q := (delta_le_uniformQuantizer_iff hH2Q hδ hB).1 hq2
  have h2q_lt : H2Q < (((2 : ℝ) ^ B) - 1) * δ :=
    (uniformQuantizer_lt_cap_iff hH2Q hδ hB).1 hq2_lt
  have hH2Q_pos : 0 < H2Q := hδ.trans_le h2q_ge
  have hH2_pos : 0 < H2 := hH2Q_pos.trans_le hH2Q_le
  have hmul : rvqRatio H2 H2Q * H2 = H2Q := rvqRatio_mul_eq hH2Q hH2Q_le
  have hη_pos : 0 < rvqRatio H2 H2Q := by
    rw [rvqRatio_def, ite_eq_right hH2_pos.ne']
    exact div_pos hH2Q_pos hH2_pos
  refine ⟨hη_pos, hmul, h1_ge, (div_le_iff₀ hη_pos).2 (by linarith),
    (le_div_iff₀ hη_pos).2 (by linarith)⟩

private lemma superRegionIII_eta_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hIII : SuperRegionIII B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ η * H2 = H2Q ∧ δ ≤ H1 ∧
      (((2 : ℝ) ^ B) - 1) * δ / η ≤ H2 := by
  obtain ⟨hq1, hq2_eq⟩ := hIII
  have h1_ge : δ ≤ H1 := (delta_le_uniformQuantizer_iff hH1 hδ hB).1 hq1
  have h2q_ge : (((2 : ℝ) ^ B) - 1) * δ ≤ H2Q :=
    (uniformQuantizer_eq_cap_iff hH2Q hδ hB).1 hq2_eq
  have hH2Q_pos : 0 < H2Q := (lt_of_lt_of_le hδ (delta_le_cap hδ hB)).trans_le h2q_ge
  have hH2_pos : 0 < H2 := hH2Q_pos.trans_le hH2Q_le
  have hmul : rvqRatio H2 H2Q * H2 = H2Q := rvqRatio_mul_eq hH2Q hH2Q_le
  have hη_pos : 0 < rvqRatio H2 H2Q := by
    rw [rvqRatio_def, ite_eq_right hH2_pos.ne']
    exact div_pos hH2Q_pos hH2_pos
  exact ⟨hη_pos, hmul, h1_ge, (div_le_iff₀ hη_pos).2 (by linarith)⟩

/-- Geometric domain containment for Region II.A. -/
theorem regionIIA_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIIA B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ H2 ∈ Set.Icc (δ / η) ((((2 : ℝ) ^ B) - 1) * δ / η) ∧ H2 ≤ H1 := by
  obtain ⟨hη_pos, _, _, hH2_mem⟩ := superRegionII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hreg.1
  exact ⟨hη_pos, hH2_mem, hreg.2⟩

/-- Geometric domain containment for Region II.B. -/
theorem regionIIB_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIIB B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ H2 ∈ Set.Icc (δ / η) ((((2 : ℝ) ^ B) - 1) * δ / η) ∧
      H1 ∈ Set.Icc (η * H2) H2 := by
  obtain ⟨hη_pos, hmul, _, hH2_mem⟩ := superRegionII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hreg.1
  exact ⟨hη_pos, hH2_mem, ⟨hmul.le.trans hreg.2.2, hreg.2.1.le⟩⟩

/-- Geometric domain containment for Region II.C. -/
theorem regionIIC_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIIC B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧
      ((H2 ∈ Set.Icc (δ / η) (2 * δ / η) ∧ H1 ∈ Set.Icc δ (η * H2)) ∨
        (H2 ∈ Set.Icc (2 * δ / η) ((((2 : ℝ) ^ B) - 1) * δ / η) ∧
          H1 ∈ Set.Icc (η * H2 - δ) (η * H2))) := by
  obtain ⟨hII, h1_lt, hq_eq⟩ := hreg
  obtain ⟨hη_pos, hmul, h1_ge, hH2_low, hH2_high⟩ :=
    superRegionII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hII
  have habs := abs_sub_lt_of_uniformQuantizer_eq hH1 hH2Q hδ hB hq_eq (hq_eq ▸ hII.2.2)
  have hsub : rvqRatio H2 H2Q * H2 - δ ≤ H1 := by linarith [(abs_lt.1 habs).2]
  have hupper : H1 ≤ rvqRatio H2 H2Q * H2 := by linarith
  refine ⟨hη_pos, ?_⟩
  by_cases hmid : H2 ≤ 2 * δ / rvqRatio H2 H2Q
  · exact Or.inl ⟨⟨hH2_low, hmid⟩, ⟨h1_ge, hupper⟩⟩
  · push Not at hmid
    exact Or.inr ⟨⟨hmid.le, hH2_high⟩, ⟨hsub, hupper⟩⟩

/-- Geometric domain containment for Region II.D. -/
theorem regionIID_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIID B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ H1 ∈ Set.Icc δ ((((2 : ℝ) ^ B) - 1) * δ) ∧
      H2 ∈ Set.Icc (H1 / η) ((((2 : ℝ) ^ B) - 1) * δ / η) := by
  obtain ⟨hII, h1_lt, hq_lt⟩ := hreg
  obtain ⟨hη_pos, hmul, h1_ge, _, hH2_high⟩ :=
    superRegionII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hII
  have h1_lt_cap := (uniformQuantizer_lt_cap_iff hH1 hδ hB).1 (hq_lt.trans hII.2.2)
  exact ⟨hη_pos, ⟨h1_ge, h1_lt_cap.le⟩, ⟨(div_le_iff₀ hη_pos).2 (by linarith), hH2_high⟩⟩

/-- Geometric domain containment for Region III.A. -/
theorem regionIIIA_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIIIA B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ (((2 : ℝ) ^ B) - 1) * δ / η ≤ H2 ∧ H2 ≤ H1 := by
  obtain ⟨hη_pos, _, _, hH2_low⟩ := superRegionIII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hreg.1
  exact ⟨hη_pos, hH2_low, hreg.2⟩

/-- Geometric domain containment for Region III.B. -/
theorem regionIIIB_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIIIB B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ (((2 : ℝ) ^ B) - 1) * δ ≤ H1 ∧ H1 ≤ H2 ∧ (((2 : ℝ) ^ B) - 1) * δ / η ≤ H2 := by
  obtain ⟨hIII, h12, hq1_cap⟩ := hreg
  obtain ⟨hη_pos, _, _, hH2_low⟩ := superRegionIII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hIII
  exact ⟨hη_pos, (uniformQuantizer_eq_cap_iff hH1 hδ hB).1 hq1_cap, h12.le, hH2_low⟩

/-- Geometric domain containment for Region III.C. -/
theorem regionIIIC_bounds {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hreg : RegionIIIC B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    0 < η ∧ H1 ∈ Set.Icc δ ((((2 : ℝ) ^ B) - 1) * δ) ∧
      (((2 : ℝ) ^ B) - 1) * δ / η ≤ H2 := by
  obtain ⟨hIII, _, hq1_lt⟩ := hreg
  obtain ⟨hη_pos, _, h1_ge, hH2_low⟩ := superRegionIII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hIII
  exact ⟨hη_pos, ⟨h1_ge, ((uniformQuantizer_lt_cap_iff hH1 hδ hB).1 hq1_lt).le⟩, hH2_low⟩

private lemma nomaPowerFactor_sub_mul_le {P eps x q L : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hq : 0 < q) (hqx : q ≤ x)
    (heps_q : eps ≤ P * q) (hL : 0 ≤ L) :
    (nomaPowerFactor P eps x - nomaPowerFactor P eps q) * L ≤ L * (x - q) / x := by
  have hx : 0 < x := hq.trans_le hqx
  have h1 : 0 < 1 + eps := by linarith
  have heq : (nomaPowerFactor P eps x - nomaPowerFactor P eps q) * L =
      (eps * (L * (x - q))) / ((1 + eps) * P * x * q) := by
    have : (1 + eps) * P * x ≠ 0 := by positivity
    have : (1 + eps) * P * q ≠ 0 := by positivity
    rw [nomaPowerFactor_def, nomaPowerFactor_def]
    field_simp
    ring
  rw [heq]
  have hnum : eps * (L * (x - q)) ≤ ((1 + eps) * P * q) * (L * (x - q)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hL (sub_nonneg.2 hqx))
  calc
    (eps * (L * (x - q))) / ((1 + eps) * P * x * q)
      ≤ (((1 + eps) * P * q) * (L * (x - q))) / ((1 + eps) * P * x * q) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = L * (x - q) / x := by
        have hx_ne : x ≠ 0 := hx.ne'
        have hpq_ne : (1 + eps) * P * q ≠ 0 := by positivity
        field_simp

private lemma snrLoss_le_weak_of_inaccurate_strong1 {P eps H1 H2 H2Q qH1 qH2Q : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH2 : 0 ≤ H2)
    (hord_true : H1 < H2) (hord_quant : qH2Q ≤ qH1) :
    snrLoss P eps H1 H2 H2Q qH1 qH2Q ≤ H2 := by
  rw [snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨_, hq2_pos, _, _, _, _, hβH1, _, _, hβ2⟩ := nomaFeasible_bounds hP heps hfeas
    rw [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      ite_eq_right (not_le.2 hord_true), ite_eq_left hord_quant,
      ite_eq_right (not_le.2 hord_true)]
    have h1 : nomaPowerFactor P eps H1 * H2 ≤ H2 := by nlinarith
    have h2 : 0 ≤ ((1 - nomaPowerFactor P eps qH2Q) * P * qH2Q) /
        (nomaPowerFactor P eps qH2Q * P * qH2Q + 1) :=
      div_nonneg (by nlinarith) (by nlinarith)
    linarith
  · exact hH2

/-- Pointwise SNR loss upper bound in Region II.A:
$\Delta X \le (1 - \eta) H_1 + \delta \frac{H_1}{H_2}$. -/
theorem snrLoss_le_regionIIA {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIA B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
      (1 - η) * H1 + δ * (H1 / H2) := by
  intro η
  have hH2 : 0 ≤ H2 := hH2Q.trans hH2Q_le
  have hη_icc := rvqRatio_mem_Icc hH2Q hH2Q_le
  have hrhs_nonneg : 0 ≤ (1 - η) * H1 + δ * (H1 / H2) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hη_icc.2) hH1) (mul_nonneg hδ.le (div_nonneg hH1 hH2))
  rw [snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨hII, h12⟩ := hreg
    obtain ⟨hη_pos, hmul, _, hH2_low, _⟩ := superRegionII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hII
    have hH2_pos : 0 < H2 := (div_pos hδ hη_pos).trans_le hH2_low
    have hq_ord := uniformQuantizer_mono hδ hB hH2Q (hH2Q_le.trans h12)
    have hq2_le := (uniformQuantizer_le_self hH2Q hδ hB).trans hH2Q_le
    obtain ⟨_, hq2_pos, _, _, _, heps_q2, _⟩ := nomaFeasible_bounds hP heps hfeas
    have h2q_lt_cap := (uniformQuantizer_lt_cap_iff hH2Q hδ hB).1 hII.2.2
    have h2q_sub := self_sub_delta_lt_uniformQuantizer hH2Q h2q_lt_cap.le hδ
    rw [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      ite_eq_left h12, ite_eq_left hq_ord, ite_eq_left h12, ← sub_mul]
    have hstep := nomaPowerFactor_sub_mul_le hP heps hq2_pos hq2_le heps_q2 hH1
    have hdiff_le : H2 - uniformQuantizer B δ H2Q ≤ (1 - η) * H2 + δ := by
      have : H2Q = η * H2 := hmul.symm
      linarith
    have hfrac : H1 * (H2 - uniformQuantizer B δ H2Q) / H2 ≤ (1 - η) * H1 + δ * (H1 / H2) := by
      have hne : H2 ≠ 0 := hH2_pos.ne'
      rw [show (1 - η) * H1 + δ * (H1 / H2) = H1 * ((1 - η) * H2 + δ) / H2 by field_simp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le hH1) hH2_pos.le
    exact hstep.trans hfrac
  · exact hrhs_nonneg

/-- Pointwise positive-part SNR loss upper bound in Region II.A. -/
theorem snrLossPos_le_regionIIA {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIA B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
      (1 - η) * H1 + δ * (H1 / H2) :=
  max_le (snrLoss_le_regionIIA hP heps hδ hB hH1 hH2Q hH2Q_le hreg)
    (add_nonneg (mul_nonneg (sub_nonneg.2 (rvqRatio_mem_Icc hH2Q hH2Q_le).2) hH1)
      (mul_nonneg hδ.le (div_nonneg hH1 (hH2Q.trans hH2Q_le))))

/-- Pointwise SNR loss upper bound in Region II.B: $\Delta X \le H_2$. -/
theorem snrLoss_le_regionIIB {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (_hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIB B δ H1 H2 H2Q) :
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H2 :=
  snrLoss_le_weak_of_inaccurate_strong1 hP heps (hH2Q.trans hH2Q_le) hreg.2.1
    (uniformQuantizer_mono hδ hB hH2Q hreg.2.2)

/-- Pointwise positive-part SNR loss upper bound in Region II.B: $\Delta X^+ \le H_2$. -/
theorem snrLossPos_le_regionIIB {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIB B δ H1 H2 H2Q) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H2 :=
  max_le (snrLoss_le_regionIIB hP heps hδ hB hH1 hH2Q hH2Q_le hreg) (hH2Q.trans hH2Q_le)

/-- Pointwise SNR loss upper bound in Region II.C: $\Delta X \le H_2$. -/
theorem snrLoss_le_regionIIC {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (_hδ : 0 < δ) (_hB : 1 ≤ B)
    (_hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIC B δ H1 H2 H2Q) :
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H2 :=
  snrLoss_le_weak_of_inaccurate_strong1 hP heps (hH2Q.trans hH2Q_le)
    (hreg.2.1.trans_le hH2Q_le) hreg.2.2.symm.le

/-- Pointwise positive-part SNR loss upper bound in Region II.C: $\Delta X^+ \le H_2$. -/
theorem snrLossPos_le_regionIIC {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIC B δ H1 H2 H2Q) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H2 :=
  max_le (snrLoss_le_regionIIC hP heps hδ hB hH1 hH2Q hH2Q_le hreg) (hH2Q.trans hH2Q_le)

/-- Pointwise SNR loss upper bound in Region II.D:
$\Delta X \le (1 - \eta) H_2 + \delta \frac{H_2}{H_1}$. -/
theorem snrLoss_le_regionIID {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIID B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
      (1 - η) * H2 + δ * (H2 / H1) := by
  intro η
  have hH2 : 0 ≤ H2 := hH2Q.trans hH2Q_le
  have hη_icc := rvqRatio_mem_Icc hH2Q hH2Q_le
  have hrhs_nonneg : 0 ≤ (1 - η) * H2 + δ * (H2 / H1) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hη_icc.2) hH2) (mul_nonneg hδ.le (div_nonneg hH2 hH1))
  rw [snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨hII, h1_lt, hq_lt⟩ := hreg
    have h12 : H1 < H2 := h1_lt.trans_le hH2Q_le
    have hH1_pos : 0 < H1 := hδ.trans_le ((delta_le_uniformQuantizer_iff hH1 hδ hB).1 hII.1)
    have hq1_le := uniformQuantizer_le_self hH1 hδ hB
    obtain ⟨hq1_pos, _, _, _, heps_q1, _, hβH1, _⟩ := nomaFeasible_bounds hP heps hfeas
    have h1_lt_cap := (uniformQuantizer_lt_cap_iff hH1 hδ hB).1 (hq_lt.trans hII.2.2)
    have h1_sub := self_sub_delta_lt_uniformQuantizer hH1 h1_lt_cap.le hδ
    rw [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      ite_eq_right (not_le.2 h12), ite_eq_right (not_le.2 hq_lt), ite_eq_left h12]
    have hstep := nomaPowerFactor_sub_mul_le hP heps hq1_pos hq1_le heps_q1 hH2
    have hdiff_le : H1 - uniformQuantizer B δ H1 ≤ δ := by linarith
    have hfrac : H2 * (H1 - uniformQuantizer B δ H1) / H1 ≤ δ * (H2 / H1) := by
      have hne : H1 ≠ 0 := hH1_pos.ne'
      rw [show δ * (H2 / H1) = H2 * δ / H1 by field_simp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le hH2) hH1_pos.le
    have hη_mul : H2Q = η * H2 := (superRegionII_eta_bounds hH1 hH2Q hH2Q_le hδ hB hII).2.1.symm
    have h1_term : nomaPowerFactor P eps H1 * (H2 - H2Q) ≤ (1 - η) * H2 := by
      nlinarith [hβH1.2, sub_nonneg.2 hH2Q_le]
    have h2_term :
        (nomaPowerFactor P eps H1 - nomaPowerFactor P eps (uniformQuantizer B δ H1)) * H2Q ≤
          (nomaPowerFactor P eps H1 - nomaPowerFactor P eps (uniformQuantizer B δ H1)) * H2 :=
      mul_le_mul_of_nonneg_left hH2Q_le
        (sub_nonneg.2 (nomaPowerFactor_mono hP heps hq1_pos hq1_le))
    linarith
  · exact hrhs_nonneg

/-- Pointwise positive-part SNR loss upper bound in Region II.D. -/
theorem snrLossPos_le_regionIID {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIID B δ H1 H2 H2Q) :
    let η := rvqRatio H2 H2Q
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
      (1 - η) * H2 + δ * (H2 / H1) :=
  max_le (snrLoss_le_regionIID hP heps hδ hB hH1 hH2Q hH2Q_le hreg)
    (add_nonneg (mul_nonneg (sub_nonneg.2 (rvqRatio_mem_Icc hH2Q hH2Q_le).2)
      (hH2Q.trans hH2Q_le)) (mul_nonneg hδ.le (div_nonneg (hH2Q.trans hH2Q_le) hH1)))

/-- Pointwise SNR loss upper bound in Region III.A: $\Delta X \le H_1$. -/
theorem snrLoss_le_regionIIIA {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIIA B δ H1 H2 H2Q) :
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H1 := by
  rw [snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨_, h12⟩ := hreg
    have hq_ord := uniformQuantizer_mono hδ hB hH2Q (hH2Q_le.trans h12)
    obtain ⟨_, _, _, _, _, _, _, hβH2, _, hβq2⟩ := nomaFeasible_bounds hP heps hfeas
    rw [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      ite_eq_left h12, ite_eq_left hq_ord, ite_eq_left h12]
    nlinarith
  · exact hH1

/-- Pointwise positive-part SNR loss upper bound in Region III.A: $\Delta X^+ \le H_1$. -/
theorem snrLossPos_le_regionIIIA {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIIA B δ H1 H2 H2Q) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H1 :=
  max_le (snrLoss_le_regionIIIA hP heps hδ hB hH1 hH2Q hH2Q_le hreg) hH1

/-- Pointwise SNR loss upper bound in Region III.B: $\Delta X \le H_2$. -/
theorem snrLoss_le_regionIIIB {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (_hδ : 0 < δ) (_hB : 1 ≤ B)
    (_hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIIB B δ H1 H2 H2Q) :
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H2 :=
  snrLoss_le_weak_of_inaccurate_strong1 hP heps (hH2Q.trans hH2Q_le) hreg.2.1
    (by rw [hreg.1.2, hreg.2.2])

/-- Pointwise positive-part SNR loss upper bound in Region III.B: $\Delta X^+ \le H_2$. -/
theorem snrLossPos_le_regionIIIB {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIIB B δ H1 H2 H2Q) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ H2 :=
  max_le (snrLoss_le_regionIIIB hP heps hδ hB hH1 hH2Q hH2Q_le hreg) (hH2Q.trans hH2Q_le)

/-- Pointwise SNR loss upper bound in Region III.C: $\Delta X \le 2 H_2$. -/
theorem snrLoss_le_regionIIIC {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (_hδ : 0 < δ) (_hB : 1 ≤ B)
    (_hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIIC B δ H1 H2 H2Q) :
    snrLoss P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ 2 * H2 := by
  rw [snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨_, _, _, _, _, _, hβH1, _, hβq1, _⟩ := nomaFeasible_bounds hP heps hfeas
    rw [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      ite_eq_right (not_le.2 hreg.2.1),
      ite_eq_right (not_le.2 (hreg.2.2.trans_eq hreg.1.2.symm)),
      ite_eq_left hreg.2.1]
    nlinarith [hH2Q, hH2Q_le]
  · linarith [hH2Q.trans hH2Q_le]

/-- Pointwise positive-part SNR loss upper bound in Region III.C: $\Delta X^+ \le 2 H_2$. -/
theorem snrLossPos_le_regionIIIC {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hreg : RegionIIIC B δ H1 H2 H2Q) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤ 2 * H2 :=
  max_le (snrLoss_le_regionIIIC hP heps hδ hB hH1 hH2Q hH2Q_le hreg)
    (by linarith [hH2Q.trans hH2Q_le])

end Papers.arxiv_2301_13243
