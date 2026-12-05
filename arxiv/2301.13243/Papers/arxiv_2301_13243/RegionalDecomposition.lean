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

public import Papers.arxiv_2301_13243.ChannelDistributions
public import Papers.arxiv_2301_13243.IntegralBounds
public import Papers.arxiv_2301_13243.QuantizationAndNOMA
public import Papers.arxiv_2301_13243.RegionalPointwise

/-!
# Regional Decomposition, Dominated Integrability, and Fubini Bounds

This module establishes the eight-region decomposition of $\Delta X^+ = \max(\Delta X, 0)$,
proves uniform linear integrability on the product channel-gain and RVQ-efficiency law, and
provides Fubini rectangle upper-bound tools on $(0, \infty) \times (0, \infty)$ for Section IV
and Appendices A–C of Almasi and Jafarkhani (`arXiv:2301.13243v1`).

## Main declarations

* `Papers.arxiv_2301_13243.risGainMeasure`: measure induced by `risMaxGainPDF N L2 Lg`.
* `Papers.arxiv_2301_13243.regionalSnrLossPos`,
  `Papers.arxiv_2301_13243.snrLossPos_eq_superRegionII_add_superRegionIII`: regional
  decomposition of $\Delta X^+$.
* `Papers.arxiv_2301_13243.snrLossPos_le_two_mul_add`: uniform linear bound across all eight
  regions.
* `Papers.arxiv_2301_13243.setIntegral_Ioi_Ioi_rect_le`,
  `Papers.arxiv_2301_13243.setIntegral_Ioi_Ioi_rect_h1_h2_le`: Fubini product-measure
  rectangle upper bounds.

## Source correspondence

* `main.tex`:
  - Section IV.A–C and Appendices A–C (lines 243–294, 361–464).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real
open scoped ENNReal NNReal Topology

/-- Measure on $\mathbb{R}$ with density `risMaxGainPDF N L2 Lg` with respect to Lebesgue
measure. -/
def risGainMeasure (N : ℕ) (L2 Lg : ℝ) : Measure ℝ :=
  volume.withDensity (fun h ↦ ENNReal.ofReal (risMaxGainPDF N L2 Lg h))

/-- Unfolding lemma for `risGainMeasure`. -/
theorem risGainMeasure_def (N : ℕ) (L2 Lg : ℝ) :
    risGainMeasure N L2 Lg =
      volume.withDensity (fun h ↦ ENNReal.ofReal (risMaxGainPDF N L2 Lg h)) := by
  unfold risGainMeasure; rfl

/-! ### Regional Decomposition and Dominated Integrability of $\Delta X^+$ -/

/-- Regional contribution $\mathbf{1}_{\mathrm{reg}}(H_1, H_2, H_{2,Q}) \, \Delta X^+$ of the
positive-part normalized SNR loss. -/
def regionalSnrLossPos (reg : ℝ → ℝ → ℝ → Prop) (P eps : ℝ) (B : ℕ) (δ H1 H2 H2Q : ℝ) : ℝ := by
  classical
  exact if reg H1 H2 H2Q then
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q)
  else 0

theorem regionalSnrLossPos_of_pos {reg : ℝ → ℝ → ℝ → Prop} {P eps : ℝ} {B : ℕ}
    {δ H1 H2 H2Q : ℝ} (h : reg H1 H2 H2Q) :
    regionalSnrLossPos reg P eps B δ H1 H2 H2Q =
      snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) := by
  unfold regionalSnrLossPos
  exact ite_eq_left h

theorem regionalSnrLossPos_of_neg {reg : ℝ → ℝ → ℝ → Prop} {P eps : ℝ} {B : ℕ}
    {δ H1 H2 H2Q : ℝ} (h : ¬reg H1 H2 H2Q) :
    regionalSnrLossPos reg P eps B δ H1 H2 H2Q = 0 := by
  unfold regionalSnrLossPos
  exact ite_eq_right h

theorem regionalSnrLossPos_nonneg (reg : ℝ → ℝ → ℝ → Prop) (P eps : ℝ) (B : ℕ)
    (δ H1 H2 H2Q : ℝ) :
    0 ≤ regionalSnrLossPos reg P eps B δ H1 H2 H2Q := by
  by_cases h : reg H1 H2 H2Q
  · rw [regionalSnrLossPos_of_pos h, snrLossPos_def]; exact le_max_right _ _
  · rw [regionalSnrLossPos_of_neg h]

/-- Exact decomposition of $\Delta X^+$ into the eight disjoint subregions. -/
theorem snrLossPos_eq_sum_eight_regions (P eps : ℝ) {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) =
      regionalSnrLossPos (SuperRegionI B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIA B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIB B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIC B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIID B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIIA B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIIB B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIIC B δ) P eps B δ H1 H2 H2Q := by
  obtain ⟨i, hi, huniq⟩ := region_partition hH1 hH2Q hH2Q_le hδ hB
  have hnot : ∀ j : Fin 8, j ≠ i →
      ¬(![SuperRegionI B δ H1 H2 H2Q, RegionIIA B δ H1 H2 H2Q, RegionIIB B δ H1 H2 H2Q,
        RegionIIC B δ H1 H2 H2Q, RegionIID B δ H1 H2 H2Q, RegionIIIA B δ H1 H2 H2Q,
        RegionIIIB B δ H1 H2 H2Q, RegionIIIC B δ H1 H2 H2Q] : Fin 8 → Prop) j :=
    fun j hj h ↦ hj (huniq j h)
  fin_cases i
  · rw [regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hi
    rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hi
    rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hi
    rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hi
    rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hi
    rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_pos hi,
      regionalSnrLossPos_of_neg (hnot 7 (by decide))]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hi
    rw [regionalSnrLossPos_of_neg (hnot 0 (by decide)),
      regionalSnrLossPos_of_neg (hnot 1 (by decide)),
      regionalSnrLossPos_of_neg (hnot 2 (by decide)),
      regionalSnrLossPos_of_neg (hnot 3 (by decide)),
      regionalSnrLossPos_of_neg (hnot 4 (by decide)),
      regionalSnrLossPos_of_neg (hnot 5 (by decide)),
      regionalSnrLossPos_of_neg (hnot 6 (by decide)),
      regionalSnrLossPos_of_pos hi]; ring

/-- Decomposition of Super Region II's positive-part SNR loss into Subregions II.A–II.D. -/
theorem regionalSnrLossPos_superRegionII_eq (P eps : ℝ) {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B) :
    regionalSnrLossPos (SuperRegionII B δ) P eps B δ H1 H2 H2Q =
      regionalSnrLossPos (RegionIIA B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIB B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIC B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIID B δ) P eps B δ H1 H2 H2Q := by
  by_cases hII : SuperRegionII B δ H1 H2 H2Q
  · rw [regionalSnrLossPos_of_pos hII]
    by_cases h12 : H2 ≤ H1
    · have hA : RegionIIA B δ H1 H2 H2Q := ⟨hII, h12⟩
      have hB' : ¬RegionIIB B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h12) h.2.1
      have hC' : ¬RegionIIC B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h12) (h.2.1.trans_le hH2Q_le)
      have hD' : ¬RegionIID B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h12) (h.2.1.trans_le hH2Q_le)
      simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC', hD']
    · push Not at h12
      by_cases h2q1 : H2Q ≤ H1
      · have hA : ¬RegionIIA B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2) h12
        have hB' : RegionIIB B δ H1 H2 H2Q := ⟨hII, h12, h2q1⟩
        have hC' : ¬RegionIIC B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h2q1) h.2.1
        have hD' : ¬RegionIID B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h2q1) h.2.1
        simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC', hD']
      · push Not at h2q1
        rcases eq_or_lt_of_le (uniformQuantizer_mono hδ hB hH1 h2q1.le) with heq | hlt
        · have hA : ¬RegionIIA B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2) h12
          have hB' : ¬RegionIIB B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2.2) h2q1
          have hC' : RegionIIC B δ H1 H2 H2Q := ⟨hII, h2q1, heq⟩
          have hD' : ¬RegionIID B δ H1 H2 H2Q := fun h ↦ ne_of_lt h.2.2 heq
          simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC', hD']
        · have hA : ¬RegionIIA B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2) h12
          have hB' : ¬RegionIIB B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2.2) h2q1
          have hC' : ¬RegionIIC B δ H1 H2 H2Q := fun h ↦ ne_of_lt hlt h.2.2
          have hD' : RegionIID B δ H1 H2 H2Q := ⟨hII, h2q1, hlt⟩
          simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC', hD']
  · have hA : ¬RegionIIA B δ H1 H2 H2Q := fun h ↦ hII h.1
    have hB' : ¬RegionIIB B δ H1 H2 H2Q := fun h ↦ hII h.1
    have hC' : ¬RegionIIC B δ H1 H2 H2Q := fun h ↦ hII h.1
    have hD' : ¬RegionIID B δ H1 H2 H2Q := fun h ↦ hII h.1
    simp [regionalSnrLossPos_of_neg, hII, hA, hB', hC', hD']

/-- Decomposition of Super Region III's positive-part SNR loss into Subregions III.A–III.C. -/
theorem regionalSnrLossPos_superRegionIII_eq (P eps : ℝ) {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    regionalSnrLossPos (SuperRegionIII B δ) P eps B δ H1 H2 H2Q =
      regionalSnrLossPos (RegionIIIA B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIIB B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (RegionIIIC B δ) P eps B δ H1 H2 H2Q := by
  by_cases hIII : SuperRegionIII B δ H1 H2 H2Q
  · rw [regionalSnrLossPos_of_pos hIII]
    by_cases h12 : H2 ≤ H1
    · have hA : RegionIIIA B δ H1 H2 H2Q := ⟨hIII, h12⟩
      have hB' : ¬RegionIIIB B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h12) h.2.1
      have hC' : ¬RegionIIIC B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h12) h.2.1
      simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC']
    · push Not at h12
      rcases eq_or_lt_of_le (uniformQuantizer_le_cap hδ hB H1) with heq | hlt
      · have hA : ¬RegionIIIA B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2) h12
        have hB' : RegionIIIB B δ H1 H2 H2Q := ⟨hIII, h12, heq⟩
        have hC' : ¬RegionIIIC B δ H1 H2 H2Q := fun h ↦ ne_of_lt h.2.2 heq
        simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC']
      · have hA : ¬RegionIIIA B δ H1 H2 H2Q := fun h ↦ (not_lt.2 h.2) h12
        have hB' : ¬RegionIIIB B δ H1 H2 H2Q := fun h ↦ ne_of_lt hlt h.2.2
        have hC' : RegionIIIC B δ H1 H2 H2Q := ⟨hIII, h12, hlt⟩
        simp [regionalSnrLossPos_of_pos, regionalSnrLossPos_of_neg, hA, hB', hC']
  · have hA : ¬RegionIIIA B δ H1 H2 H2Q := fun h ↦ hIII h.1
    have hB' : ¬RegionIIIB B δ H1 H2 H2Q := fun h ↦ hIII h.1
    have hC' : ¬RegionIIIC B δ H1 H2 H2Q := fun h ↦ hIII h.1
    simp [regionalSnrLossPos_of_neg, hIII, hA, hB', hC']

/-- Total positive-part SNR loss equals the sum of Super Region II and Super Region III
contributions (since $\Delta X^+ = 0$ identically on Super Region I). -/
theorem snrLossPos_eq_superRegionII_add_superRegionIII (P eps : ℝ) {B : ℕ} {δ H1 H2 H2Q : ℝ}
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hδ : 0 < δ) (hB : 1 ≤ B) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) =
      regionalSnrLossPos (SuperRegionII B δ) P eps B δ H1 H2 H2Q +
      regionalSnrLossPos (SuperRegionIII B δ) P eps B δ H1 H2 H2Q := by
  rw [snrLossPos_eq_sum_eight_regions P eps hH1 hH2Q hH2Q_le hδ hB,
    regionalSnrLossPos_superRegionII_eq P eps hH1 hH2Q_le hδ hB,
    regionalSnrLossPos_superRegionIII_eq P eps hδ hB]
  have hI0 : regionalSnrLossPos (SuperRegionI B δ) P eps B δ H1 H2 H2Q = 0 := by
    by_cases hI : SuperRegionI B δ H1 H2 H2Q
    · rw [regionalSnrLossPos_of_pos hI, snrLossPos_eq_zero_of_superRegionI P eps hI]
    · exact regionalSnrLossPos_of_neg hI
  rw [hI0, zero_add]
  ring

private lemma superRegionII_eta_bounds_aux {B : ℕ} {δ H1 H2 H2Q : ℝ}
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

/-- Uniform linear upper bound $\Delta X^+ \le 2 (H_1 + H_2)$ across all eight regions. -/
theorem snrLossPos_le_two_mul_add {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) :
    snrLossPos P eps H1 H2 H2Q (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
      2 * (H1 + H2) := by
  have hH2 : 0 ≤ H2 := hH2Q.trans hH2Q_le
  rcases region_exhaustive hH1 hH2Q hδ hB with hI | hA | hB' | hC | hD | hIIIA | hIIIB | hIIIC
  · rw [snrLossPos_eq_zero_of_superRegionI P eps hI]; linarith
  · have hb := snrLossPos_le_regionIIA hP heps hδ hB hH1 hH2Q hH2Q_le hA
    obtain ⟨hη_pos, _, _, hH2_low, _⟩ :=
      superRegionII_eta_bounds_aux hH1 hH2Q hH2Q_le hδ hB hA.1
    have hη_icc := rvqRatio_mem_Icc hH2Q hH2Q_le
    have hδ_le_H2 : δ ≤ H2 := by
      have hmul_le : δ ≤ H2 * rvqRatio H2 H2Q := (div_le_iff₀ hη_pos).1 hH2_low
      nlinarith
    have hdiv : δ * (H1 / H2) ≤ H1 := by
      rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (hδ.trans_le hδ_le_H2)]
      nlinarith
    have h1η : (1 - rvqRatio H2 H2Q) * H1 ≤ H1 := by nlinarith
    linarith
  · have hb := snrLossPos_le_regionIIB hP heps hδ hB hH1 hH2Q hH2Q_le hB'
    linarith
  · have hb := snrLossPos_le_regionIIC hP heps hδ hB hH1 hH2Q hH2Q_le hC
    linarith
  · have hb := snrLossPos_le_regionIID hP heps hδ hB hH1 hH2Q hH2Q_le hD
    obtain ⟨_, _, h1_ge, _⟩ := superRegionII_eta_bounds_aux hH1 hH2Q hH2Q_le hδ hB hD.1
    have hη_icc := rvqRatio_mem_Icc hH2Q hH2Q_le
    have hdiv : δ * (H2 / H1) ≤ H2 := by
      rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (hδ.trans_le h1_ge)]
      nlinarith
    have h1η : (1 - rvqRatio H2 H2Q) * H2 ≤ H2 := by nlinarith
    linarith
  · have hb := snrLossPos_le_regionIIIA hP heps hδ hB hH1 hH2Q hH2Q_le hIIIA
    linarith
  · have hb := snrLossPos_le_regionIIIB hP heps hδ hB hH1 hH2Q hH2Q_le hIIIB
    linarith
  · have hb := snrLossPos_le_regionIIIC hP heps hδ hB hH1 hH2Q hH2Q_le hIIIC
    linarith

/-! ### Measurability and Integrability Helpers -/

private lemma measurable_uniformQuantizer (B : ℕ) (δ : ℝ) :
    Measurable (uniformQuantizer B δ) := by
  change Measurable fun x ↦ uniformQuantizer B δ x
  simp only [uniformQuantizer_def]
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  have hm_floor : Monotone (fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
    fun _ _ hab ↦ Int.cast_le.2 (Int.floor_mono hab)
  exact (hm_floor.measurable.comp (measurable_id'.div_const δ)).mul_const δ

private lemma measurable_nomaPowerFactor (P eps : ℝ) :
    Measurable (nomaPowerFactor P eps) := by
  change Measurable fun x ↦ nomaPowerFactor P eps x
  simp only [nomaPowerFactor_def]
  exact ((measurable_id'.const_mul P).sub measurable_const).div
    (measurable_id'.const_mul ((1 + eps) * P))

private lemma measurable_weakBranch (P eps : ℝ) {q : ℝ × ℝ × ℝ → ℝ} (mq : Measurable q) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      ((1 - nomaPowerFactor P eps (q p)) * P * q p) /
        (nomaPowerFactor P eps (q p) * P * q p + 1) := by
  have mβ := (measurable_nomaPowerFactor P eps).comp mq
  exact (((measurable_const.sub mβ).mul_const P).mul mq).div
    (((mβ.mul_const P).mul mq).add measurable_const)

theorem measurable_snrLossPos (P eps : ℝ) (B : ℕ) (δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      snrLossPos P eps p.1 p.2.1 (p.2.2 * p.2.1)
        (uniformQuantizer B δ p.1) (uniformQuantizer B δ (p.2.2 * p.2.1)) := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have mη : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have mq1 : Measurable fun p : ℝ × ℝ × ℝ ↦ uniformQuantizer B δ p.1 :=
    (measurable_uniformQuantizer B δ).comp mh1
  have mq2 : Measurable fun p : ℝ × ℝ × ℝ ↦ uniformQuantizer B δ (p.2.2 * p.2.1) :=
    (measurable_uniformQuantizer B δ).comp (mη.mul mh2)
  have mβ := measurable_nomaPowerFactor P eps
  have mX : Measurable fun p : ℝ × ℝ × ℝ ↦ strongUserSNR P eps p.1 p.2.1 := by
    simp only [strongUserSNR_def]
    exact Measurable.ite (measurableSet_le mh2 mh1)
      ((mβ.comp mh2).mul mh1) ((mβ.comp mh1).mul mh2)
  have mXq : Measurable fun p : ℝ × ℝ × ℝ ↦
      rawQuantizedStrongUserSNR P eps p.1 p.2.1 (p.2.2 * p.2.1)
        (uniformQuantizer B δ p.1) (uniformQuantizer B δ (p.2.2 * p.2.1)) := by
    simp only [rawQuantizedStrongUserSNR_def]
    refine Measurable.ite (measurableSet_le mq2 mq1) ?_ ?_
    · exact Measurable.ite (measurableSet_le mh2 mh1) ((mβ.comp mq2).mul mh1)
        (measurable_weakBranch P eps mq2)
    · exact Measurable.ite (measurableSet_lt mh1 mh2) ((mβ.comp mq1).mul (mη.mul mh2))
        (measurable_weakBranch P eps mq1)
  have mfeas : MeasurableSet {p : ℝ × ℝ × ℝ |
      nomaFeasible P eps p.1 p.2.1 (uniformQuantizer B δ p.1)
        (uniformQuantizer B δ (p.2.2 * p.2.1))} := by
    simp only [nomaFeasible_def]
    exact (measurableSet_lt measurable_const (mq1.min mq2)).inter
      ((measurableSet_le measurable_const ((mh1.min mh2).const_mul P)).inter
        (measurableSet_le measurable_const ((mq1.min mq2).const_mul P)))
  simp only [snrLossPos_def, snrLoss_def, rawSnrLoss_def]
  exact (Measurable.ite mfeas (mX.sub mXq) measurable_const).max measurable_const

theorem measurable_regionalSnrLossPos {reg : ℝ → ℝ → ℝ → Prop} (P eps : ℝ) (B : ℕ) (δ : ℝ)
    (hreg : MeasurableSet {p : ℝ × ℝ × ℝ | reg p.1 p.2.1 (p.2.2 * p.2.1)}) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      regionalSnrLossPos reg P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) := by
  unfold regionalSnrLossPos
  exact Measurable.ite hreg (measurable_snrLossPos P eps B δ) measurable_const

theorem measurable_rateLoss (P eps : ℝ) (B : ℕ) (δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      rateLoss P eps p.1 p.2.1 (p.2.2 * p.2.1)
        (uniformQuantizer B δ p.1) (uniformQuantizer B δ (p.2.2 * p.2.1)) := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have mη : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have mq1 : Measurable fun p : ℝ × ℝ × ℝ ↦ uniformQuantizer B δ p.1 :=
    (measurable_uniformQuantizer B δ).comp mh1
  have mq2 : Measurable fun p : ℝ × ℝ × ℝ ↦ uniformQuantizer B δ (p.2.2 * p.2.1) :=
    (measurable_uniformQuantizer B δ).comp (mη.mul mh2)
  have mβ := measurable_nomaPowerFactor P eps
  have mX : Measurable fun p : ℝ × ℝ × ℝ ↦ strongUserSNR P eps p.1 p.2.1 := by
    simp only [strongUserSNR_def]
    exact Measurable.ite (measurableSet_le mh2 mh1)
      ((mβ.comp mh2).mul mh1) ((mβ.comp mh1).mul mh2)
  have mXq : Measurable fun p : ℝ × ℝ × ℝ ↦
      rawQuantizedStrongUserSNR P eps p.1 p.2.1 (p.2.2 * p.2.1)
        (uniformQuantizer B δ p.1) (uniformQuantizer B δ (p.2.2 * p.2.1)) := by
    simp only [rawQuantizedStrongUserSNR_def]
    refine Measurable.ite (measurableSet_le mq2 mq1) ?_ ?_
    · exact Measurable.ite (measurableSet_le mh2 mh1) ((mβ.comp mq2).mul mh1)
        (measurable_weakBranch P eps mq2)
    · exact Measurable.ite (measurableSet_lt mh1 mh2) ((mβ.comp mq1).mul (mη.mul mh2))
        (measurable_weakBranch P eps mq1)
  have mfeas : MeasurableSet {p : ℝ × ℝ × ℝ |
      nomaFeasible P eps p.1 p.2.1 (uniformQuantizer B δ p.1)
        (uniformQuantizer B δ (p.2.2 * p.2.1))} := by
    simp only [nomaFeasible_def]
    exact (measurableSet_lt measurable_const (mq1.min mq2)).inter
      ((measurableSet_le measurable_const ((mh1.min mh2).const_mul P)).inter
        (measurableSet_le measurable_const ((mq1.min mq2).const_mul P)))
  simp only [rateLoss_def]
  refine Measurable.ite mfeas ?_ measurable_const
  exact ((Real.measurable_log.comp (measurable_const.add (mX.const_mul P))).div_const _).sub
    ((Real.measurable_log.comp (measurable_const.add (mXq.const_mul P))).div_const _)

theorem measurableSet_superRegionII (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | SuperRegionII B δ p.1 p.2.1 (p.2.2 * p.2.1)} := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have mη : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have mq1 := (measurable_uniformQuantizer B δ).comp mh1
  have mq2 := (measurable_uniformQuantizer B δ).comp (mη.mul mh2)
  exact (measurableSet_le measurable_const mq1).inter
    ((measurableSet_le measurable_const mq2).inter (measurableSet_lt mq2 measurable_const))

theorem measurableSet_superRegionIII (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | SuperRegionIII B δ p.1 p.2.1 (p.2.2 * p.2.1)} := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have mη : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have mq1 := (measurable_uniformQuantizer B δ).comp mh1
  have mq2 := (measurable_uniformQuantizer B δ).comp (mη.mul mh2)
  exact (measurableSet_le measurable_const mq1).inter (measurableSet_eq_fun mq2 measurable_const)

theorem measurableSet_regionIIA (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIIA B δ p.1 p.2.1 (p.2.2 * p.2.1)} :=
  (measurableSet_superRegionII B δ).inter
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)

theorem measurableSet_regionIIB (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIIB B δ p.1 p.2.1 (p.2.2 * p.2.1)} :=
  (measurableSet_superRegionII B δ).inter
    ((measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le
        ((measurable_snd.comp measurable_snd).mul (measurable_fst.comp measurable_snd))
        measurable_fst))

theorem measurableSet_regionIIC (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIIC B δ p.1 p.2.1 (p.2.2 * p.2.1)} := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have mη : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  exact (measurableSet_superRegionII B δ).inter
    ((measurableSet_lt mh1 (mη.mul mh2)).inter
      (measurableSet_eq_fun ((measurable_uniformQuantizer B δ).comp mh1)
        ((measurable_uniformQuantizer B δ).comp (mη.mul mh2))))

theorem measurableSet_regionIID (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIID B δ p.1 p.2.1 (p.2.2 * p.2.1)} := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have mη : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  exact (measurableSet_superRegionII B δ).inter
    ((measurableSet_lt mh1 (mη.mul mh2)).inter
      (measurableSet_lt ((measurable_uniformQuantizer B δ).comp mh1)
        ((measurable_uniformQuantizer B δ).comp (mη.mul mh2))))

theorem measurableSet_regionIIIA (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIIIA B δ p.1 p.2.1 (p.2.2 * p.2.1)} :=
  (measurableSet_superRegionIII B δ).inter
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)

theorem measurableSet_regionIIIB (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIIIB B δ p.1 p.2.1 (p.2.2 * p.2.1)} := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  exact (measurableSet_superRegionIII B δ).inter
    ((measurableSet_lt mh1 mh2).inter
      (measurableSet_eq_fun ((measurable_uniformQuantizer B δ).comp mh1) measurable_const))

theorem measurableSet_regionIIIC (B : ℕ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | RegionIIIC B δ p.1 p.2.1 (p.2.2 * p.2.1)} := by
  have mh1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mh2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  exact (measurableSet_superRegionIII B δ).inter
    ((measurableSet_lt mh1 mh2).inter
      (measurableSet_lt ((measurable_uniformQuantizer B δ).comp mh1) measurable_const))

theorem le_two_pow_sub_one_mul_delta {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    δ ≤ (((2 : ℝ) ^ B) - 1) * δ := by
  have : (2 : ℝ) ≤ (2 : ℝ) ^ B := (pow_one 2).symm.trans_le (pow_le_pow_right₀ (by norm_num) hB)
  nlinarith

private lemma integrableOn_Ioi_zero_pow_mul_risMaxGainPDF {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (p : ℕ) :
    IntegrableOn (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_
    (integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg zero_lt_one p)
  have h := integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg zero_le_one (p := (p : ℤ))
    (by omega)
  exact IntegrableOn.congr_fun h (fun _ _ ↦ by rw [zpow_natCast]) measurableSet_Ioc

theorem isFiniteMeasure_risGainMeasure {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    IsFiniteMeasure (risGainMeasure N L2 Lg) := by
  have hint0 : IntegrableOn (risMaxGainPDF N L2 Lg) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 0
  have hint_vol : Integrable (risMaxGainPDF N L2 Lg) volume := by
    have heq : risMaxGainPDF N L2 Lg = (Set.Ioi (0 : ℝ)).indicator (risMaxGainPDF N L2 Lg) := by
      funext x
      rw [Set.indicator_apply]
      split_ifs with hx
      · rfl
      · exact risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hx)
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hint0
  unfold risGainMeasure
  rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_vol (ae_of_all _ (risMaxGainPDF_nonneg N hL2 hLg))]
  exact ENNReal.ofReal_lt_top

private lemma ae_pos_risGainMeasure (L2 Lg : ℝ) (N : ℕ) :
    ∀ᵐ h2 ∂(risGainMeasure N L2 Lg), 0 < h2 := by
  unfold risGainMeasure
  rw [ae_withDensity_iff (measurable_risMaxGainPDF N L2 Lg).ennreal_ofReal]
  filter_upwards with h2 hpos
  by_contra hle; push Not at hle
  rw [risMaxGainPDF_of_nonpos N L2 Lg hle, ENNReal.ofReal_zero] at hpos
  exact hpos rfl

private lemma integrable_fst_expMeasure {L1 : ℝ} (hL1 : 0 < L1) :
    Integrable (fun h1 : ℝ ↦ h1) (expMeasure (1 / L1)) := by
  simpa using TauCeti.Probability.integrable_pow_expMeasure (r := 1 / L1) (by positivity) 1

private lemma integrable_id_risGainMeasure {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    Integrable (fun h2 : ℝ ↦ h2) (risGainMeasure N L2 Lg) := by
  unfold risGainMeasure
  rw [integrable_withDensity_iff
    (measurable_risMaxGainPDF N L2 Lg).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦ x * (ENNReal.ofReal (risMaxGainPDF N L2 Lg x)).toReal) =
      (Set.Ioi (0 : ℝ)).indicator (fun h : ℝ ↦ h ^ 1 * risMaxGainPDF N L2 Lg h) := by
    funext x
    rw [ENNReal.toReal_ofReal (risMaxGainPDF_nonneg N hL2 hLg x), Set.indicator_apply]
    split_ifs with hx
    · rw [pow_one]
    · rw [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hx), mul_zero]
  rw [hcongr]
  exact (integrable_indicator_iff measurableSet_Ioi).2
    (integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 1)

private lemma integrable_dom_prod12 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg) :
    Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 + p.2))
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)) := by
  have : IsProbabilityMeasure (expMeasure (1 / L1)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  exact (((integrable_fst_expMeasure hL1).comp_fst (ν := risGainMeasure N L2 Lg)).add
    ((integrable_id_risGainMeasure hN hNeven hL2 hLg).comp_snd
      (μ := expMeasure (1 / L1)))).const_mul 2

theorem integrable_dom_triple {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (μη : Measure ℝ) [IsProbabilityMeasure μη] :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ 2 * (p.1 + p.2.1))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) := by
  have : IsProbabilityMeasure (expMeasure (1 / L1)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  exact (((integrable_fst_expMeasure hL1).comp_fst (ν := (risGainMeasure N L2 Lg).prod μη)).add
    (((integrable_id_risGainMeasure hN hNeven hL2 hLg).comp_fst (ν := μη)).comp_snd
      (μ := expMeasure (1 / L1)))).const_mul 2

private lemma ae_pos_prod12 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg : ℝ} (L1 : ℝ) (hL2 : 0 < L2) (hLg : 0 < Lg) :
    ∀ᵐ p ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)), 0 < p.1 ∧ 0 < p.2 := by
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  exact (Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_expMeasure (1 / L1))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_risGainMeasure L2 Lg N))

theorem ae_pos_triple {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg : ℝ} (L1 : ℝ) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {μη : Measure ℝ}
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1) :
    ∀ᵐ p ∂((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)),
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1 := by
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  have ha1 := Measure.quasiMeasurePreserving_fst (μ := expMeasure (1 / L1))
    (ν := (risGainMeasure N L2 Lg).prod μη) |>.ae (TauCeti.Probability.ae_pos_expMeasure (1 / L1))
  have ha23 := Measure.quasiMeasurePreserving_snd (μ := expMeasure (1 / L1))
    (ν := (risGainMeasure N L2 Lg).prod μη) |>.ae
    ((Measure.quasiMeasurePreserving_fst.ae (ae_pos_risGainMeasure L2 Lg N)).and
      (Measure.quasiMeasurePreserving_snd.ae hη_supp))
  filter_upwards [ha1, ha23] with p hp1 hp23
  exact ⟨hp1, hp23.1, hp23.2.1, hp23.2.2⟩

theorem measurable_regional_uncurry (P eps : ℝ) (B : ℕ) (δ η : ℝ)
    {reg : ℝ → ℝ → ℝ → Prop}
    (hreg : MeasurableSet {p : ℝ × ℝ × ℝ | reg p.1 p.2.1 (p.2.2 * p.2.1)}) :
    Measurable (Function.uncurry fun h1 h2 : ℝ ↦
      regionalSnrLossPos reg P eps B δ h1 h2 (η * h2)) := by
  have hemb : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.2, η)) := by fun_prop
  unfold Function.uncurry regionalSnrLossPos
  exact Measurable.ite (hemb hreg) ((measurable_snrLossPos P eps B δ).comp hemb) measurable_const

theorem integrable_regional_prod12 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    {reg : ℝ → ℝ → ℝ → Prop}
    (hreg : MeasurableSet {p : ℝ × ℝ × ℝ | reg p.1 p.2.1 (p.2.2 * p.2.1)}) :
    Integrable (fun p : ℝ × ℝ ↦ regionalSnrLossPos reg P eps B δ p.1 p.2 (η * p.2))
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)) := by
  refine (integrable_dom_prod12 hN hNeven hL1 hL2 hLg).mono'
    (measurable_regional_uncurry P eps B δ η hreg).aestronglyMeasurable ?_
  filter_upwards [ae_pos_prod12 hN hNeven L1 hL2 hLg] with p ⟨hp1, hp2⟩
  rw [Real.norm_of_nonneg (regionalSnrLossPos_nonneg _ _ _ _ _ _ _ _)]
  by_cases hr : reg p.1 p.2 (η * p.2)
  · rw [regionalSnrLossPos_of_pos hr]
    exact snrLossPos_le_two_mul_add hP heps hδ hB hp1.le (by positivity)
      (mul_le_of_le_one_left hp2.le hη1)
  · rw [regionalSnrLossPos_of_neg hr]; positivity

theorem integrable_regional_triple {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    {reg : ℝ → ℝ → ℝ → Prop}
    (hreg : MeasurableSet {p : ℝ × ℝ × ℝ | reg p.1 p.2.1 (p.2.2 * p.2.1)}) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦
        regionalSnrLossPos reg P eps B δ p.1 p.2.1 (p.2.2 * p.2.1))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) := by
  have hmeas : Measurable fun p : ℝ × ℝ × ℝ ↦
      regionalSnrLossPos reg P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) := by
    unfold regionalSnrLossPos
    exact Measurable.ite hreg (measurable_snrLossPos P eps B δ) measurable_const
  refine (integrable_dom_triple hN hNeven hL1 hL2 hLg μη).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_pos_triple hN hNeven L1 hL2 hLg hη_supp] with p ⟨hp1, hp2, _, hpη1⟩
  rw [Real.norm_of_nonneg (regionalSnrLossPos_nonneg _ _ _ _ _ _ _ _)]
  by_cases hr : reg p.1 p.2.1 (p.2.2 * p.2.1)
  · rw [regionalSnrLossPos_of_pos hr]
    exact snrLossPos_le_two_mul_add hP heps hδ hB hp1.le (by positivity)
      (mul_le_of_le_one_left hp2.le hpη1)
  · rw [regionalSnrLossPos_of_neg hr]; positivity

/-! ### Fubini Reduction Helpers on $(0, \infty) \times (0, \infty)$ -/

private lemma integral_prod_exp_ris_eq_h2_h1 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ}
    (hg_int : Integrable (Function.uncurry g)
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) :
    (∫ p : ℝ × ℝ, g p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) =
      ∫ h2 in Set.Ioi (0 : ℝ), ∫ h1 in Set.Ioi (0 : ℝ),
        g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2 := by
  have hr : 0 < 1 / L1 := by positivity
  have : IsProbabilityMeasure (expMeasure (1 / L1)) := isProbabilityMeasure_expMeasure hr
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  change (∫ z : ℝ × ℝ, Function.uncurry g z
    ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) = _
  rw [integral_prod (Function.uncurry g) hg_int]
  dsimp only [Function.uncurry]
  rw [integral_integral_swap hg_int]
  have hinner : ∀ h2 : ℝ, (∫ h1 : ℝ, g h1 h2 ∂(expMeasure (1 / L1))) =
      ∫ h1 in Set.Ioi (0 : ℝ), g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) := fun h2 ↦ by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
    exact setIntegral_congr_fun measurableSet_Ioi fun h1 _ ↦ by
      rw [smul_eq_mul]
      have he : -(1 / L1 * h1) = -h1 / L1 := by ring
      rw [he, mul_comm]
  unfold risGainMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_risMaxGainPDF N L2 Lg).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1; funext h2
  rw [ENNReal.toReal_ofReal (risMaxGainPDF_nonneg N hL2 hLg h2), smul_eq_mul, Set.indicator_apply]
  split_ifs with hh2
  · rw [hinner h2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun h1 _ ↦ by ring
  · rw [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh2), zero_mul]

private lemma integral_prod_exp_ris_eq_h1_h2 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ}
    (hg_int : Integrable (Function.uncurry g)
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) :
    (∫ p : ℝ × ℝ, g p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) =
      ∫ h1 in Set.Ioi (0 : ℝ), ∫ h2 in Set.Ioi (0 : ℝ),
        g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2 := by
  have hr : 0 < 1 / L1 := by positivity
  have : IsProbabilityMeasure (expMeasure (1 / L1)) := isProbabilityMeasure_expMeasure hr
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  change (∫ z : ℝ × ℝ, Function.uncurry g z
    ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) = _
  rw [integral_prod (Function.uncurry g) hg_int]
  dsimp only [Function.uncurry]
  have hinner : ∀ h1 : ℝ, (∫ h2 : ℝ, g h1 h2 ∂(risGainMeasure N L2 Lg)) =
      ∫ h2 in Set.Ioi (0 : ℝ), g h1 h2 * risMaxGainPDF N L2 Lg h2 := fun h1 ↦ by
    unfold risGainMeasure
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_risMaxGainPDF N L2 Lg).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator measurableSet_Ioi]
    congr 1; funext h2
    rw [ENNReal.toReal_ofReal (risMaxGainPDF_nonneg N hL2 hLg h2), smul_eq_mul, Set.indicator_apply]
    split_ifs with hh2
    · ring
    · rw [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh2), zero_mul]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  refine setIntegral_congr_fun measurableSet_Ioi fun h1 _ ↦ ?_
  rw [smul_eq_mul, hinner h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun h2 _ ↦ ?_
  have he : -(1 / L1 * h1) = -h1 / L1 := by ring
  rw [he]; ring

private lemma integrableOn_Ioi_g_f1_f2 (N : ℕ)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ h1 h2, 0 < h1 → 0 < h2 → 0 ≤ g h1 h2)
    (hg_dom : ∀ h1 h2, 0 < h1 → 0 < h2 → g h1 h2 ≤ 2 * (h1 + h2)) {h2 : ℝ} (hh2 : 0 < h2) :
    IntegrableOn (fun h1 : ℝ ↦ g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
      risMaxGainPDF N L2 Lg h2) (Set.Ioi 0) := by
  let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
  let f2 : ℝ := risMaxGainPDF N L2 Lg h2
  have hf2 : 0 ≤ f2 := risMaxGainPDF_nonneg N hL2 hLg h2
  have hdom : IntegrableOn (fun h1 : ℝ ↦ (2 * f2) * (h1 * f1 h1) + (2 * h2 * f2) * f1 h1)
      (Set.Ioi 0) :=
    ((integrableOn_Ioi_mul_exp_pdf hL1 le_rfl).const_mul (2 * f2)).add
      ((integrableOn_exp_pdf_Ioi hL1 0).const_mul (2 * h2 * f2))
  have hm : Measurable (fun h1 : ℝ ↦ g h1 h2 * f1 h1 * f2) :=
    ((hg_meas.comp (measurable_id.prodMk measurable_const)).mul
      (by dsimp [f1]; fun_prop)).mul_const _
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
  have hf1 : 0 ≤ f1 h1 := by dsimp [f1]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hg_nn h1 h2 hh1 hh2) hf1) hf2)]
  calc g h1 h2 * f1 h1 * f2 ≤ (2 * (h1 + h2)) * f1 h1 * f2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_dom h1 h2 hh1 hh2) hf1) hf2
    _ = (2 * f2) * (h1 * f1 h1) + (2 * h2 * f2) * f1 h1 := by ring

private lemma integrableOn_Ioi_outer_g_f1_f2 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ h1 h2, 0 < h1 → 0 < h2 → 0 ≤ g h1 h2)
    (hg_dom : ∀ h1 h2, 0 < h1 → 0 < h2 → g h1 h2 ≤ 2 * (h1 + h2)) :
    IntegrableOn (fun h2 : ℝ ↦ ∫ h1 in Set.Ioi (0 : ℝ),
      g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) (Set.Ioi 0) := by
  let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
  let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
  have hdom : IntegrableOn (fun h2 : ℝ ↦ (2 * L1) * (h2 ^ 0 * f2 h2) + 2 * (h2 ^ 1 * f2 h2))
      (Set.Ioi 0) :=
    ((integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 0).const_mul (2 * L1)).add
      ((integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 1).const_mul 2)
  have hm : AEStronglyMeasurable
      (fun h2 : ℝ ↦ ∫ h1 in Set.Ioi (0 : ℝ), g h1 h2 * f1 h1 * f2 h2)
      (volume.restrict (Set.Ioi 0)) := by
    have hm2 : Measurable (Function.uncurry fun h2 h1 : ℝ ↦ g h1 h2 * f1 h1 * f2 h2) :=
      ((hg_meas.comp (measurable_snd.prodMk measurable_fst)).mul
        ((by dsimp [f1]; fun_prop : Measurable f1).comp measurable_snd)).mul
        ((measurable_risMaxGainPDF N L2 Lg).comp measurable_fst)
    exact hm2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : 0 < h2)
  have hf2 : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
  have hinner_nn : 0 ≤ ∫ h1 in Set.Ioi (0 : ℝ), g h1 h2 * f1 h1 * f2 h2 :=
    setIntegral_nonneg measurableSet_Ioi fun h1 (hh1 : 0 < h1) ↦
      mul_nonneg (mul_nonneg (hg_nn h1 h2 hh1 hh2) (by dsimp [f1]; positivity)) hf2
  rw [Real.norm_of_nonneg hinner_nn]
  have h1_int := integrableOn_Ioi_mul_exp_pdf hL1 le_rfl
  have h0_int := integrableOn_exp_pdf_Ioi hL1 0
  calc (∫ h1 in Set.Ioi (0 : ℝ), g h1 h2 * f1 h1 * f2 h2)
      ≤ ∫ h1 in Set.Ioi (0 : ℝ), ((2 * f2 h2) * (h1 * f1 h1) + (2 * h2 * f2 h2) * f1 h1) := by
        refine setIntegral_mono_on
          (integrableOn_Ioi_g_f1_f2 N hL1 hL2 hLg hg_meas hg_nn hg_dom hh2)
          ((h1_int.const_mul (2 * f2 h2)).add (h0_int.const_mul (2 * h2 * f2 h2)))
          measurableSet_Ioi fun h1 (hh1 : 0 < h1) ↦ ?_
        have hf1 : 0 ≤ f1 h1 := by dsimp [f1]; positivity
        calc g h1 h2 * f1 h1 * f2 h2 ≤ (2 * (h1 + h2)) * f1 h1 * f2 h2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_dom h1 h2 hh1 hh2) hf1) hf2
          _ = (2 * f2 h2) * (h1 * f1 h1) + (2 * h2 * f2 h2) * f1 h1 := by ring
    _ = (2 * L1) * (h2 ^ 0 * f2 h2) + 2 * (h2 ^ 1 * f2 h2) := by
        rw [integral_add (h1_int.const_mul (2 * f2 h2)) (h0_int.const_mul (2 * h2 * f2 h2)),
          integral_const_mul, integral_const_mul,
          integral_Ioi_mul_exp_pdf hL1 le_rfl, integral_Ioi_exp_pdf hL1 le_rfl]
        norm_num; ring

theorem setIntegral_Ioi_Ioi_rect_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ} (bound : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_int : Integrable (Function.uncurry g)
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
    (hg_nn : ∀ h1 h2, 0 < h1 → 0 < h2 → 0 ≤ g h1 h2)
    (hg_dom : ∀ h1 h2, 0 < h1 → 0 < h2 → g h1 h2 ≤ 2 * (h1 + h2))
    {s2 : Set ℝ} (hs2 : MeasurableSet s2) (hs2_sub : s2 ⊆ Set.Ioi 0)
    {s1 : ℝ → Set ℝ} (hs1 : ∀ h2 ∈ s2, MeasurableSet (s1 h2))
    (hs1_sub : ∀ h2 ∈ s2, s1 h2 ⊆ Set.Ioi 0)
    (hdom_out : ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h2 ∉ s2 →
      ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), g h1 h2 = 0)
    (hdom_in : ∀ h2 ∈ s2,
      ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        g h1 h2 ≤ (s1 h2).indicator (fun h1 ↦ bound h1 h2) h1)
    (hb_inner : ∀ h2 ∈ s2,
      IntegrableOn (fun h1 : ℝ ↦ bound h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
        risMaxGainPDF N L2 Lg h2) (s1 h2))
    (hb_outer : IntegrableOn (fun h2 : ℝ ↦ ∫ h1 in s1 h2,
      bound h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) s2) :
    (∫ p : ℝ × ℝ, g p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) ≤
      ∫ h2 in s2, ∫ h1 in s1 h2,
        bound h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2 := by
  let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
  let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
  rw [integral_prod_exp_ris_eq_h2_h1 hN hNeven hL1 hL2 hLg hg_int,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator hs2]
  refine integral_mono_ae
    ((integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_Ioi_outer_g_f1_f2 hN hNeven hL1 hL2 hLg hg_meas hg_nn hg_dom))
    ((integrable_indicator_iff hs2).2 hb_outer) ?_
  have hdom_out' : ∀ᵐ h2 : ℝ, h2 ∈ Set.Ioi (0 : ℝ) → h2 ∉ s2 →
      ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), g h1 h2 = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).1 hdom_out
  filter_upwards [hdom_out'] with h2 hout
  by_cases hh2_pos : h2 ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hh2_pos]
    by_cases hh2_s2 : h2 ∈ s2
    · rw [Set.indicator_of_mem hh2_s2]
      have h1_int := integrableOn_Ioi_g_f1_f2 N hL1 hL2 hLg hg_meas hg_nn hg_dom hh2_pos
      have hb_ind : Integrable (fun h1 : ℝ ↦ (s1 h2).indicator (fun h1 ↦
          bound h1 h2 * f1 h1 * f2 h2) h1) (volume.restrict (Set.Ioi 0)) := by
        rw [integrable_indicator_iff (hs1 h2 hh2_s2)]
        unfold IntegrableOn
        rw [Measure.restrict_restrict (hs1 h2 hh2_s2), inter_eq_left.2 (hs1_sub h2 hh2_s2)]
        exact hb_inner h2 hh2_s2
      refine (integral_mono_ae h1_int hb_ind ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdom_in h2 hh2_s2] with h1
          (hh1 : 0 < h1) hd
        have hf1 : 0 ≤ f1 h1 := by dsimp [f1]; positivity
        have hf2 : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
        by_cases hs : h1 ∈ s1 h2
        · rw [Set.indicator_of_mem hs] at hd ⊢
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hf1) hf2
        · rw [Set.indicator_of_notMem hs] at hd ⊢
          have heq0 : g h1 h2 = 0 := le_antisymm hd (hg_nn h1 h2 hh1 hh2_pos)
          simp [heq0]
      · rw [integral_indicator (hs1 h2 hh2_s2), Measure.restrict_restrict (hs1 h2 hh2_s2),
          inter_eq_left.2 (hs1_sub h2 hh2_s2)]
    · rw [Set.indicator_of_notMem hh2_s2]
      refine (integral_eq_zero_of_ae ?_).le
      filter_upwards [hout hh2_pos hh2_s2] with h1 hz
      simp [hz]
  · rw [Set.indicator_of_notMem hh2_pos, Set.indicator_of_notMem (fun h ↦ hh2_pos (hs2_sub h))]

private lemma integrableOn_Ioi_g_f1_f2_h2 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ h1 h2, 0 < h1 → 0 < h2 → 0 ≤ g h1 h2)
    (hg_dom : ∀ h1 h2, 0 < h1 → 0 < h2 → g h1 h2 ≤ 2 * (h1 + h2)) {h1 : ℝ} (hh1 : 0 < h1) :
    IntegrableOn (fun h2 : ℝ ↦ g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
      risMaxGainPDF N L2 Lg h2) (Set.Ioi 0) := by
  let f1 : ℝ := (1 / L1) * Real.exp (-h1 / L1)
  let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
  have hf1 : 0 ≤ f1 := by dsimp [f1]; positivity
  have hdom : IntegrableOn (fun h2 : ℝ ↦ (2 * h1 * f1) * (h2 ^ 0 * f2 h2) +
      (2 * f1) * (h2 ^ 1 * f2 h2)) (Set.Ioi 0) :=
    ((integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 0).const_mul (2 * h1 * f1)).add
      ((integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 1).const_mul (2 * f1))
  have hm : Measurable (fun h2 : ℝ ↦ g h1 h2 * f1 * f2 h2) :=
    ((hg_meas.comp (measurable_const.prodMk measurable_id)).mul_const f1).mul
      (measurable_risMaxGainPDF N L2 Lg)
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : 0 < h2)
  have hf2 : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hg_nn h1 h2 hh1 hh2) hf1) hf2)]
  calc g h1 h2 * f1 * f2 h2 ≤ (2 * (h1 + h2)) * f1 * f2 h2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_dom h1 h2 hh1 hh2) hf1) hf2
    _ = (2 * h1 * f1) * (h2 ^ 0 * f2 h2) + (2 * f1) * (h2 ^ 1 * f2 h2) := by
        simp only [pow_zero, one_mul, pow_one]; ring

private lemma integrableOn_Ioi_outer_g_f1_f2_h1 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ h1 h2, 0 < h1 → 0 < h2 → 0 ≤ g h1 h2)
    (hg_dom : ∀ h1 h2, 0 < h1 → 0 < h2 → g h1 h2 ≤ 2 * (h1 + h2)) :
    IntegrableOn (fun h1 : ℝ ↦ ∫ h2 in Set.Ioi (0 : ℝ),
      g h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) (Set.Ioi 0) := by
  let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
  let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
  let C0 : ℝ := ∫ h2 in Set.Ioi (0 : ℝ), h2 ^ 0 * f2 h2
  let C1 : ℝ := ∫ h2 in Set.Ioi (0 : ℝ), h2 ^ 1 * f2 h2
  have h0_int := integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 0
  have h1_int := integrableOn_Ioi_zero_pow_mul_risMaxGainPDF hN hNeven hL2 hLg 1
  have hdom : IntegrableOn (fun h1 : ℝ ↦ (2 * C0) * (h1 * f1 h1) + (2 * C1) * f1 h1) (Set.Ioi 0) :=
    ((integrableOn_Ioi_mul_exp_pdf hL1 le_rfl).const_mul (2 * C0)).add
      ((integrableOn_exp_pdf_Ioi hL1 0).const_mul (2 * C1))
  have hm : AEStronglyMeasurable
      (fun h1 : ℝ ↦ ∫ h2 in Set.Ioi (0 : ℝ), g h1 h2 * f1 h1 * f2 h2)
      (volume.restrict (Set.Ioi 0)) := by
    have hm2 : Measurable (Function.uncurry fun h1 h2 : ℝ ↦ g h1 h2 * f1 h1 * f2 h2) :=
      (hg_meas.mul ((by dsimp [f1]; fun_prop : Measurable f1).comp measurable_fst)).mul
        ((measurable_risMaxGainPDF N L2 Lg).comp measurable_snd)
    exact hm2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
  have hf1 : 0 ≤ f1 h1 := by dsimp [f1]; positivity
  have hinner_nn : 0 ≤ ∫ h2 in Set.Ioi (0 : ℝ), g h1 h2 * f1 h1 * f2 h2 :=
    setIntegral_nonneg measurableSet_Ioi fun h2 (hh2 : 0 < h2) ↦
      mul_nonneg (mul_nonneg (hg_nn h1 h2 hh1 hh2) hf1) (risMaxGainPDF_nonneg N hL2 hLg h2)
  rw [Real.norm_of_nonneg hinner_nn]
  calc (∫ h2 in Set.Ioi (0 : ℝ), g h1 h2 * f1 h1 * f2 h2)
      ≤ ∫ h2 in Set.Ioi (0 : ℝ), ((2 * h1 * f1 h1) * (h2 ^ 0 * f2 h2) +
          (2 * f1 h1) * (h2 ^ 1 * f2 h2)) := by
        refine setIntegral_mono_on
          (integrableOn_Ioi_g_f1_f2_h2 hN hNeven hL1 hL2 hLg hg_meas hg_nn hg_dom hh1)
          ((h0_int.const_mul (2 * h1 * f1 h1)).add (h1_int.const_mul (2 * f1 h1)))
          measurableSet_Ioi fun h2 (hh2 : 0 < h2) ↦ ?_
        have hf2 : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
        calc g h1 h2 * f1 h1 * f2 h2 ≤ (2 * (h1 + h2)) * f1 h1 * f2 h2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_dom h1 h2 hh1 hh2) hf1) hf2
          _ = (2 * h1 * f1 h1) * (h2 ^ 0 * f2 h2) + (2 * f1 h1) * (h2 ^ 1 * f2 h2) := by
              simp only [pow_zero, one_mul, pow_one]; ring
    _ = (2 * C0) * (h1 * f1 h1) + (2 * C1) * f1 h1 := by
        rw [integral_add (h0_int.const_mul (2 * h1 * f1 h1)) (h1_int.const_mul (2 * f1 h1)),
          integral_const_mul, integral_const_mul]
        dsimp only [C0, C1]; ring

theorem setIntegral_Ioi_Ioi_rect_h1_h2_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ} (bound : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_int : Integrable (Function.uncurry g)
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
    (hg_nn : ∀ h1 h2, 0 < h1 → 0 < h2 → 0 ≤ g h1 h2)
    (hg_dom : ∀ h1 h2, 0 < h1 → 0 < h2 → g h1 h2 ≤ 2 * (h1 + h2))
    {s1 : Set ℝ} (hs1 : MeasurableSet s1) (hs1_sub : s1 ⊆ Set.Ioi 0)
    {s2 : ℝ → Set ℝ} (hs2 : ∀ h1 ∈ s1, MeasurableSet (s2 h1))
    (hs2_sub : ∀ h1 ∈ s1, s2 h1 ⊆ Set.Ioi 0)
    (hdom_out : ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h1 ∉ s1 →
      ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), g h1 h2 = 0)
    (hdom_in : ∀ h1 ∈ s1,
      ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        g h1 h2 ≤ (s2 h1).indicator (fun h2 ↦ bound h1 h2) h2)
    (hb_inner : ∀ h1 ∈ s1,
      IntegrableOn (fun h2 : ℝ ↦ bound h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
        risMaxGainPDF N L2 Lg h2) (s2 h1))
    (hb_outer : IntegrableOn (fun h1 : ℝ ↦ ∫ h2 in s2 h1,
      bound h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) s1) :
    (∫ p : ℝ × ℝ, g p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) ≤
      ∫ h1 in s1, ∫ h2 in s2 h1,
        bound h1 h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2 := by
  let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
  let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
  rw [integral_prod_exp_ris_eq_h1_h2 hN hNeven hL1 hL2 hLg hg_int,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator hs1]
  refine integral_mono_ae
    ((integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_Ioi_outer_g_f1_f2_h1 hN hNeven hL1 hL2 hLg hg_meas hg_nn hg_dom))
    ((integrable_indicator_iff hs1).2 hb_outer) ?_
  have hdom_out' : ∀ᵐ h1 : ℝ, h1 ∈ Set.Ioi (0 : ℝ) → h1 ∉ s1 →
      ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), g h1 h2 = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).1 hdom_out
  filter_upwards [hdom_out'] with h1 hout
  by_cases hh1_pos : h1 ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hh1_pos]
    by_cases hh1_s1 : h1 ∈ s1
    · rw [Set.indicator_of_mem hh1_s1]
      have h2_int := integrableOn_Ioi_g_f1_f2_h2 hN hNeven hL1 hL2 hLg hg_meas hg_nn hg_dom hh1_pos
      have hb_ind : Integrable (fun h2 : ℝ ↦ (s2 h1).indicator (fun h2 ↦
          bound h1 h2 * f1 h1 * f2 h2) h2) (volume.restrict (Set.Ioi 0)) := by
        rw [integrable_indicator_iff (hs2 h1 hh1_s1)]
        unfold IntegrableOn
        rw [Measure.restrict_restrict (hs2 h1 hh1_s1), inter_eq_left.2 (hs2_sub h1 hh1_s1)]
        exact hb_inner h1 hh1_s1
      refine (integral_mono_ae h2_int hb_ind ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdom_in h1 hh1_s1] with h2
          (hh2 : 0 < h2) hd
        have hf1 : 0 ≤ f1 h1 := by dsimp [f1]; positivity
        have hf2 : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
        by_cases hs : h2 ∈ s2 h1
        · rw [Set.indicator_of_mem hs] at hd ⊢
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hf1) hf2
        · rw [Set.indicator_of_notMem hs] at hd ⊢
          have heq0 : g h1 h2 = 0 := le_antisymm hd (hg_nn h1 h2 hh1_pos hh2)
          simp [heq0]
      · rw [integral_indicator (hs2 h1 hh1_s1), Measure.restrict_restrict (hs2 h1 hh1_s1),
          inter_eq_left.2 (hs2_sub h1 hh1_s1)]
    · rw [Set.indicator_of_notMem hh1_s1]
      refine (integral_eq_zero_of_ae ?_).le
      filter_upwards [hout hh1_pos hh1_s1] with h2 hz
      simp [hz]
  · rw [Set.indicator_of_notMem hh1_pos, Set.indicator_of_notMem (fun h ↦ hh1_pos (hs1_sub h))]

theorem rvqRatio_mul_self {h2 η : ℝ} (hh2 : 0 < h2) : rvqRatio h2 (η * h2) = η := by
  rw [rvqRatio_def, ite_eq_right hh2.ne', mul_div_cancel_right₀ _ hh2.ne']

end Papers.arxiv_2301_13243
