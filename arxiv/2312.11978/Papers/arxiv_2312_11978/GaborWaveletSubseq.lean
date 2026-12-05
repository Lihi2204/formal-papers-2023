module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import Papers.arxiv_2312_11978.Defs
public import PaperLib.Analysis.Gabor.Density
public import PaperLib.Analysis.WaveletMRA.CalderonInequality

/-!
# Failure of Arbitrary Subsampling for Gabor and Wavelet Frames

Formalization of Examples 3 and 4 from Section 2 of Ole Christensen, Marzieh Hasannasab,
Friedrich Philipp, and Diana Stoeva, *The mystery of Carleson frames*
(`arXiv:2312.11978`, `main.tex:933-970`):

1. **Example 3 (`main.tex:938-944`)**: Gabor frames fail to remain frames under sufficiently
   coarse translation or modulation subsampling `a ↦ N * a` or `b ↦ N * b`, deduced from
   `Gabor.IsGaborFrame.mul_le_one`, together with the `L²` formulation, explicit subsequence
   identifications, reindexed subfamily obstructions, and the indicator witness `1_{[0, 1)}`.
2. **Example 4 (`main.tex:946-970`)**: Calderón's admissibility inequality
   for wavelet frames, existence of wavelet frames for arbitrary `(a, b)` with `1 < a` and
   `0 < b`, failure of sufficiently coarse dilation subsampling `a ↦ a ^ N` for band-limited
   wavelet frames in both `L²(ℝ, ℂ)` and function form, and a concrete band-limited witness.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace lp

/-! ### 1. Example 3: Failure of Subsampling for Gabor Frames (`main.tex:938-944`) -/

section ExampleThree

/-- Literal subsequence identification for translation subsampling `a ↦ N * a` in `gaborSystemLp`:
`(m, n)` at step `(N * a, b)` equals `(N * m, n)` at step `(a, b)`. -/
theorem gaborSystemLp_subsample_left (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ)
    (N : ℕ) (m n : ℤ) :
    Gabor.gaborSystemLp g ((N : ℝ) * a) b (m, n) =
      Gabor.gaborSystemLp g a b ((N : ℤ) * m, n) := by
  simp only [Gabor.gaborSystemLp_apply]
  congr 2
  push_cast
  ring

/-- Literal subsequence identification for modulation subsampling `b ↦ N * b` in `gaborSystemLp`:
`(m, n)` at step `(a, N * b)` equals `(m, N * n)` at step `(a, b)`. -/
theorem gaborSystemLp_subsample_right (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ)
    (N : ℕ) (m n : ℤ) :
    Gabor.gaborSystemLp g a ((N : ℝ) * b) (m, n) =
      Gabor.gaborSystemLp g a b (m, (N : ℤ) * n) := by
  simp only [Gabor.gaborSystemLp_apply]
  congr 2
  push_cast
  ring

/-- Explicit threshold form of Example 3: whenever `1 < N * (a * b)`, neither `((N : ℝ) * a, b)`
nor `(a, (N : ℝ) * b)` generates a Gabor frame for `g : ℝ → ℂ`. -/
theorem example_three_gabor_subsampling_of_one_lt {a b : ℝ}
    (g : ℝ → ℂ) {N : ℕ} (hN : 1 < (N : ℝ) * (a * b)) :
    ¬ Gabor.IsGaborFrame g ((N : ℝ) * a) b ∧ ¬ Gabor.IsGaborFrame g a ((N : ℝ) * b) := by
  have h1 : 1 < ((N : ℝ) * a) * b := by linarith
  have h2 : 1 < a * ((N : ℝ) * b) := by linarith
  exact ⟨Gabor.not_isGaborFrame_of_one_lt_mul h1, Gabor.not_isGaborFrame_of_one_lt_mul h2⟩

/-- **Example 3 (`L²(ℝ, ℂ)` form, `main.tex:938-944`)**: if `0 < a`, `0 < b`, and
`Gabor.IsGaborFrameLp g a b`, then `a * b ≤ 1` and for all sufficiently large `N : ℕ` (with
`2 ≤ N₀` and `1 < N₀ * (a * b)`), neither the translation subsample `((N : ℝ) * a, b)` nor the
modulation subsample `(a, (N : ℝ) * b)` forms a Gabor frame. -/
theorem example_three_gaborLp_subsampling {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : Gabor.IsGaborFrameLp g a b) :
    a * b ≤ 1 ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ 1 < (N₀ : ℝ) * (a * b) ∧
      ∀ N : ℕ, N₀ ≤ N →
        ¬ Gabor.IsGaborFrameLp g ((N : ℝ) * a) b ∧
          ¬ Gabor.IsGaborFrameLp g a ((N : ℝ) * b) := by
  have hab : a * b ≤ 1 := hg.mul_le_one
  have hab_pos : 0 < a * b := mul_pos ha hb
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (a * b))
  have hN₀_mul : 1 < (N₀ : ℝ) * (a * b) := (div_lt_iff₀ hab_pos).mp hN₀
  have hN₀_gt_one : (1 : ℝ) < (N₀ : ℝ) := by
    by_contra hle
    have hle1 : (N₀ : ℝ) ≤ 1 := not_lt.mp hle
    have hle_prod : (N₀ : ℝ) * (a * b) ≤ 1 * 1 :=
      mul_le_mul hle1 hab hab_pos.le zero_le_one
    linarith
  have hN₀_two : 2 ≤ N₀ := by
    have h1 : 1 < N₀ := by exact_mod_cast hN₀_gt_one
    omega
  refine ⟨hab, N₀, hN₀_two, hN₀_mul, fun N hNN ↦ ?_⟩
  have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN
  have hN_mul : 1 < (N : ℝ) * (a * b) := by nlinarith [hab_pos]
  have h1 : 1 < ((N : ℝ) * a) * b := by linarith
  have h2 : 1 < a * ((N : ℝ) * b) := by linarith
  exact ⟨Gabor.not_isGaborFrameLp_of_one_lt_mul h1, Gabor.not_isGaborFrameLp_of_one_lt_mul h2⟩

/-- **Example 3 (reindexed subfamily form in `L²(ℝ, ℂ)`, `main.tex:938-944`)**: for all
sufficiently large `N : ℕ`, neither reindexed subfamily `(m, n) ↦ gaborSystemLp g a b (N * m, n)`
nor `(m, n) ↦ gaborSystemLp g a b (m, N * n)` is a Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem example_three_gaborLp_subsampling_reindexed {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : Gabor.IsGaborFrameLp g a b) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun mn : ℤ × ℤ ↦ Gabor.gaborSystemLp g a b ((N : ℤ) * mn.1, mn.2)) A' B') ∧
      (¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun mn : ℤ × ℤ ↦ Gabor.gaborSystemLp g a b (mn.1, (N : ℤ) * mn.2)) A' B') := by
  obtain ⟨_, N₀, hN₀, _, hfail⟩ := example_three_gaborLp_subsampling ha hb hg
  refine ⟨N₀, hN₀, fun N hNN ↦ ?_⟩
  obtain ⟨hleft, hright⟩ := hfail N hNN
  have heqL : (fun mn : ℤ × ℤ ↦ Gabor.gaborSystemLp g a b ((N : ℤ) * mn.1, mn.2)) =
      Gabor.gaborSystemLp g ((N : ℝ) * a) b := by
    funext ⟨m, n⟩
    exact (gaborSystemLp_subsample_left g a b N m n).symm
  have heqR : (fun mn : ℤ × ℤ ↦ Gabor.gaborSystemLp g a b (mn.1, (N : ℤ) * mn.2)) =
      Gabor.gaborSystemLp g a ((N : ℝ) * b) := by
    funext ⟨m, n⟩
    exact (gaborSystemLp_subsample_right g a b N m n).symm
  refine ⟨fun hf ↦ hleft (Gabor.isGaborFrameLp_iff.mpr (heqL ▸ hf)),
    fun hf ↦ hright (Gabor.isGaborFrameLp_iff.mpr (heqR ▸ hf))⟩

/-- **Example 3 (`main.tex:938-944`)**: if `0 < a`, `0 < b`, and `Gabor.IsGaborFrame g a b`,
then `a * b ≤ 1` and for all sufficiently large `N : ℕ` (with `2 ≤ N₀` and `1 < N₀ * (a * b)`),
neither `{E_{m b} T_{n N a} g}` nor `{E_{m N b} T_{n a} g}` is a Gabor frame. -/
theorem example_three_gabor_subsampling {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℂ} (hg : Gabor.IsGaborFrame g a b) :
    a * b ≤ 1 ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ 1 < (N₀ : ℝ) * (a * b) ∧
      ∀ N : ℕ, N₀ ≤ N →
        ¬ Gabor.IsGaborFrame g ((N : ℝ) * a) b ∧
          ¬ Gabor.IsGaborFrame g a ((N : ℝ) * b) := by
  have hab : a * b ≤ 1 := hg.mul_le_one
  obtain ⟨_, hgLp⟩ := Gabor.isGaborFrame_iff.mp hg
  obtain ⟨_, N₀, hN₀_two, hN₀_mul, _⟩ := example_three_gaborLp_subsampling ha hb hgLp
  refine ⟨hab, N₀, hN₀_two, hN₀_mul, fun N hNN ↦ ?_⟩
  have hN_mul : 1 < (N : ℝ) * (a * b) := by
    nlinarith [mul_pos ha hb, (by exact_mod_cast hNN : (N₀ : ℝ) ≤ (N : ℝ))]
  exact example_three_gabor_subsampling_of_one_lt g hN_mul

/-- Concrete witness for Example 3: the indicator window `1_{[0, 1)}` generates a Gabor frame at
`(1, 1)`, whereas for every `N ≥ 2` neither `(N, 1)` nor `(1, N)` is a Gabor frame. -/
theorem example_three_indicator_Ico_witness :
    Gabor.IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 1 ∧
      ∀ N : ℕ, 2 ≤ N →
        ¬ Gabor.IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) (N : ℝ) 1 ∧
          ¬ Gabor.IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
              1 (N : ℝ) := by
  refine ⟨Gabor.isGaborFrame_indicator_Ico_one_one, fun N hN ↦ ?_⟩
  have hN_lt : 1 < (N : ℝ) * ((1 : ℝ) * 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  simpa only [mul_one] using
    example_three_gabor_subsampling_of_one_lt _ hN_lt

end ExampleThree

/-! ### 2. Example 4: Calderón Inequality & Band-Limited Wavelet Subsampling (`main.tex:946-970`) -/

section ExampleFour

/-- Literal subsequence identification for dilation subsampling `a ↦ a ^ N` in
`MeasureTheory.waveletSystemLp`: atom `(j, k)` at `(a ^ N, b)` equals `(N * j, k)` at `(a, b)`. -/
theorem waveletSystemLp_subsample (ψ : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (b : ℝ)
    (ha : 0 < a) (N : ℕ) (j k : ℤ) :
    MeasureTheory.waveletSystemLp ψ (a ^ N) b (pow_pos ha N) (j, k) =
      MeasureTheory.waveletSystemLp ψ a b ha ((N : ℤ) * j, k) := by
  simp only [MeasureTheory.waveletSystemLp_apply, MeasureTheory.affineWaveletAtomLp_def]
  have hpow : (a ^ N) ^ j = a ^ ((N : ℤ) * j) := by
    rw [← zpow_natCast a N, ← zpow_mul]
  have h_dil : ∀ {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0), c₁ = c₂ →
      MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ c₁ hc₁ =
        MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ c₂ hc₂ := fun _ _ h ↦ by
    subst h; rfl
  exact DFunLike.congr_fun
    (h_dil (zpow_ne_zero j (pow_pos ha N).ne') (zpow_ne_zero ((N : ℤ) * j) ha.ne') hpow) _

/-- **Calderón admissibility inequality (`\label{230712a}`, `main.tex:963`)** for wavelet frames in
`L²(ℝ, ℂ)`. -/
theorem example_four_calderon_inequality {a b A B : ℝ} (ha : 1 < a) (hb : 0 < b)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (MeasureTheory.waveletSystemLp ψ a b (zero_lt_one.trans ha)) A B) :
    ∀ᵐ γ ∂(volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ∧
        b * A ≤ (∑' j : ℤ, ‖(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ∧
        (∑' j : ℤ, ‖(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ≤ b * B :=
  MeasureTheory.calderon_inequality_of_isHilbertFrame_waveletSystemLp ha hb hf

/-- **Calderón admissibility inequality (`\label{230712a}`, `main.tex:963`)** for functions
`ψ ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` using the classical Fourier transform `𝓕 ψ`. -/
theorem example_four_calderon_inequality_fun {a b A B : ℝ} (ha : 1 < a) (hb : 0 < b)
    {ψ : ℝ → ℂ} (hψ₁ : MeasureTheory.Integrable ψ volume)
    (hψ₂ : MeasureTheory.MemLp ψ 2 volume)
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (MeasureTheory.waveletSystemLp (hψ₂.toLp ψ) a b (zero_lt_one.trans ha)) A B) :
    ∀ᵐ γ ∂(volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖𝓕 ψ (a ^ j * γ)‖ ^ 2) ∧
        b * A ≤ (∑' j : ℤ, ‖𝓕 ψ (a ^ j * γ)‖ ^ 2) ∧
        (∑' j : ℤ, ‖𝓕 ψ (a ^ j * γ)‖ ^ 2) ≤ b * B :=
  MeasureTheory.calderon_inequality_ae_eq ha hb hf (hψ₁.coeFn_fourier_toLp hψ₂)

/-- **Wavelet frame existence for arbitrary `(a, b)` (`main.tex:948-951`)**: unlike the Gabor
case, for every `a > 1` and `b > 0` there exists `ψ ∈ L²(ℝ, ℂ)` generating a Parseval wavelet
frame. -/
theorem example_four_arbitrary_parameters {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ∃ ψ : Lp ℂ 2 (volume : Measure ℝ),
      InnerProductSpace.IsHilbertFrame ℂ
        (MeasureTheory.waveletSystemLp ψ a b (zero_lt_one.trans ha)) 1 1 ∧
        MeasureTheory.IsWaveletFrameLp ψ a b (zero_lt_one.trans ha) := by
  obtain ⟨ψ, hframe, hwf, _⟩ := MeasureTheory.exists_bandLimited_isWaveletFrame ha hb
  exact ⟨ψ, hframe, hwf⟩

private lemma exists_pow_gt_and_one_le {a M : ℝ} (ha : 1 < a) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ M < a ^ N₀ := by
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha)) (M + 1)
  refine ⟨max N₁ 1, le_max_right _ _, ?_⟩
  have h1 : M + 1 ≤ a ^ max N₁ 1 := hN₁ (max N₁ 1) (le_max_left _ _)
  linarith

private lemma ae_comp_mul_left_all {c : ℝ} (hc : c ≠ 0) {P : ℝ → Prop}
    (hP : ∀ᵐ γ ∂(volume : Measure ℝ), P γ) :
    ∀ᵐ γ ∂(volume : Measure ℝ), ∀ j : ℤ, P (c ^ j * γ) := by
  rw [ae_all_iff]
  intro j
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zpow_ne_zero j hc)
  simpa only [smul_eq_mul] using hq.ae hP

private lemma exists_mem_Ioo_of_ae {u v : ℝ} (huv : u < v) {P : ℝ → Prop}
    (hP : ∀ᵐ γ ∂(volume : Measure ℝ), P γ) :
    ∃ γ ∈ Set.Ioo u v, P γ := by
  by_contra hnone
  push Not at hnone
  have hsub : Set.Ioo u v ⊆ {γ : ℝ | ¬ P γ} := fun γ hγ ↦ hnone γ hγ
  have hle : volume (Set.Ioo u v) ≤ volume {γ : ℝ | ¬ P γ} := measure_mono hsub
  have hzero : volume {γ : ℝ | ¬ P γ} = 0 := ae_iff.mp hP
  have hpos : 0 < volume (Set.Ioo u v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact hpos.not_ge (hle.trans_eq hzero)

private lemma not_mem_bandUnion_zpow_mul {a C D γ : ℝ} (ha : 1 < a) (hC : 0 < C) (hD : 0 < D)
    {N₀ N : ℕ} (hN₀_one : 1 ≤ N₀) (hN₀N : N₀ ≤ N) (hpow : 4 * D / C < a ^ N₀)
    (hγ : γ ∈ Set.Ioo (C / 4) (C / 2)) (j : ℤ) :
    (a ^ N) ^ j * γ ∉ Set.Icc (-D) (-C) ∪ Set.Icc C D := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have haN_gt : 1 < a ^ N := one_lt_pow₀ ha (by omega)
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  rcases le_or_gt j 0 with hj | hj
  · have hpow_le : (a ^ N) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ haN_gt.le hj
    have hpow_pos : 0 < (a ^ N) ^ j := zpow_pos (pow_pos ha_pos N) j
    have hpos : 0 < (a ^ N) ^ j * γ := mul_pos hpow_pos hγ_pos
    have hlt : (a ^ N) ^ j * γ < C := by
      calc (a ^ N) ^ j * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right hpow_le hγ_pos.le
        _ = γ := one_mul γ
        _ < C / 2 := hγ.2
        _ < C := by linarith
    rintro (⟨_, hhi⟩ | ⟨hlo, _⟩) <;> linarith
  · have hj_one : (1 : ℤ) ≤ j := hj
    have hN₀_le_Nj : (N₀ : ℤ) ≤ (N : ℤ) * j := by
      have h1 : (N₀ : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN₀N
      have h2 : (N : ℤ) * 1 ≤ (N : ℤ) * j :=
        mul_le_mul_of_nonneg_left hj_one (Int.natCast_nonneg N)
      linarith
    have hpow_ge : a ^ N₀ ≤ (a ^ N) ^ j := by
      rw [← zpow_natCast a N₀, ← zpow_natCast a N, ← zpow_mul]
      exact zpow_le_zpow_right₀ ha.le hN₀_le_Nj
    have hD_lt_mul : D < a ^ N₀ * (C / 4) := by
      have hmul := mul_lt_mul_of_pos_right hpow (by positivity : 0 < C / 4)
      have heq : (4 * D / C) * (C / 4) = D := by field_simp [hC.ne']
      linarith
    have haN₀_pos : 0 < a ^ N₀ := pow_pos ha_pos N₀
    have hgt : D < (a ^ N) ^ j * γ := by
      calc D < a ^ N₀ * (C / 4) := hD_lt_mul
        _ < a ^ N₀ * γ := mul_lt_mul_of_pos_left hγ.1 haN₀_pos
        _ ≤ (a ^ N) ^ j * γ := mul_le_mul_of_nonneg_right hpow_ge hγ_pos.le
    rintro (⟨_, hhi⟩ | ⟨_, hhi⟩) <;> linarith

/-- **Example 4 (`main.tex:959-970`)**: if `1 < a`, `0 < b`, `0 < C`, `0 < D`, and the Fourier
transform of `ψ ∈ L²(ℝ, ℂ)` vanishes a.e. outside `[-D, -C] ∪ [C, D]`, then for all sufficiently
large `N : ℕ` (`N ≥ N₀ ≥ 1`), `{D_{a^{N j}} T_{k b} ψ}_{j, k ∈ ℤ}` is not a wavelet frame. -/
theorem example_four_bandLimited_wavelet_subsampling {a b C D : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hC : 0 < C) (hD : 0 < D) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hsupp : ∀ᵐ γ ∂(volume : Measure ℝ),
      γ ∉ Set.Icc (-D) (-C) ∪ Set.Icc C D →
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) γ = 0) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ¬ MeasureTheory.IsWaveletFrameLp ψ (a ^ N) b (pow_pos (zero_lt_one.trans ha) N) := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  obtain ⟨N₀, hN₀_one, hN₀_pow⟩ := exists_pow_gt_and_one_le (M := 4 * D / C) ha
  refine ⟨N₀, hN₀_one, fun N hNN hframe ↦ ?_⟩
  obtain ⟨A, B, hf⟩ := MeasureTheory.isWaveletFrameLp_iff.mp hframe
  have hA : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have haN_gt : 1 < a ^ N := one_lt_pow₀ ha (by omega)
  have haN_pos : 0 < a ^ N := pow_pos ha_pos N
  have hcal := MeasureTheory.calderon_inequality_of_isHilbertFrame_waveletSystemLp haN_gt hb hf
  have hvan : ∀ᵐ γ ∂(volume : Measure ℝ), ∀ j : ℤ,
      (a ^ N) ^ j * γ ∉ Set.Icc (-D) (-C) ∪ Set.Icc C D →
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) ((a ^ N) ^ j * γ) = 0 :=
    ae_comp_mul_left_all haN_pos.ne' hsupp
  obtain ⟨γ, hγ_mem, ⟨_, hlow, _⟩, hγ_van⟩ :=
    exists_mem_Ioo_of_ae (by linarith : C / 4 < C / 2) (hcal.and hvan)
  have hzero : ∀ j : ℤ,
      ‖(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) ((a ^ N) ^ j * γ)‖ ^ 2 = 0 := fun j ↦ by
    have hnot := not_mem_bandUnion_zpow_mul ha hC hD hN₀_one hNN hN₀_pow hγ_mem j
    rw [hγ_van j hnot, norm_zero, zero_pow two_ne_zero]
  simp only [hzero, tsum_zero] at hlow
  linarith [mul_pos hb hA]

/-- **Example 4 (reindexed subfamily form, `main.tex:959-970`)**: for a band-limited
function `ψ ∈ L²(ℝ, ℂ)` whose Fourier transform vanishes a.e. outside `[-D, -C] ∪ [C, D]`, for
all sufficiently large `N : ℕ` the reindexed subfamily `(j, k) ↦ D_{a^{N j}} T_{k b} ψ` is not a
Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem example_four_bandLimited_wavelet_subsampling_reindexed
    {a b C D : ℝ} (ha : 1 < a) (hb : 0 < b) (hC : 0 < C) (hD : 0 < D)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hsupp : ∀ᵐ γ ∂(volume : Measure ℝ),
      γ ∉ Set.Icc (-D) (-C) ∪ Set.Icc C D →
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) γ = 0) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun jk : ℤ × ℤ ↦ MeasureTheory.waveletSystemLp ψ a b (zero_lt_one.trans ha)
          ((N : ℤ) * jk.1, jk.2)) A' B' := by
  obtain ⟨N₀, hN₀, hfail⟩ := example_four_bandLimited_wavelet_subsampling ha hb hC hD hsupp
  refine ⟨N₀, hN₀, fun N hNN hf ↦ ?_⟩
  have heq : (fun jk : ℤ × ℤ ↦ MeasureTheory.waveletSystemLp ψ a b (zero_lt_one.trans ha)
      ((N : ℤ) * jk.1, jk.2)) =
      MeasureTheory.waveletSystemLp ψ (a ^ N) b (pow_pos (zero_lt_one.trans ha) N) := by
    funext ⟨j, k⟩
    exact (waveletSystemLp_subsample ψ b (zero_lt_one.trans ha) N j k).symm
  exact hfail N hNN (MeasureTheory.isWaveletFrameLp_iff.mpr (heq ▸ hf))

/-- **Example 4 (function form, `main.tex:959-970`)**: band-limited wavelet subsampling failure for
`ψ : ℝ → ℂ` in `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` with `𝓕 ψ` supported a.e. in `[-D, -C] ∪ [C, D]`. -/
theorem example_four_bandLimited_wavelet_subsampling_fun {a b C D : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hC : 0 < C) (hD : 0 < D) {ψ : ℝ → ℂ} (hψ₁ : MeasureTheory.Integrable ψ volume)
    (hψ₂ : MeasureTheory.MemLp ψ 2 volume)
    (hsupp : ∀ᵐ γ ∂(volume : Measure ℝ),
      γ ∉ Set.Icc (-D) (-C) ∪ Set.Icc C D → 𝓕 ψ γ = 0) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ¬ MeasureTheory.IsWaveletFrame ψ (a ^ N) b (pow_pos (zero_lt_one.trans ha) N) := by
  have hfourier :
      (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ) : ℝ → ℂ) =ᵐ[volume] 𝓕 ψ :=
    hψ₁.coeFn_fourier_toLp hψ₂
  have hsupp_lp : ∀ᵐ γ ∂(volume : Measure ℝ),
      γ ∉ Set.Icc (-D) (-C) ∪ Set.Icc C D →
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ)) γ = 0 := by
    filter_upwards [hfourier, hsupp] with γ hγ hvan hnot
    rw [hγ, hvan hnot]
  obtain ⟨N₀, hN₀_one, hfail⟩ :=
    example_four_bandLimited_wavelet_subsampling ha hb hC hD hsupp_lp
  refine ⟨N₀, hN₀_one, fun N hNN hframe ↦ ?_⟩
  obtain ⟨hψ', hwf⟩ := MeasureTheory.isWaveletFrame_iff.mp hframe
  have htoLp : hψ'.toLp ψ = hψ₂.toLp ψ :=
    MeasureTheory.Lp.ext (hψ'.coeFn_toLp.trans hψ₂.coeFn_toLp.symm)
  rw [htoLp] at hwf
  exact hfail N hNN hwf

/-- Concrete band-limited witness for Example 4: for any `a > 1` and `b > 0`, the band-limited
Parseval wavelet frame from `MeasureTheory.exists_bandLimited_isWaveletFrame` fails to be a frame
under dilation subsampling `a ↦ a ^ N` for all sufficiently large `N`. -/
theorem example_four_bandLimited_witness {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ∃ ψ : Lp ℂ 2 (volume : Measure ℝ),
      MeasureTheory.IsWaveletFrameLp ψ a b (zero_lt_one.trans ha) ∧
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ¬ MeasureTheory.IsWaveletFrameLp ψ (a ^ N) b (pow_pos (zero_lt_one.trans ha) N) := by
  obtain ⟨ψ, _, hwf, hsupp⟩ := MeasureTheory.exists_bandLimited_isWaveletFrame ha hb
  have hC : 0 < (2 * a * b)⁻¹ := inv_pos.mpr (by positivity)
  have hD : 0 < (2 * b)⁻¹ := inv_pos.mpr (by positivity)
  exact ⟨ψ, hwf, example_four_bandLimited_wavelet_subsampling ha hb hC hD hsupp⟩

end ExampleFour

end Papers.arxiv_2312_11978
