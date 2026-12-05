module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.ExponentialSpacings
public import PaperLib.Statistics.Survival.Orderings

/-!
# Core Definitions for `arxiv-2310.13339`

Defines the total time on test (TTT) transform, excess wealth transform, scaled TTT transform,
TTT and excess wealth stochastic orders (Definition 1), the NBUE class, the $L^r$-type test
functional $\Phi_r$ on $C([0,1], \mathbb{R})$ (Section 2), the piecewise-linear empirical TTT
transform and bootstrap test quantities (Sections 2.1, 3.2, 4, 5), and Assumption 1 / sampling
scheme structures (Sections 2.1 and 3.1).
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal Topology

/-- The total time on test (TTT) transform `T_H(p) = ∫_0^{H⁻¹(p)} (1 - H(x)) dx` for a
distribution `μ` on `[0, ∞)` with finite mean, normalized at `p ≤ 0` (`0`) and `p ≥ 1` (`𝔼[X]`). -/
noncomputable def tttTransform (μ : Measure ℝ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if 1 ≤ p then ∫ x : ℝ, x ∂μ
  else rmst μ (μ.quantile p)

theorem tttTransform_def (μ : Measure ℝ) (p : ℝ) :
    tttTransform μ p =
      if p ≤ 0 then 0 else if 1 ≤ p then ∫ x : ℝ, x ∂μ else rmst μ (μ.quantile p) := by
  rfl

@[simp]
theorem tttTransform_of_nonpos (μ : Measure ℝ) {p : ℝ} (hp : p ≤ 0) :
    tttTransform μ p = 0 := by
  simp [tttTransform_def, hp]

theorem tttTransform_zero (μ : Measure ℝ) : tttTransform μ 0 = 0 :=
  tttTransform_of_nonpos μ le_rfl

@[simp]
theorem tttTransform_of_one_le (μ : Measure ℝ) {p : ℝ} (hp : 1 ≤ p) :
    tttTransform μ p = ∫ x : ℝ, x ∂μ := by
  have hp0 : ¬ p ≤ 0 := by linarith
  simp [tttTransform_def, hp0, hp]

theorem tttTransform_one (μ : Measure ℝ) : tttTransform μ 1 = ∫ x : ℝ, x ∂μ :=
  tttTransform_of_one_le μ le_rfl

@[simp]
theorem tttTransform_of_mem_Ioo (μ : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tttTransform μ p = rmst μ (μ.quantile p) := by
  simp [tttTransform_def, not_le.mpr hp0, not_le.mpr hp1]

/-- The excess wealth transform `W_H(p) = μ_H - T_H(p)` (Section 1). -/
noncomputable def excessWealth (μ : Measure ℝ) (p : ℝ) : ℝ :=
  (∫ x : ℝ, x ∂μ) - tttTransform μ p

theorem excessWealth_def (μ : Measure ℝ) (p : ℝ) :
    excessWealth μ p = (∫ x : ℝ, x ∂μ) - tttTransform μ p := by
  rfl

@[simp]
theorem excessWealth_zero (μ : Measure ℝ) : excessWealth μ 0 = ∫ x : ℝ, x ∂μ := by
  simp [excessWealth_def]

@[simp]
theorem excessWealth_one (μ : Measure ℝ) : excessWealth μ 1 = 0 := by
  simp [excessWealth_def]

/-- The scaled TTT transform `S_H(p) = T_H(p) / μ_H` (Section 4). -/
noncomputable def scaledTttTransform (μ : Measure ℝ) (p : ℝ) : ℝ :=
  tttTransform μ p / ∫ x : ℝ, x ∂μ

theorem scaledTttTransform_def (μ : Measure ℝ) (p : ℝ) :
    scaledTttTransform μ p = tttTransform μ p / ∫ x : ℝ, x ∂μ := by
  rfl

@[simp]
theorem scaledTttTransform_zero (μ : Measure ℝ) : scaledTttTransform μ 0 = 0 := by
  simp [scaledTttTransform_def]

/-- Definition 1 (1): `μ` dominates `ν` in the TTT order (`X ≥_{ttt} Y`) if `T_μ(p) ≥ T_ν(p)`
for all `p ∈ [0, 1]`. -/
def TttOrderDom (μ ν : Measure ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, tttTransform ν p ≤ tttTransform μ p

theorem tttOrderDom_def (μ ν : Measure ℝ) :
    TttOrderDom μ ν = ∀ p ∈ Set.Icc (0 : ℝ) 1, tttTransform ν p ≤ tttTransform μ p := by
  rfl

theorem tttOrderDom_iff (μ ν : Measure ℝ) :
    TttOrderDom μ ν ↔ ∀ p ∈ Set.Icc (0 : ℝ) 1, tttTransform ν p ≤ tttTransform μ p :=
  Iff.rfl

/-- Definition 1 (2): `μ` dominates `ν` in the excess wealth order (`X ≥_{ew} Y`) if
`W_μ(p) ≥ W_ν(p)` for all `p ∈ [0, 1]`. -/
def ExcessWealthDom (μ ν : Measure ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, excessWealth ν p ≤ excessWealth μ p

theorem excessWealthDom_def (μ ν : Measure ℝ) :
    ExcessWealthDom μ ν = ∀ p ∈ Set.Icc (0 : ℝ) 1, excessWealth ν p ≤ excessWealth μ p := by
  rfl

theorem excessWealthDom_iff (μ ν : Measure ℝ) :
    ExcessWealthDom μ ν ↔ ∀ p ∈ Set.Icc (0 : ℝ) 1, excessWealth ν p ≤ excessWealth μ p :=
  Iff.rfl

/-- A nonnegative distribution `μ` is NBUE (New Better than Used in Expectation) if
`X / μ_F ≥_{ttt} E` where `E ~ Exp(1)` (Section 1 and Section 4). -/
def IsNBUE (μ : Measure ℝ) : Prop :=
  TttOrderDom (μ.map fun x ↦ x / ∫ y : ℝ, y ∂μ) (expMeasure 1)

theorem isNBUE_def (μ : Measure ℝ) :
    IsNBUE μ = TttOrderDom (μ.map fun x ↦ x / ∫ y : ℝ, y ∂μ) (expMeasure 1) := by
  rfl

theorem isNBUE_iff (μ : Measure ℝ) :
    IsNBUE μ ↔ TttOrderDom (μ.map fun x ↦ x / ∫ y : ℝ, y ∂μ) (expMeasure 1) :=
  Iff.rfl

/-- A nonnegative distribution `μ` is NWUE (New Worse than Used in Expectation) if
`E ≥_{ttt} X / μ_F` where `E ~ Exp(1)` (Section 6.2, line 391). -/
def IsNWUE (μ : Measure ℝ) : Prop :=
  TttOrderDom (expMeasure 1) (μ.map fun x ↦ x / ∫ y : ℝ, y ∂μ)

theorem isNWUE_def (μ : Measure ℝ) :
    IsNWUE μ = TttOrderDom (expMeasure 1) (μ.map fun x ↦ x / ∫ y : ℝ, y ∂μ) := by
  rfl

theorem isNWUE_iff (μ : Measure ℝ) :
    IsNWUE μ ↔ TttOrderDom (expMeasure 1) (μ.map fun x ↦ x / ∫ y : ℝ, y ∂μ) :=
  Iff.rfl

/-- The Section 2 test functional `Φ_r(δ) = ‖δ₊‖_r` on `C([0,1], ℝ)` for `r ∈ [1, ∞]`. -/
noncomputable def phiFunctional (r : ℝ≥0∞) (δ : C(I, ℝ)) : ℝ :=
  (eLpNorm (fun x : ℝ ↦ max 0 (δ (Set.projIcc 0 1 zero_le_one x))) r unitUniformMeasure).toReal

theorem phiFunctional_def (r : ℝ≥0∞) (δ : C(I, ℝ)) :
    phiFunctional r δ =
      (eLpNorm (fun x : ℝ ↦ max 0 (δ (Set.projIcc 0 1 zero_le_one x))) r
        unitUniformMeasure).toReal := by
  rfl

/-- Grid values of the empirical TTT transform `T_{F_n}(k / n)` for `0 ≤ k ≤ n` (Section 2.1). -/
noncomputable def empTttGrid {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if n < k then totalTimeOnTest n x / (n : ℝ)
  else totalTimeOnTest k x / (n : ℝ)

theorem empTttGrid_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    empTttGrid x k =
      if k = 0 then 0
      else if n < k then totalTimeOnTest n x / (n : ℝ)
      else totalTimeOnTest k x / (n : ℝ) := by
  rfl

@[simp]
theorem empTttGrid_zero {n : ℕ} (x : Fin n → ℝ) : empTttGrid x 0 = 0 := by
  simp [empTttGrid_def]

theorem empTttGrid_of_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) :
    empTttGrid x k = totalTimeOnTest k x / (n : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ n < k := by omega
  simp [empTttGrid_def, hk0, hnk]

theorem empTttGrid_self {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    empTttGrid x n = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [empTttGrid_of_le hn le_rfl, totalTimeOnTest_self hn]

/-- Raw piecewise-linear interpolation of `empTttGrid` on `ℝ`, matching `empTttGrid x k` at `k/n`
and extending constantly by `0` on `(-∞, 0]` and by `empTttGrid x n` on `[1, ∞)`. -/
noncomputable def empTttReal {n : ℕ} (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  if n = 0 then 0
  else if p ≤ 0 then 0
  else if 1 ≤ p then empTttGrid x n
  else
    let k := Nat.floor ((n : ℝ) * p)
    let t := (n : ℝ) * p - (k : ℝ)
    (1 - t) * empTttGrid x k + t * empTttGrid x (k + 1)

theorem empTttReal_def {n : ℕ} (x : Fin n → ℝ) (p : ℝ) :
    empTttReal x p =
      if n = 0 then 0
      else if p ≤ 0 then 0
      else if 1 ≤ p then empTttGrid x n
      else
        let k := Nat.floor ((n : ℝ) * p)
        let t := (n : ℝ) * p - (k : ℝ)
        (1 - t) * empTttGrid x k + t * empTttGrid x (k + 1) := by
  rfl

private lemma empTttReal_eq_piece {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) (i : ℕ) (hi : i < n)
    {q : ℝ} (hq : q ∈ Set.Icc ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))) :
    empTttReal x q =
      (1 - ((n : ℝ) * q - (i : ℝ))) * empTttGrid x i +
        ((n : ℝ) * q - (i : ℝ)) * empTttGrid x (i + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hi1_le : ((i : ℝ) + 1) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast (Nat.succ_le_of_lt hi)
  have hq0 : 0 ≤ q := hi_nonneg.trans hq.1
  have hq1 : q ≤ 1 := hq.2.trans hi1_le
  rcases eq_or_lt_of_le hq0 with hq_eq0 | hq_pos
  · subst hq_eq0
    have hle0 : (i : ℝ) ≤ 0 := by simpa using (div_le_iff₀ hn_pos).mp hq.1
    have hi0 : i = 0 := Nat.cast_eq_zero.mp (le_antisymm hle0 (Nat.cast_nonneg _))
    subst hi0
    simp [empTttReal_def, hn]
  · rcases eq_or_lt_of_le hq1 with hq_eq1 | hq_lt1
    · subst hq_eq1
      have hge1 : (n : ℝ) ≤ (i : ℝ) + 1 := (one_le_div hn_pos).mp hq.2
      have hi_last : i + 1 = n := by
        have : n ≤ i + 1 := by exact_mod_cast hge1
        omega
      have hnot0 : ¬ (1 : ℝ) ≤ 0 := by norm_num
      have hsub : (n : ℝ) - (i : ℝ) = 1 := by
        have : (n : ℝ) = (i : ℝ) + 1 := by exact_mod_cast hi_last.symm
        linarith
      simp [empTttReal_def, hn, hnot0, hi_last, hsub]
    · have hnot0 : ¬ q ≤ 0 := not_le.mpr hq_pos
      have hnot1 : ¬ 1 ≤ q := not_le.mpr hq_lt1
      simp only [empTttReal_def, hn, hnot0, hnot1, ↓reduceIte]
      have hnq_lo : (i : ℝ) ≤ (n : ℝ) * q := by
        simpa [mul_comm] using (div_le_iff₀ hn_pos).mp hq.1
      have hnq_hi : (n : ℝ) * q ≤ (i : ℝ) + 1 := by
        simpa [mul_comm] using (le_div_iff₀ hn_pos).mp hq.2
      rcases eq_or_lt_of_le hnq_hi with h_eq | h_lt
      · have hfl : Nat.floor ((n : ℝ) * q) = i + 1 := by
          rw [h_eq, show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) from by push_cast; ring]
          exact Nat.floor_natCast (i + 1)
        rw [hfl, h_eq]
        push_cast
        ring
      · have hfl : Nat.floor ((n : ℝ) * q) = i := by
          rw [Nat.floor_eq_iff (mul_nonneg hn_pos.le hq_pos.le)]
          exact ⟨hnq_lo, h_lt⟩
        rw [hfl]

theorem continuous_empTttReal {n : ℕ} (x : Fin n → ℝ) : Continuous (empTttReal x) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : empTttReal x = fun _ ↦ 0 := funext fun p ↦ by simp [empTttReal_def]
    rw [hzero]
    exact continuous_const
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcont_prefix : ∀ m : ℕ, m ≤ n →
      ContinuousOn (empTttReal x) (Set.Icc 0 ((m : ℝ) / (n : ℝ))) := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_div, Set.Icc_self]
      exact (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
        simp [empTttReal_def, hn, Set.mem_singleton_iff.mp hq]
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have hcont_prev : ContinuousOn (empTttReal x) (Set.Icc 0 ((m : ℝ) / (n : ℝ))) :=
        ih hm_lt.le
      have hcont_seg : ContinuousOn (empTttReal x)
          (Set.Icc ((m : ℝ) / (n : ℝ)) (((m : ℝ) + 1) / (n : ℝ))) := by
        have hg : Continuous (fun q : ℝ ↦
            (1 - ((n : ℝ) * q - (m : ℝ))) * empTttGrid x m +
              ((n : ℝ) * q - (m : ℝ)) * empTttGrid x (m + 1)) := by fun_prop
        exact hg.continuousOn.congr (fun q hq ↦ empTttReal_eq_piece hn x m hm_lt hq)
      have hcov : Set.Icc 0 (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ⊆
          Set.Icc 0 ((m : ℝ) / (n : ℝ)) ∪
            Set.Icc ((m : ℝ) / (n : ℝ)) (((m : ℝ) + 1) / (n : ℝ)) := by
        intro q hq
        push_cast at hq
        rcases le_or_gt q ((m : ℝ) / (n : ℝ)) with hqm | hqm
        · exact Or.inl ⟨hq.1, hqm⟩
        · exact Or.inr ⟨hqm.le, hq.2⟩
      exact (hcont_prev.union_of_isClosed hcont_seg isClosed_Icc isClosed_Icc).mono hcov
  have hcont_Icc : ContinuousOn (empTttReal x) (Set.Icc 0 1) := by
    have h := hcont_prefix n le_rfl
    rwa [div_self hn_pos.ne'] at h
  have hcont_left : ContinuousOn (empTttReal x) (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr
      (fun q hq ↦ by simp [empTttReal_def, hn, Set.mem_Iic.mp hq])
  have hcont_right : ContinuousOn (empTttReal x) (Set.Ici 1) :=
    (continuousOn_const (c := empTttGrid x n)).congr (fun q hq ↦ by
      have hq0 : ¬ q ≤ 0 := by linarith [Set.mem_Ici.mp hq]
      simp [empTttReal_def, hn, hq0, Set.mem_Ici.mp hq])
  have hcov_all : (Set.univ : Set ℝ) ⊆ Set.Iic 0 ∪ (Set.Icc 0 1 ∪ Set.Ici 1) := by
    intro q _
    rcases le_or_gt q 0 with h0 | h0
    · exact Or.inl h0
    · rcases le_or_gt q 1 with h1 | h1
      · exact Or.inr (Or.inl ⟨h0.le, h1⟩)
      · exact Or.inr (Or.inr h1.le)
  rw [← continuousOn_univ]
  exact (hcont_left.union_of_isClosed
    (hcont_Icc.union_of_isClosed hcont_right isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)).mono hcov_all

/-- The empirical TTT transform `T_{F_n} ∈ C([0,1], ℝ)` (Section 2.1). -/
noncomputable def empTttTransform {n : ℕ} (x : Fin n → ℝ) : C(I, ℝ) :=
  ⟨fun p ↦ empTttReal x p, (continuous_empTttReal x).comp continuous_subtype_val⟩

@[simp]
theorem empTttTransform_apply {n : ℕ} (x : Fin n → ℝ) (p : I) :
    empTttTransform x p = empTttReal x p := by
  rfl

/-- Empirical difference process `δ̂ = T_{G_m} - T_{F_n}` in `C([0,1], ℝ)`. -/
noncomputable def empDelta {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : C(I, ℝ) :=
  empTttTransform y - empTttTransform x

@[simp]
theorem empDelta_apply {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (p : I) :
    empDelta x y p = empTttTransform y p - empTttTransform x p := by
  rfl

/-- Empirical excess wealth transform `W_{F_n}(p) = X̄_n - T_{F_n}(p)` (Section 5). -/
noncomputable def empExcessWealth {n : ℕ} (x : Fin n → ℝ) : C(I, ℝ) :=
  ContinuousMap.const I (empTttTransform x 1) - empTttTransform x

@[simp]
theorem empExcessWealth_apply {n : ℕ} (x : Fin n → ℝ) (p : I) :
    empExcessWealth x p = empTttTransform x 1 - empTttTransform x p := by
  rfl

/-- Empirical excess wealth difference `δ̂_{ew} = W_{G_m} - W_{F_n}`. -/
noncomputable def empEwDelta {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : C(I, ℝ) :=
  empExcessWealth y - empExcessWealth x

@[simp]
theorem empEwDelta_apply {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (p : I) :
    empEwDelta x y p = empExcessWealth y p - empExcessWealth x p := by
  rfl

/-- Empirical scaled TTT transform `S_{F_n}(p) = T_{F_n}(p) / X̄_n` (Section 4). -/
noncomputable def empScaledTtt {n : ℕ} (x : Fin n → ℝ) : C(I, ℝ) :=
  (empTttTransform x 1)⁻¹ • empTttTransform x

@[simp]
theorem empScaledTtt_apply {n : ℕ} (x : Fin n → ℝ) (p : I) :
    empScaledTtt x p = (empTttTransform x 1)⁻¹ * empTttTransform x p := by
  rfl

/-- Resampling rate `r_{n,m} = nm / (n + m)` (Section 3.1). -/
noncomputable def resampleRate (n m : ℕ) : ℝ :=
  ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))

theorem resampleRate_def (n m : ℕ) :
    resampleRate n m = ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ)) := by
  rfl

/-- Bootstrap resampling index action: given original sample `x : Fin n → ℝ` and multinomial
resampling indices `idx : Fin n → Fin n` (equivalently multinomial counts `M`), the bootstrap
sample is `x ∘ idx`. Under `uniformOn (Set.univ : Set (Fin n → Fin n))`, the count vector
`resampleCount idx` has the exact uniform multinomial distribution (`map_resampleCount_uniformOn`).
For matched pairs `(x, y)` with `n = m`, both samples use the shared `idx` (`M^{(1)} = M^{(2)}`). -/
noncomputable def bootstrapTttPValue {n m : ℕ}
    (r : ℝ≥0∞) (pairMeasure : Measure ((Fin n → Fin n) × (Fin m → Fin m)))
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  let stat := Real.sqrt (resampleRate n m) * phiFunctional r (empDelta x y)
  pairMeasure.real {ω | stat <
    Real.sqrt (resampleRate n m) *
      phiFunctional r (empDelta (x ∘ ω.1) (y ∘ ω.2) - empDelta x y)}

theorem bootstrapTttPValue_def {n m : ℕ}
    (r : ℝ≥0∞) (pairMeasure : Measure ((Fin n → Fin n) × (Fin m → Fin m)))
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bootstrapTttPValue r pairMeasure x y =
      pairMeasure.real {ω | Real.sqrt (resampleRate n m) * phiFunctional r (empDelta x y) <
        Real.sqrt (resampleRate n m) *
          phiFunctional r (empDelta (x ∘ ω.1) (y ∘ ω.2) - empDelta x y)} := by
  rfl

/-- Bootstrap p-value for excess wealth order (Section 5, parallel to Section 3.2). -/
noncomputable def bootstrapEwPValue {n m : ℕ}
    (r : ℝ≥0∞) (pairMeasure : Measure ((Fin n → Fin n) × (Fin m → Fin m)))
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  let stat := Real.sqrt (resampleRate n m) * phiFunctional r (empEwDelta x y)
  pairMeasure.real {ω | stat <
    Real.sqrt (resampleRate n m) *
      phiFunctional r (empEwDelta (x ∘ ω.1) (y ∘ ω.2) - empEwDelta x y)}

theorem bootstrapEwPValue_def {n m : ℕ}
    (r : ℝ≥0∞) (pairMeasure : Measure ((Fin n → Fin n) × (Fin m → Fin m)))
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bootstrapEwPValue r pairMeasure x y =
      pairMeasure.real {ω | Real.sqrt (resampleRate n m) * phiFunctional r (empEwDelta x y) <
        Real.sqrt (resampleRate n m) *
          phiFunctional r (empEwDelta (x ∘ ω.1) (y ∘ ω.2) - empEwDelta x y)} := by
  rfl

/-- Bootstrap $p$-value for the one-sample NBUE goodness-of-fit test (Section 4, line 339),
using the 1-sample rate `n` (repairing the copy-paste typo `r_{n,m}` in `L339`). -/
noncomputable def bootstrapNbuePValue {n : ℕ}
    (r : ℝ≥0∞) (bootMeasure : Measure (Fin n → Fin n)) (x : Fin n → ℝ) : ℝ :=
  let idC : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let stat := Real.sqrt (n : ℝ) * phiFunctional r (idC - empScaledTtt x)
  bootMeasure.real {ω | stat <
    Real.sqrt (n : ℝ) * phiFunctional r (empScaledTtt x - empScaledTtt (x ∘ ω))}

theorem bootstrapNbuePValue_def {n : ℕ}
    (r : ℝ≥0∞) (bootMeasure : Measure (Fin n → Fin n)) (x : Fin n → ℝ) :
    bootstrapNbuePValue r bootMeasure x =
      bootMeasure.real {ω |
        Real.sqrt (n : ℝ) *
            phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ - empScaledTtt x) <
          Real.sqrt (n : ℝ) * phiFunctional r (empScaledTtt x - empScaledTtt (x ∘ ω))} := by
  rfl

/-- Matched-pairs uniform bootstrap law on index pairs `(idx, idx)` corresponding to
`M^{(1)} = M^{(2)}` in Section 3.2. -/
noncomputable def matchedPairsBootLaw (n : ℕ) :
    Measure ((Fin n → Fin n) × (Fin n → Fin n)) :=
  (uniformOn (Set.univ : Set (Fin n → Fin n))).map (fun idx ↦ (idx, idx))

theorem matchedPairsBootLaw_def (n : ℕ) :
    matchedPairsBootLaw n =
      (uniformOn (Set.univ : Set (Fin n → Fin n))).map (fun idx ↦ (idx, idx)) := by
  rfl

/-- Independent-sampling uniform bootstrap law `(M^{(1)}, M^{(2)})` in Section 3.2. -/
noncomputable def indepBootLaw (n m : ℕ) :
    Measure ((Fin n → Fin n) × (Fin m → Fin m)) :=
  (uniformOn (Set.univ : Set (Fin n → Fin n))).prod
    (uniformOn (Set.univ : Set (Fin m → Fin m)))

theorem indepBootLaw_def (n m : ℕ) :
    indepBootLaw n m =
      (uniformOn (Set.univ : Set (Fin n → Fin n))).prod
        (uniformOn (Set.univ : Set (Fin m → Fin m))) := by
  rfl

/-- Assumption 1 on the half-line `[0, ∞)`: `μ` is a probability measure supported on `[0, ∞)`
with `F(0) = 0`, continuously differentiable CDF on `[0, ∞)` with strictly positive density `f`
on `[0, ∞)`, and finite moment of order `2 + ε` for some `ε > 0`. -/
structure SatisfiesAss1HalfLine (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  support_nonneg : μ (Set.Iio 0) = 0
  cdf_zero : cdf μ 0 = 0
  eq_withDensity : μ = volume.withDensity fun x ↦ ENNReal.ofReal (if 0 ≤ x then f x else 0)
  contDiffOn_cdf : ContDiffOn ℝ 1 (cdf μ) (Set.Ici 0)
  hasDerivWithinAt_cdf : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (cdf μ) (f x) (Set.Ici 0) x
  continuousOn_density : ContinuousOn f (Set.Ici 0)
  pos_density : ∀ x : ℝ, 0 ≤ x → 0 < f x
  finite_moment_two_add : ∃ ε : ℝ, 0 < ε ∧ Integrable (fun x : ℝ ↦ |x| ^ (2 + ε)) μ

/-- Alternative reading of Assumption 1 on all of `ℝ`: `cdf μ` is `C^1` on `ℝ` with density `f`
strictly positive on `(0, ∞)` and `cdf μ 0 = 0`, plus finite `(2 + ε)`-th moment. -/
structure SatisfiesAss1Real (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  support_nonneg : μ (Set.Iio 0) = 0
  cdf_zero : cdf μ 0 = 0
  eq_withDensity : μ = volume.withDensity fun x ↦ ENNReal.ofReal (if 0 ≤ x then f x else 0)
  contDiff_cdf : ContDiff ℝ 1 (cdf μ)
  hasDerivAt_cdf : ∀ x : ℝ, HasDerivAt (cdf μ) (if 0 ≤ x then f x else 0) x
  pos_density : ∀ x : ℝ, 0 < x → 0 < f x
  finite_moment_two_add : ∃ ε : ℝ, 0 < ε ∧ Integrable (fun x : ℝ ↦ |x| ^ (2 + ε)) μ

/-- Covariance condition from Section 3.1 (line 279) for the bivariate Gaussian field `B` on
`[0, 1]^2` associated with copula `C`. -/
def HasCopulaBridgeCovariance {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω')
    (B : ℝ → ℝ → Ω' → ℝ) (C : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, Integrable (B x y) μ') ∧
  (∀ x y, ∫ ω, B x y ω ∂μ' = 0) ∧
  (∀ x₁ y₁ x₂ y₂, x₁ ∈ Set.Icc (0 : ℝ) 1 → y₁ ∈ Set.Icc (0 : ℝ) 1 →
    x₂ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
    Integrable (fun ω ↦ B x₁ y₁ ω * B x₂ y₂ ω) μ' ∧
    cov[B x₁ y₁, B x₂ y₂; μ'] = C (min x₁ x₂) (min y₁ y₂) - C x₁ y₁ * C x₂ y₂)

theorem hasCopulaBridgeCovariance_iff {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω')
    (B : ℝ → ℝ → Ω' → ℝ) (C : ℝ → ℝ → ℝ) :
    HasCopulaBridgeCovariance μ' B C ↔
      (∀ x y, Integrable (B x y) μ') ∧
      (∀ x y, ∫ ω, B x y ω ∂μ' = 0) ∧
      (∀ x₁ y₁ x₂ y₂, x₁ ∈ Set.Icc (0 : ℝ) 1 → y₁ ∈ Set.Icc (0 : ℝ) 1 →
        x₂ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
        Integrable (fun ω ↦ B x₁ y₁ ω * B x₂ y₂ ω) μ' ∧
        cov[B x₁ y₁, B x₂ y₂; μ'] = C (min x₁ x₂) (min y₁ y₂) - C x₁ y₁ * C x₂ y₂) :=
  Iff.rfl

/-- Formula for the limiting TTT process `T_H(p)` from Theorem 1 (line 285) at `p ∈ (0, 1)`. -/
noncomputable def limitTttIntegrand (H : Measure ℝ) (f : ℝ → ℝ) (B₁ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (1 - p) * B₁ p / f (H.quantile p) + ∫ y in Set.Ioo (0 : ℝ) p, B₁ y / f (H.quantile y)

theorem limitTttIntegrand_def (H : Measure ℝ) (f : ℝ → ℝ) (B₁ : ℝ → ℝ) (p : ℝ) :
    limitTttIntegrand H f B₁ p =
      (1 - p) * B₁ p / f (H.quantile p) + ∫ y in Set.Ioo (0 : ℝ) p, B₁ y / f (H.quantile y) := by
  rfl

/-- Formula for the limiting excess wealth process `W_H(p)` from Corollary 2 (line 358)
at `p ∈ (0, 1)`. -/
noncomputable def limitEwIntegrand (H : Measure ℝ) (f : ℝ → ℝ) (B₁ : ℝ → ℝ) (p : ℝ) : ℝ :=
  -((1 - p) * B₁ p / f (H.quantile p)) + ∫ y in Set.Ioo p (1 : ℝ), B₁ y / f (H.quantile y)

theorem limitEwIntegrand_def (H : Measure ℝ) (f : ℝ → ℝ) (B₁ : ℝ → ℝ) (p : ℝ) :
    limitEwIntegrand H f B₁ p =
      -((1 - p) * B₁ p / f (H.quantile p)) +
        ∫ y in Set.Ioo p (1 : ℝ), B₁ y / f (H.quantile y) := by
  rfl

end Papers.arxiv_2310_13339
