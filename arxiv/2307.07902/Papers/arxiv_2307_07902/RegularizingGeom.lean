module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v3),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07902.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Geometric Regularization: Regularizing Functions, Domains, and Principal Indices

Complete formalization of Sections 5.1–5.3 of Gerhard Schindl, *"On the regularization of
sequences and associated weight functions"* (`arXiv:2307.07902v3`) under standard Lean axioms;
see `Papers/arxiv_2307_07902/SlopeIntervals.lean` for Section 5.4.

## Main declarations

* **Regularizing functions and domains**: `IsRegularizingFun.blowupPoint_ne_bot`,
  `IsRegularizingFun.coe_lt_blowupPoint_iff`, `IsRegularizingFun.continuousOn`,
  `IsRegularizingFun.exists_mem_regularizingDomain_eq_ofReal`,
  `isRegularizingFun_ofReal_exp`, `isRegularizingFun_inv_sub`,
  `IsRegularizingFun.regularizingDomain_eq`, `regularizingDomain_top`.
* **Geometric notions**: `IsRegularizingFun.comp_orderIso_symm`, `stripeSet_comp_orderIso_symm`,
  `supportingSegment_nonempty`, `supportingSegment_finite`,
  `le_of_mem_stripeSet`, `point_mem_supportingSegment_iff`,
  `exists_le_supportingSegment_eq_singleton_zero`.
* **Principal indices**: `isPrincipalIndex_zero`, `isPrincipalIndex_floorPrincipalIndex`,
  `isPrincipalIndex_prevPrincipalIndex`, `IsRegularizingFun.infinite_principalIndex`,
  `infinite_principalIndex_top_of_slopeLiminf_eq_top`,
  `principalIndex_top_eq_singleton_zero_of_slopeLiminf_eq_bot`,
  `finite_principalIndex_top_iff_of_slopeLiminf_eq_coe`,
  `principalFiniteCounterexample`,
  `IsRegularizingFun.line_le_of_finite_principalIndex`,
  `IsRegularizingFun.finite_principalIndex_iff_of_blowupPoint_eq_coe`,
  `IsRegularizingFun.le_slopeLiminf_of_finite_principalIndex`,
  `IsRegularizingFun.infinite_principalIndex_of_slopeLiminf_lt`,
  `IsRegularizingFun.finite_principalIndex_of_lt_slopeLiminf`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 5.1 (`\label{regufunctionsect}`,
  L753–769): regularizing functions, blow-up threshold `T`, continuity, standard kernels, and
  natural domain `J^φ`.
* `arXiv:2307.07902v3`, Section 5.2 (`\label{geomnotsect}`, L770–810): order-isomorphism
  reparametrization `φ ∘ ψ⁻¹`, stripe `B_t`, supporting segment `D_t` properties `(2.1)`–`(2.2)`,
  and small-`t` stabilization at `S_0`.
* `arXiv:2307.07902v3`, Section 5.3 (`\label{principalsect}`, L812–850): principal indices
  `(i)`–`(iv)`, finite vs.
  infinite principal index criteria.

## Formalization Notes

* `arXiv:2307.07902v3`, Section 5.3, item `(iii)` (L820): states for `φ = +∞` and finite `a_ι`
  that `a_p / p ≥ a_ι` for all sufficiently large `p ≥ 1` suffices for finitely many principal
  indices without normalizing `a_0 ≤ 0`. `principalFiniteCounterexample` (`a_0 = 2`,
  `a_p = 1 / p` for `p ≥ 1`) satisfies `a_ι = 0` and `a_p / p > 0` for all `p ≥ 1`, yet every
  `p ∈ ℕ` is a principal index; `finite_principalIndex_top_iff_of_slopeLiminf_eq_coe` gives the
  exact characterization (and `finite_principalIndex_top_of_eventually_le` restores sufficiency
  under `a_0 ≤ 0`).
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 5.1: Regularizing functions and the natural domain `J^φ` -/

private lemma ereal_le_of_forall_coe_lt {x y : EReal}
    (h : ∀ r : ℝ, (r : EReal) < x → (r : EReal) ≤ y) : x ≤ y := by
  induction x with
  | bot => exact bot_le
  | coe x₀ =>
    induction y with
    | bot =>
      exact absurd (h (x₀ - 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe y₀ =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      have := EReal.coe_le_coe_iff.mp
        (h ((x₀ + y₀) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith)))
      linarith
  | top =>
    induction y with
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe y₀ =>
      have := EReal.coe_le_coe_iff.mp (h (y₀ + 1) (EReal.coe_lt_top _))
      linarith

private lemma blowupPoint_eq_witness {φ : ℝ → ℝ≥0∞} {T : EReal}
    (hT_lt : ∀ t : ℝ, (t : EReal) < T ↔ φ t < ⊤) : blowupPoint φ = T := by
  rw [blowupPoint_def]
  refine le_antisymm (sSup_le fun x ⟨t, ht, hx⟩ ↦ hx ▸ ((hT_lt t).mpr ht).le)
    (ereal_le_of_forall_coe_lt fun t ht ↦ le_sSup ⟨t, (hT_lt t).mp ht, rfl⟩)

/-- A regularizing function is monotone non-decreasing on `ℝ`. -/
theorem IsRegularizingFun.monotone {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) : Monotone φ :=
  (isRegularizingFun_iff.mp hφ).1

/-- Any regularizing kernel or constant `⊤` kernel is monotone non-decreasing on `ℝ`. -/
theorem monotone_of_reg_or_top {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ ∨ φ = ⊤) :
    Monotone φ :=
  hφ.elim IsRegularizingFun.monotone fun h ↦ h ▸ monotone_const

/-- A regularizing function tends to `0` at `-∞`. -/
theorem IsRegularizingFun.tendsto_atBot {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) :
    Tendsto φ atBot (𝓝 0) := (isRegularizingFun_iff.mp hφ).2.1

/-- The blow-up threshold of a regularizing function is strictly greater than `-∞`. -/
theorem IsRegularizingFun.blowupPoint_ne_bot {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) :
    blowupPoint φ ≠ ⊥ := by
  rcases (isRegularizingFun_iff.mp hφ).2.2 with ⟨T, hT_bot, hT_lt, -, -⟩
  rwa [blowupPoint_eq_witness hT_lt]

/-- A regularizing function is finite at `t` iff `t` lies strictly below its blow-up point. -/
theorem IsRegularizingFun.coe_lt_blowupPoint_iff {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    {t : ℝ} : (t : EReal) < blowupPoint φ ↔ φ t < ⊤ := by
  rcases (isRegularizingFun_iff.mp hφ).2.2 with ⟨T, -, hT_lt, -, -⟩
  exact blowupPoint_eq_witness hT_lt ▸ hT_lt t

/-- A regularizing function equals `+∞` iff `blowupPoint φ ≤ t`. -/
theorem IsRegularizingFun.apply_eq_top_iff {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) {t : ℝ} :
    φ t = ⊤ ↔ blowupPoint φ ≤ (t : EReal) := by
  rw [← not_lt, hφ.coe_lt_blowupPoint_iff, lt_top_iff_ne_top, not_not]

/-- If `blowupPoint φ ≤ t`, then `φ t = ⊤`. -/
theorem IsRegularizingFun.apply_eq_top_of_blowupPoint_le {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {t : ℝ} (ht : blowupPoint φ ≤ (t : EReal)) : φ t = ⊤ :=
  hφ.apply_eq_top_iff.mpr ht

/-- Real-valued continuity of `t ↦ (φ t).toReal` below `blowupPoint φ`. -/
theorem IsRegularizingFun.continuousOn_toReal {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) :
    ContinuousOn (fun t : ℝ ↦ (φ t).toReal) {t : ℝ | (t : EReal) < blowupPoint φ} := by
  rcases (isRegularizingFun_iff.mp hφ).2.2 with ⟨T, -, hT_lt, hcont, -⟩
  rwa [blowupPoint_eq_witness hT_lt]

/-- Continuity of a regularizing function `φ` into `ℝ≥0∞` below `blowupPoint φ`. -/
theorem IsRegularizingFun.continuousOn {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) :
    ContinuousOn φ {t : ℝ | (t : EReal) < blowupPoint φ} :=
  (ENNReal.continuous_ofReal.comp_continuousOn hφ.continuousOn_toReal).congr fun _ ht ↦
    (ENNReal.ofReal_toReal (hφ.coe_lt_blowupPoint_iff.mp ht).ne).symm

/-- Dichotomy for `blowupPoint φ`: either `+∞` with limit `+∞` at `+∞`, or a finite real `T₀` with
left-hand limit `+∞` at `T₀`. -/
theorem IsRegularizingFun.blowupPoint_cases {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) :
    (blowupPoint φ = ⊤ ∧ Tendsto φ atTop (𝓝 ⊤)) ∨
      ∃ T₀ : ℝ, blowupPoint φ = (T₀ : EReal) ∧ Tendsto φ (𝓝[<] T₀) (𝓝 ⊤) := by
  rcases (isRegularizingFun_iff.mp hφ).2.2 with ⟨T, -, hT_lt, -, hcases⟩
  rwa [blowupPoint_eq_witness hT_lt]

/-- When `blowupPoint φ = T₀`, `φ` tends to `⊤` along `𝓝[<] T₀`. -/
theorem IsRegularizingFun.tendsto_nhdsWithin_lt_of_blowupPoint_eq_coe {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) :
    Tendsto φ (𝓝[<] T₀) (𝓝 ⊤) := by
  rcases hφ.blowupPoint_cases with ⟨htop, -⟩ | ⟨T₁, hcoe, hlim⟩
  · exact absurd (hT.symm.trans htop) (EReal.coe_ne_top T₀)
  · rwa [EReal.coe_eq_coe_iff.mp (hT.symm.trans hcoe)]

/-- A regularizing function is never identically `⊤`. -/
theorem IsRegularizingFun.ne_top {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ) : φ ≠ ⊤ := by
  intro htop
  rcases hφ.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, -⟩
  · have h0 : φ 0 < ⊤ := hφ.coe_lt_blowupPoint_iff.mp (by simp [hT])
    simp [htop] at h0
  · have h1 : φ (T₀ - 1) < ⊤ :=
      hφ.coe_lt_blowupPoint_iff.mp (hT ▸ EReal.coe_lt_coe_iff.mpr (by linarith))
    simp [htop] at h1

/-- The set `{t : ℝ | (t : EReal) < x}` is open for every `x : EReal`. -/
theorem isOpen_lt_ereal (x : EReal) : IsOpen {t : ℝ | (t : EReal) < x} := by
  induction x with
  | bot => exact (by ext t; simp : {t : ℝ | (t : EReal) < ⊥} = ∅) ▸ isOpen_empty
  | coe r =>
    exact (by ext t; exact EReal.coe_lt_coe_iff :
      {t : ℝ | (t : EReal) < (r : EReal)} = Set.Iio r) ▸ isOpen_Iio
  | top => exact (by ext t; simp : {t : ℝ | (t : EReal) < ⊤} = Set.univ) ▸ isOpen_univ

/-- For a regularizing function `φ`, `regularizingDomain a φ` equals `{t : ℝ | t < blowupPoint φ}`
independently of `a`. -/
theorem IsRegularizingFun.regularizingDomain_eq {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (a : ℕ → ℝ) : regularizingDomain a φ = {t : ℝ | (t : EReal) < blowupPoint φ} := by
  ext t; simp [mem_regularizingDomain_iff, hφ.ne_top, hφ.coe_lt_blowupPoint_iff]

/-- When `blowupPoint φ = ⊤`, `regularizingDomain a φ = Set.univ`. -/
theorem IsRegularizingFun.regularizingDomain_eq_univ {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) : regularizingDomain a φ = Set.univ := by
  ext t; simp [hφ.regularizingDomain_eq a, hT]

/-- When `blowupPoint φ = T₀`, `regularizingDomain a φ = Set.Iio T₀`. -/
theorem IsRegularizingFun.regularizingDomain_eq_Iio {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) (a : ℕ → ℝ) :
    regularizingDomain a φ = Set.Iio T₀ := by
  rw [hφ.regularizingDomain_eq, hT]; ext t; exact EReal.coe_lt_coe_iff

/-- For a regularizing function `φ`, `regularizingDomain a φ` is open. -/
theorem IsRegularizingFun.isOpen_regularizingDomain {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (a : ℕ → ℝ) : IsOpen (regularizingDomain a φ) :=
  hφ.regularizingDomain_eq a ▸ isOpen_lt_ereal (blowupPoint φ)

/-- For a regularizing function `φ`, `regularizingDomain a φ` is nonempty. -/
theorem IsRegularizingFun.regularizingDomain_nonempty {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (a : ℕ → ℝ) : (regularizingDomain a φ).Nonempty := by
  rcases hφ.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, -⟩
  · rw [hφ.regularizingDomain_eq_univ hT]; exact Set.univ_nonempty
  · rw [hφ.regularizingDomain_eq_Iio hT]; exact ⟨T₀ - 1, by simp⟩

/-- For `φ = ⊤`, `regularizingDomain a ⊤` is `{t : ℝ | t < slopeLiminf a}`. -/
theorem regularizingDomain_top (a : ℕ → ℝ) :
    regularizingDomain a ⊤ = {t : ℝ | (t : EReal) < slopeLiminf a} := by
  ext t; simp [mem_regularizingDomain_iff]

/-- For `φ = ⊤`, `regularizingDomain a ⊤` is open. -/
theorem isOpen_regularizingDomain_top (a : ℕ → ℝ) : IsOpen (regularizingDomain a ⊤) :=
  regularizingDomain_top a ▸ isOpen_lt_ereal (slopeLiminf a)

/-- For `φ = ⊤`, `regularizingDomain a ⊤` is nonempty iff `slopeLiminf a ≠ ⊥`. -/
theorem regularizingDomain_top_nonempty_iff {a : ℕ → ℝ} :
    (regularizingDomain a ⊤).Nonempty ↔ slopeLiminf a ≠ ⊥ := by
  rw [regularizingDomain_top]
  induction h : slopeLiminf a with
  | bot => simp
  | coe c =>
    exact ⟨fun _ ↦ EReal.coe_ne_bot c, fun _ ↦ ⟨c - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩
  | top => exact ⟨fun _ ↦ top_ne_bot, fun _ ↦ ⟨0, EReal.coe_lt_top 0⟩⟩

/-- Intermediate value property: every positive finite real value is attained by `φ` on
`regularizingDomain a φ`. -/
theorem IsRegularizingFun.exists_mem_regularizingDomain_eq_ofReal {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ regularizingDomain a φ, φ t = ENNReal.ofReal r := by
  have hev_bot : ∀ᶠ t : ℝ in atBot, (t : EReal) < blowupPoint φ ∧ φ t < ENNReal.ofReal r := by
    refine Eventually.and ?_
      (hφ.tendsto_atBot.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hr)))
    rcases hφ.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, -⟩
    · exact Filter.Eventually.of_forall fun t ↦ by simp [hT]
    · exact (eventually_lt_atBot T₀).mono fun t ht ↦ hT ▸ EReal.coe_lt_coe_iff.mpr ht
  obtain ⟨t₁, ht₁_dom, ht₁_lt⟩ := hev_bot.exists
  have ht₂_ex : ∃ t₂ : ℝ, t₁ ≤ t₂ ∧ (t₂ : EReal) < blowupPoint φ ∧ ENNReal.ofReal r < φ t₂ := by
    rcases hφ.blowupPoint_cases with ⟨hT, hlim⟩ | ⟨T₀, hT, hlim⟩
    · obtain ⟨t₂, ht₁₂, hgt⟩ := ((eventually_ge_atTop t₁).and
        (hlim.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top))).exists
      exact ⟨t₂, ht₁₂, by simp [hT], hgt⟩
    · have ht₁_T₀ : t₁ < T₀ := EReal.coe_lt_coe_iff.mp (hT ▸ ht₁_dom)
      have hev₁ : ∀ᶠ t : ℝ in 𝓝[<] T₀, t₁ < t ∧ t < T₀ :=
        ((eventually_gt_nhds ht₁_T₀).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨t₂, ⟨ht₁₂, ht₂_T₀⟩, hgt⟩ :=
        (hev₁.and (hlim.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top))).exists
      exact ⟨t₂, ht₁₂.le, hT ▸ EReal.coe_lt_coe_iff.mpr ht₂_T₀, hgt⟩
  obtain ⟨t₂, ht₁₂, ht₂_dom, ht₂_gt⟩ := ht₂_ex
  have hsub : Set.Icc t₁ t₂ ⊆ {t : ℝ | (t : EReal) < blowupPoint φ} := fun t ht ↦
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) ht₂_dom
  have hle₁ : (φ t₁).toReal ≤ r := by
    simpa [ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ht₁_lt.le
  have hle₂ : r ≤ (φ t₂).toReal := by
    simpa [ENNReal.toReal_ofReal hr.le] using
      ENNReal.toReal_mono (hφ.coe_lt_blowupPoint_iff.mp ht₂_dom).ne ht₂_gt.le
  obtain ⟨t, ht_mem, htr⟩ := intermediate_value_Icc ht₁₂ (hφ.continuousOn_toReal.mono hsub)
    ⟨hle₁, hle₂⟩
  refine ⟨t, (hφ.regularizingDomain_eq a).symm ▸ hsub ht_mem, ?_⟩
  rw [← htr, ENNReal.ofReal_toReal (hφ.coe_lt_blowupPoint_iff.mp (hsub ht_mem)).ne]

/-- Every positive natural number `p ≥ 1` is attained by a regularizing function on `J^φ`. -/
theorem IsRegularizingFun.exists_mem_regularizingDomain_eq_natCast {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (a : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ t ∈ regularizingDomain a φ, φ t = (p : ℝ≥0∞) := by
  obtain ⟨t, ht, hval⟩ := hφ.exists_mem_regularizingDomain_eq_ofReal a
    (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < p)
  exact ⟨t, ht, by simpa [ENNReal.ofReal_natCast] using hval⟩

/-- Every natural number is dominated by `φ t` at some `t ∈ regularizingDomain a φ`. -/
theorem IsRegularizingFun.exists_mem_regularizingDomain_natCast_le {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (a : ℕ → ℝ) (p : ℕ) :
    ∃ t ∈ regularizingDomain a φ, (p : ℝ≥0∞) ≤ φ t := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨t, ht⟩ := hφ.regularizingDomain_nonempty a; exact ⟨t, ht, by simp⟩
  · obtain ⟨t, ht, hval⟩ := hφ.exists_mem_regularizingDomain_eq_natCast a hp
    exact ⟨t, ht, hval.ge⟩

/-- The exponential kernel `t ↦ ENNReal.ofReal (Real.exp t)` is a regularizing function. -/
theorem isRegularizingFun_ofReal_exp :
    IsRegularizingFun (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) := by
  rw [isRegularizingFun_iff]
  refine ⟨fun x y hxy ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hxy),
    by simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_atBot, ⊤, top_ne_bot,
    fun t ↦ by simp [ENNReal.ofReal_lt_top],
    Real.continuous_exp.continuousOn.congr fun t _ ↦ ENNReal.toReal_ofReal (Real.exp_pos t).le,
    Or.inl ⟨rfl, ENNReal.tendsto_ofReal_nhds_top.mpr Real.tendsto_exp_atTop⟩⟩

/-- The blow-up point of `t ↦ ENNReal.ofReal (Real.exp t)` is `⊤`. -/
@[simp]
theorem blowupPoint_ofReal_exp :
    blowupPoint (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) = ⊤ :=
  blowupPoint_eq_witness fun t ↦ by simp [ENNReal.ofReal_lt_top]

private lemma neg_one_div_sub_eq_inv (t T₀ : ℝ) : -1 / (t - T₀) = (T₀ - t)⁻¹ := by
  rw [neg_div, one_div, ← inv_neg, neg_sub]

/-- Standard finite-blow-up regularizing function `t ↦ -1 / (t - T₀)` for `t < T₀` and `⊤` for
`t ≥ T₀`. -/
theorem isRegularizingFun_inv_sub (T₀ : ℝ) :
    IsRegularizingFun (fun t : ℝ ↦ if t < T₀ then ENNReal.ofReal (-1 / (t - T₀)) else ⊤) := by
  rw [isRegularizingFun_iff]
  refine ⟨?_, ?_, (T₀ : EReal), EReal.coe_ne_bot T₀, ?_, ?_, Or.inr ⟨T₀, rfl, ?_⟩⟩
  · intro x y hxy
    by_cases hy : y < T₀
    · simp only [lt_of_le_of_lt hxy hy, hy, ↓reduceIte, neg_one_div_sub_eq_inv]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) (by linarith))
    · simp [hy]
  · have hsub : Tendsto (fun t : ℝ ↦ T₀ - t) atBot atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atBot.mpr ⟨T₀ - b, fun _ ht ↦ by linarith⟩
    have hinv : Tendsto (fun t : ℝ ↦ -1 / (t - T₀)) atBot (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hsub).congr fun t ↦ (neg_one_div_sub_eq_inv t T₀).symm
    refine (by simpa using ENNReal.tendsto_ofReal hinv :
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal (-1 / (t - T₀))) atBot (𝓝 0)).congr' ?_
    filter_upwards [eventually_lt_atBot T₀] with t ht; simp [ht]
  · intro t; rw [EReal.coe_lt_coe_iff]; by_cases ht : t < T₀ <;> simp [ht, ENNReal.ofReal_lt_top]
  · have hset : {t : ℝ | (t : EReal) < (T₀ : EReal)} = Set.Iio T₀ := by
      ext t; exact EReal.coe_lt_coe_iff
    rw [hset]
    have hcont : ContinuousOn (fun t : ℝ ↦ (-1 : ℝ) / (t - T₀)) (Set.Iio T₀) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Iio T₀)).div
        (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_ne_zero_of_ne (ne_of_lt ht)
    refine hcont.congr fun t ht ↦ ?_
    have hpos : 0 < -1 / (t - T₀) := neg_one_div_sub_eq_inv t T₀ ▸ inv_pos.mpr (sub_pos.mpr ht)
    simp [Set.mem_Iio.mp ht, ENNReal.toReal_ofReal hpos.le]
  · have hcont : Tendsto (fun t : ℝ ↦ T₀ - t) (𝓝[<] T₀) (𝓝 0) := sub_self T₀ ▸
      (((continuous_const.sub continuous_id).tendsto T₀).mono_left nhdsWithin_le_nhds)
    have hsub : Tendsto (fun t : ℝ ↦ T₀ - t) (𝓝[<] T₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
        (eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht)
    have hinv : Tendsto (fun t : ℝ ↦ -1 / (t - T₀)) (𝓝[<] T₀) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsub).congr fun t ↦ (neg_one_div_sub_eq_inv t T₀).symm
    exact (ENNReal.tendsto_ofReal_nhds_top.mpr hinv).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [Set.mem_Iio.mp ht])

/-- The blow-up point of `t ↦ if t < T₀ then ENNReal.ofReal (-1 / (t - T₀)) else ⊤` is `T₀`. -/
@[simp]
theorem blowupPoint_inv_sub (T₀ : ℝ) :
    blowupPoint (fun t : ℝ ↦ if t < T₀ then ENNReal.ofReal (-1 / (t - T₀)) else ⊤) =
      (T₀ : EReal) :=
  blowupPoint_eq_witness fun t ↦ by
    rw [EReal.coe_lt_coe_iff]; by_cases ht : t < T₀ <;> simp [ht, ENNReal.ofReal_lt_top]

/-! ### Section 5.2: Geometric notions, reparametrization, and supporting segments -/

private lemma orderIso_tendsto_atBot (ψ : ℝ ≃o ℝ) : Tendsto ψ atBot atBot :=
  tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨ψ.symm b, fun _ hx ↦ ψ.le_symm_apply.mp hx⟩

private lemma orderIso_tendsto_atTop (ψ : ℝ ≃o ℝ) : Tendsto ψ atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨ψ.symm b, fun _ hx ↦ ψ.symm_apply_le.mp hx⟩

/-- Reparametrizing a regularizing function `φ` by an order isomorphism `ψ : ℝ ≃o ℝ` yields a
regularizing function `φ ∘ ψ.symm`. -/
theorem IsRegularizingFun.comp_orderIso_symm {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (ψ : ℝ ≃o ℝ) : IsRegularizingFun (φ ∘ ψ.symm) := by
  rw [isRegularizingFun_iff]
  refine ⟨hφ.monotone.comp ψ.symm.monotone,
    hφ.tendsto_atBot.comp (orderIso_tendsto_atBot ψ.symm), ?_⟩
  rcases hφ.blowupPoint_cases with ⟨hT, hlim⟩ | ⟨T₀, hT, hlim⟩
  · refine ⟨⊤, top_ne_bot, fun t ↦ ?_,
      hφ.continuousOn_toReal.comp ψ.symm.continuous.continuousOn fun t _ ↦ by simp [hT],
      Or.inl ⟨rfl, hlim.comp (orderIso_tendsto_atTop ψ.symm)⟩⟩
    simpa [Function.comp, hT] using (hφ.coe_lt_blowupPoint_iff (t := ψ.symm t))
  · refine ⟨(ψ T₀ : EReal), EReal.coe_ne_bot _, fun t ↦ ?_, ?_, Or.inr ⟨ψ T₀, rfl, ?_⟩⟩
    · have hlt_iff : t < ψ T₀ ↔ ψ.symm t < T₀ := by
        rw [← ψ.symm.lt_iff_lt, ψ.symm_apply_apply]
      rw [EReal.coe_lt_coe_iff, hlt_iff, ← EReal.coe_lt_coe_iff, ← hT]
      exact hφ.coe_lt_blowupPoint_iff
    · refine hφ.continuousOn_toReal.comp ψ.symm.continuous.continuousOn fun t ht ↦ ?_
      change (ψ.symm t : EReal) < blowupPoint φ
      rw [hT, EReal.coe_lt_coe_iff]
      simpa using ψ.symm.lt_iff_lt.mpr (EReal.coe_lt_coe_iff.mp ht)
    · have hcont : Tendsto ψ.symm (𝓝[<] ψ T₀) (𝓝 T₀) := by
        simpa using (ψ.symm.continuous.tendsto (ψ T₀)).mono_left nhdsWithin_le_nhds
      refine hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont ?_)
      exact eventually_nhdsWithin_of_forall fun _ ht ↦ by simpa using ψ.symm.lt_iff_lt.mpr ht

/-- Reparametrization by `ψ : ℝ ≃o ℝ` preserves whether `blowupPoint` is infinite. -/
theorem IsRegularizingFun.blowupPoint_comp_orderIso_symm_eq_top_iff {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) (ψ : ℝ ≃o ℝ) :
    blowupPoint (φ ∘ ψ.symm) = ⊤ ↔ blowupPoint φ = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun hT ↦ blowupPoint_eq_witness fun t ↦ ?_⟩
  · rcases hφ.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, -⟩
    · exact hT
    · have hfin : φ (ψ.symm (ψ T₀)) < ⊤ :=
        ((hφ.comp_orderIso_symm ψ).coe_lt_blowupPoint_iff (t := ψ T₀)).mp (by simp [htop])
      simp [ψ.symm_apply_apply, hφ.apply_eq_top_of_blowupPoint_le hT.le] at hfin
  · simpa [Function.comp, hT] using (hφ.coe_lt_blowupPoint_iff (t := ψ.symm t))

/-- The stripe `B_{\psi(t)}` for `φ ∘ ψ.symm` equals the original stripe `B_t` for `φ`. -/
@[simp]
theorem stripeSet_comp_orderIso_symm (φ : ℝ → ℝ≥0∞) (ψ : ℝ ≃o ℝ) (t : ℝ) :
    stripeSet (φ ∘ ψ.symm) (ψ t) = stripeSet φ t := by
  ext q; simp [mem_stripeSet_iff]

/-- A sequence point `S_p = (p, a_p)` lies in `stripeSet φ t` iff `(p : ℝ≥0∞) ≤ φ t`. -/
theorem point_mem_stripeSet_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ} {p : ℕ} :
    ((p : ℝ), a p) ∈ stripeSet φ t ↔ (p : ℝ≥0∞) ≤ φ t := by
  simp [mem_stripeSet_iff, Nat.cast_nonneg]

/-- The subtype `{q : ℕ // (q : ℝ≥0∞) ≤ φ t}` is always nonempty, witnessed by `0`. -/
theorem nonempty_stripeIndex (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := ⟨⟨0, by simp⟩⟩

/-- The set `{q : ℕ | (q : ℝ≥0∞) ≤ φ t}` is always nonempty, witnessed by `0`. -/
theorem stripeIndexSet_nonempty (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    {q : ℕ | (q : ℝ≥0∞) ≤ φ t}.Nonempty := ⟨0, by simp⟩

/-- A sequence point `S_p = (p, a_p)` lies on `supportingSegment a φ t` iff `(p : ℝ≥0∞) ≤ φ t`
and `a p - p t = supportingIntercept a φ t`. -/
theorem point_mem_supportingSegment_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ} {p : ℕ} :
    ((p : ℝ), a p) ∈ supportingSegment a φ t ↔
      (p : ℝ≥0∞) ≤ φ t ∧ a p - (p : ℝ) * t = supportingIntercept a φ t := by
  rw [mem_supportingSegment_iff, point_mem_stripeSet_iff]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by linarith⟩, fun ⟨hp, h⟩ ↦ ⟨hp, by linarith⟩⟩

/-- Whenever `t < slopeLiminf a`, there exists a threshold `M ≥ 1` above which
`a 0 < a p - p * t`. -/
theorem exists_cutoff_of_lt_slopeLiminf {a : ℕ → ℝ} {t : ℝ}
    (ht : (t : EReal) < slopeLiminf a) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ p ≥ M, a 0 < a p - (p : ℝ) * t := by
  have ht' : ∃ t' : ℝ, t < t' ∧ (t' : EReal) < slopeLiminf a := by
    induction h : slopeLiminf a with
    | bot => exact absurd (h ▸ ht) not_lt_bot
    | coe c =>
      have htc : t < c := EReal.coe_lt_coe_iff.mp (h ▸ ht)
      exact ⟨(t + c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨t + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨t', htt', ht'_lim⟩ := ht'
  rw [slopeLiminf_def] at ht'_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf ht'_lim)
  obtain ⟨K, hK⟩ := exists_nat_gt ((a 0 + 1) / (t' - t))
  refine ⟨max (max N 1) K, le_trans (le_max_right N 1) (le_max_left _ K), fun p hp ↦ ?_⟩
  have hpN : N ≤ p := le_trans (le_trans (le_max_left N 1) (le_max_left _ K)) hp
  have hp1 : 1 ≤ p := le_trans (le_trans (le_max_right N 1) (le_max_left _ K)) hp
  have hpK : K ≤ p := le_trans (le_max_right _ K) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : t' * (p : ℝ) < a p := (lt_div_iff₀ hp_pos).mp (EReal.coe_lt_coe_iff.mp (hN p hpN))
  have hdiff : 0 < t' - t := sub_pos.mpr htt'
  have hK' : a 0 + 1 < (K : ℝ) * (t' - t) := (div_lt_iff₀ hdiff).mp hK
  have hpK' : (K : ℝ) * (t' - t) ≤ (p : ℝ) * (t' - t) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpK) hdiff.le
  nlinarith

/-- For every `t ∈ regularizingDomain a φ`, there is a cutoff `M ≥ 1` above which `a p - p t`
strictly exceeds `a 0`, and a minimizing index `p₀ < M` with `(p₀ : ℝ≥0∞) ≤ φ t`. -/
theorem exists_bound_and_min_on_regularizingDomain {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ p : ℕ, (p : ℝ≥0∞) ≤ φ t → p ≥ M → a 0 < a p - (p : ℝ) * t) ∧
      ∃ p₀ : ℕ, p₀ < M ∧ (p₀ : ℝ≥0∞) ≤ φ t ∧
        ∀ p : ℕ, (p : ℝ≥0∞) ≤ φ t → a p₀ - (p₀ : ℝ) * t ≤ a p - (p : ℝ) * t := by
  have hM : ∃ M : ℕ, 1 ≤ M ∧
      ∀ p : ℕ, (p : ℝ≥0∞) ≤ φ t → p ≥ M → a 0 < a p - (p : ℝ) * t := by
    rcases mem_regularizingDomain_iff.mp ht with hfin | ⟨rfl, hlim⟩
    · refine ⟨⌊(φ t).toReal⌋₊ + 1, Nat.succ_pos _, fun p hp hpM ↦ ?_⟩
      have hle : (p : ℝ) ≤ (φ t).toReal := by simpa using ENNReal.toReal_mono hfin.ne hp
      exact absurd hpM (not_le.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hle)))
    · obtain ⟨M, hM1, hM⟩ := exists_cutoff_of_lt_slopeLiminf hlim
      exact ⟨M, hM1, fun p _ hp ↦ hM p hp⟩
  obtain ⟨M, hM1, htail⟩ := hM
  classical
  let S : Finset ℕ := (Finset.range M).filter fun q ↦ (q : ℝ≥0∞) ≤ φ t
  have h0S : 0 ∈ S := by simp [S, Nat.pos_of_ne_zero (by omega : M ≠ 0)]
  obtain ⟨p₀, hp₀S, hp₀min⟩ := S.exists_min_image (fun q : ℕ ↦ a q - (q : ℝ) * t) ⟨0, h0S⟩
  refine ⟨M, hM1, htail, p₀, Finset.mem_range.mp (Finset.mem_filter.mp hp₀S).1,
    (Finset.mem_filter.mp hp₀S).2, fun p hp ↦ ?_⟩
  by_cases hpM : p < M
  · exact hp₀min p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpM, hp⟩)
  · have h0 : a p₀ - (p₀ : ℝ) * t ≤ a 0 := by simpa using hp₀min 0 h0S
    linarith [htail p hp (not_lt.mp hpM)]

/-- For `t ∈ regularizingDomain a φ`, the intercepts `a_q - q t` over `(q : ℝ≥0∞) ≤ φ t` are
bounded below. -/
theorem bddBelow_supportingIntercept_range {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    BddBelow (Set.range fun p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t} ↦ a p - (p : ℝ) * t) := by
  obtain ⟨_, _, _, p₀, _, _, hmin⟩ := exists_bound_and_min_on_regularizingDomain ht
  exact ⟨a p₀ - (p₀ : ℝ) * t, Set.forall_mem_range.mpr fun q ↦ hmin q.1 q.2⟩

/-- For `t ∈ regularizingDomain a φ`, `{a q - q * t | (q : ℝ≥0∞) ≤ φ t}` is bounded below and
attains its minimum `supportingIntercept a φ t`. -/
theorem bddBelow_and_isLeast_supportingIntercept {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    BddBelow {x : ℝ | ∃ q : ℕ, (q : ℝ≥0∞) ≤ φ t ∧ a q - (q : ℝ) * t = x} ∧
      ∃ q : ℕ, (q : ℝ≥0∞) ≤ φ t ∧ a q - (q : ℝ) * t = supportingIntercept a φ t := by
  obtain ⟨_, _, _, p₀, _, hp₀_le, hmin⟩ := exists_bound_and_min_on_regularizingDomain ht
  refine ⟨⟨a p₀ - (p₀ : ℝ) * t, ?_⟩, p₀, hp₀_le, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hmin q hq
  · rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
    exact le_antisymm (le_ciInf fun q ↦ hmin q.1 q.2)
      (ciInf_le (bddBelow_supportingIntercept_range ht) ⟨p₀, hp₀_le⟩)

/-- Supporting-line inequality: for `t ∈ regularizingDomain a φ`, no point `S_p ∈ B_t` lies
strictly below `D_t`. -/
theorem le_of_mem_stripeSet {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) {p : ℕ} (hp : ((p : ℝ), a p) ∈ stripeSet φ t) :
    t * (p : ℝ) + supportingIntercept a φ t ≤ a p := by
  have hp' : (p : ℝ≥0∞) ≤ φ t := point_mem_stripeSet_iff.mp hp
  rw [supportingIntercept_apply]
  linarith [ciInf_le (bddBelow_supportingIntercept_range ht) ⟨p, hp'⟩]

/-- Intercept inequality `supportingIntercept a φ t ≤ a p - p t` for `(p : ℝ≥0∞) ≤ φ t` and
`t ∈ regularizingDomain a φ`. -/
theorem supportingIntercept_le {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) {p : ℕ} (hp : (p : ℝ≥0∞) ≤ φ t) :
    supportingIntercept a φ t ≤ a p - (p : ℝ) * t := by
  linarith [le_of_mem_stripeSet ht (a := a) (point_mem_stripeSet_iff.mpr hp)]

/-- Supporting-segment nonemptiness: for every `t ∈ regularizingDomain a φ`, at least one point
`S_p` lies on `D_t`. -/
theorem supportingSegment_nonempty {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t}.Nonempty := by
  obtain ⟨_, _, _, p₀, _, hp₀_le, hmin⟩ := exists_bound_and_min_on_regularizingDomain ht
  refine ⟨p₀, point_mem_supportingSegment_iff.mpr ⟨hp₀_le, le_antisymm ?_
    (supportingIntercept_le ht hp₀_le)⟩⟩
  rw [supportingIntercept_apply]
  have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
  exact le_ciInf fun q ↦ hmin q.1 q.2

/-- Supporting-segment finiteness: for every `t ∈ regularizingDomain a φ`, only finitely many
points `S_p` lie on `D_t`. -/
theorem supportingSegment_finite {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t}.Finite := by
  obtain ⟨M, _, htail, _, _, _, _⟩ := exists_bound_and_min_on_regularizingDomain ht
  refine (Set.finite_Iio M).subset fun p hp ↦ ?_
  obtain ⟨hp_le, hp_eq⟩ := point_mem_supportingSegment_iff.mp hp
  by_contra hpM
  have hgt : a 0 < a p - (p : ℝ) * t := htail p hp_le (not_lt.mp hpM)
  have hle0 : supportingIntercept a φ t ≤ a 0 := by
    simpa using supportingIntercept_le ht (by simp : ((0 : ℕ) : ℝ≥0∞) ≤ φ t)
  linarith

private lemma eq_zero_of_natCast_le_lt_one {p : ℕ} {x : ℝ≥0∞} (hp : (p : ℝ≥0∞) ≤ x) (hx : x < 1) :
    p = 0 := Nat.lt_one_iff.mp (by exact_mod_cast lt_of_le_of_lt hp hx)

/-- When `φ t = 0`, `stripeSet φ t` coincides with the vertical axis `{x = 0}`. -/
theorem stripeSet_of_apply_eq_zero {φ : ℝ → ℝ≥0∞} {t : ℝ} (h0 : φ t = 0) :
    stripeSet φ t = {q : ℝ × ℝ | q.1 = 0} := by
  ext q
  simp only [mem_stripeSet_iff, h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, Set.mem_ofPred]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- When `φ t < 1`, `S_0` is the unique sequence point in `stripeSet φ t`. -/
theorem stripeSet_points_eq_singleton_zero_of_lt_one (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (h1 : φ t < 1) : {p : ℕ | ((p : ℝ), a p) ∈ stripeSet φ t} = {0} := by
  ext p
  simp only [Set.mem_ofPred, point_mem_stripeSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hp ↦ eq_zero_of_natCast_le_lt_one hp h1, fun h ↦ by simp [h]⟩

/-- When `φ t < 1`, `supportingIntercept a φ t = a 0`. -/
theorem supportingIntercept_of_lt_one (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ} (h1 : φ t < 1) :
    supportingIntercept a φ t = a 0 := by
  rw [supportingIntercept_apply]
  have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
  have hconst :
      (fun p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t} ↦ a p - (p : ℝ) * t) = fun _ ↦ a 0 := by
    ext ⟨p, hp⟩; simp [eq_zero_of_natCast_le_lt_one hp h1]
  rw [hconst, ciInf_const]

/-- When `φ t < 1`, `S_0` is the unique sequence point on `supportingSegment a φ t`. -/
theorem supportingSegment_points_eq_singleton_zero_of_lt_one (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (h1 : φ t < 1) : {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t} = {0} := by
  ext p
  simp only [Set.mem_ofPred, point_mem_supportingSegment_iff, supportingIntercept_of_lt_one a h1,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, _⟩ ↦ eq_zero_of_natCast_le_lt_one hp h1, fun h ↦ by simp [h]⟩

/-- When `φ t = 0`, `supportingSegment a φ t` reduces to the singleton `{(0, a 0)}`. -/
theorem supportingSegment_of_apply_eq_zero (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ} (h0 : φ t = 0) :
    supportingSegment a φ t = {(0, a 0)} := by
  have h1 : φ t < 1 := by simp [h0]
  ext ⟨x, y⟩
  rw [mem_supportingSegment_iff, stripeSet_of_apply_eq_zero h0,
    supportingIntercept_of_lt_one a h1]
  simp only [Set.mem_ofPred, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hy⟩; exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩

/-- When `1 ≤ φ t`, the point `S_1 = (1, a 1)` belongs to `stripeSet φ t`. -/
theorem one_mem_stripeSet_of_one_le (a : ℕ → ℝ) {φ : ℝ → ℝ≥0∞} {t : ℝ} (h1 : 1 ≤ φ t) :
    ((1 : ℝ), a 1) ∈ stripeSet φ t := by simpa using h1

/-- Small-slope stabilization: whenever `regularizingDomain a φ` is nonempty (for regularizing `φ`
or `φ = ⊤`), all sufficiently negative slopes `t ≤ t₀` belong to `regularizingDomain a φ`, satisfy
`supportingIntercept a φ t = a 0`, and meet the sequence exclusively at `S_0`. -/
theorem exists_le_supportingSegment_eq_singleton_zero {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    ∃ t₀ ∈ regularizingDomain a φ, ∀ t ≤ t₀,
      t ∈ regularizingDomain a φ ∧
        {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t} = {0} ∧
        supportingIntercept a φ t = a 0 := by
  rcases hφ with hreg | rfl
  · obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨s₁, hs₁⟩ := Filter.eventually_atBot.mp
      (hreg.tendsto_atBot.eventually (Iio_mem_nhds zero_lt_one))
    refine ⟨min s₀ s₁, ?_, fun t ht ↦ ?_⟩
    · rw [hreg.regularizingDomain_eq] at hs₀ ⊢
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (min_le_left s₀ s₁)) hs₀
    · have hlt1 : φ t < 1 := hs₁ t (le_trans ht (min_le_right s₀ s₁))
      exact ⟨mem_regularizingDomain_iff.mpr (Or.inl (lt_trans hlt1 ENNReal.one_lt_top)),
        supportingSegment_points_eq_singleton_zero_of_lt_one a hlt1,
        supportingIntercept_of_lt_one a hlt1⟩
  · obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨B, hB⟩ := bddBelow_supportingIntercept_range hs₀
    let t₀ : ℝ := min (s₀ - 1) (s₀ - (a 0 - B) - 1)
    have ht₀_lt : t₀ < s₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht₀_dom : t₀ ∈ regularizingDomain a ⊤ := by
      rw [regularizingDomain_top] at hs₀ ⊢; exact lt_trans (EReal.coe_lt_coe_iff.mpr ht₀_lt) hs₀
    refine ⟨t₀, ht₀_dom, fun t ht ↦ ?_⟩
    have ht_dom : t ∈ regularizingDomain a ⊤ := by
      rw [regularizingDomain_top] at ht₀_dom ⊢
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht) ht₀_dom
    have hgt : ∀ p : ℕ, 1 ≤ p → a 0 < a p - (p : ℝ) * t := fun p hp ↦ by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      have h1 : t₀ ≤ s₀ - 1 := min_le_left _ _
      have h2 : t₀ ≤ s₀ - (a 0 - B) - 1 := min_le_right _ _
      have hBp : B ≤ a p - (p : ℝ) * s₀ := hB ⟨⟨p, le_top⟩, rfl⟩
      have hmul : s₀ - t ≤ (p : ℝ) * (s₀ - t) := le_mul_of_one_le_left (by linarith) hp1
      nlinarith
    have hint : supportingIntercept a ⊤ t = a 0 := by
      refine le_antisymm ?_ ?_
      · simpa using supportingIntercept_le ht_dom (le_top : ((0 : ℕ) : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t)
      · rw [supportingIntercept_apply]
        have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t} := nonempty_stripeIndex ⊤ t
        refine le_ciInf fun ⟨p, _⟩ ↦ ?_
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp
        · exact (hgt p hp).le
    refine ⟨ht_dom, ?_, hint⟩
    ext p
    rw [Set.mem_ofPred, point_mem_supportingSegment_iff, hint, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rfl
    · linarith [hgt p hp]

/-! ### Section 5.3: Principal indices and finiteness criteria -/

/-- An index `p` is principal iff `p = 0` or `slopeInterval a φ p` is nonempty. -/
theorem isPrincipalIndex_iff_zero_or_nonempty {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} :
    IsPrincipalIndex a φ p ↔ p = 0 ∨ (slopeInterval a φ p).Nonempty := by
  rw [isPrincipalIndex_iff, slopeInterval_def]; rfl

/-- `0` is always a principal index. -/
theorem isPrincipalIndex_zero (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) : IsPrincipalIndex a φ 0 :=
  isPrincipalIndex_iff.mpr (Or.inl rfl)

/-- Every index `p` with `t ∈ slopeInterval a φ p` is a principal index. -/
theorem isPrincipalIndex_of_mem_slopeInterval {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} {t : ℝ}
    (ht : t ∈ slopeInterval a φ p) : IsPrincipalIndex a φ p :=
  isPrincipalIndex_iff.mpr (Or.inr ⟨t, (mem_slopeInterval_iff.mp ht).1,
    (mem_slopeInterval_iff.mp ht).2⟩)

private lemma floorPrincipalIndex_mem (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    floorPrincipalIndex a φ p ≤ p ∧ IsPrincipalIndex a φ (floorPrincipalIndex a φ p) := by
  have hmem := Nat.sSup_mem (s := {q : ℕ | q ≤ p ∧ IsPrincipalIndex a φ q})
    ⟨0, Nat.zero_le p, isPrincipalIndex_zero a φ⟩ ⟨p, fun _ hq ↦ hq.1⟩
  rwa [← floorPrincipalIndex_def] at hmem

/-- `floorPrincipalIndex a φ p` is a principal index. -/
theorem isPrincipalIndex_floorPrincipalIndex (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    IsPrincipalIndex a φ (floorPrincipalIndex a φ p) := (floorPrincipalIndex_mem a φ p).2

/-- `floorPrincipalIndex a φ p ≤ p`. -/
theorem floorPrincipalIndex_le (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    floorPrincipalIndex a φ p ≤ p := (floorPrincipalIndex_mem a φ p).1

/-- Maximality of `floorPrincipalIndex a φ p` among principal indices `≤ p`. -/
theorem le_floorPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {q p : ℕ} (hq : q ≤ p)
    (hprin : IsPrincipalIndex a φ q) : q ≤ floorPrincipalIndex a φ p := by
  rw [floorPrincipalIndex_def]; exact le_csSup ⟨p, fun _ hk ↦ hk.1⟩ ⟨hq, hprin⟩

/-- `floorPrincipalIndex a φ p = p` when `p` is a principal index. -/
theorem floorPrincipalIndex_eq_self {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ}
    (hp : IsPrincipalIndex a φ p) : floorPrincipalIndex a φ p = p :=
  le_antisymm (floorPrincipalIndex_le a φ p) (le_floorPrincipalIndex le_rfl hp)

/-- `floorPrincipalIndex a φ 0 = 0`. -/
@[simp]
theorem floorPrincipalIndex_zero (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    floorPrincipalIndex a φ 0 = 0 := floorPrincipalIndex_eq_self (isPrincipalIndex_zero a φ)

/-- For `0 < p`, `prevPrincipalIndex a φ p` equals `floorPrincipalIndex a φ (p - 1)`. -/
theorem prevPrincipalIndex_eq_floorPrincipalIndex_sub_one (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) {p : ℕ}
    (hp : 0 < p) : prevPrincipalIndex a φ p = floorPrincipalIndex a φ (p - 1) := by
  rw [prevPrincipalIndex_def, floorPrincipalIndex_def]; congr 1; ext q
  exact and_congr_left' (Nat.lt_iff_le_pred hp)

/-- `prevPrincipalIndex a φ 0 = 0`. -/
@[simp]
theorem prevPrincipalIndex_zero (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) : prevPrincipalIndex a φ 0 = 0 := by
  rw [prevPrincipalIndex_def]; simp

/-- For `0 < p`, `prevPrincipalIndex a φ p` is a principal index. -/
theorem isPrincipalIndex_prevPrincipalIndex (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) {p : ℕ} (hp : 0 < p) :
    IsPrincipalIndex a φ (prevPrincipalIndex a φ p) :=
  prevPrincipalIndex_eq_floorPrincipalIndex_sub_one a φ hp ▸
    isPrincipalIndex_floorPrincipalIndex a φ (p - 1)

/-- For `0 < p`, `prevPrincipalIndex a φ p < p`. -/
theorem prevPrincipalIndex_lt (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) {p : ℕ} (hp : 0 < p) :
    prevPrincipalIndex a φ p < p :=
  prevPrincipalIndex_eq_floorPrincipalIndex_sub_one a φ hp ▸
    Nat.lt_of_le_pred hp (floorPrincipalIndex_le a φ (p - 1))

/-- Maximality of `prevPrincipalIndex a φ p` among principal indices `< p`. -/
theorem le_prevPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {q p : ℕ} (hq : q < p)
    (hprin : IsPrincipalIndex a φ q) : q ≤ prevPrincipalIndex a φ p := by
  rw [prevPrincipalIndex_def]; exact le_csSup ⟨p, fun _ hk ↦ hk.1.le⟩ ⟨hq, hprin⟩

private lemma exists_principalIndex_gt_of_slope {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (N : ℕ) {t : ℝ}
    (ht_dom : t ∈ regularizingDomain a φ) (ht_pos : 0 < t)
    (ht_stripe : ((N + 1 : ℕ) : ℝ≥0∞) ≤ φ t) (ht_gap : ∀ q ≤ N, a (N + 1) - a q < t) :
    ∃ p ∈ {p : ℕ | IsPrincipalIndex a φ p}, N < p := by
  obtain ⟨p, hp_seg⟩ := supportingSegment_nonempty ht_dom
  refine ⟨p, isPrincipalIndex_iff.mpr (Or.inr ⟨t, ht_dom, hp_seg⟩), ?_⟩
  by_contra hpN; push Not at hpN
  have hp_eq := (point_mem_supportingSegment_iff.mp hp_seg).2
  have hle := supportingIntercept_le ht_dom ht_stripe
  have hgap := ht_gap p hpN
  have hdiff : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) - (p : ℝ) := by
    have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hpN; push_cast; linarith
  linarith [le_mul_of_one_le_left ht_pos.le hdiff]

/-- If `φ` is a regularizing function with `blowupPoint φ = ⊤`, there exist infinitely many
principal indices. -/
theorem IsRegularizingFun.infinite_principalIndex {φ : ℝ → ℝ≥0∞} (hφ : IsRegularizingFun φ)
    (hT : blowupPoint φ = ⊤) (a : ℕ → ℝ) : {p : ℕ | IsPrincipalIndex a φ p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N
  obtain ⟨t₀, -, ht₀⟩ := hφ.exists_mem_regularizingDomain_natCast_le a (N + 1)
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun q ↦ a (N + 1) - a q
  let t : ℝ := max t₀ (max 1 (B + 1))
  have ht_dom : t ∈ regularizingDomain a φ := by rw [hφ.regularizingDomain_eq_univ hT]; trivial
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_left 1 (B + 1)) (le_max_right t₀ _))
  refine exists_principalIndex_gt_of_slope N ht_dom ht_pos
    (le_trans ht₀ (hφ.monotone (le_max_left t₀ _))) fun q hq ↦ ?_
  have hqB : a (N + 1) - a q ≤ B := Finset.le_sup' (fun k ↦ a (N + 1) - a k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  have hBt : B + 1 ≤ t := le_trans (le_max_right 1 (B + 1)) (le_max_right t₀ _)
  linarith

/-- For `φ = ⊤` with `slopeLiminf a = ⊤`, there exist infinitely many principal indices. -/
theorem infinite_principalIndex_top_of_slopeLiminf_eq_top {a : ℕ → ℝ} (ha : slopeLiminf a = ⊤) :
    {p : ℕ | IsPrincipalIndex a ⊤ p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun q ↦ a (N + 1) - a q
  let t : ℝ := max 1 (B + 1)
  have ht_dom : t ∈ regularizingDomain a ⊤ := by
    rw [regularizingDomain_top, ha]; exact EReal.coe_lt_top t
  refine exists_principalIndex_gt_of_slope N ht_dom
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 (B + 1))) le_top fun q hq ↦ ?_
  have hqB : a (N + 1) - a q ≤ B := Finset.le_sup' (fun k ↦ a (N + 1) - a k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  have hBt : B + 1 ≤ t := le_max_right 1 (B + 1)
  linarith

/-- For `φ = ⊤` with `slopeLiminf a = ⊥`, `0` is the unique principal index. -/
theorem principalIndex_top_eq_singleton_zero_of_slopeLiminf_eq_bot {a : ℕ → ℝ}
    (ha : slopeLiminf a = ⊥) : {p : ℕ | IsPrincipalIndex a ⊤ p} = {0} := by
  ext p; simp [isPrincipalIndex_iff, mem_regularizingDomain_iff, ha]

/-- When `{p : ℕ | IsPrincipalIndex a φ p}` is finite, its supremum is its largest principal
index. -/
theorem isPrincipalIndex_sSup_of_finite {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    IsPrincipalIndex a φ (sSup {p : ℕ | IsPrincipalIndex a φ p}) :=
  Nat.sSup_mem ⟨0, isPrincipalIndex_zero a φ⟩ hfin.bddAbove

/-- When `regularizingDomain a φ = Set.Iio L` and there are finitely many principal indices, the
largest principal point `S_{p₀}` lies on every supporting segment `D_t` for `t` sufficiently close
below `L`. -/
theorem mem_supportingSegment_max_of_finite {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {L : ℝ}
    (hmono : Monotone φ) (hdom : regularizingDomain a φ = Set.Iio L)
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    ∃ t₀ < L, ∀ t, t₀ < t → t < L →
      (((sSup {p : ℕ | IsPrincipalIndex a φ p} : ℕ) : ℝ),
        a (sSup {p : ℕ | IsPrincipalIndex a φ p})) ∈ supportingSegment a φ t := by
  let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
  have hp₀ : IsPrincipalIndex a φ p₀ := isPrincipalIndex_sSup_of_finite hfin
  have hmax : ∀ r : ℕ, IsPrincipalIndex a φ r → r ≤ p₀ := fun r hr ↦ le_csSup hfin.bddAbove hr
  change ∃ t₀ < L, ∀ t, t₀ < t → t < L → ((p₀ : ℝ), a p₀) ∈ supportingSegment a φ t
  rcases Nat.eq_zero_or_pos p₀ with hp₀_zero | hp₀_pos
  · refine ⟨L - 1, by linarith, fun t _ htL ↦ ?_⟩
    have ht_dom : t ∈ regularizingDomain a φ := by rwa [hdom]
    obtain ⟨r, hr_seg⟩ := supportingSegment_nonempty ht_dom
    have hr_le : r ≤ p₀ := hmax r (isPrincipalIndex_iff.mpr (Or.inr ⟨t, ht_dom, hr_seg⟩))
    have hr0 : r = p₀ := by omega
    rwa [← hr0]
  · rcases isPrincipalIndex_iff.mp hp₀ with hp₀0 | ⟨t₀, ht₀_dom, ht₀_seg⟩
    · exact absurd hp₀0 hp₀_pos.ne'
    refine ⟨t₀, by rwa [hdom] at ht₀_dom, fun t htt₀ htL ↦ ?_⟩
    have ht_dom : t ∈ regularizingDomain a φ := by rwa [hdom]
    obtain ⟨r, hr_seg⟩ := supportingSegment_nonempty ht_dom
    have hr_le : r ≤ p₀ := hmax r (isPrincipalIndex_iff.mpr (Or.inr ⟨t, ht_dom, hr_seg⟩))
    have hp₀_t₀ : (p₀ : ℝ≥0∞) ≤ φ t₀ := (point_mem_supportingSegment_iff.mp ht₀_seg).1
    have hineq₁ : a p₀ - (p₀ : ℝ) * t₀ ≤ a r - (r : ℝ) * t₀ :=
      (point_mem_supportingSegment_iff.mp ht₀_seg).2 ▸
        supportingIntercept_le ht₀_dom (le_trans (Nat.cast_le.mpr hr_le) hp₀_t₀)
    have hineq₂ : a r - (r : ℝ) * t ≤ a p₀ - (p₀ : ℝ) * t :=
      (point_mem_supportingSegment_iff.mp hr_seg).2 ▸
        supportingIntercept_le ht_dom (le_trans hp₀_t₀ (hmono htt₀.le))
    have hp₀_le_r : p₀ ≤ r := by
      by_contra hlt
      linarith [mul_pos (sub_pos.mpr (Nat.cast_lt.mpr (not_le.mp hlt))) (sub_pos.mpr htt₀)]
    rwa [← le_antisymm hr_le hp₀_le_r]

/-- Sharp finiteness characterization for `φ = ⊤` when `slopeLiminf a = a_ι ∈ ℝ`: there exist
finitely many principal indices iff the sequence eventually lies on or above a line of slope `a_ι`
passing through some `S_q`. -/
theorem finite_principalIndex_top_iff_of_slopeLiminf_eq_coe {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) :
    {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite ↔
      ∃ q : ℕ, ∀ p ≥ q, a q + ((p : ℝ) - (q : ℝ)) * a_ι ≤ a p := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := by
    rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff
  constructor
  · intro hfin
    let q := sSup {p : ℕ | IsPrincipalIndex a ⊤ p}
    obtain ⟨t₀, ht₀_lt, hseg⟩ := mem_supportingSegment_max_of_finite monotone_const hdom hfin
    refine ⟨q, fun p hpq ↦ ?_⟩
    rcases eq_or_lt_of_le hpq with rfl | hgt
    · simp
    by_contra hlt; push Not at hlt
    have hpq_pos : 0 < (p : ℝ) - (q : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
    let δ : ℝ := (a q + ((p : ℝ) - (q : ℝ)) * a_ι - a p) / (2 * ((p : ℝ) - (q : ℝ)))
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    let t : ℝ := max ((t₀ + a_ι) / 2) (a_ι - δ)
    have htt₀ : t₀ < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht_lt : t < a_ι := max_lt (by linarith) (by linarith)
    have ht_dom : t ∈ regularizingDomain a ⊤ := by rwa [hdom]
    have hq_seg : ((q : ℝ), a q) ∈ supportingSegment a ⊤ t := hseg t htt₀ ht_lt
    have hineq : a q - (q : ℝ) * t ≤ a p - (p : ℝ) * t :=
      (point_mem_supportingSegment_iff.mp hq_seg).2 ▸ supportingIntercept_le ht_dom le_top
    have ht_ge : a_ι - δ ≤ t := le_max_right _ _
    have hmul1 : ((p : ℝ) - (q : ℝ)) * (a_ι - t) ≤ ((p : ℝ) - (q : ℝ)) * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hpq_pos.le
    have hmul2 : ((p : ℝ) - (q : ℝ)) * δ = (a q + ((p : ℝ) - (q : ℝ)) * a_ι - a p) / 2 := by
      dsimp [δ]; field_simp
    linarith
  · rintro ⟨q, hline⟩
    refine (Set.finite_Iic q).subset fun p hp ↦ ?_
    change IsPrincipalIndex a ⊤ p at hp
    rw [Set.mem_Iic]; by_contra hpq; push Not at hpq
    rcases isPrincipalIndex_iff.mp hp with rfl | ⟨t, ht_dom, ht_seg⟩
    · omega
    have ht_lt : t < a_ι := by rwa [hdom] at ht_dom
    have hineq : a p - (p : ℝ) * t ≤ a q - (q : ℝ) * t :=
      (point_mem_supportingSegment_iff.mp ht_seg).2 ▸ supportingIntercept_le ht_dom le_top
    linarith [hline p hpq.le, mul_lt_mul_of_pos_left ht_lt (sub_pos.mpr (Nat.cast_lt.mpr hpq))]

/-- Under `a 0 ≤ 0` and `slopeLiminf a = a_ι`, eventual dominance `a_ι ≤ a p / p` implies
finitely many principal indices for `φ = ⊤`. -/
theorem finite_principalIndex_top_of_eventually_le {a : ℕ → ℝ} {a_ι : ℝ}
    (ha : slopeLiminf a = (a_ι : EReal)) (ha0 : a 0 ≤ 0)
    (hev : ∀ᶠ p : ℕ in atTop, a_ι ≤ a p / (p : ℝ)) :
    {p : ℕ | IsPrincipalIndex a ⊤ p}.Finite := by
  have hdom : regularizingDomain a ⊤ = Set.Iio a_ι := by
    rw [regularizingDomain_top, ha]; ext t; exact EReal.coe_lt_coe_iff
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine (Set.finite_Iio (max N 1)).subset fun p hp ↦ ?_
  change IsPrincipalIndex a ⊤ p at hp
  rw [Set.mem_Iio]; by_contra hpN; push Not at hpN
  have hp1 : 1 ≤ p := le_trans (le_max_right N 1) hpN
  rcases isPrincipalIndex_iff.mp hp with rfl | ⟨t, ht_dom, ht_seg⟩
  · omega
  have ht_lt : t < a_ι := by rwa [hdom] at ht_dom
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : a_ι * (p : ℝ) ≤ a p :=
    (le_div_iff₀ hp_pos).mp (hN p (le_trans (le_max_left N 1) hpN))
  have hineq : a p - (p : ℝ) * t ≤ a 0 := by
    have := supportingIntercept_le ht_dom (le_top : ((0 : ℕ) : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t)
    rw [← (point_mem_supportingSegment_iff.mp ht_seg).2] at this; simpa using this
  linarith [mul_lt_mul_of_pos_left ht_lt hp_pos]

/-- Explicit real sequence `a 0 = 2`, `a p = 1 / p` (`p ≥ 1`) witnessing that eventual
`a_ι ≤ a_p / p` without `a 0 ≤ 0` allows infinitely many principal indices for `φ = ⊤`. -/
noncomputable def principalFiniteCounterexample (p : ℕ) : ℝ :=
  if p = 0 then 2 else 1 / (p : ℝ)

/-- Unfolding formula for `principalFiniteCounterexample`. -/
theorem principalFiniteCounterexample_def :
    principalFiniteCounterexample = fun p : ℕ ↦ if p = 0 then (2 : ℝ) else 1 / (p : ℝ) := by
  rfl

/-- Simp evaluation of `principalFiniteCounterexample`. -/
@[simp, grind =]
theorem principalFiniteCounterexample_apply (p : ℕ) :
    principalFiniteCounterexample p = if p = 0 then 2 else 1 / (p : ℝ) := by
  rfl

/-- `principalFiniteCounterexample` has `slopeLiminf = 0`, positive slopes `a_p / p > 0` for all
`p ≥ 1`, and every `p ∈ ℕ` is a principal index for `φ = ⊤`. -/
theorem principalFiniteCounterexample_props :
    slopeLiminf principalFiniteCounterexample = 0 ∧
      (∀ p ≥ 1, 0 < principalFiniteCounterexample p / (p : ℝ)) ∧
      (∀ p : ℕ, IsPrincipalIndex principalFiniteCounterexample ⊤ p) ∧
      {p : ℕ | IsPrincipalIndex principalFiniteCounterexample ⊤ p}.Infinite := by
  have hlim : slopeLiminf principalFiniteCounterexample = 0 := by
    rw [slopeLiminf_def]
    have hinv : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hreal :
        Tendsto (fun p : ℕ ↦ principalFiniteCounterexample p / (p : ℝ)) atTop (𝓝 0) := by
      refine (by simpa using hinv.mul hinv :
        Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹ * (p : ℝ)⁻¹) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp0 : p ≠ 0 := by omega
      simp [principalFiniteCounterexample_apply, hp0, div_eq_mul_inv]
    exact ((continuous_coe_real_ereal.tendsto 0).comp hreal).liminf_eq
  have hpos : ∀ p ≥ 1, 0 < principalFiniteCounterexample p / (p : ℝ) := fun p hp ↦ by
    have hp0 : p ≠ 0 := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [principalFiniteCounterexample_apply, hp0, ↓reduceIte]; positivity
  have hprin : ∀ p : ℕ, IsPrincipalIndex principalFiniteCounterexample ⊤ p := fun p ↦ by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact isPrincipalIndex_zero _ _
    have hp0 : p ≠ 0 := hp.ne'
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    let t : ℝ := -1 / ((p : ℝ) ^ 2)
    have ht_dom : t ∈ regularizingDomain principalFiniteCounterexample ⊤ := by
      rw [regularizingDomain_top, hlim]
      exact EReal.coe_lt_coe_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hp_pos))
    refine isPrincipalIndex_iff.mpr (Or.inr ⟨t, ht_dom, point_mem_supportingSegment_iff.mpr
      ⟨le_top, le_antisymm ?_ (supportingIntercept_le ht_dom le_top)⟩⟩)
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t} := nonempty_stripeIndex ⊤ t
    refine le_ciInf fun ⟨q, _⟩ ↦ ?_
    have hp_val : principalFiniteCounterexample p - (p : ℝ) * t = 2 / (p : ℝ) := by
      simp only [principalFiniteCounterexample_apply, hp0, ↓reduceIte, t]; field_simp; ring
    rw [hp_val]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [principalFiniteCounterexample_apply, ↓reduceIte, Nat.cast_zero, zero_mul,
        sub_zero]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      exact (div_le_iff₀ hp_pos).mpr (by linarith)
    · have hq0 : q ≠ 0 := hq.ne'
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      simp only [principalFiniteCounterexample_apply, hq0, ↓reduceIte, t]
      have hsq : 0 ≤ ((p : ℝ) - (q : ℝ)) ^ 2 / ((q : ℝ) * (p : ℝ) ^ 2) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : 1 / (q : ℝ) - (q : ℝ) * (-1 / (p : ℝ) ^ 2) - 2 / (p : ℝ) =
          ((p : ℝ) - (q : ℝ)) ^ 2 / ((q : ℝ) * (p : ℝ) ^ 2) := by field_simp; ring
      linarith
  have hset : {p : ℕ | IsPrincipalIndex principalFiniteCounterexample ⊤ p} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hprin
  exact ⟨hlim, hpos, hprin, hset ▸ Set.infinite_univ⟩

/-- Finite blow-up line bound: if `blowupPoint φ = T₀` and there are finitely many principal
indices with maximum `p₀`, every `S_p` with `p > p₀` lies on or above the line of slope `T₀`
through `S_{p₀}`. -/
theorem IsRegularizingFun.line_le_of_finite_principalIndex {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
    ∀ p > p₀, T₀ * ((p : ℝ) - (p₀ : ℝ)) + a p₀ ≤ a p := by
  intro p₀ p hgt
  obtain ⟨t₀, ht₀_lt, hseg⟩ :=
    mem_supportingSegment_max_of_finite hφ.monotone (hφ.regularizingDomain_eq_Iio hT a) hfin
  have hlim := hφ.tendsto_nhdsWithin_lt_of_blowupPoint_eq_coe hT
  have hev : ∀ᶠ t : ℝ in 𝓝[<] T₀, ((p : ℝ≥0∞) ≤ φ t) ∧ t < T₀ :=
    ((hlim.eventually (Ioi_mem_nhds (ENNReal.natCast_lt_top p))).mono fun _ ht ↦ ht.le).and
      self_mem_nhdsWithin
  by_contra hlt; push Not at hlt
  have hp_pos : 0 < (p : ℝ) - (p₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
  let δ : ℝ := (T₀ * ((p : ℝ) - (p₀ : ℝ)) + a p₀ - a p) / (2 * ((p : ℝ) - (p₀ : ℝ)))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hnear : ∀ᶠ t : ℝ in 𝓝[<] T₀, max t₀ (T₀ - δ) < t :=
    (eventually_gt_nhds (max_lt ht₀_lt (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hp_t, ht_lt⟩, ht_gt⟩ := (hev.and hnear).exists
  have htt₀ : t₀ < t := lt_of_le_of_lt (le_max_left _ _) ht_gt
  have ht_δ : T₀ - δ < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
  have ht_dom : t ∈ regularizingDomain a φ := (hφ.regularizingDomain_eq_Iio hT a) ▸ ht_lt
  have hp₀_seg : ((p₀ : ℝ), a p₀) ∈ supportingSegment a φ t := hseg t htt₀ ht_lt
  have hineq : a p₀ - (p₀ : ℝ) * t ≤ a p - (p : ℝ) * t :=
    (point_mem_supportingSegment_iff.mp hp₀_seg).2 ▸ supportingIntercept_le ht_dom hp_t
  have hmul1 : (T₀ - t) * ((p : ℝ) - (p₀ : ℝ)) ≤ δ * ((p : ℝ) - (p₀ : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hp_pos.le
  have hmul2 : δ * ((p : ℝ) - (p₀ : ℝ)) = (T₀ * ((p : ℝ) - (p₀ : ℝ)) + a p₀ - a p) / 2 := by
    dsimp [δ]; field_simp
  linarith

/-- Characterization of finitely many principal indices when `blowupPoint φ = T₀`: the set of
principal indices is finite iff eventually `a` lies on or above a line of slope `T₀`. -/
theorem IsRegularizingFun.finite_principalIndex_iff_of_blowupPoint_eq_coe {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) (a : ℕ → ℝ) :
    {p : ℕ | IsPrincipalIndex a φ p}.Finite ↔
      ∃ q : ℕ, ∀ p > q, T₀ * ((p : ℝ) - (q : ℝ)) + a q ≤ a p := by
  refine ⟨fun hfin ↦ ⟨sSup {p : ℕ | IsPrincipalIndex a φ p},
    hφ.line_le_of_finite_principalIndex hT hfin⟩, ?_⟩
  rintro ⟨q, hline⟩
  refine (Set.finite_Iic q).subset fun p hp ↦ ?_
  change IsPrincipalIndex a φ p at hp
  rw [Set.mem_Iic]
  by_contra hpq; push Not at hpq
  rcases isPrincipalIndex_iff.mp hp with rfl | ⟨t, ht_dom, ht_seg⟩
  · omega
  have ht_lt : t < T₀ := by rwa [hφ.regularizingDomain_eq_Iio hT] at ht_dom
  have hp_t : (p : ℝ≥0∞) ≤ φ t := (point_mem_supportingSegment_iff.mp ht_seg).1
  have hq_t : (q : ℝ≥0∞) ≤ φ t := le_trans (Nat.cast_le.mpr hpq.le) hp_t
  have hineq : a p - (p : ℝ) * t ≤ a q - (q : ℝ) * t :=
    (point_mem_supportingSegment_iff.mp ht_seg).2 ▸ supportingIntercept_le ht_dom hq_t
  linarith [hline p hpq, mul_lt_mul_of_pos_left ht_lt (sub_pos.mpr (Nat.cast_lt.mpr hpq))]

/-- Finite blow-up asymptotic slope lower bound: if `blowupPoint φ = T₀` and there are finitely
many principal indices, then `T₀ ≤ slopeLiminf a`. -/
theorem IsRegularizingFun.le_slopeLiminf_of_finite_principalIndex {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hfin : {p : ℕ | IsPrincipalIndex a φ p}.Finite) :
    (T₀ : EReal) ≤ slopeLiminf a := by
  have hline := hφ.line_le_of_finite_principalIndex hT hfin
  let p₀ := sSup {p : ℕ | IsPrincipalIndex a φ p}
  refine ereal_le_of_forall_coe_lt fun r hr ↦ ?_
  have hr' : r < T₀ := EReal.coe_lt_coe_iff.mp hr
  let ε : ℝ := T₀ - r
  have hε : 0 < ε := sub_pos.mpr hr'
  rw [slopeLiminf_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr ?_)
  obtain ⟨K, hK⟩ := exists_nat_gt (|a p₀ - T₀ * (p₀ : ℝ)| / ε)
  refine ⟨max (p₀ + 1) K, fun p hp ↦ ?_⟩
  have hgt : p₀ < p := Nat.lt_of_succ_le (le_trans (le_max_left _ _) hp)
  have hpK : K ≤ p := le_trans (le_max_right _ _) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_p : T₀ * ((p : ℝ) - (p₀ : ℝ)) + a p₀ ≤ a p := hline p hgt
  have hK' : |a p₀ - T₀ * (p₀ : ℝ)| < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have hpK' : (K : ℝ) * ε ≤ (p : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpK) hε.le
  have habs : -(a p₀ - T₀ * (p₀ : ℝ)) ≤ |a p₀ - T₀ * (p₀ : ℝ)| := neg_le_abs _
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hp_pos).mpr (by dsimp [ε] at *; linarith))

/-- If `blowupPoint φ = T₀` and `slopeLiminf a < T₀`, there exist infinitely many principal
indices. -/
theorem IsRegularizingFun.infinite_principalIndex_of_slopeLiminf_lt {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hlt : slopeLiminf a < (T₀ : EReal)) : {p : ℕ | IsPrincipalIndex a φ p}.Infinite := by
  by_contra hnot
  exact not_le_of_gt hlt
    (hφ.le_slopeLiminf_of_finite_principalIndex hT (Set.not_infinite.mp hnot))

/-- If `blowupPoint φ = T₀` and `T₀ < slopeLiminf a`, there exist only finitely many principal
indices. -/
theorem IsRegularizingFun.finite_principalIndex_of_lt_slopeLiminf {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ) {T₀ : ℝ} (hT : blowupPoint φ = (T₀ : EReal)) {a : ℕ → ℝ}
    (hlt : (T₀ : EReal) < slopeLiminf a) : {p : ℕ | IsPrincipalIndex a φ p}.Finite := by
  obtain ⟨M, hM1, htail⟩ := exists_cutoff_of_lt_slopeLiminf hlt
  refine (Set.finite_Iio M).subset fun p hp ↦ ?_
  change IsPrincipalIndex a φ p at hp
  rw [Set.mem_Iio]; by_contra hpM; push Not at hpM
  have hp1 : 1 ≤ p := le_trans hM1 hpM
  rcases isPrincipalIndex_iff.mp hp with rfl | ⟨t, ht_dom, ht_seg⟩
  · omega
  have ht_lt : t < T₀ := by rwa [hφ.regularizingDomain_eq_Iio hT] at ht_dom
  have hineq : a p - (p : ℝ) * t ≤ a 0 := by
    have := supportingIntercept_le ht_dom (by simp : ((0 : ℕ) : ℝ≥0∞) ≤ φ t)
    rw [← (point_mem_supportingSegment_iff.mp ht_seg).2] at this; simpa using this
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [htail p hpM, mul_lt_mul_of_pos_left ht_lt hp_pos]

end

end Papers.arxiv_2307_07902
