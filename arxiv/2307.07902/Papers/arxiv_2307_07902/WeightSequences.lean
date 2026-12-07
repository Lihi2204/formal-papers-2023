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
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Weight Sequences, Root Growth Limits, and Log-Convex Minorants

Formalization of Sections 2.2 and 2.3 of Gerhard Schindl, *"On the regularization of sequences and
associated weight functions"* (`arXiv:2307.07902v3`), under standard Lean axioms.

## Main declarations

* Quotient telescoping and log-convexity characterization: `weightQuot_zero`, `weightQuot_pos`,
  `div_eq_prod_weightQuot_Icc`, `div_zero_eq_prod_weightQuot`,
  `isLogConvexWeightSeq_iff_monotoneOn_weightQuot`.
* The class `𝓛𝒞` and quotient correspondence: `InLCClass.isWeightSeq`,
  `InLCClass.monotone_weightQuot`, `InLCClass.tendsto_weightQuot_atTop`, `InLCClass.monotone`,
  `InLCClass.eq_prod_range_weightQuot`, `inLCClass_prod_range`, `inLCClass_iff_exists_quotSeq`,
  `lcClassEquivQuotSeq`.
* Equivalence and normalization: `WeightSeqEquiv.refl`, `WeightSeqEquiv.symm`,
  `WeightSeqEquiv.trans`, `weightSeqEquiv_iff_iInf_pos_and_iSup_lt_top`,
  `weightSeqEquiv_div_zero`, `exists_isNormalizedWeightSeq_weightSeqEquiv`.
* Quotient and root limits (`preliminarysectlemma` and parity counterexample):
  `exists_tendsto_weightQuot`, `monotoneOn_div_zero_rpow_inv`, `exists_tendsto_rpow_inv`,
  `div_zero_le_weightQuot_pow`, `rpow_inv_le_zero_rpow_inv_mul_weightQuot`,
  `isProperWeight_of_tendsto_weightQuot_atTop`, `isProperWeight_iff_tendsto_weightQuot_atTop`,
  `tendsto_rpow_inv_of_tendsto_weightQuot`, `tendsto_weightQuot_and_rpow_inv_weightRootLiminf`,
  `parityWeightSeq`.
* Pointwise log-convex minorant (`logminorantsect`): `logConvexMinorant_nonneg`,
  `le_logConvexMinorant`, `logConvexMinorant_le`, `logConvexMinorant_zero_eq`,
  `logConvexMinorant_mono`, `logConvexMinorant_pos_of_weightRootInf_pos`,
  `isLogConvexWeightSeq_logConvexMinorant`, `logConvexMinorant_eq_self_iff`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 2.2: quotients, `𝓛𝒞`, `WeightSeqEquiv`, Lemma 2.1, and the parity
  counterexample.
* `arXiv:2307.07902v3`, Section 2.3: `logConvexMinorant` API.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 2.2: Preliminaries on weight sequences, quotients, and equivalence -/

/-- For a positive sequence `M`, the zeroth quotient `M 0 / M (0 - 1)` equals `1`. -/
theorem weightQuot_zero {M : ℕ → ℝ} (hM : IsPosSeq M) :
    Ultradifferentiable.weightQuot M 0 = 1 := by
  rw [Ultradifferentiable.weightQuot_def, Nat.zero_sub, div_self (isPosSeq_iff.mp hM 0).ne']

/-- Every quotient `weightQuot M p` of a positive sequence `M` is strictly positive. -/
theorem weightQuot_pos {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    0 < Ultradifferentiable.weightQuot M p := by
  rw [Ultradifferentiable.weightQuot_def]
  exact div_pos (isPosSeq_iff.mp hM p) (isPosSeq_iff.mp hM (p - 1))

/-- Partial telescoping product `M b / M a = ∏_{a + 1 ≤ i ≤ b} μ_i` for `a ≤ b`. -/
theorem div_eq_prod_weightQuot_Icc {M : ℕ → ℝ} (hM : IsPosSeq M) {a b : ℕ} (hab : a ≤ b) :
    M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, Ultradifferentiable.weightQuot M i := by
  rw [isPosSeq_iff] at hM
  induction b, hab using Nat.le_induction with
  | base => simp [(hM a).ne']
  | succ m hm ih =>
    have hins : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext i; simp; omega
    rw [hins, Finset.prod_insert (by simp), ← ih, Ultradifferentiable.weightQuot_succ]
    field_simp [(hM a).ne', (hM m).ne']

/-- Telescoping product `M p / M 0 = ∏_{1 ≤ i ≤ p} μ_i` for any positive sequence `M`. -/
theorem div_zero_eq_prod_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    M p / M 0 = ∏ i ∈ Finset.Icc 1 p, Ultradifferentiable.weightQuot M i :=
  div_eq_prod_weightQuot_Icc hM (Nat.zero_le p)

/-- Logarithmic convexity of a positive sequence `M` is equivalent to monotonicity of
`weightQuot M` on `{p ∈ ℕ : 1 ≤ p}`. -/
theorem isLogConvexWeightSeq_iff_monotoneOn_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M) :
    IsLogConvexWeightSeq M ↔ MonotoneOn (Ultradifferentiable.weightQuot M) (Set.Ici 1) := by
  rw [isPosSeq_iff] at hM; rw [isLogConvexWeightSeq_iff]
  constructor
  · intro hlc i hi j hj hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine (ih (Set.mem_Ici.mpr ((Set.mem_Ici.mp hi).trans hm))).trans ?_
      rw [Ultradifferentiable.weightQuot_def, Ultradifferentiable.weightQuot_succ,
        div_le_div_iff₀ (hM (m - 1)) (hM m)]
      have h := hlc m ((Set.mem_Ici.mp hi).trans hm); nlinarith
  · intro hmono p hp
    have hle := hmono hp (by simp) (Nat.le_succ p)
    rw [Ultradifferentiable.weightQuot_def, Ultradifferentiable.weightQuot_succ,
      div_le_div_iff₀ (hM (p - 1)) (hM p)] at hle
    nlinarith

/-- Any sequence in `𝓛𝒞` satisfies `Ultradifferentiable.IsWeightSeq`. -/
theorem InLCClass.isWeightSeq {M : ℕ → ℝ} (hM : InLCClass M) :
    Ultradifferentiable.IsWeightSeq M := by
  rcases inLCClass_iff.mp hM with ⟨hpos, hnorm, hlc, _⟩
  rcases isNormalizedWeightSeq_iff.mp hnorm with ⟨h0, h01⟩
  have hqmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hpos).mp hlc
  have h1 : 1 ≤ Ultradifferentiable.weightQuot M 1 := by
    rw [Ultradifferentiable.weightQuot_def, Nat.sub_self, h0, div_one]; rwa [← h0]
  have hmono : Monotone M := monotone_nat_of_le_succ fun n ↦ by
    have h := h1.trans (hqmono Set.self_mem_Ici (by simp) (by omega : 1 ≤ n + 1))
    rwa [Ultradifferentiable.weightQuot_succ, one_le_div (isPosSeq_iff.mp hpos n)] at h
  exact (Ultradifferentiable.isWeightSeq_iff M).mpr ⟨h0, hmono, isLogConvexWeightSeq_iff.mp hlc⟩

/-- For `M ∈ 𝓛𝒞`, the quotient sequence `weightQuot M` (with `μ_0 = 1`) is monotone on `ℕ`. -/
theorem InLCClass.monotone_weightQuot {M : ℕ → ℝ} (hM : InLCClass M) :
    Monotone (Ultradifferentiable.weightQuot M) := fun i j hij ↦ by
  have hw := hM.isWeightSeq
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [weightQuot_zero (inLCClass_iff.mp hM).1]; exact hw.one_le_weightQuot j
  · exact hw.weightQuot_mono hi hij

/-- For `M ∈ 𝓛𝒞`, the quotient sequence `weightQuot M` tends to `+∞`. -/
theorem InLCClass.tendsto_weightQuot_atTop {M : ℕ → ℝ} (hM : InLCClass M) :
    Tendsto (Ultradifferentiable.weightQuot M) atTop atTop :=
  hM.isWeightSeq.tendsto_weightQuot_of_isProperWeight (inLCClass_iff.mp hM).2.2.2

/-- Every sequence in `𝓛𝒞` is monotone on `ℕ`. -/
theorem InLCClass.monotone {M : ℕ → ℝ} (hM : InLCClass M) : Monotone M :=
  hM.isWeightSeq.monotone

/-- Every `M ∈ 𝓛𝒞` equals the product `∏_{0 ≤ i ≤ p} μ_i` of its quotients. -/
theorem InLCClass.eq_prod_range_weightQuot {M : ℕ → ℝ} (hM : InLCClass M) (p : ℕ) :
    M p = ∏ i ∈ Finset.range (p + 1), Ultradifferentiable.weightQuot M i := by
  rcases inLCClass_iff.mp hM with ⟨hpos, hnorm, _, _⟩
  have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by ext i; simp; omega
  rw [hsplit, Finset.prod_insert (by simp), weightQuot_zero hpos, one_mul,
    ← div_zero_eq_prod_weightQuot hpos p, (isNormalizedWeightSeq_iff.mp hnorm).1, div_one]

/-- Reconstructing `M p = ∏_{0 ≤ i ≤ p} μ_i` from `μ` with `μ 0 = 1`, `Monotone μ`, and
`μ_p → +∞` produces a sequence in `𝓛𝒞` whose quotient sequence is `μ`. -/
theorem inLCClass_prod_range {μ : ℕ → ℝ} (h0 : μ 0 = 1) (hmono : Monotone μ)
    (htend : Tendsto μ atTop atTop) :
    InLCClass (fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i) ∧
      Ultradifferentiable.weightQuot (fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i) = μ := by
  let M : ℕ → ℝ := fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i
  have hμ1 : ∀ i, 1 ≤ μ i := fun i ↦ h0 ▸ hmono (Nat.zero_le i)
  have hMpos : IsPosSeq M :=
    isPosSeq_iff.mpr fun p ↦ Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (hμ1 i)
  have hM0 : M 0 = 1 := by simp [M, h0]
  have hquot : Ultradifferentiable.weightQuot M = μ := by
    ext k; rcases k with _ | n
    · rw [weightQuot_zero hMpos, h0]
    · rw [Ultradifferentiable.weightQuot_succ]
      dsimp only [M]
      rw [Finset.prod_range_succ, mul_div_cancel_left₀ _ (isPosSeq_iff.mp hMpos n).ne']
  have hnorm : IsNormalizedWeightSeq M := isNormalizedWeightSeq_iff.mpr ⟨hM0, by
    rw [hM0]; simp [M, Finset.prod_range_succ, h0, hμ1 1]⟩
  have hlc : IsLogConvexWeightSeq M := by
    rw [isLogConvexWeightSeq_iff_monotoneOn_weightQuot hMpos, hquot]; exact hmono.monotoneOn _
  have hw : Ultradifferentiable.IsWeightSeq M := (Ultradifferentiable.isWeightSeq_iff M).mpr
    ⟨hM0, monotone_nat_of_le_succ fun n ↦ by
      have hsucc : M (n + 1) = M n * μ (n + 1) := Finset.prod_range_succ μ (n + 1)
      rw [hsucc]
      exact le_mul_of_one_le_right (isPosSeq_iff.mp hMpos n).le (hμ1 (n + 1)),
      isLogConvexWeightSeq_iff.mp hlc⟩
  have hprop : Ultradifferentiable.IsProperWeight M := by
    rw [hw.isProperWeight_iff_tendsto_weightQuot]
    have hfun : (fun k : ℕ ↦ M (k + 1) / M k) = fun k : ℕ ↦ μ (k + 1) := by
      ext k; rw [← Ultradifferentiable.weightQuot_succ, hquot]
    rw [hfun]; exact htend.comp (tendsto_add_atTop_nat 1)
  exact ⟨inLCClass_iff.mpr ⟨hMpos, hnorm, hlc, hprop⟩, hquot⟩

/-- Characterization of `InLCClass M` in terms of monotone unbounded quotient sequences `μ` with
`μ 0 = 1`. -/
theorem inLCClass_iff_exists_quotSeq {M : ℕ → ℝ} :
    InLCClass M ↔ ∃ μ : ℕ → ℝ, μ 0 = 1 ∧ Monotone μ ∧ Tendsto μ atTop atTop ∧
      ∀ p : ℕ, M p = ∏ i ∈ Finset.range (p + 1), μ i := by
  constructor
  · intro hM
    exact ⟨Ultradifferentiable.weightQuot M, weightQuot_zero (inLCClass_iff.mp hM).1,
      hM.monotone_weightQuot, hM.tendsto_weightQuot_atTop, hM.eq_prod_range_weightQuot⟩
  · rintro ⟨μ, h0, hmono, htend, hMeq⟩
    have h := (inLCClass_prod_range h0 hmono htend).1
    rwa [show (fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i) = M from funext fun p ↦ (hMeq p).symm]
      at h

/-- Canonical bijection between weight sequences in `𝓛𝒞` and normalized non-decreasing quotient
sequences tending to `+∞`. -/
noncomputable def lcClassEquivQuotSeq :
    {M : ℕ → ℝ // InLCClass M} ≃
      {μ : ℕ → ℝ // μ 0 = 1 ∧ Monotone μ ∧ Tendsto μ atTop atTop} where
  toFun M := ⟨Ultradifferentiable.weightQuot M.1,
    weightQuot_zero (inLCClass_iff.mp M.2).1, M.2.monotone_weightQuot,
    M.2.tendsto_weightQuot_atTop⟩
  invFun μ := ⟨fun p ↦ ∏ i ∈ Finset.range (p + 1), μ.1 i,
    (inLCClass_prod_range μ.2.1 μ.2.2.1 μ.2.2.2).1⟩
  left_inv M := Subtype.ext (funext fun p ↦ (M.2.eq_prod_range_weightQuot p).symm)
  right_inv μ := Subtype.ext (inLCClass_prod_range μ.2.1 μ.2.2.1 μ.2.2.2).2

@[simp]
theorem lcClassEquivQuotSeq_apply (M : {M : ℕ → ℝ // InLCClass M}) :
    (lcClassEquivQuotSeq M : ℕ → ℝ) = Ultradifferentiable.weightQuot M.1 := by rfl

@[simp]
theorem lcClassEquivQuotSeq_symm_apply
    (μ : {μ : ℕ → ℝ // μ 0 = 1 ∧ Monotone μ ∧ Tendsto μ atTop atTop}) (p : ℕ) :
    (lcClassEquivQuotSeq.symm μ : ℕ → ℝ) p = ∏ i ∈ Finset.range (p + 1), μ.1 i := by rfl

/-- Weight-sequence equivalence is reflexive. -/
theorem WeightSeqEquiv.refl (M : ℕ → ℝ) : WeightSeqEquiv M M :=
  weightSeqEquiv_iff.mpr ⟨1, le_rfl, fun p ↦ by simp⟩

/-- Weight-sequence equivalence is symmetric. -/
theorem WeightSeqEquiv.symm {M N : ℕ → ℝ} (h : WeightSeqEquiv M N) : WeightSeqEquiv N M := by
  rcases weightSeqEquiv_iff.mp h with ⟨C, hC1, hC⟩
  refine weightSeqEquiv_iff.mpr ⟨C, hC1, fun p ↦ ?_⟩
  have hCp : 0 < C ^ (p + 1) := pow_pos (lt_of_lt_of_le zero_lt_one hC1) (p + 1)
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hCp]; exact (hC p).2
  · have h1 := (hC p).1; rw [one_div, inv_mul_eq_div, div_le_iff₀ hCp] at h1
    exact h1.trans_eq (mul_comm _ _)

/-- Weight-sequence equivalence is transitive. -/
theorem WeightSeqEquiv.trans {M N P : ℕ → ℝ} (h1 : WeightSeqEquiv M N)
    (h2 : WeightSeqEquiv N P) : WeightSeqEquiv M P := by
  rcases weightSeqEquiv_iff.mp h1 with ⟨C₁, hC₁, hMN⟩
  rcases weightSeqEquiv_iff.mp h2 with ⟨C₂, hC₂, hNP⟩
  refine weightSeqEquiv_iff.mpr ⟨C₁ * C₂, by nlinarith, fun p ↦ ?_⟩
  have hpos1 : 0 < C₁ ^ (p + 1) := pow_pos (lt_of_lt_of_le zero_lt_one hC₁) (p + 1)
  exact ⟨(show 1 / (C₁ * C₂) ^ (p + 1) * P p = 1 / C₁ ^ (p + 1) * (1 / C₂ ^ (p + 1) * P p) by
      rw [mul_pow]; ring).trans_le
      ((mul_le_mul_of_nonneg_left (hNP p).1 (by positivity)).trans (hMN p).1),
    (hMN p).2.trans ((mul_le_mul_of_nonneg_left (hNP p).2 hpos1.le).trans_eq
      (by rw [mul_pow]; ring))⟩

/-- Root-ratio characterization of `WeightSeqEquiv` for positive sequences `M` and `N`. -/
theorem weightSeqEquiv_iff_iInf_pos_and_iSup_lt_top {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) :
    WeightSeqEquiv M N ↔
      0 < (⨅ p : {q : ℕ // 0 < q}, ENNReal.ofReal ((M p / N p) ^ (((p : ℕ) : ℝ)⁻¹))) ∧
        (⨆ p : {q : ℕ // 0 < q}, ENNReal.ofReal ((M p / N p) ^ (((p : ℕ) : ℝ)⁻¹))) < ⊤ := by
  rw [isPosSeq_iff] at hM hN; rw [weightSeqEquiv_iff]
  let f : {q : ℕ // 0 < q} → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((M p / N p) ^ (((p : ℕ) : ℝ)⁻¹))
  constructor
  · rintro ⟨C, hC1, hC⟩; have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    have hlo : ENNReal.ofReal ((C ^ 2)⁻¹) ≤ ⨅ p, f p := le_iInf fun q ↦
      ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by positivity) ((le_div_iff₀ (hN q.1)).mpr
        ((mul_le_mul_of_nonneg_right (by
          rw [inv_pow, one_div, inv_le_inv₀ (pow_pos (sq_pos_of_pos hC0) q.1) (pow_pos hC0 _),
            ← pow_mul]; exact pow_le_pow_right₀ hC1 (by have := q.2; omega))
          (hN q.1).le).trans (hC q.1).1))
        (by positivity)).trans_eq' (Real.pow_rpow_inv_natCast (by positivity) q.2.ne'))
    have hhi : ⨆ p, f p ≤ ENNReal.ofReal (C ^ 2) := iSup_le fun q ↦
      ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (div_nonneg (hM q.1).le (hN q.1).le)
        ((div_le_iff₀ (hN q.1)).mpr ((hC q.1).2.trans (mul_le_mul_of_nonneg_right
          (by rw [← pow_mul]; exact pow_le_pow_right₀ hC1 (by have := q.2; omega))
          (hN q.1).le)))
        (by positivity)).trans_eq (Real.pow_rpow_inv_natCast (by positivity) q.2.ne'))
    exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hlo,
      lt_of_le_of_lt hhi ENNReal.ofReal_lt_top⟩
  · rintro ⟨hinf_pos, hsup_lt⟩
    let a : ℝ≥0∞ := ⨅ p : {q : ℕ // 0 < q}, f p; let b : ℝ≥0∞ := ⨆ p : {q : ℕ // 0 < q}, f p
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos hinf_pos.ne'
      (lt_of_le_of_lt (iInf_le f ⟨1, Nat.one_pos⟩) ENNReal.ofReal_lt_top).ne
    let C : ℝ := max 1 (max (max b.toReal a.toReal⁻¹) (max (M 0 / N 0) (N 0 / M 0)))
    have hC1 : 1 ≤ C := le_max_left _ _; have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    refine ⟨C, hC1, fun p ↦ ?_⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [zero_add, pow_one]; refine ⟨?_, (div_le_iff₀ (hN 0)).mp
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
      rw [one_div, inv_mul_le_iff₀ hC0]
      exact (div_le_iff₀ (hM 0)).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · have hroot_pos : 0 < (M p / N p) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (div_pos (hM p) (hN p)) _
      have hpow_eq : (((M p / N p) ^ ((p : ℝ)⁻¹)) ^ p) = M p / N p :=
        Real.rpow_inv_natCast_pow (div_nonneg (hM p).le (hN p).le) hp.ne'
      have hC_inv : C⁻¹ ≤ a.toReal := by
        rw [inv_le_comm₀ hC0 ha_pos]
        exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      refine ⟨(le_div_iff₀ (hN p)).mp ?_, (div_le_iff₀ (hN p)).mp ?_⟩
      · calc 1 / C ^ (p + 1) = C⁻¹ ^ (p + 1) := by rw [one_div, inv_pow]
          _ ≤ C⁻¹ ^ p := pow_le_pow_of_le_one (inv_nonneg.mpr hC0.le) (inv_le_one_of_one_le₀ hC1)
              (Nat.le_succ p)
          _ ≤ a.toReal ^ p := pow_le_pow_left₀ (inv_nonneg.mpr hC0.le) hC_inv p
          _ ≤ ((M p / N p) ^ ((p : ℝ)⁻¹)) ^ p := pow_le_pow_left₀ ha_pos.le
              (ENNReal.toReal_le_of_le_ofReal hroot_pos.le (iInf_le f ⟨p, hp⟩)) p
          _ = M p / N p := hpow_eq
      · calc M p / N p = ((M p / N p) ^ ((p : ℝ)⁻¹)) ^ p := hpow_eq.symm
          _ ≤ b.toReal ^ p := pow_le_pow_left₀ hroot_pos.le
              ((ENNReal.ofReal_le_iff_le_toReal hsup_lt.ne).mp (le_iSup f ⟨p, hp⟩)) p
          _ ≤ C ^ p := pow_le_pow_left₀ ENNReal.toReal_nonneg
              ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) p
          _ ≤ C ^ (p + 1) := pow_le_pow_right₀ hC1 (Nat.le_succ p)

/-- Every positive sequence `M` is equivalent to `p ↦ M p / M 0`. -/
theorem weightSeqEquiv_div_zero {M : ℕ → ℝ} (hM : IsPosSeq M) :
    WeightSeqEquiv M (fun p ↦ M p / M 0) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  let C : ℝ := max 1 (max (M 0) (M 0)⁻¹)
  have hC1 : 1 ≤ C := le_max_left _ _; have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine weightSeqEquiv_iff.mpr ⟨C, hC1, fun p ↦ ?_⟩
  have hMp : 0 < M p / M 0 := div_pos (isPosSeq_iff.mp hM p) hM0
  have hCp : C ≤ C ^ (p + 1) := by simpa using pow_le_pow_right₀ hC1 (Nat.succ_pos p)
  have hlo : 1 / C ^ (p + 1) ≤ M 0 := by
    rw [one_div]; refine (inv_anti₀ hC0 hCp).trans ?_
    rw [inv_le_comm₀ hC0 hM0]; exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(mul_le_mul_of_nonneg_right hlo hMp.le).trans_eq (mul_div_cancel₀ _ hM0.ne'),
    (mul_div_cancel₀ (M p) hM0.ne').symm.trans_le (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans hCp) hMp.le)⟩

/-- Every positive sequence `M` is equivalent to a positive normalized sequence `N`. -/
theorem exists_isNormalizedWeightSeq_weightSeqEquiv {M : ℕ → ℝ} (hM : IsPosSeq M) :
    ∃ N : ℕ → ℝ, IsPosSeq N ∧ IsNormalizedWeightSeq N ∧ WeightSeqEquiv M N := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0; have hM1 : 0 < M 1 := isPosSeq_iff.mp hM 1
  let K : ℝ := max 1 (M 0 / M 1)
  have hK1 : 1 ≤ K := le_max_left _ _; have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let N : ℕ → ℝ := fun p ↦ M p / M 0 * K ^ p
  have hNpos : IsPosSeq N := isPosSeq_iff.mpr fun p ↦
    mul_pos (div_pos (isPosSeq_iff.mp hM p) hM0) (pow_pos hK0 p)
  have hNnorm : IsNormalizedWeightSeq N := isNormalizedWeightSeq_iff.mpr ⟨by
    simp [N, div_self hM0.ne'], by
      dsimp only [N]; rw [pow_zero, mul_one, div_self hM0.ne', pow_one]
      calc 1 = M 1 / M 0 * (M 0 / M 1) := by field_simp [hM0.ne', hM1.ne']
        _ ≤ M 1 / M 0 * K := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hM1 hM0).le⟩
  have heq : WeightSeqEquiv (fun p ↦ M p / M 0) N := weightSeqEquiv_iff.mpr ⟨K, hK1, fun p ↦ by
    have hdiv : 0 ≤ M p / M 0 := (div_pos (isPosSeq_iff.mp hM p) hM0).le
    have h1 : 1 / K ^ (p + 1) * K ^ p ≤ 1 := by
      rw [pow_succ', one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_pos hK0 p).ne', mul_one]
      exact inv_le_one_of_one_le₀ hK1
    have h2 : 1 ≤ K ^ (p + 1) * K ^ p :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1 : 1 ≤ K ^ (p + 1)) (one_le_pow₀ hK1)
    exact ⟨(by dsimp only [N]; ring : 1 / K ^ (p + 1) * N p =
        (1 / K ^ (p + 1) * K ^ p) * (M p / M 0)).trans_le
        ((mul_le_mul_of_nonneg_right h1 hdiv).trans_eq (one_mul _)),
      (one_mul (M p / M 0)).symm.trans_le ((mul_le_mul_of_nonneg_right h2 hdiv).trans_eq
        (by dsimp only [N]; ring))⟩⟩
  exact ⟨N, hNpos, hNnorm, (weightSeqEquiv_div_zero hM).trans heq⟩

/-- For a positive log-convex sequence `M`, `ENNReal.ofReal (weightQuot M p)` converges in
`(0, ⊤]`. -/
theorem exists_tendsto_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) :
    ∃ L : ℝ≥0∞, 0 < L ∧
      Tendsto (fun p : ℕ ↦ ENNReal.ofReal (Ultradifferentiable.weightQuot M p)) atTop (𝓝 L) := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Ultradifferentiable.weightQuot M (k + 1))
  have hf_mono : Monotone f := fun i j hij ↦
    ENNReal.ofReal_le_ofReal (hmono (by simp) (by simp) (by omega))
  refine ⟨⨆ k, f k, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (weightQuot_pos hM 1)) (le_iSup f 0),
    ?_⟩
  have ht := tendsto_atTop_iSup hf_mono
  rwa [← tendsto_add_atTop_iff_nat 1]

private lemma mul_sum_range_le_of_monotone_aux {Δ : ℕ → ℝ} (hΔ : Monotone Δ) {p q : ℕ}
    (hpq : p ≤ q) :
    (q : ℝ) * ∑ j ∈ Finset.range p, Δ j ≤ (p : ℝ) * ∑ j ∈ Finset.range q, Δ j := by
  rw [← Finset.sum_range_add_sum_Ico Δ hpq]
  have hsub : ((q - p : ℕ) : ℝ) * ∑ j ∈ Finset.range p, Δ j ≤
      (p : ℝ) * ∑ i ∈ Finset.Ico p q, Δ i := by
    rw [show ((q - p : ℕ) : ℝ) * ∑ j ∈ Finset.range p, Δ j =
          ∑ _i ∈ Finset.Ico p q, ∑ j ∈ Finset.range p, Δ j by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul],
      show (p : ℝ) * ∑ i ∈ Finset.Ico p q, Δ i =
          ∑ i ∈ Finset.Ico p q, ∑ _j ∈ Finset.range p, Δ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      hΔ (by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range] at hj; omega)
  rw [Nat.cast_sub hpq] at hsub; linarith

/-- For a positive log-convex sequence `M`, `p ↦ (M p / M 0) ^ (1 / p)` is non-decreasing for
`p ≥ 1`. -/
theorem monotoneOn_div_zero_rpow_inv {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) :
    MonotoneOn (fun p : ℕ ↦ (M p / M 0) ^ ((p : ℝ)⁻¹)) (Set.Ici 1) := by
  have hqmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  let Δ : ℕ → ℝ := fun j ↦ Real.log (Ultradifferentiable.weightQuot M (j + 1))
  have hlog_eq : ∀ n : ℕ, Real.log (M n / M 0) = ∑ j ∈ Finset.range n, Δ j := fun n ↦ by
    rw [div_zero_eq_prod_weightQuot hM n, Real.log_prod fun i _ ↦ (weightQuot_pos hM i).ne']
    induction n with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext i; simp; omega
      rw [hins, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]
  intro p hp q hq hpq
  have hdiv_p : 0 < M p / M 0 := div_pos (isPosSeq_iff.mp hM p) (isPosSeq_iff.mp hM 0)
  have hdiv_q : 0 < M q / M 0 := div_pos (isPosSeq_iff.mp hM q) (isPosSeq_iff.mp hM 0)
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hdiv_p _) (Real.rpow_pos_of_pos hdiv_q _),
    Real.log_rpow hdiv_p, Real.log_rpow hdiv_q, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Set.mem_Ici.mp hp)) (Nat.cast_pos.mpr (Set.mem_Ici.mp hq)),
    mul_comm (Real.log _), mul_comm (Real.log _), hlog_eq p, hlog_eq q]
  exact mul_sum_range_le_of_monotone_aux (fun i j hij ↦
    Real.log_le_log (weightQuot_pos hM (i + 1)) (hqmono (by simp) (by simp) (by omega))) hpq

private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- For a positive log-convex sequence `M`, `ENNReal.ofReal ((M p) ^ (1 / p))` converges in
`(0, ⊤]`. -/
theorem exists_tendsto_rpow_inv {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) :
    ∃ L : ℝ≥0∞, 0 < L ∧
      Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop (𝓝 L) := by
  have hmono := monotoneOn_div_zero_rpow_inv hM hlc
  let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((M (k + 1) / M 0) ^ (((k + 1 : ℕ) : ℝ)⁻¹))
  have hM0_pos : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hc0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((M 0) ^ (((k + 1 : ℕ) : ℝ)⁻¹)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
      ((tendsto_const_rpow_inv_nat hM0_pos).comp (tendsto_add_atTop_nat 1))
  have hprod : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((M 0) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) * f k) atTop (𝓝 (1 * ⨆ k, f k)) :=
    ENNReal.Tendsto.mul hc0 (Or.inl one_ne_zero)
      (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal (hmono (by simp) (by simp)
        (by omega))) (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hprod
  refine ⟨⨆ k, f k, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (div_pos (isPosSeq_iff.mp hM 1) hM0_pos) _)) (le_iSup f 0), ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hprod.congr fun k ↦ by
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hM0_pos.le
      (div_nonneg (isPosSeq_iff.mp hM (k + 1)).le hM0_pos.le), mul_div_cancel₀ _ hM0_pos.ne']

/-- For a positive log-convex sequence `M` and `p ≥ 1`, `M p / M 0 ≤ (weightQuot M p) ^ p`. -/
theorem div_zero_le_weightQuot_pow {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) :
    M p / M 0 ≤ (Ultradifferentiable.weightQuot M p) ^ p := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  rw [div_zero_eq_prod_weightQuot hM p]
  calc ∏ i ∈ Finset.Icc 1 p, Ultradifferentiable.weightQuot M i
      ≤ ∏ _i ∈ Finset.Icc 1 p, Ultradifferentiable.weightQuot M p :=
        Finset.prod_le_prod₀ (fun i _ ↦ (weightQuot_pos hM i).le) fun i hi ↦
          hmono (Finset.mem_Icc.mp hi).1 hp (Finset.mem_Icc.mp hi).2
    _ = (Ultradifferentiable.weightQuot M p) ^ p := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- For a positive log-convex sequence `M` and `p ≥ 1`,
`(M p) ^ (1 / p) ≤ (M 0) ^ (1 / p) * weightQuot M p`. -/
theorem rpow_inv_le_zero_rpow_inv_mul_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) :
    (M p) ^ ((p : ℝ)⁻¹) ≤ (M 0) ^ ((p : ℝ)⁻¹) * Ultradifferentiable.weightQuot M p := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hle : M p ≤ M 0 * (Ultradifferentiable.weightQuot M p) ^ p := by
    have h := mul_le_mul_of_nonneg_left (div_zero_le_weightQuot_pow hM hlc hp) hM0.le
    rwa [mul_div_cancel₀ _ hM0.ne'] at h
  calc (M p) ^ ((p : ℝ)⁻¹)
      ≤ (M 0 * (Ultradifferentiable.weightQuot M p) ^ p) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (isPosSeq_iff.mp hM p).le hle (by positivity)
    _ = (M 0) ^ ((p : ℝ)⁻¹) * ((Ultradifferentiable.weightQuot M p) ^ p) ^ ((p : ℝ)⁻¹) :=
        Real.mul_rpow hM0.le (pow_nonneg (weightQuot_pos hM p).le p)
    _ = (M 0) ^ ((p : ℝ)⁻¹) * Ultradifferentiable.weightQuot M p := by
        rw [Real.pow_rpow_inv_natCast (weightQuot_pos hM p).le (by omega)]

private lemma le_rpow_inv_of_le_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M) {p₀ : ℕ} {B : ℝ}
    (hB : 0 < B) (hq : ∀ i, p₀ ≤ i → B ≤ Ultradifferentiable.weightQuot M i) {p : ℕ}
    (hp₀ : p₀ ≤ p) :
    (M p₀) ^ ((p : ℝ)⁻¹) * B ^ (((p - p₀ : ℕ) : ℝ) * (p : ℝ)⁻¹) ≤ (M p) ^ ((p : ℝ)⁻¹) := by
  have hMp₀ : 0 < M p₀ := isPosSeq_iff.mp hM p₀
  have hprod : B ^ (p - p₀) ≤ M p / M p₀ := by
    rw [div_eq_prod_weightQuot_Icc hM hp₀]
    calc B ^ (p - p₀) = ∏ _i ∈ Finset.Icc (p₀ + 1) p, B := by
          rw [Finset.prod_const, Nat.card_Icc, show p + 1 - (p₀ + 1) = p - p₀ by omega]
      _ ≤ ∏ i ∈ Finset.Icc (p₀ + 1) p, Ultradifferentiable.weightQuot M i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hB.le) fun i hi ↦
            hq i ((Finset.mem_Icc.mp hi).1.trans' (Nat.le_succ p₀))
  have hMp_ge : M p₀ * B ^ (p - p₀) ≤ M p := by
    have h := mul_le_mul_of_nonneg_left hprod hMp₀.le; rwa [mul_div_cancel₀ _ hMp₀.ne'] at h
  calc (M p₀) ^ ((p : ℝ)⁻¹) * B ^ (((p - p₀ : ℕ) : ℝ) * (p : ℝ)⁻¹)
      = (M p₀ * B ^ (p - p₀)) ^ ((p : ℝ)⁻¹) := by
        rw [Real.mul_rpow hMp₀.le (by positivity), Real.rpow_natCast_mul hB.le]
    _ ≤ (M p) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hMp_ge (by positivity)

private lemma rpow_inv_le_of_weightQuot_le {M : ℕ → ℝ} (hM : IsPosSeq M) {p₀ : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ i, p₀ ≤ i → Ultradifferentiable.weightQuot M i ≤ B) {p : ℕ}
    (hp₀ : p₀ ≤ p) :
    (M p) ^ ((p : ℝ)⁻¹) ≤ (M p₀) ^ ((p : ℝ)⁻¹) * B ^ (((p - p₀ : ℕ) : ℝ) * (p : ℝ)⁻¹) := by
  have hMp₀ : 0 < M p₀ := isPosSeq_iff.mp hM p₀
  have hprod : M p / M p₀ ≤ B ^ (p - p₀) := by
    rw [div_eq_prod_weightQuot_Icc hM hp₀]
    calc ∏ i ∈ Finset.Icc (p₀ + 1) p, Ultradifferentiable.weightQuot M i
        ≤ ∏ _i ∈ Finset.Icc (p₀ + 1) p, B :=
          Finset.prod_le_prod₀ (fun i _ ↦ (weightQuot_pos hM i).le) fun i hi ↦
            hq i ((Finset.mem_Icc.mp hi).1.trans' (Nat.le_succ p₀))
      _ = B ^ (p - p₀) := by
          rw [Finset.prod_const, Nat.card_Icc, show p + 1 - (p₀ + 1) = p - p₀ by omega]
  have hMp_le : M p ≤ M p₀ * B ^ (p - p₀) := by
    have h := mul_le_mul_of_nonneg_left hprod hMp₀.le; rwa [mul_div_cancel₀ _ hMp₀.ne'] at h
  calc (M p) ^ ((p : ℝ)⁻¹) ≤ (M p₀ * B ^ (p - p₀)) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (isPosSeq_iff.mp hM p).le hMp_le (by positivity)
    _ = (M p₀) ^ ((p : ℝ)⁻¹) * B ^ (((p - p₀ : ℕ) : ℝ) * (p : ℝ)⁻¹) := by
        rw [Real.mul_rpow hMp₀.le (by positivity), Real.rpow_natCast_mul hB]

/-- For any positive sequence `M` (without assuming log-convexity), `weightQuot M p → +∞` implies
`IsProperWeight M`. -/
theorem isProperWeight_of_tendsto_weightQuot_atTop {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hq : Tendsto (Ultradifferentiable.weightQuot M) atTop atTop) :
    Ultradifferentiable.IsProperWeight M := by
  rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop]
  rw [tendsto_atTop_atTop] at hq
  intro b; let B : ℝ := max b 1; have hB1 : 1 ≤ B := le_max_right b 1
  rcases hq ((2 * B) ^ 2) with ⟨K, hK⟩
  rcases eventually_atTop.mp ((tendsto_const_rpow_inv_nat (isPosSeq_iff.mp hM K)).eventually
    (Ici_mem_nhds (by norm_num : (2 : ℝ)⁻¹ < 1))) with ⟨K', hK'⟩
  refine ⟨max (max (2 * K) K') 1, fun p hp ↦ (le_max_left b 1).trans ?_⟩
  have hp2K : 2 * K ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hp
  have hp1 : 1 ≤ p := (le_max_right _ _).trans hp
  have hexp_ge : (1 / 2 : ℝ) ≤ ((p - K : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hp1)]
    exact_mod_cast (by omega : 1 * p ≤ (p - K) * 2)
  have hpow_ge : 2 * B ≤ ((2 * B) ^ 2) ^ (((p - K : ℕ) : ℝ) * (p : ℝ)⁻¹) := by
    calc 2 * B = ((2 * B) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (2 * B) 2, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ ((2 * B) ^ 2) ^ (((p - K : ℕ) : ℝ) * (p : ℝ)⁻¹) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [hB1]) hexp_ge
  calc B = (2 : ℝ)⁻¹ * (2 * B) := by ring
    _ ≤ (M K) ^ ((p : ℝ)⁻¹) * ((2 * B) ^ 2) ^ (((p - K : ℕ) : ℝ) * (p : ℝ)⁻¹) :=
        mul_le_mul (hK' p (((le_max_right _ _).trans (le_max_left _ _)).trans hp)) hpow_ge
          (by positivity) (Real.rpow_nonneg (isPosSeq_iff.mp hM K).le _)
    _ ≤ (M p) ^ ((p : ℝ)⁻¹) :=
        le_rpow_inv_of_le_weightQuot hM (pow_pos (by linarith : 0 < 2 * B) 2) hK (by omega)

/-- For a positive log-convex sequence `M`, `IsProperWeight M` is equivalent to
`weightQuot M p → +∞`. -/
theorem isProperWeight_iff_tendsto_weightQuot_atTop {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) :
    Ultradifferentiable.IsProperWeight M ↔
      Tendsto (Ultradifferentiable.weightQuot M) atTop atTop := by
  refine ⟨fun hp ↦ ?_, isProperWeight_of_tendsto_weightQuot_atTop hM⟩
  rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop] at hp
  rw [tendsto_atTop_atTop]; intro b
  rcases eventually_atTop.mp ((tendsto_const_rpow_inv_nat (isPosSeq_iff.mp hM 0)).eventually
    (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))) with ⟨N₁, hN₁⟩
  rcases hp (2 * max b 0) with ⟨N₂, hN₂⟩
  refine ⟨max (max N₁ N₂) 1, fun p hp' ↦ ?_⟩
  have h1 := hN₂ p (((le_max_right _ _).trans (le_max_left _ _)).trans hp')
  have h2 := rpow_inv_le_zero_rpow_inv_mul_weightQuot hM hlc ((le_max_right _ _).trans hp')
  have h3 := mul_le_mul_of_nonneg_right
    (hN₁ p (((le_max_left _ _).trans (le_max_left _ _)).trans hp')) (weightQuot_pos hM p).le
  linarith [le_max_left b 0]

private lemma tendsto_rpow_inv_mul_sub_rpow {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (p₀ : ℕ) :
    Tendsto (fun p : ℕ ↦ a ^ ((p : ℝ)⁻¹) * c ^ (((p - p₀ : ℕ) : ℝ) * (p : ℝ)⁻¹))
      atTop (𝓝 c) := by
  have h0 : Tendsto (fun p : ℕ ↦ ((p - p₀ : ℕ) : ℝ) * (p : ℝ)⁻¹) atTop (𝓝 1) := by
    have hsub : Tendsto (fun p : ℕ ↦ (1 : ℝ) - (p₀ : ℝ) * (p : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa [mul_zero, sub_zero] using tendsto_const_nhds.sub
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (p₀ : ℝ))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max p₀ 1)] with p hp
    rw [Nat.cast_sub (le_trans (le_max_left _ _) hp), sub_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  simpa [Function.comp_def, one_mul, Real.rpow_one] using
    (tendsto_const_rpow_inv_nat ha).mul ((Real.continuousAt_const_rpow hc).tendsto.comp h0)

/-- If `weightQuot M` converges to a finite limit `C ∈ ℝ` for a positive sequence `M`, then
`(M p) ^ (1 / p)` also converges to `C`. -/
theorem tendsto_rpow_inv_of_tendsto_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M) {C : ℝ}
    (hlim : Tendsto (Ultradifferentiable.weightQuot M) atTop (𝓝 C)) :
    Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C) := by
  have hC_nn : 0 ≤ C := ge_of_tendsto' hlim fun p ↦ (weightQuot_pos hM p).le
  rw [Metric.tendsto_atTop]; intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  rcases eventually_atTop.mp (hlim.eventually (Iic_mem_nhds (by linarith : C < C + ε / 2)))
    with ⟨p₁, hp₁⟩
  have hev_up : ∀ᶠ p : ℕ in atTop, (M p) ^ ((p : ℝ)⁻¹) < C + ε := by
    have hlim_up := tendsto_rpow_inv_mul_sub_rpow (isPosSeq_iff.mp hM p₁)
      (by linarith : C + ε / 2 ≠ 0) p₁
    filter_upwards [eventually_ge_atTop (max p₁ 1),
      hlim_up.eventually (Iio_mem_nhds (by linarith : C + ε / 2 < C + ε))] with p hp hlt
    exact (rpow_inv_le_of_weightQuot_le hM (by linarith) hp₁
      ((le_max_left _ _).trans hp)).trans_lt hlt
  have hev_lo : ∀ᶠ p : ℕ in atTop, C - ε < (M p) ^ ((p : ℝ)⁻¹) := by
    rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
    · exact Filter.Eventually.of_forall fun p ↦
        by linarith [Real.rpow_nonneg (isPosSeq_iff.mp hM p).le ((p : ℝ)⁻¹)]
    · let δ : ℝ := min (ε / 2) (C / 2)
      have hCδ : 0 < C - δ := by linarith [min_le_right (ε / 2) (C / 2)]
      have hCδ_lt : C - δ < C := by linarith [lt_min hε2 (half_pos hC_pos)]
      rcases eventually_atTop.mp (hlim.eventually (Ici_mem_nhds hCδ_lt)) with ⟨p₂, hp₂⟩
      have hlim_lo := tendsto_rpow_inv_mul_sub_rpow (isPosSeq_iff.mp hM p₂) hCδ.ne' p₂
      filter_upwards [eventually_ge_atTop (max p₂ 1),
        hlim_lo.eventually (Ioi_mem_nhds (by linarith [min_le_left (ε / 2) (C / 2)] :
          C - ε < C - δ))] with p hp hgt
      exact hgt.trans_le (le_rpow_inv_of_le_weightQuot hM hCδ hp₂ ((le_max_left _ _).trans hp))
  rcases eventually_atTop.mp (hev_up.and hev_lo) with ⟨N, hN⟩
  exact ⟨N, fun p hp ↦ by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN p hp).2],
    by linarith [(hN p hp).1]⟩⟩

/-- For any positive log-convex sequence `M`, both `ENNReal.ofReal (weightQuot M p)` and
`ENNReal.ofReal ((M p) ^ (1 / p))` converge to `weightRootLiminf M = weightRootLimsup M > 0`. -/
theorem tendsto_weightQuot_and_rpow_inv_weightRootLiminf {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) :
    0 < weightRootLiminf M ∧
      weightRootLimsup M = weightRootLiminf M ∧
      Tendsto (fun p : ℕ ↦ ENNReal.ofReal (Ultradifferentiable.weightQuot M p))
        atTop (𝓝 (weightRootLiminf M)) ∧
      Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)))
        atTop (𝓝 (weightRootLiminf M)) := by
  rcases exists_tendsto_weightQuot hM hlc with ⟨L, hLpos, hqL⟩
  have hrL : Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop (𝓝 L) := by
    by_cases hLtop : L = ⊤
    · subst hLtop
      have hq_top : Tendsto (Ultradifferentiable.weightQuot M) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ by
          rcases eventually_atTop.mp
            (hqL.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top : ENNReal.ofReal (max b 0) < ⊤)))
            with ⟨N, hN⟩
          exact ⟨N, fun n hn ↦ by
            linarith [le_max_left b 0,
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right b 0)).mp (hN n hn)]⟩
      have hprop := isProperWeight_of_tendsto_weightQuot_atTop hM hq_top
      rw [Ultradifferentiable.isProperWeight_iff] at hprop
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro y
      filter_upwards [hprop.eventually (eventually_gt_atTop (y : ℝ))] with p hp
      exact ENNReal.coe_lt_ofReal.mpr hp
    · have hq_real : Tendsto (Ultradifferentiable.weightQuot M) atTop (𝓝 L.toReal) :=
        ((ENNReal.continuousAt_toReal hLtop).tendsto.comp hqL).congr fun p ↦
          ENNReal.toReal_ofReal (weightQuot_pos hM p).le
      rw [← ENNReal.ofReal_toReal hLtop]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_rpow_inv_of_tendsto_weightQuot hM hq_real)
  have hliminf : weightRootLiminf M = L := by rw [weightRootLiminf_def]; exact hrL.liminf_eq
  have hlimsup : weightRootLimsup M = L := by rw [weightRootLimsup_def]; exact hrL.limsup_eq
  rw [hliminf, hlimsup]; exact ⟨hLpos, rfl, hqL, hrL⟩

/-- Parity weight sequence `M 0 = 1`, `M p = c ^ p` for odd `p`, and `M p = d ^ p` for even
`p ≥ 2`. -/
noncomputable def parityWeightSeq (c d : ℝ) (p : ℕ) : ℝ :=
  if Odd p then c ^ p else d ^ p

theorem parityWeightSeq_def (c d : ℝ) :
    parityWeightSeq c d = fun p ↦ if Odd p then c ^ p else d ^ p := by rfl

@[simp, grind =]
theorem parityWeightSeq_apply (c d : ℝ) (p : ℕ) :
    parityWeightSeq c d p = if Odd p then c ^ p else d ^ p := by rfl

/-- At `p = 0`, `parityWeightSeq c d 0 = 1`. -/
theorem parityWeightSeq_zero (c d : ℝ) : parityWeightSeq c d 0 = 1 := by simp

/-- Positivity of `parityWeightSeq c d` for `0 < c` and `0 < d`. -/
theorem isPosSeq_parityWeightSeq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IsPosSeq (parityWeightSeq c d) := isPosSeq_iff.mpr fun p ↦ by
  rw [parityWeightSeq_apply]; split_ifs; exacts [pow_pos hc p, pow_pos hd p]

/-- For `0 < c < 1 < d`, `liminf_{p → +∞} weightQuot (parityWeightSeq c d) p = 0`. -/
theorem liminf_weightQuot_parityWeightSeq {c d : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 1 < d) :
    liminf (fun p : ℕ ↦
      ENNReal.ofReal (Ultradifferentiable.weightQuot (parityWeightSeq c d) p))
      atTop = 0 := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd1
  have hcd_lt : c / d < 1 := (div_lt_one hd0).mpr (hc1.trans hd1)
  have hcd_nn : 0 ≤ c / d := div_nonneg hc0.le hd0.le
  have hq_val : ∀ k : ℕ, Ultradifferentiable.weightQuot (parityWeightSeq c d) (2 * k + 1) =
      c * ((c / d) ^ 2) ^ k := fun k ↦ by
    rw [Ultradifferentiable.weightQuot_succ, parityWeightSeq_apply, parityWeightSeq_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨k, by ring⟩),
      div_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ]; ring
  have hsub : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Ultradifferentiable.weightQuot (parityWeightSeq c d) (2 * k + 1)))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun k : ℕ ↦ c * ((c / d) ^ 2) ^ k) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith : (c / d) ^ 2 < 1))
    have henn := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at henn
    exact henn.congr fun k ↦ by dsimp only [Function.comp_def]; rw [hq_val k]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) bot_le
  refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦ ?_)
  rcases eventually_atTop.mp (hsub.eventually (Iic_mem_nhds hε)) with ⟨K, hK⟩
  exact ⟨2 * max N K + 1, by omega, hK (max N K) (le_max_right N K)⟩

/-- For `0 < c < 1 < d`, `weightRootLiminf (parityWeightSeq c d) = ENNReal.ofReal c`. -/
theorem weightRootLiminf_parityWeightSeq {c d : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 1 < d) :
    weightRootLiminf (parityWeightSeq c d) = ENNReal.ofReal c := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd1
  rw [weightRootLiminf_def]; refine le_antisymm ?_ ?_
  · refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N + 1,
      by omega, ?_⟩)
    rw [parityWeightSeq_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨N, rfl⟩ h,
      Real.pow_rpow_inv_natCast hc0.le (by omega)]
  · rw [Filter.liminf_eq]; refine le_sSup ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    rw [parityWeightSeq_apply]; split_ifs
    · rw [Real.pow_rpow_inv_natCast hc0.le (by omega)]
    · rw [Real.pow_rpow_inv_natCast hd0.le (by omega)]
      exact ENNReal.ofReal_le_ofReal (hc1.trans hd1).le

/-- For `0 < c < 1 < d`, `weightRootLimsup (parityWeightSeq c d) = ENNReal.ofReal d`. -/
theorem weightRootLimsup_parityWeightSeq {c d : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 1 < d) :
    weightRootLimsup (parityWeightSeq c d) = ENNReal.ofReal d := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd1
  rw [weightRootLimsup_def]; refine le_antisymm ?_ ?_
  · rw [Filter.limsup_eq]; refine sInf_le ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    rw [parityWeightSeq_apply]; split_ifs
    · rw [Real.pow_rpow_inv_natCast hc0.le (by omega)]
      exact ENNReal.ofReal_le_ofReal (hc1.trans hd1).le
    · rw [Real.pow_rpow_inv_natCast hd0.le (by omega)]
  · refine Filter.le_limsup_of_frequently_le ?_
      ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩
    refine Filter.frequently_atTop.mpr fun N ↦ ⟨2 * (N + 1), by omega, ?_⟩
    have hnot_odd : ¬ Odd (2 * (N + 1)) := Nat.not_odd_iff_even.mpr ⟨N + 1, by ring⟩
    rw [parityWeightSeq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_odd,
      Real.pow_rpow_inv_natCast hd0.le (by omega)]

/-- For `0 < c < 1 < d`, `limsup_{p → +∞} weightQuot (parityWeightSeq c d) p = ⊤`. -/
theorem limsup_weightQuot_parityWeightSeq {c d : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 1 < d) :
    limsup (fun p : ℕ ↦
      ENNReal.ofReal (Ultradifferentiable.weightQuot (parityWeightSeq c d) p))
      atTop = ⊤ := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd1
  have hdc : 1 < d / c := (one_lt_div hc0).mpr (hc1.trans hd1)
  rw [eq_top_iff]; refine le_of_forall_lt fun r hr ↦ ?_
  refine lt_of_lt_of_le (show r < ENNReal.ofReal (r.toReal + 1) by
    nth_rw 1 [← ENNReal.ofReal_toReal hr.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) ?_
  refine Filter.le_limsup_of_frequently_le ?_
    ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩
  rw [Filter.frequently_atTop]
  have hsub : Tendsto (fun k : ℕ ↦ d * (d / c) ^ (2 * k + 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hdc).comp
      (tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun k hk ↦ by omega⟩)).const_mul_atTop hd0
  rcases eventually_atTop.mp (hsub.eventually (eventually_ge_atTop (r.toReal + 1))) with ⟨K, hK⟩
  intro N; let k := max N K; refine ⟨2 * (k + 1), by omega, ?_⟩
  have hval : Ultradifferentiable.weightQuot (parityWeightSeq c d) (2 * (k + 1)) =
      d * (d / c) ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Ultradifferentiable.weightQuot_succ,
      parityWeightSeq_apply, parityWeightSeq_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, div_pow, pow_succ]
    field_simp [hc0.ne']
  rw [hval]; exact ENNReal.ofReal_le_ofReal (hK k (le_max_right N K))

/-! ### Section 2.3: Pointwise log-convex minorant -/

private lemma logConvexMinorantSet_nonempty {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    ({x : ℝ | ∃ L : ℕ → ℝ, (∀ q : ℕ, 0 ≤ L q) ∧ IsLogConvexWeightSeq L ∧
      (∀ q : ℕ, L q ≤ M q) ∧ L p = x}).Nonempty :=
  ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, isLogConvexWeightSeq_iff.mpr fun _ _ ↦ by simp,
    fun q ↦ (isPosSeq_iff.mp hM q).le, rfl⟩

private lemma logConvexMinorantSet_bddAbove (M : ℕ → ℝ) (p : ℕ) :
    BddAbove {x : ℝ | ∃ L : ℕ → ℝ, (∀ q : ℕ, 0 ≤ L q) ∧ IsLogConvexWeightSeq L ∧
      (∀ q : ℕ, L q ≤ M q) ∧ L p = x} :=
  ⟨M p, by rintro _ ⟨L, _, _, hLM, rfl⟩; exact hLM p⟩

/-- Non-negativity of `logConvexMinorant M p` for any positive sequence `M`. -/
theorem logConvexMinorant_nonneg {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    0 ≤ logConvexMinorant M p := by
  rw [logConvexMinorant_apply]
  exact le_csSup (logConvexMinorantSet_bddAbove M p)
    ⟨fun _ ↦ 0, fun _ ↦ le_rfl, isLogConvexWeightSeq_iff.mpr fun _ _ ↦ by simp,
      fun q ↦ (isPosSeq_iff.mp hM q).le, rfl⟩

/-- Every non-negative log-convex minorant `L ≤ M` satisfies `L ≤ logConvexMinorant M`. -/
theorem le_logConvexMinorant {M L : ℕ → ℝ} (hL0 : ∀ q : ℕ, 0 ≤ L q)
    (hLlc : IsLogConvexWeightSeq L) (hLM : ∀ q : ℕ, L q ≤ M q) (p : ℕ) :
    L p ≤ logConvexMinorant M p := by
  rw [logConvexMinorant_apply]
  exact le_csSup (logConvexMinorantSet_bddAbove M p) ⟨L, hL0, hLlc, hLM, rfl⟩

/-- Pointwise bound `logConvexMinorant M p ≤ M p` for any positive sequence `M`. -/
theorem logConvexMinorant_le {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    logConvexMinorant M p ≤ M p := by
  rw [logConvexMinorant_apply]
  exact csSup_le (logConvexMinorantSet_nonempty hM p) fun _ ⟨L, _, _, hLM, hLp⟩ ↦ hLp ▸ hLM p

/-- Always `logConvexMinorant M 0 = M 0` for any positive sequence `M`. -/
theorem logConvexMinorant_zero_eq {M : ℕ → ℝ} (hM : IsPosSeq M) :
    logConvexMinorant M 0 = M 0 := by
  let L : ℕ → ℝ := fun p ↦ if p = 0 then M 0 else 0
  have hL0 : ∀ q : ℕ, 0 ≤ L q := fun q ↦ by
    dsimp only [L]; split_ifs; exacts [(isPosSeq_iff.mp hM 0).le, le_rfl]
  have hLlc : IsLogConvexWeightSeq L := isLogConvexWeightSeq_iff.mpr fun p hp ↦ by
    dsimp only [L]; rw [ite_eq_right_iff.mpr (by omega), zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (hL0 (p - 1)) (hL0 (p + 1))
  have hLM : ∀ q : ℕ, L q ≤ M q := fun q ↦ by
    dsimp only [L]; split_ifs with h; exacts [h ▸ le_rfl, (isPosSeq_iff.mp hM q).le]
  exact le_antisymm (logConvexMinorant_le hM 0)
    (by simpa [L] using le_logConvexMinorant hL0 hLlc hLM 0)

/-- Monotonicity of `logConvexMinorant` with respect to pointwise order of positive sequences. -/
theorem logConvexMinorant_mono {M N : ℕ → ℝ} (hM : IsPosSeq M)
    (hMN : ∀ q : ℕ, M q ≤ N q) (p : ℕ) :
    logConvexMinorant M p ≤ logConvexMinorant N p := by
  rw [logConvexMinorant_apply, logConvexMinorant_apply]
  refine csSup_le_csSup (logConvexMinorantSet_bddAbove N p)
    (logConvexMinorantSet_nonempty hM p) ?_
  rintro x ⟨L, hL0, hLlc, hLM, rfl⟩
  exact ⟨L, hL0, hLlc, fun q ↦ (hLM q).trans (hMN q), rfl⟩

/-- If `weightRootInf M > 0`, then `logConvexMinorant M` is strictly positive at every index. -/
theorem logConvexMinorant_pos_of_weightRootInf_pos {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hinf : 0 < weightRootInf M) :
    IsPosSeq (logConvexMinorant M) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  let u : ℝ≥0∞ := min (weightRootInf M) 1
  have hu_lt : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  let c : ℝ := u.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos (lt_min hinf zero_lt_one).ne' hu_lt.ne
  let L : ℕ → ℝ := fun p ↦ M 0 * c ^ p
  have hL_pos : ∀ q : ℕ, 0 < L q := fun q ↦ mul_pos hM0 (pow_pos hc_pos q)
  have hLlc : IsLogConvexWeightSeq L := isLogConvexWeightSeq_iff.mpr fun p hp ↦ by
    dsimp only [L]
    have hexp : (c ^ p) ^ 2 = c ^ (p - 1) * c ^ (p + 1) := by
      rw [← pow_mul, ← pow_add, show p * 2 = p - 1 + (p + 1) by omega]
    rw [mul_pow, hexp]; ring_nf; exact le_rfl
  have hLM : ∀ q : ℕ, L q ≤ M q := fun q ↦ by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [L]
    · have hMq : 0 < M q := isPosSeq_iff.mp hM q
      have hc_le_root : c ≤ (M q / M 0) ^ ((q : ℝ)⁻¹) :=
        (ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos (div_pos hMq hM0) _).le).mp (by
          rw [ENNReal.ofReal_toReal hu_lt.ne]
          exact (min_le_left _ _).trans (by
            rw [weightRootInf_def]; exact iInf_le (fun r : {r : ℕ // 0 < r} ↦
              ENNReal.ofReal ((M r / M 0) ^ (((r : ℕ) : ℝ)⁻¹))) ⟨q, hq⟩))
      have hcq : c ^ q ≤ M q / M 0 := by
        calc c ^ q ≤ ((M q / M 0) ^ ((q : ℝ)⁻¹)) ^ q := pow_le_pow_left₀ hc_pos.le hc_le_root q
          _ = M q / M 0 := Real.rpow_inv_natCast_pow (div_pos hMq hM0).le hq.ne'
      exact (le_div_iff₀' hM0).mp hcq
  exact isPosSeq_iff.mpr fun p ↦
    lt_of_lt_of_le (hL_pos p) (le_logConvexMinorant (fun q ↦ (hL_pos q).le) hLlc hLM p)

/-- The log-convex minorant `logConvexMinorant M` of any positive sequence `M` is log-convex. -/
theorem isLogConvexWeightSeq_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M) :
    IsLogConvexWeightSeq (logConvexMinorant M) := by
  rw [isLogConvexWeightSeq_iff]; intro p hp
  have hle_sqrt : logConvexMinorant M p ≤
      Real.sqrt (logConvexMinorant M (p - 1) * logConvexMinorant M (p + 1)) := by
    rw [logConvexMinorant_apply]; refine csSup_le (logConvexMinorantSet_nonempty hM p) ?_
    rintro _ ⟨L, hL0, hLlc, hLM, rfl⟩
    rw [← Real.sqrt_sq (hL0 p)]
    exact Real.sqrt_le_sqrt ((isLogConvexWeightSeq_iff.mp hLlc p hp).trans
      (mul_le_mul (le_logConvexMinorant hL0 hLlc hLM (p - 1))
        (le_logConvexMinorant hL0 hLlc hLM (p + 1)) (hL0 (p + 1))
        (logConvexMinorant_nonneg hM (p - 1))))
  calc (logConvexMinorant M p) ^ 2
      ≤ (Real.sqrt (logConvexMinorant M (p - 1) * logConvexMinorant M (p + 1))) ^ 2 :=
        pow_le_pow_left₀ (logConvexMinorant_nonneg hM p) hle_sqrt 2
    _ = logConvexMinorant M (p - 1) * logConvexMinorant M (p + 1) :=
        Real.sq_sqrt (mul_nonneg (logConvexMinorant_nonneg hM (p - 1))
          (logConvexMinorant_nonneg hM (p + 1)))

/-- For a positive sequence `M`, `logConvexMinorant M = M` if and only if `M` is log-convex. -/
theorem logConvexMinorant_eq_self_iff {M : ℕ → ℝ} (hM : IsPosSeq M) :
    logConvexMinorant M = M ↔ IsLogConvexWeightSeq M := by
  refine ⟨fun h ↦ h ▸ isLogConvexWeightSeq_logConvexMinorant hM, fun hlc ↦ ?_⟩
  ext p
  exact le_antisymm (logConvexMinorant_le hM p)
    (le_logConvexMinorant (fun q ↦ (isPosSeq_iff.mp hM q).le) hlc (fun _ ↦ le_rfl) p)

end

end Papers.arxiv_2307_07902
