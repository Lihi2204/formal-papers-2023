module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Pressure Function Regularity and Critical-Dimension Thresholds

Properties of the thermodynamic pressure `gaussSubsystemPressure A (cfPotential B s)`, the critical
dimension `critDim A B` (`s_B(A)`), and finite-level partition thresholds `levelCritDim d t A B n`
(`s_B(A, n)`) under standard Lean axioms:

1. **Splitting, phase transition, and normalization at `s = 1`**: additive shift decomposition
   `gaussSubsystemPressure A (cfPotential B s) = gaussSubsystemPressure A (cfPotential 1 s) -
   (2s - 1) log B`, divergence to `⊤` on `(-∞, 1/2]` and finiteness on `(1/2, ∞)` for `A = Ici 1`,
   and `P_{Ici 1}(φ_{1,1}) = 0` via full cylinder measure `∑_w |I_n(w)| = 1`.
2. **Strict decrease, convexity, continuity, and pole at `1/2`**: explicit `log 2` slope bound,
   finite-sum Young/Hölder convexity, `ContinuousOn` via `ConvexOn.continuousOn`, and divergence
   to `+∞` as `s → (1/2)⁺`.
3. **Finite-level and finite-alphabet approximation**: existence and uniqueness of zeros, strict
   inequalities on `levelCritSum`, and convergence `s_B(n) → s_B`, `s_B(M, n) → s_B(M)`, and
   `s_B(M) → s_B` for all `d ≥ 1`, `B ≥ 1`, and `M : ℕ`.
4. **Dependence of `s_B` on `B`**: `ContinuousOn` and `StrictAntiOn` on `(1, ∞)`, boundary limits
   `s_B → 1` as `B → 1⁺` and `s_B → 1/2` as `B → ∞`, and `1/2 < s_B ≤ 1` for `B ≥ 1`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

private lemma mem_gaussFullSubshift_of_mem_gaussSubshift {A : Set ℕ} (hA : A ⊆ Ici 1) {x : ℝ}
    (hx : x ∈ gaussSubshift A) : x ∈ gaussFullSubshift := by
  rw [gaussFullSubshift_def]; exact gaussSubshift_mono hA hx

private lemma ennreal_le_tsum {α : Type*} (f : α → ℝ≥0∞) (a : α) : f a ≤ ∑' x, f x := by
  classical
  simpa using sum_le_tsum (f := f) {a}

/-! ### Splitting Law, Finiteness Dichotomy, and Value at `s = 1` -/

/-- Additive-constant splitting for the geometric-mean thermodynamic potential. -/
theorem gaussSubsystemPressure_cfPotential_eq_add {A : Set ℕ} (hA : A ⊆ Ici 1) (hne : A.Nonempty)
    (B s : ℝ) :
    gaussSubsystemPressure A (cfPotential B s) =
      gaussSubsystemPressure A (cfPotential 1 s) + ((-(2 * s - 1) * Real.log B : ℝ) : EReal) := by
  have hfun : cfPotential B s = fun x ↦ cfPotential 1 s x + (-(2 * s - 1) * Real.log B) := by
    ext x; simp only [cfPotential_apply, Real.log_one, mul_zero, sub_zero]; ring
  rw [hfun]
  exact gaussSubsystemPressure_add_const hA hne (gaussCylinderVar_cfPotential_one_lt_top 1 s)
    (-(2 * s - 1) * Real.log B)

/-- Antitonicity of `s ↦ gaussSubsystemPressure A (cfPotential B s)` on all of `ℝ` whenever
`1 ≤ B` and `A ⊆ Ici 1`. -/
theorem antitone_gaussSubsystemPressure_cfPotential {A : Set ℕ} (hA : A ⊆ Ici 1) {B : ℝ}
    (hB : 1 ≤ B) :
    Antitone (fun s ↦ gaussSubsystemPressure A (cfPotential B s)) := fun _ _ hs ↦
  gaussSubsystemPressure_mono_potential hA fun x hx ↦ by
    have hx01 := gaussFullSubshift_subset_Ioo (mem_gaussFullSubshift_of_mem_gaussSubshift hA hx)
    have hlogx : Real.log x ≤ 0 := Real.log_nonpos hx01.1.le hx01.2.le
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
    simp only [cfPotential_apply]
    nlinarith

/-- For `s ≤ 1 / 2`, `gaussSubsystemPressure (Ici 1) (cfPotential B s) = ⊤`. -/
theorem gaussSubsystemPressure_cfPotential_eq_top_of_le_one_half (B : ℝ) {s : ℝ}
    (hs : s ≤ 1 / 2) : gaussSubsystemPressure (Ici 1) (cfPotential B s) = ⊤ := by
  have hhalf : gaussSubsystemPressure (Ici 1) (cfPotential 1 (1 / 2)) = ⊤ := by
    rw [gaussSubsystemPressure_cfPotential_eq_gaussGeomPotential Subset.rfl 1 (1 / 2)]
    simp only [Real.log_one, mul_zero]
    have ht := tendsto_gaussContinuantSum (A := Ici 1) Subset.rfl nonempty_Ici
      (by norm_num : (0 : ℝ) ≤ 1 / 2) 0
    have hev : (fun n : ℕ ↦ gaussPressureRatio (gaussContinuantSum (Ici 1) (1 / 2) 0 n) n) =ᶠ[
        atTop] fun _ ↦ (⊤ : EReal) :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only; rw [gaussContinuantSum_Ici_one_half_eq_top hn, gaussPressureRatio_top]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
  have h1 : gaussSubsystemPressure (Ici 1) (cfPotential 1 s) = ⊤ :=
    top_le_iff.mp (hhalf ▸ antitone_gaussSubsystemPressure_cfPotential Subset.rfl le_rfl hs)
  rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B s, h1, EReal.top_add_coe]

/-- For `1 / 2 < s`, `gaussSubsystemPressure (Ici 1) (cfPotential B s) < ⊤`. -/
theorem gaussSubsystemPressure_cfPotential_lt_top_of_one_half_lt (B : ℝ) {s : ℝ}
    (hs : 1 / 2 < s) : gaussSubsystemPressure (Ici 1) (cfPotential B s) < ⊤ := by
  have hs0 : 0 ≤ s := by linarith
  have hQ1_lt := gaussContinuantSum_Ici_one_one_lt_top hs
  have hQ1_pos : 0 < gaussContinuantSum (Ici 1) s 0 1 := by
    let w₀ : {u : Fin 1 → ℕ // ∀ i, u i ∈ Ici 1} := ⟨fun _ ↦ 1, fun _ ↦ mem_Ici.mpr le_rfl⟩
    rw [gaussContinuantSum_def]
    have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w₀.1) 1 :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ w₀.2 i) j)
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (sq_pos_of_pos hq) (-s)))).trans_le
      (ennreal_le_tsum (fun w : {u : Fin 1 → ℕ // ∀ i, u i ∈ Ici 1} ↦
        ENNReal.ofReal (Real.exp (((1 : ℕ) : ℝ) * 0) *
          (((cfDenSeq (gaussWordSeq w.1) 1 : ℝ) ^ 2) ^ (-s)))) w₀)
  have hQ_pow : ∀ n : ℕ, gaussContinuantSum (Ici 1) s 0 n ≤
      gaussContinuantSum (Ici 1) s 0 1 ^ n := fun n ↦ by
    induction n with
    | zero =>
      let eqv : {u : Fin 0 → ℕ // ∀ i, u i ∈ Ici 1} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩,
          fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ ↦ rfl⟩
      rw [gaussContinuantSum_def, ← eqv.symm.tsum_eq, tsum_fintype]; simp
    | succ k ih =>
      rw [pow_succ]
      exact (gaussContinuantSum_Ici_one_add_le hs0 k 1).trans
        (mul_le_mul_of_nonneg_right ih zero_le)
  have h1_lt : gaussSubsystemPressure (Ici 1) (cfPotential 1 s) < ⊤ := by
    rw [gaussSubsystemPressure_cfPotential_eq_gaussGeomPotential Subset.rfl 1 s]
    simp only [Real.log_one, mul_zero]
    have hle : gaussSubsystemPressure (Ici 1) (gaussGeomPotential s 0) ≤
        ((Real.log (gaussContinuantSum (Ici 1) s 0 1).toReal : ℝ) : EReal) := by
      have ht := tendsto_gaussContinuantSum (A := Ici 1) Subset.rfl nonempty_Ici hs0 0
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpow_ne := (ENNReal.pow_lt_top hQ1_lt (n := n)).ne
      have hpow_pos := pow_ne_zero n hQ1_pos.ne'
      refine (gaussPressureRatio_mono (hQ_pow n) n).trans_eq ?_
      rw [gaussPressureRatio_def]
      simp only [hpow_ne, hpow_pos, ↓reduceIte, ENNReal.toReal_pow, Real.log_pow]
      congr 1; exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne'
    exact hle.trans_lt (EReal.coe_lt_top _)
  rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B s]
  exact EReal.add_lt_top h1_lt.ne (EReal.coe_ne_top _)

/-- For `1 / 2 < s`, `gaussSubsystemPressure (Ici 1) (cfPotential B s)` is finite (`≠ ⊤`). -/
theorem gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt (B : ℝ) {s : ℝ}
    (hs : 1 / 2 < s) : gaussSubsystemPressure (Ici 1) (cfPotential B s) ≠ ⊤ :=
  (gaussSubsystemPressure_cfPotential_lt_top_of_one_half_lt B hs).ne

/-- Real-valued splitting law for `gaussSubsystemPressure (Ici 1) (cfPotential B s)` on
`1 / 2 < s`. -/
theorem toReal_gaussSubsystemPressure_cfPotential_eq (B : ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal =
      (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal - (2 * s - 1) * Real.log B := by
  have hne_top := gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt 1 hs
  have hne_bot := gaussSubsystemPressure_ne_bot (Subset.rfl : Ici (1 : ℕ) ⊆ Ici 1) nonempty_Ici
    (cfPotential 1 s)
  rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B s,
    EReal.toReal_add hne_top hne_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  ring

/-- For finite `F ⊆ Ici 1`, `gaussSubsystemPressure (F : Set ℕ) (cfPotential B s) < ⊤`
for all `B, s : ℝ`. -/
theorem gaussSubsystemPressure_cfPotential_finset_lt_top {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ Ici 1)
    (B s : ℝ) : gaussSubsystemPressure (F : Set ℕ) (cfPotential B s) < ⊤ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, gaussSubsystemPressure_empty]; exact bot_lt_top
  · let M : ℕ := F.sup id
    let K : ℝ := 2 * |s| * Real.log ((M : ℝ) + 1) + |(2 * s - 1) * Real.log B|
    have hle_K : ∀ x ∈ gaussSubshift (F : Set ℕ), cfPotential B s x ≤ K := fun x hx ↦ by
      have hx01 := gaussFullSubshift_subset_Ioo (mem_gaussFullSubshift_of_mem_gaussSubshift hF hx)
      have hdig_mem : cfDigit x 1 ∈ F := (mem_gaussSubshift_iff.mp hx).2 1 le_rfl
      have hcyl : x ∈ closedCylinder (cfDigit x) 1 :=
        cylinder_subset_closedCylinder _ 1 (mem_cylinder_of_cfDigit_eq (Ioo_subset_Ico_self hx01)
          (fun j hj1 hj2 ↦ (by omega : j = 1) ▸ hF hdig_mem) (fun _ _ _ ↦ rfl))
      rw [closedCylinder_one] at hcyl
      have hlo : 1 / ((M : ℝ) + 1) ≤ x :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (Finset.le_sup (f := id) hdig_mem))).trans hcyl.1
      have hlog_abs : |Real.log x| ≤ Real.log ((M : ℝ) + 1) := by
        rw [abs_of_nonpos (Real.log_nonpos hx01.1.le hx01.2.le)]
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / ((M : ℝ) + 1)) hlo
        rw [one_div, Real.log_inv] at h1; linarith
      have h1 : 2 * s * Real.log x ≤ 2 * |s| * Real.log ((M : ℝ) + 1) :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left hlog_abs (by positivity)
      have h2 : -((2 * s - 1) * Real.log B) ≤ |(2 * s - 1) * Real.log B| := neg_le_abs _
      rw [cfPotential_apply]; dsimp [K]; linarith
    exact ((gaussSubsystemPressure_mono_potential hF hle_K).trans_eq
      (gaussSubsystemPressure_const_finset hF hne K)).trans_lt (EReal.coe_lt_top _)

/-- Real-valued splitting law for finite nonempty `F ⊆ Ici 1`. -/
theorem toReal_gaussSubsystemPressure_cfPotential_finset_eq {F : Finset ℕ}
    (hF : (F : Set ℕ) ⊆ Ici 1) (hne : F.Nonempty) (B s : ℝ) :
    (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal =
      (gaussSubsystemPressure (F : Set ℕ) (cfPotential 1 s)).toReal -
        (2 * s - 1) * Real.log B := by
  have hne_top := (gaussSubsystemPressure_cfPotential_finset_lt_top hF 1 s).ne
  have hne_bot := gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hne) (cfPotential 1 s)
  rw [gaussSubsystemPressure_cfPotential_eq_add hF (Finset.coe_nonempty.mpr hne) B s,
    EReal.toReal_add hne_top hne_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  ring

/-- At `B = 1` and `s = 1`, the full-alphabet pressure vanishes:
`gaussSubsystemPressure (Ici 1) (cfPotential 1 1) = 0`. -/
theorem gaussSubsystemPressure_Ici_one_cfPotential_one_one :
    gaussSubsystemPressure (Ici 1) (cfPotential 1 1) = 0 := by
  rw [gaussSubsystemPressure_cfPotential_eq_gaussGeomPotential Subset.rfl 1 1]
  simp only [Real.log_one, mul_zero]
  have hbounds (n : ℕ) :
      (1 : ℝ≥0∞) ≤ gaussContinuantSum (Ici 1) 1 0 n ∧
        gaussContinuantSum (Ici 1) 1 0 n ≤ 2 := by
    have hvol := tsum_volume_cylinder_Ici_one n
    have hterm (w : {u : Fin n → ℕ // ∀ i, u i ∈ Ici 1}) :
        volume (cylinder (gaussWordSeq w.1) n) ≤
          ENNReal.ofReal (Real.exp ((n : ℝ) * 0) *
            (((cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-(1 : ℝ)))) ∧
        ENNReal.ofReal (Real.exp ((n : ℝ) * 0) *
            (((cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-(1 : ℝ)))) ≤
          2 * volume (cylinder (gaussWordSeq w.1) n) := by
      have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ gaussWordSeq w.1 j :=
        fun j _ _ ↦ one_le_gaussWordSeq (fun k ↦ w.2 k) j
      set q : ℝ := (cfDenSeq (gaussWordSeq w.1) n : ℝ)
      set q' : ℝ := (cfDenPrev (gaussWordSeq w.1) n : ℝ)
      have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
      have hqp : 0 ≤ q' := Nat.cast_nonneg _
      have hqle : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
      rw [volume_cylinder ha, mul_zero, Real.exp_zero, one_mul, Real.rpow_neg_one, ← one_div]
      refine ⟨ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (sq_pos_of_pos hq) (by nlinarith)),
        ?_⟩
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hq) (by positivity)]; nlinarith
    rw [gaussContinuantSum_def]
    exact ⟨hvol ▸ tsum_le_tsum fun w ↦ (hterm w).1,
      (tsum_le_tsum fun w ↦ (hterm w).2).trans_eq (by rw [ENNReal.tsum_mul_left, hvol, mul_one])⟩
  have hseq_ev : ∀ᶠ (n : ℕ) in atTop,
      (0 : EReal) ≤ gaussPressureRatio (gaussContinuantSum (Ici 1) 1 0 n) n ∧
      gaussPressureRatio (gaussContinuantSum (Ici 1) 1 0 n) n ≤
        ((Real.log 2 / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have htop : gaussContinuantSum (Ici 1) 1 0 n ≠ ⊤ :=
      ((hbounds n).2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
    have hpos : gaussContinuantSum (Ici 1) 1 0 n ≠ 0 :=
      (zero_lt_one.trans_le (hbounds n).1).ne'
    have htr1 := ENNReal.toReal_mono htop (hbounds n).1
    have htr2 := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hbounds n).2
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at htr1 htr2
    rw [gaussPressureRatio_def]
    simp only [htop, hpos, ↓reduceIte, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact ⟨div_nonneg (Real.log_nonneg htr1) (Nat.cast_nonneg n),
      div_le_div_of_nonneg_right (Real.log_le_log (ENNReal.toReal_pos hpos htop) htr2)
        (Nat.cast_nonneg n)⟩
  have hlim : Tendsto (fun n : ℕ ↦ ((Real.log 2 / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    rw [← EReal.coe_zero]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have htend := tendsto_gaussContinuantSum (A := Ici 1) Subset.rfl nonempty_Ici zero_le_one 0
  exact le_antisymm
    (le_of_tendsto_of_tendsto htend hlim (hseq_ev.mono fun _ h ↦ h.2))
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (hseq_ev.mono fun _ h ↦ h.1))

/-! ### Slope Bound, Convexity, Continuity, and Pole at `1 / 2` -/

private lemma tendsto_real_of_coe_ereal {u : ℕ → ℝ} {L : ℝ}
    (ht : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 (L : EReal))) :
    Tendsto u atTop (𝓝 L) := by
  rw [tendsto_order]
  exact ⟨fun _ ha ↦ (ht.eventually (eventually_gt_nhds (EReal.coe_lt_coe_iff.mpr ha))).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h,
    fun _ hb ↦ (ht.eventually (eventually_lt_nhds (EReal.coe_lt_coe_iff.mpr hb))).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h⟩

private lemma eventually_gaussPointwisePartitionSum_ne_top {A : Set ℕ} (hA : A ⊆ Ici 1)
    {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0))
    (hfin : gaussSubsystemPressure A ψ < ⊤) {x₀ : ℝ} (hx₀ : x₀ ∈ gaussSubshift A) :
    ∀ᶠ n : ℕ in atTop, gaussPointwisePartitionSum A ψ n x₀ ≠ ⊤ := by
  have ht := tendsto_gaussPointwisePartitionSum hA hvar1 hvar0 hx₀
  exact (ht.eventually (eventually_lt_nhds hfin)).mono fun n hn htop ↦ by
    rw [htop, gaussPressureRatio_top] at hn; exact lt_irrefl ⊤ hn

private lemma tendsto_log_gaussPointwisePartitionSum_div {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0))
    (hfin : gaussSubsystemPressure A ψ < ⊤) {x₀ : ℝ} (hx₀ : x₀ ∈ gaussSubshift A) :
    Tendsto (fun n : ℕ ↦ Real.log (gaussPointwisePartitionSum A ψ n x₀).toReal / (n : ℝ))
      atTop (𝓝 (gaussSubsystemPressure A ψ).toReal) := by
  have ht := tendsto_gaussPointwisePartitionSum hA hvar1 hvar0 hx₀
  rw [← EReal.coe_toReal hfin.ne (gaussSubsystemPressure_ne_bot hA hne ψ)] at ht
  refine tendsto_real_of_coe_ereal (ht.congr' ?_)
  filter_upwards [eventually_gaussPointwisePartitionSum_ne_top hA hvar1 hvar0 hfin hx₀] with n htop
  have hpos : gaussPointwisePartitionSum A ψ n x₀ ≠ 0 :=
    (gaussPointwisePartitionSum_pos hne ψ n x₀).ne'
  simp [gaussPressureRatio_def, hpos, htop]

private lemma gaussSubsystemPressure_cfPotential_one_slope_le {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (h1 : gaussSubsystemPressure A (cfPotential 1 s₁) < ⊤) :
    (gaussSubsystemPressure A (cfPotential 1 s₂)).toReal ≤
      (gaussSubsystemPressure A (cfPotential 1 s₁)).toReal - (s₂ - s₁) * Real.log 2 := by
  have hfin₂ : gaussSubsystemPressure A (cfPotential 1 s₂) < ⊤ :=
    (antitone_gaussSubsystemPressure_cfPotential hA le_rfl hs).trans_lt h1
  obtain ⟨x₀, hx₀⟩ := gaussSubshift_nonempty hA hne
  have hx₀_full := mem_gaussFullSubshift_of_mem_gaussSubshift hA hx₀
  have hx₀_mem := gaussFullSubshift_subset_Ioo hx₀_full
  have ht₁ := tendsto_log_gaussPointwisePartitionSum_div hA hne
    (gaussCylinderVar_cfPotential_one_lt_top 1 s₁)
    (tendsto_gaussCylinderVar_cfPotential 1 s₁) h1 hx₀
  have ht₂ := tendsto_log_gaussPointwisePartitionSum_div hA hne
    (gaussCylinderVar_cfPotential_one_lt_top 1 s₂)
    (tendsto_gaussCylinderVar_cfPotential 1 s₂) hfin₂ hx₀
  have hstep : ∀ᶠ (n : ℕ) in atTop,
      Real.log (gaussPointwisePartitionSum A (cfPotential 1 s₂) n x₀).toReal / (n : ℝ) ≤
        Real.log (gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀).toReal / (n : ℝ) -
          ((n : ℝ) - 2) / (n : ℝ) * (s₂ - s₁) * Real.log 2 := by
    filter_upwards [eventually_ge_atTop 2,
      eventually_gaussPointwisePartitionSum_ne_top hA
        (gaussCylinderVar_cfPotential_one_lt_top 1 s₁)
        (tendsto_gaussCylinderVar_cfPotential 1 s₁) h1 hx₀,
      eventually_gaussPointwisePartitionSum_ne_top hA
        (gaussCylinderVar_cfPotential_one_lt_top 1 s₂)
        (tendsto_gaussCylinderVar_cfPotential 1 s₂) hfin₂ hx₀] with n hn hZ₁_top hZ₂_top
    have hn1 : 1 ≤ n := by omega
    have hZ₁_pos : gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀ ≠ 0 :=
      (gaussPointwisePartitionSum_pos hne _ n x₀).ne'
    have hZ₂_pos : gaussPointwisePartitionSum A (cfPotential 1 s₂) n x₀ ≠ 0 :=
      (gaussPointwisePartitionSum_pos hne _ n x₀).ne'
    let D : {u : Fin n → ℕ // ∀ i, u i ∈ A} → ℝ := fun w ↦
      (cfDenSeq (wordSeq w.1) n : ℝ) + x₀ * (cfDenPrev (wordSeq w.1) n : ℝ)
    have hsum_le : gaussPointwisePartitionSum A (cfPotential 1 s₂) n x₀ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) - 2) * (s₂ - s₁))) *
          gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀ := by
      rw [gaussPointwisePartitionSum_cfPotential_eq hA one_pos s₂ n hx₀_full,
        gaussPointwisePartitionSum_cfPotential_eq hA one_pos s₁ n hx₀_full,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      rw [Real.one_rpow, mul_one, Real.one_rpow, mul_one,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ wordSeq w.1 j :=
        fun j _ _ ↦ one_le_wordSeq (fun k ↦ hA (w.2 k)) j
      have hq2 : (2 : ℝ) ^ ((n - 1) / 2) ≤ cfDenSeq (wordSeq w.1) n := by
        exact_mod_cast two_pow_div_two_le_cfDenSeq ha
      have hn_sub : (n : ℝ) - 2 ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) := by
        simpa [Nat.cast_sub hn] using
          (Nat.cast_le (α := ℝ)).mpr (by omega : n - 2 ≤ 2 * ((n - 1) / 2))
      have hD_ge : (2 : ℝ) ^ (((n : ℝ) - 2) / 2) ≤ D w := by
        have h1 : (2 : ℝ) ^ (((n : ℝ) - 2) / 2) ≤ (2 : ℝ) ^ (((n - 1) / 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_natCast] at h1
        exact h1.trans
          (hq2.trans (le_add_of_nonneg_right (mul_nonneg hx₀_mem.1.le (Nat.cast_nonneg _))))
      have hD_pos : 0 < D w := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hD_ge
      calc
        D w ^ (-2 * s₂) = D w ^ (-2 * (s₂ - s₁)) * D w ^ (-2 * s₁) := by
          rw [← Real.rpow_add hD_pos]; congr 1; ring
        _ ≤ ((2 : ℝ) ^ (((n : ℝ) - 2) / 2)) ^ (-2 * (s₂ - s₁)) * D w ^ (-2 * s₁) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hD_ge (by linarith))
            (Real.rpow_nonneg hD_pos.le _)
        _ = (2 : ℝ) ^ (-((n : ℝ) - 2) * (s₂ - s₁)) * D w ^ (-2 * s₁) := by
          rw [← Real.rpow_mul two_pos.le]; congr 2; ring
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ₁_top) hsum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg two_pos.le _)] at htr
    have hZ₁_rpos := ENNReal.toReal_pos hZ₁_pos hZ₁_top
    have hlog := Real.log_le_log (ENNReal.toReal_pos hZ₂_pos hZ₂_top) htr
    rw [Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' hZ₁_rpos.ne',
      Real.log_rpow two_pos] at hlog
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [div_le_iff₀ hnpos]
    have hcalc : (Real.log (gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀).toReal /
        (n : ℝ) - ((n : ℝ) - 2) / (n : ℝ) * (s₂ - s₁) * Real.log 2) * (n : ℝ) =
        -((n : ℝ) - 2) * (s₂ - s₁) * Real.log 2 +
          Real.log (gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀).toReal := by
      field_simp [hnpos.ne']; ring
    linarith
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) - 2) / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ (1 : ℝ) - 2 / (n : ℝ) :=
      eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
    refine Tendsto.congr' heq.symm ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa using le_of_tendsto_of_tendsto ht₂
    (ht₁.sub ((hdiv.mul_const (s₂ - s₁)).mul_const (Real.log 2))) hstep

/-- Explicit `Real.log 2` strict-decrease slope bound for
`(gaussSubsystemPressure A (cfPotential B s)).toReal` whenever `1 ≤ B` and
`gaussSubsystemPressure A (cfPotential 1 s₁) < ⊤`. -/
theorem toReal_gaussSubsystemPressure_cfPotential_slope_le {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B : ℝ} (hB : 1 ≤ B) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (h1 : gaussSubsystemPressure A (cfPotential 1 s₁) < ⊤) :
    (gaussSubsystemPressure A (cfPotential B s₂)).toReal ≤
      (gaussSubsystemPressure A (cfPotential B s₁)).toReal - (s₂ - s₁) * Real.log 2 := by
  have h1' := (antitone_gaussSubsystemPressure_cfPotential hA le_rfl hs).trans_lt h1
  have hbot₁ := gaussSubsystemPressure_ne_bot hA hne (cfPotential 1 s₁)
  have hbot₂ := gaussSubsystemPressure_ne_bot hA hne (cfPotential 1 s₂)
  rw [gaussSubsystemPressure_cfPotential_eq_add hA hne B s₁,
    gaussSubsystemPressure_cfPotential_eq_add hA hne B s₂,
    EReal.toReal_add h1.ne hbot₁ (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add h1'.ne hbot₂ (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe, EReal.toReal_coe]
  have hslope := gaussSubsystemPressure_cfPotential_one_slope_le hA hne hs h1
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  nlinarith

/-- Strict decrease of `s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal` on
`(1 / 2, ∞)` for `1 ≤ B`. -/
theorem strictAntiOn_toReal_gaussSubsystemPressure_Ici_one {B : ℝ} (hB : 1 ≤ B) :
    StrictAntiOn (fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal)
      (Ioi (1 / 2)) := by
  intro s₁ hs₁ s₂ _ hlt
  have hslope := toReal_gaussSubsystemPressure_cfPotential_slope_le Subset.rfl nonempty_Ici hB
    hlt.le (gaussSubsystemPressure_cfPotential_lt_top_of_one_half_lt 1 hs₁)
  linarith [mul_pos (sub_pos.mpr hlt) (Real.log_pos one_lt_two)]

/-- Strict decrease of `s ↦ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal` on `ℝ`
for finite nonempty `F ⊆ Ici 1` and `1 ≤ B`. -/
theorem strictAnti_toReal_gaussSubsystemPressure_finset {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ Ici 1)
    (hne : F.Nonempty) {B : ℝ} (hB : 1 ≤ B) :
    StrictAnti (fun s ↦ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal) := by
  intro s₁ s₂ hlt
  have hslope := toReal_gaussSubsystemPressure_cfPotential_slope_le hF (Finset.coe_nonempty.mpr hne)
    hB hlt.le (gaussSubsystemPressure_cfPotential_finset_lt_top hF 1 s₁)
  linarith [mul_pos (sub_pos.mpr hlt) (Real.log_pos one_lt_two)]

private lemma young_mul_rpow_le {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1) :
    a ^ θ₁ * b ^ θ₂ ≤ θ₁ * a + θ₂ * b := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add,
    mul_comm (Real.log a) θ₁, mul_comm (Real.log b) θ₂]
  simpa [smul_eq_mul, Real.exp_log ha, Real.exp_log hb] using
    convexOn_exp.2 (mem_univ (Real.log a)) (mem_univ (Real.log b)) hθ₁ hθ₂ hθ

private lemma gaussSubsystemPressure_cfPotential_one_convex_ineq {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {s₁ s₂ θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    (h1 : gaussSubsystemPressure A (cfPotential 1 s₁) < ⊤)
    (h2 : gaussSubsystemPressure A (cfPotential 1 s₂) < ⊤) :
    (gaussSubsystemPressure A (cfPotential 1 (θ₁ * s₁ + θ₂ * s₂))).toReal ≤
      θ₁ * (gaussSubsystemPressure A (cfPotential 1 s₁)).toReal +
        θ₂ * (gaussSubsystemPressure A (cfPotential 1 s₂)).toReal := by
  set s : ℝ := θ₁ * s₁ + θ₂ * s₂
  have hs_ge_min : min s₁ s₂ ≤ s := by
    have h1' : θ₁ * min s₁ s₂ ≤ θ₁ * s₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) hθ₁
    have h2' : θ₂ * min s₁ s₂ ≤ θ₂ * s₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) hθ₂
    calc min s₁ s₂ = (θ₁ + θ₂) * min s₁ s₂ := by rw [hθ, one_mul]
    _ ≤ θ₁ * s₁ + θ₂ * s₂ := by linarith
  have hmin_fin : gaussSubsystemPressure A (cfPotential 1 (min s₁ s₂)) < ⊤ := by
    rcases le_total s₁ s₂ with h | h <;> simp only [h, min_eq_left, min_eq_right, h1, h2]
  have hs_fin : gaussSubsystemPressure A (cfPotential 1 s) < ⊤ :=
    (antitone_gaussSubsystemPressure_cfPotential hA le_rfl hs_ge_min).trans_lt hmin_fin
  obtain ⟨x₀, hx₀⟩ := gaussSubshift_nonempty hA hne
  have hx₀_full := mem_gaussFullSubshift_of_mem_gaussSubshift hA hx₀
  have hx₀_mem := gaussFullSubshift_subset_Ioo hx₀_full
  have hlim (t : ℝ) (ht : gaussSubsystemPressure A (cfPotential 1 t) < ⊤) :=
    tendsto_log_gaussPointwisePartitionSum_div hA hne
      (gaussCylinderVar_cfPotential_one_lt_top 1 t)
      (tendsto_gaussCylinderVar_cfPotential 1 t) ht hx₀
  have hstep : ∀ᶠ (n : ℕ) in atTop,
      Real.log (gaussPointwisePartitionSum A (cfPotential 1 s) n x₀).toReal / (n : ℝ) ≤
        θ₁ * (Real.log (gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀).toReal / (n : ℝ)) +
          θ₂ * (Real.log (gaussPointwisePartitionSum A (cfPotential 1 s₂) n x₀).toReal /
            (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_gaussPointwisePartitionSum_ne_top hA
        (gaussCylinderVar_cfPotential_one_lt_top 1 s₁)
        (tendsto_gaussCylinderVar_cfPotential 1 s₁) h1 hx₀,
      eventually_gaussPointwisePartitionSum_ne_top hA
        (gaussCylinderVar_cfPotential_one_lt_top 1 s₂)
        (tendsto_gaussCylinderVar_cfPotential 1 s₂) h2 hx₀,
      eventually_gaussPointwisePartitionSum_ne_top hA
        (gaussCylinderVar_cfPotential_one_lt_top 1 s)
        (tendsto_gaussCylinderVar_cfPotential 1 s) hs_fin hx₀] with
      n _ hZ₁_top hZ₂_top hZs_top
    have hZ₁_rpos := ENNReal.toReal_pos (gaussPointwisePartitionSum_pos hne _ n x₀).ne' hZ₁_top
    have hZ₂_rpos := ENNReal.toReal_pos (gaussPointwisePartitionSum_pos hne _ n x₀).ne' hZ₂_top
    have hZs_rpos := ENNReal.toReal_pos (gaussPointwisePartitionSum_pos hne _ n x₀).ne' hZs_top
    set Z₁ : ℝ := (gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀).toReal
    set Z₂ : ℝ := (gaussPointwisePartitionSum A (cfPotential 1 s₂) n x₀).toReal
    let D : {u : Fin n → ℕ // ∀ i, u i ∈ A} → ℝ := fun w ↦
      (cfDenSeq (wordSeq w.1) n : ℝ) + x₀ * (cfDenPrev (wordSeq w.1) n : ℝ)
    have hrw (t : ℝ) : gaussPointwisePartitionSum A (cfPotential 1 t) n x₀ =
        ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A}, ENNReal.ofReal (D w ^ (-2 * t)) := by
      rw [gaussPointwisePartitionSum_cfPotential_eq hA one_pos t n hx₀_full]
      exact tsum_congr fun w ↦ by simp [D, Real.one_rpow]
    let P : ℝ := Z₁ ^ θ₁ * Z₂ ^ θ₂
    let C₁ : ℝ≥0∞ := ENNReal.ofReal (θ₁ * Z₁⁻¹ * P)
    let C₂ : ℝ≥0∞ := ENNReal.ofReal (θ₂ * Z₂⁻¹ * P)
    have hterm (w : {u : Fin n → ℕ // ∀ i, u i ∈ A}) :
        ENNReal.ofReal (D w ^ (-2 * s)) ≤
          C₁ * ENNReal.ofReal (D w ^ (-2 * s₁)) + C₂ * ENNReal.ofReal (D w ^ (-2 * s₂)) := by
      have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ wordSeq w.1 j :=
        fun j _ _ ↦ one_le_wordSeq (fun k ↦ hA (w.2 k)) j
      have hq : 0 < (cfDenSeq (wordSeq w.1) n : ℝ) := Nat.cast_pos.mpr (cfDenSeq_pos ha)
      have hD_pos : 0 < D w :=
        add_pos_of_pos_of_nonneg hq (mul_nonneg hx₀_mem.1.le (Nat.cast_nonneg _))
      have hpow : D w ^ (-2 * s) = (D w ^ (-2 * s₁)) ^ θ₁ * (D w ^ (-2 * s₂)) ^ θ₂ := by
        rw [← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]
        congr 1; dsimp [s]; ring
      have hmul : (D w ^ (-2 * s₁) / Z₁) ^ θ₁ * (D w ^ (-2 * s₂) / Z₂) ^ θ₂ * P =
          D w ^ (-2 * s) := by
        rw [Real.div_rpow (Real.rpow_nonneg hD_pos.le _) hZ₁_rpos.le,
          Real.div_rpow (Real.rpow_nonneg hD_pos.le _) hZ₂_rpos.le]
        dsimp [P]; rw [hpow]
        field_simp [(Real.rpow_pos_of_pos hZ₁_rpos _).ne', (Real.rpow_pos_of_pos hZ₂_rpos _).ne']
      have hy := mul_le_mul_of_nonneg_right
        (young_mul_rpow_le (div_pos (Real.rpow_pos_of_pos hD_pos (-2 * s₁)) hZ₁_rpos)
          (div_pos (Real.rpow_pos_of_pos hD_pos (-2 * s₂)) hZ₂_rpos) hθ₁ hθ₂ hθ)
        (show 0 ≤ P by positivity)
      rw [hmul] at hy
      calc
        ENNReal.ofReal (D w ^ (-2 * s))
            ≤ ENNReal.ofReal (θ₁ * Z₁⁻¹ * P * D w ^ (-2 * s₁) +
                θ₂ * Z₂⁻¹ * P * D w ^ (-2 * s₂)) :=
              ENNReal.ofReal_le_ofReal (hy.trans_eq (by ring))
        _ = C₁ * ENNReal.ofReal (D w ^ (-2 * s₁)) + C₂ * ENNReal.ofReal (D w ^ (-2 * s₂)) := by
              dsimp [C₁, C₂]; rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hsum_le : gaussPointwisePartitionSum A (cfPotential 1 s) n x₀ ≤ ENNReal.ofReal P := by
      calc
        gaussPointwisePartitionSum A (cfPotential 1 s) n x₀
            ≤ ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A}, (C₁ * ENNReal.ofReal (D w ^ (-2 * s₁)) +
                C₂ * ENNReal.ofReal (D w ^ (-2 * s₂))) := by
              rw [hrw s]; exact tsum_le_tsum hterm
        _ = C₁ * gaussPointwisePartitionSum A (cfPotential 1 s₁) n x₀ +
              C₂ * gaussPointwisePartitionSum A (cfPotential 1 s₂) n x₀ := by
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hrw s₁, hrw s₂]
        _ = ENNReal.ofReal (θ₁ * Z₁⁻¹ * P * Z₁) + ENNReal.ofReal (θ₂ * Z₂⁻¹ * P * Z₂) := by
            rw [← ENNReal.ofReal_toReal hZ₁_top, ← ENNReal.ofReal_toReal hZ₂_top,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal P := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            have h1eq : θ₁ * Z₁⁻¹ * P * Z₁ = θ₁ * P := by field_simp [hZ₁_rpos.ne']
            have h2eq : θ₂ * Z₂⁻¹ * P * Z₂ = θ₂ * P := by field_simp [hZ₂_rpos.ne']
            rw [h1eq, h2eq, ← add_mul, hθ, one_mul]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
    rw [ENNReal.toReal_ofReal (by dsimp [P]; positivity)] at htr
    have hlog := Real.log_le_log hZs_rpos htr
    dsimp [P] at hlog
    rw [Real.log_mul (Real.rpow_pos_of_pos hZ₁_rpos _).ne' (Real.rpow_pos_of_pos hZ₂_rpos _).ne',
      Real.log_rpow hZ₁_rpos, Real.log_rpow hZ₂_rpos] at hlog
    simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  exact le_of_tendsto_of_tendsto (hlim s hs_fin)
    (((hlim s₁ h1).const_mul θ₁).add ((hlim s₂ h2).const_mul θ₂)) hstep

private lemma convexOn_toReal_gaussSubsystemPressure_of {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {S : Set ℝ} (hS : Convex ℝ S)
    (hfin : ∀ s ∈ S, gaussSubsystemPressure A (cfPotential 1 s) < ⊤) (B : ℝ) :
    ConvexOn ℝ S (fun s ↦ (gaussSubsystemPressure A (cfPotential B s)).toReal) := by
  refine ⟨hS, fun s₁ hs₁ s₂ hs₂ θ₁ θ₂ hθ₁ hθ₂ hθ ↦ ?_⟩
  dsimp only; simp only [smul_eq_mul]
  have hs_mem : θ₁ * s₁ + θ₂ * s₂ ∈ S := hS hs₁ hs₂ hθ₁ hθ₂ hθ
  have hreal (t : ℝ) (ht : t ∈ S) : (gaussSubsystemPressure A (cfPotential B t)).toReal =
      (gaussSubsystemPressure A (cfPotential 1 t)).toReal - (2 * t - 1) * Real.log B := by
    have h1 := hfin t ht
    have hbot := gaussSubsystemPressure_ne_bot hA hne (cfPotential 1 t)
    rw [gaussSubsystemPressure_cfPotential_eq_add hA hne B t,
      EReal.toReal_add h1.ne hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
    ring
  rw [hreal _ hs_mem, hreal _ hs₁, hreal _ hs₂]
  have hconv := gaussSubsystemPressure_cfPotential_one_convex_ineq hA hne hθ₁ hθ₂ hθ
    (hfin s₁ hs₁) (hfin s₂ hs₂)
  have hlin : -(2 * (θ₁ * s₁ + θ₂ * s₂) - 1) * Real.log B =
      θ₁ * (-(2 * s₁ - 1) * Real.log B) + θ₂ * (-(2 * s₂ - 1) * Real.log B) := by
    calc -(2 * (θ₁ * s₁ + θ₂ * s₂) - 1) * Real.log B
        = -(2 * (θ₁ * s₁ + θ₂ * s₂) - (θ₁ + θ₂)) * Real.log B := by rw [hθ]
    _ = θ₁ * (-(2 * s₁ - 1) * Real.log B) + θ₂ * (-(2 * s₂ - 1) * Real.log B) := by ring
  linarith

/-- Convexity of `s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal` on
`(1 / 2, ∞)`. -/
theorem convexOn_toReal_gaussSubsystemPressure_Ici_one (B : ℝ) :
    ConvexOn ℝ (Ioi (1 / 2))
      (fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal) :=
  convexOn_toReal_gaussSubsystemPressure_of Subset.rfl nonempty_Ici (convex_Ioi _)
    (fun _ hs ↦ gaussSubsystemPressure_cfPotential_lt_top_of_one_half_lt 1 hs) B

/-- Convexity of `s ↦ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal` on `ℝ`
for finite nonempty `F ⊆ Ici 1`. -/
theorem convexOn_toReal_gaussSubsystemPressure_finset {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ Ici 1)
    (hne : F.Nonempty) (B : ℝ) :
    ConvexOn ℝ univ (fun s ↦ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal) :=
  convexOn_toReal_gaussSubsystemPressure_of hF (Finset.coe_nonempty.mpr hne) convex_univ
    (fun s _ ↦ gaussSubsystemPressure_cfPotential_finset_lt_top hF 1 s) B

/-- Continuity of `s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal` on
`(1 / 2, ∞)`. -/
theorem continuousOn_toReal_gaussSubsystemPressure_Ici_one (B : ℝ) :
    ContinuousOn (fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal)
      (Ioi (1 / 2)) :=
  (convexOn_toReal_gaussSubsystemPressure_Ici_one B).continuousOn isOpen_Ioi

/-- Continuity of `s ↦ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal` on `ℝ`
for finite nonempty `F ⊆ Ici 1`. -/
theorem continuous_toReal_gaussSubsystemPressure_finset {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ Ici 1)
    (hne : F.Nonempty) (B : ℝ) :
    Continuous (fun s ↦ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B s)).toReal) :=
  continuousOn_univ.mp
    ((convexOn_toReal_gaussSubsystemPressure_finset hF hne B).continuousOn isOpen_univ)

/-- Pole at `1 / 2`: `(gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal → +∞` as
`s → (1 / 2)⁺`. -/
theorem tendsto_toReal_gaussSubsystemPressure_Ici_one_nhdsWithin (B : ℝ) :
    Tendsto (fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal)
      (𝓝[>] (1 / 2)) atTop := by
  have h1 : Tendsto (fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal)
      (𝓝[>] (1 / 2)) atTop := by
    rw [tendsto_atTop]
    intro K
    have htend_M := tendsto_gaussSubsystemPressure_Icc
      (gaussCylinderVar_cfPotential_one_lt_top 1 (1 / 2))
      (tendsto_gaussCylinderVar_cfPotential 1 (1 / 2))
    rw [gaussSubsystemPressure_cfPotential_eq_top_of_le_one_half 1 le_rfl] at htend_M
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (htend_M.eventually (eventually_gt_nhds (EReal.coe_lt_top (K + 1))))
    let F : Finset ℕ := Finset.Icc 1 (max M₀ 1)
    have hF : (F : Set ℕ) ⊆ Ici 1 := by rw [Finset.coe_Icc]; exact Icc_subset_Ici_self
    have hFne : F.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
    have hK_lt : ((K + 1 : ℝ) : EReal) <
        gaussSubsystemPressure (F : Set ℕ) (cfPotential 1 (1 / 2)) := by
      rw [Finset.coe_Icc]; exact hM₀ (max M₀ 1) (le_max_left _ _)
    have hK_real : K < (gaussSubsystemPressure (F : Set ℕ) (cfPotential 1 (1 / 2))).toReal := by
      rw [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_finset_lt_top hF 1 (1 / 2)).ne
        (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hFne) _),
        EReal.coe_lt_coe_iff] at hK_lt
      linarith
    have hev := (continuous_toReal_gaussSubsystemPressure_finset hF hFne 1).continuousAt.eventually
      (eventually_gt_nhds hK_real)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs_gt hs_mem
    have hmono_real : (gaussSubsystemPressure (F : Set ℕ) (cfPotential 1 s)).toReal ≤
        (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal :=
      EReal.toReal_le_toReal (gaussSubsystemPressure_mono hF _)
        (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hFne) _)
        (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt 1 hs_mem)
    exact hs_gt.le.trans hmono_real
  have hshift : Tendsto (fun s : ℝ ↦ -(2 * s - 1) * Real.log B) (𝓝[>] (1 / 2)) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ -(2 * s - 1) * Real.log B) := by fun_prop
    exact ((hc.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 (by ring : -(2 * (1 / 2 : ℝ) - 1) * Real.log B = 0))
  have heq : (fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal) =ᶠ[𝓝[>] (1 / 2)]
      fun s ↦ (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal +
        (-(2 * s - 1) * Real.log B) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [toReal_gaussSubsystemPressure_cfPotential_eq B hs]; ring
  exact (Filter.Tendsto.atTop_add h1 hshift).congr' heq.symm

/-! ### Critical Dimension Bounds, Level-`n` Approximations, and Convergence Thresholds -/

private lemma gaussSubsystemPressure_Ici_one_one_le_zero {B : ℝ} (hB : 1 ≤ B) :
    gaussSubsystemPressure (Ici 1) (cfPotential B 1) ≤ 0 := by
  rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B 1,
    gaussSubsystemPressure_Ici_one_cfPotential_one_one, zero_add, ← EReal.coe_zero,
    EReal.coe_le_coe_iff]
  linarith [Real.log_nonneg hB]

private lemma one_mem_critDim_set {A : Set ℕ} (hA : A ⊆ Ici 1) {B : ℝ} (hB : 1 ≤ B) :
    (1 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (cfPotential B s) ≤ 0} :=
  ⟨zero_le_one,
    (gaussSubsystemPressure_mono hA _).trans (gaussSubsystemPressure_Ici_one_one_le_zero hB)⟩

private lemma critDim_le {A : Set ℕ} {B s : ℝ} (hs0 : 0 ≤ s)
    (hp : gaussSubsystemPressure A (cfPotential B s) ≤ 0) : critDim A B ≤ s := by
  rw [critDim_def]; exact csInf_le (critDim_bddBelow A B) ⟨hs0, hp⟩

private lemma le_critDim {A : Set ℕ} {B a : ℝ}
    (hne : ∃ s ≥ 0, gaussSubsystemPressure A (cfPotential B s) ≤ 0)
    (hle : ∀ s ≥ 0, gaussSubsystemPressure A (cfPotential B s) ≤ 0 → a ≤ s) : a ≤ critDim A B := by
  rw [critDim_def]; exact le_csInf hne fun s hs ↦ hle s hs.1 hs.2

private lemma levelCritDim_le {d t : ℕ} {A : Set ℕ} {B s : ℝ} {n : ℕ} (hs0 : 0 ≤ s)
    (hp : levelCritSum d t A B s n ≤ 1) : levelCritDim d t A B n ≤ s := by
  rw [levelCritDim_def]; exact csInf_le (levelCritDim_bddBelow d t A B n) ⟨hs0, hp⟩

private lemma le_levelCritDim {d t : ℕ} {A : Set ℕ} {B a : ℝ} {n : ℕ}
    (hne : ∃ s ≥ 0, levelCritSum d t A B s n ≤ 1)
    (hle : ∀ s ≥ 0, levelCritSum d t A B s n ≤ 1 → a ≤ s) : a ≤ levelCritDim d t A B n := by
  rw [levelCritDim_def]; exact le_csInf hne fun s hs ↦ hle s hs.1 hs.2

private lemma ereal_pos_of_toReal {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) (hx : 0 < x.toReal) :
    0 < x := by rw [← EReal.coe_toReal ht hb, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hx
private lemma ereal_lt_zero_of_toReal {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) (hx : x.toReal < 0) :
    x < 0 := by rw [← EReal.coe_toReal ht hb, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hx
private lemma ereal_toReal_pos {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) (hx : 0 < x) :
    0 < x.toReal := by
  rwa [← EReal.coe_toReal ht hb, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hx
private lemma ereal_toReal_neg {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) (hx : x < 0) :
    x.toReal < 0 := by
  rwa [← EReal.coe_toReal ht hb, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hx

private lemma continuous_sInf_zero_of_lt {S : Set ℝ} (hbdd : BddBelow S) (hne : S.Nonempty)
    {a : ℝ} {f : ℝ → ℝ} (hcont : ContinuousAt f (sInf S)) (hle : ∀ s ∈ S, f s ≤ 0)
    (hmem : ∀ s, a < s → s < sInf S → f s ≤ 0 → s ∈ S)
    (hbound : a < sInf S ∨ 0 ≤ f (sInf S)) : f (sInf S) = 0 := by
  set x₀ : ℝ := sInf S
  have hle0 : f x₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (eventually_gt_nhds hpos))
    have hex : ∃ s ∈ S, s < x₀ + δ := by
      by_contra hno; push Not at hno; linarith [le_csInf hne fun s hs ↦ hno s hs]
    obtain ⟨s, hs, hs_lt⟩ := hex
    have hs_dist : dist s x₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hs))]; linarith
    have hfs : 0 < f s := hδ (Metric.mem_ball.mpr hs_dist)
    linarith [hle s hs]
  have hge0 : 0 ≤ f x₀ := by
    rcases hbound with ha | h0
    · by_contra hneg; push Not at hneg
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.mem_nhds_iff.mp (hcont.eventually (eventually_lt_nhds hneg))
      let s : ℝ := x₀ - min (δ / 2) ((x₀ - a) / 2)
      have hmin_pos : 0 < min (δ / 2) ((x₀ - a) / 2) := lt_min (half_pos hδ_pos) (by linarith)
      have hs_dist : dist s x₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (by dsimp [s]; linarith))]
        dsimp [s]; linarith [min_le_left (δ / 2) ((x₀ - a) / 2)]
      have hfr : f s < 0 := hδ (Metric.mem_ball.mpr hs_dist)
      have := csInf_le hbdd (hmem s (by dsimp [s]; linarith [min_le_right (δ / 2) ((x₀ - a) / 2)])
        (by dsimp [s]; linarith) hfr.le)
      linarith
    · exact h0
  exact le_antisymm hle0 hge0

/-- For `B = 1`, the full-alphabet critical dimension equals `1`: `critDim (Ici 1) 1 = 1`. -/
theorem critDim_Ici_one_one : critDim (Ici 1) 1 = 1 := by
  refine le_antisymm (critDim_le zero_le_one gaussSubsystemPressure_Ici_one_cfPotential_one_one.le)
    (le_critDim ⟨1, zero_le_one, gaussSubsystemPressure_Ici_one_cfPotential_one_one.le⟩
      fun s _ hp ↦ ?_)
  by_contra hlt; push Not at hlt
  rcases le_or_gt s (1 / 2) with hs_le | hs_gt
  · rw [gaussSubsystemPressure_cfPotential_eq_top_of_le_one_half 1 hs_le] at hp
    exact (lt_irrefl (⊤ : EReal)) (hp.trans_lt (EReal.coe_lt_top 0))
  · have hstrict := strictAntiOn_toReal_gaussSubsystemPressure_Ici_one le_rfl hs_gt
      (by norm_num : (1 : ℝ) ∈ Ioi (1 / 2)) hlt
    dsimp only at hstrict
    rw [gaussSubsystemPressure_Ici_one_cfPotential_one_one, EReal.toReal_zero] at hstrict
    linarith [EReal.toReal_nonpos hp]

/-- Upper bound `critDim A B ≤ 1` for all `A ⊆ Ici 1` and `1 ≤ B`. -/
theorem critDim_le_one {A : Set ℕ} (hA : A ⊆ Ici 1) {B : ℝ} (hB : 1 ≤ B) :
    critDim A B ≤ 1 :=
  critDim_le zero_le_one
    ((gaussSubsystemPressure_mono hA _).trans (gaussSubsystemPressure_Ici_one_one_le_zero hB))

/-- Strict lower bound `1 / 2 < critDim (Ici 1) B` for all `1 ≤ B`. -/
theorem one_half_lt_critDim {B : ℝ} (hB : 1 ≤ B) : 1 / 2 < critDim (Ici 1) B := by
  have hev := (tendsto_toReal_gaussSubsystemPressure_Ici_one_nhdsWithin B).eventually
    (eventually_gt_atTop (0 : ℝ))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let s₁ : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hs₁_gt : 1 / 2 < s₁ := by
    dsimp [s₁]; linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hs₁_dist : dist s₁ (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
    dsimp [s₁]; linarith [min_le_left (δ / 2) (1 / 4)]
  have hs₁_pos : 0 < gaussSubsystemPressure (Ici 1) (cfPotential B s₁) :=
    ereal_pos_of_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs₁_gt)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _)
      (hδ ⟨Metric.mem_ball.mpr hs₁_dist, hs₁_gt⟩)
  refine lt_of_lt_of_le hs₁_gt (le_critDim
    ⟨1, zero_le_one, gaussSubsystemPressure_Ici_one_one_le_zero hB⟩ fun s _ hp ↦ ?_)
  by_contra hlt; push Not at hlt
  exact not_le_of_gt
    (hs₁_pos.trans_le (antitone_gaussSubsystemPressure_cfPotential Subset.rfl hB hlt.le)) hp

/-- Non-strict lower bound `1 / 2 ≤ critDim (Ici 1) B` for all `1 ≤ B`. -/
theorem one_half_le_critDim {B : ℝ} (hB : 1 ≤ B) : 1 / 2 ≤ critDim (Ici 1) B :=
  (one_half_lt_critDim hB).le

/-- Pressure zero characterization at `critDim (Ici 1) B` for `1 ≤ B`. -/
theorem gaussSubsystemPressure_critDim_Ici_one_eq_zero {B : ℝ} (hB : 1 ≤ B) :
    gaussSubsystemPressure (Ici 1) (cfPotential B (critDim (Ici 1) B)) = 0 := by
  have hs₀_gt : 1 / 2 < critDim (Ici 1) B := one_half_lt_critDim hB
  rw [critDim_def] at hs₀_gt ⊢
  have hzero := continuous_sInf_zero_of_lt (critDim_bddBelow (Ici 1) B)
    ⟨1, one_mem_critDim_set Subset.rfl hB⟩
    ((continuousOn_toReal_gaussSubsystemPressure_Ici_one B).continuousAt
      (isOpen_Ioi.mem_nhds hs₀_gt))
    (fun s hs ↦ EReal.toReal_nonpos hs.2)
    (fun s hs_gt _ hf ↦ ⟨by linarith, by
      rw [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs_gt)
        (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _), ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact hf⟩)
    (Or.inl hs₀_gt)
  rw [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs₀_gt)
    (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _), hzero, EReal.coe_zero]

/-- Strict positivity `0 < gaussSubsystemPressure (Ici 1) (cfPotential B s)` for
`s < critDim (Ici 1) B` when `1 ≤ B`. -/
theorem zero_lt_gaussSubsystemPressure_of_lt_critDim {B : ℝ} (hB : 1 ≤ B) {s : ℝ}
    (hs : s < critDim (Ici 1) B) : 0 < gaussSubsystemPressure (Ici 1) (cfPotential B s) := by
  rcases le_or_gt s (1 / 2) with hs_le | hs_gt
  · rw [gaussSubsystemPressure_cfPotential_eq_top_of_le_one_half B hs_le]; exact EReal.coe_lt_top 0
  · have hstrict := strictAntiOn_toReal_gaussSubsystemPressure_Ici_one hB hs_gt
      (one_half_lt_critDim hB) hs
    dsimp only at hstrict
    rw [gaussSubsystemPressure_critDim_Ici_one_eq_zero hB, EReal.toReal_zero] at hstrict
    exact ereal_pos_of_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs_gt)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _) hstrict

/-- Strict negativity `gaussSubsystemPressure (Ici 1) (cfPotential B s) < 0` for
`critDim (Ici 1) B < s` when `1 ≤ B`. -/
theorem gaussSubsystemPressure_lt_zero_of_critDim_lt {B : ℝ} (hB : 1 ≤ B) {s : ℝ}
    (hs : critDim (Ici 1) B < s) : gaussSubsystemPressure (Ici 1) (cfPotential B s) < 0 := by
  have hs_half : 1 / 2 < s := (one_half_lt_critDim hB).trans hs
  have hstrict := strictAntiOn_toReal_gaussSubsystemPressure_Ici_one hB
    (one_half_lt_critDim hB) hs_half hs
  dsimp only at hstrict
  rw [gaussSubsystemPressure_critDim_Ici_one_eq_zero hB, EReal.toReal_zero] at hstrict
  exact ereal_lt_zero_of_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs_half)
    (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _) hstrict

/-- Strict upper bound `critDim (Ici 1) B < 1` whenever `1 < B`. -/
theorem critDim_lt_one {B : ℝ} (hB : 1 < B) : critDim (Ici 1) B < 1 := by
  by_contra hge; push Not at hge
  have h0 : gaussSubsystemPressure (Ici 1) (cfPotential B 1) = 0 := by
    rw [← le_antisymm (critDim_le_one Subset.rfl hB.le) hge]
    exact gaussSubsystemPressure_critDim_Ici_one_eq_zero hB.le
  rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B 1,
    gaussSubsystemPressure_Ici_one_cfPotential_one_one, zero_add, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at h0
  linarith [Real.log_pos hB]

/-- For `M = 0`, `Icc 1 0 = ∅` and `critDim (Icc 1 0) B = 0`. -/
theorem critDim_Icc_zero (B : ℝ) : critDim (Icc 1 0) B = 0 := by
  have hemp : Icc (1 : ℕ) 0 = ∅ := by ext; simp
  exact le_antisymm
    (critDim_le le_rfl (by rw [hemp, gaussSubsystemPressure_empty]; exact bot_le))
    (critDim_nonneg _ _)

/-- Pressure zero characterization at `critDim (F : Set ℕ) B` for finite nonempty `F ⊆ Ici 1`
and `1 ≤ B`. -/
theorem gaussSubsystemPressure_critDim_finset_eq_zero {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ Ici 1)
    (hne : F.Nonempty) {B : ℝ} (hB : 1 ≤ B) :
    gaussSubsystemPressure (F : Set ℕ) (cfPotential B (critDim (F : Set ℕ) B)) = 0 := by
  have h0_ge : 0 ≤ (gaussSubsystemPressure (F : Set ℕ) (cfPotential B 0)).toReal := by
    have hfun : cfPotential B 0 = fun _ ↦ Real.log B := by ext x; simp [cfPotential_apply]
    rw [hfun, gaussSubsystemPressure_const_finset hF hne (Real.log B), EReal.toReal_coe]
    exact add_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hne.card_pos))
      (Real.log_nonneg hB)
  have hs_nn : 0 ≤ critDim (F : Set ℕ) B := critDim_nonneg _ _
  rw [critDim_def] at hs_nn ⊢
  have hzero := continuous_sInf_zero_of_lt (critDim_bddBelow (F : Set ℕ) B)
    ⟨1, one_mem_critDim_set hF hB⟩
    (continuous_toReal_gaussSubsystemPressure_finset hF hne B).continuousAt
    (fun s hs ↦ EReal.toReal_nonpos hs.2)
    (fun s hs_gt _ hf ↦ ⟨hs_gt.le, by
      rw [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_finset_lt_top hF B s).ne
        (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hne) _), ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact hf⟩)
    (by rcases eq_or_lt_of_le hs_nn with h0 | hpos
        · exact Or.inr (by simpa [← h0] using h0_ge)
        · exact Or.inl hpos)
  rw [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_finset_lt_top hF B _).ne
    (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hne) _), hzero, EReal.coe_zero]

/-- Pressure zero characterization at `critDim (Icc 1 M) B` for `1 ≤ M` and `1 ≤ B`. -/
theorem gaussSubsystemPressure_critDim_Icc_eq_zero {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 1 ≤ B) :
    gaussSubsystemPressure (Icc 1 M) (cfPotential B (critDim (Icc 1 M) B)) = 0 := by
  rw [← Finset.coe_Icc 1 M]
  exact gaussSubsystemPressure_critDim_finset_eq_zero
    (by rw [Finset.coe_Icc]; exact Icc_subset_Ici_self)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩ hB

/-- For `M = 1` and `B = 1`, `critDim (Icc 1 1) 1 = 0`. -/
theorem critDim_Icc_one_one : critDim (Icc 1 1) 1 = 0 := by
  have h0 : gaussSubsystemPressure (Icc 1 1) (cfPotential 1 0) = 0 := by
    have hfun : cfPotential 1 0 = fun _ ↦ (0 : ℝ) := by ext x; simp [cfPotential_apply]
    have hF : (Finset.Icc 1 1 : Set ℕ) ⊆ Ici 1 := by
      rw [Finset.coe_Icc]; exact Icc_subset_Ici_self
    rw [← Finset.coe_Icc 1 1, hfun,
      gaussSubsystemPressure_const_finset hF ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ 0]
    simp
  exact le_antisymm (critDim_le le_rfl h0.le) (critDim_nonneg _ _)

/-- Strict positivity `0 < critDim (Icc 1 M) B` whenever `2 ≤ M` and `1 ≤ B`. -/
theorem critDim_Icc_pos {M : ℕ} (hM : 2 ≤ M) {B : ℝ} (hB : 1 ≤ B) :
    0 < critDim (Icc 1 M) B := by
  let F : Finset ℕ := Finset.Icc 1 M
  have hF : (F : Set ℕ) ⊆ Ici 1 := by rw [Finset.coe_Icc]; exact Icc_subset_Ici_self
  have hFne : F.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : 2 ≤ F.card := by simpa [F, Nat.card_Icc] using hM
  have hfun : cfPotential B 0 = fun _ ↦ Real.log B := by ext x; simp [cfPotential_apply]
  have h0 : 0 < gaussSubsystemPressure (Icc 1 M) (cfPotential B 0) := by
    rw [← Finset.coe_Icc 1 M, hfun, gaussSubsystemPressure_const_finset hF hFne (Real.log B),
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    have h1lt : (1 : ℝ) < F.card := by exact_mod_cast (by omega : 1 < F.card)
    linarith [Real.log_pos h1lt, Real.log_nonneg hB]
  rcases eq_or_lt_of_le (critDim_nonneg (Icc 1 M) B) with hzero | hpos
  · exact absurd (hzero ▸ gaussSubsystemPressure_critDim_Icc_eq_zero (by omega) hB) h0.ne'
  · exact hpos

/-- Strict upper bound `critDim (Icc 1 M) B < 1` for all `M : ℕ` whenever `1 < B`. -/
theorem critDim_Icc_lt_one (M : ℕ) {B : ℝ} (hB : 1 < B) : critDim (Icc 1 M) B < 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [critDim_Icc_zero]; exact zero_lt_one
  · have h1_lt : gaussSubsystemPressure (Icc 1 M) (cfPotential B 1) < 0 := by
      refine (gaussSubsystemPressure_mono Icc_subset_Ici_self _).trans_lt ?_
      rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B 1,
        gaussSubsystemPressure_Ici_one_cfPotential_one_one, zero_add, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]
      linarith [Real.log_pos hB]
    by_contra hge; push Not at hge
    have heq := le_antisymm (critDim_le_one Icc_subset_Ici_self hB.le) hge
    exact h1_lt.ne (heq ▸ gaussSubsystemPressure_critDim_Icc_eq_zero hM hB.le)

/-- Monotonicity `critDim (Icc 1 M₁) B ≤ critDim (Icc 1 M₂) B` for `M₁ ≤ M₂` and `1 ≤ B`. -/
theorem critDim_mono_Icc {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {B : ℝ} (hB : 1 ≤ B) :
    critDim (Icc 1 M₁) B ≤ critDim (Icc 1 M₂) B := by
  rcases Nat.eq_zero_or_pos M₁ with rfl | _
  · rw [critDim_Icc_zero]; exact critDim_nonneg _ _
  · rw [critDim_def, critDim_def]
    exact csInf_le_csInf (critDim_bddBelow _ _) ⟨1, one_mem_critDim_set Icc_subset_Ici_self hB⟩
      fun s hs ↦ ⟨hs.1, (gaussSubsystemPressure_mono (Icc_subset_Icc_right hM) _).trans hs.2⟩

/-- Alphabet comparison `critDim (Icc 1 M) B ≤ critDim (Ici 1) B` for all `M : ℕ` and `1 ≤ B`. -/
theorem critDim_Icc_le_critDim_Ici_one (M : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    critDim (Icc 1 M) B ≤ critDim (Ici 1) B := by
  rw [critDim_def, critDim_def]
  exact csInf_le_csInf (critDim_bddBelow _ _) ⟨1, one_mem_critDim_set Subset.rfl hB⟩ fun s hs ↦
    ⟨hs.1, (gaussSubsystemPressure_mono Icc_subset_Ici_self _).trans hs.2⟩

/-- Antitonicity of `s ↦ levelCritSum d t A B s n` on `ℝ` for `A ⊆ Ici 1` and `1 ≤ B`. -/
theorem levelCritSum_anti (d t : ℕ) {A : Set ℕ} (hA : A ⊆ Ici 1) {B : ℝ} (hB : 1 ≤ B)
    (n : ℕ) : Antitone (fun s ↦ levelCritSum d t A B s n) := fun s₁ s₂ hs ↦ by
  dsimp only; rw [levelCritSum_def, levelCritSum_def]
  refine tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal ?_
  have hu : ∀ j, 1 ≤ j → j ≤ linearGap d t n → 1 ≤ wordSeq (fun i ↦ (w i).1) j :=
    fun j _ _ ↦ one_le_wordSeq (fun k ↦ hA (w k).2) j
  have hq1 : (1 : ℝ) ≤ cfDenSeq (wordSeq fun i ↦ (w i).1) (linearGap d t n) := by
    exact_mod_cast cfDenSeq_pos hu
  have hdn : 0 ≤ (d : ℝ) * (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hB (by nlinarith))
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

private noncomputable def levelCritRealSum (d t : ℕ) (F : Finset ℕ) (B : ℝ) (n : ℕ) (s : ℝ) :
    ℝ :=
  ∑ w : Fin (linearGap d t n) → (F : Set ℕ),
    (cfDenSeq (wordSeq fun i ↦ (w i).1) (linearGap d t n) : ℝ) ^ (-2 * s) *
      B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))

private lemma levelCritSum_finset_eq_ofReal (d t : ℕ) {F : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (s : ℝ) (n : ℕ) :
    levelCritSum d t (F : Set ℕ) B s n = ENNReal.ofReal (levelCritRealSum d t F B n s) := by
  rw [levelCritSum_def, levelCritRealSum,
    tsum_eq_sum (s := Finset.univ) (fun w hw ↦ (hw (Finset.mem_univ w)).elim),
    ENNReal.ofReal_sum_of_nonneg]
  exact fun w _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hB _)

private lemma levelCritRealSum_props {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {F : Finset ℕ}
    (hF : (F : Set ℕ) ⊆ Ici 1) (hne : F.Nonempty) {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hmB : 2 ≤ linearGap d t n ∨ 1 < B) :
    Continuous (levelCritRealSum d t F B n) ∧
      StrictAnti (levelCritRealSum d t F B n) ∧
      1 ≤ levelCritRealSum d t F B n 0 ∧
      {s : ℝ | 0 ≤ s ∧ levelCritSum d t (F : Set ℕ) B s n ≤ 1}.Nonempty := by
  let m : ℕ := linearGap d t n
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let q : (Fin m → (F : Set ℕ)) → ℝ := fun w ↦ (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ)
  let base : (Fin m → (F : Set ℕ)) → ℝ := fun w ↦ q w ^ (2 : ℝ) * B ^ (2 * (d : ℝ) * (n : ℝ))
  have ha (w : Fin m → (F : Set ℕ)) : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ wordSeq (fun i ↦ (w i).1) j :=
    fun j _ _ ↦ one_le_wordSeq (fun k ↦ hF (w k).2) j
  have hq_pos (w) : 0 < q w := Nat.cast_pos.mpr (cfDenSeq_pos (ha w))
  have hcont : Continuous (levelCritRealSum d t F B n) :=
    continuous_finsetSum _ fun w _ ↦ Continuous.mul
      (Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl (hq_pos w).ne'))
      (Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl hB_pos.ne'))
  have hbase_gt (w) : 1 < base w := by
    dsimp [base]
    rcases hmB with hm2 | hB1
    · have hq2 : (2 : ℝ) ≤ q w := by dsimp [q]; exact_mod_cast hm2.trans (le_cfDenSeq (ha w))
      have hqsq : (4 : ℝ) ≤ q w ^ (2 : ℝ) :=
        (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).symm ▸
          Real.rpow_le_rpow (by norm_num) hq2 (by norm_num)
      have hBp : 1 ≤ B ^ (2 * (d : ℝ) * (n : ℝ)) := Real.one_le_rpow hB (by positivity)
      linarith [mul_le_mul hqsq hBp zero_le_one (by positivity)]
    · have hq1 : (1 : ℝ) ≤ q w := by dsimp [q]; exact_mod_cast one_le_cfDenSeq (ha w)
      have hqsq : (1 : ℝ) ≤ q w ^ (2 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      have hBp : 1 < B ^ (2 * (d : ℝ) * (n : ℝ)) :=
        Real.one_lt_rpow hB1 (by positivity : 0 < 2 * (d : ℝ) * (n : ℝ))
      exact hBp.trans_le
        ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hqsq (by positivity)))
  have heq : levelCritRealSum d t F B n = fun s ↦
      ∑ w : Fin m → (F : Set ℕ), B ^ ((d : ℝ) * (n : ℝ)) * base w ^ (-s) := by
    ext s; refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp [q, base]
    rw [Real.mul_rpow (Real.rpow_nonneg (hq_pos w).le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul (hq_pos w).le, ← Real.rpow_mul hB_pos.le,
      mul_left_comm (B ^ ((d : ℝ) * (n : ℝ))), ← Real.rpow_add hB_pos]
    congr 1 <;> [congr 1; congr 1] <;> ring
  let w₀ : Fin m → (F : Set ℕ) := fun _ ↦ ⟨hne.choose, hne.choose_spec⟩
  have hstrict : StrictAnti (levelCritRealSum d t F B n) := fun _ _ hlt ↦ by
    rw [heq]
    exact Finset.sum_lt_sum_of_nonempty ⟨w₀, Finset.mem_univ _⟩ fun w _ ↦
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (hbase_gt w) (by linarith))
        (Real.rpow_pos_of_pos hB_pos _)
  have h0_ge : 1 ≤ levelCritRealSum d t F B n 0 := by
    dsimp [levelCritRealSum]
    refine le_trans ?_ (Finset.single_le_sum (fun w _ ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hB_pos.le _))
      (Finset.mem_univ w₀))
    simp only [mul_zero, Real.rpow_zero, zero_sub, neg_neg, one_mul]
    exact Real.one_le_rpow hB (by positivity)
  have htend : Tendsto (levelCritRealSum d t F B n) atTop (𝓝 0) := by
    rw [heq, show (0 : ℝ) = ∑ _w : Fin m → (F : Set ℕ), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun w _ ↦ ?_
    have hrw : (fun s : ℝ ↦ base w ^ (-s)) = fun s : ℝ ↦ Real.exp (Real.log (base w) * (-s)) :=
      funext fun s ↦ Real.rpow_def_of_pos (zero_lt_one.trans (hbase_gt w)) (-s)
    have h_exp : Tendsto (fun s : ℝ ↦ base w ^ (-s)) atTop (𝓝 0) := by
      rw [hrw]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.pos_mul_atBot (Real.log_pos (hbase_gt w)) tendsto_neg_atTop_atBot)
    simpa only [mul_zero] using tendsto_const_nhds.mul h_exp
  obtain ⟨s₁, hs₁_nn, hs₁_lt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually (eventually_lt_nhds zero_lt_one))).exists
  refine ⟨hcont, hstrict, h0_ge, ⟨s₁, hs₁_nn, ?_⟩⟩
  rw [levelCritSum_finset_eq_ofReal d t hB_pos.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hs₁_lt.le

/-- Exact normalization `levelCritSum d t (F : Set ℕ) B (levelCritDim d t (F : Set ℕ) B n) n = 1`
for finite nonempty `F ⊆ Ici 1`, `1 ≤ d`, `1 ≤ n`, `1 ≤ B`, and `2 ≤ linearGap d t n ∨ 1 < B`. -/
theorem levelCritSum_finset_eq_one {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {F : Finset ℕ}
    (hF : (F : Set ℕ) ⊆ Ici 1) (hne : F.Nonempty) {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hmB : 2 ≤ linearGap d t n ∨ 1 < B) :
    levelCritSum d t (F : Set ℕ) B (levelCritDim d t (F : Set ℕ) B n) n = 1 := by
  obtain ⟨hcont, _, h0_ge, hne_set⟩ := levelCritRealSum_props hd t hF hne hB hn hmB
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hs_nn : 0 ≤ levelCritDim d t (F : Set ℕ) B n := levelCritDim_nonneg _ _ _ _ _
  rw [levelCritDim_def] at hs_nn ⊢
  have hzero := continuous_sInf_zero_of_lt (levelCritDim_bddBelow d t (F : Set ℕ) B n) hne_set
    (f := fun s ↦ levelCritRealSum d t F B n s - 1) (hcont.sub continuous_const).continuousAt
    (fun s hs ↦ by
      have hs_le := hs.2
      rw [levelCritSum_finset_eq_ofReal d t hB_pos.le, ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff zero_le_one] at hs_le
      linarith)
    (fun s hs_gt _ hf ↦ ⟨hs_gt.le, by
      rw [levelCritSum_finset_eq_ofReal d t hB_pos.le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)⟩)
    (by rcases eq_or_lt_of_le hs_nn with h0 | hpos
        · exact Or.inr (by rw [← h0]; linarith)
        · exact Or.inl hpos)
  rw [levelCritSum_finset_eq_ofReal d t hB_pos.le, sub_eq_zero.mp hzero, ENNReal.ofReal_one]

/-- Exact normalization `levelCritSum d t (Icc 1 M) B (levelCritDim d t (Icc 1 M) B n) n = 1`
for `1 ≤ M`, `1 ≤ d`, `1 ≤ n`, `1 ≤ B`, and `2 ≤ linearGap d t n ∨ 1 < B`. -/
theorem levelCritSum_Icc_eq_one {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {M : ℕ} (hM : 1 ≤ M) {B : ℝ}
    (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (hmB : 2 ≤ linearGap d t n ∨ 1 < B) :
    levelCritSum d t (Icc 1 M) B (levelCritDim d t (Icc 1 M) B n) n = 1 := by
  rw [← Finset.coe_Icc 1 M]
  exact levelCritSum_finset_eq_one hd t (by rw [Finset.coe_Icc]; exact Icc_subset_Ici_self)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩ hB hn hmB

/-- Unconditional strict lower bound `1 < levelCritSum d t A B s n` for `0 ≤ s < levelCritDim`. -/
theorem one_lt_levelCritSum_of_nonneg_of_lt_levelCritDim {d t : ℕ} {A : Set ℕ} {B s : ℝ} {n : ℕ}
    (hs0 : 0 ≤ s) (hs : s < levelCritDim d t A B n) : 1 < levelCritSum d t A B s n := by
  by_contra hle; push Not at hle; exact not_le_of_gt hs (levelCritDim_le hs0 hle)

/-- Strict lower bound `1 < levelCritSum d t (F : Set ℕ) B s n` for `s < levelCritDim` when
`F ⊆ Ici 1` is finite nonempty, `1 ≤ d`, `1 ≤ n`, `1 ≤ B`, and `2 ≤ linearGap d t n ∨ 1 < B`. -/
theorem one_lt_levelCritSum_of_lt_levelCritDim {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {F : Finset ℕ}
    (hF : (F : Set ℕ) ⊆ Ici 1) (hne : F.Nonempty) {B s : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hmB : 2 ≤ linearGap d t n ∨ 1 < B) (hs : s < levelCritDim d t (F : Set ℕ) B n) :
    1 < levelCritSum d t (F : Set ℕ) B s n := by
  obtain ⟨_, hstrict, _, _⟩ := levelCritRealSum_props hd t hF hne hB hn hmB
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have heq1 := levelCritSum_finset_eq_one hd t hF hne hB hn hmB
  rw [levelCritSum_finset_eq_ofReal d t hB_pos.le] at heq1
  have hr1 : levelCritRealSum d t F B n (levelCritDim d t (F : Set ℕ) B n) = 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff _ zero_le_one] at heq1
    · exact heq1
    · exact Finset.sum_nonneg fun w _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hB_pos.le _)
  have hgt : 1 < levelCritRealSum d t F B n s := hr1 ▸ hstrict hs
  rw [levelCritSum_finset_eq_ofReal d t hB_pos.le, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt)).mpr hgt

/-- Strict positivity `0 < levelCritDim d t (Icc 1 M) B n` whenever `2 ≤ M`, `1 ≤ d`, `1 ≤ n`,
`1 ≤ B`, and `2 ≤ linearGap d t n ∨ 1 < B`. -/
theorem levelCritDim_Icc_pos {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {M : ℕ} (hM : 2 ≤ M) {B : ℝ}
    (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (hmB : 2 ≤ linearGap d t n ∨ 1 < B) :
    0 < levelCritDim d t (Icc 1 M) B n := by
  let F : Finset ℕ := Finset.Icc 1 M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hm1 : 0 < linearGap d t n := one_le_linearGap hd t hn
  let w₁ : Fin (linearGap d t n) → (F : Set ℕ) :=
    fun _ ↦ ⟨1, by rw [Finset.coe_Icc]; exact ⟨le_rfl, by omega⟩⟩
  let w₂ : Fin (linearGap d t n) → (F : Set ℕ) :=
    fun _ ↦ ⟨2, by rw [Finset.coe_Icc]; exact ⟨by decide, hM⟩⟩
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by have := congrFun h ⟨0, hm1⟩; simp [w₁, w₂] at this
  have hsum_gt : 1 < levelCritRealSum d t F B n 0 := by
    let term : (Fin (linearGap d t n) → (F : Set ℕ)) → ℝ := fun w ↦
      (cfDenSeq (wordSeq fun i ↦ (w i).1) (linearGap d t n) : ℝ) ^ (-2 * (0 : ℝ)) *
        B ^ (-(2 * (0 : ℝ) - 1) * (d : ℝ) * (n : ℝ))
    have h2 : (2 : ℝ) ≤ ∑ w ∈ ({w₁, w₂} : Finset _), term w := by
      rw [Finset.sum_pair hw_ne]
      simp only [term, mul_zero, Real.rpow_zero, zero_sub, neg_neg, one_mul]
      linarith [Real.one_le_rpow hB (by positivity : 0 ≤ (d : ℝ) * (n : ℝ))]
    have hle : ∑ w ∈ ({w₁, w₂} : Finset _), term w ≤ levelCritRealSum d t F B n 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hB_pos.le _)
    exact (by linarith : (1 : ℝ) < 2).trans_le (h2.trans hle)
  have h1_lt : 1 < levelCritSum d t (Icc 1 M) B 0 n := by
    rw [← Finset.coe_Icc 1 M, levelCritSum_finset_eq_ofReal d t hB_pos.le, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hsum_gt)).mpr hsum_gt
  rcases eq_or_lt_of_le (levelCritDim_nonneg d t (Icc 1 M) B n) with hzero | hpos
  · exact absurd (hzero ▸ levelCritSum_Icc_eq_one hd t (by omega) hB hn hmB) h1_lt.ne'
  · exact hpos

private lemma tendsto_levelCritDim_of_zero {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {A : Set ℕ}
    (hA : A ⊆ Ici 1) (hne : A.Nonempty) {B : ℝ} (hB : 1 ≤ B)
    (habove : ∀ s, critDim A B < s → gaussSubsystemPressure A (cfPotential B s) < 0)
    (hbelow : ∀ ε > 0, 0 < critDim A B →
      ∃ s ∈ Ioo (critDim A B - ε) (critDim A B),
        0 < gaussSubsystemPressure A (cfPotential B s) ∧
          gaussSubsystemPressure A (cfPotential B s) < ⊤) :
    Tendsto (levelCritDim d t A B) atTop (𝓝 (critDim A B)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set s₀ : ℝ := critDim A B
  have hs₀_nn : 0 ≤ s₀ := critDim_nonneg A B
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hgap_tend : Tendsto (linearGap d t) atTop atTop :=
    (strictMono_linearGap hd t).tendsto_atTop
  let sHi : ℝ := s₀ + ε / 2
  have hsHi_nn : 0 ≤ sHi := by dsimp [sHi]; linarith
  have hsHi_neg := habove sHi (by dsimp [sHi]; linarith)
  have hsHi_bot := gaussSubsystemPressure_ne_bot hA hne (cfPotential B sHi)
  have hsHi_top := (hsHi_neg.trans (EReal.coe_lt_top 0)).ne
  set rHi : ℝ := (gaussSubsystemPressure A (cfPotential B sHi)).toReal
  have hrHi_neg : rHi < 0 := ereal_toReal_neg hsHi_top hsHi_bot hsHi_neg
  have htHi := tendsto_gaussSubsystemPressure hA hne
    (gaussCylinderVar_cfPotential_one_lt_top B sHi)
  rw [← EReal.coe_toReal hsHi_top hsHi_bot] at htHi
  have hev_mHi : ∀ᶠ m : ℕ in atTop,
      gaussPartitionSum A (cfPotential B sHi) m ≤
        ENNReal.ofReal (Real.exp ((rHi / 2) * (m : ℝ))) :=
    (eventually_ge_atTop 1).and (htHi.eventually (eventually_lt_nhds
      (EReal.coe_lt_coe_iff.mpr (by linarith : rHi < rHi / 2)))) |>.mono fun m ⟨hm1, hseq⟩ ↦ by
      rw [gaussPressureRatio_def] at hseq
      by_cases htop : gaussPartitionSum A (cfPotential B sHi) m = ⊤
      · simp [htop] at hseq
      · have hzero := (gaussPartitionSum_pos hA hne (cfPotential B sHi) m).ne'
        simp only [htop, hzero, ↓reduceIte, EReal.coe_lt_coe_iff] at hseq
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal ((Real.log_lt_iff_lt_exp
          (ENNReal.toReal_pos hzero htop)).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hm1)).mp hseq)).le
  let CHi : ℝ := (2 : ℝ) ^ (2 * sHi) * B ^ ((2 * sHi - 1) * (t : ℝ))
  have hCHi_pos : 0 < CHi := by positivity
  have hexp_hi : Tendsto (fun m : ℕ ↦ Real.exp ((rHi / 2) * (m : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_nhds (x := rHi / 2)).neg_mul_atTop
      (by linarith : rHi / 2 < 0) tendsto_natCast_atTop_atTop)
  have hCHi_tend : Tendsto (fun m : ℕ ↦ CHi * Real.exp ((rHi / 2) * (m : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := CHi)).mul hexp_hi
  have hev_upper : ∀ᶠ n : ℕ in atTop,
      levelCritSum d t A B sHi n ≤ 1 ∧ levelCritDim d t A B n ≤ sHi := by
    filter_upwards [hgap_tend.eventually
      (hev_mHi.and (hCHi_tend.eventually (eventually_lt_nhds zero_lt_one)))] with n ⟨hZ, hC⟩
    have hsum_le : levelCritSum d t A B sHi n ≤ 1 := calc
      levelCritSum d t A B sHi n
          ≤ ENNReal.ofReal CHi * gaussPartitionSum A (cfPotential B sHi) (linearGap d t n) :=
            levelCritSum_le_gaussPartitionSum_cfPotential d t hA hne hB_pos hsHi_nn n
      _ ≤ ENNReal.ofReal CHi * ENNReal.ofReal (Real.exp ((rHi / 2) * (linearGap d t n : ℝ))) :=
            mul_le_mul_of_nonneg_left hZ zero_le
      _ = ENNReal.ofReal (CHi * Real.exp ((rHi / 2) * (linearGap d t n : ℝ))) :=
            (ENNReal.ofReal_mul hCHi_pos.le).symm
      _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC.le
    exact ⟨hsum_le, levelCritDim_le hsHi_nn hsum_le⟩
  have hev_lower : ∀ᶠ n : ℕ in atTop, s₀ - ε < levelCritDim d t A B n := by
    by_cases hs₀_pos : 0 < s₀
    · obtain ⟨sLo, ⟨hsLo_lo, _⟩, hsLo_pos, hsLo_fin⟩ := hbelow (ε / 2) (half_pos hε) hs₀_pos
      by_cases hsLo_nn : 0 ≤ sLo
      · have hsLo_bot := gaussSubsystemPressure_ne_bot hA hne (cfPotential B sLo)
        set rLo : ℝ := (gaussSubsystemPressure A (cfPotential B sLo)).toReal
        have hrLo_pos : 0 < rLo := ereal_toReal_pos hsLo_fin.ne hsLo_bot hsLo_pos
        have htLo := tendsto_gaussSubsystemPressure hA hne
          (gaussCylinderVar_cfPotential_one_lt_top B sLo)
        rw [← EReal.coe_toReal hsLo_fin.ne hsLo_bot] at htLo
        have hev_mLo : ∀ᶠ m : ℕ in atTop,
            ENNReal.ofReal (Real.exp ((rLo / 2) * (m : ℝ))) ≤
              gaussPartitionSum A (cfPotential B sLo) m := by
          filter_upwards [eventually_ge_atTop 1,
            htLo.eventually
              (eventually_gt_nhds (EReal.coe_lt_coe_iff.mpr (by linarith : rLo / 2 < rLo)))]
            with m hm1 hseq
          by_cases htop : gaussPartitionSum A (cfPotential B sLo) m = ⊤
          · simp [htop]
          · have hzero : gaussPartitionSum A (cfPotential B sLo) m ≠ 0 :=
              (gaussPartitionSum_pos hA hne _ m).ne'
            rw [gaussPressureRatio_def] at hseq
            simp only [htop, hzero, ↓reduceIte, EReal.coe_lt_coe_iff] at hseq
            have hZr := (Real.lt_log_iff_exp_lt (ENNReal.toReal_pos hzero htop)).mp
              ((lt_div_iff₀ (Nat.cast_pos.mpr hm1)).mp hseq)
            rw [← ENNReal.ofReal_toReal htop]
            exact ENNReal.ofReal_le_ofReal hZr.le
        let CLo : ℝ := B ^ ((2 * sLo - 1) * (t : ℝ))
        have hCLo_pos : 0 < CLo := Real.rpow_pos_of_pos hB_pos _
        have hCLo_tend :
            Tendsto (fun m : ℕ ↦ CLo * Real.exp ((rLo / 2) * (m : ℝ))) atTop atTop := by
          have hexp : Tendsto (fun m : ℕ ↦ Real.exp ((rLo / 2) * (m : ℝ))) atTop atTop :=
            Real.tendsto_exp_atTop.comp
              ((tendsto_const_nhds (x := rLo / 2)).pos_mul_atTop (half_pos hrLo_pos)
                tendsto_natCast_atTop_atTop)
          exact Tendsto.const_mul_atTop hCLo_pos hexp
        have hpow_mul :
            ENNReal.ofReal CLo * ENNReal.ofReal (B ^ (-(2 * sLo - 1) * (t : ℝ))) = 1 := by
          rw [← ENNReal.ofReal_mul hCLo_pos.le, ← Real.rpow_add hB_pos,
            show (2 * sLo - 1) * (t : ℝ) + -(2 * sLo - 1) * (t : ℝ) = 0 by ring,
            Real.rpow_zero, ENNReal.ofReal_one]
        filter_upwards [hev_upper, hgap_tend.eventually
          (hev_mLo.and (hCLo_tend.eventually (eventually_gt_atTop (1 : ℝ))))]
          with n ⟨hup, _⟩ ⟨hZ_ge, hC_gt⟩
        have hL_gt : 1 < levelCritSum d t A B sLo n := calc
          (1 : ℝ≥0∞) < ENNReal.ofReal (CLo * Real.exp ((rLo / 2) * (linearGap d t n : ℝ))) := by
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hC_gt)).mpr hC_gt
          _ = ENNReal.ofReal CLo *
                ENNReal.ofReal (Real.exp ((rLo / 2) * (linearGap d t n : ℝ))) :=
            ENNReal.ofReal_mul hCLo_pos.le
          _ ≤ ENNReal.ofReal CLo * gaussPartitionSum A (cfPotential B sLo) (linearGap d t n) :=
            mul_le_mul_of_nonneg_left hZ_ge zero_le
          _ ≤ ENNReal.ofReal CLo * (ENNReal.ofReal (B ^ (-(2 * sLo - 1) * (t : ℝ))) *
              levelCritSum d t A B sLo n) :=
            mul_le_mul_of_nonneg_left
              (gaussPartitionSum_cfPotential_le_levelCritSum d t hA hB_pos hsLo_nn n) zero_le
          _ = levelCritSum d t A B sLo n := by rw [← mul_assoc, hpow_mul, one_mul]
        have hsLo_le : sLo ≤ levelCritDim d t A B n := by
          refine le_levelCritDim ⟨sHi, hsHi_nn, hup⟩ fun s _ hs ↦ ?_
          by_contra hlt; push Not at hlt
          exact not_le_of_gt hL_gt ((levelCritSum_anti d t hA hB n hlt.le).trans hs)
        linarith
      · exact Eventually.of_forall fun n ↦ by linarith [levelCritDim_nonneg d t A B n]
    · exact Eventually.of_forall fun n ↦ by linarith [levelCritDim_nonneg d t A B n]
  refine eventually_atTop.mp ?_
  filter_upwards [hev_upper, hev_lower] with n ⟨_, h_hi⟩ h_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by dsimp [sHi] at h_hi; linarith⟩

/-- Full-shift level-`n` threshold convergence: `lim_{n → ∞} s_B(n) = s_B` (`1 ≤ d`, `1 ≤ B`). -/
theorem tendsto_levelCritDim_Ici_one {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (levelCritDim d t (Ici 1) B) atTop (𝓝 (critDim (Ici 1) B)) :=
  tendsto_levelCritDim_of_zero hd t Subset.rfl nonempty_Ici hB
    (fun _ hs ↦ gaussSubsystemPressure_lt_zero_of_critDim_lt hB hs)
    (fun ε hε _ ↦ by
      let s : ℝ := (max (1 / 2) (critDim (Ici 1) B - ε) + critDim (Ici 1) B) / 2
      have hm := max_lt (one_half_lt_critDim hB) (by linarith : critDim (Ici 1) B - ε < _)
      have hs_half : 1 / 2 < s := by
        dsimp [s]; linarith [le_max_left (1 / 2) (critDim (Ici 1) B - ε)]
      refine ⟨s, ⟨by dsimp [s]; linarith [le_max_right (1 / 2) (critDim (Ici 1) B - ε)],
        by dsimp [s]; linarith⟩,
        zero_lt_gaussSubsystemPressure_of_lt_critDim hB (by dsimp [s]; linarith),
        gaussSubsystemPressure_cfPotential_lt_top_of_one_half_lt B hs_half⟩)

/-- Truncated-alphabet level-`n` threshold convergence: `lim_{n → ∞} s_B(M, n) = s_B(M)` for
all `1 ≤ d`, `1 ≤ B`, and `M : ℕ`. -/
theorem tendsto_levelCritDim_Icc {d : ℕ} (hd : 1 ≤ d) (t M : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (levelCritDim d t (Icc 1 M) B) atTop (𝓝 (critDim (Icc 1 M) B)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [critDim_Icc_zero]
    refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hm : 1 ≤ linearGap d t n := one_le_linearGap hd t hn
    have h0 : levelCritSum d t (Icc 1 0) B 0 n = 0 := by
      have : IsEmpty (Fin (linearGap d t n) → ↑(Icc (1 : ℕ) 0)) :=
        ⟨fun f ↦ by have h := (f ⟨0, hm⟩).2; simp at h⟩
      rw [levelCritSum_def, tsum_empty]
    exact (le_antisymm (levelCritDim_le le_rfl (h0.le.trans zero_le_one))
      (levelCritDim_nonneg _ _ _ _ _)).symm
  · let F : Finset ℕ := Finset.Icc 1 M
    have hF : (F : Set ℕ) ⊆ Ici 1 := by rw [Finset.coe_Icc]; exact Icc_subset_Ici_self
    have hFne : F.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    rw [← Finset.coe_Icc 1 M]
    refine tendsto_levelCritDim_of_zero hd t hF (Finset.coe_nonempty.mpr hFne) hB (fun s hs ↦ ?_)
      (fun ε hε _ ↦ ?_)
    · have hstrict := strictAnti_toReal_gaussSubsystemPressure_finset hF hFne hB hs
      dsimp only at hstrict
      rw [gaussSubsystemPressure_critDim_finset_eq_zero hF hFne hB, EReal.toReal_zero] at hstrict
      exact ereal_lt_zero_of_toReal (gaussSubsystemPressure_cfPotential_finset_lt_top hF B s).ne
        (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hFne) _) hstrict
    · let s : ℝ := critDim (F : Set ℕ) B - ε / 2
      have hlt : s < critDim (F : Set ℕ) B := by dsimp [s]; linarith
      have hstrict := strictAnti_toReal_gaussSubsystemPressure_finset hF hFne hB hlt
      dsimp only at hstrict
      rw [gaussSubsystemPressure_critDim_finset_eq_zero hF hFne hB, EReal.toReal_zero] at hstrict
      exact ⟨s, ⟨by dsimp [s]; linarith, hlt⟩,
        ereal_pos_of_toReal (gaussSubsystemPressure_cfPotential_finset_lt_top hF B s).ne
          (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hFne) _) hstrict,
        gaussSubsystemPressure_cfPotential_finset_lt_top hF B s⟩

/-- Truncated-alphabet threshold convergence: `lim_{M → ∞} s_B(M) = s_B` for `1 ≤ B`. -/
theorem tendsto_critDim_Icc {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun M : ℕ ↦ critDim (Icc 1 M) B) atTop (𝓝 (critDim (Ici 1) B)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set s₀ : ℝ := critDim (Ici 1) B
  let sLo : ℝ := (max (1 / 2) (s₀ - ε / 2) + s₀) / 2
  have hm : max (1 / 2) (s₀ - ε / 2) < s₀ := max_lt (one_half_lt_critDim hB) (by linarith)
  have hsLo_lo : s₀ - ε < sLo := by dsimp [sLo]; linarith [le_max_right (1 / 2) (s₀ - ε / 2)]
  have hpos := zero_lt_gaussSubsystemPressure_of_lt_critDim hB (by dsimp [sLo]; linarith : sLo < s₀)
  have ht := tendsto_gaussSubsystemPressure_Icc
    (gaussCylinderVar_cfPotential_one_lt_top B sLo) (tendsto_gaussCylinderVar_cfPotential B sLo)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_nhds hpos))
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  let F : Finset ℕ := Finset.Icc 1 M
  have hF : (F : Set ℕ) ⊆ Ici 1 := by rw [Finset.coe_Icc]; exact Icc_subset_Ici_self
  have hFne : F.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩
  have hF_pos : 0 < gaussSubsystemPressure (F : Set ℕ) (cfPotential B sLo) := by
    rw [Finset.coe_Icc]; exact hM₀ M (le_trans (le_max_left _ _) hM)
  have hF_zero := gaussSubsystemPressure_critDim_finset_eq_zero hF hFne hB
  have hsLo_lt_F : sLo < critDim (Icc 1 M) B := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [Finset.coe_Icc] at hF_pos hF_zero; rw [heq] at hF_zero; exact hF_pos.ne' hF_zero
    · have hlt' : critDim (F : Set ℕ) B < sLo := by rw [Finset.coe_Icc]; exact hlt
      have hstrict := strictAnti_toReal_gaussSubsystemPressure_finset hF hFne hB hlt'
      dsimp only at hstrict; rw [hF_zero, EReal.toReal_zero] at hstrict
      have := ereal_toReal_pos (gaussSubsystemPressure_cfPotential_finset_lt_top hF B sLo).ne
        (gaussSubsystemPressure_ne_bot hF (Finset.coe_nonempty.mpr hFne) _) hF_pos
      linarith
  have h_le := critDim_Icc_le_critDim_Ici_one M hB
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Continuity, Strict Decrease, and Asymptotic Limits of `s_B` in `B` -/

/-- Strict decrease of `B ↦ critDim (Ici 1) B` on `[1, ∞)`. -/
theorem strictAntiOn_critDim_Ici_one : StrictAntiOn (critDim (Ici 1)) (Ici 1) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  set s₁ : ℝ := critDim (Ici 1) B₁
  have hs₁_half : 1 / 2 < s₁ := one_half_lt_critDim hB₁
  have hlog_lt := Real.log_lt_log (lt_of_lt_of_le zero_lt_one hB₁) hlt
  have hp₁ : (gaussSubsystemPressure (Ici 1) (cfPotential B₁ s₁)).toReal = 0 := by
    rw [gaussSubsystemPressure_critDim_Ici_one_eq_zero hB₁, EReal.toReal_zero]
  have hp₂_lt : gaussSubsystemPressure (Ici 1) (cfPotential B₂ s₁) < 0 := by
    refine ereal_lt_zero_of_toReal
      (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B₂ hs₁_half)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _) ?_
    rw [toReal_gaussSubsystemPressure_cfPotential_eq B₂ hs₁_half]
    rw [toReal_gaussSubsystemPressure_cfPotential_eq B₁ hs₁_half] at hp₁
    nlinarith
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · rw [heq, gaussSubsystemPressure_critDim_Ici_one_eq_zero hB₂] at hp₂_lt
    exact lt_irrefl 0 hp₂_lt
  · exact (lt_irrefl (0 : EReal))
      ((zero_lt_gaussSubsystemPressure_of_lt_critDim hB₂ hlt').trans hp₂_lt)

/-- Strict decrease of `B ↦ critDim (Ici 1) B` on `(1, ∞)`. -/
theorem strictAntiOn_critDim : StrictAntiOn (critDim (Ici 1)) (Ioi 1) :=
  strictAntiOn_critDim_Ici_one.mono Ioi_subset_Ici_self

/-- Continuity of `B ↦ critDim (Ici 1) B` on `[1, ∞)`. -/
theorem continuousOn_critDim_Ici_one : ContinuousOn (critDim (Ici 1)) (Ici 1) := by
  intro B₀ hB₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set s₀ : ℝ := critDim (Ici 1) B₀
  have hs₀_half : 1 / 2 < s₀ := one_half_lt_critDim hB₀
  let sLo : ℝ := (max (1 / 2) (s₀ - ε / 2) + s₀) / 2
  let sHi : ℝ := s₀ + ε / 2
  have hm := max_lt hs₀_half (by linarith : s₀ - ε / 2 < s₀)
  have hsLo_half : 1 / 2 < sLo := by dsimp [sLo]; linarith [le_max_left (1 / 2) (s₀ - ε / 2)]
  have hsLo_lo : s₀ - ε < sLo := by dsimp [sLo]; linarith [le_max_right (1 / 2) (s₀ - ε / 2)]
  have hsHi_half : 1 / 2 < sHi := by dsimp [sHi]; linarith
  have hpLo_pos : 0 < (gaussSubsystemPressure (Ici 1) (cfPotential B₀ sLo)).toReal :=
    ereal_toReal_pos (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B₀ hsLo_half)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _)
      (zero_lt_gaussSubsystemPressure_of_lt_critDim hB₀ (by dsimp [sLo]; linarith))
  have hpHi_neg : (gaussSubsystemPressure (Ici 1) (cfPotential B₀ sHi)).toReal < 0 :=
    ereal_toReal_neg (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B₀ hsHi_half)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _)
      (gaussSubsystemPressure_lt_zero_of_critDim_lt hB₀ (by dsimp [sHi]; linarith))
  have hcont_B (s : ℝ) (hs : 1 / 2 < s) :
      ContinuousAt (fun B : ℝ ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal) B₀ := by
    rw [show (fun B : ℝ ↦ (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal) =
        fun B ↦ (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal -
          (2 * s - 1) * Real.log B from
      funext fun B ↦ toReal_gaussSubsystemPressure_cfPotential_eq B hs]
    exact ContinuousAt.sub continuousAt_const (ContinuousAt.mul continuousAt_const
      (Real.continuousAt_log (by linarith [show (1 : ℝ) ≤ B₀ from hB₀])))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.mem_nhds_iff.mp ((hcont_B sLo hsLo_half).eventually (eventually_gt_nhds hpLo_pos))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.mem_nhds_iff.mp ((hcont_B sHi hsHi_half).eventually (eventually_lt_nhds hpHi_neg))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {B} hB hdist ↦ ?_⟩
  have hpLo_B : 0 < gaussSubsystemPressure (Ici 1) (cfPotential B sLo) :=
    ereal_pos_of_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hsLo_half)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _)
      (hδ₁ (Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _))))
  have hpHi_B : gaussSubsystemPressure (Ici 1) (cfPotential B sHi) < 0 :=
    ereal_lt_zero_of_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hsHi_half)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _)
      (hδ₂ (Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _))))
  have hlo : sLo < critDim (Ici 1) B := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, gaussSubsystemPressure_critDim_Ici_one_eq_zero hB] at hpLo_B
      exact lt_irrefl 0 hpLo_B
    · exact (lt_irrefl 0)
        (hpLo_B.trans (gaussSubsystemPressure_lt_zero_of_critDim_lt hB hlt))
  have hhi : critDim (Ici 1) B ≤ sHi := critDim_le (by dsimp [sHi]; linarith) hpHi_B.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by dsimp [sHi] at hhi; linarith⟩

/-- Continuity of `B ↦ critDim (Ici 1) B` on `(1, ∞)`. -/
theorem continuousOn_critDim : ContinuousOn (critDim (Ici 1)) (Ioi 1) :=
  continuousOn_critDim_Ici_one.mono Ioi_subset_Ici_self

/-- Right-hand limit `lim_{B → 1⁺} critDim (Ici 1) B = 1`. -/
theorem tendsto_critDim_nhdsWithin_one :
    Tendsto (critDim (Ici 1)) (𝓝[>] 1) (𝓝 1) := by
  have hc := (continuousOn_critDim_Ici_one (1 : ℝ) (mem_Ici.mpr le_rfl)).tendsto
  rw [critDim_Ici_one_one] at hc
  exact hc.mono_left (nhdsWithin_mono 1 Ioi_subset_Ici_self)

/-- Asymptotic limit `lim_{B → ∞} critDim (Ici 1) B = 1 / 2`. -/
theorem tendsto_critDim_atTop :
    Tendsto (critDim (Ici 1)) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let s : ℝ := 1 / 2 + ε / 2
  have hs_half : 1 / 2 < s := by dsimp [s]; linarith
  have ht_rhs : Tendsto (fun B : ℝ ↦ (2 * s - 1) * Real.log B) atTop atTop :=
    Tendsto.const_mul_atTop (by dsimp [s]; linarith) Real.tendsto_log_atTop
  have hev := (eventually_ge_atTop (1 : ℝ)).and
    (ht_rhs.eventually (eventually_gt_atTop
      (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hev
  refine ⟨B₀, fun B hB ↦ ?_⟩
  obtain ⟨hB1, hB_gt⟩ := hB₀ B hB
  have hlo : 1 / 2 < critDim (Ici 1) B := one_half_lt_critDim hB1
  have hp_neg : gaussSubsystemPressure (Ici 1) (cfPotential B s) ≤ 0 := by
    refine (ereal_lt_zero_of_toReal
      (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs_half)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _) ?_).le
    rw [toReal_gaussSubsystemPressure_cfPotential_eq B hs_half]; linarith
  have hhi : critDim (Ici 1) B ≤ s := critDim_le (by dsimp [s]; linarith) hp_neg
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by dsimp [s] at hhi; linarith⟩

end Papers.arxiv_2309_00353
