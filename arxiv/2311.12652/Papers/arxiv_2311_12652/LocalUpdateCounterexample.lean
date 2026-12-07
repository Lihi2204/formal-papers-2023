module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import Papers.arxiv_2311_12652.SyncBlowupMoments
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to Theorem 5.1 and Corollaries 1–2 Without State-Independent Inner Noise

Constructs an explicit non-degenerate two-client Rademacher compositional optimization instance
(`syncBlowup*` in `SyncBlowupModel`) satisfying Assumptions 1–3 (`StochLipAssump`,
`BoundedVarAssump`, `BoundedHeteroAssump`), $B_g = 2 \ge 1$, $0 < \beta \le 1$, and
$T \ge \max(T_{\mathrm{th}}, T_\beta)$, showing that without `IsStateIndepInnerNoise`:

* `fedDRO_thm5_and_cor1_false_without_stateIndep`: for every sufficiently large $I$ with
  $T = 8 I^4$ (so $I = \lfloor T^{1/4} / (|b| K)^{3/4} \rfloor$), both the Theorem 5.1 /
  Theorem F.1 convergence bound and the Corollary 1 / Corollary 3 local-update bound
  $\mathcal{O}(1 / \sqrt{|b| K T})$ fail strictly because synchronization-round resets amplify the
  inner-embedding tracking error to $\Theta(T^{-1/4})$.
* `fedDRO_complexity_false_without_stateIndep`: for arbitrarily small $\epsilon > 0$, Corollary 2's
  parameter choice $T = \lceil M_{\mathrm{num}}^2 / (|b| K \epsilon^2) \rceil$ and
  $I = \lfloor T^{1/4} / (|b| K)^{3/4} \rfloor$ fails $\epsilon$-stationarity.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

universe u₁ u₂

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] instMeasurableSpaceFedDROHistSpace
  isProbabilityMeasure_fedDROBatchHMeasure isProbabilityMeasure_fedDROBatchGMeasure
  isProbabilityMeasure_fedDROStepMeasure isProbabilityMeasure_fedDROHistMeasure
  isProbabilityMeasure_rademacherMeasure isProbabilityMeasure_uniformFinMeasure

private lemma isProb_sbMuH (k : Fin 2) : IsProbabilityMeasure (sbMuH k) := by
  rw [sbMuH_def]; infer_instance

private lemma isProb_sbMuG (k : Fin 2) : IsProbabilityMeasure (sbMuG k) := by
  rw [sbMuG_def]; infer_instance

attribute [local instance] isProb_sbMuH isProb_sbMuG

section SyncBlowupCounterexample

private instance instFiniteHistSyncBlowup : ∀ t : ℕ, Finite (FedDROHistSpace 2 1 1 Unit Bool t)
  | 0 => inferInstanceAs (Finite PUnit)
  | t + 1 => by have := instFiniteHistSyncBlowup t; exact inferInstance

private instance instMeasurableSingletonHistSyncBlowup :
    ∀ t : ℕ, MeasurableSingletonClass (FedDROHistSpace 2 1 1 Unit Bool t)
  | 0 => inferInstance
  | t + 1 => @Prod.instMeasurableSingletonClass _ _ _ _
      (instMeasurableSingletonHistSyncBlowup t) inferInstance

local notation:max "sbHist_" t:max => fedDROHistMeasure 1 1 sbMuH sbMuG t


/-! ## Section 2: Prefix Correlation, Drift Contradiction, and Quantitative Lower Bound -/

private lemma fedDROHistPrefix_trans {K b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} :
    ∀ {t₁ t₂ T : ℕ} (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) (ω : FedDROHistSpace K b_h b_g Ω_h Ω_g T),
      fedDROHistPrefix h₁ (fedDROHistPrefix h₂ ω) = fedDROHistPrefix (h₁.trans h₂) ω
  | _, _, 0, h₁, h₂, ω => by
      obtain rfl := Nat.eq_zero_of_le_zero h₂
      obtain rfl := Nat.eq_zero_of_le_zero h₁
      simp
  | t₁, t₂, T + 1, h₁, h₂, ω => by
      by_cases hEq : t₂ = T + 1
      · subst hEq; simp
      · have hlt := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hEq)
        rw [fedDROHistPrefix_succ hlt, fedDROHistPrefix_succ (h₁.trans hlt)]
        exact fedDROHistPrefix_trans h₁ hlt ω.1

private lemma fedDROHistPrefix_succ_fst {K b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} :
    ∀ {n N : ℕ} (h : n + 1 ≤ N) (ω : FedDROHistSpace K b_h b_g Ω_h Ω_g N),
      (fedDROHistPrefix h ω).1 = fedDROHistPrefix (Nat.le_of_lt h) ω
  | _, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n, N + 1, h, ω => by
      by_cases hEq : n + 1 = N + 1
      · have hn : n = N := Nat.succ.inj hEq
        subst hn
        rw [fedDROHistPrefix_refl, fedDROHistPrefix_succ (le_refl n), fedDROHistPrefix_refl]
      · have hlt : n + 1 ≤ N := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
        rw [fedDROHistPrefix_succ hlt, fedDROHistPrefix_succ (Nat.le_of_lt hlt)]
        exact fedDROHistPrefix_succ_fst hlt ω.1

private lemma sbErr_corr_succ (I t j : ℕ) :
    (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j + 1),
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω) * sbErr I (t + j + 1) ω
      ∂sbHist_ (t + j + 1)) =
      (1 - 1 / (2 * (I : ℝ) ^ 2)) *
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω
          ∂sbHist_ (t + j)) := by
  let μBG := fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)
  rw [sbMuH_def, sbMuG_def, integral_hist_succ_split]
  have hinner : ∀ p : FedDROHistSpace 2 1 1 Unit Bool (t + j) ×
      (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
      (∫ ζ : FedDROBatchGSpace 2 1 Bool,
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) (p.1, (p.2, ζ))) *
          sbErr I (t + j + 1) (p.1, (p.2, ζ)) ∂μBG) =
      (1 - 1 / (2 * (I : ℝ) ^ 2)) *
        (sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) p.1) * sbErr I (t + j) p.1) :=
    fun p ↦ by
    have hpt : (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) (p.1, (p.2, ζ))) *
          sbErr I (t + j + 1) (p.1, (p.2, ζ))) =
        fun ζ ↦ ((1 - 1 / (2 * (I : ℝ) ^ 2)) *
          (sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) p.1) * sbErr I (t + j) p.1)) +
          ((sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) p.1) *
              sbNoiseCoeff I (t + j) p.1 p.2 0) * radSign (ζ 0 0) +
            (sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) p.1) *
              sbNoiseCoeff I (t + j) p.1 p.2 1) * radSign (ζ 1 0)) := by
      ext ζ
      rw [fedDROHistPrefix_succ (Nat.le_add_right t j), sbErr_succ_eq]
      ring
    rw [hpt, integral_add (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_bg2_lin_zero, add_zero]
  dsimp only [μBG] at hinner
  simp_rw [hinner]
  rw [integral_const_mul, integral_fun_fst (fun ω ↦
      sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω),
    probReal_univ, one_smul]

private lemma sbErr_corr_eq (I t j : ℕ) :
    (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω
      ∂sbHist_ (t + j)) =
      (1 - 1 / (2 * (I : ℝ) ^ 2)) ^ j *
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 2 ∂sbHist_ t) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, fedDROHistPrefix_refl, pow_zero, one_mul, ← sq]
  | succ j ih =>
    have hcorr := sbErr_corr_succ I t j
    rw [ih, ← mul_assoc, ← pow_succ' (1 - 1 / (2 * (I : ℝ) ^ 2)) j] at hcorr
    exact hcorr

private lemma sbErr_barX_step_corr (I t j : ℕ) :
    (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + j + 1),
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω') *
          (sbBarX I (t + j + 1) ω' - sbBarX I (t + j) ω'.1)
      ∂sbHist_ (t + j + 1)) =
      -(1 / (2 * (I : ℝ) ^ 2) / 8) *
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * clamp1 (sbBarY I (t + j) ω)
        ∂sbHist_ (t + j)) := by
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  rw [sbMuH_def, sbMuG_def, integral_hist_succ_grad_split]
  have hinner : ∀ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
      (∫ s : FedDROStepSpace 2 1 1 Unit Bool,
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) (ω, s)) *
          (sbBarX I (t + j + 1) (ω, s) - sbBarX I (t + j) ω)
        ∂fedDROStepMeasure 1 1 (fun _ ↦ Measure.dirac ()) (fun _ ↦ rademacherMeasure)) =
      -(η₀ / 8) * (sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
        clamp1 (sbBarY I (t + j) ω)) := fun ω ↦ by
    let e0 := sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)
    let c := clamp1 (sbBarY I (t + j) ω)
    have hpt : (fun s : FedDROStepSpace 2 1 1 Unit Bool ↦
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) (ω, s)) *
          (sbBarX I (t + j + 1) (ω, s) - sbBarX I (t + j) ω)) =
        fun s ↦ -(η₀ / 8) * (e0 * c) +
          (-(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 0) * radSign (s.1.2 0 0) +
           -(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 1) * radSign (s.1.2 1 0)) := by
      ext s
      rw [fedDROHistPrefix_succ (Nat.le_add_right t j), sbBarX_succ_eq]
      dsimp [e0, c, η₀]; ring
    rw [hpt, integral_add (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
    rw [fedDROStepMeasure_def, integral_fun_fst (fun q : FedDROBatchHSpace 2 1 Unit ×
        FedDROBatchGSpace 2 1 Bool ↦
      -(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 0) * radSign (q.2 0 0) +
      -(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 1) * radSign (q.2 1 0)),
      probReal_univ, one_smul]
    have h0 : (∫ q : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool,
        -(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 0) * radSign (q.2 0 0) +
        -(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 1) * radSign (q.2 1 0)
        ∂((fedDROBatchHMeasure 1 (fun _ : Fin 2 ↦ Measure.dirac ())).prod
          (fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)))) = 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using integral_bg2_grad_lin_zero
        (-(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 0))
        (-(η₀ / 16) * e0 * c * Real.cos (sbX I (t + j) ω 1))
    rw [h0, add_zero]
  simp_rw [hinner, integral_const_mul]
  dsimp only [η₀]

private lemma abs_clamp1_add_sub_le (x e : ℝ) :
    |clamp1 (x + e) - e| ≤ 24 * |(1 / 8 : ℝ) * clamp1 x| + 6 * e ^ 2 := by
  by_cases hx : |x| ≤ 1 / 2
  · by_cases he : |e| ≤ 1 / 2
    · have hxe1 : |x + e| ≤ 1 := (abs_add_le x e).trans (by linarith)
      have hx1 : |x| ≤ 1 := by linarith
      have hce : clamp1 (x + e) = x + e := by
        rw [clamp1_eq_ite]; obtain ⟨h1, h2⟩ := abs_le.mp hxe1
        split_ifs <;> linarith
      have hcx : clamp1 x = x := by
        rw [clamp1_eq_ite]; obtain ⟨h1, h2⟩ := abs_le.mp hx1
        split_ifs <;> linarith
      rw [hce, hcx, add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      nlinarith [sq_nonneg e, abs_nonneg x]
    · rw [not_le] at he
      have h1 : 1 ≤ 4 * e ^ 2 := by nlinarith [sq_abs e]
      have h2 : |e| ≤ 2 * e ^ 2 := by nlinarith [sq_abs e]
      calc |clamp1 (x + e) - e| ≤ |clamp1 (x + e)| + |e| := abs_sub _ _
        _ ≤ 1 + |e| := add_le_add (abs_clamp1_le_one _) le_rfl
        _ ≤ 6 * e ^ 2 := by linarith
        _ ≤ 24 * |(1 / 8 : ℝ) * clamp1 x| + 6 * e ^ 2 := by
            linarith [abs_nonneg ((1 / 8 : ℝ) * clamp1 x)]
  · rw [not_le] at hx
    have hcx : 1 / 2 ≤ |clamp1 x| := by
      rw [clamp1_eq_ite]
      split_ifs <;> first | exact hx.le | norm_num
    have h24 : 3 / 2 ≤ 24 * |(1 / 8 : ℝ) * clamp1 x| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have he_sq : |e| ≤ 1 / 2 + e ^ 2 / 2 := by nlinarith [sq_nonneg (|e| - 1), sq_abs e]
    calc |clamp1 (x + e) - e| ≤ |clamp1 (x + e)| + |e| := abs_sub _ _
      _ ≤ 1 + |e| := add_le_add (abs_clamp1_le_one _) le_rfl
      _ ≤ 3 / 2 + e ^ 2 / 2 := by linarith
      _ ≤ 24 * |(1 / 8 : ℝ) * clamp1 x| + 6 * e ^ 2 := by linarith [sq_nonneg e]

private lemma abs_sub_le_eight_grad_of_dist_le {x x' : ℝ} (hdist : |x' - x| ≤ 1 / 8) :
    |x' - x| ≤ 8 * (|(1 / 8 : ℝ) * clamp1 x'| + |(1 / 8 : ℝ) * clamp1 x|) := by
  by_cases hx : |x| ≤ 1 / 2
  · have hx1 : |x| ≤ 1 := by linarith
    have hx'1 : |x'| ≤ 1 := by
      calc |x'| = |x + (x' - x)| := by ring_nf
        _ ≤ |x| + |x' - x| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 8 := add_le_add hx hdist
        _ ≤ 1 := by norm_num
    have hcx : clamp1 x = x := by
      rw [clamp1_eq_ite]; obtain ⟨h1, h2⟩ := abs_le.mp hx1; split_ifs <;> linarith
    have hcx' : clamp1 x' = x' := by
      rw [clamp1_eq_ite]; obtain ⟨h1, h2⟩ := abs_le.mp hx'1; split_ifs <;> linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hcx, hcx']
    calc |x' - x| ≤ |x'| + |x| := abs_sub _ _
      _ = 8 * (1 / 8 * |x'| + 1 / 8 * |x|) := by ring
  · rw [not_le] at hx
    have hcx : 1 / 2 ≤ |clamp1 x| := by
      rw [clamp1_eq_ite]
      split_ifs <;> first | exact hx.le | norm_num
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [abs_nonneg (clamp1 x')]

private lemma sq_integral_mul_le_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f g : α → ℝ) :
    (∫ a, |f a| * |g a| ∂μ) ^ 2 ≤ (∫ a, f a ^ 2 ∂μ) * (∫ a, g a ^ 2 ∂μ) := by
  let L : ℝ := ∫ a, f a ^ 2 ∂μ
  let R : ℝ := ∫ a, g a ^ 2 ∂μ
  let C : ℝ := ∫ a, |f a| * |g a| ∂μ
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ sq_nonneg _
  have hR : 0 ≤ R := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
  have hquad : ∀ t : ℝ, 0 ≤ L - 2 * t * C + t ^ 2 * R := fun t ↦ by
    have hnn : 0 ≤ ∫ a, (|f a| - t * |g a|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hid : (fun a ↦ (|f a| - t * |g a|) ^ 2) =
        fun a ↦ f a ^ 2 + (-2 * t) * (|f a| * |g a|) + t ^ 2 * g a ^ 2 := by
      ext a; rw [sub_sq, sq_abs, mul_pow, sq_abs]; ring
    rw [hid, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul] at hnn
    dsimp [L, R, C]; linarith
  rcases eq_or_lt_of_le hR with hR0 | hRpos
  · rw [show (∫ a, g a ^ 2 ∂μ) = R from rfl, ← hR0, mul_zero]
    have hC0 : C = 0 := by
      by_contra hne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
      have hq := hquad ((L + 1) / (2 * C))
      rw [← hR0, mul_zero, add_zero, show 2 * ((L + 1) / (2 * C)) * C = L + 1 by
        field_simp [hCpos.ne']] at hq
      linarith
    rw [show (∫ a, |f a| * |g a| ∂μ) = C from rfl, hC0]; norm_num
  · have hq := hquad (C / R)
    have hid : L - 2 * (C / R) * C + (C / R) ^ 2 * R = L - C ^ 2 / R := by
      field_simp [hRpos.ne']; ring
    rw [hid] at hq
    exact (div_le_iff₀ hRpos).mp (by linarith)

private lemma integral_abs_mul_le_sqrt_sbHist {n N : ℕ} (h : n ≤ N)
    (φ₁ : FedDROHistSpace 2 1 1 Unit Bool n → ℝ)
    (φ₂ : FedDROHistSpace 2 1 1 Unit Bool N → ℝ) :
    ∫ ω : FedDROHistSpace 2 1 1 Unit Bool N, |φ₁ (fedDROHistPrefix h ω)| * |φ₂ ω| ∂sbHist_ N ≤
      Real.sqrt (∫ ω₀ : FedDROHistSpace 2 1 1 Unit Bool n, φ₁ ω₀ ^ 2 ∂sbHist_ n) *
        Real.sqrt (∫ ω : FedDROHistSpace 2 1 1 Unit Bool N, φ₂ ω ^ 2 ∂sbHist_ N) := by
  have hcs := sq_integral_mul_le_of_finite (sbHist_ N)
    (fun ω ↦ φ₁ (fedDROHistPrefix h ω)) φ₂
  have hpre : (∫ ω : FedDROHistSpace 2 1 1 Unit Bool N, φ₁ (fedDROHistPrefix h ω) ^ 2 ∂sbHist_ N) =
      ∫ ω₀ : FedDROHistSpace 2 1 1 Unit Bool n, φ₁ ω₀ ^ 2 ∂sbHist_ n :=
    integral_comp_fedDROHistPrefix (b_h := 1) (b_g := 1) sbMuH sbMuG h
      (φ := fun ω₀ ↦ φ₁ ω₀ ^ 2) Integrable.of_finite
  rw [hpre] at hcs
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hcs

private lemma sum_sqrt_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, Real.sqrt (u i) * Real.sqrt (v i) ≤
      Real.sqrt (∑ i ∈ s, u i) * Real.sqrt (∑ i ∈ s, v i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (u i)) (fun i ↦ Real.sqrt (v i))
  have h1 : ∑ i ∈ s, Real.sqrt (u i) ^ 2 = ∑ i ∈ s, u i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hu i hi)
  have h2 : ∑ i ∈ s, Real.sqrt (v i) ^ 2 = ∑ i ∈ s, v i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hv i hi)
  rw [h1, h2] at hcs
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg hu), Real.sq_sqrt (Finset.sum_nonneg hv)]
  exact hcs

private lemma abs_sbBarX_add_sub_le {I : ℕ} (hI : 0 < I) (t : ℕ) :
    ∀ (m : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool (t + m)),
      |sbBarX I (t + m) ω - sbBarX I t (fedDROHistPrefix (Nat.le_add_right t m) ω)| ≤
        (m : ℝ) / (8 * (I : ℝ) ^ 2)
  | 0, ω => by simp
  | m + 1, ω => by
      have ih := abs_sbBarX_add_sub_le hI t m ω.1
      have hstep := abs_sbBarX_succ_sub_le hI (t + m) ω
      rw [fedDROHistPrefix_succ (Nat.le_add_right t m)]
      have hbar_eq : sbBarX I (t + (m + 1)) ω = sbBarX I (t + m + 1) ω := rfl
      calc |sbBarX I (t + (m + 1)) ω -
              sbBarX I t (fedDROHistPrefix (Nat.le_add_right t m) ω.1)|
          = |(sbBarX I (t + m + 1) ω - sbBarX I (t + m) ω.1) +
              (sbBarX I (t + m) ω.1 -
                sbBarX I t (fedDROHistPrefix (Nat.le_add_right t m) ω.1))| := by
              rw [hbar_eq]; congr 1; ring
        _ ≤ |sbBarX I (t + m + 1) ω - sbBarX I (t + m) ω.1| +
              |sbBarX I (t + m) ω.1 -
                sbBarX I t (fedDROHistPrefix (Nat.le_add_right t m) ω.1)| := abs_add_le _ _
        _ ≤ 1 / (8 * (I : ℝ) ^ 2) + (m : ℝ) / (8 * (I : ℝ) ^ 2) := add_le_add hstep ih
        _ = ((m + 1 : ℕ) : ℝ) / (8 * (I : ℝ) ^ 2) := by push_cast; ring

private lemma sbErr_single_t_drift_le {I : ℕ} (hI : 2 ≤ I) (t : ℕ) :
    let M := I ^ 2
    let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
    let E : ℕ → ℝ := fun s ↦ ∫ ω, (sbErr I s ω) ^ 2 ∂sbHist_ s
    let F4 : ℕ → ℝ := fun s ↦ ∫ ω, (sbErr I s ω) ^ 4 ∂sbHist_ s
    let G : ℕ → ℝ := fun s ↦ ∫ ω, ((1 / 8 : ℝ) * clamp1 (sbBarX I s ω)) ^ 2 ∂sbHist_ s
    (1 / 32 : ℝ) * E t ≤
      8 * Real.sqrt (E t) * (Real.sqrt (G (t + M)) + Real.sqrt (G t)) +
      ∑ j ∈ Finset.range M, (η₀ / 8) *
        (24 * Real.sqrt (E t) * Real.sqrt (G (t + j)) +
          6 * Real.sqrt (E t) * Real.sqrt (F4 (t + j))) := by
  intro M η₀ E F4 G
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hη_nn : 0 ≤ η₀ := by positivity
  have hη_le1 : η₀ ≤ 1 := by
    have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast le_trans (by decide) hI
    dsimp [η₀]; rw [div_le_one (by positivity)]; nlinarith
  have hpow_ge : ∀ j ∈ Finset.range M, (1 / 2 : ℝ) ≤ (1 - η₀) ^ j := fun j hj ↦ by
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hjη : (j : ℝ) * η₀ ≤ 1 / 2 := by
      calc (j : ℝ) * η₀ ≤ (M : ℝ) * η₀ := mul_le_mul_of_nonneg_right hjM hη_nn
        _ = ((I ^ 2 : ℕ) : ℝ) * (1 / (2 * (I : ℝ) ^ 2)) := rfl
        _ = 1 / 2 := by push_cast; field_simp [hIreal.ne']
    exact le_trans (by linarith) (one_sub_mul_le_one_sub_pow hη_nn hη_le1 j)
  have hE_nn : ∀ s, 0 ≤ E s := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hLHS : (1 / 32 : ℝ) * E t ≤
      ∑ j ∈ Finset.range M, (η₀ / 8) *
        ∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω
        ∂sbHist_ (t + j) := by
    have hterm : ∀ j ∈ Finset.range M, (η₀ / 16) * E t ≤
        (η₀ / 8) * ∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω
        ∂sbHist_ (t + j) := fun j hj ↦ by
      rw [sbErr_corr_eq I t j]
      have h12 := hpow_ge j hj
      calc (η₀ / 16) * E t = (η₀ / 8) * ((1 / 2 : ℝ) * E t) := by ring
        _ ≤ (η₀ / 8) * ((1 - η₀) ^ j * E t) := by gcongr
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hM_eq : (M : ℝ) * (η₀ / 16 * E t) = (1 / 32 : ℝ) * E t := by
      dsimp [M, η₀]; push_cast; field_simp [hIreal.ne']; ring
    exact hM_eq.ge
  have hident : ∀ j : ℕ,
      (η₀ / 8) * ∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω
        ∂sbHist_ (t + j) =
      -(∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + j + 1),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω') *
            (sbBarX I (t + j + 1) ω' - sbBarX I (t + j) ω'.1)
        ∂sbHist_ (t + j + 1)) -
      (η₀ / 8) * ∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
            (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω)
        ∂sbHist_ (t + j) := fun j ↦ by
    have hstep := sbErr_barX_step_corr I t j
    have hsub : (fun ω : FedDROHistSpace 2 1 1 Unit Bool (t + j) ↦
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
          (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω)) =
        fun ω ↦ sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
            clamp1 (sbBarY I (t + j) ω) -
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω := by
      ext ω; ring
    rw [hsub, integral_sub Integrable.of_finite Integrable.of_finite]
    dsimp [η₀] at hstep ⊢; linarith
  have htele : -(∑ j ∈ Finset.range M,
      ∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + j + 1),
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω') *
          (sbBarX I (t + j + 1) ω' - sbBarX I (t + j) ω'.1)
      ∂sbHist_ (t + j + 1)) ≤
      8 * Real.sqrt (E t) * (Real.sqrt (G (t + M)) + Real.sqrt (G t)) := by
    have hpull : ∀ j ∈ Finset.range M,
        (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + j + 1),
            sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω') *
              (sbBarX I (t + j + 1) ω' - sbBarX I (t + j) ω'.1)
          ∂sbHist_ (t + j + 1)) =
        ∫ ω'' : FedDROHistSpace 2 1 1 Unit Bool (t + M),
            sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'') *
              (if hj : j < M then
                sbBarX I (t + j + 1) (fedDROHistPrefix (by omega) ω'') -
                sbBarX I (t + j) (fedDROHistPrefix (by omega) ω'')
              else 0)
          ∂sbHist_ (t + M) := fun j hj ↦ by
      have hj_lt : j < M := Finset.mem_range.mp hj
      have hjM : t + j + 1 ≤ t + M := by omega
      have := isProbabilityMeasure_fedDROHistMeasure 1 1 sbMuH sbMuG (t + j + 1)
      have hcomp := integral_comp_fedDROHistPrefix (b_h := 1) (b_g := 1) sbMuH sbMuG hjM
        (φ := fun ω' ↦ sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω') *
          (sbBarX I (t + j + 1) ω' - sbBarX I (t + j) ω'.1)) Integrable.of_finite
      rw [← hcomp]
      refine integral_congr_ae (ae_of_all _ fun ω'' ↦ ?_)
      simp only [hj_lt, ↓reduceDIte]
      rw [fedDROHistPrefix_trans (Nat.le_add_right t (j + 1)) hjM, fedDROHistPrefix_succ_fst hjM]
    rw [Finset.sum_congr rfl hpull,
      ← integral_finsetSum (Finset.range M) (fun _ _ ↦ Integrable.of_finite)]
    have hsum_pt : ∀ ω'' : FedDROHistSpace 2 1 1 Unit Bool (t + M),
        (∑ j ∈ Finset.range M, sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'') *
          (if hj : j < M then
            sbBarX I (t + j + 1) (fedDROHistPrefix (by omega) ω'') -
            sbBarX I (t + j) (fedDROHistPrefix (by omega) ω'')
          else 0)) =
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'') *
          (sbBarX I (t + M) ω'' - sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')) := by
      intro ω''
      rw [← Finset.mul_sum]
      congr 1
      have hdiff_eq : (∑ j ∈ Finset.range M,
          (if hj : j < M then
            sbBarX I (t + j + 1) (fedDROHistPrefix (by omega) ω'') -
            sbBarX I (t + j) (fedDROHistPrefix (by omega) ω'')
          else 0)) =
          ∑ j ∈ Finset.range M,
            ((fun k ↦ if hk : k ≤ M then
                sbBarX I (t + k) (fedDROHistPrefix (Nat.add_le_add_left hk t) ω'') else 0) (j + 1) -
              (fun k ↦ if hk : k ≤ M then
                sbBarX I (t + k) (fedDROHistPrefix (Nat.add_le_add_left hk t) ω'') else 0) j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjM := Finset.mem_range.mp hj
        simp only [hjM, show j + 1 ≤ M by omega, show j ≤ M by omega, ↓reduceDIte]
        rfl
      rw [hdiff_eq, Finset.sum_range_sub (fun k ↦ if hk : k ≤ M then
        sbBarX I (t + k) (fedDROHistPrefix (Nat.add_le_add_left hk t) ω'') else 0) M]
      simp only [le_rfl, Nat.zero_le M, ↓reduceDIte, fedDROHistPrefix_refl]
      rfl
    simp_rw [hsum_pt]
    have hbd_pt : ∀ ω'' : FedDROHistSpace 2 1 1 Unit Bool (t + M),
        -(sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'') *
            (sbBarX I (t + M) ω'' - sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω''))) ≤
          8 * (|sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| *
              |(1 / 8 : ℝ) * clamp1 (sbBarX I (t + M) ω'')| +
            |sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| *
              |(1 / 8 : ℝ) * clamp1 (sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω''))|) :=
      fun ω'' ↦ by
        have hdist : |sbBarX I (t + M) ω'' -
            sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| ≤ 1 / 8 := by
          refine (abs_sbBarX_add_sub_le hIpos t M ω'').trans_eq ?_
          dsimp [M]; push_cast; field_simp [hIreal.ne']
        have h8 := abs_sub_le_eight_grad_of_dist_le hdist
        calc -(sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'') *
                (sbBarX I (t + M) ω'' - sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')))
            ≤ |sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'') *
                (sbBarX I (t + M) ω'' -
                  sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω''))| := neg_le_abs _
          _ = |sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| *
                |sbBarX I (t + M) ω'' -
                  sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| := abs_mul _ _
          _ ≤ |sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| *
                (8 * (|(1 / 8 : ℝ) * clamp1 (sbBarX I (t + M) ω'')| +
                  |(1 / 8 : ℝ) * clamp1
                    (sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω''))|)) := by gcongr
          _ = _ := by ring
    rw [← integral_neg]
    refine (integral_mono_ae Integrable.of_finite Integrable.of_finite
      (ae_of_all _ hbd_pt)).trans ?_
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
    have h1 := integral_abs_mul_le_sqrt_sbHist (Nat.le_add_right t M) (sbErr I t)
      (fun ω'' ↦ (1 / 8 : ℝ) * clamp1 (sbBarX I (t + M) ω''))
    have h2 : (∫ ω'' : FedDROHistSpace 2 1 1 Unit Bool (t + M),
        |sbErr I t (fedDROHistPrefix (Nat.le_add_right t M) ω'')| *
          |(1 / 8 : ℝ) * clamp1 (sbBarX I t (fedDROHistPrefix (Nat.le_add_right t M) ω''))|
        ∂sbHist_ (t + M)) ≤ Real.sqrt (E t) * Real.sqrt (G t) := by
      have heq := integral_comp_fedDROHistPrefix sbMuH sbMuG (Nat.le_add_right t M)
        (φ := fun ω ↦ |sbErr I t ω| * |(1 / 8 : ℝ) * clamp1 (sbBarX I t ω)|) Integrable.of_finite
      rw [heq]
      simpa only [fedDROHistPrefix_refl] using
        integral_abs_mul_le_sqrt_sbHist (le_refl t) (sbErr I t)
          (fun ω ↦ (1 / 8 : ℝ) * clamp1 (sbBarX I t ω))
    linarith
  have herr_sum : (∑ j ∈ Finset.range M, -(η₀ / 8) *
      ∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
          (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω)
      ∂sbHist_ (t + j)) ≤
      ∑ j ∈ Finset.range M, (η₀ / 8) *
        (24 * Real.sqrt (E t) * Real.sqrt (G (t + j)) +
          6 * Real.sqrt (E t) * Real.sqrt (F4 (t + j))) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpt : ∀ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
        -(sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
            (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω)) ≤
          24 * (|sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)| *
              |(1 / 8 : ℝ) * clamp1 (sbBarX I (t + j) ω)|) +
            6 * (|sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)| *
              |(sbErr I (t + j) ω) ^ 2|) := fun ω ↦ by
      have hy_eq : sbBarY I (t + j) ω = sbBarX I (t + j) ω + sbErr I (t + j) ω := by
        rw [sbErr_def]; ring
      have hc := abs_clamp1_add_sub_le (sbBarX I (t + j) ω) (sbErr I (t + j) ω)
      rw [← hy_eq] at hc
      calc -(sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
              (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω))
          ≤ |sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
              (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω)| := neg_le_abs _
        _ = |sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)| *
              |clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω| := abs_mul _ _
        _ ≤ |sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)| *
              (24 * |(1 / 8 : ℝ) * clamp1 (sbBarX I (t + j) ω)| +
                6 * sbErr I (t + j) ω ^ 2) := by gcongr
        _ = 24 * (|sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)| *
              |(1 / 8 : ℝ) * clamp1 (sbBarX I (t + j) ω)|) +
              6 * (|sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω)| *
                |(sbErr I (t + j) ω) ^ 2|) := by
            rw [abs_of_nonneg (sq_nonneg (sbErr I (t + j) ω))]; ring
    have hint := integral_mono_ae (μ := sbHist_ (t + j))
      Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)
    rw [integral_neg, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul] at hint
    have hG := integral_abs_mul_le_sqrt_sbHist (Nat.le_add_right t j) (sbErr I t)
      (fun ω ↦ (1 / 8 : ℝ) * clamp1 (sbBarX I (t + j) ω))
    have hF := integral_abs_mul_le_sqrt_sbHist (Nat.le_add_right t j) (sbErr I t)
      (fun ω ↦ (sbErr I (t + j) ω) ^ 2)
    have hF_pow : (fun ω : FedDROHistSpace 2 1 1 Unit Bool (t + j) ↦
        ((sbErr I (t + j) ω) ^ 2) ^ 2) = fun ω ↦ (sbErr I (t + j) ω) ^ 4 := by
      ext ω; ring
    rw [hF_pow] at hF
    rw [show -(η₀ / 8) * ∫ ω, sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
        (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω) ∂sbHist_ (t + j) =
      (η₀ / 8) * -∫ ω, sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
        (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω) ∂sbHist_ (t + j) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hRHS_eq : (∑ j ∈ Finset.range M, (η₀ / 8) *
      ∫ ω : FedDROHistSpace 2 1 1 Unit Bool (t + j),
        sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) * sbErr I (t + j) ω
      ∂sbHist_ (t + j)) =
      -(∑ j ∈ Finset.range M, ∫ ω',
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t (j + 1)) ω') *
            (sbBarX I (t + j + 1) ω' - sbBarX I (t + j) ω'.1) ∂sbHist_ (t + j + 1)) +
      ∑ j ∈ Finset.range M, -(η₀ / 8) * ∫ ω,
          sbErr I t (fedDROHistPrefix (Nat.le_add_right t j) ω) *
            (clamp1 (sbBarY I (t + j) ω) - sbErr I (t + j) ω) ∂sbHist_ (t + j) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hident j, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma syncBlowup_avgGradSq_lb {I : ℕ} (hI : 10 ^ 10 ≤ I) :
    let T : ℕ := 8 * I ^ 4
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)
    (1 / (10 ^ 10 : ℝ)) / (I : ℝ) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
        ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
          (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch
            syncBlowupGStoch syncBlowupAdjJacGStoch η η I 0 0 t ω)‖ ^ 2 ∂sbHist_ t := by
  intro T η
  have hI100 : 100 ≤ I := le_trans (by decide) hI
  have hI2 : 2 ≤ I := le_trans (by decide) hI
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hTpos : 0 < T := by positivity
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  let M := I ^ 2
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  let E : ℕ → ℝ := fun s ↦ ∫ ω, (sbErr I s ω) ^ 2 ∂sbHist_ s
  let F4 : ℕ → ℝ := fun s ↦ ∫ ω, (sbErr I s ω) ^ 4 ∂sbHist_ s
  let G : ℕ → ℝ := fun s ↦ ∫ ω, ((1 / 8 : ℝ) * clamp1 (sbBarX I s ω)) ^ 2 ∂sbHist_ s
  let avgGrad : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
    ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
      (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch η η I 0 0 t ω)‖ ^ 2 ∂sbHist_ t
  let avgESq : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, E t
  have hG_eq : ∀ s, ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
      (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch η η I 0 0 s ω)‖ ^ 2 ∂sbHist_ s = G s := fun s ↦ by
    simp only [G, η]; simp_rw [sbGradPhi_norm_sq]
  have havgGrad_eq : avgGrad = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G t := by
    dsimp [avgGrad]; simp_rw [hG_eq]
  change (1 / (10 ^ 10 : ℝ)) / (I : ℝ) ≤ avgGrad
  by_cases hGrad_big : 1 / (2048 * (I : ℝ)) ≤ avgGrad
  · refine le_trans ?_ hGrad_big
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [not_le] at hGrad_big
    have havgESq_lb : 1 / (4096 * (I : ℝ)) ≤ avgESq := sbErr_avg_sq_lb hI100 hGrad_big.le
    have hE_nn : ∀ s, 0 ≤ E s := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hF_nn : ∀ s, 0 ≤ F4 s := fun _ ↦ integral_nonneg fun _ ↦ by positivity
    have hG_nn : ∀ s, 0 ≤ G s := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hG_le64 : ∀ s, G s ≤ 1 / 64 := fun s ↦ by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun ω ↦ ?_)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      have hc : |(1 / 8 : ℝ) * clamp1 (sbBarX I s ω)| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [abs_clamp1_le_one (sbBarX I s ω)]
      calc ((1 / 8 : ℝ) * clamp1 (sbBarX I s ω)) ^ 2
          = |(1 / 8 : ℝ) * clamp1 (sbBarX I s ω)| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
        _ = 1 / 64 := by norm_num
    have hG_shift_avg : ∀ j ≤ M, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G (t + j) ≤
        avgGrad + 1 / (512 * (I : ℝ) ^ 2) := fun j hj ↦ by
      have hsub : ∑ t ∈ Finset.range T, G (t + j) ≤
          ∑ s ∈ Finset.range T, G s + ∑ s ∈ Finset.Ico T (T + j), G s := by
        have himg : Finset.image (fun t ↦ t + j) (Finset.range T) ⊆ Finset.range (T + j) := by
          intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          rw [Finset.mem_range] at ht ⊢; omega
        have hsplit : Finset.range (T + j) = Finset.range T ∪ Finset.Ico T (T + j) := by
          ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range T) (Finset.Ico T (T + j)) := by
          rw [Finset.disjoint_left]; intro s h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        calc ∑ t ∈ Finset.range T, G (t + j)
            = ∑ s ∈ Finset.image (fun t ↦ t + j) (Finset.range T), G s := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
          _ ≤ ∑ s ∈ Finset.range (T + j), G s :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun s _ _ ↦ hG_nn s
          _ = ∑ s ∈ Finset.range T, G s + ∑ s ∈ Finset.Ico T (T + j), G s := by
              rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ s ∈ Finset.Ico T (T + j), G s ≤ (M : ℝ) / 64 := by
        calc ∑ s ∈ Finset.Ico T (T + j), G s
            ≤ ∑ _s ∈ Finset.Ico T (T + j), (1 / 64 : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ hG_le64 s
          _ = ((T + j - T : ℕ) : ℝ) * (1 / 64 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (M : ℝ) / 64 := by
              have : ((T + j - T : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : T + j - T ≤ M)
              linarith
      have htail_div : (T : ℝ)⁻¹ * ((M : ℝ) / 64) = 1 / (512 * (I : ℝ) ^ 2) := by
        dsimp [T, M]; push_cast; field_simp [hIreal.ne']; ring
      rw [havgGrad_eq]
      calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G (t + j)
          ≤ (T : ℝ)⁻¹ * (∑ s ∈ Finset.range T, G s + (M : ℝ) / 64) := by
            gcongr; linarith
        _ = (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, G s + 1 / (512 * (I : ℝ) ^ 2) := by
            rw [mul_add, htail_div]
    have hF_shift_avg : ∀ j ∈ Finset.range M, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F4 (t + j) ≤
        256 / (I : ℝ) ^ 2 := fun j hj ↦ by
      have hjM := Finset.mem_range.mp hj
      have himg : Finset.image (fun t ↦ t + j) (Finset.range T) ⊆ Finset.range (T + M) := by
        intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_range] at ht ⊢; omega
      have hle : ∑ t ∈ Finset.range T, F4 (t + j) ≤ ∑ s ∈ Finset.range (T + M), F4 s := by
        calc ∑ t ∈ Finset.range T, F4 (t + j)
            = ∑ s ∈ Finset.image (fun t ↦ t + j) (Finset.range T), F4 s := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
          _ ≤ ∑ s ∈ Finset.range (T + M), F4 s :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun s _ _ ↦ hF_nn s
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
      exact sbErr_avg_fourth_ext_le hI2
    have hsum_drift := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      sbErr_single_t_drift_le hI2 t
    change (∑ t ∈ Finset.range T, (1 / 32 : ℝ) * E t) ≤
        ∑ t ∈ Finset.range T, (8 * Real.sqrt (E t) * (Real.sqrt (G (t + M)) + Real.sqrt (G t)) +
          ∑ j ∈ Finset.range M, (η₀ / 8) *
            (24 * Real.sqrt (E t) * Real.sqrt (G (t + j)) +
              6 * Real.sqrt (E t) * Real.sqrt (F4 (t + j)))) at hsum_drift
    have hcs_shift : ∀ (u : ℕ → ℝ), (∀ s, 0 ≤ u s) →
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (u t) ≤
          Real.sqrt avgESq * Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) := fun u hu ↦ by
      have hcs := sum_sqrt_prod_le (Finset.range T) E u (fun t _ ↦ hE_nn t) (fun t _ ↦ hu t)
      calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (u t)
          ≤ (T : ℝ)⁻¹ * (Real.sqrt (∑ t ∈ Finset.range T, E t) *
              Real.sqrt (∑ t ∈ Finset.range T, u t)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Real.sqrt (T : ℝ)⁻¹ * Real.sqrt (∑ t ∈ Finset.range T, E t)) *
              (Real.sqrt (T : ℝ)⁻¹ * Real.sqrt (∑ t ∈ Finset.range T, u t)) := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
        _ = Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, E t) *
              Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) := by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have hG_sqrt_shift : ∀ j ≤ M,
        Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G (t + j)) ≤
          Real.sqrt avgGrad + 1 / (16 * (I : ℝ)) := fun j hj ↦ by
      have havg_nn : 0 ≤ avgGrad := by
        rw [havgGrad_eq]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hG_nn _)
      have h1 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G (t + j) ≤
          (Real.sqrt avgGrad + 1 / (16 * (I : ℝ))) ^ 2 := by
        calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G (t + j)
            ≤ avgGrad + 1 / (512 * (I : ℝ) ^ 2) := hG_shift_avg j hj
          _ ≤ avgGrad + 1 / (256 * (I : ℝ) ^ 2) := by gcongr; norm_num
          _ = (Real.sqrt avgGrad) ^ 2 + (1 / (16 * (I : ℝ))) ^ 2 := by
              rw [Real.sq_sqrt havg_nn]; ring
          _ ≤ (Real.sqrt avgGrad + 1 / (16 * (I : ℝ))) ^ 2 := by
              linarith [mul_nonneg (Real.sqrt_nonneg avgGrad)
                (by positivity : 0 ≤ 1 / (16 * (I : ℝ)))]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hT_drift := mul_le_mul_of_nonneg_left hsum_drift (by positivity : 0 ≤ (T : ℝ)⁻¹)
    rw [← Finset.mul_sum, mul_left_comm] at hT_drift
    change (1 / 32 : ℝ) * avgESq ≤ _ at hT_drift
    have hsplit : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (8 * Real.sqrt (E t) * (Real.sqrt (G (t + M)) + Real.sqrt (G t)) +
            ∑ j ∈ Finset.range M, (η₀ / 8) *
              (24 * Real.sqrt (E t) * Real.sqrt (G (t + j)) +
                6 * Real.sqrt (E t) * Real.sqrt (F4 (t + j)))) =
        8 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + M))) +
        8 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G t)) +
        ∑ j ∈ Finset.range M, (3 * η₀) *
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + j))) +
        ∑ j ∈ Finset.range M, (3 * η₀ / 4) *
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (F4 (t + j))) := by
      have hpt_eq : ∀ t,
          8 * Real.sqrt (E t) * (Real.sqrt (G (t + M)) + Real.sqrt (G t)) +
            ∑ j ∈ Finset.range M, (η₀ / 8) *
              (24 * Real.sqrt (E t) * Real.sqrt (G (t + j)) +
                6 * Real.sqrt (E t) * Real.sqrt (F4 (t + j))) =
          8 * (Real.sqrt (E t) * Real.sqrt (G (t + M))) +
            8 * (Real.sqrt (E t) * Real.sqrt (G t)) +
            (∑ j ∈ Finset.range M, (3 * η₀) * (Real.sqrt (E t) * Real.sqrt (G (t + j))) +
              ∑ j ∈ Finset.range M, (3 * η₀ / 4) * (Real.sqrt (E t) * Real.sqrt (F4 (t + j)))) := by
        intro t
        have hjsum : (∑ j ∈ Finset.range M, (η₀ / 8) *
            (24 * Real.sqrt (E t) * Real.sqrt (G (t + j)) +
              6 * Real.sqrt (E t) * Real.sqrt (F4 (t + j)))) =
            ∑ j ∈ Finset.range M, ((3 * η₀) * (Real.sqrt (E t) * Real.sqrt (G (t + j))) +
              (3 * η₀ / 4) * (Real.sqrt (E t) * Real.sqrt (F4 (t + j)))) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hjsum, Finset.sum_add_distrib]; ring
      simp_rw [hpt_eq, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range T) (t := Finset.range M),
        Finset.sum_comm (s := Finset.range T) (t := Finset.range M),
        mul_add, mul_add, mul_add]
      have h1 : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
          8 * (Real.sqrt (E t) * Real.sqrt (G (t + M)))) =
          8 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + M))) := by
        rw [← Finset.mul_sum]; ring
      have h2 : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
          8 * (Real.sqrt (E t) * Real.sqrt (G t))) =
          8 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G t)) := by
        rw [← Finset.mul_sum]; ring
      have h3 : (T : ℝ)⁻¹ * ∑ j ∈ Finset.range M,
          ∑ t ∈ Finset.range T, (3 * η₀) * (Real.sqrt (E t) * Real.sqrt (G (t + j))) =
          ∑ j ∈ Finset.range M, (3 * η₀) *
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + j))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm]
      have h4 : (T : ℝ)⁻¹ * ∑ j ∈ Finset.range M,
          ∑ t ∈ Finset.range T, (3 * η₀ / 4) * (Real.sqrt (E t) * Real.sqrt (F4 (t + j))) =
          ∑ j ∈ Finset.range M, (3 * η₀ / 4) *
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (F4 (t + j))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm]
      rw [h1, h2, h3, h4]; ring
    rw [hsplit] at hT_drift
    have hT1 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + M)) ≤
        Real.sqrt avgESq * (Real.sqrt avgGrad + 1 / (16 * (I : ℝ))) :=
      (hcs_shift (fun t ↦ G (t + M)) (fun _ ↦ hG_nn _)).trans
        (mul_le_mul_of_nonneg_left (hG_sqrt_shift M le_rfl) (Real.sqrt_nonneg _))
    have hT2 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G t) ≤
        Real.sqrt avgESq * Real.sqrt avgGrad := by
      simpa only [← havgGrad_eq] using hcs_shift G hG_nn
    have hT3 : ∑ j ∈ Finset.range M, (3 * η₀) *
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + j))) ≤
        (3 / 2 : ℝ) * (Real.sqrt avgESq * (Real.sqrt avgGrad + 1 / (16 * (I : ℝ)))) := by
      have hterm : ∀ j ∈ Finset.range M, (3 * η₀) *
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (G (t + j))) ≤
          (3 * η₀) * (Real.sqrt avgESq * (Real.sqrt avgGrad + 1 / (16 * (I : ℝ)))) := fun j hj ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (hcs_shift (fun t ↦ G (t + j)) (fun _ ↦ hG_nn _)).trans
          (mul_le_mul_of_nonneg_left (hG_sqrt_shift j (Finset.mem_range.mp hj).le)
            (Real.sqrt_nonneg _))
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hMη : (M : ℝ) * (3 * η₀) = 3 / 2 := by
        dsimp [M, η₀]; push_cast; field_simp [hIreal.ne']
      rw [← mul_assoc, hMη]
    have hT4 : ∑ j ∈ Finset.range M, (3 * η₀ / 4) *
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (F4 (t + j))) ≤
        (3 / 8 : ℝ) * (Real.sqrt avgESq * (16 / (I : ℝ))) := by
      have hterm : ∀ j ∈ Finset.range M, (3 * η₀ / 4) *
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (E t) * Real.sqrt (F4 (t + j))) ≤
          (3 * η₀ / 4) * (Real.sqrt avgESq * (16 / (I : ℝ))) := fun j hj ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (hcs_shift (fun t ↦ F4 (t + j)) (fun _ ↦ hF_nn _)).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        have hsq16 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F4 (t + j) ≤ (16 / (I : ℝ)) ^ 2 := by
          refine (hF_shift_avg j hj).trans_eq ?_; ring
        exact (Real.sqrt_le_sqrt hsq16).trans_eq (Real.sqrt_sq (by positivity))
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hMη : (M : ℝ) * (3 * η₀ / 4) = 3 / 8 := by
        dsimp [M, η₀]; push_cast; field_simp [hIreal.ne']; norm_num
      rw [← mul_assoc, hMη]
    have hcomb : (1 / 32 : ℝ) * avgESq ≤
        Real.sqrt avgESq * ((35 / 2 : ℝ) * Real.sqrt avgGrad + (211 / 32 : ℝ) / (I : ℝ)) := by
      have hrhs_id : 8 * (Real.sqrt avgESq * (Real.sqrt avgGrad + 1 / (16 * (I : ℝ)))) +
          8 * (Real.sqrt avgESq * Real.sqrt avgGrad) +
          (3 / 2 : ℝ) * (Real.sqrt avgESq * (Real.sqrt avgGrad + 1 / (16 * (I : ℝ)))) +
          (3 / 8 : ℝ) * (Real.sqrt avgESq * (16 / (I : ℝ))) =
          Real.sqrt avgESq * ((35 / 2 : ℝ) * Real.sqrt avgGrad + (211 / 32 : ℝ) / (I : ℝ)) := by
        ring
      linarith
    have hsqA_pos : 0 < Real.sqrt avgESq :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) havgESq_lb)
    have hdivA : (1 / 32 : ℝ) * Real.sqrt avgESq ≤
        (35 / 2 : ℝ) * Real.sqrt avgGrad + (211 / 32 : ℝ) / (I : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hsqA_pos
      calc Real.sqrt avgESq * ((1 / 32 : ℝ) * Real.sqrt avgESq)
          = (1 / 32 : ℝ) * (Real.sqrt avgESq * Real.sqrt avgESq) := by ring
        _ = (1 / 32 : ℝ) * avgESq := by
            rw [Real.mul_self_sqrt (lt_of_lt_of_le (by positivity) havgESq_lb).le]
        _ ≤ _ := hcomb
    have hsqA_lb : 1 / (64 * Real.sqrt (I : ℝ)) ≤ Real.sqrt avgESq := by
      have h1 : (1 / (64 * Real.sqrt (I : ℝ))) ^ 2 ≤ avgESq := by
        calc (1 / (64 * Real.sqrt (I : ℝ))) ^ 2
            = 1 / (4096 * Real.sqrt (I : ℝ) ^ 2) := by ring
          _ = 1 / (4096 * (I : ℝ)) := by rw [Real.sq_sqrt hIreal.le]
          _ ≤ avgESq := havgESq_lb
      exact (Real.sqrt_le_sqrt h1).trans_eq' (Real.sqrt_sq (by positivity))
    have hI_sqrt_ge : (10 ^ 5 : ℝ) ≤ Real.sqrt (I : ℝ) := by
      have h1 : ((10 ^ 5 : ℝ) ^ 2) ≤ (I : ℝ) := by
        have hnat : (10 ^ 10 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
        linarith
      exact (Real.sqrt_le_sqrt h1).trans_eq' (Real.sqrt_sq (by positivity))
    have htail_I : (211 / 32 : ℝ) / (I : ℝ) ≤ 1 / (4096 * Real.sqrt (I : ℝ)) := by
      have hIeq : (I : ℝ) = Real.sqrt (I : ℝ) * Real.sqrt (I : ℝ) :=
        (Real.mul_self_sqrt hIreal.le).symm
      conv_lhs => rw [hIeq]
      rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hIreal) (Real.sqrt_pos.mpr hIreal))
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr hIreal))]
      have : (211 / 32 : ℝ) * 4096 ≤ Real.sqrt (I : ℝ) := by linarith
      nlinarith [Real.sqrt_pos.mpr hIreal]
    have hsqG_lb : 1 / (73728 * Real.sqrt (I : ℝ)) ≤ Real.sqrt avgGrad := by
      have h1 : 1 / (4096 * Real.sqrt (I : ℝ)) ≤ 18 * Real.sqrt avgGrad := by
        have h2048_sub : (1 : ℝ) / (2048 * Real.sqrt (I : ℝ)) - 1 / (4096 * Real.sqrt (I : ℝ)) =
            1 / (4096 * Real.sqrt (I : ℝ)) := by ring
        have h32 : (1 / 32 : ℝ) * (1 / (64 * Real.sqrt (I : ℝ))) =
            1 / (2048 * Real.sqrt (I : ℝ)) := by ring
        have h18 : (35 / 2 : ℝ) * Real.sqrt avgGrad ≤ 18 * Real.sqrt avgGrad := by
          linarith [Real.sqrt_nonneg avgGrad]
        linarith
      calc 1 / (73728 * Real.sqrt (I : ℝ))
          = (1 / 18 : ℝ) * (1 / (4096 * Real.sqrt (I : ℝ))) := by ring
        _ ≤ (1 / 18 : ℝ) * (18 * Real.sqrt avgGrad) := by gcongr
        _ = Real.sqrt avgGrad := by ring
    have havgGrad_nn : 0 ≤ avgGrad := by
      rw [havgGrad_eq]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hG_nn _)
    have hgrad_sq : (1 / (73728 * Real.sqrt (I : ℝ))) ^ 2 ≤ avgGrad := by
      calc (1 / (73728 * Real.sqrt (I : ℝ))) ^ 2 ≤ Real.sqrt avgGrad ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsqG_lb 2
        _ = avgGrad := Real.sq_sqrt havgGrad_nn
    refine le_trans ?_ hgrad_sq
    rw [div_pow, mul_pow, Real.sq_sqrt hIreal.le, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    gcongr <;> norm_num

/-! ## Section 3: Public Counterexamples to Theorem 5.1 and Corollaries 1–2 -/

private lemma syncBlowup_thresh_le {I : ℕ} (hI : 100 ≤ I) :
    max (fedDROHorizonThresh 1 2 I (1 / 8) (1 / 100) (1 / 100) (1 / 8) 2)
      (fedDROBetaThresh 1 2 2 (1 / 8)) ≤ ((8 * I ^ 4 : ℕ) : ℝ) := by
  rw [fedDROHorizonThresh_def, fedDROBetaThresh_def, phiSmoothConst_def, repairedCBeta_def]
  have hIreal : (100 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  have hI2 : (10 ^ 4 : ℝ) ≤ (I : ℝ) ^ 2 := by nlinarith
  have hI4 : (10 ^ 8 : ℝ) ≤ (I : ℝ) ^ 4 := by nlinarith
  have hmax24 : max ((2 : ℝ) ^ 2) ((2 : ℝ) ^ 4) = 16 := by norm_num
  rw [hmax24]
  push_cast
  refine max_le (max_le ?_ (max_le ?_ ?_)) ?_ <;> norm_num <;> nlinarith

private lemma syncBlowup_eta_eq {I : ℕ} (hI : 1 ≤ I) :
    Real.sqrt (((1 * 2 : ℕ) : ℝ) / ((8 * I ^ 4 : ℕ) : ℝ)) = 1 / (2 * (I : ℝ) ^ 2) := by
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hid : ((1 * 2 : ℕ) : ℝ) / ((8 * I ^ 4 : ℕ) : ℝ) = (1 / (2 * (I : ℝ) ^ 2)) ^ 2 := by
    push_cast; field_simp [hIpos.ne']; ring
  rw [hid, Real.sqrt_sq (by positivity)]

private lemma syncBlowup_cBeta_eq : repairedCBeta 2 (1 / 8) = 1 := by
  rw [repairedCBeta_def]
  have hmax24 : max ((2 : ℝ) ^ 2) ((2 : ℝ) ^ 4) = 16 := by norm_num
  rw [hmax24]; norm_num

private lemma syncBlowup_I_le_rpow {I : ℕ} (hI : 1 ≤ I) :
    (I : ℝ) = ((8 * I ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (((1 * 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hnum : ((8 * I ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
      (8 : ℝ) ^ (1 / 4 : ℝ) * (I : ℝ) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (I : ℝ) 4,
      ← Real.rpow_mul hIpos.le]
    norm_num
  have hden : (((1 * 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) = (8 : ℝ) ^ (1 / 4 : ℝ) := by
    norm_num
    rw [show (3 / 4 : ℝ) = (3 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.rpow_mul (by norm_num)]
    norm_num
  rw [hnum, hden, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']

private lemma syncBlowup_Mnum_lt :
    2 * (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG (0 : ℝ^1) - 0 +
          ‖(0 : ℝ^1) - globalInnerObj syncBlowupG (0 : ℝ^1)‖ ^ 2) +
        fedDROConstSigmaH (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * (1 / 100) ^ 2 +
        fedDROConstSigmaG (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * 1 ^ 2 +
        fedDROConstDeltaH (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * 1 ^ 2 +
        fedDROConstDeltaG (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * (1 / 100) ^ 2 < 1000 := by
  have h0_obj : fedCompositeObj syncBlowupH syncBlowupF syncBlowupG (0 : ℝ^1) = 0 := by
    rw [fedCompositeObj_syncBlowup_eq, syncBlowupF_def, huber1_def]; simp
  have hg0 : globalInnerObj syncBlowupG (0 : ℝ^1) = 0 := by
    rw [globalInnerObj_def, show (fun k : Fin 2 ↦ syncBlowupG k (0 : ℝ^1)) = fun _ ↦ (0 : ℝ^1)
      from funext fun k ↦ by ext i; simp [syncBlowupG_def]]
    exact clientAverage_const Nat.two_pos (0 : ℝ^1)
  rw [h0_obj, hg0, sub_self, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero,
    zero_add, fedDROConstSigmaH_of_one_le_bg (by norm_num),
    fedDROConstSigmaG_of_one_le_bg (by norm_num),
    fedDROConstDeltaH_of_one_le_bg (by norm_num),
    fedDROConstDeltaG_of_one_le_bg (by norm_num),
    phiSmoothConst_def]
  norm_num

private lemma syncBlowup_not_eps_at_I {I : ℕ} (hI : 10 ^ 13 ≤ I) :
    let T : ℕ := 8 * I ^ 4
    let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 2 : ℕ) : ℝ) / (T : ℝ))
    let β : ℕ → ℝ := fun r ↦ repairedCBeta 2 (1 / 8) * η r
    let rhs :=
      (2 * (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG (0 : ℝ^1) - 0 +
            ‖(0 : ℝ^1) - globalInnerObj syncBlowupG (0 : ℝ^1)‖ ^ 2) +
          fedDROConstSigmaH (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * (1 / 100) ^ 2 +
          fedDROConstSigmaG (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * 1 ^ 2 +
          fedDROConstDeltaH (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * 1 ^ 2 +
          fedDROConstDeltaG (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * (1 / 100) ^ 2) /
        Real.sqrt (((1 * 2 : ℕ) : ℝ) * (T : ℝ))
    ∀ (hT : 0 < T),
      ¬ IsEpsStationaryPoint
        ((fedDROHistMeasure 1 1 sbMuH sbMuG T).prod (uniformFinMeasure T hT))
        (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
        (fedDRORandomOutput syncBlowupF syncBlowupGradHStoch syncBlowupGStoch syncBlowupAdjJacGStoch
          η β I 0 0 T) rhs := by
  intro T η β rhs hT hstat
  have hI10 : 10 ^ 10 ≤ I := le_trans (by decide) hI
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hη_eq : η = fun _ ↦ 1 / (2 * (I : ℝ) ^ 2) := by
    ext _; dsimp [η]; exact syncBlowup_eta_eq hIpos
  have hβ_eq : β = fun _ ↦ 1 / (2 * (I : ℝ) ^ 2) := by
    ext r; simp only [β, syncBlowup_cBeta_eq, one_mul]; exact syncBlowup_eta_eq hIpos
  have hstat_int : (∫ q, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
        (fedDRORandomOutput syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
          syncBlowupAdjJacGStoch η β I 0 0 T q)‖ ^ 2
      ∂((fedDROHistMeasure 1 1 sbMuH sbMuG T).prod (uniformFinMeasure T hT))) ≤ rhs :=
    (isEpsStationaryPoint_iff _ _ _ _).mp hstat |>.2
  rw [integral_norm_gradient_fedDRORandomOutput (μ_h := sbMuH) (μ_g := sbMuG)
      (by simpa [sbMuG_def] using stochLipAssump_syncBlowup)
      (by simpa [sbMuH_def, sbMuG_def] using boundedVarAssump_syncBlowup)
      Nat.two_pos hT,
    hη_eq, hβ_eq] at hstat_int
  have hlb := syncBlowup_avgGradSq_lb hI10
  have hden : Real.sqrt (((1 * 2 : ℕ) : ℝ) * (T : ℝ)) = 4 * (I : ℝ) ^ 2 := by
    have : ((1 * 2 : ℕ) : ℝ) * (T : ℝ) = (4 * (I : ℝ) ^ 2) ^ 2 := by
      dsimp [T]; push_cast; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hrhs_lt : rhs < (1 / (10 ^ 10 : ℝ)) / (I : ℝ) := by
    have hM := syncBlowup_Mnum_lt
    have hI13 : (10 ^ 13 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
    have hrhs1 : rhs < 1000 / (4 * (I : ℝ) ^ 2) := by
      dsimp only [rhs]; rw [hden]
      exact div_lt_div_of_pos_right hM (by positivity)
    have hrhs2 : 1000 / (4 * (I : ℝ) ^ 2) ≤ (1 / (10 ^ 10 : ℝ)) / (I : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  linarith

/-- Refutation of Theorem 5.1, Theorem F.1, Corollary 1, and Corollary 3 without
`IsStateIndepInnerNoise`: even with $B_g = 2 \ge 1$, $0 < \beta \le 1$, and
$T \ge \max(T_{\mathrm{th}}, T_\beta)$, the claimed $\mathcal{O}(1/\sqrt{|b|KT})$
stationary-point bound fails strictly for all sufficiently large $I$ with $T = 8 I^4$ (for which
$I = \lfloor T^{1/4} / (|b|K)^{3/4} \rfloor$). -/
theorem fedDRO_thm5_and_cor1_false_without_stateIndep :
    ∃ (K d d_g b : ℕ) (Ω_h Ω_g : Type) (_ : MeasurableSpace Ω_h) (_ : MeasurableSpace Ω_g)
      (μ_h : Fin K → Measure Ω_h) (μ_g : Fin K → Measure Ω_g)
      (_ : ∀ k, IsProbabilityMeasure (μ_h k)) (_ : ∀ k, IsProbabilityMeasure (μ_g k))
      (h : Fin K → ℝ^d → ℝ) (f : ℝ^d_g → ℝ) (g : Fin K → ℝ^d → ℝ^d_g)
      (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d) (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g)
      (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d))
      (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g Φ_low : ℝ) (x₀ : ℝ^d) (y₀ : ℝ^d_g) (I₀ : ℕ),
      0 < K ∧ 0 < b ∧ 1 ≤ B_g ∧
        StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g ∧
        BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g ∧
        BoundedHeteroAssump h g Δ_h Δ_g ∧
        (∀ x, Φ_low ≤ fedCompositeObj h f g x) ∧
        ∀ I : ℕ, I₀ ≤ I →
          let T : ℕ := 8 * I ^ 4
          let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ))
          let β : ℕ → ℝ := fun r ↦ repairedCBeta B_g L_f * η r
          let rhs :=
            (2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
              fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
              fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
              fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
              fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2) /
            Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))
          ∃ (hT : 0 < T),
            1 ≤ I ∧
            (I : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ∧
            max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
              (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ) ∧
            (∀ r, 0 < β r ∧ β r ≤ 1) ∧
            ¬ IsEpsStationaryPoint
              ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
              (fedCompositeObj h f g)
              (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) rhs := by
  refine ⟨2, 1, 1, 1, Unit, Bool, inferInstance, inferInstance, sbMuH, sbMuG,
    fun _ ↦ by rw [sbMuH_def]; infer_instance, fun _ ↦ by rw [sbMuG_def]; infer_instance,
    syncBlowupH, syncBlowupF, syncBlowupG, syncBlowupGradHStoch, syncBlowupGStoch,
    syncBlowupAdjJacGStoch, 1 / 8, 1 / 100, 1 / 100, 1 / 8, 2, 1 / 100, 1, 1, 1 / 100, 0,
    0, 0, 10 ^ 13, Nat.two_pos, Nat.one_pos, by norm_num,
    by simpa [sbMuG_def] using stochLipAssump_syncBlowup,
    by simpa [sbMuH_def, sbMuG_def] using boundedVarAssump_syncBlowup,
    boundedHeteroAssump_syncBlowup, fedCompositeObj_syncBlowup_nonneg, fun I hI ↦ ?_⟩
  intro T η β rhs
  have hI1 : 1 ≤ I := le_trans (by decide) hI
  have hI100 : 100 ≤ I := le_trans (by decide) hI
  have hT : 0 < T := by positivity
  refine ⟨hT, hI1, (syncBlowup_I_le_rpow hI1).le, syncBlowup_thresh_le hI100, fun r ↦ ?_,
    syncBlowup_not_eps_at_I hI hT⟩
  dsimp only [β, η]; rw [syncBlowup_cBeta_eq, one_mul, syncBlowup_eta_eq hI1]
  have hIreal : (1 : ℝ) ≤ I := by exact_mod_cast hI1
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; nlinarith

/-- Refutation of Corollary 2's $\mathcal{O}(\epsilon^{-3/2})$ communication-complexity claim
without `IsStateIndepInnerNoise`: even with $B_g = 2 \ge 1$, $0 < \beta \le 1$, and
$T \ge \max(T_{\mathrm{th}}, T_\beta)$, for arbitrarily small $\epsilon > 0$, choosing
$T = \lceil M_{\mathrm{num}}^2 / (|b| K \epsilon^2) \rceil$ and
$I = \lfloor T^{1/4} / (|b| K)^{3/4} \rfloor$ violates $\epsilon$-stationarity. -/
theorem fedDRO_complexity_false_without_stateIndep :
    ∃ (K d d_g b : ℕ) (Ω_h Ω_g : Type) (_ : MeasurableSpace Ω_h) (_ : MeasurableSpace Ω_g)
      (μ_h : Fin K → Measure Ω_h) (μ_g : Fin K → Measure Ω_g)
      (_ : ∀ k, IsProbabilityMeasure (μ_h k)) (_ : ∀ k, IsProbabilityMeasure (μ_g k))
      (h : Fin K → ℝ^d → ℝ) (f : ℝ^d_g → ℝ) (g : Fin K → ℝ^d → ℝ^d_g)
      (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d) (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g)
      (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d))
      (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g Φ_low : ℝ) (x₀ : ℝ^d) (y₀ : ℝ^d_g),
      0 < K ∧ 0 < b ∧ 1 ≤ B_g ∧
        StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g ∧
        BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g ∧
        BoundedHeteroAssump h g Δ_h Δ_g ∧
        (∀ x, Φ_low ≤ fedCompositeObj h f g x) ∧
        let M_num :=
          2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
            fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
            fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
            fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
            fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2
        ∀ ε₀ > 0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
          let T := Nat.ceil (M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2))
          let I := Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
          let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ))
          let β : ℕ → ℝ := fun r ↦ repairedCBeta B_g L_f * η r
          ∃ (hT : 0 < T), 1 ≤ I ∧
            max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
              (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ) ∧
            (∀ r, 0 < β r ∧ β r ≤ 1) ∧
            ¬ IsEpsStationaryPoint
              ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
              (fedCompositeObj h f g)
              (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) ε := by
  have hSLip : StochLipAssump sbMuG syncBlowupH syncBlowupF syncBlowupG syncBlowupGStoch
      (1 / 8) (1 / 100) (1 / 100) (1 / 8) 2 := by
    simpa [sbMuG_def] using stochLipAssump_syncBlowup
  have hVar : BoundedVarAssump sbMuH sbMuG syncBlowupH syncBlowupG syncBlowupGradHStoch
      syncBlowupGStoch syncBlowupAdjJacGStoch (1 / 100) 1 := by
    simpa [sbMuH_def, sbMuG_def] using boundedVarAssump_syncBlowup
  refine ⟨2, 1, 1, 1, Unit, Bool, inferInstance, inferInstance, sbMuH, sbMuG,
    fun _ ↦ by rw [sbMuH_def]; infer_instance, fun _ ↦ by rw [sbMuG_def]; infer_instance,
    syncBlowupH, syncBlowupF, syncBlowupG, syncBlowupGradHStoch, syncBlowupGStoch,
    syncBlowupAdjJacGStoch, 1 / 8, 1 / 100, 1 / 100, 1 / 8, 2, 1 / 100, 1, 1, 1 / 100, 0,
    0, 0, Nat.two_pos, Nat.one_pos, by norm_num, hSLip, hVar,
    boundedHeteroAssump_syncBlowup, fedCompositeObj_syncBlowup_nonneg, ?_⟩
  intro M_num ε₀ hε₀
  have hM_pos : 0 < M_num := by
    have h1 := fedDROConstSigmaH_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (L_h := 1 / 100) (B_f := 1 / 8) (L_g := 1 / 100) (B_g := 2) (L_f := 1 / 8)
    have h2 := fedDROConstSigmaG_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (L_h := 1 / 100) (B_f := 1 / 8) (L_g := 1 / 100) (B_g := 2) (L_f := 1 / 8)
    have h3 := fedDROConstDeltaH_pos (by norm_num) (1 / 8) (1 / 100) (by norm_num) (1 / 8)
      (L_h := 1 / 100) (B_g := 2)
    have h4 := fedDROConstDeltaG_pos (by norm_num) (by norm_num) (1 / 100) (by norm_num) (1 / 8)
      (L_h := 1 / 100) (B_f := 1 / 8) (B_g := 2)
    have h5 := sub_nonneg.mpr (fedCompositeObj_syncBlowup_nonneg (0 : ℝ^1))
    dsimp only [M_num]; positivity
  let I : ℕ := max (10 ^ 13) (Nat.ceil (M_num / (4 * ε₀)))
  have hI13 : 10 ^ 13 ≤ I := le_max_left _ _
  have hI100 : 100 ≤ I := le_trans (by decide) hI13
  have hI1 : 1 ≤ I := le_trans (by decide) hI13
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI1
  have hI_ge_M : M_num / (4 * ε₀) ≤ (I : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (10 ^ 13) (Nat.ceil (M_num / (4 * ε₀))))
  let ε : ℝ := M_num / (4 * (I : ℝ) ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ ε₀ := by
    have hI_one : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI1
    have hsq : (I : ℝ) ≤ (I : ℝ) ^ 2 := by nlinarith
    have h4 : M_num / (4 * (I : ℝ)) ≤ ε₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : 0 < 4 * ε₀)).mp hI_ge_M
      linarith
    calc ε = M_num / (4 * (I : ℝ) ^ 2) := rfl
      _ ≤ M_num / (4 * (I : ℝ)) :=
          div_le_div_of_nonneg_left hM_pos.le (by positivity) (by nlinarith)
      _ ≤ ε₀ := h4
  refine ⟨ε, hε_pos, hε_le, ?_⟩
  intro T I' η β
  have hratio : M_num ^ 2 / (((1 * 2 : ℕ) : ℝ) * ε ^ 2) = ((8 * I ^ 4 : ℕ) : ℝ) := by
    dsimp [ε]; push_cast; field_simp [hIpos.ne', hM_pos.ne']; ring
  have hT_eq : T = 8 * I ^ 4 := by
    dsimp [T]
    have hr := hratio
    simp only [Nat.one_mul, Nat.cast_ofNat] at hr
    rw [hr, Nat.ceil_natCast]
  have hI_eq : I' = I := by
    dsimp [I']
    have hi := syncBlowup_I_le_rpow hI1
    simp only [Nat.one_mul, Nat.cast_ofNat] at hi
    rw [hT_eq, ← hi, Nat.floor_natCast]
  have hTpos : 0 < T := by rw [hT_eq]; positivity
  have hThresh : max (fedDROHorizonThresh 1 2 I' (1 / 8) (1 / 100) (1 / 100) (1 / 8) 2)
      (fedDROBetaThresh 1 2 2 (1 / 8)) ≤ (T : ℝ) := by
    rw [hI_eq, hT_eq]
    exact syncBlowup_thresh_le hI100
  have hBeta : ∀ r, 0 < β r ∧ β r ≤ 1 := fun r ↦ by
    dsimp only [β, η]
    rw [hT_eq, syncBlowup_cBeta_eq, one_mul, syncBlowup_eta_eq hI1]
    have hIreal : (1 : ℝ) ≤ I := by exact_mod_cast hI1
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; nlinarith
  refine ⟨hTpos, by rw [hI_eq]; exact hI1, hThresh, hBeta, ?_⟩
  have hnot := syncBlowup_not_eps_at_I hI13 (by positivity : 0 < 8 * I ^ 4)
  have hrhs_eq : (2 * (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG (0 : ℝ^1) - 0 +
          ‖(0 : ℝ^1) - globalInnerObj syncBlowupG (0 : ℝ^1)‖ ^ 2) +
        fedDROConstSigmaH (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * (1 / 100) ^ 2 +
        fedDROConstSigmaG (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * 1 ^ 2 +
        fedDROConstDeltaH (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * 1 ^ 2 +
        fedDROConstDeltaG (1 / 100) (1 / 8) (1 / 100) 2 (1 / 8) * (1 / 100) ^ 2) /
      Real.sqrt (((1 * 2 : ℕ) : ℝ) * ((8 * I ^ 4 : ℕ) : ℝ)) = ε := by
    have hden : Real.sqrt (((1 * 2 : ℕ) : ℝ) * ((8 * I ^ 4 : ℕ) : ℝ)) = 4 * (I : ℝ) ^ 2 := by
      have : ((1 * 2 : ℕ) : ℝ) * ((8 * I ^ 4 : ℕ) : ℝ) = (4 * (I : ℝ) ^ 2) ^ 2 := by
        push_cast; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hden]
  have hfinal : ∀ n (hn : 0 < n), n = 8 * I ^ 4 →
      ¬ IsEpsStationaryPoint ((sbHist_ n).prod (uniformFinMeasure n hn))
        (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
        (fedDRORandomOutput syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
          syncBlowupAdjJacGStoch η β I' 0 0 n) ε := by
    rintro _ hn rfl
    rw [hI_eq]
    have hη_eq' : η = fun _ ↦ Real.sqrt (((1 * 2 : ℕ) : ℝ) / ((8 * I ^ 4 : ℕ) : ℝ)) := by
      ext _; dsimp [η]; rw [hT_eq]
    dsimp only [β]
    rw [hη_eq']
    rwa [hrhs_eq] at hnot
  exact hfinal T hTpos hT_eq

end SyncBlowupCounterexample

end Papers.arxiv_2311_12652
