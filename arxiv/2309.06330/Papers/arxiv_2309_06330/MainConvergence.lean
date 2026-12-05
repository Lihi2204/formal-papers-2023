module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Decentralized
   Constraint-Coupled Optimization with Inexact Oracle", arXiv:2309.06330,
   https://arxiv.org/abs/2309.06330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06330.AlgorithmAndAGD
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Spectral-Radius Bound and Linear Convergence (`Theorem main_theorem`)

Formalizes the Perron-root upper bound `ρ(M) < iddgtRate W A μ l β < 1` via an explicit
strictly positive sub-eigenvector `M *ᵥ v < iddgtRate • v` (valid for all `σ ∈ [0, 1)`, including
reducible `σ = 0`), the geometric LMI convergence bound, the repaired `Theorem main_theorem`
(`iDDGT.tex:782-795`, proof `797-870`), and the end-to-end AGD-coupled convergence corollary
`main_theorem_agd`.

## Main declarations

* `iddgtRate`, `iddgtConvRate`, `dualAscentRate_eq_of_lt`, `iddgtRate_mem_Ioo`.
* `perronRoot_iddgtMatrix_lt`.
* `main_theorem`, `main_theorem_agd`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. Convergence Rate Quantities and Spectral-Radius Upper Bound -/

section RateAndSpectralRadius

/-- Inner Perron-root upper bound `x̂` (`iDDGT.tex:851`):
`max (1 - β σ_min(A)^2 / (2 n l), σ + 4 √(β σ_max(boldA)^4 n l / (σ_min(A)^2 μ^2)))`. -/
def iddgtRate {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) : ℝ :=
  max (1 - β * sigmaMinA A ^ 2 / (2 * n * lMax l))
    (consensusCoeff W +
      4 * Real.sqrt (β * sigmaMaxBoldA A ^ 4 * n * lMax l / (sigmaMinA A ^ 2 * muMin μ ^ 2)))

theorem iddgtRate_def {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) :
    iddgtRate W A μ l β =
      max (1 - β * sigmaMinA A ^ 2 / (2 * n * lMax l))
        (consensusCoeff W +
          4 * Real.sqrt
            (β * sigmaMaxBoldA A ^ 4 * n * lMax l / (sigmaMinA A ^ 2 * muMin μ ^ 2))) := by
  unfold iddgtRate; rfl

/-- Overall linear convergence rate `θ = max (x̂, γ)` in `Theorem main_theorem`
(`iDDGT.tex:794`). -/
def iddgtConvRate {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β γ : ℝ) : ℝ :=
  max (iddgtRate W A μ l β) γ

theorem iddgtConvRate_def {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β γ : ℝ) :
    iddgtConvRate W A μ l β γ = max (iddgtRate W A μ l β) γ := by
  unfold iddgtConvRate; rfl

variable {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
  {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
  {μ l : Fin n → ℝ}

theorem dualAscentRate_eq_of_lt
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (hA : globalCouplingCLM A ≠ 0)
    {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < muMin μ / sigmaMaxBoldA A ^ 2) :
    dualAscentRate A μ l (β / n) = 1 - β * sigmaMinA A ^ 2 / (n * lMax l) ∧
      dualAscentRate A μ l (β / n) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμm_pos : 0 < muMin μ := muMin_pos h
  have hlM_pos : 0 < lMax l := lMax_pos h
  have hsA_pos : 0 < sigmaMaxA A := sigmaMaxA_pos_of_ne_zero hA
  have huA_pos : 0 < sigmaMinA A := (sigmaMinA_pos_iff A).mpr hA
  have hsbA_pos : 0 < sigmaMaxBoldA A := sigmaMaxBoldA_pos_of_ne_zero hA
  have hAsb : sigmaMaxA A ^ 2 ≤ n * sigmaMaxBoldA A ^ 2 := by
    have h1 := pow_le_pow_left₀ (sigmaMaxA_nonneg A) (sigmaMaxA_le_sqrt_mul_sigmaMaxBoldA A) 2
    rwa [mul_pow, Real.sq_sqrt hn_pos.le] at h1
  have hu_le : sigmaMinA A ^ 2 / lMax l ≤ sigmaMaxA A ^ 2 / muMin μ :=
    div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (sigmaMinA_nonneg A) (sigmaMinA_le_sigmaMaxA A) 2)
      hμm_pos (muMin_le_lMax h)
  have hβ_sb : β * sigmaMaxBoldA A ^ 2 < muMin μ :=
    (lt_div_iff₀ (sq_pos_of_pos hsbA_pos)).mp hβ_lt
  have hL_lt : (β / n) * (sigmaMaxA A ^ 2 / muMin μ) < 1 := by
    have h1 : (β / n) * (sigmaMaxA A ^ 2 / muMin μ) ≤
        (β / n) * ((n * sigmaMaxBoldA A ^ 2) / muMin μ) := by
      gcongr
    have h2 : (β / n) * ((n * sigmaMaxBoldA A ^ 2) / muMin μ) =
        (β * sigmaMaxBoldA A ^ 2) / muMin μ := by
      field_simp [hn_pos.ne', hμm_pos.ne']
    have h3 : (β * sigmaMaxBoldA A ^ 2) / muMin μ < 1 := (div_lt_one hμm_pos).mpr hβ_sb
    linarith
  have hμ_pos : 0 < (β / n) * (sigmaMinA A ^ 2 / lMax l) := by positivity
  have hμ_le_L : (β / n) * (sigmaMinA A ^ 2 / lMax l) ≤ (β / n) * (sigmaMaxA A ^ 2 / muMin μ) :=
    mul_le_mul_of_nonneg_left hu_le (by positivity)
  have hL_pos_term : 0 < 1 - (β / n) * (sigmaMaxA A ^ 2 / muMin μ) := by linarith
  have hμ_pos_term : 0 < 1 - (β / n) * (sigmaMinA A ^ 2 / lMax l) := by linarith
  have hrate_eq : dualAscentRate A μ l (β / n) = 1 - β * sigmaMinA A ^ 2 / (n * lMax l) := by
    rw [dualAscentRate_def, abs_of_pos hL_pos_term, abs_of_pos hμ_pos_term]
    have hmax : max (1 - (β / n) * (sigmaMaxA A ^ 2 / muMin μ))
        (1 - (β / n) * (sigmaMinA A ^ 2 / lMax l)) =
        1 - (β / n) * (sigmaMinA A ^ 2 / lMax l) := max_eq_right (by linarith)
    rw [hmax]
    ring
  refine ⟨hrate_eq, ?_⟩
  rw [hrate_eq]
  have heq : β * sigmaMinA A ^ 2 / (n * lMax l) = (β / n) * (sigmaMinA A ^ 2 / lMax l) := by
    ring
  rw [heq]
  exact ⟨hμ_pos_term, by linarith⟩

omit [∀ i, NeZero (d i)] in
theorem iddgtRate_mem_Ioo
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ} (hA : globalCouplingCLM A ≠ 0)
    {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * n * lMax l))) :
    iddgtRate W A μ l β ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμm_pos : 0 < muMin μ := muMin_pos h
  have hlM_pos : 0 < lMax l := lMax_pos h
  have huA_pos : 0 < sigmaMinA A := (sigmaMinA_pos_iff A).mpr hA
  have hsbA_pos : 0 < sigmaMaxBoldA A := sigmaMaxBoldA_pos_of_ne_zero hA
  have hσ_mem := consensusCoeff_mem_Ico hW
  have hσ0 : 0 ≤ consensusCoeff W := hσ_mem.1
  have hσ1 : consensusCoeff W < 1 := hσ_mem.2
  have hβ2 : β < (1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
      (16 * sigmaMaxBoldA A ^ 4 * n * lMax l) := (lt_min_iff.mp hβ_lt).2
  set rad := β * sigmaMaxBoldA A ^ 4 * n * lMax l / (sigmaMinA A ^ 2 * muMin μ ^ 2)
  have hrad_pos : 0 < rad := by positivity
  have hrad_lt : 16 * rad < (1 - consensusCoeff W) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at hβ2
    have hid : 16 * rad * (sigmaMinA A ^ 2 * muMin μ ^ 2) =
        (β * (16 * sigmaMaxBoldA A ^ 4 * n * lMax l)) := by
      dsimp only [rad]
      field_simp [huA_pos.ne', hμm_pos.ne']
    have hmul : 16 * rad * (sigmaMinA A ^ 2 * muMin μ ^ 2) <
        (1 - consensusCoeff W) ^ 2 * (sigmaMinA A ^ 2 * muMin μ ^ 2) := by
      rw [hid]; linarith
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have h4sqrt_lt : 4 * Real.sqrt rad < 1 - consensusCoeff W := by
    have hsq : (4 * Real.sqrt rad) ^ 2 < (1 - consensusCoeff W) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (sub_pos.mpr hσ1).le hsq
  have h4sqrt_pos : 0 < 4 * Real.sqrt rad := by positivity
  have h2_lt_1 : consensusCoeff W + 4 * Real.sqrt rad < 1 := by linarith
  have h1_lt_1 : 1 - β * sigmaMinA A ^ 2 / (2 * n * lMax l) < 1 := by
    have : 0 < β * sigmaMinA A ^ 2 / (2 * n * lMax l) := by positivity
    linarith
  rw [iddgtRate_def]
  refine ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt h1_lt_1 h2_lt_1⟩

private lemma exists_pos_subeigenvector_real
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    {σ sA uA sbA μm lM β ν xHat n_real : ℝ}
    (hn_pos : 0 < n_real) (hμm_pos : 0 < μm) (hlM_pos : 0 < lM)
    (huA_pos : 0 < uA) (hβ0 : 0 < β)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hsA_le : sA ≤ Real.sqrt n_real * sbA)
    (hu_le_sA : uA ≤ sA) (hμ_le_l : μm ≤ lM)
    (hβ2 : β < (1 - σ) ^ 2 * uA ^ 2 * μm ^ 2 / (16 * sbA ^ 4 * n_real * lM))
    (hν_eq : ν = 1 - β * uA ^ 2 / (n_real * lM))
    (hxHat_mem : xHat ∈ Set.Ioo (0 : ℝ) 1)
    (hxHat_left : 1 - β * uA ^ 2 / (2 * n_real * lM) ≤ xHat)
    (hxHat_right : σ + 4 * Real.sqrt (β * sbA ^ 4 * n_real * lM / (uA ^ 2 * μm ^ 2)) ≤ xHat)
    (hM0 : ∀ v : Fin 4 → ℝ, (M *ᵥ v) 0 = σ * v 0 + (sbA ^ 2 / μm) * v 2)
    (hM1 : ∀ v : Fin 4 → ℝ, (M *ᵥ v) 1 =
      β * σ ^ 2 * v 0 + σ * v 1 + (β * σ * sbA ^ 2 / μm) * v 2)
    (hM2 : ∀ v : Fin 4 → ℝ, (M *ᵥ v) 2 =
      β * σ * v 0 + (1 + σ + β * sA * sbA / (Real.sqrt n_real * μm)) * v 1 +
        (β * sbA ^ 2 / μm) * v 2 + (β * sA ^ 2 / (n_real * μm)) * v 3)
    (hM3 : ∀ v : Fin 4 → ℝ, (M *ᵥ v) 3 =
      (β * sA * sbA / (Real.sqrt n_real * μm)) * v 1 + ν * v 3) :
    ∃ v : Fin 4 → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (M *ᵥ v) i < xHat * v i := by
  have hsqrtn_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr hn_pos
  have hsA_pos : 0 < sA := huA_pos.trans_le hu_le_sA
  have hsbA_pos : 0 < sbA := pos_of_mul_pos_right (hsA_pos.trans_le hsA_le) hsqrtn_pos.le
  set a1sq := sbA ^ 2 / μm
  set a12 := sA * sbA / (Real.sqrt n_real * μm)
  set a2sq := sA ^ 2 / (n_real * μm)
  set t := β * a1sq
  set K := sbA ^ 2 * n_real * lM / (uA ^ 2 * μm)
  have ha1sq_pos : 0 < a1sq := by positivity
  have ht_pos : 0 < t := by positivity
  have hK_pos : 0 < K := by positivity
  have ha12_nonneg : 0 ≤ β * a12 := by positivity
  have ha2sq_nonneg : 0 ≤ β * a2sq := by positivity
  have ha12_mul : β * sA * sbA / (Real.sqrt n_real * μm) = β * a12 := by
    dsimp only [a12]; ring
  have hM1_coef : β * σ * sbA ^ 2 / μm = β * σ * a1sq := by
    dsimp only [a1sq]; ring
  have hM2_t : β * sbA ^ 2 / μm = t := by
    dsimp only [t, a1sq]; ring
  have hM2_a2 : β * sA ^ 2 / (n_real * μm) = β * a2sq := by
    dsimp only [a2sq]; ring
  have ha12_le_t : β * a12 ≤ t := by
    have h1 : a12 ≤ a1sq := by
      dsimp only [a12, a1sq]
      calc sA * sbA / (Real.sqrt n_real * μm)
          ≤ (Real.sqrt n_real * sbA) * sbA / (Real.sqrt n_real * μm) := by gcongr
        _ = sbA ^ 2 / μm := by field_simp [hsqrtn_pos.ne', hμm_pos.ne']
    exact mul_le_mul_of_nonneg_left h1 hβ0.le
  have ha12_cubed_eq : (β * a12) ^ 3 = (β * a2sq) * (t * (β * a12)) := by
    dsimp only [a12, a2sq, t, a1sq]
    field_simp [hsqrtn_pos.ne', hn_pos.ne', hμm_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  have hK_ge_one : 1 ≤ K := by
    dsimp only [K]
    rw [one_le_div (by positivity)]
    have hu_sb : uA ≤ Real.sqrt n_real * sbA := hu_le_sA.trans hsA_le
    have hu_sq : uA ^ 2 ≤ n_real * sbA ^ 2 := by
      have h1 := pow_le_pow_left₀ huA_pos.le hu_sb 2
      rwa [mul_pow, Real.sq_sqrt hn_pos.le] at h1
    calc uA ^ 2 * μm ≤ (n_real * sbA ^ 2) * lM := by gcongr
      _ = sbA ^ 2 * n_real * lM := by ring
  have htK_eq : t * K = β * sbA ^ 4 * n_real * lM / (uA ^ 2 * μm ^ 2) := by
    dsimp only [t, a1sq, K]
    field_simp [hμm_pos.ne', huA_pos.ne']
  have h16tK_lt : 16 * (t * K) < (1 - σ) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at hβ2
    have h1 : 16 * (t * K) * (uA ^ 2 * μm ^ 2) = β * (16 * sbA ^ 4 * n_real * lM) := by
      rw [htK_eq]; field_simp [huA_pos.ne', hμm_pos.ne']
    have h2 : 16 * (t * K) * (uA ^ 2 * μm ^ 2) < (1 - σ) ^ 2 * (uA ^ 2 * μm ^ 2) := by
      rw [h1]; linarith
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  have htK_lt_16 : t * K < 1 / 16 := by
    have h1_sq : (1 - σ) ^ 2 ≤ 1 := by nlinarith only [hσ0, hσ1]
    linarith
  have ht_lt_16 : t < 1 / 16 :=
    lt_of_le_of_lt (le_mul_of_one_le_right ht_pos.le hK_ge_one) htK_lt_16
  set y := xHat - σ
  set z := xHat - ν
  have hy_ge : 4 * Real.sqrt (t * K) ≤ y := by
    have h1 : σ + 4 * Real.sqrt (t * K) ≤ xHat := by
      rw [htK_eq]; exact hxHat_right
    dsimp only [y]; linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
  have hy_le_xHat : y ≤ xHat := by dsimp only [y]; linarith
  have hxHat_pos : 0 < xHat := hxHat_mem.1
  have hxHat_lt_one : xHat < 1 := hxHat_mem.2
  have hy_lt_one : y < 1 := lt_of_le_of_lt hy_le_xHat hxHat_lt_one
  have h16t_lt_y : 16 * t < y := by
    have hsq : (4 * t) ^ 2 < (Real.sqrt t) ^ 2 := by
      rw [Real.sq_sqrt ht_pos.le]
      nlinarith only [ht_pos, ht_lt_16]
    have h4t : 4 * t < Real.sqrt t := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    have hsqrt_mono : Real.sqrt t ≤ Real.sqrt (t * K) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right ht_pos.le hK_ge_one)
    linarith
  have h16t_lt_xHat : 16 * t < xHat := lt_of_lt_of_le h16t_lt_y hy_le_xHat
  have h16tK_le_y2 : 16 * (t * K) ≤ y ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hy_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  have hz_ge : t / (2 * K) ≤ z := by
    have h_eq : β * uA ^ 2 / (2 * n_real * lM) = t / (2 * K) := by
      dsimp only [t, a1sq, K]
      field_simp [hn_pos.ne', hlM_pos.ne', huA_pos.ne', hμm_pos.ne']
    have hz_eq : z = xHat - (1 - β * uA ^ 2 / (n_real * lM)) := by
      dsimp only [z]; rw [hν_eq]
    have hdiff : β * uA ^ 2 / (2 * n_real * lM) ≤ xHat - (1 - β * uA ^ 2 / (n_real * lM)) := by
      have hid : β * uA ^ 2 / (n_real * lM) = 2 * (β * uA ^ 2 / (2 * n_real * lM)) := by ring
      linarith
    linarith [h_eq, hz_eq, hdiff]
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz_ge
  let vTilde : Fin 4 → ℝ :=
    ![a1sq / y, t * σ * xHat / y ^ 2, 1, t * (β * a12) * σ * xHat / (z * y ^ 2)]
  have hv0 : 0 ≤ a1sq / y := div_nonneg ha1sq_pos.le hy_pos.le
  have hv1 : 0 ≤ t * σ * xHat / y ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg ht_pos.le hσ0) hxHat_pos.le) (sq_nonneg y)
  have hv3 : 0 ≤ t * (β * a12) * σ * xHat / (z * y ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht_pos.le ha12_nonneg) hσ0) hxHat_pos.le)
      (mul_nonneg hz_pos.le (sq_nonneg y))
  have hvTilde_nn : ∀ i, 0 ≤ vTilde i := fun i ↦ by
    fin_cases i
    · exact hv0
    · exact hv1
    · exact zero_le_one
    · exact hv3
  have hy_eq : y = xHat - σ := rfl
  have hz_eq : z = xHat - ν := rfl
  have hrow0 : xHat * vTilde 0 - (M *ᵥ vTilde) 0 = 0 := by
    rw [hM0]
    change xHat * (a1sq / y) - (σ * (a1sq / y) + a1sq * 1) = 0
    field_simp [hy_pos.ne']
    rw [hy_eq]
    ring
  have hrow1 : xHat * vTilde 1 - (M *ᵥ vTilde) 1 = 0 := by
    rw [hM1, hM1_coef]
    change xHat * (t * σ * xHat / y ^ 2) -
        (β * σ ^ 2 * (a1sq / y) + σ * (t * σ * xHat / y ^ 2) + β * σ * a1sq * 1) = 0
    have ht_eq : t = β * a1sq := rfl
    field_simp [hy_pos.ne']
    rw [hy_eq, ht_eq]
    ring
  have hrow3 : xHat * vTilde 3 - (M *ᵥ vTilde) 3 = 0 := by
    rw [hM3, ha12_mul]
    change xHat * (t * (β * a12) * σ * xHat / (z * y ^ 2)) -
        ((β * a12) * (t * σ * xHat / y ^ 2) + ν * (t * (β * a12) * σ * xHat / (z * y ^ 2))) = 0
    field_simp [hy_pos.ne', hz_pos.ne']
    rw [hz_eq]
    ring
  set g2 := xHat * vTilde 2 - (M *ᵥ vTilde) 2
  have hg2_pos : 0 < g2 := by
    have hg2_eq : g2 =
        (z * ((xHat - t) * y ^ 2 - t * σ * (y + (1 + σ + β * a12) * xHat)) -
          (β * a12) ^ 3 * σ * xHat) / (z * y ^ 2) := by
      dsimp only [g2]
      rw [hM2, ha12_mul, hM2_t, hM2_a2]
      change xHat * 1 -
          (β * σ * (a1sq / y) + (1 + σ + β * a12) * (t * σ * xHat / y ^ 2) +
            t * 1 + (β * a2sq) * (t * (β * a12) * σ * xHat / (z * y ^ 2))) = _
      have ht_eq : t = β * a1sq := rfl
      have hterm_c : (β * a2sq) * (t * (β * a12) * σ * xHat / (z * y ^ 2)) =
          ((β * a12) ^ 3 * σ * xHat) / (z * y ^ 2) := by
        rw [ha12_cubed_eq]; ring
      rw [hterm_c]
      field_simp [hy_pos.ne', hz_pos.ne']
      rw [← ht_eq]
      ring
    have hcoeff_le4 : y + (1 + σ + β * a12) * xHat ≤ 4 := by
      have h1 : 1 + σ + β * a12 ≤ 3 := by linarith
      have h2 : (1 + σ + β * a12) * xHat ≤ 3 * 1 := by
        nlinarith only [h1, hσ0, ha12_nonneg, hxHat_pos, hxHat_lt_one]
      linarith
    have hsub_le : t * σ * (y + (1 + σ + β * a12) * xHat) ≤ (1 / 4) * xHat * y ^ 2 := by
      have h1 : t * σ * (y + (1 + σ + β * a12) * xHat) ≤ t * xHat * 4 := by
        have hσ_le : σ ≤ xHat := by linarith
        have hpos_sum : 0 ≤ y + (1 + σ + β * a12) * xHat := by
          have h0 : 0 ≤ 1 + σ + β * a12 := by linarith
          exact add_nonneg hy_pos.le (mul_nonneg h0 hxHat_pos.le)
        calc t * σ * (y + (1 + σ + β * a12) * xHat)
            ≤ t * xHat * (y + (1 + σ + β * a12) * xHat) := by gcongr
          _ ≤ t * xHat * 4 := by gcongr
      have h2 : 4 * t ≤ y ^ 2 / 4 := by nlinarith only [h16tK_le_y2, ht_pos, hK_ge_one]
      calc t * σ * (y + (1 + σ + β * a12) * xHat)
          ≤ 4 * t * xHat := by linarith
        _ ≤ (y ^ 2 / 4) * xHat := mul_le_mul_of_nonneg_right h2 hxHat_pos.le
        _ = (1 / 4) * xHat * y ^ 2 := by ring
    have hmain_ge : (11 / 16) * xHat * y ^ 2 ≤
        (xHat - t) * y ^ 2 - t * σ * (y + (1 + σ + β * a12) * xHat) := by
      have h1 : (15 / 16) * xHat ≤ xHat - t := by linarith
      have h2 : (15 / 16) * xHat * y ^ 2 ≤ (xHat - t) * y ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
      linarith
    have hmid_ge : 11 * (t * K) * xHat ≤
        (xHat - t) * y ^ 2 - t * σ * (y + (1 + σ + β * a12) * xHat) := by
      have h1 : (11 / 16) * xHat * (16 * (t * K)) ≤ (11 / 16) * xHat * y ^ 2 := by
        gcongr
      linarith
    have hz_mul_ge : (11 / 2) * t ^ 2 * xHat ≤
        z * ((xHat - t) * y ^ 2 - t * σ * (y + (1 + σ + β * a12) * xHat)) := by
      have h1 : (t / (2 * K)) * (11 * (t * K) * xHat) ≤
          z * ((xHat - t) * y ^ 2 - t * σ * (y + (1 + σ + β * a12) * xHat)) := by
        gcongr
      have h2 : (t / (2 * K)) * (11 * (t * K) * xHat) = (11 / 2) * t ^ 2 * xHat := by
        field_simp [hK_pos.ne']
      linarith
    have hcubed_le : (β * a12) ^ 3 * σ * xHat ≤ (1 / 16) * t ^ 2 * xHat := by
      have h1 : (β * a12) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha12_nonneg ha12_le_t 3
      have h2 : t ^ 3 * σ * xHat ≤ t ^ 3 * 1 * xHat :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1.le (pow_nonneg ht_pos.le 3))
          hxHat_pos.le
      have h3 : t ^ 3 * xHat ≤ (1 / 16) * t ^ 2 * xHat := by
        have h3a : t ^ 3 ≤ (1 / 16) * t ^ 2 := by
          have hpow : t ^ 3 = t * t ^ 2 := by ring
          rw [hpow]
          exact mul_le_mul_of_nonneg_right ht_lt_16.le (sq_nonneg t)
        exact mul_le_mul_of_nonneg_right h3a hxHat_pos.le
      have h4 : (β * a12) ^ 3 * σ * xHat ≤ t ^ 3 * σ * xHat := by
        gcongr
      linarith
    have hnum_pos : 0 < z * ((xHat - t) * y ^ 2 - t * σ * (y + (1 + σ + β * a12) * xHat)) -
        (β * a12) ^ 3 * σ * xHat := by
      have hpos : 0 < (11 / 2 - 1 / 16) * t ^ 2 * xHat := by positivity
      linarith
    rw [hg2_eq]
    exact div_pos hnum_pos (by positivity)
  let u1 := (β * σ ^ 2 + 1) / y
  let u3 := (β * a12 * u1 + 1) / z
  let u : Fin 4 → ℝ := ![1, u1, 0, u3]
  have hu1_pos : 0 < u1 := by dsimp only [u1]; positivity
  have hu3_pos : 0 < u3 := by dsimp only [u3]; positivity
  have hu_row0 : xHat * u 0 - (M *ᵥ u) 0 = y := by
    rw [hM0]
    change xHat * 1 - (σ * 1 + a1sq * 0) = y
    rw [hy_eq]
    ring
  have hu_row1 : xHat * u 1 - (M *ᵥ u) 1 = 1 := by
    rw [hM1, hM1_coef]
    change xHat * u1 - (β * σ ^ 2 * 1 + σ * u1 + β * σ * a1sq * 0) = 1
    dsimp only [u1]
    field_simp [hy_pos.ne']
    rw [hy_eq]
    ring
  have hu_row3 : xHat * u 3 - (M *ᵥ u) 3 = 1 := by
    rw [hM3, ha12_mul]
    change xHat * u3 - ((β * a12) * u1 + ν * u3) = 1
    dsimp only [u3]
    field_simp [hz_pos.ne']
    rw [hz_eq]
    ring
  set c2 := β * σ * 1 + (1 + σ + β * a12) * u1 + (β * a2sq) * u3
  have hc2_pos : 0 < c2 := by
    dsimp only [c2]
    have h1 : 0 ≤ β * σ * 1 := by positivity
    have h2 : 0 < (1 + σ + β * a12) * u1 := mul_pos (by linarith) hu1_pos
    have h3 : 0 ≤ (β * a2sq) * u3 := mul_nonneg ha2sq_nonneg hu3_pos.le
    linarith
  have hu_row2 : xHat * u 2 - (M *ᵥ u) 2 = -c2 := by
    rw [hM2, ha12_mul, hM2_t, hM2_a2]
    change xHat * 0 - (β * σ * 1 + (1 + σ + β * a12) * u1 + t * 0 + (β * a2sq) * u3) = -c2
    dsimp only [c2]
    ring
  let ε := g2 / (2 * c2)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let v : Fin 4 → ℝ := fun i ↦ vTilde i + ε * u i
  refine ⟨v, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · change 0 < vTilde 0 + ε * 1; linarith [hvTilde_nn 0]
    · change 0 < vTilde 1 + ε * u1
      exact add_pos_of_nonneg_of_pos (hvTilde_nn 1) (mul_pos hε_pos hu1_pos)
    · change 0 < (1 : ℝ) + ε * 0; linarith
    · change 0 < vTilde 3 + ε * u3
      exact add_pos_of_nonneg_of_pos (hvTilde_nn 3) (mul_pos hε_pos hu3_pos)
  · have hlin : ∀ j : Fin 4, (M *ᵥ v) j = (M *ᵥ vTilde) j + ε * (M *ᵥ u) j := fun j ↦ by
      have hv_eq : v = vTilde + ε • u := rfl
      rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hv_mul : ∀ j : Fin 4, xHat * v j = xHat * vTilde j + ε * (xHat * u j) := fun j ↦ by
      dsimp only [v]; ring
    fin_cases i
    · change (M *ᵥ v) 0 < xHat * v 0
      have hmul0 : ε * (xHat * u 0 - (M *ᵥ u) 0) = ε * y := by rw [hu_row0]
      linarith only [hlin 0, hv_mul 0, hrow0, hmul0, mul_pos hε_pos hy_pos]
    · change (M *ᵥ v) 1 < xHat * v 1
      have hmul1 : ε * (xHat * u 1 - (M *ᵥ u) 1) = ε := by rw [hu_row1, mul_one]
      linarith only [hlin 1, hv_mul 1, hrow1, hmul1, hε_pos]
    · change (M *ᵥ v) 2 < xHat * v 2
      have hdiff : xHat * v 2 - (M *ᵥ v) 2 = g2 / 2 := by
        have h2 : g2 = xHat * vTilde 2 - (M *ᵥ vTilde) 2 := rfl
        have hmul2 : ε * (xHat * u 2 - (M *ᵥ u) 2) = -(ε * c2) := by rw [hu_row2]; ring
        have hεc : ε * c2 = g2 / 2 := by
          dsimp only [ε]; field_simp [hc2_pos.ne']
        linarith only [hlin 2, hv_mul 2, h2, hmul2, hεc]
      linarith only [hdiff, hg2_pos]
    · change (M *ᵥ v) 3 < xHat * v 3
      have hmul3 : ε * (xHat * u 3 - (M *ᵥ u) 3) = ε := by rw [hu_row3, mul_one]
      linarith only [hlin 3, hv_mul 3, hrow3, hmul3, hε_pos]

private lemma exists_pos_mulVec_lt_iddgtRate
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ} (hA : globalCouplingCLM A ≠ 0)
    {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * n * lMax l))) :
    ∃ v : Fin 4 → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, (iddgtMatrix W A μ l β *ᵥ v) i < iddgtRate W A μ l β * v i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμm_pos : 0 < muMin μ := muMin_pos h
  have hlM_pos : 0 < lMax l := lMax_pos h
  have huA_pos : 0 < sigmaMinA A := (sigmaMinA_pos_iff A).mpr hA
  have hσ_mem := consensusCoeff_mem_Ico hW
  have hβ1 : β < muMin μ / sigmaMaxBoldA A ^ 2 := (lt_min_iff.mp hβ_lt).1
  have hβ2 : β < (1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
      (16 * sigmaMaxBoldA A ^ 4 * n * lMax l) := (lt_min_iff.mp hβ_lt).2
  obtain ⟨hν_eq, _⟩ := dualAscentRate_eq_of_lt h A hA hβ0 hβ1
  have hxHat_mem := iddgtRate_mem_Ioo h hW hA hβ0 hβ_lt
  have hxHat_left : 1 - β * sigmaMinA A ^ 2 / (2 * n * lMax l) ≤ iddgtRate W A μ l β := by
    rw [iddgtRate_def]; exact le_max_left _ _
  have hxHat_right : consensusCoeff W +
      4 * Real.sqrt (β * sigmaMaxBoldA A ^ 4 * n * lMax l / (sigmaMinA A ^ 2 * muMin μ ^ 2)) ≤
      iddgtRate W A μ l β := by
    rw [iddgtRate_def]; exact le_max_right _ _
  exact exists_pos_subeigenvector_real hn_pos hμm_pos hlM_pos huA_pos hβ0 hσ_mem.1 hσ_mem.2
    (sigmaMaxA_le_sqrt_mul_sigmaMaxBoldA A) (sigmaMinA_le_sigmaMaxA A) (muMin_le_lMax h)
    hβ2 hν_eq hxHat_mem hxHat_left hxHat_right
    (iddgtMatrix_mulVec_zero W A μ l β) (iddgtMatrix_mulVec_one W A μ l β)
    (iddgtMatrix_mulVec_two W A μ l β) (iddgtMatrix_mulVec_three W A μ l β)

/-- **Spectral-radius bound in `Theorem main_theorem`** (`iDDGT.tex:869`):
`perronRoot (iddgtMatrix W A μ l β) < iddgtRate W A μ l β < 1`. -/
theorem perronRoot_iddgtMatrix_lt
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ} (hA : globalCouplingCLM A ≠ 0)
    {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * n * lMax l))) :
    Matrix.perronRoot (iddgtMatrix W A μ l β) < iddgtRate W A μ l β ∧
      iddgtRate W A μ l β ∈ Set.Ioo (0 : ℝ) 1 := by
  have hxHat := iddgtRate_mem_Ioo h hW hA hβ0 hβ_lt
  obtain ⟨v, hv_pos, hMv⟩ := exists_pos_mulVec_lt_iddgtRate h hW hA hβ0 hβ_lt
  exact ⟨Matrix.perronRoot_lt_of_exists_pos_mulVec_lt (iddgtMatrix_nonneg h W A hβ0.le)
    hxHat.1 hv_pos hMv, hxHat⟩

end RateAndSpectralRadius

/-! ### 2. `Theorem main_theorem` and AGD End-to-End Convergence -/

section MainTheorem

private lemma mulVec_pow_le_of_subinvariant {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Matrix.IsEntrywiseNonneg M) {v : Fin 4 → ℝ} (hv_pos : ∀ i, 0 < v i)
    {r : ℝ} (hr0 : 0 ≤ r) (hMv : ∀ i, (M *ᵥ v) i ≤ r * v i) {w : Fin 4 → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) :
    ∃ cw : ℝ, 0 ≤ cw ∧ ∀ k : ℕ, ∀ i : Fin 4, ((M ^ k) *ᵥ w) i ≤ cw * r ^ k * v i := by
  let cw := Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / v i
  have hcw_nn : 0 ≤ cw := by
    exact (div_nonneg (hw_nn 0) (hv_pos 0).le).trans
      (Finset.le_sup' (f := fun i ↦ w i / v i) (Finset.mem_univ (0 : Fin 4)))
  have hcw_le : ∀ i, w i ≤ cw * v i := fun i ↦
    (div_le_iff₀ (hv_pos i)).mp (Finset.le_sup' (f := fun j ↦ w j / v j) (Finset.mem_univ i))
  refine ⟨cw, hcw_nn, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro i
    rw [pow_zero, Matrix.one_mulVec, pow_zero, mul_one]
    exact hcw_le i
  | succ k ih =>
    intro i
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    calc (M *ᵥ ((M ^ k) *ᵥ w)) i
        = ∑ j : Fin 4, M i j * ((M ^ k) *ᵥ w) j := rfl
      _ ≤ ∑ j : Fin 4, M i j * (cw * r ^ k * v j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = cw * r ^ k * (M *ᵥ v) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ cw * r ^ k * (r * v i) :=
          mul_le_mul_of_nonneg_left (hMv i) (mul_nonneg hcw_nn (pow_nonneg hr0 k))
      _ = cw * (r * r ^ k) * v i := by ring

private lemma geom_conv_le {r γ θ : ℝ} (hr0 : 0 ≤ r) (hrθ : r < θ) (hγ0 : 0 ≤ γ) (hγθ : γ ≤ θ)
    (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * γ ^ j ≤ θ ^ k / (θ - r) := by
  have hle_θ : ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * γ ^ j ≤
      ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * θ ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 hγθ j) (pow_nonneg hr0 _)
  have hid : ∀ m : ℕ, (θ - r) * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * θ ^ j = θ ^ m - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hterm : ∑ j ∈ Finset.range m, r ^ (m + 1 - 1 - j) * θ ^ j =
          r * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * θ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hterm, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul, mul_add, ← mul_assoc,
        mul_comm (θ - r) r, mul_assoc, ih]
      ring
  have hpos : 0 < θ - r := sub_pos.mpr hrθ
  have hbd : ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * θ ^ j ≤ θ ^ k / (θ - r) := by
    rw [le_div_iff₀ hpos, mul_comm, hid k]
    linarith [pow_nonneg hr0 k]
  exact hle_θ.trans hbd

/-- **Repaired `Theorem main_theorem`** (`iDDGT.tex:782-795`, proof `797-870`):
Under `Assumption 1 (convex)`, `Assumption 2 (W)`, `A ≠ 0`, feasibility, `λ^0 = 0`, the repaired
`min` step-size bound
`0 < β < min (μ / σ_max(boldA)^2, (1 - σ)^2 σ_min(A)^2 μ^2 / (16 σ_max(boldA)^4 n l))`,
and linearly decaying inner errors (`‖x^0 - x^*(λ^0)‖ ≤ δ^0`, `‖x^{k+1} - x^*(λ^k)‖ ≤ δ^{k+1}`,
`δ^{k+1} = γ δ^k` with `γ ∈ (0, 1)`), the convergence factor `θ = iddgtConvRate W A μ l β γ`
lies in `(0, 1)`, `perronRoot M < iddgtRate W A μ l β`, and `‖x^k - x^*‖ = O(θ^k)`. -/
theorem main_theorem {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin p)} (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * n * lMax l)))
    {x : ℕ → StackedX d} {z lam : ℕ → StackedZ n p} {δ : ℕ → ℝ} {γ : ℝ}
    (hseq : IsIDDGTSeq W A b β x z lam) (hlam0 : lam 0 = 0)
    (herr0 : ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ 0)
    (herr : ∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1))
    (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ_decay : ∀ k : ℕ, δ (k + 1) = γ * δ k) :
    let θ := iddgtConvRate W A μ l β γ
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Matrix.perronRoot (iddgtMatrix W A μ l β) < iddgtRate W A μ l β ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖x k - primalOpt f A b‖ ≤ C * θ ^ k) ∧
      (fun k : ℕ ↦ ‖x k - primalOpt f A b‖) =O[atTop] (fun k : ℕ ↦ θ ^ k) := by
  intro θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hμm_pos : 0 < muMin μ := muMin_pos h
  have hβ1 : β < muMin μ / sigmaMaxBoldA A ^ 2 := (lt_min_iff.mp hβ_lt).1
  have hβ_key : β < 2 * n * muMin μ / sigmaMaxA A ^ 2 := by
    have hAsb : sigmaMaxA A ^ 2 ≤ n * sigmaMaxBoldA A ^ 2 := by
      have h1 := pow_le_pow_left₀ (sigmaMaxA_nonneg A) (sigmaMaxA_le_sqrt_mul_sigmaMaxBoldA A) 2
      rwa [mul_pow, Real.sq_sqrt hn_pos.le] at h1
    have hsb_pos : 0 < sigmaMaxBoldA A ^ 2 := sq_pos_of_pos (sigmaMaxBoldA_pos_of_ne_zero hA)
    have hA_pos : 0 < sigmaMaxA A ^ 2 := sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA)
    rw [lt_div_iff₀ hsb_pos] at hβ1
    rw [lt_div_iff₀ hA_pos]
    calc β * sigmaMaxA A ^ 2
        ≤ β * (n * sigmaMaxBoldA A ^ 2) := mul_le_mul_of_nonneg_left hAsb hβ0.le
      _ = n * (β * sigmaMaxBoldA A ^ 2) := by ring
      _ < n * muMin μ := mul_lt_mul_of_pos_left hβ1 hn_pos
      _ ≤ 2 * n * muMin μ := by linarith [mul_pos hn_pos hμm_pos]
  obtain ⟨hρ_lt, hxHat_mem⟩ := perronRoot_iddgtMatrix_lt h hW hA hβ0 hβ_lt
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le hγ_mem.1 ?_, max_lt hxHat_mem.2 hγ_mem.2⟩
    dsimp only [θ]; rw [iddgtConvRate_def]; exact le_max_right _ _
  have hθ_pos : 0 < θ := hθ_mem.1
  have hxHat_le_θ : iddgtRate W A μ l β ≤ θ := by
    dsimp only [θ]; rw [iddgtConvRate_def]; exact le_max_left _ _
  have hγ_le_θ : γ ≤ θ := by
    dsimp only [θ]; rw [iddgtConvRate_def]; exact le_max_right _ _
  obtain ⟨v, hv_pos, hMv⟩ := exists_pos_mulVec_lt_iddgtRate h hW hA hβ0 hβ_lt
  let M := iddgtMatrix W A μ l β
  let H := iddgtInputMatrix W A β
  have hM_nn : Matrix.IsEntrywiseNonneg M := iddgtMatrix_nonneg h W A hβ0.le
  let r := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M *ᵥ v) i / v i
  have hr_nn : 0 ≤ r := by
    have h0 := hM_nn.mulVec_nonneg (fun j ↦ (hv_pos j).le) 0
    exact (div_nonneg h0 (hv_pos 0).le).trans
      (Finset.le_sup' (f := fun i ↦ (M *ᵥ v) i / v i) (Finset.mem_univ (0 : Fin 4)))
  have hr_lt_xHat : r < iddgtRate W A μ l β :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (div_lt_iff₀ (hv_pos i)).mpr (hMv i)
  have hr_lt_θ : r < θ := lt_of_lt_of_le hr_lt_xHat hxHat_le_θ
  have hMv_le : ∀ i, (M *ᵥ v) i ≤ r * v i := fun i ↦
    (div_le_iff₀ (hv_pos i)).mp (Finset.le_sup' (f := fun j ↦ (M *ᵥ v) j / v j) (Finset.mem_univ i))
  have hδ0_nn : 0 ≤ δ 0 := (norm_nonneg _).trans herr0
  have hδ_pow : ∀ j : ℕ, δ j = γ ^ j * δ 0 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [hδ_decay j, ih, pow_succ']; ring
  let xi0 : Fin 2 → ℝ := ![γ * δ 0, δ 0]
  have hξ_eq : ∀ j : ℕ, iddgtInexactVec δ j = γ ^ j • xi0 := fun j ↦ by
    ext i
    fin_cases i
    · change iddgtInexactVec δ j 0 = (γ ^ j • xi0) 0
      rw [iddgtInexactVec_zero, hδ_pow (j + 1)]
      change γ ^ (j + 1) * δ 0 = γ ^ j * (γ * δ 0)
      rw [pow_succ']; ring
    · change iddgtInexactVec δ j 1 = (γ ^ j • xi0) 1
      rw [iddgtInexactVec_one, hδ_pow j]
      rfl
  let h0Vec : Fin 4 → ℝ := H *ᵥ xi0
  have hh0_nn : ∀ i : Fin 4, 0 ≤ h0Vec i := fun i ↦ by
    dsimp only [h0Vec, Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (iddgtInputMatrix_nonneg W A hβ0.le i j) ?_
    fin_cases j
    · change 0 ≤ γ * δ 0; exact mul_nonneg hγ_mem.1.le hδ0_nn
    · change 0 ≤ δ 0; exact hδ0_nn
  obtain ⟨cInit, hcInit_nn, hInit_bd⟩ := mulVec_pow_le_of_subinvariant hM_nn hv_pos hr_nn hMv_le
    (fun i ↦ iddgtErrorVec_nonneg f A b z lam 0 i)
  obtain ⟨cH, hcH_nn, hH_bd⟩ := mulVec_pow_le_of_subinvariant hM_nn hv_pos hr_nn hMv_le hh0_nn
  have hlmi := key_lemma h hW hA hfeas hβ0 hβ_key hseq hlam0 herr0 herr
  have hζ_bd : ∀ k : ℕ, ∀ i : Fin 4,
      iddgtErrorVec f A b z lam k i ≤ (cInit + cH / (θ - r)) * v i * θ ^ k := fun k i ↦ by
    have hpow_le : r ^ k ≤ θ ^ k := pow_le_pow_left₀ hr_nn hr_lt_θ.le k
    have h1 : ((M ^ k) *ᵥ iddgtErrorVec f A b z lam 0) i ≤ cInit * v i * θ ^ k := by
      have hm := hInit_bd k i
      calc ((M ^ k) *ᵥ iddgtErrorVec f A b z lam 0) i
          ≤ cInit * r ^ k * v i := hm
        _ ≤ cInit * θ ^ k * v i := by gcongr; exact (hv_pos i).le
        _ = cInit * v i * θ ^ k := by ring
    have hsum_bd : ∑ j ∈ Finset.range k, ((M ^ (k - 1 - j)) *ᵥ (H *ᵥ iddgtInexactVec δ j)) i ≤
        (cH / (θ - r)) * v i * θ ^ k := by
      have hterm : ∀ j ∈ Finset.range k,
          ((M ^ (k - 1 - j)) *ᵥ (H *ᵥ iddgtInexactVec δ j)) i ≤
            (cH * v i) * (r ^ (k - 1 - j) * γ ^ j) := fun j _ ↦ by
        rw [hξ_eq j, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hm := mul_le_mul_of_nonneg_left (hH_bd (k - 1 - j) i) (pow_nonneg hγ_mem.1.le j)
        linarith
      have hsum1 := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum1
      have hconv := geom_conv_le hr_nn hr_lt_θ hγ_mem.1.le hγ_le_θ k
      calc ∑ j ∈ Finset.range k, ((M ^ (k - 1 - j)) *ᵥ (H *ᵥ iddgtInexactVec δ j)) i
          ≤ (cH * v i) * ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * γ ^ j := hsum1
        _ ≤ (cH * v i) * (θ ^ k / (θ - r)) :=
            mul_le_mul_of_nonneg_left hconv (mul_nonneg hcH_nn (hv_pos i).le)
        _ = (cH / (θ - r)) * v i * θ ^ k := by ring
    calc iddgtErrorVec f A b z lam k i
        ≤ ((M ^ k) *ᵥ iddgtErrorVec f A b z lam 0) i +
            ∑ j ∈ Finset.range k, ((M ^ (k - 1 - j)) *ᵥ (H *ᵥ iddgtInexactVec δ j)) i :=
          hlmi k i
      _ ≤ cInit * v i * θ ^ k + (cH / (θ - r)) * v i * θ ^ k := add_le_add h1 hsum_bd
      _ = (cInit + cH / (θ - r)) * v i * θ ^ k := by ring
  let C1 := (cInit + cH / (θ - r)) * v 1
  let C3 := (cInit + cH / (θ - r)) * v 3
  let C := max (‖x 0 - primalOpt f A b‖ + 1)
    ((γ * δ 0 + (sigmaMaxBoldA A / muMin μ) * C1 +
      (sigmaMaxA A / (Real.sqrt n * muMin μ)) * C3) / θ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_bd : ∀ k : ℕ, ‖x k - primalOpt f A b‖ ≤ C * θ ^ k := fun k ↦ by
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_trans (by linarith) (le_max_left _ _)
    | succ m =>
      have hsplit : x (m + 1) - primalOpt f A b =
          (x (m + 1) - primalFullOpt f A (lam m)) +
          (primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m))) +
          (primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b) := by abel
      have htri : ‖x (m + 1) - primalOpt f A b‖ ≤
          ‖x (m + 1) - primalFullOpt f A (lam m)‖ +
          ‖primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m))‖ +
          ‖primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b‖ := by
        rw [hsplit]
        calc ‖(x (m + 1) - primalFullOpt f A (lam m)) +
              (primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m))) +
              (primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b)‖
            ≤ ‖(x (m + 1) - primalFullOpt f A (lam m)) +
                (primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m)))‖ +
              ‖primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b‖ := norm_add_le _ _
          _ ≤ ‖x (m + 1) - primalFullOpt f A (lam m)‖ +
                ‖primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m))‖ +
              ‖primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b‖ := by
              gcongr; exact norm_add_le _ _
      have h1 : ‖x (m + 1) - primalFullOpt f A (lam m)‖ ≤ γ * δ 0 * θ ^ m := by
        have hm := herr m
        rw [hδ_pow (m + 1), pow_succ'] at hm
        have hpow_le : γ ^ m ≤ θ ^ m := pow_le_pow_left₀ hγ_mem.1.le hγ_le_θ m
        calc ‖x (m + 1) - primalFullOpt f A (lam m)‖
            ≤ γ * γ ^ m * δ 0 := by linarith
          _ = γ * δ 0 * γ ^ m := by ring
          _ ≤ γ * δ 0 * θ ^ m :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hγ_mem.1.le hδ0_nn)
      have h2 : ‖primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m))‖ ≤
          (sigmaMaxBoldA A / muMin μ) * C1 * θ ^ m := by
        have hlip := primalFullOpt_lipschitz h A (lam m) (replicateZ n (avgVec (lam m)))
        rw [← primalOptOfLam_def] at hlip
        have hζ1 : ‖lam m - replicateZ n (avgVec (lam m))‖ = iddgtErrorVec f A b z lam m 1 := by
          rw [iddgtErrorVec_def]; rfl
        have hbd := hζ_bd m 1
        rw [← hζ1] at hbd
        calc ‖primalFullOpt f A (lam m) - primalOptOfLam f A (avgVec (lam m))‖
            ≤ (sigmaMaxBoldA A / muMin μ) * ‖lam m - replicateZ n (avgVec (lam m))‖ := hlip
          _ ≤ (sigmaMaxBoldA A / muMin μ) * (C1 * θ ^ m) :=
              mul_le_mul_of_nonneg_left hbd (div_nonneg (sigmaMaxBoldA_nonneg A) hμm_pos.le)
          _ = (sigmaMaxBoldA A / muMin μ) * C1 * θ ^ m := by ring
      have h3 : ‖primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b‖ ≤
          (sigmaMaxA A / (Real.sqrt n * muMin μ)) * C3 * θ ^ m := by
        have hlip := primalOptOfLam_lipschitz h A (avgVec (lam m)) (dualOptCol f A b)
        rw [← primalOpt_def] at hlip
        have hζ3 : Real.sqrt n * ‖avgVec (lam m) - dualOptCol f A b‖ =
            iddgtErrorVec f A b z lam m 3 := by
          rw [iddgtErrorVec_def]; rfl
        have hbd := hζ_bd m 3
        rw [← hζ3] at hbd
        have havg_bd : ‖avgVec (lam m) - dualOptCol f A b‖ ≤ (C3 / Real.sqrt n) * θ ^ m := by
          have hbd' : Real.sqrt n * ‖avgVec (lam m) - dualOptCol f A b‖ ≤
              Real.sqrt n * ((C3 / Real.sqrt n) * θ ^ m) := by
            calc Real.sqrt n * ‖avgVec (lam m) - dualOptCol f A b‖
                ≤ C3 * θ ^ m := hbd
              _ = Real.sqrt n * ((C3 / Real.sqrt n) * θ ^ m) := by
                  field_simp [hsqrtn_pos.ne']
          exact le_of_mul_le_mul_left hbd' hsqrtn_pos
        calc ‖primalOptOfLam f A (avgVec (lam m)) - primalOpt f A b‖
            ≤ (sigmaMaxA A / muMin μ) * ‖avgVec (lam m) - dualOptCol f A b‖ := hlip
          _ ≤ (sigmaMaxA A / muMin μ) * ((C3 / Real.sqrt n) * θ ^ m) :=
              mul_le_mul_of_nonneg_left havg_bd (div_nonneg (sigmaMaxA_nonneg A) hμm_pos.le)
          _ = (sigmaMaxA A / (Real.sqrt n * muMin μ)) * C3 * θ ^ m := by ring
      have hC_succ : (γ * δ 0 + (sigmaMaxBoldA A / muMin μ) * C1 +
          (sigmaMaxA A / (Real.sqrt n * muMin μ)) * C3) ≤ C * θ := by
        have hrm := le_max_right (‖x 0 - primalOpt f A b‖ + 1)
          ((γ * δ 0 + (sigmaMaxBoldA A / muMin μ) * C1 +
            (sigmaMaxA A / (Real.sqrt n * muMin μ)) * C3) / θ)
        exact (div_le_iff₀ hθ_pos).mp hrm
      calc ‖x (m + 1) - primalOpt f A b‖
          ≤ (γ * δ 0 + (sigmaMaxBoldA A / muMin μ) * C1 +
              (sigmaMaxA A / (Real.sqrt n * muMin μ)) * C3) * θ ^ m := by linarith
        _ ≤ (C * θ) * θ ^ m := by gcongr
        _ = C * θ ^ (m + 1) := by rw [pow_succ']; ring
  have hbigO : (fun k : ℕ ↦ ‖x k - primalOpt f A b‖) =O[atTop] (fun k : ℕ ↦ θ ^ k) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (pow_nonneg hθ_pos.le k)]
    exact hC_bd k
  exact ⟨hθ_mem, hρ_lt, ⟨C, hC_pos, hC_bd⟩, hbigO⟩

/-- **End-to-end AGD-coupled convergence (`Alg. 1` + `Alg. 2` + `Theorem main_theorem`)**:
if each outer step `x^{k+1}` runs `T k i` iterations of Nesterov AGD (`alg:AGD`) meeting the
repaired `inner_iteration` bound for geometrically decaying tolerances `δ^{k+1} = γ^{k+1} δ^0`,
then iDDGT converges linearly at rate `θ = iddgtConvRate W A μ l β γ ∈ (0, 1)`. -/
theorem main_theorem_agd {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin p)} (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * n * lMax l)))
    {x x0 : ℕ → StackedX d} {z lam : ℕ → StackedZ n p} {T : ℕ → Fin n → ℕ}
    {δ0 γ : ℝ} (hδ0 : 0 < δ0) (hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hseq : IsIDDGTSeq W A b β x z lam) (hlam0 : lam 0 = 0)
    (herr0 : ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ0)
    (hstep_agd : ∀ k : ℕ, x (k + 1) = WithLp.toLp 2 fun i : Fin n ↦
      agdIter (μ i) (l i) (innerSubGrad g A (lam k i) i) (x0 k i) (T k i))
    (hT : ∀ k : ℕ, ∀ i : Fin n,
      innerSubGrad g A (lam k i) i (x0 k i) = 0 ∨
        Real.sqrt (l i / μ i) * Real.log
          ((n : ℝ) * (l i + μ i) * ‖innerSubGrad g A (lam k i) i (x0 k i)‖ ^ 2 /
            ((γ ^ (k + 1) * δ0) ^ 2 * muMin μ ^ 3)) ≤ (T k i : ℝ)) :
    let θ := iddgtConvRate W A μ l β γ
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖x k - primalOpt f A b‖ ≤ C * θ ^ k) ∧
      (fun k : ℕ ↦ ‖x k - primalOpt f A b‖) =O[atTop] (fun k : ℕ ↦ θ ^ k) := by
  let δ : ℕ → ℝ := fun k ↦ γ ^ k * δ0
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ mul_pos (pow_pos hγ_mem.1 k) hδ0
  have herr : ∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1) := fun k ↦ by
    rw [hstep_agd k]
    exact inner_iteration_stacked h A b (lam k) (x0 k) (hδ_pos (k + 1)) (T k) (hT k)
  have hδ_decay : ∀ k : ℕ, δ (k + 1) = γ * δ k := fun k ↦ by
    dsimp only [δ]; rw [pow_succ']; ring
  obtain ⟨hθ_mem, _, hC, hO⟩ := main_theorem h hW hA hfeas hβ0 hβ_lt hseq hlam0
    (by simpa [δ] using herr0) herr hγ_mem hδ_decay
  exact ⟨hθ_mem, hC, hO⟩

end MainTheorem

end Papers.arxiv_2309_06330

end
