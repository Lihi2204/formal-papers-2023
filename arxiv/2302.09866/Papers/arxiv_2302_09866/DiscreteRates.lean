module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Probability.Independence.Integration

/-!
# Thresholds, Site Observables, and Discrete Drift for the Schelling Model

This module develops the effective threshold parameters, integer cutoff $\kappa(K, T)$, local site
observables $\rho_i(\eta)$ and $r_i(\eta)$, creation/annihilation/flipping rates and their
multilinear polynomial expansions, inhomogeneous Bernoulli product profile measures $\nu_u$,
discrete drift nonlinearities $G(i, u)$ and $H(i, v)$, and the canonical group embedding
$(\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{T}^d$ for the Schelling model with Glauber and Kawasaki
dynamics (`arXiv:2302.09866v2`). All results are proved under standard Lean axioms.

## Main declarations

- **Thresholds and integer cutoff**: `thresholdMin` ($p_0(T)$),
  `thresholdShift` ($\rho(T)$), `schellingKappa` ($\kappa(K, T)$),
  `int_le_schellingKappa_iff`, `schellingKappa_bounds`,
  `schellingKappa_div_bounds`, and `two_mul_schellingKappa_lt`.
- **Site observables, flipping rates, and polynomial expansion**: `meanField`
  ($\rho_i(\eta)$), `sameFrac` ($r_i(\eta)$), `sameFrac_eq_meanField`,
  `sameFrac_flipAt`, `cPlusConfig`, `cMinusConfig`,
  `cFlipConfig`, `cFlipConfig_eq`,
  `cPlusConfig_add_cMinusConfig_le_one`, `cSubsetPlus`,
  `cSubsetMinus`, `cPlusConfig_zero_eq_sum`, and
  `cMinusConfig_zero_eq_sum`.
- **Bernoulli product measure and discrete drift**: `bernoulliProdProfile`,
  `cPlusProfile`, `cMinusProfile`,
  `cPlusProfile_zero_eq_sum`, `schellingDrift` ($G(i, u)$),
  `cPlusProfile_one_sub`, `schellingDrift_mono`,
  `abs_schellingDrift_sub_le`, `lipschitzWith_schellingDrift`,
  `schellingCenteredDrift` ($H(i, v)$), and
  `abs_schellingCenteredDrift_le_one`.
- **Canonical torus embedding**: `torusEmbed`, `torusEmbed_zero`, and
  `torusEmbed_add`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Section 2.1 (`\label{def:meanfield}`, `\label{eq:rel_r_rho}`, `\label{def:1}`):
  `meanField`, `sameFrac`, `sameFrac_eq_meanField`,
  `sameFrac_flipAt`.
- Section 4 (`\label{eq:c0+-}`, `\label{eq:bernouilli}`, `\label{eq:c^pm u}`, `\label{def:G}`,
  `\label{rem:1.5}`, `\label{c_A^+}`): `schellingKappa`,
  `cPlusConfig`, `cMinusConfig`, `cFlipConfig`,
  `cFlipConfig_eq`, `cSubsetPlus`, `cSubsetMinus`,
  `cPlusConfig_zero_eq_sum`, `cMinusConfig_zero_eq_sum`,
  `bernoulliProdProfile`, `cPlusProfile`,
  `cMinusProfile`, `cPlusProfile_zero_eq_sum`,
  `schellingDrift`, `torusEmbed`.
- Appendix B (`\label{prop:G1}`, `\label{lemma:bound:H}`):
  `schellingDrift_mono`, `schellingCenteredDrift`,
  `abs_schellingCenteredDrift_le_one`.

## Formalization notes

1. **Integer cutoff $\kappa_N(T)$** (Section 4 and Appendix B): the paper writes
   $\min\{\lfloor K_N T\rfloor - 1, \lfloor K_N(1-T)\rfloor\}$ in Section 4, contradicting
   $r_i < T$ whenever $K_N T \notin \mathbb{Z}$; we use the corrected ceiling formula
   $\min\{\lceil K T\rceil - 1, \lfloor K(1-T)\rfloor\} \in \mathbb{Z}$ from Appendix B, typed in
   $\mathbb{Z}$ so that $T = 0$ gives $-1$ without $\mathbb{N}$-subtraction clamping.
2. **Remark 4.1 (`\label{rem:1.5}`)**: the paper includes extraneous $(1 - \eta_0)$ and $\eta_0$
   factors in the polynomial formulas for $c_0^+(\eta)$ and $c_0^-(\eta)$, conflicting with
   `\label{eq:c0+-}` and $c_0 = c_0^+(1 - \eta_0) + c_0^- \eta_0$; we omit those extraneous
   factors.
-/

@[expose] public section

namespace Papers.arxiv_2302_09866

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Thresholds and integer cutoff -/

section Thresholds

/-- Effective Schelling threshold $p_0(T) = \min(T, 1 - T)$. -/
def thresholdMin (T : ℝ) : ℝ := min T (1 - T)

/-- Definitional expansion of `thresholdMin`. -/
theorem thresholdMin_def (T : ℝ) : thresholdMin T = min T (1 - T) := rfl

@[simp, grind =]
theorem thresholdMin_one_sub (T : ℝ) : thresholdMin (1 - T) = thresholdMin T := by
  simp [thresholdMin_def, min_comm]

/-- Upper bound $p_0(T) \le T$. -/
theorem thresholdMin_le_left (T : ℝ) : thresholdMin T ≤ T := min_le_left _ _

/-- Upper bound $p_0(T) \le 1 - T$. -/
theorem thresholdMin_le_right (T : ℝ) : thresholdMin T ≤ 1 - T := min_le_right _ _

/-- Universal upper bound $p_0(T) \le 1/2$ for all $T \in \mathbb{R}$. -/
theorem thresholdMin_le_half (T : ℝ) : thresholdMin T ≤ 1 / 2 := by
  linarith [thresholdMin_le_left T, thresholdMin_le_right T]

/-- For $T \in [0, 1]$, the effective threshold $p_0(T)$ lies in $[0, 1/2]$. -/
theorem thresholdMin_mem_Icc {T : ℝ} (hT : T ∈ Set.Icc 0 1) :
    thresholdMin T ∈ Set.Icc 0 (1 / 2) :=
  ⟨le_min hT.1 (sub_nonneg.mpr hT.2), thresholdMin_le_half T⟩

/-- Centered threshold shift $\rho(T) = |T - 1/2|$. -/
noncomputable def thresholdShift (T : ℝ) : ℝ := |T - 1 / 2|

/-- Definitional expansion of `thresholdShift`. -/
theorem thresholdShift_def (T : ℝ) : thresholdShift T = |T - 1 / 2| := rfl

/-- Nonnegativity $\rho(T) \ge 0$ for all $T \in \mathbb{R}$. -/
theorem thresholdShift_nonneg (T : ℝ) : 0 ≤ thresholdShift T := abs_nonneg _

@[simp, grind =]
theorem thresholdShift_one_sub (T : ℝ) : thresholdShift (1 - T) = thresholdShift T := by
  rw [thresholdShift_def, thresholdShift_def, ← abs_neg]; congr 1; ring

/-- Exact identity $p_0(T) + \rho(T) = 1/2$ holding for all $T \in \mathbb{R}$. -/
@[simp, grind =]
theorem thresholdMin_add_thresholdShift (T : ℝ) :
    thresholdMin T + thresholdShift T = 1 / 2 := by
  rw [thresholdMin_def, thresholdShift_def]
  rcases le_total T (1 / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- For $T \in [0, 1]$, the centered shift satisfies $\rho(T) \le 1/2$. -/
theorem thresholdShift_le_half {T : ℝ} (hT : T ∈ Set.Icc 0 1) : thresholdShift T ≤ 1 / 2 := by
  linarith [(thresholdMin_mem_Icc hT).1, thresholdMin_add_thresholdShift T]

/-- Integer cutoff $\kappa(K, T) = \min(\lceil K T \rceil - 1, \lfloor K (1 - T) \rfloor) \in
\mathbb{Z}$, avoiding $\mathbb{N}$-subtraction clamping at $T = 0$. -/
noncomputable def schellingKappa (K : ℕ) (T : ℝ) : ℤ :=
  min (⌈(K : ℝ) * T⌉ - 1) ⌊(K : ℝ) * (1 - T)⌋

/-- Definitional expansion of `schellingKappa`. -/
theorem schellingKappa_def (K : ℕ) (T : ℝ) :
    schellingKappa K T = min (⌈(K : ℝ) * T⌉ - 1) ⌊(K : ℝ) * (1 - T)⌋ := rfl

@[simp]
theorem schellingKappa_zero_threshold (K : ℕ) : schellingKappa K 0 = -1 := by
  simp only [schellingKappa_def, mul_zero, Int.ceil_zero, zero_sub, sub_zero, mul_one,
    Int.floor_natCast]
  exact min_eq_left (by omega)

/-- Characterization of the integer cutoff: for $K > 0$, an integer $k$ satisfies
$k / K < T$ and $k / K \le 1 - T$ if and only if $k \le \kappa(K, T)$. -/
theorem int_le_schellingKappa_iff {K : ℕ} (hK : 0 < K) (T : ℝ) (k : ℤ) :
    (k : ℝ) / (K : ℝ) < T ∧ (k : ℝ) / (K : ℝ) ≤ 1 - T ↔ k ≤ schellingKappa K T := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [schellingKappa_def, le_min_iff, div_lt_iff₀ hKpos, div_le_iff₀ hKpos,
    mul_comm T, mul_comm (1 - T), Int.le_floor]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : k < ⌈(K : ℝ) * T⌉ := by
      by_contra hge; exact not_lt_of_ge (Int.ceil_le.mp (not_lt.mp hge)) h
    omega
  · by_contra hge
    exact not_le_of_gt (show k < ⌈(K : ℝ) * T⌉ by omega) (Int.ceil_le.mpr (not_lt.mp hge))

/-- Sharp unit-width bounds $K p_0(T) - 1 \le \kappa(K, T) \le K p_0(T)$ for all $K \in \mathbb{N}$
and $T \in \mathbb{R}$. -/
theorem schellingKappa_bounds (K : ℕ) (T : ℝ) :
    (K : ℝ) * thresholdMin T - 1 ≤ (schellingKappa K T : ℝ) ∧
      (schellingKappa K T : ℝ) ≤ (K : ℝ) * thresholdMin T := by
  rw [schellingKappa_def, Int.cast_min, Int.cast_sub, Int.cast_one]
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hmin : (K : ℝ) * thresholdMin T = min ((K : ℝ) * T) ((K : ℝ) * (1 - T)) := by
    rw [thresholdMin_def, mul_min_of_nonneg _ _ hKnn]
  rw [hmin]
  refine ⟨le_min ?_ ?_, le_min ?_ ?_⟩
  · linarith [Int.le_ceil ((K : ℝ) * T), min_le_left ((K : ℝ) * T) ((K : ℝ) * (1 - T))]
  · linarith [Int.sub_one_lt_floor ((K : ℝ) * (1 - T)),
      min_le_right ((K : ℝ) * T) ((K : ℝ) * (1 - T))]
  · linarith [Int.ceil_lt_add_one ((K : ℝ) * T),
      min_le_left ((⌈(K : ℝ) * T⌉ : ℝ) - 1) (⌊(K : ℝ) * (1 - T)⌋ : ℝ)]
  · linarith [Int.floor_le ((K : ℝ) * (1 - T)),
      min_le_right ((⌈(K : ℝ) * T⌉ : ℝ) - 1) (⌊(K : ℝ) * (1 - T)⌋ : ℝ)]

/-- Normalized cutoff bounds $p_0(T) - 1/K \le \kappa(K, T)/K \le p_0(T)$ for $K > 0$. -/
theorem schellingKappa_div_bounds {K : ℕ} (hK : 0 < K) (T : ℝ) :
    thresholdMin T - 1 / (K : ℝ) ≤ (schellingKappa K T : ℝ) / (K : ℝ) ∧
      (schellingKappa K T : ℝ) / (K : ℝ) ≤ thresholdMin T := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨hl, hu⟩ := schellingKappa_bounds K T
  refine ⟨?_, (div_le_iff₀ hKpos).mpr (by linarith)⟩
  rw [sub_div' hKpos.ne', div_le_div_iff_of_pos_right hKpos]; linarith

/-- Strict half-size inequality $2 \kappa(K, T) < K$ for all $K \in \mathbb{N}$ and
$T \in \mathbb{R}$, ensuring disjointness of creation and annihilation events. -/
theorem two_mul_schellingKappa_lt (K : ℕ) (T : ℝ) : 2 * schellingKappa K T < (K : ℤ) := by
  have h1 : (schellingKappa K T : ℝ) < (K : ℝ) * T := by
    have hle : (schellingKappa K T : ℝ) ≤ (⌈(K : ℝ) * T⌉ : ℝ) - 1 := by
      exact_mod_cast min_le_left (⌈(K : ℝ) * T⌉ - 1) ⌊(K : ℝ) * (1 - T)⌋
    linarith [Int.ceil_lt_add_one ((K : ℝ) * T)]
  have h2 : (schellingKappa K T : ℝ) ≤ (K : ℝ) * (1 - T) := by
    have hle : (schellingKappa K T : ℝ) ≤ (⌊(K : ℝ) * (1 - T)⌋ : ℝ) := by
      exact_mod_cast min_le_right (⌈(K : ℝ) * T⌉ - 1) ⌊(K : ℝ) * (1 - T)⌋
    exact hle.trans (Int.floor_le _)
  exact_mod_cast (show (2 * schellingKappa K T : ℝ) < (K : ℝ) by linarith)

/-- For $K > 0$, the integer cutoff satisfies $\kappa(K, T) < K$. -/
theorem schellingKappa_lt_self {K : ℕ} (hK : 0 < K) (T : ℝ) : schellingKappa K T < (K : ℤ) := by
  have h := two_mul_schellingKappa_lt K T; omega

end Thresholds

/-! ### Site observables, flipping rates, and polynomial expansion -/

section SiteObservables

variable {d N : ℕ}

/-- Local mean field $\rho_i(\eta) = \frac{1}{|V|} \sum_{j \in V} \eta_{i + j}$ over $V + i$. -/
noncomputable def meanField (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : ℝ :=
  (∑ j ∈ V, occInd (η (i + j))) / (V.card : ℝ)

/-- Definitional expansion of `meanField`. -/
theorem meanField_def (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    meanField V i η = (∑ j ∈ V, occInd (η (i + j))) / (V.card : ℝ) := rfl

/-- Nonnegativity $0 \le \rho_i(\eta)$ of the local mean field. -/
theorem meanField_nonneg (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : 0 ≤ meanField V i η :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ occInd_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound $\rho_i(\eta) \le 1$ on the local mean field. -/
theorem meanField_le_one (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : meanField V i η ≤ 1 := by
  rw [meanField_def]
  rcases eq_or_ne V.card 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    calc ∑ j ∈ V, occInd (η (i + j)) ≤ ∑ _j ∈ V, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ occInd_le_one _
      _ = (V.card : ℝ) := by simp

/-- Coordinatewise monotonicity of $\eta \mapsto \rho_i(\eta)$. -/
theorem meanField_mono (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N) :
    Monotone (meanField V i) := by
  intro η₁ η₂ hle
  rw [meanField_def, meanField_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
  have hj := hle (i + j)
  cases h1 : η₁ (i + j) <;> cases h2 : η₂ (i + j)
  · exact le_rfl
  · norm_num
  · rw [h1, h2] at hj; simp [Bool.le_iff_imp] at hj
  · exact le_rfl

/-- Global spin flip reflects the local mean field to $1 - \rho_i(\eta)$ for nonempty $V$. -/
theorem meanField_flipConfig {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    meanField V i (flipConfig η) = 1 - meanField V i η := by
  have hK : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_pos.ne'
  rw [meanField_def, meanField_def]
  have hsum : ∑ j ∈ V, occInd (flipConfig η (i + j)) =
      (V.card : ℝ) - ∑ j ∈ V, occInd (η (i + j)) := by
    calc ∑ j ∈ V, occInd (flipConfig η (i + j))
        = ∑ j ∈ V, (1 - occInd (η (i + j))) := Finset.sum_congr rfl fun j _ ↦ by
            rw [flipConfig_apply, occInd_not, vacInd_eq_one_sub_occInd]
      _ = (V.card : ℝ) - ∑ j ∈ V, occInd (η (i + j)) := by simp [Finset.sum_sub_distrib]
  rw [hsum, sub_div, div_self hK]

@[simp, grind =]
theorem meanField_shiftConfig (V : Finset (Fin d → ZMod N)) (i j : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    meanField V j (shiftConfig i η) = meanField V (j + i) η := by
  simp only [meanField_def, shiftConfig_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_right_comm]

/-- Independence of $\rho_i(\eta)$ from $\eta_i$ whenever $0 \notin V$. -/
theorem meanField_setCoord_self {V : Finset (Fin d → ZMod N)} (h0 : (0 : Fin d → ZMod N) ∉ V)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) (b : Bool) :
    meanField V i (setCoord η i b) = meanField V i η := by
  rw [meanField_def, meanField_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i + j ≠ i := fun heq ↦ h0 (by
    have hj0 : j = 0 := by simpa using congrArg (fun x ↦ -i + x) heq
    rwa [← hj0])
  rw [setCoord_of_ne η b hne]

/-- The local mean field $\rho_i$ has cylinder support in the translated neighborhood $i + V$. -/
theorem hasCylinderSupport_meanField (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N) :
    HasCylinderSupport (V.image (fun j ↦ i + j)) (meanField V i) := fun _ _ h ↦ by
  rw [meanField_def, meanField_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h (i + j) (Finset.mem_image_of_mem _ hj)]

/-- Fraction $r_i(\eta) = \frac{1}{|V|} \sum_{j \in V} \mathbf{1}_{\eta_i = \eta_{i + j}}$ of
neighbors in $V + i$ sharing the spin of site $i$. -/
noncomputable def sameFrac (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : ℝ :=
  (∑ j ∈ V, if η i = η (i + j) then (1 : ℝ) else 0) / (V.card : ℝ)

/-- Definitional expansion of `sameFrac`. -/
theorem sameFrac_def (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    sameFrac V i η = (∑ j ∈ V, if η i = η (i + j) then (1 : ℝ) else 0) / (V.card : ℝ) := rfl

/-- Relation $r_i(\eta) = \rho_i(\eta)\mathbf{n}(\eta_i) + (1 - \rho_i(\eta))\mathbf{v}(\eta_i)$
between the same-spin fraction and the local mean field for nonempty $V$. -/
theorem sameFrac_eq_meanField {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    sameFrac V i η = meanField V i η * occInd (η i) + (1 - meanField V i η) * vacInd (η i) := by
  have hK : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_pos.ne'
  rw [sameFrac_def, meanField_def]
  cases hi : η i
  · simp only [occInd_false, mul_zero, vacInd_false, mul_one, zero_add]
    have hsum : ∑ j ∈ V, (if false = η (i + j) then (1 : ℝ) else 0) =
        (V.card : ℝ) - ∑ j ∈ V, occInd (η (i + j)) := by
      calc ∑ j ∈ V, (if false = η (i + j) then (1 : ℝ) else 0)
          = ∑ j ∈ V, (1 - occInd (η (i + j))) :=
            Finset.sum_congr rfl fun j _ ↦ by cases η (i + j) <;> norm_num
        _ = (V.card : ℝ) - ∑ j ∈ V, occInd (η (i + j)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, sub_div, div_self hK]
  · simp only [occInd_true, mul_one, vacInd_true, mul_zero, add_zero]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by cases η (i + j) <;> norm_num

/-- Flipping the spin at site $i$ replaces $r_i(\eta)$ by $1 - r_i(\eta)$ when $0 \notin V$ and
$V$ is nonempty. -/
theorem sameFrac_flipAt {V : Finset (Fin d → ZMod N)} (h0 : (0 : Fin d → ZMod N) ∉ V)
    (hV : V.Nonempty) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    sameFrac V i (setCoord η i (!η i)) = 1 - sameFrac V i η := by
  rw [sameFrac_eq_meanField hV, sameFrac_eq_meanField hV, meanField_setCoord_self h0,
    setCoord_same, occInd_not, vacInd_not]
  cases η i <;> simp

@[simp, grind =]
theorem sameFrac_flipConfig (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : sameFrac V i (flipConfig η) = sameFrac V i η := by
  simp only [sameFrac_def, flipConfig_apply, Bool.not_inj_iff]

@[simp, grind =]
theorem sameFrac_shiftConfig (V : Finset (Fin d → ZMod N)) (i j : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    sameFrac V j (shiftConfig i η) = sameFrac V (j + i) η := by
  simp only [sameFrac_def, shiftConfig_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp only [add_right_comm]

/-- Particle creation rate $c_i^+(\eta) = \mathbf{1}_{\rho_i(\eta) \ge 1 - \kappa(|V|, T)/|V|}$. -/
noncomputable def cPlusConfig (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  if 1 - (schellingKappa V.card T : ℝ) / (V.card : ℝ) ≤ meanField V i η then 1 else 0

/-- Definitional expansion of `cPlusConfig`. -/
theorem cPlusConfig_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cPlusConfig V T i η =
      if 1 - (schellingKappa V.card T : ℝ) / (V.card : ℝ) ≤ meanField V i η then 1 else 0 := rfl

/-- Particle annihilation rate $c_i^-(\eta) = \mathbf{1}_{\rho_i(\eta) \le \kappa(|V|, T)/|V|}$. -/
noncomputable def cMinusConfig (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  if meanField V i η ≤ (schellingKappa V.card T : ℝ) / (V.card : ℝ) then 1 else 0

/-- Definitional expansion of `cMinusConfig`. -/
theorem cMinusConfig_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cMinusConfig V T i η =
      if meanField V i η ≤ (schellingKappa V.card T : ℝ) / (V.card : ℝ) then 1 else 0 := rfl

/-- Schelling spin-flipping rate $c_i(\eta) = \mathbf{1}_{r_i(\eta) < T,\ r_i(\eta) \le 1 - T}$. -/
noncomputable def cFlipConfig (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  if sameFrac V i η < T ∧ sameFrac V i η ≤ 1 - T then 1 else 0

/-- Definitional expansion of `cFlipConfig`. -/
theorem cFlipConfig_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cFlipConfig V T i η = if sameFrac V i η < T ∧ sameFrac V i η ≤ 1 - T then 1 else 0 := rfl

/-- Nonnegativity $0 \le c_i^+(\eta)$ of the creation rate. -/
theorem cPlusConfig_nonneg (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : 0 ≤ cPlusConfig V T i η := by
  rw [cPlusConfig_def]; split_ifs <;> norm_num

/-- Upper bound $c_i^+(\eta) \le 1$ on the creation rate. -/
theorem cPlusConfig_le_one (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : cPlusConfig V T i η ≤ 1 := by
  rw [cPlusConfig_def]; split_ifs <;> norm_num

/-- Nonnegativity $0 \le c_i^-(\eta)$ of the annihilation rate. -/
theorem cMinusConfig_nonneg (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : 0 ≤ cMinusConfig V T i η := by
  rw [cMinusConfig_def]; split_ifs <;> norm_num

/-- Upper bound $c_i^-(\eta) \le 1$ on the annihilation rate. -/
theorem cMinusConfig_le_one (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : cMinusConfig V T i η ≤ 1 := by
  rw [cMinusConfig_def]; split_ifs <;> norm_num

/-- Coordinatewise monotonicity of the creation rate $c_i^+$. -/
theorem cPlusConfig_mono (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N) :
    Monotone (cPlusConfig V T i) := fun _ _ hle ↦ by
  rw [cPlusConfig_def, cPlusConfig_def]
  have hmf := meanField_mono V i hle
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hmf) h2
  · norm_num
  · exact le_rfl

/-- Coordinatewise antitonicity of the annihilation rate $c_i^-$. -/
theorem cMinusConfig_anti (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N) :
    Antitone (cMinusConfig V T i) := fun _ _ hle ↦ by
  rw [cMinusConfig_def, cMinusConfig_def]
  have hmf := meanField_mono V i hle
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hmf.trans h1) h2
  · norm_num
  · exact le_rfl

/-- The creation rate $c_i^+$ has cylinder support in $i + V$. -/
theorem hasCylinderSupport_cPlusConfig (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) : HasCylinderSupport (V.image (fun j ↦ i + j)) (cPlusConfig V T i) :=
  fun _ _ h ↦ by rw [cPlusConfig_def, cPlusConfig_def, hasCylinderSupport_meanField V i h]

/-- The annihilation rate $c_i^-$ has cylinder support in $i + V$. -/
theorem hasCylinderSupport_cMinusConfig (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) : HasCylinderSupport (V.image (fun j ↦ i + j)) (cMinusConfig V T i) :=
  fun _ _ h ↦ by rw [cMinusConfig_def, cMinusConfig_def, hasCylinderSupport_meanField V i h]

/-- Decomposition $c_i(\eta) = c_i^+(\eta)\mathbf{v}(\eta_i) + c_i^-(\eta)\mathbf{n}(\eta_i)$
of the Schelling flipping rate into creation and annihilation parts for nonempty $V$. -/
theorem cFlipConfig_eq {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cFlipConfig V T i η =
      cPlusConfig V T i η * vacInd (η i) + cMinusConfig V T i η * occInd (η i) := by
  have hKpos : 0 < V.card := hV.card_pos
  have hKr : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hKpos
  let k : ℕ := (V.filter (fun j ↦ η i = η (i + j))).card
  have hsame : sameFrac V i η = ((k : ℤ) : ℝ) / (V.card : ℝ) := by
    rw [sameFrac_def]; congr 1; simp [k, Finset.sum_boole]
  have hiff : sameFrac V i η < T ∧ sameFrac V i η ≤ 1 - T ↔
      sameFrac V i η ≤ (schellingKappa V.card T : ℝ) / (V.card : ℝ) := by
    rw [hsame, int_le_schellingKappa_iff hKpos T (k : ℤ), div_le_div_iff_of_pos_right hKr,
      Int.cast_le]
  rw [cFlipConfig_def, if_congr hiff rfl rfl, sameFrac_eq_meanField hV,
    cPlusConfig_def, cMinusConfig_def]
  cases hi : η i
  · simp only [occInd_false, mul_zero, vacInd_false, mul_one, zero_add, add_zero]
    exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  · simp only [occInd_true, mul_one, vacInd_true, mul_zero, add_zero, zero_add]

/-- Disjointness of creation and annihilation events: $c_i^+(\eta) + c_i^-(\eta) \le 1$ for
every nonempty neighborhood $V$. -/
theorem cPlusConfig_add_cMinusConfig_le_one {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cPlusConfig V T i η + cMinusConfig V T i η ≤ 1 := by
  have hKr : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have h2k : 2 * (schellingKappa V.card T : ℝ) < (V.card : ℝ) := by
    exact_mod_cast two_mul_schellingKappa_lt V.card T
  rw [cPlusConfig_def, cMinusConfig_def]
  split_ifs with h1 h2
  · exfalso
    have hle : 1 ≤ 2 * ((schellingKappa V.card T : ℝ) / (V.card : ℝ)) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ hKr] at hle
    linarith
  · norm_num
  · norm_num
  · norm_num

/-- Global spin flip exchanges $c_i^+$ with $c_i^-$ for nonempty $V$. -/
theorem cPlusConfig_flipConfig {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cPlusConfig V T i (flipConfig η) = cMinusConfig V T i η := by
  rw [cPlusConfig_def, cMinusConfig_def, meanField_flipConfig hV]
  exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl

/-- Global spin flip exchanges $c_i^-$ with $c_i^+$ for nonempty $V$. -/
theorem cMinusConfig_flipConfig {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cMinusConfig V T i (flipConfig η) = cPlusConfig V T i η := by
  rw [← cPlusConfig_flipConfig hV, flipConfig_flipConfig]

@[simp, grind =]
theorem cFlipConfig_flipConfig (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    cFlipConfig V T i (flipConfig η) = cFlipConfig V T i η := by
  simp only [cFlipConfig_def, sameFrac_flipConfig]

@[simp, grind =]
theorem cPlusConfig_shiftConfig (V : Finset (Fin d → ZMod N)) (T : ℝ) (i j : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    cPlusConfig V T j (shiftConfig i η) = cPlusConfig V T (j + i) η := by
  simp only [cPlusConfig_def, meanField_shiftConfig]

@[simp, grind =]
theorem cMinusConfig_shiftConfig (V : Finset (Fin d → ZMod N)) (T : ℝ) (i j : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    cMinusConfig V T j (shiftConfig i η) = cMinusConfig V T (j + i) η := by
  simp only [cMinusConfig_def, meanField_shiftConfig]

@[simp, grind =]
theorem cFlipConfig_shiftConfig (V : Finset (Fin d → ZMod N)) (T : ℝ) (i j : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    cFlipConfig V T j (shiftConfig i η) = cFlipConfig V T (j + i) η := by
  simp only [cFlipConfig_def, sameFrac_shiftConfig]

/-- Polynomial monomial $c_A^+(\eta) = \prod_{j \in A} (1 - \eta_j) \prod_{j \in V \setminus A}
\eta_j$ indexing configurations whose vacant neighborhood sites equal $A \subseteq V$. -/
def cSubsetPlus (V A : Finset (Fin d → ZMod N)) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  (∏ j ∈ A, vacInd (η j)) * (∏ j ∈ V \ A, occInd (η j))

/-- Definitional expansion of `cSubsetPlus`. -/
theorem cSubsetPlus_def (V A : Finset (Fin d → ZMod N)) (η : (Fin d → ZMod N) → Bool) :
    cSubsetPlus V A η = (∏ j ∈ A, vacInd (η j)) * (∏ j ∈ V \ A, occInd (η j)) := rfl

/-- Polynomial monomial $c_A^-(\eta) = \prod_{j \in A} \eta_j \prod_{j \in V \setminus A}
(1 - \eta_j)$ indexing configurations whose occupied neighborhood sites equal $A \subseteq V$. -/
def cSubsetMinus (V A : Finset (Fin d → ZMod N)) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  (∏ j ∈ A, occInd (η j)) * (∏ j ∈ V \ A, vacInd (η j))

/-- Definitional expansion of `cSubsetMinus`. -/
theorem cSubsetMinus_def (V A : Finset (Fin d → ZMod N)) (η : (Fin d → ZMod N) → Bool) :
    cSubsetMinus V A η = (∏ j ∈ A, occInd (η j)) * (∏ j ∈ V \ A, vacInd (η j)) := rfl

@[simp, grind =]
theorem cSubsetPlus_flipConfig (V A : Finset (Fin d → ZMod N)) (η : (Fin d → ZMod N) → Bool) :
    cSubsetPlus V A (flipConfig η) = cSubsetMinus V A η := by
  simp only [cSubsetPlus_def, cSubsetMinus_def, flipConfig_apply, vacInd_not, occInd_not]

@[simp, grind =]
theorem cSubsetMinus_flipConfig (V A : Finset (Fin d → ZMod N)) (η : (Fin d → ZMod N) → Bool) :
    cSubsetMinus V A (flipConfig η) = cSubsetPlus V A η := by
  simp only [cSubsetPlus_def, cSubsetMinus_def, flipConfig_apply, vacInd_not, occInd_not]

/-- For $A \subseteq V$, `cSubsetPlus V A η` is the indicator of
$\{j \in V \mid \eta_j = \mathrm{false}\} = A$. -/
theorem cSubsetPlus_eq_ite {V A : Finset (Fin d → ZMod N)} (hAV : A ⊆ V)
    (η : (Fin d → ZMod N) → Bool) :
    cSubsetPlus V A η = if V.filter (fun j ↦ η j = false) = A then 1 else 0 := by
  rw [cSubsetPlus_def]
  split_ifs with h
  · have h1 : ∏ j ∈ A, vacInd (η j) = 1 := Finset.prod_eq_one fun j hj ↦ by
      have := (Finset.mem_filter.mp (h.symm ▸ hj)).2; simp [this]
    have h2 : ∏ j ∈ V \ A, occInd (η j) = 1 := Finset.prod_eq_one fun j hj ↦ by
      rw [Finset.mem_sdiff] at hj
      cases hη : η j
      · exact absurd (h ▸ Finset.mem_filter.mpr ⟨hj.1, hη⟩) hj.2
      · simp
    rw [h1, h2, mul_one]
  · by_cases hA : ∀ j ∈ A, η j = false
    · have hne : ∃ j ∈ V \ A, η j = false := by
        by_contra hall; push Not at hall; apply h; ext j
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hjV, hjf⟩ ↦ ?_, fun hjA ↦ ⟨hAV hjA, hA j hjA⟩⟩
        by_contra hjA; exact hall j (Finset.mem_sdiff.mpr ⟨hjV, hjA⟩) hjf
      rcases hne with ⟨j, hj, hjf⟩
      rw [Finset.prod_eq_zero hj (by simp [hjf]), mul_zero]
    · push Not at hA; rcases hA with ⟨j, hjA, hne⟩
      rw [Finset.prod_eq_zero hjA (by cases hη : η j <;> simp_all), zero_mul]

/-- For $A \subseteq V$, `cSubsetMinus V A η` is the indicator of
$\{j \in V \mid \eta_j = \mathrm{true}\} = A$. -/
theorem cSubsetMinus_eq_ite {V A : Finset (Fin d → ZMod N)} (hAV : A ⊆ V)
    (η : (Fin d → ZMod N) → Bool) :
    cSubsetMinus V A η = if V.filter (fun j ↦ η j = true) = A then 1 else 0 := by
  rw [← cSubsetPlus_flipConfig, cSubsetPlus_eq_ite hAV]
  have hfilt : V.filter (fun j ↦ flipConfig η j = false) = V.filter (fun j ↦ η j = true) := by
    ext j; simp
  rw [hfilt]

/-- Polynomial expansion of the creation rate $c_0^+(\eta)$ over subsets $A \subseteq V$ with
$|A| \le \kappa(|V|, T)$. -/
theorem cPlusConfig_zero_eq_sum {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    cPlusConfig V T 0 η =
      ∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T),
        cSubsetPlus V A η := by
  let A₀ : Finset (Fin d → ZMod N) := V.filter (fun j ↦ η j = false)
  have hsum : ∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T),
      cSubsetPlus V A η =
      ∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T),
        if A₀ = A then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun A hA ↦
      cSubsetPlus_eq_ite (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) η
  rw [hsum, Finset.sum_ite_eq]
  have hmem : A₀ ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T) ↔
      (A₀.card : ℤ) ≤ schellingKappa V.card T := by simp [A₀]
  have hcard : (A₀.card : ℝ) + (∑ j ∈ V, occInd (η j)) = (V.card : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := V) (p := fun j ↦ η j = false)
    have hocc : ∑ j ∈ V, occInd (η j) = ((V.filter (fun j ↦ ¬ η j = false)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases η j <;> simp
    rw [hocc]; exact_mod_cast hpart
  have hKr : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hiff : (A₀.card : ℤ) ≤ schellingKappa V.card T ↔
      1 - (schellingKappa V.card T : ℝ) / (V.card : ℝ) ≤ meanField V 0 η := by
    rw [meanField_def]; simp only [zero_add]
    rw [← Int.cast_le (R := ℝ), Int.cast_natCast, ← div_self hKr.ne', ← sub_div,
      div_le_div_iff_of_pos_right hKr]
    constructor <;> intro h <;> linarith
  rw [cPlusConfig_def]; simp only [hmem, hiff]

/-- Polynomial expansion of the annihilation rate $c_0^-(\eta)$ over subsets $A \subseteq V$ with
$|A| \le \kappa(|V|, T)$. -/
theorem cMinusConfig_zero_eq_sum {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    cMinusConfig V T 0 η =
      ∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T),
        cSubsetMinus V A η := by
  rw [← cPlusConfig_flipConfig hV, cPlusConfig_zero_eq_sum hV]
  exact Finset.sum_congr rfl fun A _ ↦ cSubsetPlus_flipConfig V A η

end SiteObservables

/-! ### Bernoulli product measure and discrete drift `G`, `H` -/

section DiscreteDrift

variable {d N : ℕ}

private lemma projIcc_one_sub (x : ℝ) :
    Set.projIcc 0 1 zero_le_one (1 - x) = unitInterval.symm (Set.projIcc 0 1 zero_le_one x) := by
  ext
  simp only [Set.coe_projIcc, unitInterval.coe_symm_eq]
  rcases le_total x 0 with hx0 | hx0
  · rw [min_eq_right (by linarith : x ≤ 1), max_eq_left hx0,
      min_eq_left (by linarith : (1 : ℝ) ≤ 1 - x), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx0, min_eq_right (by linarith : 1 - x ≤ 1),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1 - x)]
    · rw [min_eq_left hx1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        min_eq_right (by linarith : 1 - x ≤ 1), max_eq_left (by linarith : 1 - x ≤ 0)]
      ring

private lemma abs_projIcc_sub_le (a b : ℝ) (hab : a ≤ b) (x y : ℝ) :
    |(Set.projIcc a b hab x : ℝ) - (Set.projIcc a b hab y : ℝ)| ≤ |x - y| := by
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc hab).dist_le_mul x y

/-- Product Bernoulli measure $\nu_u = \bigotimes_{i} \mathrm{Ber}(\mathrm{proj}_{[0, 1]}(u_i))$
associated to a real profile $u$. -/
noncomputable def bernoulliProdProfile (u : (Fin d → ZMod N) → ℝ) :
    Measure ((Fin d → ZMod N) → Bool) :=
  bernoulliProdMeasure fun i ↦ Set.projIcc 0 1 zero_le_one (u i)

/-- Definitional expansion of `bernoulliProdProfile`. -/
theorem bernoulliProdProfile_def (u : (Fin d → ZMod N) → ℝ) :
    bernoulliProdProfile u =
      bernoulliProdMeasure fun i ↦ Set.projIcc 0 1 zero_le_one (u i) := rfl

/-- Every `bernoulliProdProfile u` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliProdProfile (u : (Fin d → ZMod N) → ℝ) :
    IsProbabilityMeasure (bernoulliProdProfile u) := by
  rw [bernoulliProdProfile_def]; infer_instance

/-- Pushing `bernoulliProdProfile u` forward under `flipConfig` reflects the profile to $1 - u$. -/
theorem map_flipConfig_bernoulliProdProfile (u : (Fin d → ZMod N) → ℝ) :
    (bernoulliProdProfile u).map flipConfig = bernoulliProdProfile (fun i ↦ 1 - u i) := by
  rw [bernoulliProdProfile_def, bernoulliProdProfile_def, map_flipConfig_bernoulliProdMeasure]
  congr 1; funext i; exact (projIcc_one_sub (u i)).symm

/-- Pushing `bernoulliProdProfile u` forward under `shiftConfig i` translates the profile by $i$. -/
theorem map_shiftConfig_bernoulliProdProfile (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) :
    (bernoulliProdProfile u).map (shiftConfig i) =
      bernoulliProdProfile (fun j ↦ u (j + i)) := by
  have heq : shiftConfig i =
      MeasurableEquiv.piCongrLeft (fun _ : Fin d → ZMod N ↦ Bool) (Equiv.addRight (-i)) := by
    ext η x; rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]; simp
  have hp : (fun j ↦ Set.projIcc 0 1 zero_le_one (u j)) =
      fun a ↦ Set.projIcc 0 1 zero_le_one (u (Equiv.addRight (-i) a + i)) := by
    funext a; simp
  rw [bernoulliProdProfile_def, bernoulliProdProfile_def, heq, hp]
  exact map_piCongrLeft_bernoulliProdMeasure
    (fun j ↦ Set.projIcc 0 1 zero_le_one (u (j + i))) (Equiv.addRight (-i))

/-- Expected creation rate $c_i^+(u) = \mathbb{E}_{\nu_u}[c_i^+(\eta)]$. -/
noncomputable def cPlusProfile (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) : ℝ :=
  ∫ η, cPlusConfig V T i η ∂bernoulliProdProfile u

/-- Definitional expansion of `cPlusProfile`. -/
theorem cPlusProfile_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cPlusProfile V T i u = ∫ η, cPlusConfig V T i η ∂bernoulliProdProfile u := rfl

/-- Expected annihilation rate $c_i^-(u) = \mathbb{E}_{\nu_u}[c_i^-(\eta)]$. -/
noncomputable def cMinusProfile (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) : ℝ :=
  ∫ η, cMinusConfig V T i η ∂bernoulliProdProfile u

/-- Definitional expansion of `cMinusProfile`. -/
theorem cMinusProfile_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cMinusProfile V T i u = ∫ η, cMinusConfig V T i η ∂bernoulliProdProfile u := rfl

/-- Probability representation $c_i^+(u) = \nu_u(\rho_i(\eta) \ge 1 - \kappa(|V|, T)/|V|)$. -/
theorem cPlusProfile_eq_measureReal (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cPlusProfile V T i u =
      (bernoulliProdProfile u).real
        {η | 1 - (schellingKappa V.card T : ℝ) / (V.card : ℝ) ≤ meanField V i η} := by
  have hm : MeasurableSet {η : (Fin d → ZMod N) → Bool |
      1 - (schellingKappa V.card T : ℝ) / (V.card : ℝ) ≤ meanField V i η} :=
    measurableSet_le measurable_const (hasCylinderSupport_meanField V i).measurable
  rw [cPlusProfile_def, ← integral_indicator_one hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  simp only [cPlusConfig_def, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]

/-- Probability representation $c_i^-(u) = \nu_u(\rho_i(\eta) \le \kappa(|V|, T)/|V|)$. -/
theorem cMinusProfile_eq_measureReal (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cMinusProfile V T i u =
      (bernoulliProdProfile u).real
        {η | meanField V i η ≤ (schellingKappa V.card T : ℝ) / (V.card : ℝ)} := by
  have hm : MeasurableSet {η : (Fin d → ZMod N) → Bool |
      meanField V i η ≤ (schellingKappa V.card T : ℝ) / (V.card : ℝ)} :=
    measurableSet_le (hasCylinderSupport_meanField V i).measurable measurable_const
  rw [cMinusProfile_def, ← integral_indicator_one hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  simp only [cMinusConfig_def, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]

/-- Nonnegativity $0 \le c_i^+(u)$ of the expected creation rate. -/
theorem cPlusProfile_nonneg (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) : 0 ≤ cPlusProfile V T i u :=
  integral_nonneg fun η ↦ cPlusConfig_nonneg V T i η

/-- Upper bound $c_i^+(u) \le 1$ on the expected creation rate. -/
theorem cPlusProfile_le_one (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) : cPlusProfile V T i u ≤ 1 := by
  rw [cPlusProfile_eq_measureReal]; exact measureReal_le_one

/-- Nonnegativity $0 \le c_i^-(u)$ of the expected annihilation rate. -/
theorem cMinusProfile_nonneg (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) : 0 ≤ cMinusProfile V T i u :=
  integral_nonneg fun η ↦ cMinusConfig_nonneg V T i η

/-- Upper bound $c_i^-(u) \le 1$ on the expected annihilation rate. -/
theorem cMinusProfile_le_one (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) : cMinusProfile V T i u ≤ 1 := by
  rw [cMinusProfile_eq_measureReal]; exact measureReal_le_one

/-- Sum bound $c_i^+(u) + c_i^-(u) \le 1$ for nonempty $V$. -/
theorem cPlusProfile_add_cMinusProfile_le_one {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cPlusProfile V T i u + cMinusProfile V T i u ≤ 1 := by
  have hi1 := (hasCylinderSupport_cPlusConfig V T i).integrable (bernoulliProdProfile u)
  have hi2 := (hasCylinderSupport_cMinusConfig V T i).integrable (bernoulliProdProfile u)
  rw [cPlusProfile_def, cMinusProfile_def, ← integral_add hi1 hi2]
  calc ∫ η, (cPlusConfig V T i η + cMinusConfig V T i η) ∂bernoulliProdProfile u
      ≤ ∫ _η, (1 : ℝ) ∂bernoulliProdProfile u :=
        integral_mono (hi1.add hi2) (integrable_const 1)
          (fun η ↦ cPlusConfig_add_cMinusConfig_le_one hV T i η)
    _ = 1 := by simp

/-- Reflection symmetry $c_i^+(1 - u) = c_i^-(u)$ for nonempty $V$. -/
theorem cPlusProfile_one_sub {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cPlusProfile V T i (fun j ↦ 1 - u j) = cMinusProfile V T i u := by
  rw [cPlusProfile_def, ← map_flipConfig_bernoulliProdProfile,
    integral_map measurable_flipConfig.aemeasurable
      (hasCylinderSupport_cPlusConfig V T i).measurable.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ cPlusConfig_flipConfig hV T i η)

/-- Reflection symmetry $c_i^-(1 - u) = c_i^+(u)$ for nonempty $V$. -/
theorem cMinusProfile_one_sub {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    cMinusProfile V T i (fun j ↦ 1 - u j) = cPlusProfile V T i u := by
  have h := cPlusProfile_one_sub hV T i (fun j ↦ 1 - u j)
  simpa only [sub_sub_cancel] using h.symm

/-- Translation covariance $c_i^+(u) = c_0^+(\tau_i u)$ of the expected creation rate. -/
theorem cPlusProfile_shift (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) :
    cPlusProfile V T i u = cPlusProfile V T 0 (fun j ↦ u (j + i)) := by
  rw [cPlusProfile_def, cPlusProfile_def, ← map_shiftConfig_bernoulliProdProfile i u,
    integral_map (measurable_shiftConfig i).aemeasurable
      (hasCylinderSupport_cPlusConfig V T 0).measurable.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by simp)

/-- Translation covariance $c_i^-(u) = c_0^-(\tau_i u)$ of the expected annihilation rate. -/
theorem cMinusProfile_shift (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u : (Fin d → ZMod N) → ℝ) :
    cMinusProfile V T i u = cMinusProfile V T 0 (fun j ↦ u (j + i)) := by
  rw [cMinusProfile_def, cMinusProfile_def, ← map_shiftConfig_bernoulliProdProfile i u,
    integral_map (measurable_shiftConfig i).aemeasurable
      (hasCylinderSupport_cMinusConfig V T 0).measurable.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by simp)

private lemma integral_bernoulliProdMeasure_occInd {ι : Type*} (p : ι → unitInterval) (i : ι) :
    ∫ ω, occInd (ω i) ∂bernoulliProdMeasure p = (p i : ℝ) := by
  have hm : MeasurableSet {ω : ι → Bool | ω i = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have heq : (fun ω : ι → Bool ↦ occInd (ω i)) = {ω | ω i = true}.indicator 1 := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    cases ω i <;> simp
  rw [heq, integral_indicator_one hm, bernoulliProdMeasure_real_eval_true]

private lemma integral_bernoulliProdMeasure_vacInd {ι : Type*} (p : ι → unitInterval) (i : ι) :
    ∫ ω, vacInd (ω i) ∂bernoulliProdMeasure p = 1 - (p i : ℝ) := by
  have hm : MeasurableSet {ω : ι → Bool | ω i = false} :=
    (measurableSet_singleton false).preimage (measurable_pi_apply i)
  have heq : (fun ω : ι → Bool ↦ vacInd (ω i)) = {ω | ω i = false}.indicator 1 := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    cases ω i <;> simp
  rw [heq, integral_indicator_one hm, bernoulliProdMeasure_real_eval_false]

private lemma integral_cSubsetPlus {V A : Finset (Fin d → ZMod N)} (hAV : A ⊆ V)
    (p : (Fin d → ZMod N) → unitInterval) :
    ∫ η, cSubsetPlus V A η ∂bernoulliProdMeasure p =
      (∏ j ∈ A, (1 - (p j : ℝ))) * (∏ j ∈ V \ A, (p j : ℝ)) := by
  let f : V → Bool → ℝ := fun j b ↦ if j.1 ∈ A then vacInd b else occInd b
  have hprod : ∀ η : (Fin d → ZMod N) → Bool, cSubsetPlus V A η = ∏ j : V, f j (η j.1) := by
    intro η
    rw [cSubsetPlus_def, Finset.prod_coe_sort V
      (fun j ↦ if j ∈ A then vacInd (η j) else occInd (η j)),
      Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAV,
      ← Finset.sdiff_eq_filter]
  simp_rw [hprod]
  have hind : iIndepFun (fun (j : V) (η : (Fin d → ZMod N) → Bool) ↦ η j.1)
      (bernoulliProdMeasure p) :=
    (iIndepFun_eval_bernoulliProdMeasure p).precomp Subtype.val_injective
  rw [hind.integral_fun_prod_comp (f := f)
    (fun j ↦ (measurable_pi_apply j.1).aemeasurable)
    (fun j ↦ (measurable_of_countable _).aestronglyMeasurable)]
  have hterm : ∀ j : V,
      (∫ η, f j (η j.1) ∂bernoulliProdMeasure p) =
        if j.1 ∈ A then 1 - (p j.1 : ℝ) else (p j.1 : ℝ) := fun j ↦ by
    dsimp only [f]
    split_ifs
    · exact integral_bernoulliProdMeasure_vacInd p j.1
    · exact integral_bernoulliProdMeasure_occInd p j.1
  simp_rw [hterm]
  rw [Finset.prod_coe_sort V (fun j ↦ if j ∈ A then 1 - (p j : ℝ) else (p j : ℝ)),
    Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAV,
    ← Finset.sdiff_eq_filter]

/-- Multilinear polynomial expansion of $c_0^+(u)$ under `bernoulliProdProfile u`. -/
theorem cPlusProfile_zero_eq_sum {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) :
    cPlusProfile V T 0 u =
      ∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T),
        (∏ j ∈ A, (1 - (Set.projIcc 0 1 zero_le_one (u j) : ℝ))) *
          (∏ j ∈ V \ A, (Set.projIcc 0 1 zero_le_one (u j) : ℝ)) := by
  rw [cPlusProfile_def]
  simp_rw [cPlusConfig_zero_eq_sum hV T]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun A hA ↦
      integral_cSubsetPlus (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) _
  · intro A hA
    have hAV := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hcs : HasCylinderSupport V (cSubsetPlus V A) := fun _ _ h ↦ by
      rw [cSubsetPlus_def, cSubsetPlus_def]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j hj ↦ by rw [h j (hAV hj)])
        (Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.mem_sdiff.mp hj).1])
    exact hcs.integrable _

private lemma integral_bernoulliProdMeasure_eq_of_hasCylinderSupport {ι : Type*}
    {S : Finset ι} {f : (ι → Bool) → ℝ} (hf : HasCylinderSupport S f)
    {p q : ι → unitInterval} (hpq : ∀ i ∈ S, p i = q i) :
    ∫ ω, f ω ∂bernoulliProdMeasure p = ∫ ω, f ω ∂bernoulliProdMeasure q := by
  rcases (hasCylinderSupport_iff_exists_comp_restrict S f).mp hf with ⟨g, rfl⟩
  have hm : Measurable (Set.domRestrict (π := fun _ : ι ↦ Bool) (S : Set ι)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply x.1
  have hmap : ∀ r : ι → unitInterval,
      ∫ ω, (g ∘ S.restrict) ω ∂bernoulliProdMeasure r =
        ∫ ζ, g ζ ∂bernoulliProdMeasure (fun i : (S : Set ι) ↦ r i) := fun r ↦ by
    rw [← map_domRestrict_bernoulliProdMeasure r (S : Set ι),
      integral_map hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable]
    rfl
  rw [hmap p, hmap q]
  congr 2; funext ⟨i, hi⟩; exact hpq i hi

private lemma abs_integral_bernoulliProdMeasure_sub_single_coord {ι : Type*}
    [DecidableEq ι] {S : Finset ι} {f : (ι → Bool) → ℝ} (hf : HasCylinderSupport S f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    (p : ι → unitInterval) (k : ι) (r : unitInterval) :
    |∫ ω, f ω ∂bernoulliProdMeasure p -
        ∫ ω, f ω ∂bernoulliProdMeasure (Function.update p k r)| ≤
      |(p k : ℝ) - (r : ℝ)| := by
  let A : Set ι := {k}
  let q : ι → unitInterval := Function.update p k r
  have hcompl : (fun j : (Aᶜ : Set ι) ↦ q j) = fun j : (Aᶜ : Set ι) ↦ p j := by
    funext ⟨j, hj⟩; exact Function.update_of_ne (Set.mem_compl_singleton_iff.mp hj) r p
  have hsplit : ∀ (p' : ι → unitInterval),
      ∫ ω, f ω ∂bernoulliProdMeasure p' =
        ∫ y : (Aᶜ : Set ι) → Bool,
          ((p' k : ℝ) * f ((splitSetMeasurableEquiv A).symm (fun _ ↦ true, y)) +
            (1 - (p' k : ℝ)) * f ((splitSetMeasurableEquiv A).symm (fun _ ↦ false, y)))
          ∂bernoulliProdMeasure (fun j : (Aᶜ : Set ι) ↦ p' j) := by
    intro p'
    let ν₁ := bernoulliProdMeasure (fun j : A ↦ p' j)
    let ν₂ := bernoulliProdMeasure (fun j : (Aᶜ : Set ι) ↦ p' j)
    have hmp := measurePreserving_splitSetMeasurableEquiv p' A
    have h1 : ∫ ω, f ω ∂bernoulliProdMeasure p' =
        ∫ z, f ((splitSetMeasurableEquiv A).symm z) ∂(ν₁.prod ν₂) := by
      rw [← hmp.map_eq, integral_map (f := fun z ↦ f ((splitSetMeasurableEquiv A).symm z))
        (splitSetMeasurableEquiv A).measurable.aemeasurable
        (hf.measurable.comp (splitSetMeasurableEquiv A).symm.measurable).aestronglyMeasurable]
      simp only [MeasurableEquiv.symm_apply_apply]
    rw [h1]
    have hint : Integrable (fun z : (A → Bool) × ((Aᶜ : Set ι) → Bool) ↦
        f ((splitSetMeasurableEquiv A).symm z)) (ν₁.prod ν₂) :=
      Integrable.of_bound
        (hf.measurable.comp (splitSetMeasurableEquiv A).symm.measurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _)
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [ν₁]
    rw [integral_bernoulliProdMeasure_fintype]
    let t : A → Bool := fun _ ↦ true
    let fl : A → Bool := fun _ ↦ false
    have huniv : (Finset.univ : Finset (A → Bool)) = {t, fl} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x ⟨k, rfl⟩
      · right; funext ⟨j, hj⟩; obtain rfl : j = k := hj; exact hx
      · left; funext ⟨j, hj⟩; obtain rfl : j = k := hj; exact hx
    have hne : t ≠ fl := fun h ↦ by have := congr_fun h ⟨k, rfl⟩; simp [t, fl] at this
    rw [tsum_fintype, huniv, Finset.sum_pair hne]
    simp [t, fl]
    rfl
  rw [hsplit p, hsplit q, hcompl, show (q k : ℝ) = (r : ℝ) by simp [q]]
  set ν₂ := bernoulliProdMeasure (fun j : (Aᶜ : Set ι) ↦ p j)
  let gT : ((Aᶜ : Set ι) → Bool) → ℝ :=
    fun y ↦ f ((splitSetMeasurableEquiv A).symm (fun _ ↦ true, y))
  let gF : ((Aᶜ : Set ι) → Bool) → ℝ :=
    fun y ↦ f ((splitSetMeasurableEquiv A).symm (fun _ ↦ false, y))
  have hint_t : Integrable gT ν₂ :=
    Integrable.of_bound
      (hf.measurable.comp ((splitSetMeasurableEquiv A).symm.measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _)
  have hint_f : Integrable gF ν₂ :=
    Integrable.of_bound
      (hf.measurable.comp ((splitSetMeasurableEquiv A).symm.measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _)
  have hint_lhs : Integrable (fun y ↦ (p k : ℝ) * gT y + (1 - (p k : ℝ)) * gF y) ν₂ :=
    (hint_t.const_mul _).add (hint_f.const_mul _)
  have hint_rhs : Integrable (fun y ↦ (r : ℝ) * gT y + (1 - (r : ℝ)) * gF y) ν₂ :=
    (hint_t.const_mul _).add (hint_f.const_mul _)
  have hsub :
      (∫ y, ((p k : ℝ) * gT y + (1 - (p k : ℝ)) * gF y) ∂ν₂) -
      (∫ y, ((r : ℝ) * gT y + (1 - (r : ℝ)) * gF y) ∂ν₂) =
      ((p k : ℝ) - (r : ℝ)) * ∫ y, (gT y - gF y) ∂ν₂ := by
    rw [← integral_sub hint_lhs hint_rhs, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [show (∫ y, ((p k : ℝ) * f ((splitSetMeasurableEquiv A).symm (fun _ ↦ true, y)) +
        (1 - (p k : ℝ)) * f ((splitSetMeasurableEquiv A).symm (fun _ ↦ false, y))) ∂ν₂) -
      (∫ y, ((r : ℝ) * f ((splitSetMeasurableEquiv A).symm (fun _ ↦ true, y)) +
        (1 - (r : ℝ)) * f ((splitSetMeasurableEquiv A).symm (fun _ ↦ false, y))) ∂ν₂) =
      ((p k : ℝ) - (r : ℝ)) * ∫ y, (gT y - gF y) ∂ν₂ from hsub, abs_mul]
  have habs : |∫ y, (gT y - gF y) ∂ν₂| ≤ 1 := by
    calc |∫ y, (gT y - gF y) ∂ν₂| ≤ ∫ y, |gT y - gF y| ∂ν₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (1 : ℝ) ∂ν₂ :=
          integral_mono (hint_t.sub hint_f).abs (integrable_const 1) fun y ↦ by
            have hT0 : 0 ≤ gT y := hf0 _
            have hT1 : gT y ≤ 1 := hf1 _
            have hF0 : 0 ≤ gF y := hf0 _
            have hF1 : gF y ≤ 1 := hf1 _
            rw [abs_le]; constructor <;> linarith
      _ = 1 := by simp
  calc |(p k : ℝ) - (r : ℝ)| * |∫ y, (gT y - gF y) ∂ν₂|
      ≤ |(p k : ℝ) - (r : ℝ)| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |(p k : ℝ) - (r : ℝ)| := mul_one _

private lemma abs_integral_bernoulliProdMeasure_sub_le {ι : Type*}
    {S : Finset ι} {f : (ι → Bool) → ℝ} (hf : HasCylinderSupport S f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    (p q : ι → unitInterval) :
    |∫ ω, f ω ∂bernoulliProdMeasure p - ∫ ω, f ω ∂bernoulliProdMeasure q| ≤
      ∑ i ∈ S, |(p i : ℝ) - (q i : ℝ)| := by
  classical
  have hgen : ∀ (T : Finset ι) (p₁ p₂ : ι → unitInterval),
      (∀ i ∈ S, i ∉ T → p₁ i = p₂ i) →
      |∫ ω, f ω ∂bernoulliProdMeasure p₁ - ∫ ω, f ω ∂bernoulliProdMeasure p₂| ≤
        ∑ i ∈ T, |(p₁ i : ℝ) - (p₂ i : ℝ)| := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro p₁ p₂ h
      have heq := integral_bernoulliProdMeasure_eq_of_hasCylinderSupport hf
        (fun i hi ↦ h i hi (by simp))
      simp [heq]
    | @insert a T ha ih =>
      intro p₁ p₂ h
      let p' : ι → unitInterval := Function.update p₁ a (p₂ a)
      have hstep1 := abs_integral_bernoulliProdMeasure_sub_single_coord hf hf0 hf1 p₁ a (p₂ a)
      have hstep2 : |∫ ω, f ω ∂bernoulliProdMeasure p' - ∫ ω, f ω ∂bernoulliProdMeasure p₂| ≤
          ∑ i ∈ T, |(p₁ i : ℝ) - (p₂ i : ℝ)| := by
        have hagree : ∀ i ∈ S, i ∉ T → p' i = p₂ i := fun i hi hiT ↦ by
          by_cases hia : i = a
          · subst hia; simp [p']
          · simp only [p', Function.update_of_ne hia]; exact h i hi (by simp [hia, hiT])
        refine (ih p' p₂ hagree).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hia : i ≠ a := fun heq ↦ ha (heq ▸ hi)
        simp [p', Function.update_of_ne hia]
      rw [Finset.sum_insert ha]
      calc |∫ ω, f ω ∂bernoulliProdMeasure p₁ - ∫ ω, f ω ∂bernoulliProdMeasure p₂|
          ≤ |∫ ω, f ω ∂bernoulliProdMeasure p₁ - ∫ ω, f ω ∂bernoulliProdMeasure p'| +
              |∫ ω, f ω ∂bernoulliProdMeasure p' - ∫ ω, f ω ∂bernoulliProdMeasure p₂| :=
            abs_sub_le _ _ _
        _ ≤ |(p₁ a : ℝ) - (p₂ a : ℝ)| + ∑ i ∈ T, |(p₁ i : ℝ) - (p₂ i : ℝ)| :=
            add_le_add hstep1 hstep2
  exact hgen S p q fun _ hi hni ↦ absurd hi hni

/-- Coupling Lipschitz bound for $c_i^+(u)$. -/
theorem abs_cPlusProfile_sub_le (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u w : (Fin d → ZMod N) → ℝ) :
    |cPlusProfile V T i u - cPlusProfile V T i w| ≤ ∑ j ∈ V, |u (i + j) - w (i + j)| := by
  have h := abs_integral_bernoulliProdMeasure_sub_le
    (hasCylinderSupport_cPlusConfig V T i) (cPlusConfig_nonneg V T i) (cPlusConfig_le_one V T i)
    (fun k ↦ Set.projIcc 0 1 zero_le_one (u k)) (fun k ↦ Set.projIcc 0 1 zero_le_one (w k))
  rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab)] at h
  exact h.trans (Finset.sum_le_sum fun j _ ↦ abs_projIcc_sub_le 0 1 zero_le_one _ _)

/-- Coupling Lipschitz bound for $c_i^-(u)$. -/
theorem abs_cMinusProfile_sub_le (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (u w : (Fin d → ZMod N) → ℝ) :
    |cMinusProfile V T i u - cMinusProfile V T i w| ≤ ∑ j ∈ V, |u (i + j) - w (i + j)| := by
  have h := abs_integral_bernoulliProdMeasure_sub_le
    (hasCylinderSupport_cMinusConfig V T i) (cMinusConfig_nonneg V T i) (cMinusConfig_le_one V T i)
    (fun k ↦ Set.projIcc 0 1 zero_le_one (u k)) (fun k ↦ Set.projIcc 0 1 zero_le_one (w k))
  rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab)] at h
  exact h.trans (Finset.sum_le_sum fun j _ ↦ abs_projIcc_sub_le 0 1 zero_le_one _ _)

/-- Discrete Schelling drift nonlinearity
$G(i, u) = c_i^+(u)(1 - \mathrm{proj}_{[0, 1]}(u_i)) - c_i^-(u)\mathrm{proj}_{[0, 1]}(u_i)$. -/
noncomputable def schellingDrift (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) : ℝ :=
  cPlusProfile V T i u * (1 - (Set.projIcc 0 1 zero_le_one (u i) : ℝ)) -
    cMinusProfile V T i u * (Set.projIcc 0 1 zero_le_one (u i) : ℝ)

/-- Definitional expansion of `schellingDrift`. -/
theorem schellingDrift_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    schellingDrift V T i u =
      cPlusProfile V T i u * (1 - (Set.projIcc 0 1 zero_le_one (u i) : ℝ)) -
        cMinusProfile V T i u * (Set.projIcc 0 1 zero_le_one (u i) : ℝ) := rfl

/-- When $u_i \in [0, 1]$, `schellingDrift` evaluates to $c_i^+(u)(1 - u_i) - c_i^-(u) u_i$. -/
theorem schellingDrift_eq_of_mem_Icc (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) {u : (Fin d → ZMod N) → ℝ} (hu : u i ∈ Set.Icc 0 1) :
    schellingDrift V T i u = cPlusProfile V T i u * (1 - u i) - cMinusProfile V T i u * u i := by
  rw [schellingDrift_def, Set.projIcc_of_mem zero_le_one hu]

/-- Translation covariance $G(i, u) = G(0, \tau_i u)$ of the discrete drift. -/
theorem schellingDrift_shift (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    schellingDrift V T i u = schellingDrift V T 0 (fun j ↦ u (j + i)) := by
  rw [schellingDrift_def, schellingDrift_def, cPlusProfile_shift V T i u,
    cMinusProfile_shift V T i u, zero_add]

/-- Antisymmetry $G(i, 1 - u) = -G(i, u)$ under profile reflection for nonempty $V$. -/
theorem schellingDrift_one_sub {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (u : (Fin d → ZMod N) → ℝ) :
    schellingDrift V T i (fun j ↦ 1 - u j) = -schellingDrift V T i u := by
  rw [schellingDrift_def, schellingDrift_def, cPlusProfile_one_sub hV, cMinusProfile_one_sub hV,
    projIcc_one_sub, unitInterval.coe_symm_eq]; ring

/-- Nonnegativity $G(i, u) \ge 0$ whenever $u_i \le 0$. -/
theorem schellingDrift_nonneg_of_le_zero (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) {u : (Fin d → ZMod N) → ℝ} (hu : u i ≤ 0) :
    0 ≤ schellingDrift V T i u := by
  rw [schellingDrift_def, Set.projIcc_of_le_left zero_le_one hu]
  simpa using cPlusProfile_nonneg V T i u

/-- Nonpositivity $G(i, u) \le 0$ whenever $1 \le u_i$. -/
theorem schellingDrift_nonpos_of_one_le (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) {u : (Fin d → ZMod N) → ℝ} (hu : 1 ≤ u i) :
    schellingDrift V T i u ≤ 0 := by
  rw [schellingDrift_def, Set.projIcc_of_right_le zero_le_one hu]
  simpa using cMinusProfile_nonneg V T i u

/-- **Monotonicity of the discrete drift $G$**: if $v_{i + j} \le u_{i + j}$ for all $j \in V$
and $u_i = v_i$, then $G(i, v) \le G(i, u)$ (requires `[NeZero N]` so the torus is countable). -/
theorem schellingDrift_mono [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    {u v : (Fin d → ZMod N) → ℝ}
    (huv : ∀ j ∈ V, v (i + j) ≤ u (i + j)) (h0 : u i = v i) :
    schellingDrift V T i v ≤ schellingDrift V T i u := by
  let S : Finset (Fin d → ZMod N) := V.image (fun j ↦ i + j)
  let p : (Fin d → ZMod N) → unitInterval := fun k ↦ Set.projIcc 0 1 zero_le_one (v k)
  let q : (Fin d → ZMod N) → unitInterval :=
    fun k ↦ if k ∈ S then Set.projIcc 0 1 zero_le_one (u k) else p k
  have hpq : p ≤ q := fun k ↦ by
    dsimp only [q]
    split_ifs with hk
    · rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Set.monotone_projIcc zero_le_one (huv j hj)
    · exact le_rfl
  have hplus_eq : cPlusProfile V T i u =
      ∫ η, cPlusConfig V T i η ∂bernoulliProdMeasure q := by
    rw [cPlusProfile_def, bernoulliProdProfile_def]
    exact integral_bernoulliProdMeasure_eq_of_hasCylinderSupport
      (hasCylinderSupport_cPlusConfig V T i) fun k hk ↦ by simp only [q, S, hk, ↓reduceIte]
  have hminus_eq : cMinusProfile V T i u =
      ∫ η, cMinusConfig V T i η ∂bernoulliProdMeasure q := by
    rw [cMinusProfile_def, bernoulliProdProfile_def]
    exact integral_bernoulliProdMeasure_eq_of_hasCylinderSupport
      (hasCylinderSupport_cMinusConfig V T i) fun k hk ↦ by simp only [q, S, hk, ↓reduceIte]
  have hplus : cPlusProfile V T i v ≤ cPlusProfile V T i u := by
    rw [cPlusProfile_def, bernoulliProdProfile_def, hplus_eq]
    exact integral_bernoulliProdMeasure_mono hpq (cPlusConfig_mono V T i)
      ((hasCylinderSupport_cPlusConfig V T i).integrable _)
      ((hasCylinderSupport_cPlusConfig V T i).integrable _)
  have hminus : cMinusProfile V T i u ≤ cMinusProfile V T i v := by
    rw [hminus_eq, cMinusProfile_def, bernoulliProdProfile_def]
    exact integral_bernoulliProdMeasure_anti hpq (cMinusConfig_anti V T i)
      ((hasCylinderSupport_cMinusConfig V T i).integrable _)
      ((hasCylinderSupport_cMinusConfig V T i).integrable _)
  have hpi0 : (0 : ℝ) ≤ (Set.projIcc 0 1 zero_le_one (v i) : ℝ) :=
    (Set.projIcc 0 1 zero_le_one (v i)).2.1
  have hpi1 : (Set.projIcc 0 1 zero_le_one (v i) : ℝ) ≤ 1 :=
    (Set.projIcc 0 1 zero_le_one (v i)).2.2
  rw [schellingDrift_def, schellingDrift_def, h0]
  nlinarith

/-- Pointwise coupling Lipschitz estimate for the discrete drift $G(i, u)$ on all of
$(\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{R}$. -/
theorem abs_schellingDrift_sub_le {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (u w : (Fin d → ZMod N) → ℝ) :
    |schellingDrift V T i u - schellingDrift V T i w| ≤
      (∑ j ∈ V, |u (i + j) - w (i + j)|) + |u i - w i| := by
  set p := (Set.projIcc 0 1 zero_le_one (u i) : ℝ)
  set q := (Set.projIcc 0 1 zero_le_one (w i) : ℝ)
  have hp0 : 0 ≤ p := (Set.projIcc 0 1 zero_le_one (u i)).2.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (Set.projIcc 0 1 zero_le_one (u i)).2.2
  have hsplit : schellingDrift V T i u - schellingDrift V T i w =
      (cPlusProfile V T i u - cPlusProfile V T i w) * (1 - p) -
        (cMinusProfile V T i u - cMinusProfile V T i w) * p +
        (cPlusProfile V T i w + cMinusProfile V T i w) * (q - p) := by
    rw [schellingDrift_def, schellingDrift_def]; ring
  rw [hsplit]
  have h1 : |(cPlusProfile V T i u - cPlusProfile V T i w) * (1 - p)| ≤
      (∑ j ∈ V, |u (i + j) - w (i + j)|) * (1 - p) := by
    rw [abs_mul, abs_of_nonneg hp1]
    exact mul_le_mul_of_nonneg_right (abs_cPlusProfile_sub_le V T i u w) hp1
  have h2 : |(cMinusProfile V T i u - cMinusProfile V T i w) * p| ≤
      (∑ j ∈ V, |u (i + j) - w (i + j)|) * p := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_right (abs_cMinusProfile_sub_le V T i u w) hp0
  have h3 : |(cPlusProfile V T i w + cMinusProfile V T i w) * (q - p)| ≤ |u i - w i| := by
    rw [abs_mul, abs_of_nonneg (add_nonneg (cPlusProfile_nonneg _ _ _ _)
      (cMinusProfile_nonneg _ _ _ _))]
    calc (cPlusProfile V T i w + cMinusProfile V T i w) * |q - p|
        ≤ 1 * |q - p| := mul_le_mul_of_nonneg_right
          (cPlusProfile_add_cMinusProfile_le_one hV T i w) (abs_nonneg _)
      _ = |p - q| := by rw [one_mul, abs_sub_comm]
      _ ≤ |u i - w i| := abs_projIcc_sub_le 0 1 zero_le_one (u i) (w i)
  have htri : |((cPlusProfile V T i u - cPlusProfile V T i w) * (1 - p) -
        (cMinusProfile V T i u - cMinusProfile V T i w) * p) +
        (cPlusProfile V T i w + cMinusProfile V T i w) * (q - p)| ≤
      |(cPlusProfile V T i u - cPlusProfile V T i w) * (1 - p)| +
        |(cMinusProfile V T i u - cMinusProfile V T i w) * p| +
        |(cPlusProfile V T i w + cMinusProfile V T i w) * (q - p)| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

/-- Global Lipschitz continuity of $u \mapsto (i \mapsto G(i, u))$ on
$(\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{R}$ for $N \ge 1$ and nonempty $V$. -/
theorem lipschitzWith_schellingDrift [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) :
    LipschitzWith ((V.card + 1 : ℕ) : ℝ≥0)
      (fun u : (Fin d → ZMod N) → ℝ ↦ fun i ↦ schellingDrift V T i u) := by
  refine LipschitzWith.of_dist_le_mul fun u w ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i; rw [Real.dist_eq]
  calc |schellingDrift V T i u - schellingDrift V T i w|
      ≤ (∑ j ∈ V, |u (i + j) - w (i + j)|) + |u i - w i| :=
        abs_schellingDrift_sub_le hV T i u w
    _ ≤ (∑ _j ∈ V, dist u w) + dist u w :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ by
          simpa only [Real.dist_eq] using dist_le_pi_dist u w (i + j))
          (by simpa only [Real.dist_eq] using dist_le_pi_dist u w i)
    _ = ((V.card + 1 : ℕ) : ℝ) * dist u w := by simp [add_mul]

/-- Centered discrete drift nonlinearity $H(i, v) = 2 G(i, (v + 1)/2) + v_i$. -/
noncomputable def schellingCenteredDrift (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (v : (Fin d → ZMod N) → ℝ) : ℝ :=
  2 * schellingDrift V T i (fun j ↦ (v j + 1) / 2) + v i

/-- Definitional expansion of `schellingCenteredDrift`. -/
theorem schellingCenteredDrift_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (i : Fin d → ZMod N) (v : (Fin d → ZMod N) → ℝ) :
    schellingCenteredDrift V T i v =
      2 * schellingDrift V T i (fun j ↦ (v j + 1) / 2) + v i := rfl

/-- Uniform bound $|H(i, v)| \le 1$ whenever $V$ is nonempty and $v_i \in [-1, 1]$. -/
theorem abs_schellingCenteredDrift_le_one {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) (i : Fin d → ZMod N) {v : (Fin d → ZMod N) → ℝ} (hv : v i ∈ Set.Icc (-1) 1) :
    |schellingCenteredDrift V T i v| ≤ 1 := by
  have hu : (v i + 1) / 2 ∈ Set.Icc 0 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [schellingCenteredDrift_def, schellingDrift_eq_of_mem_Icc V T i hu]
  set cp := cPlusProfile V T i (fun j ↦ (v j + 1) / 2)
  set cm := cMinusProfile V T i (fun j ↦ (v j + 1) / 2)
  have hcp0 : 0 ≤ cp := cPlusProfile_nonneg _ _ _ _
  have hcm0 : 0 ≤ cm := cMinusProfile_nonneg _ _ _ _
  have hsum : cp + cm ≤ 1 := cPlusProfile_add_cMinusProfile_le_one hV _ _ _
  have hrew : 2 * (cp * (1 - (v i + 1) / 2) - cm * ((v i + 1) / 2)) + v i =
      cp - cm + v i * (1 - cp - cm) := by ring
  rw [hrew, abs_le]; constructor <;> nlinarith [hv.1, hv.2]

end DiscreteDrift

/-! ### Canonical torus embedding -/

section TorusEmbedding

variable {d : ℕ}

/-- Canonical group embedding $(\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{T}^d$ sending
$i \mapsto (i_k / N \bmod 1)_{k}$. -/
noncomputable def torusEmbed {N : ℕ} [NeZero N] (i : Fin d → ZMod N) : UnitAddTorus (Fin d) :=
  fun k ↦ ZMod.toAddCircle (i k)

/-- Definitional expansion of `torusEmbed`. -/
theorem torusEmbed_def {N : ℕ} [NeZero N] (i : Fin d → ZMod N) :
    torusEmbed i = fun k ↦ ZMod.toAddCircle (i k) := rfl

@[simp, grind =]
theorem torusEmbed_apply {N : ℕ} [NeZero N] (i : Fin d → ZMod N) (k : Fin d) :
    torusEmbed i k = ZMod.toAddCircle (i k) := rfl

@[simp, grind =]
theorem torusEmbed_zero {N : ℕ} [NeZero N] : torusEmbed (0 : Fin d → ZMod N) = 0 := by
  ext k; simp

@[simp, grind =]
theorem torusEmbed_add {N : ℕ} [NeZero N] (i j : Fin d → ZMod N) :
    torusEmbed (i + j) = torusEmbed i + torusEmbed j := by
  ext k; simp

end TorusEmbedding

end Papers.arxiv_2302_09866
