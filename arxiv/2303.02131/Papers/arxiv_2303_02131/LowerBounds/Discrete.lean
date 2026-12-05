module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.LowerBounds.Common

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3 Discrete Gate-Set Size & SA Lower Bounds (Lemma 2.4 & Corollary 2.5)
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Pointwise

/-! ### Part 4: Volume Scaling Packing Lemma and Lemma 2.4 (`le:FT_gate_LB`) -/

/-- **Homogeneous Lebesgue Volume Packing Bound on the Positive Orthant Sphere**:
If a finite set `F` of unit vectors in `ℝ^N` (`N ≥ 1`) is an `ε`-net (`0 < ε ≤ 1/2`) for all
nonnegative unit vectors in `ℝ^N`, then `8 * |F| * (4 * ε)^{N - 1} ≥ 1`. -/
theorem card_ge_of_eps_net_nonneg_sphere {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (F : Finset (Fin N → ℝ))
    (hF_unit : ∀ v ∈ F, ∑ i : Fin N, (v i) ^ 2 = 1)
    (hnet : ∀ r : Fin N → ℝ, (∀ i, 0 ≤ r i) → (∑ i : Fin N, (r i) ^ 2 = 1) →
      ∃ v ∈ F, ∑ i : Fin N, (v i - r i) ^ 2 ≤ ε ^ 2) :
    1 ≤ 8 * (F.card : ℝ) * (4 * ε) ^ (N - 1) := by
  let B : Set (Fin N → ℝ) := {u | ∑ i : Fin N, (u i) ^ 2 ≤ 1}
  let Bpos : Set (Fin N → ℝ) := {u ∈ B | ∀ i : Fin N, 0 ≤ u i}
  let Shell : Set (Fin N → ℝ) := {u ∈ Bpos | (1 / 2 : ℝ) ^ 2 < ∑ i : Fin N, (u i) ^ 2}
  -- 1. 0 < volume B < ⊤
  have hB_pos : 0 < volume B := by
    let Q : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (1 / (N : ℝ)))
    have hQB : Q ⊆ B := by
      intro u hu
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc ∑ i : Fin N, (u i) ^ 2
          ≤ ∑ _i : Fin N, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi := hu i (Set.mem_univ i)
            exact sq_le_sq' (by linarith [hi.1, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]) hi.2
        _ = (N : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
        _ = 1 / (N : ℝ) := by field_simp
        _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
    have hQpos : 0 < volume Q := by
      rw [MeasureTheory.volume_pi_pi]
      have h1 : volume (Set.Icc (0 : ℝ) (1 / (N : ℝ))) =
          ENNReal.ofReal (1 / (N : ℝ)) := by rw [Real.volume_Icc, sub_zero]
      simp only [h1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact lt_of_lt_of_le hQpos (measure_mono hQB)
  have hB_fin : volume B ≠ ⊤ := by
    let Q : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
    have hBQ : B ⊆ Q := by
      intro u hu i _
      have hsq : (u i) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)).trans hu
      exact ⟨by nlinarith, by nlinarith⟩
    have hQfin : volume Q ≠ ⊤ := by
      rw [MeasureTheory.volume_pi_pi]
      have h1 : volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
        rw [Real.volume_Icc]; norm_num
      simp only [h1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hQfin (measure_mono hBQ)
  -- 2. Orthant flips: volume B ≤ 2^N * volume Bpos
  let flip (s : Fin N → Bool) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun u i => if s i then u i else -(u i)
      map_add' := fun u v => by ext i; dsimp; split_ifs <;> ring
      map_smul' := fun c u => by ext i; dsimp; split_ifs <;> ring }
  have hflip_vol : ∀ s : Fin N → Bool, volume (flip s '' Bpos) = volume Bpos := by
    intro s
    rw [MeasureTheory.Measure.addHaar_image_linearMap]
    have hcomp : (flip s).comp (flip s) = LinearMap.id := by
      ext u i; simp [flip]; split_ifs <;> ring
    have hdet2 : (LinearMap.det (flip s)) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
    have habs : |LinearMap.det (flip s)| = 1 := by
      rcases sq_eq_one_iff.mp hdet2 with h | h <;> simp [h]
    rw [habs, ENNReal.ofReal_one, one_mul]
  have hB_cov : B ⊆ ⋃ s : Fin N → Bool, flip s '' Bpos := by
    intro u hu
    refine Set.mem_iUnion.mpr ⟨fun i => decide (0 ≤
      u i), fun i => |u i|, ⟨?_, fun i => abs_nonneg _⟩, ?_⟩
    · simpa [B, sq_abs] using hu
    · ext i; dsimp [flip]; split_ifs with h
      · exact abs_of_nonneg (of_decide_eq_true h)
      · exact neg_eq_iff_eq_neg.mpr
          (abs_of_neg (lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h))))
  have hB_le_Bpos : volume B ≤ ((2 ^ N : ℕ) : ENNReal) * volume Bpos := by
    calc volume B
        ≤ volume (⋃ s : Fin N → Bool, flip s '' Bpos) := measure_mono hB_cov
      _ ≤ ∑ s : Fin N → Bool, volume (flip s '' Bpos) := measure_iUnion_fintype_le _ _
      _ = ∑ _s : Fin N → Bool, volume Bpos := Finset.sum_congr rfl fun s _ => hflip_vol s
      _ = ((2 ^ N : ℕ) : ENNReal) * volume Bpos := by
          simp [Fintype.card_bool, Fintype.card_fin]
  -- 3. Shell = Bpos \ ((1/2) • Bpos), so (1 - 2^{-N}) volume Bpos ≤ volume Shell
  have hBpos_sub : Bpos ⊆ ((1 / 2 : ℝ) • Bpos) ∪ Shell := by
    intro u hu
    by_cases hgt : (1 / 2 : ℝ) ^ 2 < ∑ i : Fin N, (u i) ^ 2
    · exact Or.inr ⟨hu, hgt⟩
    · left
      refine ⟨(2 : ℝ) • u, ⟨?_, fun i => by dsimp; linarith [hu.2 i]⟩, ?_⟩
      · have hle : ∑ i : Fin N, (u i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := le_of_not_gt hgt
        calc ∑ i : Fin N, ((2 : ℝ) * u i) ^ 2
            = 4 * ∑ i : Fin N, (u i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ 4 * (1 / 2 : ℝ) ^ 2 := by linarith
          _ = 1 := by norm_num
      · ext i; simp
  have hhalf_vol : volume ((1 / 2 : ℝ) • Bpos) =
    ENNReal.ofReal ((1 / 2 : ℝ) ^ N) * volume Bpos := by
    rw [MeasureTheory.Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Module.finrank_fin_fun]
  have hBpos_fin : volume Bpos ≠ ⊤ :=
    ne_top_of_le_ne_top hB_fin (measure_mono fun u hu => hu.1)
  have hShell_lb : (1 / 2 : ℝ) * (volume Bpos).toReal ≤ (volume Shell).toReal := by
    have hle : volume Bpos ≤ volume ((1 / 2 : ℝ) • Bpos) + volume Shell :=
      (measure_mono hBpos_sub).trans (measure_union_le ((1 / 2 : ℝ) • Bpos) Shell)
    rw [hhalf_vol] at hle
    have hShell_fin : volume Shell ≠ ⊤ :=
      ne_top_of_le_ne_top hBpos_fin (measure_mono fun u hu => hu.1)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBpos_fin, hShell_fin⟩) hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBpos_fin) hShell_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hpow : (1 / 2 : ℝ) ^ N ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
        _ = 1 / 2 := pow_one _
    nlinarith [ENNReal.toReal_nonneg (a := volume Bpos)]
  -- 4. Cover Shell by |F| * m translates of (2ε) • B, where m = Nat.ceil (1 / (2ε))
  let m : ℕ := Nat.ceil (1 / (2 * ε))
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ 1 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    exact Nat.le_ceil _ |> fun h => by exact_mod_cast (this.trans h)
  have hm_le : (m : ℝ) ≤ 1 / ε := by
    have h1 : (m : ℝ) < 1 / (2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    have h3 : 1 / (2 * ε) + 1 / (2 * ε) = 1 / ε := by field_simp; ring
    linarith
  let tGrid (j : Fin m) : ℝ := 1 / 2 + ((j : ℕ) : ℝ) * ε + ε / 2
  let ballOf (v : Fin N → ℝ) (j : Fin m) : Set (Fin N → ℝ) :=
    (fun u => u + tGrid j • v) '' ((2 * ε) • B)
  have hShell_cov : Shell ⊆ ⋃ v ∈ F, ⋃ j : Fin m, ballOf v j := by
    intro u hu
    let ρ : ℝ := Real.sqrt (∑ i : Fin N, (u i) ^ 2)
    have hρ_gt : 1 / 2 < ρ := by
      have := hu.2
      have hsq : (1 / 2 : ℝ) < Real.sqrt (∑ i : Fin N, (u i) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt (by positivity) this
      exact hsq
    have hρ_le : ρ ≤ 1 := by
      calc ρ = Real.sqrt (∑ i : Fin N, (u i) ^ 2) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu.1.1
        _ = 1 := Real.sqrt_one
    have hρ_pos : 0 < ρ := by linarith
    let r : Fin N → ℝ := fun i => u i / ρ
    have hr0 : ∀ i, 0 ≤ r i := fun i => div_nonneg (hu.1.2 i) hρ_pos.le
    have hr1 : ∑ i : Fin N, (r i) ^ 2 = 1 := by
      simp only [r, div_pow, ← Finset.sum_div]
      rw [div_eq_one_iff_eq (pow_ne_zero 2 hρ_pos.ne')]
      exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rcases hnet r hr0 hr1 with ⟨v, hvF, hvr⟩
    -- Pick j : Fin m such that |ρ - tGrid j| ≤ ε
    let idx : ℕ := min (Nat.floor ((ρ - 1 / 2) / ε)) (m - 1)
    have hidx_lt : idx < m := by omega
    let j : Fin m := ⟨idx, hidx_lt⟩
    have hρt : |ρ - tGrid j| ≤ ε := by
      have hlo : 1 / 2 + (idx : ℝ) * ε ≤ ρ := by
        have h1 : (idx : ℝ) ≤ (Nat.floor ((ρ - 1 / 2) / ε) : ℝ) :=
          Nat.cast_le.mpr (Nat.min_le_left _ _)
        have h2 := h1.trans (Nat.floor_le (div_nonneg (by linarith) hε0.le))
        have := (le_div_iff₀ hε0).mp h2
        linarith
      have hhi : ρ ≤ 1 / 2 + ((idx : ℝ) + 1) * ε := by
        by_cases hfl : Nat.floor ((ρ - 1 / 2) / ε) ≤ m - 1
        · have heq : idx = Nat.floor ((ρ - 1 / 2) / ε) := Nat.min_eq_left hfl
          have hlt : (ρ - 1 / 2) / ε < (idx : ℝ) + 1 := by
            rw [heq]; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hε0).mp hlt
          linarith
        · have heq : idx = m - 1 := Nat.min_eq_right (by omega)
          have hm1 : (idx : ℝ) + 1 = (m : ℝ) := by
            rw [heq, Nat.cast_sub hm_pos, Nat.cast_one]; ring
          have hm_ge : 1 / (2 * ε) ≤ (m : ℝ) := Nat.le_ceil _
          have hme : 1 / 2 ≤ (m : ℝ) * ε := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm_ge
            linarith
          rw [hm1]; linarith
      dsimp [tGrid, j]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Show u - tGrid j • v ∈ (2ε) • B
    have hnorm_diff : ∑ i : Fin N, (u i - tGrid j * v i) ^ 2 ≤ (2 * ε) ^ 2 := by
      let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i => ρ * (r i - v i)
      let b : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i => (ρ - tGrid j) * v i
      have hsum : ∀ i, u i - tGrid j * v i = a.ofLp i + b.ofLp i := fun i => by
        dsimp [a, b, r]; field_simp [hρ_pos.ne']; ring
      have ha : ‖a‖ ≤ ε := by
        have hsq : ‖a‖ ^ 2 ≤ ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin N, ‖ρ * (r i - v i)‖ ^ 2
              = ρ ^ 2 * ∑ i : Fin N, (v i - r i) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Real.norm_eq_abs, sq_abs]; ring
            _ ≤ 1 ^ 2 * ε ^ 2 := mul_le_mul (by nlinarith) hvr
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
            _ = ε ^ 2 := by ring
        nlinarith [norm_nonneg a]
      have hb : ‖b‖ ≤ ε := by
        have hsq : ‖b‖ ^ 2 ≤ ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin N, ‖(ρ - tGrid j) * v i‖ ^ 2
              = (ρ - tGrid j) ^ 2 * ∑ i : Fin N, (v i) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Real.norm_eq_abs, sq_abs]; ring
            _ = (ρ - tGrid j) ^ 2 := by rw [hF_unit v hvF, mul_one]
            _ ≤ ε ^ 2 := by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (ρ - tGrid j)]) hρt
        nlinarith [norm_nonneg b]
      have htri : ‖a + b‖ ≤ 2 * ε := (norm_add_le a b).trans (by linarith)
      have hsq : ‖a + b‖ ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [norm_nonneg (a + b)]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [hsum, Real.norm_eq_abs, sq_abs] using hsq
    refine Set.mem_iUnion₂.mpr ⟨v, hvF, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    refine ⟨u - tGrid j • v, ⟨(1 / (2 * ε)) • (u - tGrid j • v), ?_, ?_⟩, ?_⟩
    · change ∑ i : Fin N, ((1 / (2 * ε)) * (u i - tGrid j * v i)) ^ 2 ≤ 1
      have h2ε : 0 < 2 * ε := by positivity
      calc ∑ i : Fin N, ((1 / (2 * ε)) * (u i - tGrid j * v i)) ^ 2
          = (∑ i : Fin N, (u i - tGrid j * v i) ^ 2) / (2 * ε) ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (2 * ε) ^ 2 / (2 * ε) ^ 2 := div_le_div_of_nonneg_right hnorm_diff (by positivity)
        _ = 1 := div_self (pow_ne_zero 2 h2ε.ne')
    · ext i; simp; field_simp [hε0.ne']
    · ext i; simp
  have hball_vol : ∀ v j, volume (ballOf v j) = ENNReal.ofReal ((2 * ε) ^ N) * volume B := by
    intro v j
    dsimp [ballOf]
    have htr : (fun u => u + tGrid j • v) '' ((2 * ε) • B) =
        (fun u => u + -(tGrid j • v)) ⁻¹' ((2 * ε) • B) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, h⟩ => by simpa [← h] using hy, fun h => ⟨x + -(tGrid j • v), h, by abel⟩⟩
    rw [htr, MeasureTheory.measure_preimage_add_right,
      MeasureTheory.Measure.addHaar_smul_of_nonneg _ (by positivity : (0 : ℝ) ≤ 2 * ε),
      Module.finrank_fin_fun]
  have hShell_ub : volume Shell ≤
      ((F.card * m : ℕ) : ENNReal) * (ENNReal.ofReal ((2 * ε) ^ N) * volume B) := by
    calc volume Shell
        ≤ volume (⋃ v ∈ F, ⋃ j : Fin m, ballOf v j) := measure_mono hShell_cov
      _ ≤ ∑ v ∈ F, volume (⋃ j : Fin m, ballOf v j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ v ∈ F, ∑ j : Fin m, volume (ballOf v j) :=
          Finset.sum_le_sum fun v _ => measure_iUnion_fintype_le _ _
      _ = ∑ _v ∈ F, ∑ _j : Fin m, (ENNReal.ofReal ((2 * ε) ^ N) * volume B) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => hball_vol v j
      _ = ((F.card * m : ℕ) : ENNReal) * (ENNReal.ofReal ((2 * ε) ^ N) * volume B) := by
          simp [mul_assoc, Nat.cast_mul]
  -- 5. Combine lower and upper bounds on volume Shell and cancel (volume B).toReal > 0
  have hB_real_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hB_le_real : (volume B).toReal ≤ (2 : ℝ) ^ N * (volume Bpos).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hBpos_fin) hB_le_Bpos
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have hShell_ub_real : (volume Shell).toReal ≤
      (F.card : ℝ) * (m : ℝ) * (2 * ε) ^ N * (volume B).toReal := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin))
      hShell_ub
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  have hcomb : (volume B).toReal ≤
      2 * (2 : ℝ) ^ N * (F.card : ℝ) * (m : ℝ) * (2 * ε) ^ N * (volume B).toReal := by
    calc (volume B).toReal
        ≤ (2 : ℝ) ^ N * (volume Bpos).toReal := hB_le_real
      _ ≤ 2 * (2 : ℝ) ^ N * (volume Shell).toReal := by
          have : (volume Bpos).toReal ≤ 2 * (volume Shell).toReal := by linarith
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      _ ≤ 2 * (2 : ℝ) ^ N * ((F.card : ℝ) * (m : ℝ) * (2 * ε) ^ N * (volume B).toReal) := by
          gcongr
      _ = _ := by ring
  have hcancel : 1 ≤ 2 * (2 : ℝ) ^ N * (F.card : ℝ) * (m : ℝ) * (2 * ε) ^ N := by
    exact le_of_mul_le_mul_right
      (by linarith : (1 : ℝ) * (volume B).toReal ≤
        (2 * (2 : ℝ) ^ N * (F.card : ℝ) * (m : ℝ) * (2 * ε) ^ N) * (volume B).toReal)
      hB_real_pos
  have hpow4 : (2 : ℝ) ^ N * (2 * ε) ^ N = (4 * ε) ^ N := by
    rw [← mul_pow]; congr 1; ring
  have hstep2 : 1 ≤ 2 * (F.card : ℝ) * (1 / ε) * (4 * ε) ^ N := by
    calc 1 ≤ 2 * (F.card : ℝ) * (m : ℝ) * ((2 : ℝ) ^ N * (2 * ε) ^ N) := by linarith
      _ = 2 * (F.card : ℝ) * (m : ℝ) * (4 * ε) ^ N := by rw [hpow4]
      _ ≤ 2 * (F.card : ℝ) * (1 / ε) * (4 * ε) ^ N := by gcongr
  have hrewrite : 2 * (F.card : ℝ) * (1 / ε) * (4 * ε) ^ N =
      8 * (F.card : ℝ) * (4 * ε) ^ (N - 1) := by
    have hpow : (4 * ε) ^ N = (4 * ε) ^ (N - 1) * (4 * ε) := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    rw [hpow]
    field_simp [hε0.ne']; ring
  linarith

/-- Any circuit of size `M` on `n + q` qubits that prepares every `n`-qubit unit state to error
`ε < 1` must satisfy `n ≤ 2 * M` (otherwise some data qubit is untouched and stays in `|0⟩`). -/
theorem data_le_two_mul_size_of_approx {n M : ℕ} {ε : ℝ} (hε : ε < 1)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : Circuit (n + q)),
        (∀ g ∈ C, g.arity ≤ 2) ∧ C.length ≤ M ∧ PreparesApprox C ψ ε) :
    n ≤ 2 * M := by
  by_contra hlt; push Not at hlt
  -- Consider target state |1^n⟩
  let allOne : Fin n → Bool := fun _ => true
  let ψ : Qubits n := ket allOne
  rcases hprep ψ (norm_ket allOne) with ⟨q, C, har, hlen, happrox⟩
  -- Number of data wires touched by C is at most ∑ g ∈ C, g.arity ≤ 2 * C.length ≤ 2 * M < n
  let touchedData : Finset (Fin n) :=
    C.foldr (fun g acc =>
      (Finset.univ.filter fun i : Fin n => ∃ k : Fin g.arity, g.wires k = Fin.castAdd q i) ∪ acc) ∅
  have hcard : touchedData.card ≤ 2 * C.length := by
    have haux : ∀ (L : Circuit (n + q)), (∀ g ∈ L, g.arity ≤ 2) →
        (L.foldr (fun g acc =>
          (Finset.univ.filter fun i : Fin n => ∃ k : Fin g.arity, g.wires k =
            Fin.castAdd q i) ∪ acc) ∅).card ≤
        2 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons g L ih =>
        simp only [List.foldr_cons, List.length_cons]
        have hg2 := hL g (List.mem_cons_self ..)
        have hfilt : (Finset.univ.filter fun i : Fin n =>
            ∃ k : Fin g.arity, g.wires k = Fin.castAdd q i).card ≤ 2 := by
          calc (Finset.univ.filter fun i : Fin n =>
                  ∃ k : Fin g.arity, g.wires k = Fin.castAdd q i).card
              ≤ (Finset.univ.image fun k : Fin g.arity => g.wires k).card :=
                Finset.card_le_card_of_injOn (Fin.castAdd q)
                  (fun i hi => by
                    rcases (Finset.mem_filter.mp hi).2 with ⟨k, hk⟩
                    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
                  (fun a _ b _ h => Fin.castAdd_injective n q h)
            _ ≤ (Finset.univ : Finset (Fin g.arity)).card := Finset.card_image_le
            _ = g.arity := by rw [Finset.card_univ, Fintype.card_fin]
            _ ≤ 2 := hg2
        have hih := ih fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
        calc _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 2 + 2 * L.length := Nat.add_le_add hfilt hih
          _ = 2 * (L.length + 1) := by omega
    exact haux C har
  have hlt_univ : touchedData.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  have hnot_touch : ∀ g ∈ C, ∀ k : Fin g.arity, g.wires k ≠ Fin.castAdd q i₀ := by
    intro g hg k hk
    apply hi₀
    have haux : ∀ (L : Circuit (n + q)), g ∈ L →
        i₀ ∈ L.foldr (fun g' acc =>
          (Finset.univ.filter fun i : Fin n => ∃ k' : Fin g'.arity, g'.wires k' =
            Fin.castAdd q i) ∪ acc) ∅ := by
      intro L hgL
      induction L with
      | nil => cases hgL
      | cons g' L ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hgL with rfl | hgL'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk⟩)
        · exact Finset.mem_union_right _ (ih hgL')
    exact haux C hg
  -- Then marginalProb (C |0⟩) allOne = 0, contradicting happrox < 1
  have hzero : marginalProb (Circuit.eval C (ketZero (n + q))) allOne = 0 := by
    rw [marginalProb_eq]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ketZero_eq, Circuit.eval_ket_apply]
    have hne : Fin.append allOne y (Fin.castAdd q i₀) ≠
        (fun _ : Fin (n + q) => false) (Fin.castAdd q i₀) := by
      simp [Fin.append_left, allOne]
    have hmat0 : (Circuit.matrix C).1 (Fin.append allOne y) (fun _ => false) = 0 :=
      Circuit.matrix_eq_zero_of_ne hnot_touch hne
    simp [hmat0]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans happrox
  have hle := sum_sq_marginalAmp_sub_le (Circuit.eval C (ketZero (n + q))) ψ
  have hsingle : (marginalAmp (Circuit.eval C (ketZero (n + q))) allOne - ‖ψ.ofLp allOne‖) ^ 2 ≤
      ε ^ 2 := by
    calc _ ≤ ∑ x : Fin n →
      Bool, (marginalAmp (Circuit.eval C (ketZero (n + q))) x - ‖ψ.ofLp x‖) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ allOne)
      _ ≤ ‖Circuit.eval C (ketZero (n + q)) - embedWithZeroAnc q ψ‖ ^ 2 := hle
      _ ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (Circuit.eval C (ketZero (n +
        q)) - embedWithZeroAnc q ψ)]) happrox
  have hamp0 : marginalAmp (Circuit.eval C (ketZero (n + q))) allOne = 0 := by
    rw [marginalAmp_eq, hzero, Real.sqrt_zero]
  have hψ1 : ‖ψ.ofLp allOne‖ = 1 := by simp [ψ]
  rw [hamp0, hψ1] at hsingle
  nlinarith [norm_nonneg (Circuit.eval C (ketZero (n + q)) - embedWithZeroAnc q ψ)]

/-- Discrete gate code over `{H, S, T, CNOT}` on `Q` qubits (including an idle/pad slot). -/
inductive DiscreteSlot (Q : ℕ) where
  | idle
  | hadamard (w : Fin Q)
  | phaseS (w : Fin Q)
  | phaseT (w : Fin Q)
  | cnot (a b : Fin Q) (hab : a ≠ b)
  deriving DecidableEq

/-- Convert a list of discrete gate slots to a `Circuit Q`. -/
noncomputable def discreteSlotsToCircuit {Q : ℕ} : List (DiscreteSlot Q) → Circuit Q
  | [] => []
  | .idle :: s => discreteSlotsToCircuit s
  | .hadamard w :: s => place1 Gate.hadamard w :: discreteSlotsToCircuit s
  | .phaseS w :: s => place1 gateS w :: discreteSlotsToCircuit s
  | .phaseT w :: s => place1 Gate.phaseT w :: discreteSlotsToCircuit s
  | .cnot a b hab :: s => place2 Gate.cnot a b hab :: discreteSlotsToCircuit s

/-- Cardinality of `DiscreteSlot Q` is at most `(Q + 2)^2`. -/
theorem card_discreteSlot_le (Q : ℕ) :
    ∃ _ : DiscreteSlot Q ↪ Fin ((Q + 2) ^ 2), True := by
  -- Encode into Fin (1 + 3 * Q + Q * Q) ≤ (Q + 2)^2
  let f : DiscreteSlot Q → ℕ
    | .idle => 0
    | .hadamard w => 1 + w.val
    | .phaseS w => 1 + Q + w.val
    | .phaseT w => 1 + 2 * Q + w.val
    | .cnot a b _ => 1 + 3 * Q + a.val * Q + b.val
  have hlt : ∀ s : DiscreteSlot Q, f s < (Q + 2) ^ 2 := by
    intro s; cases s with
    | idle => dsimp only [f]; positivity
    | hadamard w => have := w.isLt; dsimp only [f]; nlinarith
    | phaseS w => have := w.isLt; dsimp only [f]; nlinarith
    | phaseT w => have := w.isLt; dsimp only [f]; nlinarith
    | cnot a b _ => have := a.isLt; have := b.isLt; dsimp only [f]; nlinarith
  have hinj : Function.Injective f := by
    intro s₁ s₂ hEq
    cases s₁ <;> cases s₂ <;> simp only [f] at hEq
    · rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · congr 1; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
    · congr 1; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
    · congr 1; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rename_i a₁ b₁ _ a₂ b₂ _
      have ha₁ := a₁.isLt; have hb₁ := b₁.isLt; have ha₂ := a₂.isLt; have hb₂ := b₂.isLt
      have hdiff : a₁.val * Q + b₁.val = a₂.val * Q + b₂.val := by omega
      have hq : a₁.val = a₂.val := by
        have h1 : (a₁.val * Q + b₁.val) / Q = a₁.val := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb₁, add_zero]
        have h2 : (a₂.val * Q + b₂.val) / Q = a₂.val := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb₂, add_zero]
        rw [← h1, hdiff, h2]
      have hr : b₁.val = b₂.val := by nlinarith
      cases Fin.ext hq; cases Fin.ext hr; rfl
  exact ⟨⟨fun s => ⟨f s, hlt s⟩, fun s₁ s₂ h => hinj (congrArg Fin.val h)⟩, trivial⟩

/-- Every circuit of length `≤ M` over `gateSetHSTCNOT` on `Q` qubits is realized by a vector of
`M` discrete slots. -/
theorem exists_discreteSlots_of_isOver_HSTCNOT {Q M : ℕ} (C : Circuit Q)
    (hC : C.IsOver gateSetHSTCNOT) (hlen : C.length ≤ M) :
    ∃ v : Fin M → DiscreteSlot Q,
      Circuit.matrix (discreteSlotsToCircuit (List.ofFn v)) = Circuit.matrix C := by
  -- Build a list of length M by translating each gate and padding with .idle
  have hlist : ∃ l : List (DiscreteSlot Q),
      l.length = M ∧ Circuit.matrix (discreteSlotsToCircuit l) = Circuit.matrix C := by
    induction C generalizing M with
    | nil =>
      refine ⟨List.replicate M .idle, List.length_replicate, ?_⟩
      induction M with
      | zero => rfl
      | succ k ihk => simpa [List.replicate_succ, discreteSlotsToCircuit] using ihk
    | cons g rest ih =>
      cases M with
      | zero => simp at hlen
      | succ M' =>
        have hrest_len : rest.length ≤ M' := by simpa using hlen
        have hrest_over : Circuit.IsOver gateSetHSTCNOT rest :=
          fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
        rcases ih hrest_over hrest_len with ⟨l, hl_len, hl_mat⟩
        have hg := hC g (List.mem_cons_self ..)
        rcases g with ⟨arity, gate, wires⟩
        simp only [mem_gateSetHSTCNOT_iff] at hg
        rcases hg with hH | hS | hT | hCN
        · cases hH
          let w := wires ⟨0, Nat.zero_lt_one⟩
          have hw : wires = wire1 w := by ext i; fin_cases i; rfl
          refine ⟨.hadamard w :: l, by simp [hl_len], ?_⟩
          simp [discreteSlotsToCircuit, Circuit.matrix_cons, hl_mat, PlacedGate.matrix, hw]; rfl
        · cases hS
          let w := wires ⟨0, Nat.zero_lt_one⟩
          have hw : wires = wire1 w := by ext i; fin_cases i; rfl
          refine ⟨.phaseS w :: l, by simp [hl_len], ?_⟩
          simp [discreteSlotsToCircuit, Circuit.matrix_cons, hl_mat, PlacedGate.matrix, hw]; rfl
        · cases hT
          let w := wires ⟨0, Nat.zero_lt_one⟩
          have hw : wires = wire1 w := by ext i; fin_cases i; rfl
          refine ⟨.phaseT w :: l, by simp [hl_len], ?_⟩
          simp [discreteSlotsToCircuit, Circuit.matrix_cons, hl_mat, PlacedGate.matrix, hw]; rfl
        · cases hCN
          let a := wires ⟨0, by omega⟩
          let b := wires ⟨1, by omega⟩
          have hab : a ≠ b := fun h => by have := wires.injective h; simp at this
          have hw : wires = wire2 a b hab := by ext i; fin_cases i <;> rfl
          refine ⟨.cnot a b hab :: l, by simp [hl_len], ?_⟩
          simp [discreteSlotsToCircuit, Circuit.matrix_cons, hl_mat, PlacedGate.matrix, hw]; rfl
  rcases hlist with ⟨l, hl_len, hl_mat⟩
  refine ⟨fun i => l[i.val]'(by omega), ?_⟩
  have hof : List.ofFn (fun i : Fin M => l[i.val]'(by omega)) = l := by
    apply List.ext_getElem
    · simp [hl_len]
    · intro i h1 h2; simp
  rw [hof, hl_mat]

/-- Helper: any circuit of length `≤ M` over `gateSetHSTCNOT` on `n + q` qubits can be re-indexed
onto `n + 2 * M` qubits without changing `marginalProb` on `|0⟩`. -/
theorem reindex_circuit_to_bounded_ancilla {n q M : ℕ} (C : Circuit (n + q))
    (hC : C.IsOver gateSetHSTCNOT) (hlen : C.length ≤ M) :
    ∃ C' : Circuit (n + 2 * M),
      C'.IsOver gateSetHSTCNOT ∧ C'.length = C.length ∧
      ∀ x : Fin n → Bool,
        marginalProb (Circuit.eval C' (ketZero (n + 2 * M))) x =
        marginalProb (Circuit.eval C (ketZero (n + q))) x := by
  have har : ∀ g ∈ C, g.arity ≤ 2 := by
    intro g hg
    rcases hC g hg with h | h | h | h <;> have := congrArg Sigma.fst h <;> dsimp at this <;> omega
  let touchedAnc : Finset (Fin q) :=
    C.foldr (fun g acc =>
      (Finset.univ.filter fun j : Fin q => ∃ i : Fin g.arity, g.wires i = Fin.natAdd n j) ∪ acc) ∅
  have hcard : touchedAnc.card ≤ 2 * C.length := by
    have haux : ∀ (L : Circuit (n + q)), (∀ g ∈ L, g.arity ≤ 2) →
        (L.foldr (fun g acc =>
          (Finset.univ.filter fun j : Fin q => ∃ i : Fin g.arity, g.wires i =
            Fin.natAdd n j) ∪ acc) ∅).card ≤
        2 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons g L ih =>
        simp only [List.foldr_cons, List.length_cons]
        have hg2 := hL g (List.mem_cons_self ..)
        have hfilt : (Finset.univ.filter fun j : Fin q =>
            ∃ i : Fin g.arity, g.wires i = Fin.natAdd n j).card ≤ 2 := by
          calc (Finset.univ.filter fun j : Fin q =>
                  ∃ i : Fin g.arity, g.wires i = Fin.natAdd n j).card
              ≤ (Finset.univ.image fun i : Fin g.arity => g.wires i).card :=
                Finset.card_le_card_of_injOn (Fin.natAdd n)
                  (fun j hj => by
                    rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
                    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
                  (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            _ ≤ (Finset.univ : Finset (Fin g.arity)).card := Finset.card_image_le
            _ = g.arity := by rw [Finset.card_univ, Fintype.card_fin]
            _ ≤ 2 := hg2
        have hih := ih fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
        calc _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 2 + 2 * L.length := Nat.add_le_add hfilt hih
          _ = 2 * (L.length + 1) := by omega
    exact haux C har
  let q' := touchedAnc.card
  have hq'_le : q' ≤ 2 * M := hcard.trans (by omega)
  let eAnc : Fin q' ≃ touchedAnc := (Fintype.equivFinOfCardEq (Fintype.card_coe touchedAnc)).symm
  let emb1Fn : Fin (n + q') → Fin (n + q) := fun k =>
    if h : k.val < n then ⟨k.val, by omega⟩
    else Fin.natAdd n (eAnc ⟨k.val - n, by omega⟩).1
  have hemb1_inj : Function.Injective emb1Fn := by
    intro k₁ k₂ hEq
    by_cases h1 : k₁.val < n <;> by_cases h2 : k₂.val < n
    · simp only [emb1Fn, h1, h2, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      exact Fin.ext (by simpa using hv)
    · simp only [emb1Fn, h1, h2, ↓reduceDIte] at hEq
      have := congrArg Fin.val hEq; simp at this; omega
    · simp only [emb1Fn, h1, h2, ↓reduceDIte] at hEq
      have := congrArg Fin.val hEq; simp at this; omega
    · simp only [emb1Fn, h1, h2, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_natAdd] at hv
      have hsub : eAnc ⟨k₁.val - n, by omega⟩ = eAnc ⟨k₂.val - n, by omega⟩ :=
        Subtype.ext (Fin.ext (by omega))
      have h2 := congrArg Fin.val (eAnc.injective hsub)
      dsimp only at h2
      exact Fin.ext (by omega)
  let emb1 : Fin (n + q') ↪ Fin (n + q) := ⟨emb1Fn, hemb1_inj⟩
  have hemb1_data : ∀ i : Fin n, emb1 (Fin.castAdd q' i) = Fin.castAdd q i := fun i =>
    Fin.ext (by change (emb1Fn (Fin.castAdd q' i)).val = i.val; simp [emb1Fn])
  have hsurj : ∀ g ∈ C, ∀ i : Fin g.arity, ∃ k : Fin (n + q'), emb1 k = g.wires i := by
    intro g hg i
    by_cases hlt : (g.wires i).val < n
    · refine ⟨⟨(g.wires i).val, by omega⟩, Fin.ext ?_⟩
      change (emb1Fn ⟨(g.wires i).val, by omega⟩).val = (g.wires i).val
      simp [emb1Fn, hlt]
    · let j : Fin q := ⟨(g.wires i).val - n, by omega⟩
      have hj : g.wires i = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
      have hmem : j ∈ touchedAnc := by
        have haux : ∀ (L : Circuit (n + q)), g ∈ L →
            j ∈ L.foldr (fun g' acc =>
              (Finset.univ.filter fun j' : Fin q => ∃ i' : Fin g'.arity, g'.wires i' =
                Fin.natAdd n j') ∪ acc) ∅ := by
          intro L hgL; induction L with
          | nil => cases hgL
          | cons g' L ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hgL with rfl | hgL'
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hj⟩)
            · exact Finset.mem_union_right _ (ih hgL')
        exact haux C hg
      let idx := eAnc.symm ⟨j, hmem⟩
      refine ⟨Fin.natAdd n idx, Fin.ext ?_⟩
      change (emb1Fn (Fin.natAdd n idx)).val = (g.wires i).val
      dsimp only [emb1Fn]
      rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
      have hsub : (⟨(Fin.natAdd n idx).val - n, by simp only [Fin.val_natAdd]; omega⟩ : Fin q') =
          idx := Fin.ext (by simp)
      rw [hsub]
      simp only [Fin.val_natAdd, idx, Equiv.apply_symm_apply]
      dsimp only [j]; omega
  let Csmall : Circuit (n + q') :=
    C.attach.map fun ⟨g, hg⟩ =>
      ⟨g.arity, g.gate,
       ⟨fun i => (hsurj g hg i).choose, fun i₁ i₂ hEq =>
         g.wires.injective ((hsurj g hg i₁).choose_spec.symm.trans
           ((congrArg emb1 hEq).trans (hsurj g hg i₂).choose_spec))⟩⟩
  have hmap1 : Csmall.mapWires emb1 = C := by
    simp only [Csmall, Circuit.mapWires, List.map_map]
    conv_rhs => rw [← List.map_id C, ← List.attach_map_val]
    refine List.map_congr_left fun ⟨g, hg⟩ _ => ?_
    rcases g with ⟨arity, gate, wires⟩
    change PlacedGate.mk arity gate _ = PlacedGate.mk arity gate wires
    congr 1; ext i
    exact congrArg Fin.val (hsurj _ hg i).choose_spec
  let emb2 : Fin (n + q') ↪ Fin (n + 2 * M) :=
    Fin.castLEEmb (by omega)
  have hemb2_data : ∀ i : Fin n, emb2 (Fin.castAdd q' i) = Fin.castAdd (2 * M) i := fun i =>
    Fin.ext (by simp [emb2])
  refine ⟨Csmall.mapWires emb2, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    rcases List.mem_map.mp hg with ⟨⟨g₀, hg₀⟩, _, rfl⟩
    exact hC g₀ hg₀
  · simp [Csmall, Circuit.mapWires]
  · intro x
    rw [marginalProb_mapWires_ketZero emb2 hemb2_data Csmall x,
      ← marginalProb_mapWires_ketZero emb1 hemb1_data Csmall x, hmap1]

/-- **Lemma 2.4 (`le:FT_gate_LB`, `02quantum_computing_background.tex:171`)**:
Any circuit family over `{H, S, T, CNOT}` preparing an arbitrary `n`-qubit state (`n ≥ 3`) to
error `ε ∈ (0, 1/16]` with size at most `M` satisfies:
1. `2 * M * log(6 * M) ≥ (2^n - 1) * log(1 / (4 * ε)) - log 8`, and
2. `M ≥ (2^n * log(1/ε)) / (48 * (n + log(log(1/ε)) + 4))` (i.e., `Ω(2^n log(1/ε) / (n +
  log log(1/ε)))`). -/
theorem size_lb_HSTCNOT {n M : ℕ} {ε : ℝ} (hn : 3 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : Circuit (n + q)),
        C.IsOver gateSetHSTCNOT ∧ C.length ≤ M ∧ PreparesApprox C ψ ε) :
    (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) - Real.log 8 ≤
      2 * (M : ℝ) * Real.log (6 * (M : ℝ)) ∧
    (2 ^ n : ℝ) * Real.log (1 / ε) / (48 * ((n : ℝ) + Real.log (Real.log (1 / ε)) + 4)) ≤
      (M : ℝ) := by
  classical
  have h2M : n ≤ 2 * M := data_le_two_mul_size_of_approx (by linarith) fun ψ hψ => by
    rcases hprep ψ hψ with ⟨q, C, hC, hlen, hap⟩
    refine ⟨q, C, ?_, hlen, hap⟩
    intro g hg
    rcases hC g hg with h | h | h | h <;> have := congrArg Sigma.fst h <;> dsimp at this <;> omega
  have hM1 : 1 ≤ M := by omega
  let Q : ℕ := n + 2 * M
  -- Build finite net F of marginalAmp vectors from all Fin M → DiscreteSlot Q
  let eBit : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨eSlot, _⟩ := card_discreteSlot_le Q
  let idxToAmp (v : Fin M → Fin ((Q + 2) ^ 2)) : Fin (2 ^ n) → ℝ :=
    if h : ∀ k : Fin M, ∃ s : DiscreteSlot Q, eSlot s = v k then
      let C := discreteSlotsToCircuit (List.ofFn fun k => (h k).choose)
      fun i => marginalAmp (Circuit.eval C (ketZero Q)) (eBit i)
    else
      fun i => if i.val = 0 then 1 else 0
  let F : Finset (Fin (2 ^ n) → ℝ) := Finset.univ.image idxToAmp
  have hF_card : F.card ≤ ((Q + 2) ^ 2) ^ M := by
    calc F.card ≤ (Finset.univ : Finset (Fin M → Fin ((Q + 2) ^ 2))).card := Finset.card_image_le
      _ = ((Q + 2) ^ 2) ^ M := by simp
  have hF_unit : ∀ u ∈ F, ∑ i : Fin (2 ^ n), (u i) ^ 2 = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    dsimp [idxToAmp]
    split_ifs with h
    · let C := discreteSlotsToCircuit (List.ofFn fun k => (h k).choose)
      dsimp only
      rw [Fintype.sum_equiv eBit
        (fun i => (marginalAmp (Circuit.eval C (ketZero Q)) (eBit i)) ^ 2)
        (fun x => (marginalAmp (Circuit.eval C (ketZero Q)) x) ^ 2) (fun _ => rfl),
        sum_sq_marginalAmp, LinearIsometryEquiv.norm_map, ketZero_eq, norm_ket, one_pow]
    · rw [Finset.sum_eq_single ⟨0, by positivity⟩]
      · simp
      · intro i _ hi; simp [Fin.val_ne_of_ne hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  have hnet : ∀ r : Fin (2 ^ n) → ℝ, (∀ i, 0 ≤ r i) → (∑ i : Fin (2 ^ n), (r i) ^ 2 = 1) →
      ∃ u ∈ F, ∑ i : Fin (2 ^ n), (u i - r i) ^ 2 ≤ ε ^ 2 := by
    intro r hr0 hr1
    let r' : (Fin n → Bool) → ℝ := fun x => r (eBit.symm x)
    have hr'0 : ∀ x, 0 ≤ r' x := fun x => hr0 _
    have hr'1 : ∑ x : Fin n → Bool, (r' x) ^ 2 = 1 := by
      rw [← Fintype.sum_equiv eBit (fun i => (r i) ^ 2) _ (fun i => by simp [r'])]; exact hr1
    let ψ := ofNonnegReal r'
    rcases hprep ψ (norm_ofNonnegReal r' hr'1) with ⟨q, C, hC, hlen, hap⟩
    rcases reindex_circuit_to_bounded_ancilla C hC hlen with ⟨C', hC', hlen', hmarg⟩
    rcases exists_discreteSlots_of_isOver_HSTCNOT C' hC' (hlen' ▸ hlen) with ⟨slots, hmat⟩
    let v : Fin M → Fin ((Q + 2) ^ 2) := fun k => eSlot (slots k)
    refine ⟨idxToAmp v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
    have hv : ∀ k : Fin M, ∃ s : DiscreteSlot Q, eSlot s = v k := fun k => ⟨slots k, rfl⟩
    have hch : (fun k : Fin M => (hv k).choose) = slots := by
      ext k; exact eSlot.injective (hv k).choose_spec
    have hamp_eq : ∀ i : Fin (2 ^ n), idxToAmp v i =
        marginalAmp (Circuit.eval C (ketZero (n + q))) (eBit i) := by
      intro i
      simp only [idxToAmp, dite_eq_left hv, hch]
      have hev : Circuit.eval (discreteSlotsToCircuit (List.ofFn slots)) (ketZero Q) =
          Circuit.eval C' (ketZero Q) := by simp [Circuit.eval, hmat]
      rw [hev, marginalAmp_eq, marginalAmp_eq, hmarg]
    simp_rw [hamp_eq]
    have hsum_eq : ∑ i : Fin (2 ^ n),
        (marginalAmp (Circuit.eval C (ketZero (n + q))) (eBit i) - r i) ^ 2 =
        ∑ x : Fin n → Bool,
        (marginalAmp (Circuit.eval C (ketZero (n + q))) x - ‖ψ.ofLp x‖) ^ 2 := by
      rw [Fintype.sum_equiv eBit _ _ (fun i => ?_)]
      rw [norm_ofNonnegReal_apply hr'0]; simp [r']
    rw [hsum_eq]
    exact (sum_sq_marginalAmp_sub_le _ _).trans
      (sq_le_sq' (by linarith [norm_nonneg (Circuit.eval C (ketZero (n +
        q)) - embedWithZeroAnc q ψ)]) hap)
  have hpack := card_ge_of_eps_net_nonneg_sphere (N := 2 ^ n) Nat.one_le_two_pow hε0 (by linarith)
    F hF_unit hnet
  -- Step 1: Take logs of 1 ≤ 8 * ((6M)^2)^M * (4ε)^{2^n - 1}
  have hQ2 : Q + 2 ≤ 6 * M := by omega
  have hcard_le : (F.card : ℝ) ≤ ((6 * (M : ℝ)) ^ 2) ^ M := by
    have h1 : F.card ≤ ((6 * M) ^ 2) ^ M :=
      hF_card.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hQ2 2) M)
    exact_mod_cast h1
  have h4ε_pos : 0 < 4 * ε := by positivity
  have h6M_pos : 0 < 6 * (M : ℝ) := by positivity
  have hprod : 1 ≤ 8 * ((6 * (M : ℝ)) ^ 2) ^ M * (4 * ε) ^ (2 ^ n - 1) := by
    calc 1 ≤ 8 * (F.card : ℝ) * (4 * ε) ^ (2 ^ n - 1) := hpack
      _ ≤ 8 * ((6 * (M : ℝ)) ^ 2) ^ M * (4 * ε) ^ (2 ^ n - 1) := by gcongr
  have hlog1 : (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) - Real.log 8 ≤
      2 * (M : ℝ) * Real.log (6 * (M : ℝ)) := by
    have h0 : (0 : ℝ) ≤ Real.log (8 * ((6 * (M : ℝ)) ^ 2) ^ M * (4 * ε) ^ (2 ^ n - 1)) := by
      rw [← Real.log_one]; exact Real.log_le_log (by norm_num) hprod
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h0
    have hinv : Real.log (4 * ε) = -Real.log (1 / (4 * ε)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, hinv] at h0
    push_cast at h0
    linarith
  refine ⟨hlog1, ?_⟩
  -- Step 2: Derive M ≥ (2^n log(1/ε)) / (48 * (n + log(log(1/ε)) + 4))
  -- From hlog1: 6M * log(6M) ≥ 3 * ((2^n - 1) log(1/(4ε)) - log 8)
  have h1ε_ge16 : 16 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog_ge : Real.log (1 / (4 * ε)) ≥ (1 / 2) * Real.log (1 / ε) := by
    have hsq : (1 / ε) ≤ (1 / (4 * ε)) ^ 2 := by
      have : 16 * ε ≤ 1 := by linarith
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      calc (1 / ε) * (4 * ε) ^ 2 = 16 * ε := by field_simp [hε0.ne']; ring
        _ ≤ 1 := this
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hlog1ε_ge : (2 : ℝ) ≤ Real.log (1 / ε) := by
    -- e^2 < 8 < 16 ≤ 1/ε
    have hexp : Real.exp 2 < 16 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 3 * 3 := mul_lt_mul he (le_of_lt he) (Real.exp_pos 1) (by norm_num)
        _ < 16 := by norm_num
    have := Real.log_le_log (Real.exp_pos 2) (hexp.le.trans h1ε_ge16)
    rwa [Real.log_exp] at this
  have hlog8_le : Real.log 8 ≤ 3 := by
    have hlt : (8 : ℝ) ≤ Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.log_le_log (by norm_num) hlt
    rwa [Real.log_exp] at this
  have h2n_ge8 : (8 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 8 ≤ 2 ^ n := calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  let A : ℝ := (2 ^ n : ℝ) * Real.log (1 / ε) / 4
  have hA_le_U : A ≤ (6 * (M : ℝ)) * Real.log (6 * (M : ℝ)) := by
    have h1 : (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) - Real.log 8 ≥
        (2 ^ n : ℝ) * Real.log (1 / ε) / 12 := by
      have h2n1 : (2 ^ n - 1 : ℝ) ≥ (7 / 8) * (2 ^ n : ℝ) := by linarith
      have hterm1 : (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) ≥
          (7 / 16) * ((2 ^ n : ℝ) * Real.log (1 / ε)) := by
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 / ε)]
      have hterm2 : Real.log 8 ≤ (3 / 16) * ((2 ^ n : ℝ) * Real.log (1 / ε)) := by
        nlinarith
      nlinarith
    dsimp only [A]
    linarith
  -- Show 6M ≥ A / log A using U = 6M * log(6M) ≥ A and x ↦ x / log x increasing on [e, ∞)
  have hA_ge_4 : 4 ≤ A := by
    dsimp [A]; nlinarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogA_ub : Real.log A ≤ (n : ℝ) + Real.log (Real.log (1 / ε)) + 4 := by
    dsimp [A]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤
        Real.exp 1)
      rwa [Real.log_exp] at h
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- Now prove A ≤ 12 * M * log A (Wait: either log(6M) ≤ 2 * log A, or 6M ≥ A ≥ A / log A!)
  have hmain : A / Real.log A ≤ 12 * (M : ℝ) := by
    by_cases hbig : A ≤ 6 * (M : ℝ)
    · have hlogA_ge1 : 1 ≤ Real.log A := by
        have h : Real.exp 1 ≤ A := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h
        rwa [Real.log_exp] at this
      calc A / Real.log A ≤ A / 1 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hlogA_ge1
        _ = A := div_one _
        _ ≤ 12 * (M : ℝ) := by linarith
    · push Not at hbig
      have hlog_le : Real.log (6 * (M : ℝ)) ≤ Real.log A :=
        Real.log_le_log h6M_pos hbig.le
      have h1 : A ≤ (6 * (M : ℝ)) * Real.log A :=
        hA_le_U.trans (mul_le_mul_of_nonneg_left hlog_le h6M_pos.le)
      have h2 : A / Real.log A ≤ 6 * (M : ℝ) := (div_le_iff₀ hlogA_pos).mpr h1
      linarith
  have hden_pos : 0 < (n : ℝ) + Real.log (Real.log (1 / ε)) + 4 := by
    have : 0 ≤ Real.log (Real.log (1 / ε)) := Real.log_nonneg (by linarith)
    positivity
  calc (2 ^ n : ℝ) * Real.log (1 / ε) / (48 * ((n : ℝ) + Real.log (Real.log (1 / ε)) + 4))
      = A / (12 * ((n : ℝ) + Real.log (Real.log (1 / ε)) + 4)) := by dsimp [A]; field_simp; ring
    _ ≤ A / (12 * Real.log A) := by
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    _ = (A / Real.log A) / 12 := by ring
    _ ≤ (12 * (M : ℝ)) / 12 := div_le_div_of_nonneg_right hmain (by norm_num)
    _ = (M : ℝ) := by ring

/-- **Corollary 2.5 (`cor:SA_LB_HSTCNOT`, `02quantum_computing_background.tex:183`)**:
Any layered circuit over `{H, S, T, CNOT}` preparing an arbitrary `n`-qubit state (`n ≥ 3`) to
error `ε ∈ (0, 1/16]` must have spacetime allocation at least
`Ω(2^n log(1/ε) / (n + log log(1/ε)))`. -/
theorem spacetimeAlloc_lb_HSTCNOT {n S : ℕ} {ε : ℝ} (hn : 3 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : SpacetimeCircuit (n + q)),
        C.IsOver gateSetHSTCNOT ∧ C.spacetimeAlloc ≤ S ∧ PreparesApprox C.toCircuit ψ ε) :
    (2 ^ n : ℝ) * Real.log (1 / ε) / (48 * ((n : ℝ) + Real.log (Real.log (1 / ε)) + 4)) ≤
      (S : ℝ) := by
  exact (size_lb_HSTCNOT (M := S) hn hε0 hε1 fun ψ hψ => by
    rcases hprep ψ hψ with ⟨q, C, hC, hS, hap⟩
    exact ⟨q, C.toCircuit, hC, C.size_le_spacetimeAlloc.trans hS, hap⟩).2


end Papers.arxiv_2303_02131
