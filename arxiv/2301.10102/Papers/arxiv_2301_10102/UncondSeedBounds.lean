module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.SeedBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Log Shaving Remark and Unconditional Polylogarithmic Seed Bounds

Complements `SeedBounds.lean` with:
- `layeredPRGSeedLen_noLogLog_bound` and `lyuAC0PRG_seed_bound_noLogLog` (Remark in Section 4):
  whenever a base CNF PRG shaves the $\log\log m$ factor to $O(\log m \cdot \log(m / \varepsilon))$,
  `lyuAC0PRG` achieves $O_d(\log^{d-1} M \cdot \log(M / \varepsilon))$ for every $d \ge 2$.
- `uncondPolarizedCNFPRG_seed_bound`, `layeredPRGSeedLen_quad_bound`, and
  `lyuUncondAC0PRG_seed_bound`: explicit polylogarithmic seed-length upper bounds for the
  unconditional polarized-walk generator `lyuUncondAC0PRG` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_10102

/-! ### Section 4 Final Remark: Shaving $\log\log M$ -/

/-- Inductive seed-length bound when `base` shaves the $\log\log m$ factor:
`layeredPRGSeedLen base m n S k M_D V_max epsInv ≤ C_out * (log M)^(m + 1) * log(M * epsInv)`. -/
theorem layeredPRGSeedLen_noLogLog_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤ C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2)) :
    ∀ (m c K : ℕ), 1 ≤ c → 1 ≤ K →
      ∃ C_out : ℕ, 1 ≤ C_out ∧
        ∀ (n M S k M_D V_max epsInv : ℕ),
          n ≤ M → 2 ≤ M → 1 ≤ epsInv →
          M ≤ S → M ≤ M_D → M ≤ V_max →
          S ≤ (M + 2) ^ c →
          max 1 k ≤ K * Nat.clog 2 (M + 2) →
          M_D ≤ (M + 2) ^ c →
          V_max ≤ (M + 2) ^ c →
          layeredPRGSeedLen base m n S k M_D V_max epsInv ≤
            C_out * (Nat.clog 2 (M + 2)) ^ (m + 1) * Nat.clog 2 (M * epsInv + 2) := by
  intro m
  induction m with
  | zero =>
    intro c _ hc1 _
    let C0 := max 1 (C_base * (c + 1) * (c + 3))
    refine ⟨C0, le_max_left 1 _, ?_⟩
    intro n M S k M_D V_max epsInv hnM hM2 heps1 _ hM_MD _ _ _ hMD _
    rw [layeredPRGSeedLen_zero, max_eq_right (le_trans hM2 hM_MD), max_eq_right heps1]
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hLE : L ≤ E :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right M heps1) 2)
    have hE2 : 2 ≤ E := le_trans hL2 hLE
    have h1 := hbase_seed n M_D epsInv (le_trans hnM hM_MD) (le_trans hM2 hM_MD) heps1
    have hcl1 : Nat.clog 2 (M_D + 2) ≤ (c + 1) * L := clog2_add_two_le_of_pow hM2 hc1 hMD
    have hcl2 : Nat.clog 2 (M_D * epsInv + 2) ≤ (c + 3) * E := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      have hMD_2L : M_D ≤ 2 ^ (c * L) := by
        calc
          M_D ≤ (M + 2) ^ c := hMD
          _ ≤ (2 ^ L) ^ c := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) c
          _ = 2 ^ (c * L) := by rw [← Nat.pow_mul, mul_comm]
      have hMD_2E : M_D ≤ 2 ^ (c * E) :=
        le_trans hMD_2L (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left c hLE))
      have he_2E : epsInv ≤ 2 ^ E :=
        le_trans
          (le_trans (Nat.le_mul_of_pos_left epsInv (by omega)) (Nat.le_add_right _ 2))
          (Nat.le_pow_clog (by norm_num) _)
      have hpos : 2 ≤ M_D * epsInv :=
        le_trans hM2 (le_trans hM_MD (Nat.le_mul_of_pos_right M_D heps1))
      calc
        M_D * epsInv + 2 ≤ 2 * (M_D * epsInv) := by omega
        _ ≤ 2 ^ 1 * (2 ^ (c * E) * 2 ^ E) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hMD_2E he_2E)
        _ = 2 ^ (1 + (c * E + E)) := by simp only [← Nat.pow_add]
        _ ≤ 2 ^ ((c + 3) * E) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have hr : (c + 3) * E = c * E + E + 2 * E := by ring
            omega
    calc
      base.seedLen n M_D epsInv
        ≤ C_base * ((c + 1) * L) * ((c + 3) * E) := by
            refine le_trans h1 ?_
            exact Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcl1) hcl2
      _ = (C_base * (c + 1) * (c + 3)) * L ^ 1 * E := by ring
      _ ≤ C0 * L ^ 1 * E :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 _))
  | succ m ihm =>
    intro c K hc1 hK1
    let c_m := 2 * c + K + 1
    let c_next := c + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K + 14
    let C_rec := C_t + K + 14
    let C_X := (c_m + 6) * (C_t + K + 4) + 2 * c_m + K + 16
    obtain ⟨C_sub, _, hIH⟩ := ihm c_next K_next (by dsimp only [c_next, c_m]; omega)
      (by dsimp only [K_next, c_m]; omega)
    let C_H_part := (C_t + K) * (K + 11)
    let C_X_part := C_base * (2 * c_m + 1) * C_X
    let C_Y_part := 192 * K * C_sub * C_rec
    let C_total := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_total, le_max_left 1 _, ?_⟩
    intro n M S k M_D V_max epsInv hnM hM2 heps1 hMS _ hMV hS hk hMD hV
    obtain ⟨hn_m2, h2_m2, hwHash_le, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, _, hclog_X, hclog_rec⟩ :=
      mkLayeredStepParams_log_bounds hnM hM2 heps1 hc1 hK1 hMS hS hMD hV hk
    obtain ⟨_, _, _, hepsX1, hepsRec1, _, _⟩ :=
      mkLayeredStepParams_error_le S k M_D V_max epsInv
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    have hL1 : 1 ≤ L := by
      dsimp only [L]
      have : 2 ^ 0 < M + 2 := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
      omega
    have hL_le_pow : L ≤ L ^ (m + 2) := Nat.le_self_pow (by omega) _
    have hL2_le_pow : L ^ 2 ≤ L ^ (m + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have hsH_final : (P.tSwitch + max 1 k) * rsFieldDim P.bHash n ≤
        C_H_part * L ^ (m + 2) * E :=
      le_trans hsH_le (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL_le_pow))
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : base.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ (m + 2) * E := by
      calc
        base.seedLen n (P.mMulti ^ 2) P.epsInvX
          ≤ C_base * ((2 * c_m + 1) * L) * (C_X * L * E) :=
              le_trans hsX_raw (Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcm2_clog) hclog_X)
        _ = C_X_part * L ^ 2 * E := by dsimp only [C_X_part]; ring
        _ ≤ C_X_part * L ^ (m + 2) * E :=
            Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL2_le_pow)
    have hM_Snx : M ≤ max 1 S + max 1 V_max := by omega
    have hM_MDnx : M ≤ max 1 S * 2 ^ P.wDT + max 1 V_max := by omega
    have hM_Vnx : M ≤ 2 * max 1 V_max := by omega
    have hsY_ih := hIH n M
      (max 1 S + max 1 V_max) P.wDT
      (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec
      hnM hM2 hepsRec1 hM_Snx hM_MDnx hM_Vnx hS_nx hwDT1 hMD_nx hV_nx
    have hw_sY_final : 2 ^ P.bHash *
        layeredPRGSeedLen base m n (max 1 S + max 1 V_max) P.wDT
          (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec ≤
        C_Y_part * L ^ (m + 2) * E := by
      have hw_def : 2 ^ P.bHash = P.wHash := rfl
      rw [hw_def]
      calc
        P.wHash * layeredPRGSeedLen base m n _ _ _ _ _
          ≤ (192 * K * L) * (C_sub * L ^ (m + 1) * Nat.clog 2 (M * P.epsInvRec + 2)) :=
            Nat.mul_le_mul hwHash_le hsY_ih
        _ ≤ (192 * K * L) * (C_sub * L ^ (m + 1) * (C_rec * E)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hclog_rec)
        _ = C_Y_part * L ^ (m + 2) * E := by
            dsimp only [C_Y_part]; rw [Nat.pow_succ]; ring
    rw [layeredPRGSeedLen_succ]
    dsimp only
    calc
      (P.tSwitch + max 1 k) * rsFieldDim P.bHash n +
          (base.seedLen n (P.mMulti ^ 2) P.epsInvX +
            2 ^ P.bHash * layeredPRGSeedLen base m n
              (max 1 S + max 1 V_max) P.wDT
              (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec)
        ≤ C_H_part * L ^ (m + 2) * E +
            (C_X_part * L ^ (m + 2) * E + C_Y_part * L ^ (m + 2) * E) :=
          Nat.add_le_add hsH_final (Nat.add_le_add hsX_final hw_sY_final)
      _ = (C_H_part + C_X_part + C_Y_part) * L ^ (m + 2) * E := by ring
      _ ≤ C_total * L ^ (m + 2) * E :=
          Nat.mul_le_mul_right E (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-- **Section 4 Final Remark (shaving $\log\log M$)**:
if a base CNF PRG achieves seed length `O(log m * log(m * epsInv))` without a `log log m` factor,
then `lyuAC0PRG` achieves seed length `O_d((log₂ M)^(d - 1) * log₂(M / eps))` for all `d ≥ 2`. -/
theorem lyuAC0PRG_seed_bound_noLogLog (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤ C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2))
    (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n M epsInv : ℕ), n ≤ M → 2 ≤ M → 1 ≤ epsInv →
        lyuAC0PRGSeedLen base n M d epsInv ≤
          C_d * (Nat.clog 2 (M + 2)) ^ (d - 1) * Nat.clog 2 (M * epsInv + 2) := by
  rcases d with _ | _ | _ | r
  · omega
  · omega
  · refine ⟨max 1 C_base, le_max_left 1 C_base, ?_⟩
    intro n M epsInv hnM hM2 heps1
    rw [lyuAC0PRGSeedLen_two, max_eq_right hM2, max_eq_right heps1]
    have h0 := hbase_seed n M epsInv hnM hM2 heps1
    calc
      base.seedLen n M epsInv
        ≤ C_base * Nat.clog 2 (M + 2) * Nat.clog 2 (M * epsInv + 2) := h0
      _ ≤ max 1 C_base * (Nat.clog 2 (M + 2)) ^ 1 * Nat.clog 2 (M * epsInv + 2) := by
          rw [pow_one]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_base))
  · let c0 := 1
    let K0 := 1
    let c_m := 2 * c0 + K0 + 1
    let c_next := c0 + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K0 + 14
    let C_rec := C_t + K0 + 14
    let C_X := (c_m + 6) * (C_t + K0 + 4) + 2 * c_m + K0 + 16
    obtain ⟨C_sub, _, hIH⟩ := layeredPRGSeedLen_noLogLog_bound base C_base hbase_seed (r + 1)
      c_next K_next (by dsimp only [c_next, c_m, c0, K0]; omega)
      (by dsimp only [K_next, c_m, c0, K0]; omega)
    let C_H_part := (C_t + K0) * (K0 + 11)
    let C_X_part := C_base * (2 * c_m + 1) * C_X
    let C_Y_part := 128 * C_sub * C_rec
    let C_d := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_d, le_max_left 1 _, ?_⟩
    intro n M epsInv hnM hM2 heps1
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hM1_eq : max 1 M = M := max_eq_right (by omega)
    have he1_eq : max 1 epsInv = epsInv := max_eq_right heps1
    have hM_c0 : M ≤ (M + 2) ^ c0 := by dsimp only [c0]; simp
    have hk_K0 : max 1 1 ≤ K0 * L := by dsimp only [K0]; omega
    obtain ⟨hn_m2, h2_m2, _, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, _, hclog_X, hclog_rec⟩ :=
      mkLayeredStepParams_log_bounds (c := c0) (K := K0) hnM hM2 heps1
        le_rfl le_rfl le_rfl hM_c0 hM_c0 hM_c0 hk_K0
    obtain ⟨_, _, _, hepsX1, hepsRec1, _, _⟩ :=
      mkLayeredStepParams_error_le M 1 M M epsInv
    let P := mkLayeredStepParams M 1 M M epsInv
    have hwHash_128 : 2 ^ P.bHash = 128 := by
      have hb_def : P.bHash = Nat.clog 2 (96 * max 1 1) := rfl
      rw [hb_def]
      have h96 : 96 * max 1 1 = 96 := by norm_num
      rw [h96]
      have hcl7 : Nat.clog 2 96 = 7 := by
        apply le_antisymm
        · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        · have : 2 ^ 6 < 96 := by norm_num
          have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
          omega
      rw [hcl7]
      norm_num
    have hL_le_pow : L ≤ L ^ (r + 2) := Nat.le_self_pow (by omega) _
    have hL2_le_pow : L ^ 2 ≤ L ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsH_final : (P.tSwitch + max 1 1) * rsFieldDim P.bHash n ≤
        C_H_part * L ^ (r + 2) * E :=
      le_trans hsH_le (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL_le_pow))
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : base.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ (r + 2) * E := by
      calc
        base.seedLen n (P.mMulti ^ 2) P.epsInvX
          ≤ C_base * ((2 * c_m + 1) * L) * (C_X * L * E) :=
              le_trans hsX_raw (Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcm2_clog) hclog_X)
        _ = C_X_part * L ^ 2 * E := by dsimp only [C_X_part]; ring
        _ ≤ C_X_part * L ^ (r + 2) * E :=
            Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL2_le_pow)
    have hM_Snx : M ≤ max 1 M + max 1 M := by omega
    have hM_MDnx : M ≤ max 1 M * 2 ^ P.wDT + max 1 M := by omega
    have hM_Vnx : M ≤ 2 * max 1 M := by omega
    have hsY_ih := hIH n M
      (max 1 M + max 1 M) P.wDT
      (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec
      hnM hM2 hepsRec1 hM_Snx hM_MDnx hM_Vnx hS_nx hwDT1 hMD_nx hV_nx
    have hw_sY_final : 2 ^ P.bHash *
        layeredPRGSeedLen base (r + 1) n (max 1 M + max 1 M) P.wDT
          (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec ≤
        C_Y_part * L ^ (r + 2) * E := by
      rw [hwHash_128]
      calc
        128 * layeredPRGSeedLen base (r + 1) n _ _ _ _ _
          ≤ 128 * (C_sub * L ^ (r + 2) * Nat.clog 2 (M * P.epsInvRec + 2)) :=
            Nat.mul_le_mul_left 128 hsY_ih
        _ ≤ 128 * (C_sub * L ^ (r + 2) * (C_rec * E)) :=
            Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left _ hclog_rec)
        _ = C_Y_part * L ^ (r + 2) * E := by dsimp only [C_Y_part]; ring
    rw [lyuAC0PRGSeedLen_add_three]
    rw [hM1_eq, he1_eq]
    rw [layeredPRGSeedLen_succ]
    dsimp only
    calc
      (P.tSwitch + max 1 1) * rsFieldDim P.bHash n +
          (base.seedLen n (P.mMulti ^ 2) P.epsInvX +
            2 ^ P.bHash * layeredPRGSeedLen base (r + 1) n
              (max 1 M + max 1 M) P.wDT
              (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec)
        ≤ C_H_part * L ^ (r + 2) * E +
            (C_X_part * L ^ (r + 2) * E + C_Y_part * L ^ (r + 2) * E) :=
          Nat.add_le_add hsH_final (Nat.add_le_add hsX_final hw_sY_final)
      _ = (C_H_part + C_X_part + C_Y_part) * L ^ (r + 2) * E := by ring
      _ ≤ C_d * L ^ (r + 2) * E :=
          Nat.mul_le_mul_right E (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-! ### Explicit Unconditional Polylogarithmic Seed-Length Bounds (`lyuUncondAC0PRG`) -/

/-- Explicit seed-length bound for the unconditional polarized-walk `CNFPRGProvider`:
for all `n ≤ m`, `2 ≤ m`, and `1 ≤ e`, `uncondPolarizedCNFPRG.seedLen n m e` uses at most
`1297036692682702848 * (log₂ m)^2 * (log₂(m / eps))^2` seed bits. -/
theorem uncondPolarizedCNFPRG_seed_bound {n m e : ℕ}
    (hnm : n ≤ m) (hm2 : 2 ≤ m) (he1 : 1 ≤ e) :
    uncondPolarizedCNFPRG.seedLen n m e ≤
      1297036692682702848 * (Nat.clog 2 (m + 2)) ^ 2 * (Nat.clog 2 (m * e + 2)) ^ 2 := by
  let M' := 1 + m * (n + 1)
  let L := Nat.clog 2 (m + 2)
  let E := Nat.clog 2 (m * e + 2)
  have hL2 : 2 ≤ L := by
    dsimp only [L]
    have : 2 ^ 1 < m + 2 := by omega
    have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
    omega
  have hLE : L ≤ E :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right m he1) 2)
  have hE2 : 2 ≤ E := le_trans hL2 hLE
  have hM'_pow : M' ≤ (m + 2) ^ 2 := by
    dsimp only [M']
    have h1 : m * (n + 1) ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    have h2 : (m + 2) ^ 2 = m * (m + 1) + 3 * m + 4 := by ring
    omega
  have hcl_M' : Nat.clog 2 (M' + 2) ≤ 3 * L :=
    clog2_add_two_le_of_pow hm2 (by norm_num : 1 ≤ 2) hM'_pow
  have hcrit_le : depth2CritInt M' ≤ 6291456 * L := by
    obtain ⟨_, _, hhi⟩ := depth2CritInt_bounds M'
    calc
      depth2CritInt M' ≤ 2 ^ 21 * Nat.clog 2 (M' + 2) := hhi
      _ ≤ 2 ^ 21 * (3 * L) := Nat.mul_le_mul_left _ hcl_M'
      _ = 6291456 * L := by ring
  have hne_clog : Nat.clog 2 (n * e + 2) ≤ E :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_right e hnm) 2)
  have hR_le : depth2WalkRounds n M' e ≤ 20266198323167232 * L ^ 2 * E := by
    rw [depth2WalkRounds_eq]
    have hsq : 512 * (depth2CritInt M') ^ 2 ≤ 20266198323167232 * L ^ 2 := by
      calc
        512 * (depth2CritInt M') ^ 2
          ≤ 512 * (6291456 * L) ^ 2 :=
            Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hcrit_le 2)
        _ = 20266198323167232 * L ^ 2 := by ring
    calc
      (512 * (depth2CritInt M') ^ 2) * Nat.clog 2 (n * e + 2)
        ≤ (20266198323167232 * L ^ 2) * E := Nat.mul_le_mul hsq hne_clog
      _ = 20266198323167232 * L ^ 2 * E := by ring
  have hdim_le : depth2WalkFieldDim n M' e ≤ 32 * E := by
    rw [depth2WalkFieldDim_eq]
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have hme_pow : m * e + 2 ≤ 2 ^ E := Nat.le_pow_clog (by norm_num) (m * e + 2)
    have hne_pow : n * e ≤ 2 ^ E :=
      le_trans (Nat.mul_le_mul_right e hnm) (by omega)
    have hn_pow : n ≤ 2 ^ E :=
      le_trans (Nat.le_mul_of_pos_right n he1) hne_pow
    have hE_pow : E ≤ 2 ^ E := le_of_lt Nat.lt_two_pow_self
    have hL_pow : L ≤ 2 ^ E := le_trans hLE hE_pow
    have hb1 : 128 * n * depth2CritInt M' ≤ 2 ^ (55 + 4 * E) := by
      have hc_pow : depth2CritInt M' ≤ 2 ^ 23 * 2 ^ E := by
        calc
          depth2CritInt M' ≤ 6291456 * L := hcrit_le
          _ ≤ 2 ^ 23 * 2 ^ E := Nat.mul_le_mul (by norm_num) hL_pow
      calc
        128 * n * depth2CritInt M'
          ≤ 2 ^ 7 * 2 ^ E * (2 ^ 23 * 2 ^ E) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn_pow) hc_pow
        _ = 2 ^ (30 + 2 * E) := by
            simp only [← Nat.pow_add]
            exact congrArg (2 ^ ·) (by omega)
        _ ≤ 2 ^ (55 + 4 * E) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb2 : depth2WalkRounds n M' e * n * e ≤ 2 ^ (55 + 4 * E) := by
      have hR_pow : depth2WalkRounds n M' e ≤ 2 ^ 55 * (2 ^ E) ^ 2 * 2 ^ E := by
        calc
          depth2WalkRounds n M' e ≤ 20266198323167232 * L ^ 2 * E := hR_le
          _ ≤ 2 ^ 55 * (2 ^ E) ^ 2 * 2 ^ E :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hL_pow 2))
                hE_pow
      calc
        depth2WalkRounds n M' e * n * e
          = depth2WalkRounds n M' e * (n * e) := by ring
        _ ≤ (2 ^ 55 * (2 ^ E) ^ 2 * 2 ^ E) * 2 ^ E := Nat.mul_le_mul hR_pow hne_pow
        _ = 2 ^ (55 + 4 * E) := by
            rw [← Nat.pow_mul]
            simp only [← Nat.pow_add]
            exact congrArg (2 ^ ·) (by omega)
    have hmax : max (128 * n * depth2CritInt M') (depth2WalkRounds n M' e * n * e) ≤
        2 ^ (55 + 4 * E) := max_le hb1 hb2
    have h2_le : 2 ≤ 2 ^ (55 + 4 * E) :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc
      max (128 * n * depth2CritInt M') (depth2WalkRounds n M' e * n * e) + 2
        ≤ 2 ^ (55 + 4 * E) + 2 ^ (55 + 4 * E) := Nat.add_le_add hmax h2_le
      _ = 2 ^ 1 * 2 ^ (55 + 4 * E) := by ring
      _ = 2 ^ (56 + 4 * E) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      _ ≤ 2 ^ (32 * E) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [uncondPolarizedCNFPRG_seedLen]
  calc
    (2 * depth2WalkFieldDim n M' e) * depth2WalkRounds n M' e
      ≤ (2 * (32 * E)) * (20266198323167232 * L ^ 2 * E) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdim_le) hR_le
    _ = 1297036692682702848 * L ^ 2 * E ^ 2 := by ring

/-- Inductive seed-length bound for `layeredPRGSeedLen` when `base : CNFPRGProvider` has
quadratic polylogarithmic seed length `O((log m)^2 * (log(m * e))^2)`. -/
theorem layeredPRGSeedLen_quad_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * (Nat.clog 2 (m + 2)) ^ 2 * (Nat.clog 2 (m * e + 2)) ^ 2) :
    ∀ (m c K : ℕ), 1 ≤ c → 1 ≤ K →
      ∃ C_out : ℕ, 1 ≤ C_out ∧
        ∀ (n M S k M_D V_max epsInv : ℕ),
          n ≤ M → 2 ≤ M → 1 ≤ epsInv →
          M ≤ S → M ≤ M_D → M ≤ V_max →
          S ≤ (M + 2) ^ c →
          max 1 k ≤ K * Nat.clog 2 (M + 2) →
          M_D ≤ (M + 2) ^ c →
          V_max ≤ (M + 2) ^ c →
          layeredPRGSeedLen base m n S k M_D V_max epsInv ≤
            C_out * (Nat.clog 2 (M + 2)) ^ (if m = 0 then 2 else m + 3) *
              (Nat.clog 2 (M * epsInv + 2)) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro c _ hc1 _
    let C0 := max 1 (C_base * (c + 1) ^ 2 * (c + 3) ^ 2)
    refine ⟨C0, le_max_left 1 _, ?_⟩
    intro n M S k M_D V_max epsInv hnM hM2 heps1 _ hM_MD _ _ _ hMD _
    rw [layeredPRGSeedLen_zero, max_eq_right (le_trans hM2 hM_MD), max_eq_right heps1]
    simp only [↓reduceIte]
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    have hLE : L ≤ E :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right M heps1) 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hE2 : 2 ≤ E := le_trans hL2 hLE
    have h1 := hbase_seed n M_D epsInv (le_trans hnM hM_MD) (le_trans hM2 hM_MD) heps1
    have hcl1 : Nat.clog 2 (M_D + 2) ≤ (c + 1) * L := clog2_add_two_le_of_pow hM2 hc1 hMD
    have hcl2 : Nat.clog 2 (M_D * epsInv + 2) ≤ (c + 3) * E := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      have hMD_2L : M_D ≤ 2 ^ (c * L) := by
        calc
          M_D ≤ (M + 2) ^ c := hMD
          _ ≤ (2 ^ L) ^ c := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) c
          _ = 2 ^ (c * L) := by rw [← Nat.pow_mul, mul_comm]
      have hMD_2E : M_D ≤ 2 ^ (c * E) :=
        le_trans hMD_2L (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left c hLE))
      have he_2E : epsInv ≤ 2 ^ E :=
        le_trans
          (le_trans (Nat.le_mul_of_pos_left epsInv (by omega)) (Nat.le_add_right _ 2))
          (Nat.le_pow_clog (by norm_num) _)
      have hpos : 2 ≤ M_D * epsInv :=
        le_trans hM2 (le_trans hM_MD (Nat.le_mul_of_pos_right M_D heps1))
      calc
        M_D * epsInv + 2 ≤ 2 * (M_D * epsInv) := by omega
        _ ≤ 2 ^ 1 * (2 ^ (c * E) * 2 ^ E) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hMD_2E he_2E)
        _ = 2 ^ (1 + (c * E + E)) := by simp only [← Nat.pow_add]
        _ ≤ 2 ^ ((c + 3) * E) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have hr : (c + 3) * E = c * E + E + 2 * E := by ring
            omega
    calc
      base.seedLen n M_D epsInv
        ≤ C_base * ((c + 1) * L) ^ 2 * ((c + 3) * E) ^ 2 := by
            refine le_trans h1 ?_
            exact Nat.mul_le_mul
              (Nat.mul_le_mul_left C_base (Nat.pow_le_pow_left hcl1 2))
              (Nat.pow_le_pow_left hcl2 2)
      _ = (C_base * (c + 1) ^ 2 * (c + 3) ^ 2) * L ^ 2 * E ^ 2 := by ring
      _ ≤ C0 * L ^ 2 * E ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 _))
  | succ m ihm =>
    intro c K hc1 hK1
    let c_m := 2 * c + K + 1
    let c_next := c + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K + 14
    let C_rec := C_t + K + 14
    let C_X := (c_m + 6) * (C_t + K + 4) + 2 * c_m + K + 16
    obtain ⟨C_sub, _, hIH⟩ := ihm c_next K_next (by dsimp only [c_next, c_m]; omega)
      (by dsimp only [K_next, c_m]; omega)
    let C_H_part := (C_t + K) * (K + 11)
    let C_X_part := C_base * (2 * c_m + 1) ^ 2 * C_X ^ 2
    let C_Y_part := 192 * K * C_sub * C_rec ^ 2
    let C_total := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_total, le_max_left 1 _, ?_⟩
    intro n M S k M_D V_max epsInv hnM hM2 heps1 hMS _ _ hS hk hMD hV
    obtain ⟨hn_m2, h2_m2, hwHash_le, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, _, hclog_X, hclog_rec⟩ :=
      mkLayeredStepParams_log_bounds hnM hM2 heps1 hc1 hK1 hMS hS hMD hV hk
    obtain ⟨_, _, _, hepsX1, hepsRec1, _, _⟩ :=
      mkLayeredStepParams_error_le S k M_D V_max epsInv
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    have hL1 : 1 ≤ L := by
      dsimp only [L]
      have : 2 ^ 0 < M + 2 := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
      omega
    have hE1 : 1 ≤ E := by
      dsimp only [E]
      have : 2 ^ 0 < M * epsInv + 2 := by
        have : 1 ≤ M * epsInv := Nat.mul_pos (by omega) heps1
        omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
      omega
    have hsucc_ne : m + 1 ≠ 0 := by omega
    simp only [hsucc_ne, ↓reduceIte]
    have hL_le_pow : L ≤ L ^ (m + 1 + 3) := Nat.le_self_pow (by omega) _
    have hE_le_sq : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) _
    have hL4_le_pow : L ^ 4 ≤ L ^ (m + 1 + 3) := Nat.pow_le_pow_right hL1 (by omega)
    have hesub_le : (if m = 0 then 2 else m + 3) ≤ m + 3 := by split_ifs <;> omega
    have hLesub_le : L ^ (if m = 0 then 2 else m + 3) ≤ L ^ (m + 3) :=
      Nat.pow_le_pow_right hL1 hesub_le
    have hsH_final : (P.tSwitch + max 1 k) * rsFieldDim P.bHash n ≤
        C_H_part * L ^ (m + 1 + 3) * E ^ 2 := by
      calc
        (P.tSwitch + max 1 k) * rsFieldDim P.bHash n
          ≤ C_H_part * L * E := hsH_le
        _ ≤ C_H_part * L ^ (m + 1 + 3) * E ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C_H_part hL_le_pow) hE_le_sq
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : base.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ (m + 1 + 3) * E ^ 2 := by
      calc
        base.seedLen n (P.mMulti ^ 2) P.epsInvX
          ≤ C_base * ((2 * c_m + 1) * L) ^ 2 * (C_X * L * E) ^ 2 := by
              refine le_trans hsX_raw ?_
              exact Nat.mul_le_mul
                (Nat.mul_le_mul_left C_base (Nat.pow_le_pow_left hcm2_clog 2))
                (Nat.pow_le_pow_left hclog_X 2)
        _ = C_X_part * L ^ 4 * E ^ 2 := by dsimp only [C_X_part]; ring
        _ ≤ C_X_part * L ^ (m + 1 + 3) * E ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL4_le_pow)
    have hM_Snx : M ≤ max 1 S + max 1 V_max := by omega
    have hM_MDnx : M ≤ max 1 S * 2 ^ P.wDT + max 1 V_max := by omega
    have hM_Vnx : M ≤ 2 * max 1 V_max := by omega
    have hsY_ih := hIH n M
      (max 1 S + max 1 V_max) P.wDT
      (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec
      hnM hM2 hepsRec1 hM_Snx hM_MDnx hM_Vnx hS_nx hwDT1 hMD_nx hV_nx
    have hw_sY_final : 2 ^ P.bHash *
        layeredPRGSeedLen base m n (max 1 S + max 1 V_max) P.wDT
          (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec ≤
        C_Y_part * L ^ (m + 1 + 3) * E ^ 2 := by
      have hw_def : 2 ^ P.bHash = P.wHash := rfl
      rw [hw_def]
      calc
        P.wHash * layeredPRGSeedLen base m n _ _ _ _ _
          ≤ (192 * K * L) *
              (C_sub * L ^ (if m = 0 then 2 else m + 3) *
                (Nat.clog 2 (M * P.epsInvRec + 2)) ^ 2) :=
            Nat.mul_le_mul hwHash_le hsY_ih
        _ ≤ (192 * K * L) * (C_sub * L ^ (m + 3) * (C_rec * E) ^ 2) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul (Nat.mul_le_mul_left C_sub hLesub_le)
                (Nat.pow_le_pow_left hclog_rec 2))
        _ = C_Y_part * L ^ (m + 4) * E ^ 2 := by
            dsimp only [C_Y_part]; rw [show m + 4 = (m + 3) + 1 by omega, Nat.pow_succ]; ring
        _ = C_Y_part * L ^ (m + 1 + 3) * E ^ 2 := by
            rw [show m + 1 + 3 = m + 4 by omega]
    rw [layeredPRGSeedLen_succ]
    dsimp only
    calc
      (P.tSwitch + max 1 k) * rsFieldDim P.bHash n +
          (base.seedLen n (P.mMulti ^ 2) P.epsInvX +
            2 ^ P.bHash * layeredPRGSeedLen base m n
              (max 1 S + max 1 V_max) P.wDT
              (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec)
        ≤ C_H_part * L ^ (m + 1 + 3) * E ^ 2 +
            (C_X_part * L ^ (m + 1 + 3) * E ^ 2 + C_Y_part * L ^ (m + 1 + 3) * E ^ 2) :=
          Nat.add_le_add hsH_final (Nat.add_le_add hsX_final hw_sY_final)
      _ = (C_H_part + C_X_part + C_Y_part) * L ^ (m + 1 + 3) * E ^ 2 := by ring
      _ ≤ C_total * L ^ (m + 1 + 3) * E ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-- **Unconditional Polarized-Walk $\mathsf{AC}^0$ PRG Seed-Length Theorem**:
for every depth `d ≥ 2`, there exists an explicit constant `C_d ≥ 1` such that for all
`n ≤ M`, `2 ≤ M`, and `1 ≤ epsInv`, the completely unconditional generator
`lyuUncondAC0PRG n M d epsInv` uses seed length at most
`C_d * (log₂ M)^(if d = 2 then 2 else d + 1) * (log₂(M / eps))^2`
(in particular `≤ C_d * (log₂ M)^(d + 1) * (log₂(M / eps))^2` for all `d ≥ 2`). -/
theorem lyuUncondAC0PRG_seed_bound (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n M epsInv : ℕ), n ≤ M → 2 ≤ M → 1 ≤ epsInv →
        lyuAC0PRGSeedLen uncondPolarizedCNFPRG n M d epsInv ≤
          C_d * (Nat.clog 2 (M + 2)) ^ (if d = 2 then 2 else d + 1) *
            (Nat.clog 2 (M * epsInv + 2)) ^ 2 ∧
        lyuAC0PRGSeedLen uncondPolarizedCNFPRG n M d epsInv ≤
          C_d * (Nat.clog 2 (M + 2)) ^ (d + 1) *
            (Nat.clog 2 (M * epsInv + 2)) ^ 2 := by
  let C_base : ℕ := 1297036692682702848
  have hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      uncondPolarizedCNFPRG.seedLen n m e ≤
        C_base * (Nat.clog 2 (m + 2)) ^ 2 * (Nat.clog 2 (m * e + 2)) ^ 2 :=
    fun _ _ _ hnm hm2 he1 => uncondPolarizedCNFPRG_seed_bound hnm hm2 he1
  rcases d with _ | _ | _ | r
  · omega
  · omega
  · refine ⟨max 1 C_base, le_max_left 1 C_base, ?_⟩
    intro n M epsInv hnM hM2 heps1
    rw [lyuAC0PRGSeedLen_two, max_eq_right hM2, max_eq_right heps1]
    simp only [↓reduceIte]
    have hL1 : 1 ≤ Nat.clog 2 (M + 2) := by
      have : 2 ^ 0 < M + 2 := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
      omega
    have h0 := hbase_seed n M epsInv hnM hM2 heps1
    have hmain : uncondPolarizedCNFPRG.seedLen n M epsInv ≤
        max 1 C_base * (Nat.clog 2 (M + 2)) ^ 2 * (Nat.clog 2 (M * epsInv + 2)) ^ 2 :=
      le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_base)))
    refine ⟨hmain, le_trans hmain ?_⟩
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by norm_num : 2 ≤ 3)))
  · let c0 := 1
    let K0 := 1
    let c_m := 2 * c0 + K0 + 1
    let c_next := c0 + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K0 + 14
    let C_rec := C_t + K0 + 14
    let C_X := (c_m + 6) * (C_t + K0 + 4) + 2 * c_m + K0 + 16
    obtain ⟨C_sub, _, hIH⟩ := layeredPRGSeedLen_quad_bound uncondPolarizedCNFPRG C_base hbase_seed
      (r + 1) c_next K_next (by dsimp only [c_next, c_m, c0, K0]; omega)
      (by dsimp only [K_next, c_m, c0, K0]; omega)
    let C_H_part := (C_t + K0) * (K0 + 11)
    let C_X_part := C_base * (2 * c_m + 1) ^ 2 * C_X ^ 2
    let C_Y_part := 128 * C_sub * C_rec ^ 2
    let C_d := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_d, le_max_left 1 _, ?_⟩
    intro n M epsInv hnM hM2 heps1
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hE1 : 1 ≤ E := by
      dsimp only [E]
      have : 2 ^ 0 < M * epsInv + 2 := by
        have : 1 ≤ M * epsInv := Nat.mul_pos (by omega) heps1
        omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
      omega
    have hr3_ne2 : r + 3 ≠ 2 := by omega
    simp only [hr3_ne2, ↓reduceIte]
    have hM1_eq : max 1 M = M := max_eq_right (by omega)
    have he1_eq : max 1 epsInv = epsInv := max_eq_right heps1
    have hM_c0 : M ≤ (M + 2) ^ c0 := by dsimp only [c0]; simp
    have hk_K0 : max 1 1 ≤ K0 * L := by dsimp only [K0]; omega
    obtain ⟨hn_m2, h2_m2, _, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, _, hclog_X, hclog_rec⟩ :=
      mkLayeredStepParams_log_bounds (c := c0) (K := K0) hnM hM2 heps1
        le_rfl le_rfl le_rfl hM_c0 hM_c0 hM_c0 hk_K0
    obtain ⟨_, _, _, hepsX1, hepsRec1, _, _⟩ :=
      mkLayeredStepParams_error_le M 1 M M epsInv
    let P := mkLayeredStepParams M 1 M M epsInv
    have hwHash_128 : 2 ^ P.bHash = 128 := by
      have hb_def : P.bHash = Nat.clog 2 (96 * max 1 1) := rfl
      rw [hb_def]
      have h96 : 96 * max 1 1 = 96 := by norm_num
      rw [h96]
      have hcl7 : Nat.clog 2 96 = 7 := by
        apply le_antisymm
        · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        · have : 2 ^ 6 < 96 := by norm_num
          have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
          omega
      rw [hcl7]
      norm_num
    have hL_le_pow : L ≤ L ^ (r + 3 + 1) := Nat.le_self_pow (by omega) _
    have hE_le_sq : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) _
    have hL4_le_pow : L ^ 4 ≤ L ^ (r + 3 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsH_final : (P.tSwitch + max 1 1) * rsFieldDim P.bHash n ≤
        C_H_part * L ^ (r + 3 + 1) * E ^ 2 := by
      calc
        (P.tSwitch + max 1 1) * rsFieldDim P.bHash n
          ≤ C_H_part * L * E := hsH_le
        _ ≤ C_H_part * L ^ (r + 3 + 1) * E ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C_H_part hL_le_pow) hE_le_sq
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : uncondPolarizedCNFPRG.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ (r + 3 + 1) * E ^ 2 := by
      calc
        uncondPolarizedCNFPRG.seedLen n (P.mMulti ^ 2) P.epsInvX
          ≤ C_base * ((2 * c_m + 1) * L) ^ 2 * (C_X * L * E) ^ 2 := by
              refine le_trans hsX_raw ?_
              exact Nat.mul_le_mul
                (Nat.mul_le_mul_left C_base (Nat.pow_le_pow_left hcm2_clog 2))
                (Nat.pow_le_pow_left hclog_X 2)
        _ = C_X_part * L ^ 4 * E ^ 2 := by dsimp only [C_X_part]; ring
        _ ≤ C_X_part * L ^ (r + 3 + 1) * E ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL4_le_pow)
    have hM_Snx : M ≤ max 1 M + max 1 M := by omega
    have hM_MDnx : M ≤ max 1 M * 2 ^ P.wDT + max 1 M := by omega
    have hM_Vnx : M ≤ 2 * max 1 M := by omega
    have hsY_ih := hIH n M
      (max 1 M + max 1 M) P.wDT
      (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec
      hnM hM2 hepsRec1 hM_Snx hM_MDnx hM_Vnx hS_nx hwDT1 hMD_nx hV_nx
    have hr1_ne0 : r + 1 ≠ 0 := by omega
    simp only [hr1_ne0, ↓reduceIte] at hsY_ih
    have hw_sY_final : 2 ^ P.bHash *
        layeredPRGSeedLen uncondPolarizedCNFPRG (r + 1) n (max 1 M + max 1 M) P.wDT
          (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec ≤
        C_Y_part * L ^ (r + 3 + 1) * E ^ 2 := by
      rw [hwHash_128]
      calc
        128 * layeredPRGSeedLen uncondPolarizedCNFPRG (r + 1) n _ _ _ _ _
          ≤ 128 * (C_sub * L ^ (r + 1 + 3) * (Nat.clog 2 (M * P.epsInvRec + 2)) ^ 2) :=
            Nat.mul_le_mul_left 128 hsY_ih
        _ ≤ 128 * (C_sub * L ^ (r + 1 + 3) * (C_rec * E) ^ 2) :=
            Nat.mul_le_mul_left 128
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hclog_rec 2))
        _ = C_Y_part * L ^ (r + 1 + 3) * E ^ 2 := by dsimp only [C_Y_part]; ring
        _ = C_Y_part * L ^ (r + 3 + 1) * E ^ 2 := by
            rw [show r + 1 + 3 = r + 3 + 1 by omega]
    have hmain : lyuAC0PRGSeedLen uncondPolarizedCNFPRG n M (r + 3) epsInv ≤
        C_d * L ^ (r + 3 + 1) * E ^ 2 := by
      rw [lyuAC0PRGSeedLen_add_three]
      rw [hM1_eq, he1_eq]
      rw [layeredPRGSeedLen_succ]
      dsimp only
      calc
        (P.tSwitch + max 1 1) * rsFieldDim P.bHash n +
            (uncondPolarizedCNFPRG.seedLen n (P.mMulti ^ 2) P.epsInvX +
              2 ^ P.bHash * layeredPRGSeedLen uncondPolarizedCNFPRG (r + 1) n
                (max 1 M + max 1 M) P.wDT
                (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec)
          ≤ C_H_part * L ^ (r + 3 + 1) * E ^ 2 +
              (C_X_part * L ^ (r + 3 + 1) * E ^ 2 + C_Y_part * L ^ (r + 3 + 1) * E ^ 2) :=
            Nat.add_le_add hsH_final (Nat.add_le_add hsX_final hw_sY_final)
        _ = (C_H_part + C_X_part + C_Y_part) * L ^ (r + 3 + 1) * E ^ 2 := by ring
        _ ≤ C_d * L ^ (r + 3 + 1) * E ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 _))
    exact ⟨hmain, hmain⟩

end Papers.arxiv_2301_10102
