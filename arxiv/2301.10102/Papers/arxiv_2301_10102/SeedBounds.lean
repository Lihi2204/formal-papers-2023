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

public import Papers.arxiv_2301_10102.PartitioningPRG
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Asymptotic Seed-Length Bounds (Theorems 1, 3, and 4)

Formalizes the main non-asymptotic seed-length upper bounds for Lyu's partitioning-based
$\mathsf{AC}^0$ pseudorandom generator:
- `mkLayeredStepParams_log_bounds`: single-step logarithm and parameter bounds.
- `layeredPRGSeedLen_bound` and `lyuAC0PRG_seed_bound` (Theorem 1):
  $O_d(\log^{d-1} M \cdot \log(M / \varepsilon) \cdot \log\log M)$ seed length given any
  $O(\log m \cdot \log(m / \varepsilon) \cdot \log\log m)$-seed CNF PRG provider (Theorem 3).
- `lyuFaninAC0PRG_seed_bound` (Theorem 4):
  $O_d((\log^2 M + k \cdot \log^d M) \cdot \log(M / \varepsilon) \cdot \log\log M)$ seed length
  for `d`-layer formulas above width-`k` bottom DNFs (`k ≤ log₂(M + 2)`).
-/

public section

namespace Papers.arxiv_2301_10102

/-! ### Elementary `Nat.clog 2` Arithmetic Helpers -/

/-- `2 ≤ Nat.clog 2 (m + 2)` whenever `2 ≤ m`. -/
theorem two_le_clog2_add_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ Nat.clog 2 (m + 2) := by
  have hlt : 2 ^ 1 < m + 2 := by omega
  have hc := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
  omega

/-- `1 ≤ Nat.clog 2 (x + 2)` for every `x : ℕ`. -/
theorem one_le_clog2_add_two (x : ℕ) : 1 ≤ Nat.clog 2 (x + 2) := by
  have hlt : 2 ^ 0 < x + 2 := by omega
  have hc := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
  omega

private theorem two_pow_clog2_le_two_mul {x : ℕ} (hx2 : 2 ≤ x) :
    2 ^ Nat.clog 2 x ≤ 2 * x := by
  let r := Nat.clog 2 x
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    have hlt : 2 ^ 0 < x := by omega
    have hc := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
    omega
  have hprev : 2 ^ (r - 1) < x :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by dsimp only [r]; omega)
  have heq : r = (r - 1) + 1 := by omega
  calc
    2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← heq]
    _ = 2 * 2 ^ (r - 1) := by rw [Nat.pow_succ, mul_comm]
    _ ≤ 2 * x := Nat.mul_le_mul_left 2 (le_of_lt hprev)

private theorem lin_mul_le_pow {a b : ℕ} (hb2 : 2 ≤ b) :
    ∀ m : ℕ, 1 ≤ m → a ≤ b → m * a ≤ b ^ m := by
  intro m hm hab
  induction m with
  | zero => omega
  | succ m' ihm =>
    cases m' with
    | zero => simpa using hab
    | succ m'' =>
      have ih1 := ihm (by omega)
      have hge : a ≤ b ^ (m'' + 1) := le_trans hab (Nat.le_self_pow (by omega) _)
      calc
        (m'' + 2) * a = (m'' + 1) * a + a := by ring
        _ ≤ b ^ (m'' + 1) + b ^ (m'' + 1) := Nat.add_le_add ih1 hge
        _ = 2 * b ^ (m'' + 1) := by ring
        _ ≤ b * b ^ (m'' + 1) := Nat.mul_le_mul_right _ hb2
        _ = b ^ (m'' + 2) := by ring

/-- Base-2 ceiling-log bound for polynomial growth `A ≤ (M + 2)^c`. -/
theorem clog2_add_two_le_of_pow {A M c : ℕ} (hM2 : 2 ≤ M) (hc1 : 1 ≤ c)
    (hA : A ≤ (M + 2) ^ c) :
    Nat.clog 2 (A + 2) ≤ (c + 1) * Nat.clog 2 (M + 2) := by
  let L := Nat.clog 2 (M + 2)
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    have : 2 ^ 0 < M + 2 := by omega
    have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
    omega
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  have hM_le : M + 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) (M + 2)
  have h2_le : 2 ≤ (M + 2) ^ c :=
    le_trans (by omega : 2 ≤ M + 2) (Nat.le_self_pow (by omega) _)
  calc
    A + 2 ≤ (M + 2) ^ c + (M + 2) ^ c := Nat.add_le_add hA h2_le
    _ = 2 * (M + 2) ^ c := by ring
    _ ≤ 2 ^ 1 * (2 ^ L) ^ c := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM_le c)
    _ = 2 ^ (1 + L * c) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ ((c + 1) * L) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hr : (c + 1) * L = L * c + L := by ring
        omega

private theorem clog2_linear_le_clog2 {X K L : ℕ} (hL2 : 2 ≤ L) (hK1 : 1 ≤ K)
    (hX : X ≤ K * L) :
    Nat.clog 2 (X + 2) ≤ (K + 1) * Nat.clog 2 (L + 2) := by
  let LL := Nat.clog 2 (L + 2)
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  have hL_pow : L + 2 ≤ 2 ^ LL := Nat.le_pow_clog (by norm_num) (L + 2)
  calc
    X + 2 ≤ K * L + 2 := Nat.add_le_add_right hX 2
    _ ≤ (K + 1) * (L + 2) := by
        have hr : (K + 1) * (L + 2) = K * L + 2 + (2 * K + L) := by ring
        omega
    _ ≤ (L + 2) ^ (K + 1) := lin_mul_le_pow (by omega) (K + 1) (by omega) le_rfl
    _ ≤ (2 ^ LL) ^ (K + 1) := Nat.pow_le_pow_left hL_pow _
    _ = 2 ^ ((K + 1) * LL) := by rw [← Nat.pow_mul, mul_comm]

/-! ### Single-Step Parameter and Logarithm Bounds -/

/-- Single-step parameter and logarithm bounds for `mkLayeredStepParams` when
`S, M_D, V_max ≤ (M + 2)^c` and `max 1 k ≤ K * L`. -/
theorem mkLayeredStepParams_log_bounds {n M S k M_D V_max epsInv c K : ℕ}
    (hnM : n ≤ M) (hM2 : 2 ≤ M) (heps1 : 1 ≤ epsInv) (hc1 : 1 ≤ c) (hK1 : 1 ≤ K)
    (hMS : M ≤ S)
    (hS : S ≤ (M + 2) ^ c) (hMD : M_D ≤ (M + 2) ^ c) (hV : V_max ≤ (M + 2) ^ c)
    (hk : max 1 k ≤ K * Nat.clog 2 (M + 2)) :
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    let LL := Nat.clog 2 (L + 2)
    let c_m := 2 * c + K + 1
    let c_next := c + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K + 14
    let C_rec := C_t + K + 14
    let C_X := (c_m + 6) * (C_t + K + 4) + 2 * c_m + K + 16
    n ≤ P.mMulti ^ 2 ∧
    2 ≤ P.mMulti ^ 2 ∧
    P.wHash ≤ 192 * K * L ∧
    max 1 P.wDT ≤ K_next * L ∧
    (max 1 S + max 1 V_max) ≤ (M + 2) ^ c_next ∧
    (max 1 S * 2 ^ P.wDT + max 1 V_max) ≤ (M + 2) ^ c_next ∧
    (2 * max 1 V_max) ≤ (M + 2) ^ c_next ∧
    ((P.tSwitch + max 1 k) * rsFieldDim P.bHash n) ≤ (C_t + K) * (K + 11) * L * E ∧
    Nat.clog 2 (P.mMulti ^ 2 + 2) ≤ (2 * c_m + 1) * L ∧
    Nat.clog 2 (Nat.clog 2 (P.mMulti ^ 2 + 2) + 2) ≤ (2 * c_m + 2) * LL ∧
    Nat.clog 2 (P.mMulti ^ 2 * P.epsInvX + 2) ≤ C_X * L * E ∧
    Nat.clog 2 (M * P.epsInvRec + 2) ≤ C_rec * E := by
  intro P L E LL c_m c_next K_next C_t C_rec C_X
  have hL2 : 2 ≤ L := by
    dsimp only [L]
    have : 2 ^ 1 < M + 2 := by omega
    have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
    omega
  have hLE : L ≤ E :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right M heps1) 2)
  have hE2 : 2 ≤ E := le_trans hL2 hLE
  have hL_le_M2 : L ≤ M + 2 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)
  have hS1_le : max 1 S ≤ (M + 2) ^ c := max_le (Nat.one_le_pow _ _ (by omega)) hS
  have hMD1_le : max 1 M_D ≤ (M + 2) ^ c := max_le (Nat.one_le_pow _ _ (by omega)) hMD
  have hV1_le : max 1 V_max ≤ (M + 2) ^ c := max_le (Nat.one_le_pow _ _ (by omega)) hV
  have hk_pow : max 1 k ≤ (M + 2) ^ (K + 1) := by
    calc
      max 1 k ≤ K * L := hk
      _ ≤ (K + 1) * (M + 2) :=
          le_trans (Nat.mul_le_mul_left K hL_le_M2) (Nat.mul_le_mul_right (M + 2) (by omega))
      _ ≤ (M + 2) ^ (K + 1) := lin_mul_le_pow (by omega) (K + 1) (by omega) le_rfl
  have hmMulti_pow : P.mMulti ≤ (M + 2) ^ c_m := by
    have hprod : max 1 S * max 1 M_D * max 1 k ≤ (M + 2) ^ c_m := by
      calc
        max 1 S * max 1 M_D * max 1 k
          ≤ (M + 2) ^ c * (M + 2) ^ c * (M + 2) ^ (K + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hS1_le hMD1_le) hk_pow
        _ = (M + 2) ^ c_m := by
            dsimp only [c_m]
            rw [← Nat.pow_add, ← Nat.pow_add]
            have hr : c + c + (K + 1) = 2 * c + K + 1 := by ring
            rw [hr]
    exact max_le (le_trans (by omega : 2 ≤ M + 2) (Nat.le_self_pow (by omega) _)) hprod
  have hmMulti_ge_M : M ≤ P.mMulti := by
    have hm_def : P.mMulti = max 2 (max 1 S * max 1 M_D * max 1 k) := rfl
    have h1 : S ≤ max 1 S * max 1 M_D * max 1 k := by
      calc
        S ≤ max 1 S * 1 := by rw [mul_one]; exact le_max_right 1 S
        _ ≤ max 1 S * (max 1 M_D * max 1 k) :=
            Nat.mul_le_mul_left _ (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
        _ = max 1 S * max 1 M_D * max 1 k := by ring
    rw [hm_def]
    omega
  have hn_le_m2 : n ≤ P.mMulti ^ 2 := by
    have : P.mMulti ≤ P.mMulti ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have h2_le_m2 : 2 ≤ P.mMulti ^ 2 := by
    have hm2 : 2 ≤ P.mMulti := le_max_left 2 _
    exact le_trans hm2 (Nat.le_self_pow (by norm_num) _)
  have hwDT_le : P.wDT ≤ K_next * L :=
    clog2_add_two_le_of_pow hM2 (by dsimp only [c_m]; omega) hmMulti_pow
  have hwDT1_le : max 1 P.wDT ≤ K_next * L :=
    max_le (Nat.mul_pos (by dsimp only [K_next, c_m]; omega) (by omega)) hwDT_le
  have hwHash_le : P.wHash ≤ 192 * K * L := by
    have h1 : P.wHash ≤ 2 * (96 * max 1 k) :=
      two_pow_clog2_le_two_mul (x := 96 * max 1 k) (by have := le_max_left 1 k; omega)
    calc
      P.wHash ≤ 2 * (96 * max 1 k) := h1
      _ ≤ 2 * (96 * (K * L)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 96 hk)
      _ = 192 * K * L := by ring
  have hpow_wDT : 2 ^ P.wDT ≤ (M + 2) ^ (c_m + 1) := by
    have hm2 : 2 ≤ P.mMulti := le_max_left 2 _
    have h1 : 2 ^ P.wDT ≤ 2 * (P.mMulti + 2) :=
      two_pow_clog2_le_two_mul (x := P.mMulti + 2) (by omega)
    have h2 : 2 * (P.mMulti + 2) ≤ 4 * P.mMulti := by omega
    calc
      2 ^ P.wDT ≤ 4 * P.mMulti := le_trans h1 h2
      _ ≤ (M + 2) * (M + 2) ^ c_m := Nat.mul_le_mul (by omega) hmMulti_pow
      _ = (M + 2) ^ (c_m + 1) := by ring
  have hS_next : max 1 S + max 1 V_max ≤ (M + 2) ^ c_next := by
    calc
      max 1 S + max 1 V_max ≤ 2 * (M + 2) ^ c := by omega
      _ ≤ (M + 2) * (M + 2) ^ c := Nat.mul_le_mul_right _ (by omega)
      _ = (M + 2) ^ (c + 1) := by ring
      _ ≤ (M + 2) ^ c_next := Nat.pow_le_pow_right (by omega) (by dsimp only [c_next, c_m]; omega)
  have hMD_next : max 1 S * 2 ^ P.wDT + max 1 V_max ≤ (M + 2) ^ c_next := by
    have hmul : max 1 S * 2 ^ P.wDT ≤ (M + 2) ^ (c + c_m + 1) := by
      calc
        max 1 S * 2 ^ P.wDT ≤ (M + 2) ^ c * (M + 2) ^ (c_m + 1) :=
          Nat.mul_le_mul hS1_le hpow_wDT
        _ = (M + 2) ^ (c + c_m + 1) := by
            rw [← Nat.pow_add]
            have hr : c + (c_m + 1) = c + c_m + 1 := by ring
            rw [hr]
    have hv_up : max 1 V_max ≤ (M + 2) ^ (c + c_m + 1) :=
      le_trans hV1_le (Nat.pow_le_pow_right (by omega) (by dsimp only [c_m]; omega))
    calc
      max 1 S * 2 ^ P.wDT + max 1 V_max
        ≤ 2 * (M + 2) ^ (c + c_m + 1) := by omega
      _ ≤ (M + 2) * (M + 2) ^ (c + c_m + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (M + 2) ^ c_next := by dsimp only [c_next]; ring
  have hV_next : 2 * max 1 V_max ≤ (M + 2) ^ c_next := by
    calc
      2 * max 1 V_max ≤ (M + 2) * (M + 2) ^ c := Nat.mul_le_mul (by omega) hV1_le
      _ = (M + 2) ^ (c + 1) := by ring
      _ ≤ (M + 2) ^ c_next := Nat.pow_le_pow_right (by omega) (by dsimp only [c_next, c_m]; omega)
  have hwHash_pow2 : P.wHash ≤ 2 ^ ((K + 9) * L) := by
    have h192 : 192 ≤ 2 ^ 8 := by norm_num
    have hKL_pow : K * L ≤ 2 ^ ((K + 1) * L) := by
      have hL_pow : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
      have h2L : 2 ≤ 2 ^ L :=
        le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hL2)
      calc
        K * L ≤ (K + 1) * 2 ^ L :=
          le_trans (Nat.mul_le_mul_left K hL_pow) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ (2 ^ L) ^ (K + 1) := lin_mul_le_pow h2L (K + 1) (by omega) le_rfl
        _ = 2 ^ ((K + 1) * L) := by rw [← Nat.pow_mul, mul_comm]
    calc
      P.wHash ≤ 192 * (K * L) := by rw [← mul_assoc]; exact hwHash_le
      _ ≤ 2 ^ 8 * 2 ^ ((K + 1) * L) := Nat.mul_le_mul h192 hKL_pow
      _ = 2 ^ (8 + (K + 1) * L) := (Nat.pow_add 2 8 _).symm
      _ ≤ 2 ^ ((K + 9) * L) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hr : (K + 9) * L = (K + 1) * L + 8 * L := by ring
          omega
  have heps_pow : max 1 epsInv ≤ 2 ^ E := by
    rw [max_eq_right heps1]
    calc
      epsInv ≤ M * epsInv + 2 :=
        le_trans (Nat.le_mul_of_pos_left epsInv (by omega)) (Nat.le_add_right _ 2)
      _ ≤ 2 ^ E := Nat.le_pow_clog (by norm_num) _
  have hbErr_le : P.bErr ≤ (K + 13) * E := by
    have hb_def : P.bErr = Nat.clog 2 (16 * P.wHash * max 1 epsInv + 2) := rfl
    rw [hb_def]
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have hwE : P.wHash ≤ 2 ^ ((K + 9) * E) :=
      le_trans hwHash_pow2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hLE))
    calc
      16 * P.wHash * max 1 epsInv + 2
        ≤ 2 * (16 * P.wHash * max 1 epsInv) := by
            have hge2 : 2 ≤ 16 * P.wHash * max 1 epsInv := by
              have h1 : 1 ≤ P.wHash := Nat.one_le_pow _ _ (by norm_num)
              have h2 : 1 ≤ max 1 epsInv := le_max_left 1 epsInv
              calc
                2 ≤ 16 * 1 * 1 := by norm_num
                _ ≤ 16 * P.wHash * max 1 epsInv :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
            omega
      _ = 2 ^ 5 * P.wHash * max 1 epsInv := by ring
      _ ≤ 2 ^ 5 * 2 ^ ((K + 9) * E) * 2 ^ E :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hwE) heps_pow
      _ = 2 ^ (5 + (K + 9) * E + E) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ ((K + 13) * E) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hr : (K + 13) * E = (K + 9) * E + E + 3 * E := by ring
          omega
  have htSwitch_le : P.tSwitch ≤ C_t * E := by
    have ht_def : P.tSwitch = P.wDT + P.bErr := rfl
    have hwDT_E : P.wDT ≤ K_next * E := le_trans hwDT_le (Nat.mul_le_mul_left _ hLE)
    rw [ht_def]
    have hr : C_t * E = K_next * E + (K + 13) * E + c_m * E := by
      dsimp only [C_t, K_next]; ring
    omega
  have hrs_le : rsFieldDim P.bHash n ≤ (K + 11) * L := by
    have hmax_pow : max n P.wHash ≤ (M + 2) ^ (K + 9) := by
      refine max_le ?_ ?_
      · exact le_trans (by omega : n ≤ M + 2) (Nat.le_self_pow (by omega) _)
      · calc
          P.wHash ≤ 192 * (K * L) := by rw [← mul_assoc]; exact hwHash_le
          _ ≤ (M + 2) ^ 4 * ((K + 1) * (M + 2)) := by
              have h192 : 192 ≤ (M + 2) ^ 4 := by
                have h4 : 4 ≤ M + 2 := by omega
                exact le_trans (by norm_num : 192 ≤ 4 ^ 4) (Nat.pow_le_pow_left h4 4)
              have hKL : K * L ≤ (K + 1) * (M + 2) :=
                le_trans (Nat.mul_le_mul_left K hL_le_M2)
                  (Nat.mul_le_mul_right (M + 2) (by omega))
              exact Nat.mul_le_mul h192 hKL
          _ ≤ (M + 2) ^ 4 * (M + 2) ^ (K + 1) :=
              Nat.mul_le_mul_left _ (lin_mul_le_pow (by omega) (K + 1) (by omega) le_rfl)
          _ = (M + 2) ^ (K + 5) := by
              rw [← Nat.pow_add]
              have hr : 4 + (K + 1) = K + 5 := by ring
              rw [hr]
          _ ≤ (M + 2) ^ (K + 9) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcl : Nat.clog 2 (max n P.wHash + 2) ≤ (K + 9 + 1) * L :=
      clog2_add_two_le_of_pow hM2 (by omega) hmax_pow
    have hrs0 := rsFieldDim_le P.bHash n
    change rsFieldDim P.bHash n ≤ Nat.clog 2 (max n P.wHash + 2) + 1 at hrs0
    have hr : (K + 11) * L = (K + 9 + 1) * L + L := by ring
    omega
  have hsH_le : (P.tSwitch + max 1 k) * rsFieldDim P.bHash n ≤ (C_t + K) * (K + 11) * L * E := by
    have htk : P.tSwitch + max 1 k ≤ (C_t + K) * E := by
      have hkE : max 1 k ≤ K * E := le_trans hk (Nat.mul_le_mul_left _ hLE)
      have hr : (C_t + K) * E = C_t * E + K * E := by ring
      omega
    calc
      (P.tSwitch + max 1 k) * rsFieldDim P.bHash n
        ≤ ((C_t + K) * E) * ((K + 11) * L) := Nat.mul_le_mul htk hrs_le
      _ = (C_t + K) * (K + 11) * L * E := by ring
  have hm2_pow : P.mMulti ^ 2 ≤ (M + 2) ^ (2 * c_m) := by
    calc
      P.mMulti ^ 2 ≤ ((M + 2) ^ c_m) ^ 2 := Nat.pow_le_pow_left hmMulti_pow 2
      _ = (M + 2) ^ (2 * c_m) := by rw [← Nat.pow_mul, mul_comm]
  have hcm2_clog : Nat.clog 2 (P.mMulti ^ 2 + 2) ≤ (2 * c_m + 1) * L :=
    clog2_add_two_le_of_pow hM2 (by dsimp only [c_m]; omega) hm2_pow
  have hcm2_ll : Nat.clog 2 (Nat.clog 2 (P.mMulti ^ 2 + 2) + 2) ≤ (2 * c_m + 2) * LL :=
    clog2_linear_le_clog2 hL2 (by dsimp only [c_m]; omega) hcm2_clog
  have hclog_X : Nat.clog 2 (P.mMulti ^ 2 * P.epsInvX + 2) ≤ C_X * L * E := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have hm_le_2L : P.mMulti ≤ 2 ^ (c_m * L) := by
      have hM_2L : M + 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
      calc
        P.mMulti ≤ (M + 2) ^ c_m := hmMulti_pow
        _ ≤ (2 ^ L) ^ c_m := Nat.pow_le_pow_left hM_2L c_m
        _ = 2 ^ (c_m * L) := by rw [← Nat.pow_mul, mul_comm]
    have h24m_le : 24 * P.mMulti ≤ 2 ^ ((c_m + 5) * L) := by
      calc
        24 * P.mMulti ≤ 2 ^ 5 * 2 ^ (c_m * L) := Nat.mul_le_mul (by norm_num) hm_le_2L
        _ = 2 ^ (5 + c_m * L) := (Nat.pow_add 2 5 _).symm
        _ ≤ 2 ^ ((c_m + 5) * L) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have hr : (c_m + 5) * L = c_m * L + 5 * L := by ring
            omega
    have hm_rMax : P.mMulti ^ P.rMax ≤ 2 ^ ((C_t + K_next) * E) := by
      have hm_wDT : P.mMulti ≤ 2 ^ P.wDT :=
        le_trans (Nat.le_add_right _ 2) (Nat.le_pow_clog (by norm_num) _)
      have hmul_r : P.wDT * P.rMax ≤ P.wDT + P.tSwitch := by
        have hr_def : P.rMax = ceilDiv P.tSwitch P.wDT := rfl
        rw [hr_def, ceilDiv_eq_div]
        have hdiv := Nat.mul_div_le (P.tSwitch + P.wDT - 1) P.wDT
        omega
      have hwDT_E : P.wDT ≤ K_next * E := le_trans hwDT_le (Nat.mul_le_mul_left _ hLE)
      calc
        P.mMulti ^ P.rMax ≤ (2 ^ P.wDT) ^ P.rMax := Nat.pow_le_pow_left hm_wDT _
        _ = 2 ^ (P.wDT * P.rMax) := (Nat.pow_mul 2 _ _).symm
        _ ≤ 2 ^ (P.wDT + P.tSwitch) := Nat.pow_le_pow_right (by norm_num) hmul_r
        _ ≤ 2 ^ ((C_t + K_next) * E) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have hr : (C_t + K_next) * E = K_next * E + C_t * E := by ring
            omega
    have h24_pow : (24 * P.mMulti) ^ (P.tSwitch + max 1 k) ≤
        2 ^ ((c_m + 5) * (C_t + K) * L * E) := by
      have htk : P.tSwitch + max 1 k ≤ (C_t + K) * E := by
        have hkE : max 1 k ≤ K * E := le_trans hk (Nat.mul_le_mul_left _ hLE)
        have hr : (C_t + K) * E = C_t * E + K * E := by ring
        omega
      calc
        (24 * P.mMulti) ^ (P.tSwitch + max 1 k)
          ≤ (2 ^ ((c_m + 5) * L)) ^ ((C_t + K) * E) :=
             le_trans (Nat.pow_le_pow_left h24m_le _)
               (Nat.pow_le_pow_right (by positivity) htk)
        _ = 2 ^ ((c_m + 5) * (C_t + K) * L * E) := by
            rw [← Nat.pow_mul]
            have hr : ((c_m + 5) * L) * ((C_t + K) * E) =
                (c_m + 5) * (C_t + K) * L * E := by ring
            rw [hr]
    have hm2_2L : P.mMulti ^ 2 ≤ 2 ^ (2 * c_m * L) := by
      calc
        P.mMulti ^ 2 ≤ (2 ^ (c_m * L)) ^ 2 := Nat.pow_le_pow_left hm_le_2L 2
        _ = 2 ^ (2 * c_m * L) := by
            rw [← Nat.pow_mul]
            have hr : (c_m * L) * 2 = 2 * c_m * L := by ring
            rw [hr]
    obtain ⟨_, _, _, heX1, _, _, _⟩ := mkLayeredStepParams_error_le S k M_D V_max epsInv
    have hpos_prod : 2 ≤ P.mMulti ^ 2 * P.epsInvX :=
      le_trans h2_le_m2 (Nat.le_mul_of_pos_right _ heX1)
    have heX_def : P.epsInvX =
        4 * P.wHash * max 1 epsInv * P.mMulti ^ P.rMax *
          (24 * P.mMulti) ^ (P.tSwitch + max 1 k) :=
      rfl
    calc
      P.mMulti ^ 2 * P.epsInvX + 2
        ≤ 2 * (P.mMulti ^ 2 * P.epsInvX) := by omega
      _ = 2 ^ 3 * P.mMulti ^ 2 * P.wHash * max 1 epsInv * P.mMulti ^ P.rMax *
            (24 * P.mMulti) ^ (P.tSwitch + max 1 k) := by
          rw [heX_def]; ring
      _ ≤ 2 ^ 3 * 2 ^ (2 * c_m * L) * 2 ^ ((K + 9) * L) * 2 ^ E *
            2 ^ ((C_t + K_next) * E) * 2 ^ ((c_m + 5) * (C_t + K) * L * E) := by
          refine Nat.mul_le_mul ?_ h24_pow
          refine Nat.mul_le_mul ?_ hm_rMax
          refine Nat.mul_le_mul ?_ heps_pow
          refine Nat.mul_le_mul ?_ hwHash_pow2
          exact Nat.mul_le_mul_left _ hm2_2L
      _ = 2 ^ (3 + 2 * c_m * L + (K + 9) * L + E + (C_t + K_next) * E +
            (c_m + 5) * (C_t + K) * L * E) := by
          simp only [← Nat.pow_add, add_assoc]
      _ ≤ 2 ^ (C_X * L * E) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          let LE := L * E
          have hL_LE : L ≤ LE := Nat.le_mul_of_pos_right L (by omega)
          have hE_LE : E ≤ LE := Nat.le_mul_of_pos_left E (by omega)
          have h4_LE : 4 ≤ LE := Nat.mul_le_mul hL2 hE2
          have hlin1 : 2 * c_m * L ≤ 2 * c_m * LE := Nat.mul_le_mul_left _ hL_LE
          have hlin2 : (K + 9) * L ≤ (K + 9) * LE := Nat.mul_le_mul_left _ hL_LE
          have hlin3 : (C_t + K_next) * E ≤ (C_t + K_next) * LE := Nat.mul_le_mul_left _ hE_LE
          have h29 : 3 ≤ (3 * c_m + K + 29) * LE :=
            le_trans (by omega : 3 ≤ 4)
              (le_trans h4_LE (Nat.le_mul_of_pos_left LE (by omega)))
          have hr : C_X * LE =
              2 * c_m * LE + (K + 9) * LE + LE + (C_t + K_next) * LE +
                (c_m + 5) * (C_t + K) * LE + (3 * c_m + K + 29) * LE := by
            dsimp only [C_X, K_next]; ring
          have hassoc : (c_m + 5) * (C_t + K) * L * E = (c_m + 5) * (C_t + K) * LE := by
            dsimp only [LE]; ring
          have hassoc2 : C_X * L * E = C_X * LE := by dsimp only [LE]; ring
          rw [hassoc, hassoc2]
          omega
  have hclog_rec : Nat.clog 2 (M * P.epsInvRec + 2) ≤ C_rec * E := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have htEff_le : P.tEff ≤ C_t * E := le_trans (min_le_left _ _) htSwitch_le
    have hMe_pow : M * max 1 epsInv ≤ 2 ^ E := by
      rw [max_eq_right heps1]
      exact le_trans (Nat.le_add_right _ 2) (Nat.le_pow_clog (by norm_num) _)
    have hwE : P.wHash ≤ 2 ^ ((K + 9) * E) :=
      le_trans hwHash_pow2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hLE))
    obtain ⟨_, _, _, _, heR1, _, _⟩ := mkLayeredStepParams_error_le S k M_D V_max epsInv
    have hpos_rec : 2 ≤ M * P.epsInvRec := le_trans hM2 (Nat.le_mul_of_pos_right _ heR1)
    have heR_def : P.epsInvRec = 2 * P.wHash * 2 ^ P.tEff * max 1 epsInv := rfl
    calc
      M * P.epsInvRec + 2 ≤ 2 * (M * P.epsInvRec) := by omega
      _ = 2 ^ 2 * P.wHash * 2 ^ P.tEff * (M * max 1 epsInv) := by
          rw [heR_def]; ring
      _ ≤ 2 ^ 2 * 2 ^ ((K + 9) * E) * 2 ^ (C_t * E) * 2 ^ E :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hwE)
              (Nat.pow_le_pow_right (by norm_num) htEff_le))
            hMe_pow
      _ = 2 ^ (2 + (K + 9) * E + C_t * E + E) := by simp only [← Nat.pow_add, add_assoc]
      _ ≤ 2 ^ (C_rec * E) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hr : C_rec * E = (K + 9) * E + C_t * E + E + 4 * E := by
            dsimp only [C_rec]; ring
          omega
  exact ⟨hn_le_m2, h2_le_m2, hwHash_le, hwDT1_le, hS_next, hMD_next, hV_next,
    hsH_le, hcm2_clog, hcm2_ll, hclog_X, hclog_rec⟩

/-! ### Theorem 1 and Theorem 4 Seed-Length Bounds (with $\log\log M$ Factor) -/

private theorem base_seedLen_step_le {C_base c_m C_X L E LL s : ℕ}
    (h : s ≤ C_base * ((2 * c_m + 1) * L) * (C_X * L * E) * ((2 * c_m + 2) * LL)) :
    s ≤ C_base * (2 * c_m + 1) * C_X * (2 * c_m + 2) * L ^ 2 * E * LL := by
  calc
    s ≤ C_base * ((2 * c_m + 1) * L) * (C_X * L * E) * ((2 * c_m + 2) * LL) := h
    _ = C_base * (2 * c_m + 1) * C_X * (2 * c_m + 2) * L ^ 2 * E * LL := by ring

/-- Inductive seed-length bound for `layeredPRGSeedLen`:
`layeredPRGSeedLen base m n S k M_D V_max epsInv` is bounded by
`C_out * (log M)^(m + 1) * log(M * epsInv) * log log M`. -/
theorem layeredPRGSeedLen_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2)) :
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
            C_out * (Nat.clog 2 (M + 2)) ^ (m + 1) *
              Nat.clog 2 (M * epsInv + 2) *
              Nat.clog 2 (Nat.clog 2 (M + 2) + 2) := by
  intro m
  induction m with
  | zero =>
    intro c _ hc1 _
    let C0 := max 1 (C_base * (c + 1) * (c + 3) * (c + 2))
    refine ⟨C0, le_max_left 1 _, ?_⟩
    intro n M S k M_D V_max epsInv hnM hM2 heps1 _ hM_MD _ _ _ hMD _
    rw [layeredPRGSeedLen_zero, max_eq_right (le_trans hM2 hM_MD), max_eq_right heps1]
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    let LL := Nat.clog 2 (L + 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hLE : L ≤ E :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right M heps1) 2)
    have hE2 : 2 ≤ E := le_trans hL2 hLE
    have h1 := hbase_seed n M_D epsInv (le_trans hnM hM_MD) (le_trans hM2 hM_MD) heps1
    have hcl1 : Nat.clog 2 (M_D + 2) ≤ (c + 1) * L := clog2_add_two_le_of_pow hM2 hc1 hMD
    have hcl3 : Nat.clog 2 (Nat.clog 2 (M_D + 2) + 2) ≤ (c + 2) * LL :=
      clog2_linear_le_clog2 hL2 (by omega) hcl1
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
        ≤ C_base * ((c + 1) * L) * ((c + 3) * E) * ((c + 2) * LL) := by
            refine le_trans h1 ?_
            exact Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcl1) hcl2) hcl3
      _ = (C_base * (c + 1) * (c + 3) * (c + 2)) * L ^ 1 * E * LL := by ring
      _ ≤ C0 * L ^ 1 * E * LL :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 _)))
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
    let C_X_part := C_base * (2 * c_m + 1) * C_X * (2 * c_m + 2)
    let C_Y_part := 192 * K * C_sub * C_rec
    let C_total := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_total, le_max_left 1 _, ?_⟩
    intro n M S k M_D V_max epsInv hnM hM2 heps1 hMS _ hMV hS hk hMD hV
    obtain ⟨hn_m2, h2_m2, hwHash_le, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, hcm2_ll, hclog_X, hclog_rec⟩ :=
      mkLayeredStepParams_log_bounds hnM hM2 heps1 hc1 hK1 hMS hS hMD hV hk
    obtain ⟨_, _, _, hepsX1, hepsRec1, _, _⟩ :=
      mkLayeredStepParams_error_le S k M_D V_max epsInv
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    let LL := Nat.clog 2 (L + 2)
    have hL1 : 1 ≤ L := by
      dsimp only [L]
      have : 2 ^ 0 < M + 2 := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
      omega
    have hLL1 : 1 ≤ LL := one_le_clog2_add_two L
    have hL_le_pow : L ≤ L ^ (m + 2) := Nat.le_self_pow (by omega) _
    have hL2_le_pow : L ^ 2 ≤ L ^ (m + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have hsH_final : (P.tSwitch + max 1 k) * rsFieldDim P.bHash n ≤
        C_H_part * L ^ (m + 2) * E * LL := by
      calc
        (P.tSwitch + max 1 k) * rsFieldDim P.bHash n
          ≤ C_H_part * L * E * 1 := by rw [mul_one]; exact hsH_le
        _ ≤ C_H_part * L ^ (m + 2) * E * LL :=
            Nat.mul_le_mul (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL_le_pow)) hLL1
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : base.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ (m + 2) * E * LL := by
      have hstep := base_seedLen_step_le (c_m := c_m) (C_X := C_X) (le_trans hsX_raw
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcm2_clog) hclog_X) hcm2_ll))
      exact le_trans hstep (Nat.mul_le_mul_right LL
        (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL2_le_pow)))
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
        C_Y_part * L ^ (m + 2) * E * LL := by
      have hw_def : 2 ^ P.bHash = P.wHash := rfl
      rw [hw_def]
      calc
        P.wHash * layeredPRGSeedLen base m n _ _ _ _ _
          ≤ (192 * K * L) *
              (C_sub * L ^ (m + 1) * Nat.clog 2 (M * P.epsInvRec + 2) * LL) :=
            Nat.mul_le_mul hwHash_le hsY_ih
        _ ≤ (192 * K * L) * (C_sub * L ^ (m + 1) * (C_rec * E) * LL) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right LL (Nat.mul_le_mul_left _ hclog_rec))
        _ = C_Y_part * L ^ (m + 2) * E * LL := by
            dsimp only [C_Y_part]; rw [Nat.pow_succ]; ring
    rw [layeredPRGSeedLen_succ]
    dsimp only
    calc
      (P.tSwitch + max 1 k) * rsFieldDim P.bHash n +
          (base.seedLen n (P.mMulti ^ 2) P.epsInvX +
            2 ^ P.bHash * layeredPRGSeedLen base m n
              (max 1 S + max 1 V_max) P.wDT
              (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec)
        ≤ C_H_part * L ^ (m + 2) * E * LL +
            (C_X_part * L ^ (m + 2) * E * LL + C_Y_part * L ^ (m + 2) * E * LL) :=
          Nat.add_le_add hsH_final (Nat.add_le_add hsX_final hw_sY_final)
      _ = (C_H_part + C_X_part + C_Y_part) * L ^ (m + 2) * E * LL := by ring
      _ ≤ C_total * L ^ (m + 2) * E * LL :=
          Nat.mul_le_mul_right LL
            (Nat.mul_le_mul_right E (Nat.mul_le_mul_right _ (le_max_right 1 _)))

/-- **Bottom-Fan-In Seed-Length Bound (Theorem 4)**:
for `d`-layer formulas above width-`k` bottom DNFs (`k ≤ Nat.clog 2 (M + 2)`), corresponding to
depth `d + 2` $\mathsf{AC}^0$ circuits with bottom fan-in `k`, `lyuFaninAC0PRG` uses at most
`C_d * ((log₂ M)^2 + max 1 k * (log₂ M)^d) * log₂(M / eps) * log₂(log₂ M)` seed bits. -/
theorem lyuFaninAC0PRG_seed_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2))
    (d : ℕ) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n M k epsInv : ℕ), n ≤ M → 2 ≤ M → 1 ≤ epsInv → k ≤ Nat.clog 2 (M + 2) →
        lyuFaninAC0PRGSeedLen base n M d k epsInv ≤
          C_d * ((Nat.clog 2 (M + 2)) ^ 2 + max 1 k * (Nat.clog 2 (M + 2)) ^ d) *
            Nat.clog 2 (M * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (M + 2) + 2) := by
  cases d with
  | zero =>
    refine ⟨max 1 C_base, le_max_left 1 C_base, ?_⟩
    intro n M k epsInv hnM hM2 heps1 _
    rw [lyuFaninAC0PRGSeedLen_eq, layeredPRGSeedLen_zero]
    simp only [max_eq_right (by omega : 1 ≤ M), max_eq_right hM2, max_eq_right heps1]
    let L := Nat.clog 2 (M + 2)
    have hL_le : L ≤ L ^ 2 + max 1 k * L ^ 0 := by
      have hL1 : 1 ≤ L := by
        dsimp only [L]
        have : 2 ^ 0 < M + 2 := by omega
        have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
        omega
      have hsq : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    have h0 := hbase_seed n M epsInv hnM hM2 heps1
    calc
      base.seedLen n M epsInv
        ≤ C_base * L * Nat.clog 2 (M * epsInv + 2) * Nat.clog 2 (L + 2) := h0
      _ ≤ max 1 C_base * (L ^ 2 + max 1 k * L ^ 0) *
            Nat.clog 2 (M * epsInv + 2) * Nat.clog 2 (L + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul (le_max_right 1 C_base) hL_le))
  | succ r =>
    let c0 := 1
    let K0 := 1
    let c_m := 2 * c0 + K0 + 1
    let c_next := c0 + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K0 + 14
    let C_rec := C_t + K0 + 14
    let C_X := (c_m + 6) * (C_t + K0 + 4) + 2 * c_m + K0 + 16
    obtain ⟨C_sub, _, hIH⟩ := layeredPRGSeedLen_bound base C_base hbase_seed r
      c_next K_next (by dsimp only [c_next, c_m, c0, K0]; omega)
      (by dsimp only [K_next, c_m, c0, K0]; omega)
    let C_H_part := (C_t + K0) * (K0 + 11)
    let C_X_part := C_base * (2 * c_m + 1) * C_X * (2 * c_m + 2)
    let C_Y_part := 192 * C_sub * C_rec
    let C_d := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_d, le_max_left 1 _, ?_⟩
    intro n M k epsInv hnM hM2 heps1 hkL
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    let LL := Nat.clog 2 (L + 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hLL1 : 1 ≤ LL := one_le_clog2_add_two L
    have hM1_eq : max 1 M = M := max_eq_right (by omega)
    have he1_eq : max 1 epsInv = epsInv := max_eq_right heps1
    have hmk : max 1 (max 1 k) = max 1 k := max_eq_right (le_max_left 1 k)
    have hM_c0 : M ≤ (M + 2) ^ c0 := by dsimp only [c0]; simp
    have hk_K0 : max 1 (max 1 k) ≤ K0 * L := by
      rw [hmk]; dsimp only [K0]; omega
    obtain ⟨hn_m2, h2_m2, _, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, hcm2_ll, hclog_X, hclog_rec⟩ :=
      mkLayeredStepParams_log_bounds (c := c0) (K := K0) hnM hM2 heps1
        le_rfl le_rfl le_rfl hM_c0 hM_c0 hM_c0 hk_K0
    obtain ⟨_, _, _, hepsX1, hepsRec1, _, _⟩ :=
      mkLayeredStepParams_error_le M (max 1 k) M M epsInv
    let P := mkLayeredStepParams M (max 1 k) M M epsInv
    have hwHash_k : 2 ^ P.bHash ≤ 192 * max 1 k := by
      have h1 : P.wHash ≤ 2 * (96 * max 1 (max 1 k)) :=
        two_pow_clog2_le_two_mul (x := 96 * max 1 (max 1 k))
          (by have := le_max_left 1 (max 1 k); omega)
      rw [hmk] at h1
      change P.wHash ≤ 192 * max 1 k
      omega
    have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) _
    have hsH_final : (P.tSwitch + max 1 (max 1 k)) * rsFieldDim P.bHash n ≤
        C_H_part * L ^ 2 * E * LL := by
      calc
        (P.tSwitch + max 1 (max 1 k)) * rsFieldDim P.bHash n
          ≤ C_H_part * L * E * 1 := by rw [mul_one]; exact hsH_le
        _ ≤ C_H_part * L ^ 2 * E * LL :=
            Nat.mul_le_mul (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL_le_sq)) hLL1
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : base.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ 2 * E * LL := by
      calc
        base.seedLen n (P.mMulti ^ 2) P.epsInvX
          ≤ C_base * ((2 * c_m + 1) * L) * (C_X * L * E) * ((2 * c_m + 2) * LL) := by
              refine le_trans hsX_raw ?_
              exact Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcm2_clog) hclog_X) hcm2_ll
        _ = C_X_part * L ^ 2 * E * LL := by dsimp only [C_X_part]; ring
    have hM_Snx : M ≤ max 1 M + max 1 M := by omega
    have hM_MDnx : M ≤ max 1 M * 2 ^ P.wDT + max 1 M := by omega
    have hM_Vnx : M ≤ 2 * max 1 M := by omega
    have hsY_ih := hIH n M
      (max 1 M + max 1 M) P.wDT
      (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec
      hnM hM2 hepsRec1 hM_Snx hM_MDnx hM_Vnx hS_nx hwDT1 hMD_nx hV_nx
    have hw_sY_final : 2 ^ P.bHash *
        layeredPRGSeedLen base r n (max 1 M + max 1 M) P.wDT
          (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec ≤
        C_Y_part * (max 1 k * L ^ (r + 1)) * E * LL := by
      calc
        2 ^ P.bHash * layeredPRGSeedLen base r n _ _ _ _ _
          ≤ (192 * max 1 k) *
              (C_sub * L ^ (r + 1) * Nat.clog 2 (M * P.epsInvRec + 2) * LL) :=
            Nat.mul_le_mul hwHash_k hsY_ih
        _ ≤ (192 * max 1 k) * (C_sub * L ^ (r + 1) * (C_rec * E) * LL) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right LL (Nat.mul_le_mul_left _ hclog_rec))
        _ = C_Y_part * (max 1 k * L ^ (r + 1)) * E * LL := by dsimp only [C_Y_part]; ring
    rw [lyuFaninAC0PRGSeedLen_eq]
    rw [hM1_eq, he1_eq]
    rw [layeredPRGSeedLen_succ]
    dsimp only
    let B := L ^ 2 + max 1 k * L ^ (r + 1)
    have hL2_B : L ^ 2 ≤ B := Nat.le_add_right _ _
    have hkL_B : max 1 k * L ^ (r + 1) ≤ B := Nat.le_add_left _ _
    calc
      (P.tSwitch + max 1 (max 1 k)) * rsFieldDim P.bHash n +
          (base.seedLen n (P.mMulti ^ 2) P.epsInvX +
            2 ^ P.bHash * layeredPRGSeedLen base r n
              (max 1 M + max 1 M) P.wDT
              (max 1 M * 2 ^ P.wDT + max 1 M) (2 * max 1 M) P.epsInvRec)
        ≤ C_H_part * B * E * LL + (C_X_part * B * E * LL + C_Y_part * B * E * LL) := by
          refine Nat.add_le_add
            (le_trans hsH_final
              (Nat.mul_le_mul_right LL (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL2_B))))
            (Nat.add_le_add
              (le_trans hsX_final
                (Nat.mul_le_mul_right LL (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL2_B))))
              (le_trans hw_sY_final
                (Nat.mul_le_mul_right LL (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hkL_B)))))
      _ = (C_H_part + C_X_part + C_Y_part) * B * E * LL := by ring
      _ ≤ C_d * B * E * LL :=
          Nat.mul_le_mul_right LL
            (Nat.mul_le_mul_right E (Nat.mul_le_mul_right B (le_max_right 1 _)))

/-- **Lyu's $\mathsf{AC}^0$ PRG Seed-Length Theorem (Theorem 1)**:
whenever `base : CNFPRGProvider` fools `m`-clause CNFs using seed length
`O(log m * log(m * epsInv) * log log m)`, for every depth `d ≥ 2` there exists an explicit
constant `C_d ≥ 1` such that `lyuAC0PRG base n M d epsInv` uses seed length at most
`C_d * (log₂ M)^(d - 1) * log₂(M / eps) * log₂(log₂ M)` for all `n ≤ M`, `2 ≤ M`, `1 ≤ epsInv`. -/
theorem lyuAC0PRG_seed_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2))
    (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n M epsInv : ℕ), n ≤ M → 2 ≤ M → 1 ≤ epsInv →
        lyuAC0PRGSeedLen base n M d epsInv ≤
          C_d * (Nat.clog 2 (M + 2)) ^ (d - 1) *
            Nat.clog 2 (M * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (M + 2) + 2) := by
  rcases d with _ | _ | _ | r
  · omega
  · omega
  · refine ⟨max 1 C_base, le_max_left 1 C_base, ?_⟩
    intro n M epsInv hnM hM2 heps1
    rw [lyuAC0PRGSeedLen_two, max_eq_right hM2, max_eq_right heps1]
    have h0 := hbase_seed n M epsInv hnM hM2 heps1
    calc
      base.seedLen n M epsInv
        ≤ C_base * Nat.clog 2 (M + 2) * Nat.clog 2 (M * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (M + 2) + 2) := h0
      _ ≤ max 1 C_base * (Nat.clog 2 (M + 2)) ^ 1 *
            Nat.clog 2 (M * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (M + 2) + 2) := by
          rw [pow_one]
          exact Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C_base)))
  · let c0 := 1
    let K0 := 1
    let c_m := 2 * c0 + K0 + 1
    let c_next := c0 + c_m + 2
    let K_next := c_m + 1
    let C_t := 2 * c_m + K0 + 14
    let C_rec := C_t + K0 + 14
    let C_X := (c_m + 6) * (C_t + K0 + 4) + 2 * c_m + K0 + 16
    obtain ⟨C_sub, _, hIH⟩ := layeredPRGSeedLen_bound base C_base hbase_seed (r + 1)
      c_next K_next (by dsimp only [c_next, c_m, c0, K0]; omega)
      (by dsimp only [K_next, c_m, c0, K0]; omega)
    let C_H_part := (C_t + K0) * (K0 + 11)
    let C_X_part := C_base * (2 * c_m + 1) * C_X * (2 * c_m + 2)
    let C_Y_part := 128 * C_sub * C_rec
    let C_d := max 1 (C_H_part + C_X_part + C_Y_part)
    refine ⟨C_d, le_max_left 1 _, ?_⟩
    intro n M epsInv hnM hM2 heps1
    let L := Nat.clog 2 (M + 2)
    let E := Nat.clog 2 (M * epsInv + 2)
    let LL := Nat.clog 2 (L + 2)
    have hL2 : 2 ≤ L := two_le_clog2_add_two hM2
    have hLL1 : 1 ≤ LL := one_le_clog2_add_two L
    have hM1_eq : max 1 M = M := max_eq_right (by omega)
    have he1_eq : max 1 epsInv = epsInv := max_eq_right heps1
    have hM_c0 : M ≤ (M + 2) ^ c0 := by dsimp only [c0]; simp
    have hk_K0 : max 1 1 ≤ K0 * L := by dsimp only [K0]; omega
    obtain ⟨hn_m2, h2_m2, _, hwDT1, hS_nx, hMD_nx, hV_nx,
      hsH_le, hcm2_clog, hcm2_ll, hclog_X, hclog_rec⟩ :=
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
        C_H_part * L ^ (r + 2) * E * LL := by
      calc
        (P.tSwitch + max 1 1) * rsFieldDim P.bHash n
          ≤ C_H_part * L * E * 1 := by rw [mul_one]; exact hsH_le
        _ ≤ C_H_part * L ^ (r + 2) * E * LL :=
            Nat.mul_le_mul (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL_le_pow)) hLL1
    have hsX_raw := hbase_seed n (P.mMulti ^ 2) P.epsInvX hn_m2 h2_m2 hepsX1
    have hsX_final : base.seedLen n (P.mMulti ^ 2) P.epsInvX ≤
        C_X_part * L ^ (r + 2) * E * LL := by
      calc
        base.seedLen n (P.mMulti ^ 2) P.epsInvX
          ≤ C_base * ((2 * c_m + 1) * L) * (C_X * L * E) * ((2 * c_m + 2) * LL) := by
              refine le_trans hsX_raw ?_
              exact Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left C_base hcm2_clog) hclog_X) hcm2_ll
        _ = C_X_part * L ^ 2 * E * LL := by dsimp only [C_X_part]; ring
        _ ≤ C_X_part * L ^ (r + 2) * E * LL :=
            Nat.mul_le_mul_right LL
              (Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ hL2_le_pow))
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
        C_Y_part * L ^ (r + 2) * E * LL := by
      rw [hwHash_128]
      calc
        128 * layeredPRGSeedLen base (r + 1) n _ _ _ _ _
          ≤ 128 * (C_sub * L ^ (r + 2) * Nat.clog 2 (M * P.epsInvRec + 2) * LL) :=
            Nat.mul_le_mul_left 128 hsY_ih
        _ ≤ 128 * (C_sub * L ^ (r + 2) * (C_rec * E) * LL) :=
            Nat.mul_le_mul_left 128
              (Nat.mul_le_mul_right LL (Nat.mul_le_mul_left _ hclog_rec))
        _ = C_Y_part * L ^ (r + 2) * E * LL := by dsimp only [C_Y_part]; ring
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
        ≤ C_H_part * L ^ (r + 2) * E * LL +
            (C_X_part * L ^ (r + 2) * E * LL + C_Y_part * L ^ (r + 2) * E * LL) :=
          Nat.add_le_add hsH_final (Nat.add_le_add hsX_final hw_sY_final)
      _ = (C_H_part + C_X_part + C_Y_part) * L ^ (r + 2) * E * LL := by ring
      _ ≤ C_d * L ^ (r + 2) * E * LL :=
          Nat.mul_le_mul_right LL
            (Nat.mul_le_mul_right E (Nat.mul_le_mul_right _ (le_max_right 1 _)))

end Papers.arxiv_2301_10102
