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

public import Papers.arxiv_2301_10102.LayeredOps
public import Papers.arxiv_2301_10102.PolarizedCNFPRG
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partitioning-Based $\mathsf{AC}^0$ Pseudorandom Generator (Section 4, Theorems 1, 3, and 4)

Formalizes the partitioning-based $\mathsf{AC}^0$ pseudorandom generator of Section 4 of Lyu's
paper:
- Partitioning combiner `partitioningCombine` (Algorithm 4) and its equivalence to the
  XOR-over-buckets display (`partitioningCombine_eq_bucket_xor`).
- Single-layer partitioning step `partitioningStepPRG`, step parameters `mkLayeredStepParams`,
  and arithmetic switching-failure bound `mkLayeredStepParams_error_le`.
- Recursive multi-layer generator `layeredPRG` and its fooling theorem `layeredPRG_fools`
  (Theorem 4).
- Headline generators and correctness theorems:
  - `lyuFaninAC0PRG` / `lyuFaninAC0PRG_spec` (Theorem 4: bottom fan-in `k`),
  - `lyuAC0PRG` / `lyuAC0PRG_spec` (Theorem 1: depth-`d` `AC0Formula n d`),
  - `lyuUncondAC0PRG` / `lyuUncondAC0PRG_spec` (Theorem 3: unconditional instantiation via
    `uncondPolarizedCNFPRG`).
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Partitioning Combiner and Step Parameters -/

/-- Combine an outside-bucket assignment `x : Assignment n` with `w` bucket assignments
`ys : Fin w → Assignment n` via a bucket partition `h : Fin n → Fin w`:
coordinate `i` receives `xor (x i) (ys (h i) i)`. -/
@[expose] def partitioningCombine {w n : ℕ} (h : Fin n → Fin w)
    (x : Assignment n) (ys : Fin w → Assignment n) : Assignment n :=
  fun i => xor (x i) (ys (h i) i)

/-- Explicit equivalence between `partitioningCombine h x ys` and Lyu's Section 4 XOR-over-buckets
display `x_i ⊕ ⨁_{u ∈ Fin w} (ys_u_i ∧ 1_{h(i) = u})`. -/
theorem partitioningCombine_eq_bucket_xor {w n : ℕ} (h : Fin n → Fin w)
    (x : Assignment n) (ys : Fin w → Assignment n) (i : Fin n) :
    partitioningCombine h x ys i =
      xor (x i) ((List.finRange w).foldl
        (fun acc u => xor acc (ys u i && decide (h i = u))) false) := by
  unfold partitioningCombine
  congr 1
  have hfold : ∀ (l : List (Fin w)) (acc : Bool), l.Nodup →
      l.foldl (fun a u => xor a (ys u i && decide (h i = u))) acc =
        if h i ∈ l then xor acc (ys (h i) i) else acc := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons u tl ih =>
      intro acc hnd
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_tl⟩
      rw [List.foldl_cons, ih _ hnd_tl]
      by_cases hiu : h i = u
      · subst hiu
        simp [hu_not]
      · simp [hiu]
  rw [hfold (List.finRange w) false (List.nodup_finRange w)]
  simp only [List.mem_finRange, ↓reduceIte, Bool.false_xor]

/-- Partitioning PRG step seed length: `sH + (sX + 2^b * sY)`. -/
@[expose] def partitioningStepSeedLen (b sH sX sY : ℕ) : ℕ :=
  sH + (sX + 2 ^ b * sY)

/-- Arithmetic expansion of `partitioningStepSeedLen`. -/
theorem partitioningStepSeedLen_eq (b sH sX sY : ℕ) :
    partitioningStepSeedLen b sH sX sY = sH + (sX + 2 ^ b * sY) := rfl

/-- **Lyu's Section 4 Partitioning Step Generator (Algorithm 4)**:
splits its seed into `(z_H, z_X, (z_{Y, u})_{u : Fin (2^b)})`, hashes `Fin n` into `2^b` buckets
via `H z_H`, draws one shared CNF-PRG sample `X z_X`, and places `2^b` independent copies
`Y (z_{Y, u})` into the buckets. -/
@[expose] def partitioningStepPRG {n : ℕ} (b sH sX sY : ℕ)
    (H : Assignment sH → Fin n → Fin (2 ^ b))
    (X : Assignment sX → Assignment n)
    (Y : Assignment sY → Assignment n) :
    Assignment (partitioningStepSeedLen b sH sX sY) → Assignment n :=
  fun seed =>
    let p1 := splitAddSeed sH (sX + 2 ^ b * sY) seed
    let p2 := splitAddSeed sX (2 ^ b * sY) p1.2
    let zYs := splitBlocksSeed (2 ^ b) sY p2.2
    partitioningCombine (H p1.1) (X p2.1) (fun u => Y (zYs u))

/-- Purely arithmetic parameter bundle for one `m + 1 → m` depth-reduction step of `layeredPRG`. -/
structure LayeredStepParams where
  /-- Multi-switching DNF count and leaf-size parameter. -/
  mMulti : ℕ
  /-- Residual decision-tree width bound per leaf. -/
  wDT : ℕ
  /-- Log₂ of bucket count (`wHash = 2 ^ bHash`). -/
  bHash : ℕ
  /-- Number of buckets `2 ^ bHash`. -/
  wHash : ℕ
  /-- Error-margin bits added to the switching depth. -/
  bErr : ℕ
  /-- Target multi-switching common-tree depth. -/
  tSwitch : ℕ
  /-- Effective tree depth `min tSwitch (max 1 V_max)`. -/
  tEff : ℕ
  /-- Maximum number of multi-switching rounds `⌈tSwitch / wDT⌉`. -/
  rMax : ℕ
  /-- Inverse error scale for the outside-bucket CNF PRG `X`. -/
  epsInvX : ℕ
  /-- Inverse error scale for the recursive bucket generator `Y`. -/
  epsInvRec : ℕ

/-- Construct step parameters for one `m + 1 → m` partitioning step. -/
@[expose] def mkLayeredStepParams (S k M_D V_max epsInv : ℕ) : LayeredStepParams :=
  let k1 := max 1 k
  let e1 := max 1 epsInv
  let mMulti := max 2 (max 1 S * max 1 M_D * k1)
  let wDT := Nat.clog 2 (mMulti + 2)
  let bHash := Nat.clog 2 (96 * k1)
  let wHash := 2 ^ bHash
  let bErr := Nat.clog 2 (16 * wHash * e1 + 2)
  let tSwitch := wDT + bErr
  let tEff := min tSwitch (max 1 V_max)
  let rMax := ceilDiv tSwitch wDT
  let epsInvX := 4 * wHash * e1 * mMulti ^ rMax * (24 * mMulti) ^ (tSwitch + k1)
  let epsInvRec := 2 * wHash * 2 ^ tEff * e1
  { mMulti, wDT, bHash, wHash, bErr, tSwitch, tEff, rMax, epsInvX, epsInvRec }

/-- Recursive seed length of Lyu's multi-layer PRG over `LayeredFormula n m`. -/
@[expose] def layeredPRGSeedLen (base : CNFPRGProvider) :
    (m n S k M_D V_max epsInv : ℕ) → ℕ
  | 0, n, _, _, M_D, _, epsInv =>
    base.seedLen n (max 2 M_D) (max 1 epsInv)
  | m + 1, n, S, k, M_D, V_max, epsInv =>
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let sH := (P.tSwitch + max 1 k) * rsFieldDim P.bHash n
    let sX := base.seedLen n (P.mMulti ^ 2) P.epsInvX
    let sY := layeredPRGSeedLen base m n
      (max 1 S + max 1 V_max)
      P.wDT
      (max 1 S * 2 ^ P.wDT + max 1 V_max)
      (2 * max 1 V_max)
      P.epsInvRec
    partitioningStepSeedLen P.bHash sH sX sY

/-- Base-layer (`m = 0`) seed length of `layeredPRG`. -/
@[simp] theorem layeredPRGSeedLen_zero (base : CNFPRGProvider)
    (n S k M_D V_max epsInv : ℕ) :
    layeredPRGSeedLen base 0 n S k M_D V_max epsInv =
      base.seedLen n (max 2 M_D) (max 1 epsInv) := rfl

/-- Recursive (`m + 1`) seed length of `layeredPRG`. -/
theorem layeredPRGSeedLen_succ (base : CNFPRGProvider)
    (m n S k M_D V_max epsInv : ℕ) :
    layeredPRGSeedLen base (m + 1) n S k M_D V_max epsInv =
      let P := mkLayeredStepParams S k M_D V_max epsInv
      (P.tSwitch + max 1 k) * rsFieldDim P.bHash n +
        (base.seedLen n (P.mMulti ^ 2) P.epsInvX +
          2 ^ P.bHash * layeredPRGSeedLen base m n
            (max 1 S + max 1 V_max) P.wDT
            (max 1 S * 2 ^ P.wDT + max 1 V_max) (2 * max 1 V_max) P.epsInvRec) := rfl

/-- **Lyu's Multi-Layer Partitioning PRG (`layeredPRG`, Theorem 4)**:
fools `m`-layer alternating `LayeredFormula n m` formulas above width-`k` bottom DNFs. -/
@[expose] noncomputable def layeredPRG (base : CNFPRGProvider) :
    (m n S k M_D V_max epsInv : ℕ) →
      Assignment (layeredPRGSeedLen base m n S k M_D V_max epsInv) → Assignment n
  | 0, n, _, _, M_D, _, epsInv =>
    base.gen n (max 2 M_D) (max 1 epsInv)
  | m + 1, n, S, k, M_D, V_max, epsInv =>
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let sH := (P.tSwitch + max 1 k) * rsFieldDim P.bHash n
    let sX := base.seedLen n (P.mMulti ^ 2) P.epsInvX
    let sY := layeredPRGSeedLen base m n
      (max 1 S + max 1 V_max)
      P.wDT
      (max 1 S * 2 ^ P.wDT + max 1 V_max)
      (2 * max 1 V_max)
      P.epsInvRec
    partitioningStepPRG P.bHash sH sX sY
      (rsKWiseHash P.bHash (P.tSwitch + max 1 k) n)
      (base.gen n (P.mMulti ^ 2) P.epsInvX)
      (layeredPRG base m n
        (max 1 S + max 1 V_max)
        P.wDT
        (max 1 S * 2 ^ P.wDT + max 1 V_max)
        (2 * max 1 V_max)
        P.epsInvRec)

/-- Arithmetic switching-failure bound for `mkLayeredStepParams`. -/
theorem mkLayeredStepParams_error_le (S k M_D V_max epsInv : ℕ) :
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let k1 := max 1 k
    let e1 := max 1 epsInv
    2 ≤ P.mMulti ∧
    2 ≤ P.wDT ∧
    1 ≤ P.tSwitch ∧
    1 ≤ P.epsInvX ∧
    1 ≤ P.epsInvRec ∧
    24 * (k1 : ℝ) * (1 / (P.wHash : ℝ)) < 1 ∧
    4 * (P.mMulti : ℝ) ^ P.rMax * (24 * (k1 : ℝ) * (1 / (P.wHash : ℝ))) ^ P.tSwitch +
      ((P.mMulti ^ P.rMax * (24 * P.mMulti) ^ (P.tSwitch + k1) : ℕ) : ℝ) *
        (1 / (P.epsInvX : ℝ)) ≤
      1 / (2 * (P.wHash : ℝ) * (e1 : ℝ)) := by
  intro P k1 e1
  have hk1 : 1 ≤ k1 := le_max_left 1 k
  have he1 : 1 ≤ e1 := le_max_left 1 epsInv
  have hm2 : 2 ≤ P.mMulti := le_max_left 2 _
  have hwDT2 : 2 ≤ P.wDT := by
    change 2 ≤ Nat.clog 2 (P.mMulti + 2)
    have h4 : 2 ^ 1 < P.mMulti + 2 := by omega
    have hlt := (Nat.lt_clog_iff_pow_lt (by decide)).mpr h4
    omega
  have ht_def : P.tSwitch = P.wDT + P.bErr := rfl
  have hr_def : P.rMax = ceilDiv P.tSwitch P.wDT := rfl
  have heX_def : P.epsInvX =
      4 * P.wHash * e1 * P.mMulti ^ P.rMax * (24 * P.mMulti) ^ (P.tSwitch + k1) := rfl
  have heR_def : P.epsInvRec = 2 * P.wHash * 2 ^ P.tEff * e1 := rfl
  have ht1 : 1 ≤ P.tSwitch := by rw [ht_def]; omega
  have hwHash_ge : 96 * k1 ≤ P.wHash := Nat.le_pow_clog (by norm_num) (96 * k1)
  have hwHash1 : 1 ≤ P.wHash := by omega
  have hepsX1 : 1 ≤ P.epsInvX := by
    rw [heX_def]
    have h1 : 1 ≤ P.mMulti ^ P.rMax := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ (24 * P.mMulti) ^ (P.tSwitch + k1) := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) he1) h1) h2
  have hepsRec1 : 1 ≤ P.epsInvRec := by
    rw [heR_def]
    have h1 : 1 ≤ 2 ^ P.tEff := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_pos (Nat.mul_pos (by omega) h1) he1
  have hwHash_pos : (0 : ℝ) < (P.wHash : ℝ) := by exact_mod_cast hwHash1
  have he1_pos : (0 : ℝ) < (e1 : ℝ) := by exact_mod_cast he1
  have h24_quarter : 24 * (k1 : ℝ) * (1 / (P.wHash : ℝ)) ≤ 1 / 4 := by
    have hle : (96 * (k1 : ℝ)) ≤ (P.wHash : ℝ) := by exact_mod_cast hwHash_ge
    have hdiv : 24 * (k1 : ℝ) / (P.wHash : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hwHash_pos (by norm_num)]
      linarith
    simpa [one_div, div_eq_mul_inv] using hdiv
  refine ⟨hm2, hwDT2, ht1, hepsX1, hepsRec1, by linarith, ?_⟩
  have hm_pow : P.mMulti ^ P.rMax ≤ 2 ^ P.wDT * 2 ^ P.tSwitch := by
    have hm_le_pow : P.mMulti ≤ 2 ^ P.wDT := by
      calc
        P.mMulti ≤ P.mMulti + 2 := Nat.le_add_right _ _
        _ ≤ 2 ^ P.wDT := Nat.le_pow_clog (by decide) _
    have hmul_r : P.wDT * P.rMax ≤ P.wDT + P.tSwitch := by
      rw [hr_def, ceilDiv_eq_div]
      have hdiv := Nat.mul_div_le (P.tSwitch + P.wDT - 1) P.wDT
      omega
    calc
      P.mMulti ^ P.rMax ≤ (2 ^ P.wDT) ^ P.rMax := Nat.pow_le_pow_left hm_le_pow _
      _ = 2 ^ (P.wDT * P.rMax) := (Nat.pow_mul 2 P.wDT P.rMax).symm
      _ ≤ 2 ^ (P.wDT + P.tSwitch) := Nat.pow_le_pow_right (by decide) hmul_r
      _ = 2 ^ P.wDT * 2 ^ P.tSwitch := Nat.pow_add 2 P.wDT P.tSwitch
  have hBerr_ge : 16 * P.wHash * e1 ≤ 2 ^ P.bErr := by
    calc
      16 * P.wHash * e1 ≤ 16 * P.wHash * e1 + 2 := Nat.le_add_right _ _
      _ ≤ 2 ^ P.bErr := Nat.le_pow_clog (by decide) _
  have hterm1 :
      4 * (P.mMulti : ℝ) ^ P.rMax * (24 * (k1 : ℝ) * (1 / (P.wHash : ℝ))) ^ P.tSwitch ≤
        1 / (4 * (P.wHash : ℝ) * (e1 : ℝ)) := by
    have hm_pow_R : (P.mMulti : ℝ) ^ P.rMax ≤ (2 : ℝ) ^ P.wDT * (2 : ℝ) ^ P.tSwitch := by
      exact_mod_cast hm_pow
    have hpow_q :
        (24 * (k1 : ℝ) * (1 / (P.wHash : ℝ))) ^ P.tSwitch ≤ (1 / 4 : ℝ) ^ P.tSwitch :=
      pow_le_pow_left₀ (by positivity) h24_quarter _
    have ht_eq : P.tSwitch = P.wDT + P.bErr := rfl
    calc
      4 * (P.mMulti : ℝ) ^ P.rMax * (24 * (k1 : ℝ) * (1 / (P.wHash : ℝ))) ^ P.tSwitch
        ≤ 4 * ((2 : ℝ) ^ P.wDT * (2 : ℝ) ^ P.tSwitch) * (1 / 4 : ℝ) ^ P.tSwitch := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hm_pow_R (by norm_num)) hpow_q
              (by positivity) (by positivity)
      _ = 4 * (2 : ℝ) ^ P.wDT * ((2 : ℝ) ^ P.tSwitch * (1 / 4 : ℝ) ^ P.tSwitch) := by ring
      _ = 4 * (2 : ℝ) ^ P.wDT * ((2 : ℝ) * (1 / 4 : ℝ)) ^ P.tSwitch := by rw [← mul_pow]
      _ = 4 * (2 : ℝ) ^ P.wDT * ((1 / 2 : ℝ) ^ P.wDT * (1 / 2 : ℝ) ^ P.bErr) := by
            rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ht_eq, pow_add]
      _ = 4 * ((2 : ℝ) ^ P.wDT * (1 / 2 : ℝ) ^ P.wDT) * (1 / 2 : ℝ) ^ P.bErr := by ring
      _ = 4 * (1 / (2 : ℝ) ^ P.bErr) := by
            rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, mul_one,
              one_div_pow]
      _ ≤ 4 * (1 / (16 * (P.wHash : ℝ) * (e1 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact_mod_cast hBerr_ge
      _ = 1 / (4 * (P.wHash : ℝ) * (e1 : ℝ)) := by
            field_simp [hwHash_pos.ne', he1_pos.ne']; ring
  have hterm2 :
      ((P.mMulti ^ P.rMax * (24 * P.mMulti) ^ (P.tSwitch + k1) : ℕ) : ℝ) *
        (1 / (P.epsInvX : ℝ)) =
      1 / (4 * (P.wHash : ℝ) * (e1 : ℝ)) := by
    let Q_nat : ℕ := P.mMulti ^ P.rMax * (24 * P.mMulti) ^ (P.tSwitch + k1)
    have hQ_pos : 1 ≤ Q_nat := by
      dsimp only [Q_nat]
      exact Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have hQ_ne : (Q_nat : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q_nat ≠ 0)
    have hepsX_eq : (P.epsInvX : ℝ) = 4 * (P.wHash : ℝ) * (e1 : ℝ) * (Q_nat : ℝ) := by
      rw [heX_def]
      dsimp only [Q_nat]
      push_cast
      ring
    change (Q_nat : ℝ) * (1 / (P.epsInvX : ℝ)) = 1 / (4 * (P.wHash : ℝ) * (e1 : ℝ))
    rw [hepsX_eq]
    field_simp [hwHash_pos.ne', he1_pos.ne', hQ_ne]
  have hhalf :
      1 / (4 * (P.wHash : ℝ) * (e1 : ℝ)) + 1 / (4 * (P.wHash : ℝ) * (e1 : ℝ)) =
        1 / (2 * (P.wHash : ℝ) * (e1 : ℝ)) := by ring
  linarith

/-! ### Correctness of `layeredPRG` (Theorem 4) -/

/-- **Correctness of `layeredPRG` (Theorem 4)**:
for any valid `base : CNFPRGProvider`, `layeredPRG base m n S k M_D V_max epsInv`
`(1 / max 1 epsInv)`-fools every `F : LayeredFormula n m` with `F.nodeCount ≤ max 1 S`,
bottom width `≤ max 1 k`, bottom lengths `≤ max 1 M_D`, and
`(layeredActiveVars F).card ≤ max 1 V_max`. -/
theorem layeredPRG_fools (base : CNFPRGProvider) (hbase : base.IsValid) :
    ∀ (m n S k M_D V_max epsInv : ℕ),
      EpsFools (layeredPRG base m n S k M_D V_max epsInv)
        {f : BoolFunc n | ∃ F : LayeredFormula n m,
          F.nodeCount ≤ max 1 S ∧
          (∀ G ∈ F.bottomDNFs, G.WidthAtMost (max 1 k) ∧ G.length ≤ max 1 M_D) ∧
          (layeredActiveVars F).card ≤ max 1 V_max ∧
          F.eval = f}
        (1 / ((max 1 epsInv : ℕ) : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro n S k M_D V_max epsInv f hf
    rcases hf with ⟨D, _, hD_bot, _, hDeval⟩
    subst hDeval
    let D0 : DNF n := D
    dsimp only [layeredPRG, layeredPRGSeedLen]
    have hD_len : D0.length ≤ max 2 M_D := by
      have h1 : D0.length ≤ max 1 M_D := (hD_bot D0 (List.mem_singleton_self D0)).2
      omega
    have hC_len : (dnfNegToCNF D0).length ≤ max 2 M_D := by
      rw [dnfNegToCNF_length]; exact hD_len
    have hfool_neg := hbase n (max 2 M_D) (max 1 epsInv) (le_max_left 1 epsInv)
      (fun x => Cslib.Logic.PL.CNF.eval x (dnfNegToCNF D0)) ⟨dnfNegToCNF D0, hC_len, rfl⟩
    have hneg_eq : (fun x => Cslib.Logic.PL.CNF.eval x (dnfNegToCNF D0)) =
        fun x => !(Cslib.Logic.PL.DNF.eval x D0) := funext (dnfNegToCNF_eval D0)
    rw [hneg_eq, abs_prgBitExp_not] at hfool_neg
    exact hfool_neg
  | succ m ih =>
    intro n S k M_D V_max epsInv f hf
    classical
    rcases hf with ⟨F, hS, hbot, hV, hFeval⟩
    subst hFeval
    let P := mkLayeredStepParams S k M_D V_max epsInv
    let w := 2 ^ P.bHash
    let k1 := max 1 k
    let e1 := max 1 epsInv
    let S1 := max 1 S
    let MD1 := max 1 M_D
    let V1 := max 1 V_max
    obtain ⟨hm2, hwDT2, ht1, hepsX1, hepsRec1, _, hmsl_bound⟩ :=
      mkLayeredStepParams_error_le S k M_D V_max epsInv
    let sH := (P.tSwitch + k1) * rsFieldDim P.bHash n
    let sX := base.seedLen n (P.mMulti ^ 2) P.epsInvX
    let S_next := S1 + V1
    let MD_next := S1 * 2 ^ P.wDT + V1
    let V_next := 2 * V1
    let sY := layeredPRGSeedLen base m n S_next P.wDT MD_next V_next P.epsInvRec
    let H_fn := rsKWiseHash P.bHash (P.tSwitch + k1) n
    let X_fn := base.gen n (P.mMulti ^ 2) P.epsInvX
    let Y_fn := layeredPRG base m n S_next P.wDT MD_next V_next P.epsInvRec
    have hrec_ih := ih n S_next P.wDT MD_next V_next P.epsInvRec
    let SampleIdx (idx : Fin (w + 1))
        (zH : Assignment sH) (zX : Assignment sX)
        (zYs : Fin w → Assignment sY) (us : Fin w → Assignment n) : Assignment n :=
      partitioningCombine (H_fn zH) (X_fn zX)
        (fun v => if v.val < idx.val then us v else Y_fn (zYs v))
    let sRest := w * sY + w * n
    let sAll := sH + (sX + sRest)
    let HybGen (idx : Fin (w + 1)) (seed : Assignment sAll) : Assignment n :=
      let p1 := splitAddSeed sH (sX + sRest) seed
      let p2 := splitAddSeed sX sRest p1.2
      let p3 := splitAddSeed (w * sY) (w * n) p2.2
      let zYs := splitBlocksSeed w sY p3.1
      let us := splitBlocksSeed w n p3.2
      SampleIdx idx p1.1 p2.1 zYs us
    let D_hyb (idx : Fin (w + 1)) : Assignment n → ℝ := prgPushDist (HybGen idx)
    have hD0_eq : distBitExp (D_hyb 0) F.eval =
        prgBitExp (layeredPRG base (m + 1) n S k M_D V_max epsInv) F.eval := by
      rw [distBitExp_prgPushDist]
      have hrhs_prg : prgBitExp (layeredPRG base (m + 1) n S k M_D V_max epsInv) F.eval =
          prgBitExp (partitioningStepPRG P.bHash sH sX sY H_fn X_fn Y_fn) F.eval := rfl
      rw [hrhs_prg, prgBitExp_eq_avg, prgBitExp_eq_avg]
      let eqv0 : Assignment sAll ≃
          Assignment (partitioningStepSeedLen P.bHash sH sX sY) × Assignment (w * n) :=
        (splitAddSeed sH (sX + sRest)).trans
          ((Equiv.prodCongr (Equiv.refl _)
            ((splitAddSeed sX sRest).trans
              (Equiv.prodCongr (Equiv.refl _) (splitAddSeed (w * sY) (w * n))))).trans
            { toFun := fun p => ((splitAddSeed sH (sX + 2 ^ P.bHash * sY)).symm
                (p.1, (splitAddSeed sX (2 ^ P.bHash * sY)).symm (p.2.1, p.2.2.1)), p.2.2.2)
              invFun := fun p =>
                let q1 := splitAddSeed sH (sX + 2 ^ P.bHash * sY) p.1
                let q2 := splitAddSeed sX (2 ^ P.bHash * sY) q1.2
                (q1.1, q2.1, q2.2, p.2)
              left_inv := fun p => by
                rcases p with ⟨a, b, c, d⟩
                dsimp only [w]
                simp only [Equiv.apply_symm_apply]
              right_inv := fun p => by
                rcases p with ⟨abc, d⟩
                refine Prod.ext ?_ rfl
                dsimp only [w, partitioningStepSeedLen]
                rw [Prod.mk.eta, Equiv.symm_apply_apply, Prod.mk.eta]
                erw [Equiv.symm_apply_apply] })
      have hval0 : ∀ seed : Assignment sAll,
          HybGen 0 seed = partitioningStepPRG P.bHash sH sX sY H_fn X_fn Y_fn (eqv0 seed).1 := by
        intro seed
        dsimp only [HybGen, SampleIdx, partitioningStepPRG, eqv0, Equiv.trans_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk, w]
        rw [Equiv.apply_symm_apply]
        dsimp only
        rw [Equiv.apply_symm_apply]
        dsimp only
        exact congrArg (partitioningCombine _ _)
          (funext fun v => by simp)
      simp_rw [hval0]
      rw [Equiv.sum_comp eqv0 (fun pr =>
          if F.eval (partitioningStepPRG P.bHash sH sX sY H_fn X_fn Y_fn pr.1)
          then (1 : ℝ) else 0),
        Fintype.sum_prod_type]
      have hinner0 : ∀ a : Assignment (partitioningStepSeedLen P.bHash sH sX sY),
          (∑ _b : Assignment (w * n),
            if F.eval (partitioningStepPRG P.bHash sH sX sY H_fn X_fn Y_fn a)
            then (1 : ℝ) else 0) =
          (2 ^ (w * n) : ℝ) *
            (if F.eval (partitioningStepPRG P.bHash sH sX sY H_fn X_fn Y_fn a) then 1 else 0) := by
        intro a
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hinner0]
      rw [← Finset.mul_sum]
      have hsAll : sAll = partitioningStepSeedLen P.bHash sH sX sY + w * n := by
        dsimp only [sAll, sRest, partitioningStepSeedLen, w]; omega
      rw [hsAll, pow_add]
      have hne1 : ((2 : ℝ) ^ (w * n)) ≠ 0 := by positivity
      have hne2 : ((2 : ℝ) ^ partitioningStepSeedLen P.bHash sH sX sY) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    have hDlast_eq : distBitExp (D_hyb (Fin.last w)) F.eval = unifBitExp F.eval := by
      rw [distBitExp_prgPushDist]
      let eqvAll : Assignment sAll ≃
          (Assignment sH × Assignment sX × (Fin w → Assignment sY)) ×
            (Fin w → Assignment n) :=
        (splitAddSeed sH (sX + sRest)).trans
          ((Equiv.prodCongr (Equiv.refl _)
            ((splitAddSeed sX sRest).trans
              (Equiv.prodCongr (Equiv.refl _)
                ((splitAddSeed (w * sY) (w * n)).trans
                  (Equiv.prodCongr (splitBlocksSeed w sY) (splitBlocksSeed w n)))))).trans
            { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
              invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
              left_inv := fun p => by rcases p with ⟨_, _, _, _⟩; rfl
              right_inv := fun p => by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl })
      rw [prgBitExp_eq_avg]
      have hvalL : ∀ seed : Assignment sAll,
          HybGen (Fin.last w) seed =
            partitioningCombine (H_fn (eqvAll seed).1.1) (X_fn (eqvAll seed).1.2.1)
              (eqvAll seed).2 := by
        intro seed
        simp only [HybGen, SampleIdx, eqvAll, Equiv.trans_apply, Equiv.prodCongr_apply,
          Equiv.refl_apply, Equiv.coe_fn_mk, Prod.map]
        congr 1
        funext v
        have hv : v.val < w := v.isLt
        simp only [Fin.val_last, hv, ↓reduceIte]
      simp_rw [hvalL]
      rw [Equiv.sum_comp eqvAll (fun pr =>
          if F.eval (partitioningCombine (H_fn pr.1.1) (X_fn pr.1.2.1) pr.2)
          then (1 : ℝ) else 0),
        Fintype.sum_prod_type]
      have hper_bg : ∀ (h : Fin n → Fin w) (x : Assignment n),
          (∑ us : Fin w → Assignment n,
            if F.eval (partitioningCombine h x us) then (1 : ℝ) else 0) =
          (2 ^ ((w - 1) * n) : ℝ) * (2 ^ n : ℝ) * unifBitExp F.eval := by
        intro h x
        have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (by norm_num)
        let OtherCoord := {p : Fin w × Fin n // p.1 ≠ h p.2}
        let bij : (Fin w → Assignment n) ≃ (Assignment n × (OtherCoord → Bool)) :=
          { toFun := fun us =>
              (partitioningCombine h x us, fun p => us p.1.1 p.1.2)
            invFun := fun p u i =>
              if hiu : u = h i then xor (x i) (p.1 i) else p.2 ⟨(u, i), hiu⟩
            left_inv := fun us => by
              funext u i
              by_cases hiu : u = h i
              · subst hiu
                simp only [↓reduceDIte, partitioningCombine]
                cases x i <;> cases us (h i) i <;> rfl
              · simp [hiu]
            right_inv := fun p => by
              rcases p with ⟨z, oth⟩
              refine Prod.ext ?_ ?_
              · funext i
                unfold partitioningCombine
                simp only [↓reduceDIte]
                cases x i <;> cases z i <;> rfl
              · funext q
                rcases q with ⟨⟨u, i⟩, hne⟩
                simp [hne] }
        change (∑ us : Fin w → Assignment n,
            if F.eval (bij us).1 then (1 : ℝ) else 0) =
          (2 ^ ((w - 1) * n) : ℝ) * (2 ^ n : ℝ) * unifBitExp F.eval
        rw [Equiv.sum_comp bij (fun pr => if F.eval pr.1 then (1 : ℝ) else 0),
          Fintype.sum_prod_type]
        have hcard_oth : Fintype.card OtherCoord = (w - 1) * n := by
          have hcard_prod : Fintype.card (Fin w × Fin n) = w * n := by simp
          let eqvGraph : {p : Fin w × Fin n // p.1 = h p.2} ≃ Fin n :=
            { toFun := fun p => p.1.2
              invFun := fun i => ⟨(h i, i), rfl⟩
              left_inv := fun q => by
                rcases q with ⟨⟨u, i⟩, hu⟩
                dsimp only at hu
                subst hu; rfl
              right_inv := fun _ => rfl }
          have hcompl : Fintype.card {p : Fin w × Fin n // p.1 = h p.2} = n :=
            (Fintype.card_congr eqvGraph).trans (Fintype.card_fin n)
          have hsum := Fintype.card_subtype_compl (fun p : Fin w × Fin n => p.1 = h p.2)
          have hsub : w * n - n = (w - 1) * n := by
            calc
              w * n - n = (w - 1 + 1) * n - n := by rw [Nat.sub_add_cancel hw1]
              _ = (w - 1) * n + n - n := by ring_nf
              _ = (w - 1) * n := Nat.add_sub_cancel _ _
          change Fintype.card {p : Fin w × Fin n // ¬p.1 = h p.2} = (w - 1) * n
          rw [hsum, hcompl, hcard_prod]
          exact hsub
        have hinner_oth : ∀ z : Assignment n,
            (∑ _o : OtherCoord → Bool, if F.eval z then (1 : ℝ) else 0) =
              (2 ^ ((w - 1) * n) : ℝ) * (if F.eval z then 1 else 0) := by
          intro z
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_oth]
          simp only [Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        simp_rw [hinner_oth]
        rw [unifBitExp_eq_avg]
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        rw [← Finset.mul_sum]
        field_simp [h2n]
      simp_rw [hper_bg]
      rw [Finset.sum_const, Finset.card_univ]
      have hcard_bg : Fintype.card (Assignment sH × Assignment sX × (Fin w → Assignment sY)) =
          2 ^ (sH + sX + w * sY) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        rw [pow_add, pow_add, pow_mul]
        ring
      rw [hcard_bg, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (by norm_num)
      have hexp_eq : sAll = (sH + sX + w * sY) + ((w - 1) * n + n) := by
        have hwn : (w - 1) * n + n = w * n := by
          calc
            (w - 1) * n + n = (w - 1 + 1) * n := by ring
            _ = w * n := by rw [Nat.sub_add_cancel hw1]
        dsimp only [sAll, sRest]; omega
      rw [hexp_eq, pow_add, pow_add ((2 : ℝ)) ((w - 1) * n) n]
      have hne1 : ((2 : ℝ) ^ (sH + sX + w * sY)) ≠ 0 := by positivity
      have hne2 : ((2 : ℝ) ^ ((w - 1) * n)) ≠ 0 := by positivity
      have hne3 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
    have hstep_bound : ∀ u : Fin w,
        |distBitExp (D_hyb u.castSucc) F.eval - distBitExp (D_hyb u.succ) F.eval| ≤
          1 / ((w : ℝ) * (e1 : ℝ)) := by
      intro u
      rw [distBitExp_prgPushDist, distBitExp_prgPushDist]
      let OtherBucket := {v : Fin w // v ≠ u}
      let BgType := (OtherBucket → Assignment sY) × (OtherBucket → Assignment n)
      let eqvU : Assignment sAll ≃
          BgType × (Assignment sH × Assignment sX) × (Assignment sY × Assignment n) :=
        (splitAddSeed sH (sX + sRest)).trans
          ((Equiv.prodCongr (Equiv.refl _)
            ((splitAddSeed sX sRest).trans
              (Equiv.prodCongr (Equiv.refl _)
                ((splitAddSeed (w * sY) (w * n)).trans
                  (Equiv.prodCongr (splitBlocksSeed w sY) (splitBlocksSeed w n)))))).trans
            { toFun := fun p =>
                (((fun v => p.2.2.1 v.1), (fun v => p.2.2.2 v.1)),
                 (p.1, p.2.1), (p.2.2.1 u, p.2.2.2 u))
              invFun := fun q =>
                (q.2.1.1, q.2.1.2,
                 (fun v => if hv : v = u then q.2.2.1 else q.1.1 ⟨v, hv⟩),
                 (fun v => if hv : v = u then q.2.2.2 else q.1.2 ⟨v, hv⟩))
              left_inv := fun p => by
                rcases p with ⟨zH, zX, zYs, us⟩
                refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
                · funext v; by_cases hv : v = u <;> simp [hv]
              right_inv := fun q => by
                rcases q with ⟨⟨zYo, uo⟩, ⟨zH, zX⟩, ⟨zYu, uu⟩⟩
                refine Prod.ext ?_ (Prod.ext rfl (Prod.ext (by simp) (by simp)))
                refine Prod.ext ?_ ?_ <;>
                · funext v; rcases v with ⟨vv, hv⟩; simp [hv] })
      have hdiff_bg :
          prgBitExp (HybGen u.castSucc) F.eval - prgBitExp (HybGen u.succ) F.eval =
            (1 / (Fintype.card BgType : ℝ)) *
              ∑ bg : BgType,
                ((1 / (2 ^ (sH + sX) : ℝ)) *
                  ∑ hx : Assignment sH × Assignment sX,
                    (prgBitExp (fun zYu : Assignment sY =>
                        partitioningCombine (H_fn hx.1) (X_fn hx.2)
                          (fun v => if hv : v = u then Y_fn zYu
                            else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
                        F.eval -
                     unifBitExp (fun uu : Assignment n =>
                        F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                          (fun v => if hv : v = u then uu
                            else if v.val < u.val then bg.2 ⟨v, hv⟩
                              else Y_fn (bg.1 ⟨v, hv⟩)))))) := by
        simp_rw [prgBitExp_eq_avg, unifBitExp_eq_avg]
        let g_cs (q : BgType × (Assignment sH × Assignment sX) × (Assignment sY × Assignment n)) :
            ℝ :=
          if F.eval (partitioningCombine (H_fn q.2.1.1) (X_fn q.2.1.2)
              (fun v => if hv : v = u then Y_fn q.2.2.1
                else if v.val < u.val then q.1.2 ⟨v, hv⟩ else Y_fn (q.1.1 ⟨v, hv⟩)))
          then 1 else 0
        let g_su (q : BgType × (Assignment sH × Assignment sX) × (Assignment sY × Assignment n)) :
            ℝ :=
          if F.eval (partitioningCombine (H_fn q.2.1.1) (X_fn q.2.1.2)
              (fun v => if hv : v = u then q.2.2.2
                else if v.val < u.val then q.1.2 ⟨v, hv⟩ else Y_fn (q.1.1 ⟨v, hv⟩)))
          then 1 else 0
        have hcs_fwd : ∀ seed : Assignment sAll,
            (if F.eval (HybGen u.castSucc seed) then (1 : ℝ) else 0) = g_cs (eqvU seed) := by
          intro seed
          simp only [g_cs, HybGen, SampleIdx, eqvU, Equiv.trans_apply, Equiv.prodCongr_apply,
            Equiv.refl_apply, Equiv.coe_fn_mk, Prod.map]
          refine congrArg (fun b => if b then (1 : ℝ) else 0)
            (congrArg F.eval (congrArg (partitioningCombine _ _) (funext fun v => ?_)))
          simp only [Fin.val_castSucc]
          by_cases hv : v = u
          · subst hv
            simp only [↓reduceDIte, lt_irrefl, ↓reduceIte]
          · simp only [hv, ↓reduceDIte]
        have hsu_fwd : ∀ seed : Assignment sAll,
            (if F.eval (HybGen u.succ seed) then (1 : ℝ) else 0) = g_su (eqvU seed) := by
          intro seed
          simp only [g_su, HybGen, SampleIdx, eqvU, Equiv.trans_apply, Equiv.prodCongr_apply,
            Equiv.refl_apply, Equiv.coe_fn_mk, Prod.map]
          refine congrArg (fun b => if b then (1 : ℝ) else 0)
            (congrArg F.eval (congrArg (partitioningCombine _ _) (funext fun v => ?_)))
          simp only [Fin.val_succ]
          by_cases hv : v = u
          · subst hv
            simp only [↓reduceDIte, Nat.lt_succ_self, ↓reduceIte]
          · simp only [hv, ↓reduceDIte]
            have hne_val : v.val ≠ u.val := fun he => hv (Fin.ext he)
            by_cases hlt : v.val < u.val
            · have hlt1 : v.val < u.val + 1 := by omega
              simp only [hlt1, hlt, ↓reduceIte]
            · have hnlt1 : ¬v.val < u.val + 1 := by omega
              simp only [hnlt1, hlt, ↓reduceIte]
        simp_rw [hcs_fwd, hsu_fwd]
        rw [Equiv.sum_comp eqvU g_cs, Equiv.sum_comp eqvU g_su,
          ← mul_sub, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        dsimp only [g_cs, g_su]
        have hcard_eqv : (2 ^ sAll : ℝ) =
            (Fintype.card BgType : ℝ) * (2 ^ (sH + sX) : ℝ) * (2 ^ sY : ℝ) * (2 ^ n : ℝ) := by
          have hc := Fintype.card_congr eqvU
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
          have hcR : ((2 ^ sAll : ℕ) : ℝ) =
              ((Fintype.card BgType * ((2 ^ sH * 2 ^ sX) * (2 ^ sY * 2 ^ n)) : ℕ) : ℝ) := by
            exact_mod_cast hc
          push_cast at hcR
          rw [hcR, pow_add (2 : ℝ) sH sX]
          ring
        have hBg_pos : (0 : ℝ) < (Fintype.card BgType : ℝ) := by
          exact_mod_cast Fintype.card_pos
        have hHX_ne : (2 ^ (sH + sX) : ℝ) ≠ 0 := by positivity
        have hsY_ne : (2 ^ sY : ℝ) ≠ 0 := by positivity
        have hn_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
        rw [hcard_eqv, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bg _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun hx _ => ?_
        dsimp only
        rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hsum_left :
            (∑ x : Assignment sY, ∑ _y : Assignment n,
              if F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                (fun v => if hv : v = u then Y_fn x
                  else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
              then (1 : ℝ) else 0) =
            (2 ^ n : ℝ) * ∑ x : Assignment sY,
              if F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                (fun v => if hv : v = u then Y_fn x
                  else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
              then (1 : ℝ) else 0 := by
          simp_rw [Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← Finset.mul_sum]
        have hsum_right :
            (∑ _x : Assignment sY, ∑ y : Assignment n,
              if F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                (fun v => if hv : v = u then y
                  else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
              then (1 : ℝ) else 0) =
            (2 ^ sY : ℝ) * ∑ y : Assignment n,
              if F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                (fun v => if hv : v = u then y
                  else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
              then (1 : ℝ) else 0 := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hsum_left, hsum_right]
        have hrat : ∀ (A B C D S1 S2 : ℝ), A ≠ 0 → B ≠ 0 → C ≠ 0 → D ≠ 0 →
            (1 / (A * B * C * D)) * (D * S1 - C * S2) =
              (1 / A) * ((1 / B) * ((1 / C) * S1 - (1 / D) * S2)) := by
          intro A B C D S1 S2 hA hB hC hD
          have hABCD : A * B * C * D ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hC) hD
          apply mul_left_cancel₀ hABCD
          have h1 : (A * B * C * D) * ((1 / (A * B * C * D)) * (D * S1 - C * S2)) =
              D * S1 - C * S2 := by
            rw [← mul_assoc, mul_one_div_cancel hABCD, one_mul]
          have h2 : (A * B * C * D) * ((1 / A) * ((1 / B) * ((1 / C) * S1 - (1 / D) * S2))) =
              D * S1 - C * S2 := by
            calc
              (A * B * C * D) * ((1 / A) * ((1 / B) * ((1 / C) * S1 - (1 / D) * S2)))
                = ((A * (1 / A)) * (B * (1 / B))) *
                    ((C * (1 / C)) * (D * S1) - (D * (1 / D)) * (C * S2)) := by ring
              _ = (1 * 1) * (1 * (D * S1) - 1 * (C * S2)) := by
                  rw [mul_one_div_cancel hA, mul_one_div_cancel hB,
                    mul_one_div_cancel hC, mul_one_div_cancel hD]
              _ = D * S1 - C * S2 := by ring
          exact h1.trans h2.symm
        exact hrat _ _ _ _ _ _ hBg_pos.ne' hHX_ne hsY_ne hn_ne
      have hper_bg_bound : ∀ bg : BgType,
          |(1 / (2 ^ (sH + sX) : ℝ)) *
            ∑ hx : Assignment sH × Assignment sX,
              (prgBitExp (fun zYu : Assignment sY =>
                  partitioningCombine (H_fn hx.1) (X_fn hx.2)
                    (fun v => if hv : v = u then Y_fn zYu
                      else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
                  F.eval -
               unifBitExp (fun uu : Assignment n =>
                  F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                    (fun v => if hv : v = u then uu
                      else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))))| ≤
          1 / ((w : ℝ) * (e1 : ℝ)) := by
        intro bg
        let Λ_u : Assignment sH → Finset (Fin n) := fun z =>
          Finset.univ.filter fun i : Fin n => H_fn z i = u
        let shiftOut (zH : Assignment sH) : Assignment n := fun i =>
          if hv : H_fn zH i = u then false
          else if (H_fn zH i).val < u.val then bg.2 ⟨H_fn zH i, hv⟩ i
          else Y_fn (bg.1 ⟨H_fn zH i, hv⟩) i
        let X_fam (zH : Assignment sH) (zX : Assignment sX) : Assignment n :=
          xorAssign (X_fn zX) (shiftOut zH)
        let ρ_of (hx : Assignment sH × Assignment sX) : Restriction n :=
          setStrRestr (Λ_u hx.1) (X_fam hx.1 hx.2)
        have hcomb_eq : ∀ (hx : Assignment sH × Assignment sX) (z_in : Assignment n),
            partitioningCombine (H_fn hx.1) (X_fn hx.2)
              (fun v => if hv : v = u then z_in
                else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)) =
            (ρ_of hx).fill (xorAssign z_in (X_fn hx.2)) := by
          intro hx z_in
          funext i
          dsimp only [partitioningCombine, ρ_of, Λ_u, X_fam, shiftOut]
          rw [setStrRestr_eq_outside]
          simp only [Cslib.BitString.PartialAssignment.fill,
            Cslib.BitString.PartialAssignment.outside, xorAssign_eval]
          by_cases hiu : H_fn hx.1 i = u
          · have hmem : i ∈ Finset.univ.filter (fun j => H_fn hx.1 j = u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiu⟩
            simp only [hiu, hmem, ↓reduceDIte, ↓reduceIte, Option.getD_none]
            exact Bool.xor_comm _ _
          · have hmem : i ∉ Finset.univ.filter (fun j => H_fn hx.1 j = u) := by
              simp [hiu]
            simp only [hiu, hmem, ↓reduceDIte, ↓reduceIte, Option.getD_some]
            split_ifs <;> rfl
        have hterm_rw : ∀ hx : Assignment sH × Assignment sX,
            prgBitExp (fun zYu : Assignment sY =>
                partitioningCombine (H_fn hx.1) (X_fn hx.2)
                  (fun v => if hv : v = u then Y_fn zYu
                    else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))
                F.eval -
            unifBitExp (fun uu : Assignment n =>
                F.eval (partitioningCombine (H_fn hx.1) (X_fn hx.2)
                  (fun v => if hv : v = u then uu
                    else if v.val < u.val then bg.2 ⟨v, hv⟩ else Y_fn (bg.1 ⟨v, hv⟩)))) =
            prgBitExp Y_fn (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2))) -
              unifBitExp (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2))) := by
          intro hx
          simp_rw [hcomb_eq hx]
          rfl
        simp_rw [hterm_rw]
        let IsGood (hx : Assignment sH × Assignment sX) : Prop :=
          ∃ T : DecisionTree n, T.depth ≤ P.tEff ∧
            ∀ leaf ∈ dtLeaves T, ∀ G ∈ F.bottomDNFs,
              dtDepth (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) (ρ_of hx))
                leaf.1) ≤ P.wDT
        have hgood_err : ∀ hx : Assignment sH × Assignment sX, IsGood hx →
            |prgBitExp Y_fn (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2))) -
              unifBitExp (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2)))| ≤
            1 / (2 * (w : ℝ) * (e1 : ℝ)) := by
          intro hx hg_hx
          rcases hg_hx with ⟨T, hT_depth, hT_leaves⟩
          rw [← abs_prgBitExp_not]
          let g_neg : BoolFunc n := fun z => !((restrictFunc F.eval (ρ_of hx)) z)
          have hT_len : (dtLeaves T).length ≤ 2 ^ P.tEff :=
            le_trans (dtLeaves_length_and_depth T).1
              (Nat.pow_le_pow_right (by norm_num) hT_depth)
          have hleaf_err : ∀ leaf ∈ dtLeaves T,
              |prgBitExp Y_fn (fun y =>
                  (restrictFunc g_neg leaf.1) (xorAssign y (X_fn hx.2)) &&
                    Cslib.Logic.PL.Term.eval (xorAssign y (X_fn hx.2)) leaf.2) -
               unifBitExp (fun y =>
                  (restrictFunc g_neg leaf.1) (xorAssign y (X_fn hx.2)) &&
                    Cslib.Logic.PL.Term.eval (xorAssign y (X_fn hx.2)) leaf.2)| ≤
              1 / ((P.epsInvRec : ℕ) : ℝ) := by
            intro leaf hleaf_mem
            have hpath_le_V1 : leaf.2.length ≤ V1 := by
              have hp := (dtLeaves_length_and_depth T).2 leaf hleaf_mem
              have htEff_V : P.tEff ≤ V1 := min_le_right _ _
              omega
            let collapsed (G : DNF n) : DecisionTree n :=
              if hGF : G ∈ F.bottomDNFs then
                dtProjectVars (dnfActiveVars G)
                  (Classical.choose
                    (Cslib.DecisionTree.exists_computes_depth_eq_complexity
                      (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G)
                        (ρ_of hx)) leaf.1)))
              else
                Cslib.DecisionTree.leaf false
            have hcol_hyps : ∀ G ∈ F.bottomDNFs,
                (collapsed G).eval =
                  restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G)
                    (compRestr (ρ_of hx) leaf.1) ∧
                (collapsed G).depth ≤ P.wDT := by
              intro G hGF
              dsimp only [collapsed]
              simp only [hGF, ↓reduceDIte]
              obtain ⟨hev_opt, hd_opt⟩ :=
                Classical.choose_spec
                  (Cslib.DecisionTree.exists_computes_depth_eq_complexity
                    (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G)
                      (ρ_of hx)) leaf.1))
              refine ⟨?_, ?_⟩
              · funext z
                rw [dtProjectVars_eval_eq_clamp, hev_opt, restrictFunc_compRestr,
                  restrictFunc_eval, restrictFunc_eval]
                refine dnf_eval_eq_of_eq_on_activeVars G fun v hvG => ?_
                have hcl : clampOutside (dnfActiveVars G) z v = z v := by
                  simp [clampOutside_eval, hvG]
                cases hρv : (ρ_of hx) v with
                | some b => simp [Cslib.BitString.PartialAssignment.fill, hρv]
                | none =>
                  cases hlfv : leaf.1 v with
                  | some b => simp [Cslib.BitString.PartialAssignment.fill, hρv, hlfv]
                  | none => simp [Cslib.BitString.PartialAssignment.fill, hρv, hlfv, hcl]
              · exact le_trans (dtProjectVars_depth_le _ _)
                  (le_trans (le_of_eq hd_opt) (hT_leaves leaf hleaf_mem G hGF))
            have hcol_act : ∀ G ∈ F.bottomDNFs,
                (collapsed G).depth ≤ P.wDT ∧
                dnfActiveVars (dtFalsePaths (collapsed G)) ⊆ dnfActiveVars G ∧
                dnfActiveVars (dtFalsePaths (dtNeg (collapsed G))) ⊆ dnfActiveVars G := by
              intro G hGF
              refine ⟨(hcol_hyps G hGF).2, ?_⟩
              dsimp only [collapsed]
              simp only [hGF, ↓reduceDIte]
              exact dnfActiveVars_dtFalsePaths_project_subset (dnfActiveVars G) _
            let F_col : LayeredFormula n m := F.collapse collapsed
            obtain ⟨hFcol_eval, hFcol_cnt, hFcol_w⟩ :=
              LayeredFormula.collapse_spec collapsed (compRestr (ρ_of hx) leaf.1) F hcol_hyps
            obtain ⟨hFcol_len, hFcol_act⟩ :=
              collapse_length_and_activeVars_le collapsed F hcol_act
            let F_leaf : LayeredFormula n m := conjoinTermNegLayered leaf.2 F_col
            have hwDT1 : 1 ≤ P.wDT := le_trans (by norm_num : 1 ≤ 2) hwDT2
            obtain ⟨hFl_eval, hFl_cnt, hFl_rest⟩ :=
              conjoinTermNegLayered_spec leaf.2 hwDT1 F_col
            obtain ⟨hFl_w, hFl_len_fn, hFl_act⟩ := hFl_rest hFcol_w
            let F_shifted : LayeredFormula n m := xorShiftLayered (X_fn hx.2) F_leaf
            obtain ⟨hFs_eval, hFs_cnt, hFs_bot⟩ := xorShiftLayered_spec (X_fn hx.2) F_leaf
            have hFs_in_class :
                F_shifted.nodeCount ≤ max 1 S_next ∧
                (∀ H ∈ F_shifted.bottomDNFs,
                  H.WidthAtMost (max 1 P.wDT) ∧ H.length ≤ max 1 MD_next) ∧
                (layeredActiveVars F_shifted).card ≤ max 1 V_next := by
              refine ⟨?_, ?_, ?_⟩
              · rw [hFs_cnt]
                have h1 : F_col.nodeCount ≤ S1 := le_trans hFcol_cnt hS
                have h2 := hFl_cnt
                have h3 := hpath_le_V1
                have hS1_pos : 1 ≤ S1 := le_max_left 1 S
                dsimp only [F_leaf, S_next] at h2 ⊢
                omega
              · intro H hH
                rw [hFs_bot] at hH
                rcases List.mem_map.mp hH with ⟨H0, hH0, rfl⟩
                refine ⟨?_, ?_⟩
                · rw [max_eq_right hwDT1]
                  exact xorShiftDNF_widthAtMost _ (hFl_w H0 hH0)
                · rw [xorShiftDNF_length]
                  have hS1_pos : 1 ≤ S1 * 2 ^ P.wDT :=
                    Nat.mul_pos (le_max_left 1 S) (Nat.one_le_pow _ _ (by norm_num))
                  have h0 := hFl_len_fn (S1 * 2 ^ P.wDT) hS1_pos
                    (fun H' hH' => le_trans (hFcol_len H' hH')
                      (Nat.mul_le_mul_right _ hS)) H0 hH0
                  have h3 := hpath_le_V1
                  dsimp only [MD_next] at *
                  omega
              · rw [layeredActiveVars_xorShiftLayered]
                have hact0 : (layeredActiveVars F_col).card ≤ V1 :=
                  le_trans (Finset.card_le_card hFcol_act) hV
                have h2 := hFl_act
                have h3 := hpath_le_V1
                have hV1_pos : 1 ≤ V1 := le_max_left 1 V_max
                dsimp only [F_leaf, V_next] at h2 ⊢
                omega
            have hfool_leaf := hrec_ih F_shifted.eval
              ⟨F_shifted, hFs_in_class.1, hFs_in_class.2.1, hFs_in_class.2.2, rfl⟩
            have heRec_eq :
                (1 / ((max 1 P.epsInvRec : ℕ) : ℝ)) = 1 / ((P.epsInvRec : ℕ) : ℝ) := by
              rw [max_eq_right hepsRec1]
            rw [heRec_eq, ← abs_prgBitExp_not] at hfool_leaf
            have hfn_eq : (fun y : Assignment n => !(F_shifted.eval y)) =
                (fun y : Assignment n =>
                  (restrictFunc g_neg leaf.1) (xorAssign y (X_fn hx.2)) &&
                    Cslib.Logic.PL.Term.eval (xorAssign y (X_fn hx.2)) leaf.2) := by
              funext y
              rw [hFs_eval y, hFl_eval (xorAssign y (X_fn hx.2)), hFcol_eval,
                ← restrictFunc_compRestr]
              rfl
            rwa [← hfn_eq]
          have hpart : ∀ z : Assignment n,
              (if g_neg z then (1 : ℝ) else 0) =
                ((dtLeaves T).map fun leaf =>
                  if (restrictFunc g_neg leaf.1) z && Cslib.Logic.PL.Term.eval z leaf.2
                  then (1 : ℝ) else 0).sum :=
            fun z => dtLeaves_partition_eval T g_neg z
          have hlin_diff :
              prgBitExp Y_fn (fun y => !(restrictFunc F.eval (ρ_of hx) (xorAssign y (X_fn hx.2)))) -
                unifBitExp (fun y => !(restrictFunc F.eval (ρ_of hx) (xorAssign y (X_fn hx.2)))) =
              ((dtLeaves T).map fun leaf =>
                prgBitExp Y_fn (fun y =>
                  (restrictFunc g_neg leaf.1) (xorAssign y (X_fn hx.2)) &&
                    Cslib.Logic.PL.Term.eval (xorAssign y (X_fn hx.2)) leaf.2) -
                unifBitExp (fun y =>
                  (restrictFunc g_neg leaf.1) (xorAssign y (X_fn hx.2)) &&
                    Cslib.Logic.PL.Term.eval (xorAssign y (X_fn hx.2)) leaf.2)).sum := by
            simp_rw [prgBitExp_eq_avg, unifBitExp_eq_avg]
            have hp : ∀ y : Assignment n,
                (if !(restrictFunc F.eval (ρ_of hx) (xorAssign y (X_fn hx.2)))
                  then (1 : ℝ) else 0) =
                  ((dtLeaves T).map fun leaf =>
                    if (restrictFunc g_neg leaf.1) (xorAssign y (X_fn hx.2)) &&
                        Cslib.Logic.PL.Term.eval (xorAssign y (X_fn hx.2)) leaf.2
                    then (1 : ℝ) else 0).sum :=
              fun y => hpart (xorAssign y (X_fn hx.2))
            simp_rw [hp]
            have hlist_interchange : ∀ {α : Type} [Fintype α]
                (L : List (Restriction n × List (Literal n)))
                (fn : α → Restriction n × List (Literal n) → ℝ) (wt : ℝ),
                wt * (∑ a : α, (L.map fun lf => fn a lf).sum) =
                  (L.map fun lf => wt * ∑ a : α, fn a lf).sum := by
              intro α _ L fn wt
              induction L with
              | nil => simp
              | cons hd tl ihl =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add, ihl]
            have hint1 := hlist_interchange (dtLeaves T)
              (fun (a : Assignment sY) lf =>
                if (restrictFunc g_neg lf.1) (xorAssign (Y_fn a) (X_fn hx.2)) &&
                  Cslib.Logic.PL.Term.eval (xorAssign (Y_fn a) (X_fn hx.2)) lf.2
                then (1 : ℝ) else 0)
              (1 / (2 ^ sY : ℝ))
            have hint2 := hlist_interchange (dtLeaves T)
              (fun (a : Assignment n) lf =>
                if (restrictFunc g_neg lf.1) (xorAssign a (X_fn hx.2)) &&
                  Cslib.Logic.PL.Term.eval (xorAssign a (X_fn hx.2)) lf.2
                then (1 : ℝ) else 0)
              (1 / (2 ^ n : ℝ))
            dsimp only [sY] at hint1
            rw [hint1, hint2]
            have hsub_list : ∀ (L : List (Restriction n × List (Literal n)))
                (f1 f2 : Restriction n × List (Literal n) → ℝ),
                (L.map f1).sum - (L.map f2).sum = (L.map fun lf => f1 lf - f2 lf).sum := by
              intro L f1 f2
              induction L with
              | nil => simp
              | cons hd tl ihl => simp only [List.map_cons, List.sum_cons, ← ihl]; ring
            exact hsub_list (dtLeaves T) _ _
          rw [hlin_diff]
          have hlist_abs : ∀ (L : List (Restriction n × List (Literal n)))
              (fn : Restriction n × List (Literal n) → ℝ) (B : ℝ),
              0 ≤ B → (∀ lf ∈ L, |fn lf| ≤ B) → |(L.map fn).sum| ≤ (L.length : ℝ) * B := by
            intro L fn B hB0 hall_B
            induction L with
            | nil => simp
            | cons hd tl ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              have h1 := hall_B hd List.mem_cons_self
              have h2 := ihl fun lf hlf => hall_B lf (List.mem_cons_of_mem hd hlf)
              have htri := abs_add_le (fn hd) (tl.map fn).sum
              linarith
          have hrec_def : P.epsInvRec = 2 * w * 2 ^ P.tEff * e1 := rfl
          calc
            |((dtLeaves T).map _).sum|
              ≤ ((dtLeaves T).length : ℝ) * (1 / ((P.epsInvRec : ℕ) : ℝ)) :=
                hlist_abs (dtLeaves T) _ _ (by positivity) hleaf_err
            _ ≤ ((2 ^ P.tEff : ℕ) : ℝ) * (1 / ((2 * w * 2 ^ P.tEff * e1 : ℕ) : ℝ)) := by
                rw [hrec_def]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast hT_len
            _ = 1 / (2 * (w : ℝ) * (e1 : ℝ)) := by
                have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (by norm_num)
                have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
                have he_pos : (0 : ℝ) < (e1 : ℝ) := by exact_mod_cast (le_max_left 1 epsInv)
                have h2t_ne : ((2 : ℝ) ^ P.tEff) ≠ 0 := by positivity
                push_cast
                field_simp [hw_pos.ne', he_pos.ne', h2t_ne]
        have hbad_frac :
            ((Finset.univ.filter fun hx : Assignment sH × Assignment sX => ¬IsGood hx).card : ℝ) /
              (2 ^ (sH + sX) : ℝ) ≤
            1 / (2 * (w : ℝ) * (e1 : ℝ)) := by
          by_cases hV_small : V1 < P.tSwitch
          · have htEff_eq : P.tEff = V1 := min_eq_right (le_of_lt hV_small)
            have hempty :
                (Finset.univ.filter fun hx : Assignment sH × Assignment sX => ¬IsGood hx) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro hx _
              rw [not_not]
              obtain ⟨T_det, hd_det, hlf_det⟩ :=
                deterministic_partialDT_of_activeVars (w_dt := P.wDT) (F := F) (ρ_of hx)
              exact ⟨T_det, by rw [htEff_eq]; exact le_trans hd_det hV, hlf_det⟩
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
            positivity
          · have htEff_eq : P.tEff = P.tSwitch :=
              min_eq_left (Nat.le_of_not_lt hV_small)
            have hm_def : P.mMulti = max 2 (S1 * MD1 * k1) := rfl
            have hFs_len : F.bottomDNFs.length ≤ P.mMulti := by
              have h1 : F.bottomDNFs.length ≤ F.nodeCount :=
                LayeredFormula.length_bottomDNFs_le_nodeCount F
              have h2 : S1 ≤ S1 * MD1 * k1 := by
                calc
                  S1 = S1 * 1 := (mul_one S1).symm
                  _ ≤ S1 * (MD1 * k1) :=
                      Nat.mul_le_mul_left S1 (Nat.mul_pos (le_max_left 1 M_D) (le_max_left 1 k))
                  _ = S1 * MD1 * k1 := by ring
              rw [hm_def]
              omega
            have hFs_w : ∀ G ∈ F.bottomDNFs, G.WidthAtMost k1 := fun G hG => (hbot G hG).1
            have hFs_leaf : ∀ G ∈ F.bottomDNFs, dnfLeafCount G ≤ P.mMulti := by
              intro G hG
              have h1 : dnfLeafCount G ≤ G.length * k1 := dnfLeafCount_le_mul (hbot G hG).1
              have h2 : G.length * k1 ≤ MD1 * k1 := Nat.mul_le_mul_right _ (hbot G hG).2
              have h3 : MD1 * k1 ≤ S1 * MD1 * k1 := by
                calc
                  MD1 * k1 = 1 * (MD1 * k1) := (one_mul _).symm
                  _ ≤ S1 * (MD1 * k1) := Nat.mul_le_mul_right _ (le_max_left 1 S)
                  _ = S1 * MD1 * k1 := by ring
              rw [hm_def]
              omega
            have hΛ_bound : IsKWisePBounded (P.tSwitch + k1) (1 / (w : ℝ)) Λ_u := by
              intro B hBk
              have hind :=
                rsKWiseHash_isKWiseIndependent P.bHash (P.tSwitch + k1) n B (fun _ => u) hBk
              have hfilt :
                  (Finset.univ.filter fun z : Assignment sH => B ⊆ Λ_u z) =
                    (Finset.univ.filter fun z : Assignment sH => ∀ i ∈ B, H_fn z i = u) := by
                ext z; simp [Λ_u, Finset.subset_iff]
              rw [hfilt]
              have hc : (Fintype.card (Fin (2 ^ P.bHash)) : ℝ) = (w : ℝ) := by
                dsimp only [w]; simp
              rw [hc] at hind
              exact le_of_eq hind
            have hX_fools : ∀ zH : Assignment sH,
                EpsFools (X_fam zH)
                  {g | ∃ C : CNF n, C.length ≤ P.mMulti ^ 2 ∧
                    (fun x => Cslib.Logic.PL.CNF.eval x C) = g}
                  (1 / (P.epsInvX : ℝ)) := by
              intro zH g hg
              rcases hg with ⟨C, hClen, hCg⟩
              subst hCg
              let C_sh := xorShiftCNF (shiftOut zH) C
              have hC_sh_len : C_sh.length ≤ P.mMulti ^ 2 := by
                dsimp only [C_sh]; rw [xorShiftCNF_length]; exact hClen
              have hf0 := hbase n (P.mMulti ^ 2) P.epsInvX hepsX1
                (fun x => Cslib.Logic.PL.CNF.eval x C_sh) ⟨C_sh, hC_sh_len, rfl⟩
              have heval_C : (fun x => Cslib.Logic.PL.CNF.eval x C_sh) =
                  fun x => Cslib.Logic.PL.CNF.eval (xorAssign x (shiftOut zH)) C :=
                funext fun x => xorShiftCNF_eval (shiftOut zH) x C
              rw [heval_C, ← prgBitExp_xorAssign_shift X_fn (shiftOut zH)
                (fun y => Cslib.Logic.PL.CNF.eval y C)] at hf0
              exact hf0
            have hmsl := lyu_derandomized_multi_switching_lemma
              (m := P.mMulti) (k := k1) (w := P.wDT) (t := P.tSwitch)
              (le_max_left 1 k) (le_trans (by norm_num : 1 ≤ 2) hm2)
              (le_trans (by norm_num : 1 ≤ 2) hwDT2) ht1 (by positivity) (by positivity)
              hFs_len hFs_w hFs_leaf hΛ_bound hX_fools
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hmsl
            have hsub :
                (Finset.univ.filter fun hx : Assignment sH × Assignment sX => ¬IsGood hx) ⊆
                (Finset.univ.filter fun hx : Assignment sH × Assignment sX =>
                  ¬HasPartialDT P.wDT P.tSwitch
                    (F.bottomDNFs.map (restrictDNF (ρ_of hx)))) := by
              intro hx hhx
              rw [Finset.mem_filter] at hhx ⊢
              refine ⟨hhx.1, fun hpart_dt => ?_⟩
              rcases hpart_dt with ⟨T, hTd, hTlf⟩
              refine hhx.2 ⟨T, by rw [htEff_eq]; exact hTd, ?_⟩
              intro leaf hleaf G hGF
              have hmem : restrictDNF (ρ_of hx) G ∈ F.bottomDNFs.map (restrictDNF (ρ_of hx)) :=
                List.mem_map_of_mem hGF
              have hd := hTlf leaf hleaf _ hmem
              have hfn : restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x (restrictDNF (ρ_of hx) G))
                  leaf.1 =
                restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) (ρ_of hx))
                  leaf.1 := by
                funext x; simp [restrictFunc_eval, restrictDNF_eval]
              rwa [hfn] at hd
            have hcard_le :
                ((Finset.univ.filter fun hx : Assignment sH × Assignment sX => ¬IsGood hx).card :
                    ℝ) /
                  (2 ^ (sH + sX) : ℝ) ≤
                ((Finset.univ.filter fun hx : Assignment sH × Assignment sX =>
                  ¬HasPartialDT P.wDT P.tSwitch
                    (F.bottomDNFs.map (restrictDNF (ρ_of hx)))).card : ℝ) /
                  (2 ^ (sH + sX) : ℝ) :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
            exact le_trans hcard_le (le_trans hmsl hmsl_bound)
        have hpt_hx : ∀ hx : Assignment sH × Assignment sX,
            |prgBitExp Y_fn (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2))) -
              unifBitExp (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2)))| ≤
            (if ¬IsGood hx then (1 : ℝ) else 0) + 1 / (2 * (w : ℝ) * (e1 : ℝ)) := by
          intro hx
          by_cases hg : IsGood hx
          · simp only [hg, not_true_eq_false, ↓reduceIte, zero_add]
            exact hgood_err hx hg
          · simp only [hg, not_false_eq_true, ↓reduceIte]
            have hb1 :
                |prgBitExp Y_fn (fun y => (restrictFunc F.eval (ρ_of hx))
                    (xorAssign y (X_fn hx.2))) -
                  unifBitExp (fun y => (restrictFunc F.eval (ρ_of hx))
                    (xorAssign y (X_fn hx.2)))| ≤ 1 := by
              rw [← distBitExp_prgPushDist]
              have h0 := distBitExp_bounds (prgPushDist_isProbDist Y_fn)
                (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2)))
              have h1 := unifBitExp_bounds
                (fun y => (restrictFunc F.eval (ρ_of hx)) (xorAssign y (X_fn hx.2)))
              rw [abs_le]
              exact ⟨by linarith, by linarith⟩
            have hpos : (0 : ℝ) ≤ 1 / (2 * (w : ℝ) * (e1 : ℝ)) := by positivity
            linarith
        calc
          |(1 / (2 ^ (sH + sX) : ℝ)) * ∑ hx : Assignment sH × Assignment sX, _|
            = (1 / (2 ^ (sH + sX) : ℝ)) * |∑ hx : Assignment sH × Assignment sX, _| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (1 / (2 ^ (sH + sX) : ℝ)) *
                ∑ hx : Assignment sH × Assignment sX, |_ - _| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (2 ^ (sH + sX) : ℝ)) *
                ∑ hx : Assignment sH × Assignment sX,
                  ((if ¬IsGood hx then (1 : ℝ) else 0) + 1 / (2 * (w : ℝ) * (e1 : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun hx _ => hpt_hx hx) (by positivity)
          _ = ((Finset.univ.filter fun hx : Assignment sH × Assignment sX => ¬IsGood hx).card : ℝ) /
                (2 ^ (sH + sX) : ℝ) +
              1 / (2 * (w : ℝ) * (e1 : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                mul_one, Finset.sum_const, Finset.card_univ]
              simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool, nsmul_eq_mul]
              have hHX_ne : (2 ^ (sH + sX) : ℝ) ≠ 0 := by positivity
              push_cast
              rw [← pow_add]
              field_simp [hHX_ne]
          _ ≤ 1 / (2 * (w : ℝ) * (e1 : ℝ)) + 1 / (2 * (w : ℝ) * (e1 : ℝ)) :=
              add_le_add hbad_frac le_rfl
          _ = 1 / ((w : ℝ) * (e1 : ℝ)) := by ring
      rw [hdiff_bg, abs_mul, abs_of_nonneg (by positivity)]
      have hBg_pos : (0 : ℝ) < (Fintype.card BgType : ℝ) := by exact_mod_cast Fintype.card_pos
      calc
        (1 / (Fintype.card BgType : ℝ)) * |∑ bg : BgType, _|
          ≤ (1 / (Fintype.card BgType : ℝ)) * ∑ bg : BgType, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (Fintype.card BgType : ℝ)) *
              ∑ _bg : BgType, (1 / ((w : ℝ) * (e1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun bg _ => hper_bg_bound bg)
              (by positivity)
        _ = 1 / ((w : ℝ) * (e1 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hBg_pos.ne']
    have hhyb := hybrid_distBitExp_bound w D_hyb F.eval
    rw [hD0_eq, hDlast_eq] at hhyb
    have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (by norm_num)
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
    calc
      |prgBitExp (layeredPRG base (m + 1) n S k M_D V_max epsInv) F.eval - unifBitExp F.eval|
        ≤ ∑ u : Fin w, |distBitExp (D_hyb u.castSucc) F.eval - distBitExp (D_hyb u.succ) F.eval| :=
          hhyb
      _ ≤ ∑ _u : Fin w, (1 / ((w : ℝ) * (e1 : ℝ))) :=
          Finset.sum_le_sum fun u _ => hstep_bound u
      _ = 1 / ((e1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hw_pos.ne']

/-! ### Headline Generators: `lyuFaninAC0PRG`, `lyuAC0PRG`, and `lyuUncondAC0PRG` -/

/-- Seed length for Lyu's bottom-fan-in-`k` $\mathsf{AC}^0$ PRG (Theorem 4). -/
@[expose] def lyuFaninAC0PRGSeedLen (base : CNFPRGProvider)
    (n M d k epsInv : ℕ) : ℕ :=
  layeredPRGSeedLen base d n (max 1 M) (max 1 k) (max 1 M) (max 1 M) (max 1 epsInv)

/-- Expansion of `lyuFaninAC0PRGSeedLen` into `layeredPRGSeedLen`. -/
theorem lyuFaninAC0PRGSeedLen_eq (base : CNFPRGProvider) (n M d k epsInv : ℕ) :
    lyuFaninAC0PRGSeedLen base n M d k epsInv =
      layeredPRGSeedLen base d n (max 1 M) (max 1 k) (max 1 M) (max 1 M) (max 1 epsInv) := rfl

/-- **Lyu's Bottom-Fan-In-`k` $\mathsf{AC}^0$ PRG (Theorem 4)**:
given any `CNFPRGProvider`, fools `d`-layer alternating formulas above width-`k` bottom DNFs of
size `≤ M` to error `1 / max 1 epsInv`. -/
@[expose] noncomputable def lyuFaninAC0PRG (base : CNFPRGProvider) (n M d k epsInv : ℕ) :
    Assignment (lyuFaninAC0PRGSeedLen base n M d k epsInv) → Assignment n :=
  layeredPRG base d n (max 1 M) (max 1 k) (max 1 M) (max 1 M) (max 1 epsInv)

/-- Correctness of `lyuFaninAC0PRG` (Theorem 4). -/
theorem lyuFaninAC0PRG_spec (base : CNFPRGProvider) (hbase : base.IsValid)
    (n M d k epsInv : ℕ) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuFaninAC0PRG base n M d k epsInv)
      {f : BoolFunc n | ∃ F : LayeredFormula n d,
        F.nodeCount ≤ max 1 M ∧
        (∀ G ∈ F.bottomDNFs, G.WidthAtMost (max 1 k) ∧ G.length ≤ max 1 M) ∧
        (layeredActiveVars F).card ≤ max 1 M ∧
        F.eval = f}
      (1 / (epsInv : ℝ)) := by
  have hf := layeredPRG_fools base hbase d n (max 1 M) (max 1 k) (max 1 M) (max 1 M) (max 1 epsInv)
  have hmM : max 1 (max 1 M) = max 1 M := max_eq_right (le_max_left 1 M)
  have hmk : max 1 (max 1 k) = max 1 k := max_eq_right (le_max_left 1 k)
  have hme : max 1 (max 1 epsInv) = max 1 epsInv := max_eq_right (le_max_left 1 epsInv)
  simp_rw [hmM, hmk, hme] at hf
  have he_eq : (1 / ((max 1 epsInv : ℕ) : ℝ)) = 1 / (epsInv : ℝ) := by
    rw [max_eq_right heps1]
  rw [he_eq] at hf
  exact hf

/-- **Lyu's $\mathsf{AC}^0$ PRG Seed Length (Theorem 1)**:
for `d ≤ 2` invokes `base` directly on `≤ max 2 M`-clause CNFs; for `d = r + 3` (`d ≥ 3`) flattens
`AC0Formula n (r + 3)` via `ac0ToLayered (r + 2)` (`k = 1` at the bottom) and invokes
`layeredPRG`. -/
@[expose] def lyuAC0PRGSeedLen (base : CNFPRGProvider) (n M d epsInv : ℕ) : ℕ :=
  match d with
  | 0 => base.seedLen n (max 2 M) (max 1 epsInv)
  | 1 => base.seedLen n (max 2 M) (max 1 epsInv)
  | 2 => base.seedLen n (max 2 M) (max 1 epsInv)
  | r + 3 => layeredPRGSeedLen base (r + 2) n (max 1 M) 1 (max 1 M) (max 1 M) (max 1 epsInv)

/-- Depth-`2` seed length of `lyuAC0PRG`. -/
@[simp] theorem lyuAC0PRGSeedLen_two (base : CNFPRGProvider) (n M epsInv : ℕ) :
    lyuAC0PRGSeedLen base n M 2 epsInv = base.seedLen n (max 2 M) (max 1 epsInv) := rfl

/-- Depth-`r + 3` seed length of `lyuAC0PRG`. -/
theorem lyuAC0PRGSeedLen_add_three (base : CNFPRGProvider) (n M r epsInv : ℕ) :
    lyuAC0PRGSeedLen base n M (r + 3) epsInv =
      layeredPRGSeedLen base (r + 2) n (max 1 M) 1 (max 1 M) (max 1 M) (max 1 epsInv) := rfl

/-- **Lyu's $\mathsf{AC}^0$ Pseudorandom Generator (Theorem 1)** over `AC0Formula n d`. -/
@[expose] noncomputable def lyuAC0PRG (base : CNFPRGProvider) :
    (n M d epsInv : ℕ) → Assignment (lyuAC0PRGSeedLen base n M d epsInv) → Assignment n
  | n, M, 0, epsInv => base.gen n (max 2 M) (max 1 epsInv)
  | n, M, 1, epsInv => base.gen n (max 2 M) (max 1 epsInv)
  | n, M, 2, epsInv => base.gen n (max 2 M) (max 1 epsInv)
  | n, M, r + 3, epsInv =>
    layeredPRG base (r + 2) n (max 1 M) 1 (max 1 M) (max 1 M) (max 1 epsInv)

/-- **Correctness of `lyuAC0PRG` (Theorem 1)**:
for any valid `base : CNFPRGProvider`, `lyuAC0PRG base n M d epsInv` `(1 / epsInv)`-fools every
depth-`d` `AC0Formula n d` of size `≤ M`. -/
theorem lyuAC0PRG_spec (base : CNFPRGProvider) (hbase : base.IsValid)
    (n M d epsInv : ℕ) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuAC0PRG base n M d epsInv)
      {f : BoolFunc n | ∃ F : AC0Formula n d, F.size ≤ M ∧ F.eval = f}
      (1 / (epsInv : ℝ)) := by
  have he_eq : (1 / ((max 1 epsInv : ℕ) : ℝ)) = 1 / (epsInv : ℝ) := by
    rw [max_eq_right heps1]
  have hfool_signed_cnf : ∀ (C : CNF n) (isNeg : Bool),
      C.length ≤ max 2 M →
      |prgBitExp (base.gen n (max 2 M) (max 1 epsInv))
          (fun x => if isNeg then !(Cslib.Logic.PL.CNF.eval x C) else Cslib.Logic.PL.CNF.eval x C) -
        unifBitExp
          (fun x => if isNeg then !(Cslib.Logic.PL.CNF.eval x C)
            else Cslib.Logic.PL.CNF.eval x C)| ≤
      1 / (epsInv : ℝ) := by
    intro C isNeg hClen
    have hf0 := hbase n (max 2 M) (max 1 epsInv) (le_max_left 1 epsInv)
      (fun x => Cslib.Logic.PL.CNF.eval x C) ⟨C, hClen, rfl⟩
    rw [he_eq] at hf0
    cases isNeg
    · simpa using hf0
    · simpa [abs_prgBitExp_not] using hf0
  rcases d with _ | _ | _ | r
  · intro f hf
    rcases hf with ⟨F, _, hFeval⟩
    subst hFeval
    let C := widthOneDNFToCNF (baseToDNF1 F)
    have hClen : C.length ≤ max 2 M := le_trans (widthOneDNFToCNF_length_le _) (by omega)
    have hev : F.eval = fun x => Cslib.Logic.PL.CNF.eval x C := funext fun x => by
      have hc : Cslib.Logic.PL.CNF.eval x C = Cslib.Logic.PL.DNF.eval x (baseToDNF1 F) :=
        widthOneDNFToCNF_eval (widthAtMost_baseToDNF1 F) x
      have hb : Cslib.Logic.PL.DNF.eval x (baseToDNF1 F) = AC0Base.eval F x := eval_baseToDNF1 F x
      exact (hb.symm.trans hc.symm)
    rw [hev]
    exact hfool_signed_cnf C false hClen
  · intro f hf
    rcases hf with ⟨F, _, hFeval⟩
    subst hFeval
    obtain ⟨heval_L, _, hw_L⟩ := ac0ToLayered_spec 0 F
    let res := ac0ToLayered 0 F
    let D0 : DNF n := res.2
    let C := widthOneDNFToCNF D0
    have hClen : C.length ≤ max 2 M := le_trans (widthOneDNFToCNF_length_le _) (by omega)
    have hD0_w : D0.WidthAtMost 1 := hw_L D0 (List.mem_singleton_self D0)
    have hev : F.eval = fun x =>
        if res.1 then !(Cslib.Logic.PL.CNF.eval x C) else Cslib.Logic.PL.CNF.eval x C :=
      funext fun x => by
        have hl : F.eval x =
            if res.1 then !(Cslib.Logic.PL.DNF.eval x D0) else Cslib.Logic.PL.DNF.eval x D0 :=
          heval_L x
        have hc : Cslib.Logic.PL.CNF.eval x C = Cslib.Logic.PL.DNF.eval x D0 :=
          widthOneDNFToCNF_eval hD0_w x
        rw [hl, hc]
    rw [hev]
    exact hfool_signed_cnf C res.1 hClen
  · intro f hf
    rcases hf with ⟨F, hFsize, hFeval⟩
    subst hFeval
    obtain ⟨heval_L, hcnt_L, hw_L⟩ := ac0ToLayered_spec 1 F
    let res := ac0ToLayered 1 F
    obtain ⟨heval_C, hlen_C⟩ := layeredOneWidthOneToCNF_spec res.2 hw_L
    let cRes := layeredOneWidthOneToCNF res.2
    have hClen : cRes.2.length ≤ max 2 M := by
      have h1 : res.2.nodeCount ≤ M :=
        le_trans hcnt_L (le_trans (AC0Formula.leafSize_le_size F) hFsize)
      have h2 : cRes.2.length ≤ res.2.nodeCount := hlen_C
      omega
    have hev : F.eval =
        fun x => if xor res.1 cRes.1 then !(Cslib.Logic.PL.CNF.eval x cRes.2)
          else Cslib.Logic.PL.CNF.eval x cRes.2 :=
      funext fun x => by
        have hl := heval_L x
        have hc := heval_C x
        dsimp only [res, cRes] at hl hc ⊢
        rw [hl, hc]
        cases (ac0ToLayered 1 F).1 <;>
          cases (layeredOneWidthOneToCNF (ac0ToLayered 1 F).2).1 <;> simp
    rw [hev]
    exact hfool_signed_cnf cRes.2 (xor res.1 cRes.1) hClen
  · intro f hf
    rcases hf with ⟨F, hFsize, hFeval⟩
    subst hFeval
    obtain ⟨heval_L, hcnt_L, hw_L⟩ := ac0ToLayered_spec (r + 2) F
    have hsum_L := ac0ToLayered_bottom_length_sum_le (r + 2) F
    let res := ac0ToLayered (r + 2) F
    have hleaf_le_M : AC0Formula.leafSize F ≤ M := le_trans (AC0Formula.leafSize_le_size F) hFsize
    have hcnt_M : res.2.nodeCount ≤ max 1 M :=
      le_trans hcnt_L (le_trans hleaf_le_M (le_max_right 1 M))
    have hbot_M : ∀ G ∈ res.2.bottomDNFs, G.WidthAtMost 1 ∧ G.length ≤ max 1 M := by
      intro G hG
      refine ⟨hw_L G hG, ?_⟩
      have hg_le : G.length ≤ ((res.2.bottomDNFs).map List.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨G, hG, rfl⟩)
      exact le_trans hg_le (le_trans hsum_L (le_trans hleaf_le_M (le_max_right 1 M)))
    have hact_M : (layeredActiveVars res.2).card ≤ max 1 M := by
      have h1 := card_layeredActiveVars_le_sum_leafCount res.2
      have h2 : ((res.2.bottomDNFs).map dnfLeafCount).sum ≤
          ((res.2.bottomDNFs).map List.length).sum := by
        have hall : ∀ l : List (DNF n), (∀ G ∈ l, G.WidthAtMost 1) →
            (l.map dnfLeafCount).sum ≤ (l.map List.length).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons G tl ihl =>
            simp only [List.map_cons, List.sum_cons]
            have hg1 : dnfLeafCount G ≤ G.length * 1 :=
              dnfLeafCount_le_mul (hl G List.mem_cons_self)
            have htl := ihl fun G' hG' => hl G' (List.mem_cons_of_mem G hG')
            omega
        exact hall res.2.bottomDNFs hw_L
      exact le_trans h1 (le_trans h2 (le_trans hsum_L (le_trans hleaf_le_M (le_max_right 1 M))))
    have hmM : max 1 (max 1 M) = max 1 M := max_eq_right (le_max_left 1 M)
    have hm1 : max 1 1 = 1 := rfl
    have hme : max 1 (max 1 epsInv) = max 1 epsInv := max_eq_right (le_max_left 1 epsInv)
    have hf0 := layeredPRG_fools base hbase (r + 2) n (max 1 M) 1 (max 1 M) (max 1 M) (max 1 epsInv)
      res.2.eval ⟨res.2, by rw [hmM]; exact hcnt_M,
        by rw [hm1, hmM]; exact hbot_M, by rw [hmM]; exact hact_M, rfl⟩
    rw [hme, he_eq] at hf0
    have hev : F.eval = fun x => if res.1 then !(res.2.eval x) else res.2.eval x :=
      funext heval_L
    rw [hev]
    dsimp only [lyuAC0PRG, lyuAC0PRGSeedLen]
    cases res.1
    · simpa using hf0
    · simpa [abs_prgBitExp_not] using hf0

/-- **Unconditional $\mathsf{AC}^0$ Pseudorandom Generator (Theorem 3 instantiation)**:
instantiates `lyuAC0PRG` with our provably valid `uncondPolarizedCNFPRG`, eliminating all
black-box CNF-PRG assumptions under standard Lean axioms. -/
@[expose] noncomputable def lyuUncondAC0PRG (n M d epsInv : ℕ) :
    Assignment (lyuAC0PRGSeedLen uncondPolarizedCNFPRG n M d epsInv) → Assignment n :=
  lyuAC0PRG uncondPolarizedCNFPRG n M d epsInv

/-- **Unconditional $\mathsf{AC}^0$ Fooling Theorem**:
`lyuUncondAC0PRG` `(1 / epsInv)`-fools every depth-`d` `AC0Formula n d` of size `≤ M`
unconditionally under standard Lean axioms. -/
theorem lyuUncondAC0PRG_spec (n M d epsInv : ℕ) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuUncondAC0PRG n M d epsInv)
      {f : BoolFunc n | ∃ F : AC0Formula n d, F.size ≤ M ∧ F.eval = f}
      (1 / (epsInv : ℝ)) :=
  lyuAC0PRG_spec uncondPolarizedCNFPRG uncondPolarizedCNFPRG_isValid n M d epsInv heps1

end Papers.arxiv_2301_10102
