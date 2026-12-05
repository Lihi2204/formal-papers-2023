module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14229.Basic
public import Papers.arxiv_2303_14229.Auxiliary
public import Papers.arxiv_2303_14229.Tessellation
public import Papers.arxiv_2303_14229.CubeWalk

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic Embedding Theorem for Balanced M-Trees

Formalizes the deterministic embedding theorem (`thm:deterministic`, Section 3.1) of *Sharp
threshold for embedding balanced spanning trees in random geometric graphs* (`arXiv:2303.14229`),
including the threshold asymptotics (`equa:treebound4`–`equa:nbvertices`), the cube-assignment
subroutines (`phiEquiv` and inductive cube walks), greedy point selection, `Claim lem:last
generations` (`claim_last_generations`), and the full spanning tree embedding
(`deterministic_embedding`), proved under standard Lean axioms.

## Main declarations

- `eventually_deterministic_thresholds`, `sum_levelCard_prefix_le`: asymptotic threshold bounds
  for `h ≥ h₀` and the prefix vertex-count bound (`equa:treebound4`–`equa:nbvertices`).
- `phiEquiv`, `branchProd`, `ancAtLevel`, `descCount`: cube-refinement bijection and balanced
  tree ancestor/descendant index arithmetic.
- `stepLayer`, `enlargedStarGraph`, `claim_last_generations`: cube-walk layer schedule,
  enlarged-box bipartite graph, and balanced star partition (`Claim lem:last generations`).
- `deterministic_embedding_balancedTree`, `card_eq_balancedTreeOrder_of_isBalancedTree`,
  `deterministic_embedding`: deterministic embedding theorem (`thm:deterministic`).

## Source correspondence

- `main.tex`: lines 620–647 (`thm:deterministic`,
  `equa:treebound4`–`equa:treebound6`), lines 693–727 (Subroutine 1 & Subroutine 2 setup),
  lines 964–975 (Subroutine 2 completion), and lines 991–1029 (`Claim lem:last generations`,
  Subroutine 3 via `cor:hall`, and subtree completion).

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph Finset
open scoped Topology

namespace Papers.arxiv_2303_14229

/-! ### 1. Threshold Asymptotics (`equa:treebound4`–`equa:nbvertices`) -/

section ThresholdAsymptotics

private theorem eventually_mul_pow_lt_exp {C α : ℝ} (hα : 0 < α) (p : ℕ) :
    ∀ᶠ h : ℕ in atTop, C * (h : ℝ) ^ p < Real.exp (α * (h : ℝ)) := by
  let c : ℝ := α ^ (p + 1) / ((p + 1).factorial : ℝ)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < c)).eventually_gt_atTop C]
    with h hh hC
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hfac := Real.pow_div_factorial_le_exp (α * (h : ℝ)) (by positivity) (p + 1)
  have heq : (α * (h : ℝ)) ^ (p + 1) / ((p + 1).factorial : ℝ) = (c * (h : ℝ)) * (h : ℝ) ^ p := by
    simp only [c]; rw [mul_pow, pow_succ]; ring
  exact (mul_lt_mul_of_pos_right hC (pow_pos hh_pos p)).trans_le (heq ▸ hfac)

private theorem pow_kParam_mul_le_const_mul {d h s : ℕ} {ε : ℝ} (hh : 1 ≤ h)
    (hs2 : 2 ≤ s) (hsh : s ≤ h) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (s : ℝ) ^ (kParam h s ε * d) ≤ (16 / ε) ^ d * (h : ℝ) ^ (3 * d) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hs_real : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsh
  have h216 : (2 : ℝ) / (1 + ε) ≤ 16 / ε := by rw [div_le_div_iff₀ (by linarith) hε0]; nlinarith
  have h1 : 2 * (s : ℝ) ^ 2 * (h : ℝ) / (1 + ε) ≤ (16 / ε) * (h : ℝ) ^ 3 :=
    (show 2 * (s : ℝ) ^ 2 * (h : ℝ) / (1 + ε) = (2 / (1 + ε)) * ((s : ℝ) ^ 2 * (h : ℝ)) by
      ring).trans_le ((mul_le_mul h216 (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hs_real 2) hh_pos.le)
        (by positivity) (by positivity)).trans_eq (by ring))
  have h2 : 16 * (s : ℝ) * (h : ℝ) / ε ≤ (16 / ε) * (h : ℝ) ^ 3 := by
    have hsh2 : (s : ℝ) ≤ (h : ℝ) ^ 2 :=
      hs_real.trans (le_self_pow₀ (by exact_mod_cast hh) (by omega))
    exact (show 16 * (s : ℝ) * (h : ℝ) / ε = (16 / ε) * ((s : ℝ) * (h : ℝ)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsh2 hh_pos.le)
        (by positivity)).trans_eq (by ring))
  have hbase : (s : ℝ) ^ kParam h s ε ≤ (16 / ε) * (h : ℝ) ^ 3 :=
    (pow_kParam_le hh hs2 hε0 hε1).trans (max_le h1 h2)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hbase d).trans_eq (by rw [mul_pow, ← pow_mul])

private theorem eventually_pow_neg_two_le_pow_neg_kParam_mul {d : ℕ} {M : ℕ → ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : IsLittleOHDivLog M) :
    ∀ᶠ h : ℕ in atTop, ∀ s : ℕ, 2 ≤ s → s ≤ M h →
      (2 : ℝ) ^ (-(ε * (h : ℝ) / 5)) ≤ (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) / 2 := by
  have hM_div : ∀ᶠ h : ℕ in atTop, (M h : ℝ) / (h : ℝ) ≤ 1 :=
    (tendsto_div_of_isLittleOHDivLog hM).eventually (eventually_le_nhds zero_lt_one)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 1, hM_div, eventually_mul_pow_lt_exp (C := 2 * (16 / ε) ^ d)
    (α := ε * Real.log 2 / 5) (by positivity) (3 * d)] with h hh hM1 hdom s hs2 hsM
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hMh : M h ≤ h := by exact_mod_cast (div_le_one hh_pos).mp hM1
  have hpow := pow_kParam_mul_le_const_mul (d := d) hh hs2 (hsM.trans hMh) hε0 hε1
  have h2rpow : (2 : ℝ) ^ (ε * (h : ℝ) / 5) = Real.exp ((ε * Real.log 2 / 5) * (h : ℝ)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
  have hmul : 2 * (s : ℝ) ^ (kParam h s ε * d) ≤ (2 : ℝ) ^ (ε * (h : ℝ) / 5) :=
    ((mul_le_mul_of_nonneg_left hpow zero_le_two).trans_eq (by ring)).trans
      (hdom.le.trans_eq h2rpow.symm)
  have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  rw [Real.rpow_neg zero_le_two, zpow_neg, zpow_natCast, inv_eq_one_div, inv_eq_one_div,
    div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem eventually_rpow_two_thirds_lt {d : ℕ} {M : ℕ → ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : IsLittleOHDivLog M) :
    ∀ᶠ h : ℕ in atTop, ∀ s N : ℕ, 2 ≤ s → s ≤ M h → 2 ^ h ≤ N →
      (N : ℝ) ^ ((2 : ℝ) / 3) < (s : ℝ) ^ (-((2 * kParam h s ε * d : ℕ) : ℤ)) * (N : ℝ) / 2 := by
  have hM_div : ∀ᶠ h : ℕ in atTop, (M h : ℝ) / (h : ℝ) ≤ 1 :=
    (tendsto_div_of_isLittleOHDivLog hM).eventually (eventually_le_nhds zero_lt_one)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 1, hM_div,
    eventually_mul_pow_lt_exp (C := 2 * (16 / ε) ^ (2 * d)) (α := Real.log 2 / 3)
      (by positivity) (6 * d)] with h hh hM1 hdom s N hs2 hsM hN
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hMh : M h ≤ h := by exact_mod_cast (div_le_one hh_pos).mp hM1
  have hpow := pow_kParam_mul_le_const_mul (d := d) hh hs2 (hsM.trans hMh) hε0 hε1
  have hpow2 : (s : ℝ) ^ (2 * kParam h s ε * d) ≤ (16 / ε) ^ (2 * d) * (h : ℝ) ^ (6 * d) := by
    rw [show 2 * kParam h s ε * d = kParam h s ε * d * 2 by ring, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hpow 2).trans_eq
      (by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1 <;> ring_nf)
  have hN_ge : ((2 ^ h : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hexp_eq : ((2 ^ h : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = Real.exp ((Real.log 2 / 3) * (h : ℝ)) := by
    rw [show ((2 ^ h : ℕ) : ℝ) = Real.exp ((h : ℝ) * Real.log 2) by
      push_cast; rw [Real.exp_nat_mul, Real.exp_log zero_lt_two], ← Real.exp_mul]; congr 1; ring
  have hlt_N13 : 2 * (s : ℝ) ^ (2 * kParam h s ε * d) < (N : ℝ) ^ ((1 : ℝ) / 3) :=
    ((mul_le_mul_of_nonneg_left hpow2 zero_le_two).trans_eq (by ring)).trans_lt
      (hdom.trans_le (hexp_eq ▸ Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)))
  have hsplit : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hmul := mul_lt_mul_of_pos_left (a := (N : ℝ) ^ ((2 : ℝ) / 3)) hlt_N13
    (Real.rpow_pos_of_pos hN_pos ((2 : ℝ) / 3))
  rw [hsplit] at hmul
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_mul_eq_mul_div, div_div,
    lt_div_iff₀ (by positivity)]
  linarith

/-- Combined threshold asymptotics (`equa:treebound4`–`equa:treebound7`): for `0 < d`,
`2 ≤ M(h) = o(h / log h)` (`h ≥ 1`), and `0 < ε < 1`, eventually in `h` all prefix, step-count,
and cube-discrepancy bounds hold uniformly for `2 ≤ s ≤ M h` and `N ≥ 2^h`. -/
theorem eventually_deterministic_thresholds {d : ℕ} (hd : 0 < d) {M : ℕ → ℕ}
    (hM_ge : ∀ h, 0 < h → 2 ≤ M h) (hM : IsLittleOHDivLog M) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∀ᶠ h : ℕ in atTop,
      1 ≤ h ∧ 4 ≤ mPrime d h M ε ∧ (mPrime d h M ε : ℝ) ≤ ε * (h : ℝ) / 20 ∧
      (∀ s : ℕ, 2 ≤ s →
        2 * (kParam h s ε : ℝ) ≤ ε * (h : ℝ) / 12 ∧
        (totalBlockWalkSteps d h s ε : ℝ) ≤ (1 - ε / 4) * (h : ℝ) ∧
        mPrime d h M ε + totalBlockWalkSteps d h s ε + 1 ≤ h) ∧
      (∀ s : ℕ, 2 ≤ s → s ≤ M h →
        (2 : ℝ) ^ (-(ε * (h : ℝ) / 5)) ≤ (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) / 2) ∧
      (∀ s N : ℕ, 2 ≤ s → s ≤ M h → 2 ^ h ≤ N →
        (N : ℝ) ^ ((2 : ℝ) / 3) <
          (s : ℝ) ^ (-((2 * kParam h s ε * d : ℕ) : ℤ)) * (N : ℝ) / 2) := by
  have hm_tend : Tendsto (fun h : ℕ ↦ (d : ℝ) * ((kParam h 2 ε : ℝ) * (M h : ℝ) / (h : ℝ)))
      atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_kParam_two_mul_div_atTop hε0 hε1 hM)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (5 / ε),
    hm_tend.eventually (eventually_lt_nhds (by positivity : 0 < ε / 20)),
    eventually_two_mul_kParam_le hε0 hε1, eventually_totalBlockWalkSteps_le hd hε0 hε1,
    eventually_pow_neg_two_le_pow_neg_kParam_mul (d := d) hε0 hε1 hM,
    eventually_rpow_two_thirds_lt (d := d) hε0 hε1 hM] with
    h hh h5 hmlt hk2 hwalk hpow hrpow
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hm_ge4 : 4 ≤ mPrime d h M ε := by
    rw [mPrime_def]; exact (by norm_num : 4 = 1 * 2 * 2) ▸
      Nat.mul_le_mul (Nat.mul_le_mul hd (two_le_kParam hh le_rfl hε0 hε1)) (hM_ge h hh)
  have hm_le : (mPrime d h M ε : ℝ) ≤ ε * (h : ℝ) / 20 := by
    have hdiv : (mPrime d h M ε : ℝ) / (h : ℝ) < ε / 20 := by
      rw [mPrime_def]; push_cast; simpa [mul_div_assoc, mul_assoc] using hmlt
    linarith [((div_lt_iff₀ hh_pos).mp hdiv).le]
  have h_eps_one : 1 ≤ ε * (h : ℝ) / 5 := by
    rw [le_div_iff₀ (by norm_num), one_mul]; exact (div_le_iff₀' hε0).mp h5
  refine ⟨hh, hm_ge4, hm_le, fun s hs2 ↦ ⟨hk2 s hs2, hwalk s hs2, ?_⟩, hpow, hrpow⟩
  exact_mod_cast (by push_cast; linarith [hwalk s hs2] :
    ((mPrime d h M ε + totalBlockWalkSteps d h s ε + 1 : ℕ) : ℝ) ≤ (h : ℝ))

/-- Prefix vertex-count bound (`equa:nbvertices`): for `m' + m + 1 ≤ h` and
`2^{-(ε h / 5)} ≤ s^{-k d} / 2`, the first `m' + m + 1` layers contain at most
`s^{-k d} |T| / 2` vertices. -/
theorem sum_levelCard_prefix_le {d h s : ℕ} {M : ℕ → ℕ} {ε : ℝ} {c : Fin h → ℕ+}
    (hc : ∀ i : Fin h, 2 ≤ (c i : ℕ))
    (hm'_le : (mPrime d h M ε : ℝ) ≤ ε * (h : ℝ) / 20)
    (hm_le : (totalBlockWalkSteps d h s ε : ℝ) ≤ (1 - ε / 4) * (h : ℝ))
    (hm_lt : mPrime d h M ε + totalBlockWalkSteps d h s ε + 1 ≤ h)
    (hpow : (2 : ℝ) ^ (-(ε * (h : ℝ) / 5)) ≤ (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) / 2) :
    (∑ i ∈ Finset.range (mPrime d h M ε + totalBlockWalkSteps d h s ε + 1),
        (levelCard h c i : ℝ)) ≤
      (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (balancedTreeOrder h c : ℝ) / 2 := by
  let L : ℕ := mPrime d h M ε + totalBlockWalkSteps d h s ε
  have hL_le : L ≤ h := by omega
  have hexp_ge : ε * (h : ℝ) / 5 ≤ ((h - L : ℕ) : ℝ) := by
    rw [Nat.cast_sub hL_le]; dsimp only [L]; push_cast; linarith
  have h2pow_le : (2 : ℝ) ^ (-(h - L : ℤ)) ≤ (2 : ℝ) ^ (-(ε * (h : ℝ) / 5)) := by
    rw [← Int.ofNat_sub hL_le, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) one_le_two (by push_cast; linarith)
  exact (sum_levelCard_le_two_rpow_neg_mul hc hL_le).trans
    ((mul_le_mul_of_nonneg_right (h2pow_le.trans hpow)
      (Nat.cast_nonneg (balancedTreeOrder h c))).trans_eq (by ring))

end ThresholdAsymptotics

/-! ### 2. Grid-Cube Refinement Equiv and Balanced Tree Ancestor Index -/

section GridAndTreeEquivs

/-- Coordinate refinement bijection `S_{ℓ-1} × {0, ..., s-1}^d ≃ S_ℓ` sending `(q, u)` to
`sigmaCube (ℓ - 1 < ℓ) q u`. -/
def phiEquiv (d s ℓ : ℕ) (hℓ : 0 < ℓ) (hs : 0 < s) :
    GridCube d s (ℓ - 1) × (Fin d → Fin s) ≃ GridCube d s ℓ where
  toFun p := sigmaCube (by omega : ℓ - 1 < ℓ) p.1 p.2
  invFun q :=
    (⟨fun r ↦ ⟨(q.coord r : ℕ) / s, Nat.div_lt_of_lt_mul
        (by simp [← pow_succ', Nat.sub_add_cancel hℓ])⟩⟩,
     fun r ↦ ⟨(q.coord r : ℕ) % s, Nat.mod_lt _ hs⟩)
  left_inv p := by
    rcases p with ⟨q, u⟩
    have hd : ℓ - (ℓ - 1) = 1 := by omega
    ext1
    · ext r; simp only [sigmaCube_coord, hd, pow_one, Nat.sub_self, Nat.zero_div, add_zero]
      rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt (u r).isLt, add_zero]
    · funext r; ext
      simp only [sigmaCube_coord, hd, pow_one, Nat.sub_self, Nat.zero_div, add_zero]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (u r).isLt]
  right_inv q := by
    have hd : ℓ - (ℓ - 1) = 1 := by omega
    ext r; simp only [sigmaCube_coord, hd, pow_one, Nat.sub_self, Nat.zero_div, add_zero]
    rw [mul_comm, Nat.div_add_mod]

/-- Definitional unfolding of `phiEquiv`. -/
theorem phiEquiv_def (d s ℓ : ℕ) (hℓ : 0 < ℓ) (hs : 0 < s)
    (p : GridCube d s (ℓ - 1) × (Fin d → Fin s)) :
    phiEquiv d s ℓ hℓ hs p = sigmaCube (by omega : ℓ - 1 < ℓ) p.1 p.2 := by rfl

/-- Evaluation of `phiEquiv` at `(q, u)`. -/
@[simp]
theorem phiEquiv_apply (d s ℓ : ℕ) (hℓ : 0 < ℓ) (hs : 0 < s)
    (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s) :
    phiEquiv d s ℓ hℓ hs (q, u) = sigmaCube (by omega : ℓ - 1 < ℓ) q u := by rfl

/-- `phiEquiv` agrees with `phiImage`. -/
theorem phiEquiv_eq_phiImage {d s ℓ : ℕ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s) :
    phiEquiv d s ℓ hℓ hs (q, u) = phiImage q u hℓ := by
  rw [phiEquiv_apply, phiImage_def]

/-- Every level-`0` cube in `GridCube d s 0` equals the unique root cube. -/
instance GridCube.instSubsingletonZero (d s : ℕ) : Subsingleton (GridCube d s 0) :=
  ⟨fun p q ↦ GridCube.ext (funext fun r ↦ Fin.ext (by
    have := (p.coord r).isLt; have := (q.coord r).isLt; simp only [pow_zero] at *; omega))⟩

/-- Product of branching factors `∏_{r = i}^{j-1} c_r` between levels `i` and `j`. -/
def branchProd {h : ℕ} (c : Fin h → ℕ+) (i j : ℕ) : ℕ :=
  ∏ r ∈ Finset.Ico i j, if hr : r < h then (c ⟨r, hr⟩ : ℕ) else 1

/-- Definitional unfolding of `branchProd`. -/
theorem branchProd_def {h : ℕ} (c : Fin h → ℕ+) (i j : ℕ) :
    branchProd c i j =
      ∏ r ∈ Finset.Ico i j, if hr : r < h then (c ⟨r, hr⟩ : ℕ) else 1 := by rfl

@[simp]
theorem branchProd_self {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) : branchProd c i i = 1 := by
  simp [branchProd_def]

theorem branchProd_pos {h : ℕ} (c : Fin h → ℕ+) (i j : ℕ) : 0 < branchProd c i j := by
  rw [branchProd_def]
  exact Finset.prod_pos fun r _ ↦ by split_ifs with hr; exacts [(c ⟨r, hr⟩).pos, zero_lt_one]

theorem branchProd_succ_right {h : ℕ} (c : Fin h → ℕ+) {i j : ℕ} (hij : i ≤ j)
    (hj : j < h) :
    branchProd c i (j + 1) = branchProd c i j * (c ⟨j, hj⟩ : ℕ) := by
  rw [branchProd_def, branchProd_def, Finset.prod_Ico_succ_top hij, dite_eq_left hj]

theorem branchProd_mul_branchProd {h : ℕ} (c : Fin h → ℕ+) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    branchProd c i j * branchProd c j k = branchProd c i k := by
  rw [branchProd_def, branchProd_def, branchProd_def]
  exact Finset.prod_Ico_consecutive _ hij hjk

theorem levelCard_eq_branchProd {h : ℕ} (c : Fin h → ℕ+) {i : ℕ} (hi : i ≤ h) :
    levelCard h c i = branchProd c 0 i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < h := Nat.lt_of_succ_le hi
    rw [levelCard_succ_of_lt hk, ih hk.le, branchProd_succ_right c (Nat.zero_le k) hk]

theorem levelCard_eq_mul_branchProd {h : ℕ} (c : Fin h → ℕ+) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ h) :
    levelCard h c j = levelCard h c i * branchProd c i j := by
  rw [levelCard_eq_branchProd c (hij.trans hj), levelCard_eq_branchProd c hj,
    ← branchProd_mul_branchProd c (Nat.zero_le i) hij]

theorem balancedTree_adj_div_branchProd {h : ℕ} {c : Fin h → ℕ+} {i : ℕ}
    {u v : BalancedTreeVertex h c} (hiu : i ≤ u.level.val) (huv : v.level.val = u.level.val + 1)
    (hadj : (balancedTree h c).Adj u v) :
    v.idx.val / branchProd c i v.level.val = u.idx.val / branchProd c i u.level.val := by
  have hu_lt : u.level.val < h := by have := v.level.isLt; omega
  have hdiv := (balancedTree_adj_of_succ huv).mp hadj
  rw [show branchProd c i v.level.val = branchProd c i u.level.val * (c ⟨u.level.val, hu_lt⟩ : ℕ)
    by rw [huv, branchProd_succ_right c hiu hu_lt], mul_comm, ← Nat.div_div_eq_div_mul, hdiv]

/-- Unique ancestor of `v` at level `i ≤ v.level.val` in `balancedTree h c`. -/
def ancAtLevel {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) (hi : i ≤ h)
    (v : BalancedTreeVertex h c) (hvi : i ≤ v.level.val) : BalancedTreeVertex h c :=
  ⟨⟨i, Nat.lt_succ_of_le hi⟩,
   ⟨v.idx.val / branchProd c i v.level.val, Nat.div_lt_of_lt_mul (by
      simpa [levelCard_eq_mul_branchProd c hvi (Nat.lt_succ_iff.mp v.level.isLt), mul_comm] using
        v.idx.isLt)⟩⟩

/-- Definitional unfolding of `ancAtLevel`. -/
theorem ancAtLevel_def {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) (hi : i ≤ h)
    (v : BalancedTreeVertex h c) (hvi : i ≤ v.level.val) :
    (ancAtLevel c i hi v hvi).level.val = i ∧
      (ancAtLevel c i hi v hvi).idx.val = v.idx.val / branchProd c i v.level.val :=
  ⟨rfl, rfl⟩

@[simp]
theorem ancAtLevel_level {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) (hi : i ≤ h)
    (v : BalancedTreeVertex h c) (hvi : i ≤ v.level.val) :
    (ancAtLevel c i hi v hvi).level = ⟨i, Nat.lt_succ_of_le hi⟩ := by rfl

@[simp]
theorem ancAtLevel_idx_val {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) (hi : i ≤ h)
    (v : BalancedTreeVertex h c) (hvi : i ≤ v.level.val) :
    (ancAtLevel c i hi v hvi).idx.val = v.idx.val / branchProd c i v.level.val := by rfl

theorem ancAtLevel_self {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) (hi : i ≤ h)
    (v : BalancedTreeVertex h c) (hvi : v.level.val = i) :
    ancAtLevel c i hi v (by omega) = v := by
  refine BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hvi.symm, ?_⟩; simp [hvi]

theorem ancAtLevel_adj_eq {h : ℕ} (c : Fin h → ℕ+) {i : ℕ} (hi : i ≤ h)
    {u v : BalancedTreeVertex h c} (hiu : i ≤ u.level.val) (huv : v.level.val = u.level.val + 1)
    (hadj : (balancedTree h c).Adj u v) :
    ancAtLevel c i hi v (by omega) = ancAtLevel c i hi u hiu :=
  BalancedTreeVertex.ext_iff_val.mpr ⟨rfl, balancedTree_adj_div_branchProd hiu huv hadj⟩

theorem card_filter_ancAtLevel_at_level {h : ℕ} (c : Fin h → ℕ+) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ h) (v₀ : BalancedTreeVertex h c) (hv₀ : v₀.level.val = i) :
    (Finset.univ.filter fun w : BalancedTreeVertex h c ↦
      w.level.val = j ∧ ∀ hw : i ≤ w.level.val, ancAtLevel c i (hij.trans hj) w hw = v₀).card =
      branchProd c i j := by
  have hB : 0 < branchProd c i j := branchProd_pos c i j
  have hcard : levelCard h c j = levelCard h c i * branchProd c i j :=
    levelCard_eq_mul_branchProd c hij hj
  have hlt_v₀ : v₀.idx.val < levelCard h c i := hv₀ ▸ v₀.idx.isLt
  let toW : Fin (branchProd c i j) → BalancedTreeVertex h c := fun r ↦
    ⟨⟨j, Nat.lt_succ_of_le hj⟩,
      ⟨v₀.idx.val * branchProd c i j + r.1, by rw [hcard]; nlinarith [r.isLt]⟩⟩
  refine (Finset.card_bij (fun r _ ↦ toW r) ?_ ?_ ?_).symm.trans (Finset.card_fin _)
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨rfl, fun hw ↦ BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hv₀.symm, ?_⟩⟩
    simp only [ancAtLevel_idx_val, toW, Fin.val_mk]
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt r.isLt, add_zero]
  · intro _ _ _ _ hr
    exact Fin.ext (by
      have := (BalancedTreeVertex.ext_iff_val.mp hr).2; dsimp only [toW] at this; omega)
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwj, hanc⟩
    have hidx : w.idx.val / branchProd c i j = v₀.idx.val := by
      have h1 := congrArg (fun x : BalancedTreeVertex h c ↦ x.idx.val) (hanc (by omega))
      rw [ancAtLevel_idx_val] at h1; rwa [← hwj]
    refine ⟨⟨w.idx.val % branchProd c i j, Nat.mod_lt _ hB⟩, Finset.mem_univ _,
      BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hwj.symm, by
        dsimp only [toW]; have hdm := Nat.div_add_mod w.idx.val (branchProd c i j)
        rw [hidx, mul_comm] at hdm; exact hdm⟩⟩

/-- Number of strict descendants of any vertex at level `i`: `∑_{j = i+1}^h branchProd c i j`. -/
def descCount (h : ℕ) (c : Fin h → ℕ+) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (i + 1) h, branchProd c i j

/-- Definitional unfolding of `descCount`. -/
theorem descCount_def (h : ℕ) (c : Fin h → ℕ+) (i : ℕ) :
    descCount h c i = ∑ j ∈ Finset.Icc (i + 1) h, branchProd c i j := by rfl

theorem sum_Icc_levelCard_eq_mul_descCount {h : ℕ} (c : Fin h → ℕ+) (i : ℕ) :
    ∑ j ∈ Finset.Icc (i + 1) h, levelCard h c j = levelCard h c i * descCount h c i := by
  rw [descCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj; exact levelCard_eq_mul_branchProd c (by omega) hj.2

theorem card_strict_descendants_eq {h : ℕ} (c : Fin h → ℕ+) {i : ℕ} (hi : i ≤ h)
    (v₀ : BalancedTreeVertex h c) (hv₀ : v₀.level.val = i) :
    (Finset.univ.filter fun w : BalancedTreeVertex h c ↦
      i < w.level.val ∧ ∀ hw : i ≤ w.level.val, ancAtLevel c i hi w hw = v₀).card =
      descCount h c i := by
  classical
  have hsplit :
      (Finset.univ.filter fun w : BalancedTreeVertex h c ↦
        i < w.level.val ∧ ∀ hw : i ≤ w.level.val, ancAtLevel c i hi w hw = v₀) =
      (Finset.Icc (i + 1) h).biUnion fun j ↦
        Finset.univ.filter fun w : BalancedTreeVertex h c ↦
          w.level.val = j ∧ ∀ hw : i ≤ w.level.val, ancAtLevel c i hi w hw = v₀ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨hlt, hanc⟩ ↦ ⟨w.level.val, ⟨hlt, Nat.lt_succ_iff.mp w.level.isLt⟩, rfl, hanc⟩,
      fun ⟨_, ⟨hj1, _⟩, rfl, hanc⟩ ↦ ⟨hj1, hanc⟩⟩
  rw [hsplit, Finset.card_biUnion]
  · rw [descCount_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; exact card_filter_ancAtLevel_at_level c (by omega) hj.2 v₀ hv₀
  · intro j₁ _ j₂ _ hjne
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      simp only [Finset.mem_filter] at hw₁ hw₂; exact hjne (hw₁.2.1.symm.trans hw₂.2.1)

private theorem card_level_balancedTreeVertex {h : ℕ} (c : Fin h → ℕ+) {i : ℕ} (hi : i ≤ h) :
    (Finset.univ.filter fun v : BalancedTreeVertex h c ↦ v.level.val = i).card =
      levelCard h c i := by
  refine (Finset.card_bij (fun v hv ↦ Fin.cast (congrArg (levelCard h c)
      (Finset.mem_filter.mp hv).2) v.idx) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans
    (Finset.card_fin _)
  · intro v₁ hv₁ v₂ hv₂ hcast
    exact BalancedTreeVertex.ext_iff_val.mpr
      ⟨Fin.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm),
        by simpa using congrArg Fin.val hcast⟩
  · intro idx _; exact ⟨⟨⟨i, Nat.lt_succ_of_le hi⟩, idx⟩, by simp, rfl⟩

theorem card_prefix_balancedTreeVertex {h : ℕ} (c : Fin h → ℕ+) {L : ℕ} (hL : L ≤ h) :
    (Finset.univ.filter fun v : BalancedTreeVertex h c ↦ v.level.val ≤ L).card =
      ∑ i ∈ Finset.range (L + 1), levelCard h c i := by
  have hsplit : (Finset.univ.filter fun v : BalancedTreeVertex h c ↦ v.level.val ≤ L) =
      (Finset.range (L + 1)).biUnion fun i ↦
        Finset.univ.filter fun v : BalancedTreeVertex h c ↦ v.level.val = i := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun hv ↦ ⟨v.level.val, by omega, rfl⟩, fun ⟨_, hi, hvi⟩ ↦ by omega⟩
  rw [hsplit, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦
      card_level_balancedTreeVertex c ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hL)
  · intro i₁ _ i₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

theorem balancedTreeOrder_sub_sum_range {h : ℕ} (c : Fin h → ℕ+) {L : ℕ} (hL : L ≤ h) :
    balancedTreeOrder h c - ∑ i ∈ Finset.range (L + 1), levelCard h c i =
      ∑ j ∈ Finset.Icc (L + 1) h, levelCard h c j := by
  rw [balancedTreeOrder_eq_sum_range]
  have hsplit : Finset.range (h + 1) = Finset.range (L + 1) ∪ Finset.Icc (L + 1) h := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Icc (L + 1) h) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
  rw [hsplit, Finset.sum_union hdisj, Nat.add_sub_cancel_left]

end GridAndTreeEquivs

/-! ### 3. Subroutines 1 & 2 Cube Assignment (`0..m'+m`) -/

section SubroutineOneTwo

/-- Layer index reached after block `r` (`0 ≤ r ≤ k - 1`): `m' + ∑_{j=1}^r blockWalkSteps j`. -/
noncomputable def stepLayer (d h s : ℕ) (ε : ℝ) (m' r : ℕ) : ℕ :=
  m' + ∑ j ∈ Finset.Ico 1 (r + 1), blockWalkSteps d h s ε j

/-- Definitional unfolding of `stepLayer`. -/
theorem stepLayer_def (d h s : ℕ) (ε : ℝ) (m' r : ℕ) :
    stepLayer d h s ε m' r = m' + ∑ j ∈ Finset.Ico 1 (r + 1), blockWalkSteps d h s ε j := by rfl

@[simp]
theorem stepLayer_zero (d h s : ℕ) (ε : ℝ) (m' : ℕ) : stepLayer d h s ε m' 0 = m' := by
  simp [stepLayer_def]

theorem stepLayer_succ (d h s : ℕ) (ε : ℝ) (m' r : ℕ) :
    stepLayer d h s ε m' (r + 1) =
      stepLayer d h s ε m' r + blockWalkSteps d h s ε (r + 1) := by
  rw [stepLayer_def, stepLayer_def, Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), add_assoc]

theorem stepLayer_mono (d h s : ℕ) (ε : ℝ) (m' : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    stepLayer d h s ε m' r₁ ≤ stepLayer d h s ε m' r₂ :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) m'

theorem stepLayer_k_sub_one (d h s : ℕ) (ε : ℝ) (m' : ℕ) (hk : 2 ≤ kParam h s ε) :
    stepLayer d h s ε m' (kParam h s ε - 1) = m' + totalBlockWalkSteps d h s ε := by
  rw [stepLayer_def, totalBlockWalkSteps_def, Nat.sub_add_cancel (by omega)]

private theorem exists_uniform_partition_map {α β : Type*} [Fintype β] [DecidableEq β]
    [Nonempty β] (S : Finset α) {m : ℕ} (hcard : S.card = m * Fintype.card β) :
    ∃ f : α → β, ∀ b : β, (S.filter fun x ↦ f x = b).card = m := by
  classical
  let e1 : ↥S ≃ Fin (m * Fintype.card β) := Fintype.equivFinOfCardEq (by simp [hcard])
  let e2 : Fin (m * Fintype.card β) ≃ Fin m × Fin (Fintype.card β) := finProdFinEquiv.symm
  let e3 : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let f : α → β := fun x ↦ if hx : x ∈ S then e3 (e2 (e1 ⟨x, hx⟩)).2 else Classical.arbitrary β
  refine ⟨f, fun b ↦ (Finset.card_bij (fun i _ ↦ (e1.symm (e2.symm (i, e3.symm b))).1)
    ?_ ?_ ?_).symm.trans (Finset.card_fin m)⟩
  · intro i _
    have hmem := (e1.symm (e2.symm (i, e3.symm b))).2
    simp only [Finset.mem_filter, hmem, true_and]; dsimp only [f]; rw [dite_eq_left hmem]
    simp [Subtype.coe_eta, Equiv.apply_symm_apply]
  · exact fun _ _ _ _ heq ↦
      congrArg Prod.fst (e2.symm.injective (e1.symm.injective (Subtype.ext heq)))
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hfx⟩
    dsimp only [f] at hfx; rw [dite_eq_left hxS] at hfx
    have hsnd : (e2 (e1 ⟨x, hxS⟩)).2 = e3.symm b := e3.injective (by simpa using hfx)
    refine ⟨(e2 (e1 ⟨x, hxS⟩)).1, Finset.mem_univ _, ?_⟩
    have hp : ((e2 (e1 ⟨x, hxS⟩)).1, e3.symm b) = e2 (e1 ⟨x, hxS⟩) := by ext <;> simp [hsnd]
    rw [hp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private def IsStepAssign {d h s : ℕ} {ε : ℝ} {c : Fin h → ℕ+} (m' r : ℕ)
    (hrk : r < kParam h s ε)
    (assign : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' r} →
      GridCube d s (kParam h s ε)) : Prop :=
  (∀ u v : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' r},
    v.1.level.val = u.1.level.val + 1 → (balancedTree h c).Adj u.1 v.1 →
    ∀ x ∈ (assign u).box, ∀ y ∈ (assign v).box, dist x y ≤ (1 + ε) * rStar d h) ∧
  (∀ v : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' r},
    v.1.level.val = stepLayer d h s ε m' r →
    ∃ p : GridCube d s r × (Fin d → Fin s), assign v = sigmaCube hrk p.1 p.2) ∧
  (∀ p : GridCube d s r × (Fin d → Fin s),
    (Finset.univ.filter fun v : {v : BalancedTreeVertex h c //
        v.level.val ≤ stepLayer d h s ε m' r} ↦
      v.1.level.val = stepLayer d h s ε m' r ∧ assign v = sigmaCube hrk p.1 p.2).card =
      levelCard h c (stepLayer d h s ε m' r) / s ^ ((r + 1) * d))

private theorem exists_subroutine1_assign {d h s : ℕ} {ε : ℝ} {c : Fin h → ℕ+} {m' : ℕ}
    (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε) (hε1 : ε < 1) (hm'_le_h : m' ≤ h)
    (hdvd : s ^ (kParam h s ε * d) ∣ levelCard h c m') :
    ∃ assign : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' 0} →
      GridCube d s (kParam h s ε),
      IsStepAssign m' 0 (by have := two_le_kParam hh hs hε0 hε1; omega) assign := by
  classical
  have hs_pos : 0 < s := by omega
  have hrk : 0 < kParam h s ε := by have := two_le_kParam hh hs hε0 hε1; omega
  have : Nonempty (Fin d → Fin s) := ⟨fun _ ↦ ⟨0, hs_pos⟩⟩
  have hsd_dvd : s ^ d ∣ levelCard h c m' :=
    (pow_dvd_pow s (Nat.le_mul_of_pos_left d hrk)).trans hdvd
  have hL0 : stepLayer d h s ε m' 0 = m' := stepLayer_zero d h s ε m'
  let Vm : Finset {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' 0} :=
    Finset.univ.filter fun v ↦ v.1.level.val = m'
  have hVm_card : Vm.card = (levelCard h c m' / s ^ d) * Fintype.card (Fin d → Fin s) := by
    have heq : Vm.card = levelCard h c m' := by
      rw [← card_level_balancedTreeVertex c hm'_le_h]
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, by rw [hL0, (Finset.mem_filter.mp hv).2]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
    rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel hsd_dvd]
  obtain ⟨uMap, huMap⟩ := exists_uniform_partition_map Vm hVm_card
  let qRoot : GridCube d s 0 := ⟨fun _ ↦ ⟨0, by simp⟩⟩
  let u₀ : Fin d → Fin s := fun _ ↦ ⟨0, hs_pos⟩
  let assign : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' 0} →
      GridCube d s (kParam h s ε) := fun v ↦
    if v.1.level.val = m' then sigmaCube hrk qRoot (uMap v) else sigmaCube hrk qRoot u₀
  refine ⟨assign, fun u v _ _ x hx y hy ↦ ?_, fun v hv ↦ ?_, fun ⟨q, u⟩ ↦ ?_⟩
  · have hdiam : ∀ a, ∃ u₁, assign a = sigmaCube hrk qRoot u₁ := fun a ↦ by
      dsimp only [assign]; split_ifs; exacts [⟨uMap a, rfl⟩, ⟨u₀, rfl⟩]
    obtain ⟨ua, hua⟩ := hdiam u; obtain ⟨ub, hub⟩ := hdiam v
    rw [hua] at hx; rw [hub] at hy
    exact (sigmaCube_diameter_bound hrk qRoot ua ub hx hy).trans
      (sqrt_mul_pow_one_sub_kParam_le d hh hs hε0)
  · have hv' : v.1.level.val = m' := hv.trans hL0
    refine ⟨(qRoot, uMap v), ?_⟩; dsimp only [assign]; rw [ite_eq_left hv']
  · have hq : q = qRoot := Subsingleton.elim q qRoot
    subst hq
    have hfilt : (Finset.univ.filter fun v : {v : BalancedTreeVertex h c //
          v.level.val ≤ stepLayer d h s ε m' 0} ↦
        v.1.level.val = stepLayer d h s ε m' 0 ∧ assign v = sigmaCube hrk qRoot u) =
        Vm.filter fun v ↦ uMap v = u := by
      ext v; simp only [Vm, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hv, hasgn⟩ ↦ ?_, fun ⟨hv', hu⟩ ↦ ⟨hv'.trans hL0.symm, ?_⟩⟩
      · have hv' : v.1.level.val = m' := hv.trans hL0
        dsimp only [assign] at hasgn; rw [ite_eq_left hv'] at hasgn
        exact ⟨hv', sigmaCube_injective_right hrk qRoot hasgn⟩
      · dsimp only [assign]; rw [ite_eq_left hv', hu]
    rw [hfilt, huMap u, hL0, zero_add, one_mul]

private theorem exists_subroutine2_step {d h s : ℕ} {ε : ℝ} {c : Fin h → ℕ+} {m' r : ℕ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (hdvd : ∀ i : ℕ, m' ≤ i → i ≤ h → s ^ (kParam h s ε * d) ∣ levelCard h c i)
    (hrk : r + 1 < kParam h s ε) (hrh : stepLayer d h s ε m' (r + 1) ≤ h)
    {assignPrev : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' r} →
      GridCube d s (kParam h s ε)}
    (hPrev : IsStepAssign m' r (by omega) assignPrev) :
    ∃ assignNext : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' (r + 1)} →
      GridCube d s (kParam h s ε), IsStepAssign m' (r + 1) hrk assignNext := by
  classical
  have hs_pos : 0 < s := by omega
  have hrk_prev : r < kParam h s ε := by omega
  have hrh_prev : stepLayer d h s ε m' r ≤ h :=
    (stepLayer_mono d h s ε m' (Nat.le_succ r)).trans hrh
  have : Nonempty (Fin d → Fin s) := ⟨fun _ ↦ ⟨0, hs_pos⟩⟩
  let L : ℕ := stepLayer d h s ε m' r
  let t : ℕ := blockWalkSteps d h s ε (r + 1)
  let L' : ℕ := stepLayer d h s ε m' (r + 1)
  have hL' : L' = L + t := stepLayer_succ d h s ε m' r
  have ht2 : 2 ≤ t := two_le_blockWalkSteps d h s ε (r + 1)
  have hL_lt_L' : L < L' := by rw [hL']; omega
  have hm'_L : m' ≤ L := by simpa using stepLayer_mono d h s ε m' (Nat.zero_le r)
  have hdvd_L : s ^ ((r + 2) * d) ∣ levelCard h c L :=
    (pow_dvd_pow s (Nat.mul_le_mul_right d hrk)).trans (hdvd L hm'_L hrh_prev)
  have hsd_dvd_Mr : s ^ d ∣ levelCard h c L / s ^ ((r + 1) * d) :=
    Nat.dvd_div_of_mul_dvd (by rwa [← pow_add, show (r + 1) * d + d = (r + 2) * d by ring])
  let Sp : GridCube d s r × (Fin d → Fin s) →
      Finset {v : BalancedTreeVertex h c // v.level.val ≤ L} := fun p ↦
    Finset.univ.filter fun v ↦ v.1.level.val = L ∧ assignPrev v = sigmaCube hrk_prev p.1 p.2
  have hsubMap : ∀ p, ∃ f : {v : BalancedTreeVertex h c // v.level.val ≤ L} → (Fin d → Fin s),
      ∀ u', (Sp p |>.filter fun v ↦ f v = u').card =
        (levelCard h c L / s ^ ((r + 1) * d)) / s ^ d := fun p ↦
    exists_uniform_partition_map (Sp p) (by
      rw [hPrev.2.2 p, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Nat.div_mul_cancel hsd_dvd_Mr])
  let subMap := fun p ↦ Classical.choose (hsubMap p)
  have hsubMap_spec : ∀ p u', (Sp p |>.filter fun v ↦ subMap p v = u').card =
      (levelCard h c L / s ^ ((r + 1) * d)) / s ^ d :=
    fun p u' ↦ Classical.choose_spec (hsubMap p) u'
  let walk := fun p : GridCube d s r × (Fin d → Fin s) ↦
    Classical.choose (exists_cubeWalk hd hh hs hε0 (by omega : 0 < r + 1) hrk p.1 p.2)
  have hwalk_spec (p : GridCube d s r × (Fin d → Fin s)) :=
    Classical.choose_spec (exists_cubeWalk hd hh hs hε0 (by omega : 0 < r + 1) hrk p.1 p.2)
  have hwalk0 (p) : walk p ⟨0, by omega⟩ = sigmaCube hrk_prev p.1 p.2 :=
    (Fin.ext (by simp) : (⟨0, by omega⟩ : Fin t) = 0) ▸ (hwalk_spec p).1
  let ancV (w : {w : BalancedTreeVertex h c // w.level.val ≤ L'}) (hw : L ≤ w.1.level.val) :
      {v : BalancedTreeVertex h c // v.level.val ≤ L} := ⟨ancAtLevel c L hrh_prev w.1 hw, by simp⟩
  let ancP (w : {w : BalancedTreeVertex h c // w.level.val ≤ L'}) (hw : L ≤ w.1.level.val) :
      GridCube d s r × (Fin d → Fin s) := Classical.choose (hPrev.2.1 (ancV w hw) rfl)
  have hancP_spec (w : {w : BalancedTreeVertex h c // w.level.val ≤ L'})
      (hw : L ≤ w.1.level.val) :
      assignPrev (ancV w hw) = sigmaCube hrk_prev (ancP w hw).1 (ancP w hw).2 :=
    Classical.choose_spec (hPrev.2.1 (ancV w hw) rfl)
  let assignNext : {w : BalancedTreeVertex h c // w.level.val ≤ L'} →
      GridCube d s (kParam h s ε) := fun w ↦
    if hw : w.1.level.val ≤ L then assignPrev ⟨w.1, hw⟩
    else if hlt : w.1.level.val < L' then
      walk (ancP w (by omega)) ⟨w.1.level.val - L, by omega⟩
    else sigmaCube hrk (phiImage (ancP w (by omega)).1 (ancP w (by omega)).2
      (by omega : 0 < r + 1)) (subMap (ancP w (by omega)) (ancV w (by omega)))
  have hassign_le (w : {w : BalancedTreeVertex h c // w.level.val ≤ L'})
      (hw : w.1.level.val ≤ L) : assignNext w = assignPrev ⟨w.1, hw⟩ := dite_eq_left hw
  have hassign_mid (w : {w : BalancedTreeVertex h c // w.level.val ≤ L'})
      (hw1 : ¬ w.1.level.val ≤ L) (hw2 : w.1.level.val < L') :
      assignNext w = walk (ancP w (by omega)) ⟨w.1.level.val - L, by omega⟩ := by
    dsimp only [assignNext]; rw [dite_eq_right hw1, dite_eq_left hw2]
  have hassign_end (w : {w : BalancedTreeVertex h c // w.level.val ≤ L'})
      (hw1 : ¬ w.1.level.val ≤ L) (hw2 : ¬ w.1.level.val < L') :
      assignNext w = sigmaCube hrk
        (phiImage (ancP w (by omega)).1 (ancP w (by omega)).2 (by omega : 0 < r + 1))
        (subMap (ancP w (by omega)) (ancV w (by omega))) := by
    dsimp only [assignNext]; rw [dite_eq_right hw1, dite_eq_right hw2]
  refine ⟨assignNext, fun u v huv hadj x hx y hy ↦ ?_, fun w hw ↦ ?_, fun ⟨q', u'⟩ ↦ ?_⟩
  · by_cases hvL : v.1.level.val ≤ L
    · have huL : u.1.level.val ≤ L := by omega
      rw [hassign_le u huL] at hx; rw [hassign_le v hvL] at hy
      exact hPrev.1 ⟨u.1, huL⟩ ⟨v.1, hvL⟩ huv hadj x hx y hy
    · have huL_ge : L ≤ u.1.level.val := by omega
      have hvL_ge : L ≤ v.1.level.val := by omega
      have hanc_eq : ancV v hvL_ge = ancV u huL_ge :=
        Subtype.ext (ancAtLevel_adj_eq c hrh_prev huL_ge huv hadj)
      have hP_eq : ancP v hvL_ge = ancP u huL_ge :=
        @sigmaCube_injective d s r (kParam h s ε) hrk_prev (_, _) (_, _)
          ((hanc_eq ▸ hancP_spec v hvL_ge).symm.trans (hancP_spec u huL_ge))
      have hv_le : v.1.level.val ≤ L + t := hL' ▸ v.2
      by_cases huL : u.1.level.val ≤ L
      · have huv_anc : ancV u huL_ge = ⟨u.1, huL⟩ :=
          Subtype.ext (ancAtLevel_self c L hrh_prev u.1 (by omega))
        have hwalk_u : assignNext u = walk (ancP u huL_ge) ⟨0, by omega⟩ := by
          rw [hassign_le u huL, hwalk0, ← hancP_spec u huL_ge, huv_anc]
        have hwalk_v : assignNext v = walk (ancP u huL_ge) ⟨1, by omega⟩ := by
          rw [hassign_mid v hvL (by omega), show ancP v (by omega) = ancP u huL_ge from hP_eq]
          exact congrArg (walk _) (Fin.ext (by simp; omega))
        exact cubeWalk_box_dist_le hd hh hs hε0 (hwalk_spec _).2.2 (i := 0) (by omega)
          (hwalk_u ▸ hx) (hwalk_v ▸ hy)
      · by_cases hv_lt : v.1.level.val < L'
        · have hwalk_u : assignNext u = walk (ancP u huL_ge) ⟨u.1.level.val - L, by omega⟩ :=
            hassign_mid u huL (by omega)
          have hwalk_v : assignNext v =
              walk (ancP u huL_ge) ⟨(u.1.level.val - L) + 1, by omega⟩ := by
            rw [hassign_mid v hvL hv_lt, show ancP v (by omega) = ancP u huL_ge from hP_eq]
            exact congrArg (walk _) (Fin.ext (by simp; omega))
          exact cubeWalk_box_dist_le hd hh hs hε0 (hwalk_spec _).2.2
            (i := u.1.level.val - L) (by omega) (hwalk_u ▸ hx) (hwalk_v ▸ hy)
        · have hwalk_u : assignNext u = walk (ancP u huL_ge) ⟨t - 1, by omega⟩ := by
            rw [hassign_mid u huL (by omega)]
            exact congrArg (walk _) (Fin.ext (by simp; omega))
          obtain ⟨uEnd, huEnd⟩ :=
            (mem_sigmaFinset_iff hrk _ _).mp (hwalk_spec (ancP u huL_ge)).2.1
          have hwalk_v : assignNext v =
              sigmaCube hrk (phiImage (ancP u huL_ge).1 (ancP u huL_ge).2
                (by omega : 0 < r + 1)) (subMap (ancP u huL_ge) (ancV u huL_ge)) := by
            rw [hassign_end v hvL hv_lt]
            simp only [show ∀ h, ancP v h = ancP u huL_ge from fun _ ↦ hP_eq,
              show ∀ h, ancV v h = ancV u huL_ge from fun _ ↦ hanc_eq]
          exact (sigmaCube_diameter_bound hrk
            (phiImage (ancP u huL_ge).1 (ancP u huL_ge).2 (by omega : 0 < r + 1)) uEnd _
            (by rw [hwalk_u] at hx; dsimp only [walk, t] at hx; rwa [← huEnd] at hx)
            (by rwa [hwalk_v] at hy)).trans (sqrt_mul_pow_one_sub_kParam_le d hh hs hε0)
  · change w.1.level.val = L' at hw
    rw [hassign_end w (by rw [hw]; omega) (by rw [hw]; exact lt_irrefl _)]
    exact ⟨(phiImage (ancP w (by omega)).1 (ancP w (by omega)).2 (by omega : 0 < r + 1),
      subMap (ancP w (by omega)) (ancV w (by omega))), rfl⟩
  · let p := (phiEquiv d s (r + 1) (by omega) hs_pos).symm q'
    have hphi_p : phiImage p.1 p.2 (by omega : 0 < r + 1) = q' := by
      rw [← phiEquiv_eq_phiImage (by omega) hs_pos]
      exact (phiEquiv d s (r + 1) (by omega) hs_pos).apply_symm_apply q'
    let Fw : Finset {w : BalancedTreeVertex h c // w.level.val ≤ L'} :=
      Finset.univ.filter fun w ↦ w.1.level.val = L' ∧ assignNext w = sigmaCube hrk q' u'
    let Fv : Finset {v : BalancedTreeVertex h c // v.level.val ≤ L} :=
      (Sp p).filter fun v ↦ subMap p v = u'
    let ancMap : {w : BalancedTreeVertex h c // w.level.val ≤ L'} →
        {v : BalancedTreeVertex h c // v.level.val ≤ L} := fun w ↦
      if hw : L ≤ w.1.level.val then ancV w hw else ⟨balancedTreeRoot h c, by simp⟩
    have hfiber_card : ∀ v ∈ Fv, (Fw.filter fun w ↦ ancMap w = v).card = branchProd c L L' := by
      intro v hv
      have hvSp := (Finset.mem_filter.mp hv).1
      have hvL : v.1.level.val = L := (Finset.mem_filter.mp hvSp).2.1
      have hveq : (Fw.filter fun w ↦ ancMap w = v).card =
          (Finset.univ.filter fun w : BalancedTreeVertex h c ↦
            w.level.val = L' ∧ ∀ hw : L ≤ w.level.val,
              ancAtLevel c L hrh_prev w hw = v.1).card := by
        refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro w hw
          simp only [Finset.mem_filter, Fw, Finset.mem_univ, true_and] at hw ⊢
          rcases hw with ⟨⟨hwL', _⟩, hancw⟩
          have hwge : L ≤ w.1.level.val := by omega
          dsimp only [ancMap] at hancw; rw [dite_eq_left hwge] at hancw
          exact ⟨hwL', fun _ ↦ congrArg Subtype.val hancw⟩
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, hwL', hancw⟩
          have hwle : w.level.val ≤ L' := hwL'.le
          have hwge : L ≤ w.level.val := by omega
          have hancv : ancV ⟨w, hwle⟩ hwge = v := Subtype.ext (hancw hwge)
          have hP_eq : ancP ⟨w, hwle⟩ hwge = p := by
            have h1 := hancP_spec ⟨w, hwle⟩ hwge; rw [hancv] at h1
            exact @sigmaCube_injective d s r (kParam h s ε) hrk_prev (_, _) (_, _)
              (h1.symm.trans (Finset.mem_filter.mp hvSp).2.2)
          refine ⟨⟨w, hwle⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fw]
          refine ⟨⟨hwL', ?_⟩, by dsimp only [ancMap]; rw [dite_eq_left hwge]; exact hancv⟩
          rw [hassign_end ⟨w, hwle⟩ (by change ¬ w.level.val ≤ L; rw [hwL']; omega)
            (by change ¬ w.level.val < L'; rw [hwL']; exact lt_irrefl _)]
          simp only [show ∀ h, ancP ⟨w, hwle⟩ h = p from fun _ ↦ hP_eq,
            show ∀ h, ancV ⟨w, hwle⟩ h = v from fun _ ↦ hancv, hphi_p,
            (Finset.mem_filter.mp hv).2]
      rw [hveq]; exact card_filter_ancAtLevel_at_level c (by omega : L ≤ L') hrh v.1 hvL
    have hFw_maps : Set.MapsTo ancMap ↑Fw ↑Fv := by
      intro w hw
      simp only [Finset.mem_coe, Fw, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hwL', hasgn⟩
      have hwge : L ≤ w.1.level.val := by omega
      rw [hassign_end w (by rw [hwL']; omega) (by rw [hwL']; exact lt_irrefl _)] at hasgn
      have hp_pair := @sigmaCube_injective d s (r + 1) (kParam h s ε) hrk (_, _) (_, _) hasgn
      have hP_eq : ancP w hwge = p := by
        have hphi_eq := congrArg Prod.fst hp_pair
        rw [← phiEquiv_eq_phiImage (by omega) hs_pos] at hphi_eq
        exact (phiEquiv d s (r + 1) (by omega) hs_pos).injective
          (hphi_eq.trans ((phiEquiv d s (r + 1) (by omega) hs_pos).apply_symm_apply q').symm)
      have hv_mem : ancV w hwge ∈ Sp p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hP_eq ▸ hancP_spec w hwge⟩
      simp only [Finset.mem_coe, Fv, Finset.mem_filter]
      dsimp only [ancMap]; rw [dite_eq_left hwge]
      exact ⟨hv_mem, hP_eq ▸ congrArg Prod.snd hp_pair⟩
    have hFw_card : Fw.card = Fv.card * branchProd c L L' :=
      (Finset.card_eq_sum_card_fiberwise hFw_maps).trans
        ((Finset.sum_congr rfl hfiber_card).trans (by simp))
    rw [hFw_card, hsubMap_spec p u', Nat.div_div_eq_div_mul, ← pow_add,
      show (r + 1) * d + d = (r + 2) * d by ring,
      levelCard_eq_mul_branchProd c (by omega : L ≤ L') hrh, Nat.div_mul_right_comm hdvd_L]

private theorem exists_subroutine12_cube_assign {d h s : ℕ} {ε : ℝ} {c : Fin h → ℕ+} {m' : ℕ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_lt : m' + totalBlockWalkSteps d h s ε + 1 ≤ h)
    (hdvd : ∀ i : ℕ, m' ≤ i → i ≤ h → s ^ (kParam h s ε * d) ∣ levelCard h c i) :
    ∃ assign : {v : BalancedTreeVertex h c // v.level.val ≤ m' + totalBlockWalkSteps d h s ε} →
        GridCube d s (kParam h s ε),
      (∀ u v : {v : BalancedTreeVertex h c // v.level.val ≤ m' + totalBlockWalkSteps d h s ε},
        v.1.level.val = u.1.level.val + 1 → (balancedTree h c).Adj u.1 v.1 →
        ∀ x ∈ (assign u).box, ∀ y ∈ (assign v).box, dist x y ≤ (1 + ε) * rStar d h) ∧
      (∀ q : GridCube d s (kParam h s ε),
        (Finset.univ.filter fun v : {v : BalancedTreeVertex h c //
            v.level.val ≤ m' + totalBlockWalkSteps d h s ε} ↦
          v.1.level.val = m' + totalBlockWalkSteps d h s ε ∧ assign v = q).card =
          levelCard h c (m' + totalBlockWalkSteps d h s ε) / s ^ (kParam h s ε * d)) := by
  have hk2 : 2 ≤ kParam h s ε := two_le_kParam hh hs hε0 hε1
  have hrec : ∀ r : ℕ, (hrk : r < kParam h s ε) → stepLayer d h s ε m' r ≤ h →
      ∃ assign : {v : BalancedTreeVertex h c // v.level.val ≤ stepLayer d h s ε m' r} →
        GridCube d s (kParam h s ε), IsStepAssign m' r hrk assign := by
    intro r; induction r with
    | zero =>
      intro _ _
      exact exists_subroutine1_assign hh hs hε0 hε1 (by omega) (hdvd m' le_rfl (by omega))
    | succ r ih =>
      intro hrk hrh
      obtain ⟨assignPrev, hPrev⟩ := ih (by omega)
        ((stepLayer_mono d h s ε m' (Nat.le_succ r)).trans hrh)
      exact exists_subroutine2_step hd hh hs hε0 hdvd hrk hrh hPrev
  have hrk : kParam h s ε - 1 < kParam h s ε := by omega
  have hstep_eq : stepLayer d h s ε m' (kParam h s ε - 1) =
      m' + totalBlockWalkSteps d h s ε := stepLayer_k_sub_one d h s ε m' hk2
  obtain ⟨assign₀, h0⟩ := hrec (kParam h s ε - 1) hrk (by omega)
  let assign : {v : BalancedTreeVertex h c // v.level.val ≤ m' + totalBlockWalkSteps d h s ε} →
      GridCube d s (kParam h s ε) := fun v ↦ assign₀ ⟨v.1, v.2.trans hstep_eq.symm.le⟩
  refine ⟨assign, fun u v huv hadj x hx y hy ↦
    h0.1 ⟨u.1, u.2.trans hstep_eq.symm.le⟩ ⟨v.1, v.2.trans hstep_eq.symm.le⟩
      huv hadj x hx y hy, fun q ↦ ?_⟩
  let p := (phiEquiv d s (kParam h s ε) (by omega) (by omega)).symm q
  have hp : sigmaCube hrk p.1 p.2 = q :=
    (phiEquiv d s (kParam h s ε) (by omega) (by omega)).apply_symm_apply q
  have hcard_eq :
      (Finset.univ.filter fun v : {v : BalancedTreeVertex h c //
          v.level.val ≤ m' + totalBlockWalkSteps d h s ε} ↦
        v.1.level.val = m' + totalBlockWalkSteps d h s ε ∧ assign v = q).card =
      (Finset.univ.filter fun v : {v : BalancedTreeVertex h c //
          v.level.val ≤ stepLayer d h s ε m' (kParam h s ε - 1)} ↦
        v.1.level.val = stepLayer d h s ε m' (kParam h s ε - 1) ∧
          assign₀ v = sigmaCube hrk p.1 p.2).card :=
    Finset.card_bij (fun v _ ↦ ⟨v.1, v.2.trans hstep_eq.symm.le⟩)
      (fun _ hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv.1.trans hstep_eq.symm, hv.2.trans hp.symm⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
      (fun v hv ↦ ⟨⟨v.1, v.2.trans hstep_eq.le⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv.1.trans hstep_eq, hv.2.trans hp⟩, rfl⟩)
  rw [hcard_eq, h0.2.2 p, hstep_eq, show kParam h s ε - 1 + 1 = kParam h s ε by omega]

end SubroutineOneTwo

/-! ### 4. Greedy Point Selection (`0..m'+m`) -/

section GreedyPointSelection

private theorem exists_inj_of_le_card {ι α : Type*} [Fintype ι]
    (f : ι → Finset α) (hcard : ∀ i : ι, Fintype.card ι ≤ (f i).card) :
    ∃ φ : ι → α, Function.Injective φ ∧ ∀ i : ι, φ i ∈ f i := by
  classical
  have hsub : ∀ s : Finset ι, ∃ φ : s → α, Function.Injective φ ∧ ∀ i : s, φ i ∈ f i.1 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun i ↦ (Finset.notMem_empty i.1 i.2).elim,
        fun i ↦ (Finset.notMem_empty i.1 i.2).elim, fun i ↦ (Finset.notMem_empty i.1 i.2).elim⟩
    | @insert a s ha ih =>
      rcases ih with ⟨φ, hφ_inj, hφ_mem⟩
      let used : Finset α := Finset.univ.image φ
      have hused_card : used.card ≤ s.card := (Finset.card_image_le).trans (by simp)
      have hs_lt : s.card < Fintype.card ι := by
        have hle := Finset.card_le_univ (insert a s); rw [Finset.card_insert_of_notMem ha] at hle
        omega
      have hlt : used.card < (f a).card := hused_card.trans_lt (hs_lt.trans_le (hcard a))
      obtain ⟨x, hx⟩ := (Finset.sdiff_nonempty (s := f a) (t := used)).mpr fun hsub ↦ by
        have := Finset.card_le_card hsub; omega
      rw [Finset.mem_sdiff] at hx
      let ψ : ↥(insert a s) → α := fun i ↦
        if hi : i.1 = a then x else φ ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
      refine ⟨ψ, fun i₁ i₂ h ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [ψ] at h
        by_cases h1 : i₁.1 = a <;> by_cases h2 : i₂.1 = a
        · exact Subtype.ext (h1.trans h2.symm)
        · rw [dite_eq_left h1, dite_eq_right h2] at h
          exact (hx.2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)).elim
        · rw [dite_eq_right h1, dite_eq_left h2] at h
          exact (hx.2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h⟩)).elim
        · rw [dite_eq_right h1, dite_eq_right h2] at h
          exact Subtype.ext (congrArg (fun z : ↥s ↦ z.1) (hφ_inj h))
      · dsimp only [ψ]; split_ifs with hi
        · rw [hi]; exact hx.1
        · exact hφ_mem _
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := hsub Finset.univ
  exact ⟨fun i ↦ φ ⟨i, Finset.mem_univ i⟩,
    fun _ _ h ↦ congrArg (fun z : ↥(Finset.univ : Finset ι) ↦ z.1) (hφ_inj h),
    fun i ↦ hφ_mem ⟨i, Finset.mem_univ i⟩⟩

end GreedyPointSelection

/-! ### 5. `Claim lem:last generations` and Completion (`thm:deterministic`) -/

section LastGenerationsAndMain

/-- Auxiliary bipartite graph `Γ` on `GridCube d s k ⊕ EuclideanSpace ℝ (Fin d)` connecting
`q : GridCube d s k` to `x` whenever `x ∈ enlargedBox q`. -/
def enlargedStarGraph (d s k : ℕ) :
    SimpleGraph (GridCube d s k ⊕ EuclideanSpace ℝ (Fin d)) where
  Adj u v := match u, v with
    | Sum.inl q, Sum.inr x => x ∈ enlargedBox q
    | Sum.inr x, Sum.inl q => x ∈ enlargedBox q
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

/-- Definitional unfolding of `enlargedStarGraph`. -/
theorem enlargedStarGraph_def (d s k : ℕ) :
    enlargedStarGraph d s k =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl q, Sum.inr x => x ∈ enlargedBox q
          | Sum.inr x, Sum.inl q => x ∈ enlargedBox q
          | _, _ => False
        symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
        loopless := ⟨by rintro (_ | _) h <;> exact h⟩ } := by rfl

@[simp]
theorem enlargedStarGraph_adj_inl_inr (d s k : ℕ) (q : GridCube d s k)
    (x : EuclideanSpace ℝ (Fin d)) :
    (enlargedStarGraph d s k).Adj (Sum.inl q) (Sum.inr x) ↔ x ∈ enlargedBox q := by rfl

@[simp]
theorem enlargedStarGraph_adj_inr_inl (d s k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (q : GridCube d s k) :
    (enlargedStarGraph d s k).Adj (Sum.inr x) (Sum.inl q) ↔ x ∈ enlargedBox q := by rfl

/-- **`Claim lem:last generations`**: under the point-count, boundary, and remainder-divisibility
conditions, the bipartite graph `enlargedStarGraph d s k` admits a balanced `a`-star partition
of `unseen.image Sum.inr` with centers in `Finset.univ.image Sum.inl`, where
`a = unseen.card / s ^ (k * d)`. -/
theorem claim_last_generations {d s k : ℕ} (hs : 0 < s)
    {X unseen : Finset (EuclideanSpace ℝ (Fin d))} (hunseen : unseen ⊆ X)
    (hdvd : s ^ (k * d) ∣ unseen.card)
    (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCubeEucl d)
    (hX_bd : (X : Set (EuclideanSpace ℝ (Fin d))) ∩ tessellationBoundary d s k = ∅)
    (hX_count : ∀ q : GridCube d s k,
      |((q.toFinset X).card : ℝ) - (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ)| ≤
        (X.card : ℝ) ^ ((2 : ℝ) / 3))
    (hseen_le : ((X \ unseen).card : ℝ) ≤ (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2)
    (hdev_lt : (X.card : ℝ) ^ ((2 : ℝ) / 3) <
      (s : ℝ) ^ (-((2 * k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2) :
    (unseen.card / s ^ (k * d)) * s ^ (k * d) = unseen.card ∧
      ∃ part : ↥(Finset.univ.image (Sum.inl :
            GridCube d s k → GridCube d s k ⊕ EuclideanSpace ℝ (Fin d))) →
          Finset ↥(unseen.image (Sum.inr :
            EuclideanSpace ℝ (Fin d) → GridCube d s k ⊕ EuclideanSpace ℝ (Fin d))),
        IsKStarPartition (enlargedStarGraph d s k)
          (Finset.univ.image Sum.inl) (unseen.image Sum.inr)
          (unseen.card / s ^ (k * d)) part := by
  classical
  have ha_mul : (unseen.card / s ^ (k * d)) * s ^ (k * d) = unseen.card :=
    Nat.div_mul_cancel hdvd
  refine ⟨ha_mul, ?_⟩
  let A : Finset (GridCube d s k ⊕ EuclideanSpace ℝ (Fin d)) := Finset.univ.image Sum.inl
  let B : Finset (GridCube d s k ⊕ EuclideanSpace ℝ (Fin d)) := unseen.image Sum.inr
  let a : ℕ := unseen.card / s ^ (k * d)
  have hA_card : A.card = s ^ (k * d) := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, card_gridCube]
  have hB_card : B.card = unseen.card := Finset.card_image_of_injective _ Sum.inr_injective
  have hcard : a * A.card = B.card := by rw [hA_card, hB_card, ha_mul]
  rw [hall_star_partition_iff (enlargedStarGraph d s k) hcard]
  intro S hSA
  let S₀ : Finset (GridCube d s k) := Finset.univ.filter fun q ↦ Sum.inl q ∈ S
  have hS_eq : S = S₀.image Sum.inl := by
    ext u; simp only [Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ by rcases Finset.mem_image.mp (hSA hu) with ⟨q, _, rfl⟩; exact ⟨q, hu, rfl⟩,
      fun ⟨_, hq, hqu⟩ ↦ hqu ▸ hq⟩
  have hS_card : S.card = S₀.card := by
    rw [hS_eq, Finset.card_image_of_injective _ Sum.inl_injective]
  let N_S := S.biUnion fun u ↦ B.filter fun b ↦ (enlargedStarGraph d s k).Adj u b
  by_cases hS0_empty : S₀ = ∅
  · rw [hS_card, hS0_empty, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  · by_cases hS0_univ : S₀ = Finset.univ
    · have hN_eq : N_S = B := Finset.Subset.antisymm
        (fun _ hb ↦ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hb).choose_spec.2).1)
        (fun b hb ↦ by
          rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
          obtain ⟨q, hqx⟩ := exists_mem_box_of_mem_unitCube hs (hX_sub (hunseen hx))
          exact Finset.mem_biUnion.mpr ⟨Sum.inl q,
            hS_eq ▸ hS0_univ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q),
            Finset.mem_filter.mpr ⟨hb, (enlargedStarGraph_adj_inl_inr d s k q x).mpr
              (box_subset_enlargedBox hs q hqx)⟩⟩)
      change a * S.card ≤ N_S.card
      rw [hN_eq, hS_card, hS0_univ, Finset.card_univ, card_gridCube, ← hA_card, hcard]
    · obtain ⟨q₀, hq₀, p₀, hp₀, hadj⟩ :=
        exists_adj_cube_not_mem (Finset.nonempty_iff_ne_empty.mpr hS0_empty) hS0_univ
      let T : Finset (GridCube d s k) := insert p₀ S₀
      have hT_card : T.card = S₀.card + 1 := Finset.card_insert_of_notMem hp₀
      let U : Finset (EuclideanSpace ℝ (Fin d)) := T.biUnion fun q ↦ q.toFinset X
      have hU_sub : U ⊆ X := fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩; exact (q.toFinset_subset X) hxq
      have hN_sub : (U ∩ unseen).image Sum.inr ⊆ N_S := fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
        rw [Finset.mem_inter] at hx
        rcases Finset.mem_biUnion.mp hx.1 with ⟨q, hqT, hxq⟩
        rw [GridCube.mem_toFinset_iff] at hxq
        suffices hq' : ∃ q' ∈ S₀, x ∈ enlargedBox q' by
          rcases hq' with ⟨q', hq', hqx'⟩
          exact Finset.mem_biUnion.mpr ⟨Sum.inl q', hS_eq ▸ Finset.mem_image_of_mem _ hq',
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx.2,
              (enlargedStarGraph_adj_inl_inr d s k q' x).mpr hqx'⟩⟩
        rcases Finset.mem_insert.mp hqT with rfl | hqS
        exacts [⟨q₀, hq₀, box_subset_enlargedBox_of_adj hs hadj hxq.2⟩,
          ⟨q, hqS, box_subset_enlargedBox hs q hxq.2⟩]
      have hcard_le : (U ∩ unseen).card ≤ N_S.card := by
        rw [← Finset.card_image_of_injective (U ∩ unseen) (Sum.inr_injective :
          Function.Injective (Sum.inr : _ → GridCube d s k ⊕ EuclideanSpace ℝ (Fin d)))]
        exact Finset.card_le_card hN_sub
      have hU_card : U.card = ∑ q ∈ T, (q.toFinset X).card := Finset.card_biUnion
        ((pairwiseDisjoint_toFinset_of_notMem_tessellationBoundary hX_bd).subset
          (fun _ _ ↦ Finset.mem_univ _))
      have hU_sdiff : U \ (X \ unseen) ⊆ U ∩ unseen := fun x hx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_sdiff] at hx
        exact Finset.mem_inter.mpr ⟨hx.1, by by_contra hnu; exact hx.2 ⟨hU_sub hx.1, hnu⟩⟩
      have hU_real_lb : (U.card : ℝ) - ((X \ unseen).card : ℝ) ≤ ((U ∩ unseen).card : ℝ) := by
        have hU_le : U.card ≤ (U ∩ unseen).card + (X \ unseen).card :=
          (Finset.card_le_card_sdiff_add_card (s := U) (t := X \ unseen)).trans
            (Nat.add_le_add_right (Finset.card_le_card hU_sdiff) _)
        linarith [show (U.card : ℝ) ≤ ((U ∩ unseen).card : ℝ) + ((X \ unseen).card : ℝ) by
          exact_mod_cast hU_le]
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have hskd_pos : (0 : ℝ) < (s : ℝ) ^ (k * d) := pow_pos hs_pos _
      have hdev_mul : (s : ℝ) ^ (k * d) * (X.card : ℝ) ^ ((2 : ℝ) / 3) <
          (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2 := by
        have h1 : (s : ℝ) ^ (k * d) * (s : ℝ) ^ (-((2 * k * d : ℕ) : ℤ)) =
            (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hs_pos.ne']; congr 1; push_cast; ring
        have hmul := mul_lt_mul_of_pos_left hdev_lt hskd_pos
        linarith [show (s : ℝ) ^ (k * d) * ((s : ℝ) ^ (-((2 * k * d : ℕ) : ℤ)) *
            (X.card : ℝ) / 2) = (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2 by
          rw [← mul_div_assoc, ← mul_assoc, h1]]
      have hT_le_skd : (T.card : ℝ) ≤ (s : ℝ) ^ (k * d) := by
        have hS_lt : S₀.card < s ^ (k * d) := by
          simpa [card_gridCube] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS0_univ)
        rw [hT_card]; exact_mod_cast hS_lt
      have hU_sum_lb : (T.card : ℝ) * ((s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) -
          (X.card : ℝ) ^ ((2 : ℝ) / 3)) ≤ (U.card : ℝ) := by
        rw [hU_card, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun q _ ↦ by linarith [(abs_le.mp (hX_count q)).1]
      have hT_err_le : (T.card : ℝ) * (X.card : ℝ) ^ ((2 : ℝ) / 3) ≤
          (s : ℝ) ^ (k * d) * (X.card : ℝ) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hT_le_skd (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have ha_le : (a : ℝ) ≤ (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) := by
        have hun_le : (unseen.card : ℝ) ≤ (X.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hunseen
        have ha_eq : (a : ℝ) * (s : ℝ) ^ (k * d) = (unseen.card : ℝ) := by exact_mod_cast ha_mul
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hskd_pos]; linarith
      have haS_le : ((a * S.card : ℕ) : ℝ) ≤ ((U ∩ unseen).card : ℝ) := by
        rw [hS_card, Nat.cast_mul]
        have hT_cast : (T.card : ℝ) = (S₀.card : ℝ) + 1 := by rw [hT_card]; push_cast; rfl
        rw [hT_cast] at hU_sum_lb hT_err_le
        rw [mul_sub, add_mul, one_mul, add_mul, one_mul] at hU_sum_lb
        have hmul_a := mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg S₀.card)
        linarith
      exact (show a * S.card ≤ (U ∩ unseen).card by exact_mod_cast haS_le).trans hcard_le

private theorem equivFinOfCardEq_eq {α : Type*} {S₁ S₂ : Finset α} {n : ℕ}
    (h₁ : Fintype.card ↥S₁ = n) (h₂ : Fintype.card ↥S₂ = n) (hS : S₁ = S₂)
    (a : ↥S₁) (b : ↥S₂)
    (hab : Fintype.equivFinOfCardEq h₁ a = Fintype.equivFinOfCardEq h₂ b) :
    a.1 = b.1 := by
  subst hS; exact congrArg Subtype.val ((Fintype.equivFinOfCardEq h₁).injective hab)

private theorem equivFinOfCardEq_symm_eq {α : Type*} {S₁ S₂ : Finset α} {n : ℕ}
    (h₁ : Fintype.card ↥S₁ = n) (h₂ : Fintype.card ↥S₂ = n) (hS : S₁ = S₂)
    (a b : Fin n)
    (hab : ((Fintype.equivFinOfCardEq h₁).symm a).1 =
      ((Fintype.equivFinOfCardEq h₂).symm b).1) :
    a = b := by
  subst hS; exact (Fintype.equivFinOfCardEq h₁).symm.injective (Subtype.ext hab)

private theorem exists_balancedTree_copy_of_prefix_and_star {d h s k L : ℕ} {c : Fin h → ℕ+}
    (hs_pos : 0 < s) (hL_le : L ≤ h) {ε : ℝ}
    (hsq_lt : 3 * Real.sqrt (d : ℝ) / (s : ℝ) ^ k ≤ (1 + ε) * rStar d h)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (assign : {v : BalancedTreeVertex h c // v.level.val ≤ L} → GridCube d s k)
    (hassign_adj : ∀ u v : {v : BalancedTreeVertex h c // v.level.val ≤ L},
      v.1.level.val = u.1.level.val + 1 → (balancedTree h c).Adj u.1 v.1 →
      ∀ x ∈ (assign u).box, ∀ y ∈ (assign v).box, dist x y ≤ (1 + ε) * rStar d h)
    (hassign_card : ∀ q : GridCube d s k,
      (Finset.univ.filter fun v : {v : BalancedTreeVertex h c // v.level.val ≤ L} ↦
        v.1.level.val = L ∧ assign v = q).card = levelCard h c L / s ^ (k * d))
    (φ_pre : {v : BalancedTreeVertex h c // v.level.val ≤ L} → EuclideanSpace ℝ (Fin d))
    (hφ_inj : Function.Injective φ_pre)
    (hφ_mem : ∀ v : {v : BalancedTreeVertex h c // v.level.val ≤ L},
      φ_pre v ∈ (assign v).toFinset X)
    (part : ↥(Finset.univ.image (Sum.inl :
        GridCube d s k → GridCube d s k ⊕ EuclideanSpace ℝ (Fin d))) →
      Finset ↥((X \ Finset.univ.image φ_pre).image (Sum.inr :
        EuclideanSpace ℝ (Fin d) → GridCube d s k ⊕ EuclideanSpace ℝ (Fin d))))
    (hpart : IsKStarPartition (enlargedStarGraph d s k) (Finset.univ.image Sum.inl)
      ((X \ Finset.univ.image φ_pre).image Sum.inr)
      ((levelCard h c L / s ^ (k * d)) * descCount h c L) part) :
    balancedTree h c ⊑ geomGraphOn X ((1 + ε) * rStar d h) := by
  classical
  let seen := Finset.univ.image φ_pre
  let unseen := X \ seen
  let ML := levelCard h c L / s ^ (k * d)
  let unInr := Sum.elim (fun _ : GridCube d s k ↦ (0 : EuclideanSpace ℝ (Fin d))) id
  have hunInr_inj : ∀ b₁ b₂ : ↥(unseen.image (Sum.inr :
      EuclideanSpace ℝ (Fin d) → GridCube d s k ⊕ EuclideanSpace ℝ (Fin d))),
      unInr b₁.1 = unInr b₂.1 → b₁ = b₂ := fun b₁ b₂ heq ↦ by
    rcases Finset.mem_image.mp b₁.2 with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_image.mp b₂.2 with ⟨x₂, _, hx₂⟩
    rw [← hx₁, ← hx₂] at heq
    exact Subtype.ext (hx₁.symm.trans (congrArg Sum.inr heq |>.trans hx₂))
  let partPts (q : GridCube d s k) : Finset (EuclideanSpace ℝ (Fin d)) :=
    (part ⟨Sum.inl q, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩).image fun b ↦ unInr b.1
  have hpartPts_card : ∀ q, (partPts q).card = ML * descCount h c L := fun q ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hunInr_inj _ _ h), hpart.card_eq]
  have hpartPts_mem : ∀ q, ∀ x ∈ partPts q, x ∈ unseen ∧ x ∈ enlargedBox q := fun q x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp b.2 with ⟨y, hy, hyb⟩
    have hadj := hpart.adj hb; rw [← hyb] at hadj ⊢
    exact ⟨hy, (enlargedStarGraph_adj_inl_inr d s k q y).mp hadj⟩
  have hpartPts_disj : ∀ q₁ q₂ : GridCube d s k, q₁ ≠ q₂ → Disjoint (partPts q₁) (partPts q₂) :=
    fun q₁ q₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_image.mp hx₁ with ⟨b₁, hb₁, h1⟩
      rcases Finset.mem_image.mp hx₂ with ⟨b₂, hb₂, h2⟩
      rw [← hunInr_inj b₁ b₂ (h1.trans h2.symm)] at hb₂
      exact Finset.disjoint_left.mp
        (hpart.disjoint (fun h ↦ hne (Sum.inl_injective (congrArg Subtype.val h)))) hb₁ hb₂
  let V_L (q : GridCube d s k) := Finset.univ.filter fun v :
      {v : BalancedTreeVertex h c // v.level.val ≤ L} ↦ v.1.level.val = L ∧ assign v = q
  have hVL_card (q) : Fintype.card ↥(V_L q) = ML := by rw [Fintype.card_coe]; exact hassign_card q
  have hpts_card (q) : Fintype.card ↥(partPts q) = ML * descCount h c L := by simp [hpartPts_card]
  let DescV (v₀ : BalancedTreeVertex h c) := Finset.univ.filter fun w : BalancedTreeVertex h c ↦
    L < w.level.val ∧ ∀ hw : L ≤ w.level.val, ancAtLevel c L hL_le w hw = v₀
  have hDesc_card (v₀) (hv₀ : v₀.level.val = L) : Fintype.card ↥(DescV v₀) = descCount h c L := by
    rw [Fintype.card_coe]; exact card_strict_descendants_eq c hL_le v₀ hv₀
  let vAnc (w : BalancedTreeVertex h c) (hw : L < w.level.val) :
      {v : BalancedTreeVertex h c // v.level.val ≤ L} :=
    ⟨ancAtLevel c L hL_le w (by omega), le_rfl⟩
  let postPair (w : BalancedTreeVertex h c) (hw : L < w.level.val) :
      Fin ML × Fin (descCount h c L) :=
    (Fintype.equivFinOfCardEq (hVL_card (assign (vAnc w hw)))
        ⟨vAnc w hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩,
      Fintype.equivFinOfCardEq (hDesc_card (vAnc w hw).1 rfl)
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, fun _ ↦ rfl⟩⟩)
  let embedPost (w : BalancedTreeVertex h c) (hw : L < w.level.val) :
      EuclideanSpace ℝ (Fin d) :=
    ((Fintype.equivFinOfCardEq (hpts_card (assign (vAnc w hw)))).symm
      (finProdFinEquiv (postPair w hw))).1
  have hembedPost_mem (w) (hw : L < w.level.val) :
      embedPost w hw ∈ partPts (assign (vAnc w hw)) :=
    ((Fintype.equivFinOfCardEq (hpts_card (assign (vAnc w hw)))).symm
      (finProdFinEquiv (postPair w hw))).2
  let ψVal : BalancedTreeVertex h c → EuclideanSpace ℝ (Fin d) := fun w ↦
    if hw : w.level.val ≤ L then φ_pre ⟨w, hw⟩ else embedPost w (by omega)
  have hψ_le (w) (hw : w.level.val ≤ L) : ψVal w = φ_pre ⟨w, hw⟩ := dite_eq_left hw
  have hψ_gt (w) (hw : L < w.level.val) : ψVal w = embedPost w hw := dite_eq_right (by omega)
  have hψ_mem : ∀ w, ψVal w ∈ X := fun w ↦ by
    by_cases hw : w.level.val ≤ L
    · rw [hψ_le w hw]; exact ((assign ⟨w, hw⟩).toFinset_subset X) (hφ_mem ⟨w, hw⟩)
    · rw [hψ_gt w (by omega)]
      exact Finset.sdiff_subset (hpartPts_mem _ _ (hembedPost_mem w (by omega))).1
  have hψ_inj : Function.Injective ψVal := fun w₁ w₂ heq ↦ by
    by_cases hw₁ : w₁.level.val ≤ L <;> by_cases hw₂ : w₂.level.val ≤ L
    · rw [hψ_le w₁ hw₁, hψ_le w₂ hw₂] at heq; exact congrArg Subtype.val (hφ_inj heq)
    · rw [hψ_le w₁ hw₁, hψ_gt w₂ (by omega)] at heq
      have h2 : φ_pre ⟨w₁, hw₁⟩ ∈ unseen := by
        rw [heq]; exact (hpartPts_mem _ _ (hembedPost_mem w₂ (by omega))).1
      exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · rw [hψ_gt w₁ (by omega), hψ_le w₂ hw₂] at heq
      have h1 : φ_pre ⟨w₂, hw₂⟩ ∈ unseen := by
        rw [← heq]; exact (hpartPts_mem _ _ (hembedPost_mem w₁ (by omega))).1
      exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · have hw₁' : L < w₁.level.val := by omega
      have hw₂' : L < w₂.level.val := by omega
      rw [hψ_gt w₁ hw₁', hψ_gt w₂ hw₂'] at heq
      let q₁ := assign (vAnc w₁ hw₁'); let q₂ := assign (vAnc w₂ hw₂')
      have hq_eq : q₁ = q₂ := by
        by_contra hqne
        have hm₁ : embedPost w₁ hw₁' ∈ partPts q₁ := hembedPost_mem w₁ hw₁'
        have hm₂ : embedPost w₁ hw₁' ∈ partPts q₂ := by rw [heq]; exact hembedPost_mem w₂ hw₂'
        exact Finset.disjoint_left.mp (hpartPts_disj q₁ q₂ hqne) hm₁ hm₂
      have hpair : postPair w₁ hw₁' = postPair w₂ hw₂' :=
        finProdFinEquiv.injective (equivFinOfCardEq_symm_eq (hpts_card q₁) (hpts_card q₂)
          (congrArg partPts hq_eq) (finProdFinEquiv (postPair w₁ hw₁'))
          (finProdFinEquiv (postPair w₂ hw₂')) heq)
      have hv_eq : (vAnc w₁ hw₁').1 = (vAnc w₂ hw₂').1 :=
        congrArg (fun x : {v : BalancedTreeVertex h c // v.level.val ≤ L} ↦ x.1)
          (equivFinOfCardEq_eq (hVL_card q₁) (hVL_card q₂) (congrArg V_L hq_eq)
            ⟨vAnc w₁ hw₁', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
            ⟨vAnc w₂ hw₂', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
            (congrArg Prod.fst hpair))
      exact equivFinOfCardEq_eq (hDesc_card (vAnc w₁ hw₁').1 rfl)
        (hDesc_card (vAnc w₂ hw₂').1 rfl) (congrArg DescV hv_eq)
        ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁', fun _ ↦ rfl⟩⟩
        ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂', fun _ ↦ rfl⟩⟩
        (congrArg Prod.snd hpair)
  have hφ_box (v : {v : BalancedTreeVertex h c // v.level.val ≤ L}) : φ_pre v ∈ (assign v).box :=
    (((assign v).mem_toFinset_iff X (φ_pre v)).mp (hφ_mem v)).2
  have hadj_dist : ∀ u v : BalancedTreeVertex h c, (balancedTree h c).Adj u v →
      dist (ψVal u) (ψVal v) ≤ (1 + ε) * rStar d h := by
    have hdir : ∀ u v : BalancedTreeVertex h c, v.level.val = u.level.val + 1 →
        (balancedTree h c).Adj u v → dist (ψVal u) (ψVal v) ≤ (1 + ε) * rStar d h := by
      intro u v huv hadj
      by_cases hvL : v.level.val ≤ L
      · have huL : u.level.val ≤ L := by omega
        rw [hψ_le u huL, hψ_le v hvL]
        exact hassign_adj ⟨u, huL⟩ ⟨v, hvL⟩ huv hadj _ (hφ_box ⟨u, huL⟩) _ (hφ_box ⟨v, hvL⟩)
      · by_cases huL : u.level.val ≤ L
        · let q := assign ⟨u, huL⟩
          have hanc_v : vAnc v (by omega) = ⟨u, huL⟩ := Subtype.ext
            ((ancAtLevel_adj_eq c hL_le (by omega : L ≤ u.level.val) huv hadj).trans
              (ancAtLevel_self c L hL_le u (by omega)))
          exact (dist_le_of_mem_enlargedBox
            (hψ_le u huL ▸ box_subset_enlargedBox hs_pos q (hφ_box ⟨u, huL⟩))
            (hψ_gt v (by omega) ▸
              (hpartPts_mem q _ (hanc_v ▸ hembedPost_mem v (by omega))).2)).trans hsq_lt
        · have hanc_eq : vAnc v (by omega) = vAnc u (by omega) :=
            Subtype.ext (ancAtLevel_adj_eq c hL_le (by omega) huv hadj)
          let q := assign (vAnc u (by omega))
          exact (dist_le_of_mem_enlargedBox
            (hψ_gt u (by omega) ▸ (hpartPts_mem q _ (hembedPost_mem u (by omega))).2)
            (hψ_gt v (by omega) ▸
              (hpartPts_mem q _ (hanc_eq ▸ hembedPost_mem v (by omega))).2)).trans hsq_lt
    intro u v hadj
    rcases balancedTree_adj_iff.mp hadj with ⟨huv, _⟩ | ⟨hvu, _⟩
    · exact hdir u v huv hadj
    · rw [_root_.dist_comm]; exact hdir v u hvu hadj.symm
  exact ⟨⟨⟨fun w ↦ ⟨ψVal w, hψ_mem w⟩, fun {u v} hadj ↦ (geomGraphOn_adj X _ _ _).mpr
      ⟨fun heq ↦ (balancedTree h c).ne_of_adj hadj (hψ_inj (congrArg Subtype.val heq)),
        hadj_dist u v hadj⟩⟩,
    fun _ _ heq ↦ hψ_inj (congrArg Subtype.val heq)⟩⟩

/-- **Deterministic Embedding Theorem (`thm:deterministic`)** for the canonical balanced tree
`balancedTree h c`: for `h ≥ h₀`, every sufficiently uniform point set `X ⊆ [0, 1]^d \ ∂W_s`
of size `|T|` gives a copy of `balancedTree h c` in `geomGraphOn X ((1 + ε) * rStar d h)`. -/
theorem deterministic_embedding_balancedTree {d : ℕ} (hd : 0 < d) {M : ℕ → ℕ}
    (hM_ge : ∀ h, 0 < h → 2 ≤ M h) (hM : IsLittleOHDivLog M) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∀ᶠ h : ℕ in atTop,
      ∀ (c : Fin h → ℕ+), isBalancedMTreeVec (M h) c →
        ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
          (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCubeEucl d →
          (X : Set (EuclideanSpace ℝ (Fin d))) ∩
            tessellationBoundary d (chosenBranch d h M ε c)
              (kParam h (chosenBranch d h M ε c) ε) = ∅ →
          X.card = balancedTreeOrder h c →
          (∀ q : GridCube d (chosenBranch d h M ε c)
              (kParam h (chosenBranch d h M ε c) ε),
            |((q.toFinset X).card : ℝ) -
              (chosenBranch d h M ε c : ℝ) ^
                (-((kParam h (chosenBranch d h M ε c) ε * d : ℕ) : ℤ)) * (X.card : ℝ)| ≤
              (X.card : ℝ) ^ ((2 : ℝ) / 3)) →
          balancedTree h c ⊑ geomGraphOn X ((1 + ε) * rStar d h) := by
  classical
  filter_upwards [eventually_deterministic_thresholds hd hM_ge hM hε0 hε1] with
    h ⟨hh, _, hm_le, hk_walk, hpow, hrpow⟩ c hc X hX_sub hX_bd hX_card hX_count
  let m' := mPrime d h M ε
  let s := chosenBranch d h M ε c
  let k := kParam h s ε
  let m := totalBlockWalkSteps d h s ε
  let L := m' + m
  have hc2 : ∀ i : Fin h, 2 ≤ (c i : ℕ) := fun i ↦ ((isBalancedMTreeVec_iff (M h) c).mp hc i).1
  have hm'_le_h : m' ≤ h := by have := (hk_walk 2 le_rfl).2.2; omega
  obtain ⟨hs2, hsM, hdvd⟩ := chosenBranch_spec hd hh hε0 hε1 (hM_ge h hh) hm'_le_h hc
  obtain ⟨_, hm_step_le, hm_lt⟩ := hk_walk s hs2
  have hL_le : L ≤ h := by omega
  have hs_pos : 0 < s := by omega
  have hrpow_X := hrpow s X.card hs2 hsM (hX_card ▸ balancedTreeOrder_ge_two_pow hc2)
  have hpre_sum := sum_levelCard_prefix_le hc2 hm_le hm_step_le hm_lt (hpow s hs2 hsM)
  obtain ⟨assign, hassign_adj, hassign_card⟩ :=
    exists_subroutine12_cube_assign hd hh hs2 hε0 hε1 hm_lt hdvd
  let PrefixV := {v : BalancedTreeVertex h c // v.level.val ≤ L}
  have hPrefix_card : Fintype.card PrefixV = ∑ i ∈ Finset.range (L + 1), levelCard h c i := by
    rw [Fintype.card_subtype]; exact card_prefix_balancedTreeVertex c hL_le
  have hdev_X_lt_half : (X.card : ℝ) ^ ((2 : ℝ) / 3) <
      (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2 := by
    have h1 : (s : ℝ) ^ (-((2 * k * d : ℕ) : ℤ)) ≤ (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) := by
      have hkd := Nat.le_mul_of_pos_left (k * d) (by omega : 0 < 2)
      exact zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ s)) (by rw [mul_assoc]; omega)
    linarith [hrpow_X, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg X.card)]
  have hcube_ge : ∀ v : PrefixV, Fintype.card PrefixV ≤ ((assign v).toFinset X).card := fun v ↦ by
    have hlow := (abs_le.mp (hX_count (assign v))).1
    have hpre' : (Fintype.card PrefixV : ℝ) ≤
        (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2 := by
      rw [hPrefix_card, Nat.cast_sum]; simpa [hX_card, m', m, L] using hpre_sum
    exact_mod_cast (by linarith : (Fintype.card PrefixV : ℝ) ≤ (((assign v).toFinset X).card : ℝ))
  obtain ⟨φ_pre, hφ_inj, hφ_mem⟩ :=
    exists_inj_of_le_card (fun v : PrefixV ↦ (assign v).toFinset X) hcube_ge
  let seen := Finset.univ.image φ_pre
  let unseen := X \ seen
  have hseen_sub : seen ⊆ X :=
    Finset.image_subset_iff.mpr fun v _ ↦ ((assign v).toFinset_subset X) (hφ_mem v)
  have hseen_card : seen.card = ∑ i ∈ Finset.range (L + 1), levelCard h c i := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, hPrefix_card]
  have hseen_le_real : ((X \ unseen).card : ℝ) ≤
      (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (X.card : ℝ) / 2 := by
    rw [Finset.sdiff_sdiff_eq_self hseen_sub, hseen_card]
    simpa [hX_card, m', m, L] using hpre_sum
  have hunseen_card : unseen.card = levelCard h c L * descCount h c L := by
    rw [Finset.card_sdiff_of_subset hseen_sub, hX_card, hseen_card,
      balancedTreeOrder_sub_sum_range c hL_le, sum_Icc_levelCard_eq_mul_descCount c L]
  let ML := levelCard h c L / s ^ (k * d)
  have hML_mul : ML * s ^ (k * d) = levelCard h c L :=
    Nat.div_mul_cancel (hdvd L (by omega) hL_le)
  have hunseen_dvd : s ^ (k * d) ∣ unseen.card := by
    rw [hunseen_card, ← hML_mul]; exact ⟨ML * descCount h c L, by ring⟩
  have ha_eq : unseen.card / s ^ (k * d) = ML * descCount h c L := by
    rw [hunseen_card, ← hML_mul, mul_right_comm, Nat.mul_div_cancel _ (pow_pos hs_pos _)]
  obtain ⟨_, part, hpart⟩ := claim_last_generations hs_pos Finset.sdiff_subset hunseen_dvd
    hX_sub hX_bd hX_count hseen_le_real hrpow_X
  rw [ha_eq] at hpart
  have hsq_lt : 3 * Real.sqrt (d : ℝ) / (s : ℝ) ^ k ≤ (1 + ε) * rStar d h := by
    have hk_lt : Real.sqrt (d : ℝ) / (s : ℝ) ^ k < ε * rStar d h / 8 := by
      have h1 := sqrt_mul_pow_neg_kParam_lt hd hh hs2 hε0
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at h1; exact h1
    have hr_pos : 0 < rStar d h := rStar_pos hd hh
    rw [mul_div_assoc]; nlinarith
  exact exists_balancedTree_copy_of_prefix_and_star hs_pos hL_le hsq_lt assign
    hassign_adj hassign_card φ_pre hφ_inj hφ_mem part hpart

/-- Any finite balanced tree `(T, hT, o)` of height `h` with branching vector `c` has
cardinality equal to `balancedTreeOrder h c`. -/
theorem card_eq_balancedTreeOrder_of_isBalancedTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} {hT : T.IsTree} {o : V} {h : ℕ} {c : Fin h → ℕ+}
    (hbal : hT.IsBalancedTree o h c) :
    Fintype.card V = balancedTreeOrder h c := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  rw [balancedTreeOrder_def]; exact Fintype.card_congr e.toEquiv

/-- **Deterministic Embedding Theorem (`thm:deterministic`)**: for `0 < d`,
`2 ≤ M(h) = o(h / log h)` (`h ≥ 1`), and `ε ∈ (0, 1)`, there exists `h₀` such that for every
`h ≥ h₀`, every balanced `M(h)`-tree `(T, hT, o)` of height `h` over `c : Fin h → ℕ+`, and every
point set `X ⊆ [0, 1]^d \ ∂W_s` of size `|T|` satisfying the cube-count condition for
`s = chosenBranch d h M ε c`, `geomGraphOn X ((1 + ε) * rStar d h)` contains a copy of `T`. -/
theorem deterministic_embedding {d : ℕ} (hd : 0 < d) {M : ℕ → ℕ}
    (hM_ge : ∀ h, 0 < h → 2 ≤ M h) (hM : IsLittleOHDivLog M) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∀ᶠ h : ℕ in atTop,
      ∀ {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (o : V) (c : Fin h → ℕ+),
        isBalancedMTreeVec (M h) c → hT.IsBalancedTree o h c →
        ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
          (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCubeEucl d →
          (X : Set (EuclideanSpace ℝ (Fin d))) ∩
            tessellationBoundary d (chosenBranch d h M ε c)
              (kParam h (chosenBranch d h M ε c) ε) = ∅ →
          X.card = balancedTreeOrder h c →
          (∀ q : GridCube d (chosenBranch d h M ε c)
              (kParam h (chosenBranch d h M ε c) ε),
            |((q.toFinset X).card : ℝ) -
              (chosenBranch d h M ε c : ℝ) ^
                (-((kParam h (chosenBranch d h M ε c) ε * d : ℕ) : ℤ)) * (X.card : ℝ)| ≤
              (X.card : ℝ) ^ ((2 : ℝ) / 3)) →
          T ⊑ geomGraphOn X ((1 + ε) * rStar d h) := by
  filter_upwards [deterministic_embedding_balancedTree hd hM_ge hM hε0 hε1] with
    h hbal_thm V T hT o c hc hbal X hX_sub hX_bd hX_card hX_count
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  obtain ⟨f⟩ := hbal_thm c hc X hX_sub hX_bd hX_card hX_count; exact ⟨f.comp e.toCopy⟩

end LastGenerationsAndMain

end Papers.arxiv_2303_14229
