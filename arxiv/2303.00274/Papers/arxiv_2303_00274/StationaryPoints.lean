module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.Reformulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Section 4: Structure of All Stationary Points and Frame Eigenpairs

This module formalizes Section 4 of Lei Wang, *"Locally Optimal Eigenvectors
of Regular Simplex Tensors"* (`arXiv:2303.00274v1`):

- Multiplier identities, sign symmetry, positivity of `β`
  (odd `m ≥ 3`) and `α` (even `m ≥ 2`), and `exists_odd_kkt_alpha_zero` (Remark 2,
  `HOS_tri.tex:950-1005`).
- Root bounds and derivative signs for `t ^ (m - 1) - α * t - β = 0` (`HOS_tri.tex:1007-1017`,
  `2153-2176`, `Even3.tex:22-48`), and stationarity of permuted 2-block vectors (`1197-1226`,
  `1890-1941`).
- Stationary-point classification: 2-block form for odd `m ≥ 3`, and 2-block / 3-block
  disjunction for even `m ≥ 4` (`k ≤ n / 2` per
  `HOS_tri.tex:1059, 1095` and `d ≤ 0` up to sign per `Even3.tex:17`; projective count claims in
  `\label{Theorem_structureofall}`(iii)–(iv) are outside this module).
- Regular simplex frame columns vs. `k = 1` stationary points and explicit real E-eigenpairs of
  `regularSimplexTensor m W` (`\label{vectorregularsimplexframe}`, `HOS_tri.tex:1341-1399`).
-/

public section

namespace Papers.arxiv_2303_00274

open scoped Matrix Finset

/-! ### Section 4.1: KKT Multiplier Identities, Sign Symmetry, and Positivity -/

private lemma exists_ne_zero_of_mem_reformulatedFeasibleSet {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) : ∃ i : Fin n, u i ≠ 0 := by
  by_contra! hall
  linarith [(mem_reformulatedFeasibleSet_iff.mp hu).1, show u ⬝ᵥ u = 0 by simp [dotProduct, hall]]

/-- The feasible set `reformulatedFeasibleSet n` is invariant under negation. -/
theorem neg_mem_reformulatedFeasibleSet {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) : -u ∈ reformulatedFeasibleSet n := by
  rw [mem_reformulatedFeasibleSet_iff] at hu ⊢; exact ⟨by simp [hu.1], by simp [hu.2]⟩

/-- Evaluating `reformulatedObj m` at `-u` multiplies the objective value by `(-1) ^ m`. -/
theorem reformulatedObj_neg (m : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    reformulatedObj m (-u) = (-1 : ℝ) ^ m * reformulatedObj m u := by
  rw [reformulatedObj_apply, reformulatedObj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.neg_apply, neg_eq_neg_one_mul, mul_pow]

/-- At any first-order KKT point `(u, α, β)` with `m ≥ 1`, `α = reformulatedObj m u`. -/
theorem IsReformulatedKKT.alpha_eq {m n : ℕ} (hm : 1 ≤ m) {u : Fin n → ℝ} {α β : ℝ}
    (h : IsReformulatedKKT m u α β) : α = reformulatedObj m u := by
  obtain ⟨hu, hkkt⟩ := (isReformulatedKKT_iff m u α β).mp h
  obtain ⟨hu_norm, hu_sum⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have hsum : ∑ i : Fin n, (u i ^ (m - 1) - α * u i - β) * u i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hkkt i, zero_mul]
  have hexp : ∑ i : Fin n, (u i ^ (m - 1) - α * u i - β) * u i =
      reformulatedObj m u - α * (u ⬝ᵥ u) - β * (u ⬝ᵥ onesVec n) := by
    rw [reformulatedObj_apply]
    simp only [dotProduct, onesVec_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : u i ^ (m - 1) * u i = u i ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    linear_combination hpow
  rw [hexp, hu_norm, hu_sum, mul_one, mul_zero, sub_zero] at hsum; linarith

/-- At any first-order KKT point `(u, α, β)` (`n ≥ 1`), `β = (1 / n) * ∑ i, u i ^ (m - 1)`. -/
theorem IsReformulatedKKT.beta_eq {m n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ} {α β : ℝ}
    (h : IsReformulatedKKT m u α β) : β = (1 / (n : ℝ)) * ∑ i : Fin n, u i ^ (m - 1) := by
  obtain ⟨hu, hkkt⟩ := (isReformulatedKKT_iff m u α β).mp h
  have hsum : ∑ i : Fin n, (u i ^ (m - 1) - α * u i - β) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hkkt i
  have hexp : ∑ i : Fin n, (u i ^ (m - 1) - α * u i - β) =
      (∑ i : Fin n, u i ^ (m - 1)) - α * (u ⬝ᵥ onesVec n) - (n : ℝ) * β := by
    simp only [dotProduct, onesVec_apply, mul_one, Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, (mem_reformulatedFeasibleSet_iff.mp hu).2, mul_zero, sub_zero] at hsum
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; linarith

/-- Negating a KKT point `u` (`m ≥ 1`) scales `α` by `(-1) ^ m` and `β` by `(-1) ^ (m - 1)`. -/
theorem IsReformulatedKKT.neg {m n : ℕ} (hm : 1 ≤ m) {u : Fin n → ℝ} {α β : ℝ}
    (h : IsReformulatedKKT m u α β) :
    IsReformulatedKKT m (-u) ((-1 : ℝ) ^ m * α) ((-1 : ℝ) ^ (m - 1) * β) := by
  obtain ⟨hu, hkkt⟩ := (isReformulatedKKT_iff m u α β).mp h
  rw [isReformulatedKKT_iff]; refine ⟨neg_mem_reformulatedFeasibleSet hu, fun i ↦ ?_⟩
  have hlin : ((-1 : ℝ) ^ m * α) * (-u i) = (-1 : ℝ) ^ (m - 1) * (α * u i) := by
    conv_lhs => rw [(Nat.sub_add_cancel hm).symm, pow_succ]
    ring
  rw [Pi.neg_apply, neg_eq_neg_one_mul (u i), mul_pow, ← neg_eq_neg_one_mul, hlin]
  linear_combination (-1 : ℝ) ^ (m - 1) * hkkt i

/-- Stationarity `IsReformulatedStationary m` is invariant under negation when `m ≥ 1`. -/
theorem IsReformulatedStationary.neg {m n : ℕ} (hm : 1 ≤ m) {u : Fin n → ℝ}
    (h : IsReformulatedStationary m u) : IsReformulatedStationary m (-u) := by
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m u).mp h
  exact (isReformulatedStationary_iff m (-u)).mpr ⟨_, _, hkkt.neg hm⟩

/-- For odd `m ≥ 3`, every KKT triple `(u, α, β)` satisfies `0 < β`. -/
theorem IsReformulatedKKT.beta_pos_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {u : Fin n → ℝ} {α β : ℝ} (h : IsReformulatedKKT m u α β) : 0 < β := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_of_mem_reformulatedFeasibleSet
    ((isReformulatedKKT_iff m u α β).mp h).1
  have hn : 1 ≤ n := by have := i₀.2; omega
  obtain ⟨r, rfl⟩ := hodd
  have heven : Even (2 * r + 1 - 1) := ⟨r, by omega⟩
  rw [h.beta_eq hn]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    (lt_of_lt_of_le (lt_of_le_of_ne (heven.pow_nonneg (u i₀)) (pow_ne_zero _ hi₀).symm)
      (Finset.single_le_sum (fun i _ ↦ heven.pow_nonneg (u i)) (Finset.mem_univ i₀)))

/-- For even `m ≥ 2`, every KKT triple `(u, α, β)` satisfies `0 < α`. -/
theorem IsReformulatedKKT.alpha_pos_of_even {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {u : Fin n → ℝ} {α β : ℝ} (h : IsReformulatedKKT m u α β) : 0 < α := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_of_mem_reformulatedFeasibleSet
    ((isReformulatedKKT_iff m u α β).mp h).1
  rw [h.alpha_eq (by omega), reformulatedObj_apply]
  exact lt_of_lt_of_le (lt_of_le_of_ne (heven.pow_nonneg (u i₀)) (pow_ne_zero m hi₀).symm)
    (Finset.single_le_sum (fun i _ ↦ heven.pow_nonneg (u i)) (Finset.mem_univ i₀))

/-- For `(n, m) = (4, 3)`, `u = ![1/2, 1/2, -1/2, -1/2]` satisfies `IsReformulatedKKT 3 u 0 (1/4)`
with `reformulatedObj 3 u = 0` and `reformulatedObj 3 (-u) = 0`. -/
theorem exists_odd_kkt_alpha_zero :
    ∃ u : Fin 4 → ℝ,
      IsReformulatedKKT 3 u 0 (1 / 4) ∧ reformulatedObj 3 u = 0 ∧ reformulatedObj 3 (-u) = 0 := by
  let u : Fin 4 → ℝ := ![(1 / 2 : ℝ), 1 / 2, -(1 / 2), -(1 / 2)]
  refine ⟨u, ?_, by rw [reformulatedObj_apply, Fin.sum_univ_four]; simp [u]; norm_num,
    by rw [reformulatedObj_apply, Fin.sum_univ_four]; simp [u]; norm_num⟩
  rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
  refine ⟨⟨by simp [u, dotProduct, Fin.sum_univ_four]; norm_num,
    by simp [u, dotProduct, Fin.sum_univ_four]⟩, fun i ↦ ?_⟩
  fin_cases i <;> simp [u] <;> norm_num

/-! ### Section 4.2: Polynomial Root Bounds and Derivative Signs -/

private lemma exists_rolle_kktPoly {m : ℕ} (hm : 2 ≤ m) {α β x y : ℝ} (hxy : x < y)
    (hx : x ^ (m - 1) - α * x - β = 0) (hy : y ^ (m - 1) - α * y - β = 0) :
    ∃ r ∈ Set.Ioo x y, ((m : ℝ) - 1) * r ^ (m - 2) - α = 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ (m - 1) - α * t - β
  have hcont : Continuous g := by fun_prop
  obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_zero hxy hcont.continuousOn (by simp [g, hx, hy])
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (m - 1)) (((m : ℝ) - 1) * r ^ (m - 2)) r := by
    simpa [Nat.cast_sub (by omega : 1 ≤ m), Nat.sub_sub] using hasDerivAt_pow (m - 1) r
  have hd : HasDerivAt g (((m : ℝ) - 1) * r ^ (m - 2) - α - 0) r :=
    (hpow.sub (by simpa using (hasDerivAt_id r).const_mul α)).sub (hasDerivAt_const r β)
  rw [hd.deriv, sub_zero] at hdr; exact ⟨r, hr, hdr⟩

/-- For odd `m ≥ 3` and real roots `b < a` of `t ^ (m - 1) - α * t - β = 0`,
`(m - 1) * b ^ (m - 2) - α < 0` and `0 < (m - 1) * a ^ (m - 2) - α`. -/
theorem deriv_sign_roots_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {α β a b : ℝ}
    (hba : b < a) (ha : a ^ (m - 1) - α * a - β = 0) (hb : b ^ (m - 1) - α * b - β = 0) :
    ((m : ℝ) - 1) * b ^ (m - 2) - α < 0 ∧ 0 < ((m : ℝ) - 1) * a ^ (m - 2) - α := by
  obtain ⟨r, ⟨hbr, hra⟩, hdr⟩ := exists_rolle_kktPoly (by omega) hba hb ha
  have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
  have hodd2 : Odd (m - 2) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩
  exact ⟨by linarith [mul_lt_mul_of_pos_left (hodd2.strictMono_pow hbr) hm_pos],
    by linarith [mul_lt_mul_of_pos_left (hodd2.strictMono_pow hra) hm_pos]⟩

/-- For odd `m ≥ 3`, any three ordered real roots `x ≤ y ≤ z` of `t ^ (m - 1) - α * t - β = 0`
satisfy `x = y ∨ y = z`. -/
theorem odd_kktPoly_atMostTwoRoots {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (α β : ℝ)
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : x ^ (m - 1) - α * x - β = 0) (hy : y ^ (m - 1) - α * y - β = 0)
    (hz : z ^ (m - 1) - α * z - β = 0) : x = y ∨ y = z := by
  by_contra! hne
  linarith [(deriv_sign_roots_of_odd hm hodd (lt_of_le_of_ne hxy hne.1) hy hx).2,
    (deriv_sign_roots_of_odd hm hodd (lt_of_le_of_ne hyz hne.2) hz hy).1]

/-- For even `m ≥ 4` and real roots `e < d < c` of `t ^ (m - 1) - α * t - β = 0`, `0 < α`, while
`(m - 1) * t ^ (m - 2) - α` is positive at `c` and `e` and negative at `d`. -/
theorem deriv_sign_roots_of_even {m : ℕ} (hm : 4 ≤ m) (heven : Even m) {α β c d e : ℝ}
    (hed : e < d) (hdc : d < c) (hc : c ^ (m - 1) - α * c - β = 0)
    (hd : d ^ (m - 1) - α * d - β = 0) (he : e ^ (m - 1) - α * e - β = 0) :
    0 < α ∧ 0 < ((m : ℝ) - 1) * c ^ (m - 2) - α ∧
      ((m : ℝ) - 1) * d ^ (m - 2) - α < 0 ∧ 0 < ((m : ℝ) - 1) * e ^ (m - 2) - α := by
  obtain ⟨r₁, ⟨her₁, hr₁d⟩, hdr₁⟩ := exists_rolle_kktPoly (by omega) hed he hd
  obtain ⟨r₂, ⟨hdr₂_lt, hr₂c⟩, hdr₂⟩ := exists_rolle_kktPoly (by omega) hdc hd hc
  have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
  have hev : Even (m - 2) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have hm2_ne : m - 2 ≠ 0 := by omega
  have habs12 : |r₁| = |r₂| := (pow_left_inj₀ (abs_nonneg r₁) (abs_nonneg r₂) hm2_ne).mp <| by
    rw [hev.pow_abs, hev.pow_abs]; exact mul_left_cancel₀ hm_pos.ne' (by linarith)
  have hr1_neg_r2 : r₁ = -r₂ := (abs_eq_abs.mp habs12).resolve_left (hr₁d.trans hdr₂_lt).ne
  have hr2_pos : 0 < r₂ := by linarith
  have hα_pos : 0 < α := by
    rw [show α = ((m : ℝ) - 1) * r₂ ^ (m - 2) by linarith]
    exact mul_pos hm_pos (pow_pos hr2_pos (m - 2))
  have hc_pow : r₂ ^ (m - 2) < c ^ (m - 2) := pow_lt_pow_left₀ hr₂c hr2_pos.le hm2_ne
  have hd_pow : d ^ (m - 2) < r₂ ^ (m - 2) := hev.pow_abs d ▸
    pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith, hdr₂_lt⟩) (abs_nonneg d) hm2_ne
  have he_pow : r₂ ^ (m - 2) < e ^ (m - 2) := hev.pow_abs e ▸
    pow_lt_pow_left₀ (by rw [abs_of_neg (by linarith)]; linarith) hr2_pos.le hm2_ne
  exact ⟨hα_pos, by linarith [mul_lt_mul_of_pos_left hc_pow hm_pos],
    by linarith [mul_lt_mul_of_pos_left hd_pow hm_pos],
    by linarith [mul_lt_mul_of_pos_left he_pow hm_pos]⟩

/-- For even `m ≥ 4`, any four ordered real roots `w ≤ x ≤ y ≤ z` of `t ^ (m - 1) - α * t - β = 0`
satisfy `w = x ∨ x = y ∨ y = z`. -/
theorem even_kktPoly_atMostThreeRoots {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (α β : ℝ)
    {w x y z : ℝ} (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hw : w ^ (m - 1) - α * w - β = 0) (hx : x ^ (m - 1) - α * x - β = 0)
    (hy : y ^ (m - 1) - α * y - β = 0) (hz : z ^ (m - 1) - α * z - β = 0) :
    w = x ∨ x = y ∨ y = z := by
  by_contra! hne; obtain ⟨hne1, hne2, hne3⟩ := hne
  linarith [(deriv_sign_roots_of_even hm heven (lt_of_le_of_ne hwx hne1)
      (lt_of_le_of_ne hxy hne2) hy hx hw).2.1,
    (deriv_sign_roots_of_even hm heven (lt_of_le_of_ne hxy hne2)
      (lt_of_le_of_ne hyz hne3) hz hy hx).2.2.1]

/-! ### Section 4.3: Permutation Invariance, 2-Block Arithmetic, and KKT Sufficiency -/

private lemma permMatrix_dotProduct_permMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (u v : Fin n → ℝ) : (π.permMatrix ℝ *ᵥ u) ⬝ᵥ (π.permMatrix ℝ *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  simp only [dotProduct, Function.comp_apply]; exact Equiv.sum_comp π fun i ↦ u i * v i

/-- The feasible set `reformulatedFeasibleSet n` is invariant under `π.permMatrix ℝ`. -/
theorem permMatrix_mulVec_mem_reformulatedFeasibleSet_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) :
    π.permMatrix ℝ *ᵥ u ∈ reformulatedFeasibleSet n ↔ u ∈ reformulatedFeasibleSet n := by
  rw [mem_reformulatedFeasibleSet_iff, mem_reformulatedFeasibleSet_iff,
    permMatrix_dotProduct_permMatrix]
  have hones : π.permMatrix ℝ *ᵥ onesVec n = onesVec n := by ext i; simp [Matrix.permMatrix_mulVec]
  conv_lhs => rhs; rw [← hones, permMatrix_dotProduct_permMatrix]

/-- The separable objective `reformulatedObj m` is invariant under `π.permMatrix ℝ`. -/
theorem reformulatedObj_permMatrix_mulVec (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) : reformulatedObj m (π.permMatrix ℝ *ᵥ u) = reformulatedObj m u := by
  rw [reformulatedObj_apply, reformulatedObj_apply, Matrix.permMatrix_mulVec]
  exact Equiv.sum_comp π fun i ↦ u i ^ m

/-- The first-order KKT condition `IsReformulatedKKT` is invariant under `π.permMatrix ℝ`. -/
theorem isReformulatedKKT_permMatrix_mulVec_iff (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) (α β : ℝ) :
    IsReformulatedKKT m (π.permMatrix ℝ *ᵥ u) α β ↔ IsReformulatedKKT m u α β := by
  rw [isReformulatedKKT_iff, isReformulatedKKT_iff,
    permMatrix_mulVec_mem_reformulatedFeasibleSet_iff, Matrix.permMatrix_mulVec]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (π⁻¹ i), fun h i ↦ h (π i)⟩

/-- Stationarity `IsReformulatedStationary` is invariant under `π.permMatrix ℝ`. -/
theorem isReformulatedStationary_permMatrix_mulVec_iff (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) :
    IsReformulatedStationary m (π.permMatrix ℝ *ᵥ u) ↔ IsReformulatedStationary m u := by
  simp only [isReformulatedStationary_iff, isReformulatedKKT_permMatrix_mulVec_iff]

/-- For `1 ≤ k < n`, `0 < twoValPos n k`. -/
theorem twoValPos_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 0 < twoValPos n k := by
  rw [twoValPos_def]
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (Nat.cast_lt.mpr hkn))
    (mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (by omega))))

/-- For `1 ≤ k < n`, `twoValNeg n k < 0`. -/
theorem twoValNeg_neg {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : twoValNeg n k < 0 := by
  rw [twoValNeg_def]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hk)
    (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hkn)) (Nat.cast_pos.mpr (by omega)))))

/-- For `1 ≤ k < n`, `twoValNeg n k < twoValPos n k`. -/
theorem twoValNeg_lt_twoValPos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    twoValNeg n k < twoValPos n k := (twoValNeg_neg hk hkn).trans (twoValPos_pos hk hkn)

private lemma twoValPos_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    twoValPos n k ^ 2 = ((n : ℝ) - k) / ((k : ℝ) * n) := by
  rw [twoValPos_def]; exact Real.sq_sqrt (div_pos (sub_pos.mpr (Nat.cast_lt.mpr hkn))
    (mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (by omega)))).le

private lemma twoValNeg_sq {n k : ℕ} (hkn : k < n) :
    twoValNeg n k ^ 2 = (k : ℝ) / (((n : ℝ) - k) * n) := by
  rw [twoValNeg_def, neg_sq]; exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k)
    (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hkn)) (Nat.cast_pos.mpr (by omega))).le)

private lemma mul_twoValPos_add_mul_twoValNeg {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (k : ℝ) * twoValPos n k + ((n : ℝ) - k) * twoValNeg n k = 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hsq : ((k : ℝ) * twoValPos n k) ^ 2 = (((n : ℝ) - k) * (-twoValNeg n k)) ^ 2 := by
    rw [mul_pow, mul_pow, neg_sq, twoValPos_sq hk hkn, twoValNeg_sq hkn]
    field_simp [hk_pos.ne', hn_pos.ne', hnk_pos.ne']
  have heq := (sq_eq_sq₀ (mul_nonneg hk_pos.le (twoValPos_pos hk hkn).le)
    (mul_nonneg hnk_pos.le (neg_pos.mpr (twoValNeg_neg hk hkn)).le)).mp hsq
  rw [mul_neg] at heq; linarith

/-- For `1 ≤ k < n`, `twoValPos n k * twoValNeg n k = -1 / n`. -/
theorem twoValPos_mul_twoValNeg {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    twoValPos n k * twoValNeg n k = -1 / (n : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_ne : (n : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkn)).ne'
  have hb : twoValNeg n k = -((k : ℝ) / ((n : ℝ) - k)) * twoValPos n k := by
    field_simp [hnk_ne]; linarith [mul_twoValPos_add_mul_twoValNeg hk hkn]
  rw [hb, show twoValPos n k * (-((k : ℝ) / ((n : ℝ) - k)) * twoValPos n k) =
    -((k : ℝ) / ((n : ℝ) - k)) * twoValPos n k ^ 2 by ring, twoValPos_sq hk hkn]
  field_simp [hk_ne, hn_ne, hnk_ne]

/-- For `1 ≤ k < n`, `twoValPos n k ^ 2 + 1 / n = 1 / k`. -/
theorem twoValPos_sq_add_inv {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    twoValPos n k ^ 2 + 1 / (n : ℝ) = 1 / (k : ℝ) := by
  rw [twoValPos_sq hk hkn]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  ring

/-- For `k < n`, `twoValNeg n k ^ 2 + 1 / n = 1 / (n - k)`. -/
theorem twoValNeg_sq_add_inv {n k : ℕ} (hkn : k < n) :
    twoValNeg n k ^ 2 + 1 / (n : ℝ) = 1 / ((n : ℝ) - k) := by
  rw [twoValNeg_sq hkn]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), (sub_pos.mpr (Nat.cast_lt.mpr hkn)).ne']
  ring

/-- Complementary-index duality `twoValPos n (n - k) = -twoValNeg n k` for `k ≤ n`. -/
theorem twoValPos_sub_eq_neg_twoValNeg {n k : ℕ} (hkn : k ≤ n) :
    twoValPos n (n - k) = -twoValNeg n k := by
  rw [twoValPos_def, twoValNeg_def, neg_neg, Nat.cast_sub hkn, sub_sub_cancel]

/-- Complementary-index duality `twoValNeg n (n - k) = -twoValPos n k` for `k ≤ n`. -/
theorem twoValNeg_sub_eq_neg_twoValPos {n k : ℕ} (hkn : k ≤ n) :
    twoValNeg n (n - k) = -twoValPos n k := by
  rw [twoValNeg_def, twoValPos_def, Nat.cast_sub hkn, sub_sub_cancel]

private lemma card_filter_val_lt {n k : ℕ} (hkn : k ≤ n) : #{i : Fin n | i.1 < k} = k := by
  have hset : ({i : Fin n | i.1 < k} : Finset (Fin n)) = Finset.univ.map (Fin.castLEEmb hkn) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_apply_twoBlockVec {n k : ℕ} (hkn : k ≤ n) (a b : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (twoBlockVec n k a b i) = (k : ℝ) * g a + ((n : ℝ) - k) * g b := by
  simp_rw [twoBlockVec_apply, apply_ite g, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hk : #{i : Fin n | i.1 < k} = k := card_filter_val_lt hkn
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ i.1 < k)
  rw [hk, Finset.card_univ, Fintype.card_fin] at hcard
  rw [hk, show #{i : Fin n | ¬ i.1 < k} = n - k by omega, Nat.cast_sub hkn]

private lemma dotProduct_self_twoBlockVec {n k : ℕ} (hkn : k ≤ n) (a b : ℝ) :
    twoBlockVec n k a b ⬝ᵥ twoBlockVec n k a b = (k : ℝ) * a ^ 2 + ((n : ℝ) - k) * b ^ 2 := by
  change (∑ i : Fin n, twoBlockVec n k a b i * twoBlockVec n k a b i) = _
  simp_rw [← sq]; exact sum_apply_twoBlockVec hkn a b (fun x ↦ x ^ 2)

private lemma dotProduct_onesVec_twoBlockVec {n k : ℕ} (hkn : k ≤ n) (a b : ℝ) :
    twoBlockVec n k a b ⬝ᵥ onesVec n = (k : ℝ) * a + ((n : ℝ) - k) * b := by
  change (∑ i : Fin n, twoBlockVec n k a b i * onesVec n i) = _
  simp_rw [onesVec_apply, mul_one]; exact sum_apply_twoBlockVec hkn a b id

/-- Closed-form objective `reformulatedObj m (twoBlockVec n k a b) = k a^m + (n - k) b^m`
(`k ≤ n`). -/
theorem reformulatedObj_twoBlockVec (m : ℕ) {n k : ℕ} (hkn : k ≤ n) (a b : ℝ) :
    reformulatedObj m (twoBlockVec n k a b) = (k : ℝ) * a ^ m + ((n : ℝ) - k) * b ^ m := by
  rw [reformulatedObj_apply]; exact sum_apply_twoBlockVec hkn a b (fun x ↦ x ^ m)

/-- For `1 ≤ k < n` and any `π`, `π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)`
lies in `reformulatedFeasibleSet n`. -/
theorem permMatrix_twoBlockVec_mem_reformulatedFeasibleSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (π : Equiv.Perm (Fin n)) :
    π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) ∈
      reformulatedFeasibleSet n := by
  rw [permMatrix_mulVec_mem_reformulatedFeasibleSet_iff, mem_reformulatedFeasibleSet_iff,
    dotProduct_self_twoBlockVec hkn.le, dotProduct_onesVec_twoBlockVec hkn.le]
  refine ⟨?_, mul_twoValPos_add_mul_twoValNeg hk hkn⟩
  rw [twoValPos_sq hk hkn, twoValNeg_sq hkn]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    (sub_pos.mpr (Nat.cast_lt.mpr hkn)).ne']
  ring

/-- Every permuted canonical 2-block vector (`1 ≤ k < n`) is stationary. -/
theorem isReformulatedStationary_permMatrix_twoBlockVec (m : ℕ) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (π : Equiv.Perm (Fin n)) :
    IsReformulatedStationary m
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  rw [isReformulatedStationary_permMatrix_mulVec_iff, isReformulatedStationary_iff]
  let a := twoValPos n k; let b := twoValNeg n k
  have hba : a - b ≠ 0 := sub_ne_zero.mpr (twoValNeg_lt_twoValPos hk hkn).ne'
  let α : ℝ := (a ^ (m - 1) - b ^ (m - 1)) / (a - b)
  refine ⟨α, a ^ (m - 1) - α * a, (isReformulatedKKT_iff m _ _ _).mpr ⟨?_, fun i ↦ ?_⟩⟩
  · simpa [a, b] using permMatrix_twoBlockVec_mem_reformulatedFeasibleSet hk hkn (Equiv.refl _)
  · rw [twoBlockVec_apply]; split_ifs
    · ring
    · linarith [div_mul_cancel₀ (a ^ (m - 1) - b ^ (m - 1)) hba]

/-! ### Section 4.4: Complete Structural Classification of Stationary Points -/

/-- No constant vector belongs to `reformulatedFeasibleSet n`. -/
theorem not_const_mem_reformulatedFeasibleSet (n : ℕ) (c : ℝ) :
    (fun _ : Fin n ↦ c) ∉ reformulatedFeasibleSet n := by
  rw [mem_reformulatedFeasibleSet_iff]; rintro ⟨hnorm, hsum⟩
  simp only [dotProduct, onesVec_apply, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hnorm hsum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num at hnorm
  · rw [(mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hn.ne')] at hnorm
    norm_num at hnorm

private lemma card_filter_ge_lt_of_lt {n : ℕ} (w : Fin n → ℝ) {c : ℝ} {i : Fin n} (hi : w i < c) :
    #{j : Fin n | c ≤ w j} < n := by
  simpa using Finset.card_lt_card (s := {j : Fin n | c ≤ w j}) (t := Finset.univ)
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
      linarith [(Finset.mem_filter.mp (heq.symm ▸ Finset.mem_univ i)).2]⟩)

private lemma twoBlockVec_eq_canonical_of_feasible {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {a b : ℝ} (hba : b < a) (hfeas : twoBlockVec n k a b ∈ reformulatedFeasibleSet n) :
    a = twoValPos n k ∧ b = twoValNeg n k := by
  obtain ⟨hnorm, hsum⟩ := mem_reformulatedFeasibleSet_iff.mp hfeas
  rw [dotProduct_self_twoBlockVec hkn.le] at hnorm
  rw [dotProduct_onesVec_twoBlockVec hkn.le] at hsum
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have ha_pos : 0 < a := pos_of_mul_pos_right
    (by linarith [mul_lt_mul_of_pos_left hba hnk_pos] : 0 < (n : ℝ) * a) hn_pos.le
  have hb_eq : b = -((k : ℝ) / ((n : ℝ) - k)) * a := by field_simp [hnk_pos.ne']; linarith
  have ha_val : a = twoValPos n k := (sq_eq_sq₀ ha_pos.le (twoValPos_pos hk hkn).le).mp <| by
    rw [twoValPos_sq hk hkn]; rw [hb_eq] at hnorm
    field_simp [hk_pos.ne', hn_pos.ne', hnk_pos.ne'] at hnorm ⊢; linarith
  refine ⟨ha_val, ?_⟩
  rw [hb_eq, ha_val]; field_simp [hnk_pos.ne']; linarith [mul_twoValPos_add_mul_twoValNeg hk hkn]

private lemma exists_twoBlockVec_of_lt {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) {a b : ℝ} (hba : b < a)
    (hab : ∀ i : Fin n, u i = a ∨ u i = b) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ π : Equiv.Perm (Fin n),
      u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) := by
  obtain ⟨ia, hia⟩ : ∃ i : Fin n, u i = a := by
    by_contra! h; exact not_const_mem_reformulatedFeasibleSet n b
      (funext (fun i ↦ (hab i).resolve_left (h i)) ▸ hu)
  obtain ⟨ib, hib⟩ : ∃ i : Fin n, u i = b := by
    by_contra! h; exact not_const_mem_reformulatedFeasibleSet n a
      (funext (fun i ↦ (hab i).resolve_right (h i)) ▸ hu)
  let σ := Tuple.sortDesc u; let w := u ∘ σ; let k := #{j : Fin n | a ≤ w j}
  have hk_pos : 1 ≤ k := Finset.one_le_card.mpr ⟨σ⁻¹ ia, by simp [w, hia]⟩
  have hkn : k < n := card_filter_ge_lt_of_lt w (i := σ⁻¹ ib) (by simp [w, hib, hba])
  have hw_eq : w = twoBlockVec n k a b := by
    ext j; rw [twoBlockVec_apply]
    have hlt_iff : j.1 < k ↔ a ≤ w j :=
      Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc u)
    by_cases hj : j.1 < k
    · rw [ite_eq_left hj]; have hge : a ≤ u (σ j) := hlt_iff.mp hj
      exact (hab (σ j)).resolve_right fun h1 ↦ by linarith
    · rw [ite_eq_right hj]
      exact (hab (σ j)).resolve_left fun h1 ↦ hj (hlt_iff.mpr (le_of_eq h1.symm))
  have hu_perm : u = (σ⁻¹).permMatrix ℝ *ᵥ twoBlockVec n k a b := by
    ext i; rw [Matrix.permMatrix_mulVec, Function.comp_apply, ← hw_eq]; simp [w]
  have hfeas_block : twoBlockVec n k a b ∈ reformulatedFeasibleSet n := by
    rw [← permMatrix_mulVec_mem_reformulatedFeasibleSet_iff σ⁻¹, ← hu_perm]; exact hu
  obtain ⟨ha_eq, hb_eq⟩ := twoBlockVec_eq_canonical_of_feasible hk_pos hkn hba hfeas_block
  rw [ha_eq, hb_eq] at hu_perm; exact ⟨k, hk_pos, by omega, σ⁻¹, hu_perm⟩

/-- Every vector `u ∈ reformulatedFeasibleSet n` taking values in `{x, y}` has the canonical
permuted 2-block form with `1 ≤ k ≤ n - 1`. -/
theorem exists_twoBlockVec_of_mem_reformulatedFeasibleSet_of_pair {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) {x y : ℝ} (hxy : ∀ i : Fin n, u i = x ∨ u i = y) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ π : Equiv.Perm (Fin n),
      u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) := by
  have hne : x ≠ y := fun h ↦ not_const_mem_reformulatedFeasibleSet n x
    (funext (fun i ↦ (hxy i).elim id fun hy ↦ hy.trans h.symm) ▸ hu)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact exists_twoBlockVec_of_lt hu hlt fun i ↦ (hxy i).symm
  · exact exists_twoBlockVec_of_lt hu hlt hxy

/-- Every vector `u : Fin n → ℝ` whose entries lie in `{c, d, e}` (`e < d < c`) and attain all
three values has the permuted 3-block form with `p, q, s ≥ 1` and `p + q + s = n`. -/
theorem exists_threeBlockVec_of_three_values {n : ℕ} (u : Fin n → ℝ) {c d e : ℝ}
    (hed : e < d) (hdc : d < c) (hu_mem : ∀ i : Fin n, u i = c ∨ u i = d ∨ u i = e)
    (hc_att : ∃ i : Fin n, u i = c) (hd_att : ∃ i : Fin n, u i = d)
    (he_att : ∃ i : Fin n, u i = e) :
    ∃ p q s : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ s ∧ p + q + s = n ∧
      ∃ π : Equiv.Perm (Fin n), u = π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e := by
  let σ := Tuple.sortDesc u; let w := u ∘ σ
  have hant : Antitone w := Tuple.antitone_sortDesc u
  let A : Finset (Fin n) := {j : Fin n | c ≤ w j}; let B : Finset (Fin n) := {j : Fin n | d ≤ w j}
  obtain ⟨ic, hic⟩ := hc_att; obtain ⟨id', hid⟩ := hd_att; obtain ⟨ie, hie⟩ := he_att
  have hp : 1 ≤ A.card := Finset.one_le_card.mpr ⟨σ⁻¹ ic, by simp [A, w, hic]⟩
  have hAB : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hj ⊢; linarith,
      fun heq ↦ by
        have hmem : σ⁻¹ id' ∈ B := by simp [B, w, hid]
        have hle := (Finset.mem_filter.mp (heq ▸ hmem)).2
        simp only [w, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hid] at hle
        linarith⟩)
  have hBn : B.card < n := card_filter_ge_lt_of_lt w (i := σ⁻¹ ie) (by simp [w, hie, hed])
  have hw_eq : w = threeBlockVec n A.card (B.card - A.card) c d e := by
    ext j; rw [threeBlockVec_apply, show A.card + (B.card - A.card) = B.card by omega]
    have hlt_A : j.1 < A.card ↔ c ≤ w j := Tuple.lt_card_ge_iff_apply_ge_of_antitone hant
    have hlt_B : j.1 < B.card ↔ d ≤ w j := Tuple.lt_card_ge_iff_apply_ge_of_antitone hant
    have hmem : w j = c ∨ w j = d ∨ w j = e := hu_mem (σ j)
    by_cases hj1 : j.1 < A.card
    · rw [ite_eq_left hj1]; rcases hmem with h | h | h <;> linarith [hlt_A.mp hj1]
    · rw [ite_eq_right hj1]; have hnc : ¬ c ≤ w j := fun h ↦ hj1 (hlt_A.mpr h)
      by_cases hj2 : j.1 < B.card
      · rw [ite_eq_left hj2]; rcases hmem with h | h | h
        exacts [absurd (le_of_eq h.symm) hnc, h, by linarith [hlt_B.mp hj2]]
      · rw [ite_eq_right hj2]; have hnd : ¬ d ≤ w j := fun h ↦ hj2 (hlt_B.mpr h)
        rcases hmem with h | h | h
        exacts [absurd (hdc.le.trans (le_of_eq h.symm)) hnd, absurd (le_of_eq h.symm) hnd, h]
  refine ⟨A.card, B.card - A.card, n - B.card, hp, by omega, by omega, by omega, σ⁻¹, ?_⟩
  ext i; rw [Matrix.permMatrix_mulVec, Function.comp_apply, ← hw_eq]; simp [w]

private lemma neg_permMatrix_twoBlockVec {n k : ℕ} (hkn : k ≤ n) (π : Equiv.Perm (Fin n)) :
    -(π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      Equiv.Perm.permMatrix ℝ (π.trans Fin.revPerm) *ᵥ
        twoBlockVec n (n - k) (twoValPos n (n - k)) (twoValNeg n (n - k)) := by
  ext i; rw [Pi.neg_apply, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec, Function.comp_apply,
    Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, twoBlockVec_apply,
    twoBlockVec_apply, twoValPos_sub_eq_neg_twoValNeg hkn, twoValNeg_sub_eq_neg_twoValPos hkn]
  have := Fin.val_rev (π i); have := (π i).2; split_ifs <;> first | rfl | omega

private lemma neg_permMatrix_threeBlockVec {n p q s : ℕ} (hpqs : p + q + s = n) (c d e : ℝ)
    (π : Equiv.Perm (Fin n)) :
    -(π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) =
      Equiv.Perm.permMatrix ℝ (π.trans Fin.revPerm) *ᵥ
        threeBlockVec n s q (-e) (-d) (-c) := by
  ext i; rw [Pi.neg_apply, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec, Function.comp_apply,
    Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, threeBlockVec_apply,
    threeBlockVec_apply]
  have := Fin.val_rev (π i); have := (π i).2; split_ifs <;> first | rfl | omega

/-- For odd `m ≥ 3`, `u` is stationary if and only if
`u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)` with `1 ≤ k ≤ n - 1`. -/
theorem isReformulatedStationary_iff_exists_twoBlockVec_of_odd {m n : ℕ} (hm : 3 ≤ m)
    (hodd : Odd m) {u : Fin n → ℝ} :
    IsReformulatedStationary m u ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ π : Equiv.Perm (Fin n),
      u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) := by
  refine ⟨fun hu ↦ ?_, fun ⟨k, hk, hkn, π, h⟩ ↦
    h ▸ isReformulatedStationary_permMatrix_twoBlockVec m hk (by omega) π⟩
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m u).mp hu
  obtain ⟨huF, hroot⟩ := (isReformulatedKKT_iff m u α β).mp hkkt
  obtain ⟨i₀, _⟩ := exists_ne_zero_of_mem_reformulatedFeasibleSet huF
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ u hne
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ u hne
  refine exists_twoBlockVec_of_mem_reformulatedFeasibleSet_of_pair huF
    (x := u imax) (y := u imin) fun i ↦ ?_
  rcases odd_kktPoly_atMostTwoRoots hm hodd α β (hmin i (Finset.mem_univ i))
    (hmax i (Finset.mem_univ i)) (hroot imin) (hroot i) (hroot imax) with h | h
  exacts [Or.inr h.symm, Or.inl h]

/-- Projective classification for odd `m ≥ 3`: `u` is stationary if and only if either `u` or `-u`
has the canonical 2-block form with `1 ≤ k ≤ n / 2`. -/
theorem isReformulatedStationary_iff_exists_sign_twoBlockVec_le_half_of_odd {m n : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) {u : Fin n → ℝ} :
    IsReformulatedStationary m u ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ ∃ π : Equiv.Perm (Fin n),
      u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) ∨
        -u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) := by
  constructor
  · intro hu
    obtain ⟨k, hk, hkn, π, rfl⟩ :=
      (isReformulatedStationary_iff_exists_twoBlockVec_of_odd hm hodd).mp hu
    by_cases hhalf : k ≤ n / 2
    · exact ⟨k, hk, hhalf, π, Or.inl rfl⟩
    · exact ⟨n - k, by omega, by omega, π.trans Fin.revPerm,
        Or.inr (neg_permMatrix_twoBlockVec (by omega) π)⟩
  · rintro ⟨k, hk, hhalf, π, hu_eq | hneg_eq⟩
    · exact hu_eq ▸ isReformulatedStationary_permMatrix_twoBlockVec m hk (by omega) π
    · have hstat_neg : IsReformulatedStationary m (-u) :=
        hneg_eq ▸ isReformulatedStationary_permMatrix_twoBlockVec m hk (by omega) π
      simpa using hstat_neg.neg (by omega)

private lemma reformulatedObj_twoBlockVec_nonneg_iff_of_odd {m n k : ℕ} (hm : 3 ≤ m)
    (hodd : Odd m) (hk : 1 ≤ k) (hkn : k < n) :
    0 ≤ reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) ↔ k ≤ n / 2 := by
  obtain ⟨r, rfl⟩ := hodd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hfac : reformulatedObj (2 * r + 1) (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      ((k : ℝ) * twoValPos n k) * ((twoValPos n k ^ 2) ^ r - (twoValNeg n k ^ 2) ^ r) := by
    rw [reformulatedObj_twoBlockVec (2 * r + 1) hkn.le, pow_succ, pow_succ, pow_mul, pow_mul]
    linear_combination (twoValNeg n k ^ 2) ^ r * mul_twoValPos_add_mul_twoValNeg hk hkn
  rw [hfac, mul_nonneg_iff_of_pos_left (mul_pos hk_pos (twoValPos_pos hk hkn)), sub_nonneg,
    pow_le_pow_iff_left₀ (sq_nonneg _) (sq_nonneg _) (by omega : r ≠ 0), twoValPos_sq hk hkn,
    twoValNeg_sq hkn, div_le_div_iff₀ (by positivity) (by positivity),
    show (k : ℝ) * ((k : ℝ) * n) = (k : ℝ) ^ 2 * n by ring,
    show ((n : ℝ) - k) * (((n : ℝ) - k) * n) = ((n : ℝ) - k) ^ 2 * n by ring,
    mul_le_mul_iff_left₀ hn_pos, sq_le_sq₀ hk_pos.le hnk_pos.le]
  constructor <;> intro h
  · have : 2 * k ≤ n := by exact_mod_cast (by linarith : 2 * (k : ℝ) ≤ n)
    omega
  · have : 2 * (k : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
    linarith

/-- Nonnegative-objective selection for odd `m ≥ 3`: `u` is stationary with
`0 ≤ reformulatedObj m u` iff `u` has the canonical 2-block form with `1 ≤ k ≤ n / 2`. -/
theorem isReformulatedStationary_and_obj_nonneg_iff_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {u : Fin n → ℝ} :
    IsReformulatedStationary m u ∧ 0 ≤ reformulatedObj m u ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) := by
  refine ⟨fun ⟨hu, hobj⟩ ↦ ?_, fun ⟨k, hk, hhalf, π, h⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hkn, π, rfl⟩ :=
      (isReformulatedStationary_iff_exists_twoBlockVec_of_odd hm hodd).mp hu
    rw [reformulatedObj_permMatrix_mulVec] at hobj
    exact ⟨k, hk, (reformulatedObj_twoBlockVec_nonneg_iff_of_odd hm hodd hk (by omega)).mp hobj,
      π, rfl⟩
  · rw [h, reformulatedObj_permMatrix_mulVec]
    exact ⟨isReformulatedStationary_permMatrix_twoBlockVec m hk (by omega) π,
      (reformulatedObj_twoBlockVec_nonneg_iff_of_odd hm hodd hk (by omega)).mpr hhalf⟩

/-- Structural classification for even `m ≥ 4`: every stationary point `u` either has the
canonical permuted 2-block form (`1 ≤ k ≤ n - 1`) or the permuted 3-block form (`p, q, s ≥ 1`,
`p + q + s = n`, `e < d < c`). -/
theorem isReformulatedStationary_even_structure {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {u : Fin n → ℝ} (hu : IsReformulatedStationary m u) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) ∨
      (∃ p q s : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ s ∧ p + q + s = n ∧
        ∃ c d e : ℝ, e < d ∧ d < c ∧
          ∃ π : Equiv.Perm (Fin n), u = π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) := by
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m u).mp hu
  obtain ⟨huF, hroot⟩ := (isReformulatedKKT_iff m u α β).mp hkkt
  let S : Finset ℝ := Finset.univ.image u
  have hS_root : ∀ x ∈ S, x ^ (m - 1) - α * x - β = 0 := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hroot i
  have hS_le : S.card ≤ 3 := by
    by_contra! hgt; let emb := Finset.orderEmbOfFin S rfl
    have h := even_kktPoly_atMostThreeRoots hm heven α β
      (emb.strictMono (by change (0 : ℕ) < 1; omega)).le
      (emb.strictMono (by change (1 : ℕ) < 2; omega)).le
      (emb.strictMono (by change (2 : ℕ) < 3; omega)).le
      (hS_root _ (Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩))
      (hS_root _ (Finset.orderEmbOfFin_mem S rfl ⟨1, by omega⟩))
      (hS_root _ (Finset.orderEmbOfFin_mem S rfl ⟨2, by omega⟩))
      (hS_root _ (Finset.orderEmbOfFin_mem S rfl ⟨3, by omega⟩))
    rcases h with h | h | h <;> have := emb.injective h <;> simp [Fin.ext_iff] at this
  have hS_ge : 2 ≤ S.card := by
    by_contra! hlt
    obtain ⟨i₀, _⟩ := exists_ne_zero_of_mem_reformulatedFeasibleSet huF
    have hpos : 0 < S.card :=
      Finset.card_pos.mpr ⟨u i₀, Finset.mem_image_of_mem u (Finset.mem_univ i₀)⟩
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    have hall : ∀ i : Fin n, u i = c := fun i ↦ by
      have hmem : u i ∈ S := Finset.mem_image_of_mem u (Finset.mem_univ i)
      rwa [hc, Finset.mem_singleton] at hmem
    exact not_const_mem_reformulatedFeasibleSet n c (funext hall ▸ huF)
  rcases (by omega : S.card = 2 ∨ S.card = 3) with hcard2 | hcard3
  · obtain ⟨x, y, _, hxy_eq⟩ := Finset.card_eq_two.mp hcard2
    refine Or.inl (exists_twoBlockVec_of_mem_reformulatedFeasibleSet_of_pair huF
      (x := x) (y := y) fun i ↦ ?_)
    have hmem : u i ∈ S := Finset.mem_image_of_mem u (Finset.mem_univ i)
    simpa [hxy_eq] using hmem
  · let emb := Finset.orderEmbOfFin S hcard3
    have hed : emb 0 < emb 1 := emb.strictMono (by decide)
    have hdc : emb 1 < emb 2 := emb.strictMono (by decide)
    obtain ⟨ie, _, hie⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard3 0)
    obtain ⟨id', _, hid⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard3 1)
    obtain ⟨ic, _, hic⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard3 2)
    have hu_cde : ∀ i : Fin n, u i = emb 2 ∨ u i = emb 1 ∨ u i = emb 0 := fun i ↦ by
      have hmem : u i ∈ (S : Set ℝ) := Finset.mem_image_of_mem u (Finset.mem_univ i)
      rw [← Finset.range_orderEmbOfFin S hcard3] at hmem
      obtain ⟨r, hr⟩ := hmem; fin_cases r
      exacts [Or.inr (Or.inr hr.symm), Or.inr (Or.inl hr.symm), Or.inl hr.symm]
    obtain ⟨p, q, s, hp, hq, hs, hpqs, π, hu_eq⟩ :=
      exists_threeBlockVec_of_three_values u hed hdc hu_cde ⟨ic, hic⟩ ⟨id', hid⟩ ⟨ie, hie⟩
    exact Or.inr ⟨p, q, s, hp, hq, hs, hpqs, emb 2, emb 1, emb 0, hed, hdc, π, hu_eq⟩

private lemma dotProduct_onesVec_threeBlockVec {n p q s : ℕ} (hpqs : p + q + s = n) (c d e : ℝ) :
    threeBlockVec n p q c d e ⬝ᵥ onesVec n = (p : ℝ) * c + (q : ℝ) * d + (s : ℝ) * e := by
  have hadd : threeBlockVec n p q c d e =
      twoBlockVec n p c d + twoBlockVec n (p + q) 0 (e - d) := by
    ext i; simp only [Pi.add_apply, threeBlockVec_apply, twoBlockVec_apply]
    split_ifs <;> first | omega | ring
  have hn : (n : ℝ) = p + q + s := by exact_mod_cast hpqs.symm
  rw [hadd, add_dotProduct, dotProduct_onesVec_twoBlockVec (by omega),
    dotProduct_onesVec_twoBlockVec (by omega), Nat.cast_add, hn]; ring

/-- Projective classification for even `m ≥ 4`: up to replacing `u` by `-u`, either `u` is a
permuted 2-block vector (`1 ≤ k ≤ n / 2`) or a permuted 3-block vector (`p, q, s ≥ 1`,
`p + q + s = n`, `e < d ≤ 0 < c`). -/
theorem isReformulatedStationary_even_projective_structure {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {u : Fin n → ℝ} (hu : IsReformulatedStationary m u) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) ∨
          -u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) ∨
      (∃ p q s : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ s ∧ p + q + s = n ∧
        ∃ c d e : ℝ, e < d ∧ d ≤ 0 ∧ 0 < c ∧ ∃ π : Equiv.Perm (Fin n),
          u = π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e ∨
            -u = π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) := by
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m u).mp hu
  have huF := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  rcases isReformulatedStationary_even_structure hm heven hu with
    ⟨k, hk, hkn, π, hu_eq⟩ | ⟨p, q, s, hp, hq, hs, hpqs, c, d, e, hed, hdc, π, hu_eq⟩
  · by_cases hhalf : k ≤ n / 2
    · exact Or.inl ⟨k, hk, hhalf, π, Or.inl hu_eq⟩
    · exact Or.inl ⟨n - k, by omega, by omega, π.trans Fin.revPerm,
        Or.inr (hu_eq ▸ neg_permMatrix_twoBlockVec (by omega) π)⟩
  · refine Or.inr ?_
    have hfeas3 : threeBlockVec n p q c d e ∈ reformulatedFeasibleSet n := by
      rw [← permMatrix_mulVec_mem_reformulatedFeasibleSet_iff π, ← hu_eq]; exact huF
    have hsum0 : (p : ℝ) * c + (q : ℝ) * d + (s : ℝ) * e = 0 :=
      (dotProduct_onesVec_threeBlockVec hpqs c d e).symm.trans
        (mem_reformulatedFeasibleSet_iff.mp hfeas3).2
    have hn_eq : (n : ℝ) = p + q + s := by exact_mod_cast hpqs.symm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc_pos : 0 < c := pos_of_mul_pos_right (by
      rw [hn_eq, add_mul, add_mul]
      linarith [mul_lt_mul_of_pos_left hdc (Nat.cast_pos.mpr hq : (0 : ℝ) < q),
        mul_lt_mul_of_pos_left (hed.trans hdc) (Nat.cast_pos.mpr hs : (0 : ℝ) < s)]) hn0
    have he_neg : e < 0 := neg_of_mul_neg_right (by
      rw [hn_eq, add_mul, add_mul]
      linarith [mul_lt_mul_of_pos_left (hed.trans hdc) (Nat.cast_pos.mpr hp : (0 : ℝ) < p),
        mul_lt_mul_of_pos_left hed (Nat.cast_pos.mpr hq : (0 : ℝ) < q)]) hn0
    by_cases hd0 : d ≤ 0
    · exact ⟨p, q, s, hp, hq, hs, hpqs, c, d, e, hed, hd0, hc_pos, π, Or.inl hu_eq⟩
    · exact ⟨s, q, p, hs, hq, hp, by omega, -e, -d, -c, by linarith, by linarith, by linarith,
        π.trans Fin.revPerm, Or.inr (hu_eq ▸ neg_permMatrix_threeBlockVec hpqs c d e π)⟩

/-! ### Section 4.5: Regular Simplex Frame Columns and `k = 1` Eigenpairs -/

private lemma transpose_mulVec_frameCol_apply {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (j i : Fin n) :
    (Wᵀ *ᵥ (W.frameCol j).ofLp) i = if i = j then 1 else -1 / ((n : ℝ) - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))).ne'
  have hgram : (Wᵀ *ᵥ (W.frameCol j).ofLp) i = (Wᵀ * W) i j := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.frameCol_apply]
  rw [hgram, gram_eq_regularSimplexFrame hn hW]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hn_ne, hn1_ne]

private lemma permMatrix_mulVec_twoBlockVec_one_apply {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) (a b : ℝ) (i : Fin n) :
    (π.permMatrix ℝ *ᵥ twoBlockVec n 1 a b) i = if i = π⁻¹ ⟨0, hn⟩ then a else b := by
  rw [Matrix.permMatrix_mulVec, Function.comp_apply, twoBlockVec_apply]
  have h0 : (π i).1 < 1 ↔ i = π⁻¹ ⟨0, hn⟩ :=
    (show (π i).1 < 1 ↔ π i = ⟨0, hn⟩ by
      rw [Fin.ext_iff]; change (π i).1 < 1 ↔ (π i).1 = 0; omega).trans
      ⟨fun h ↦ by simpa [Equiv.Perm.inv_def] using congrArg π.symm h, fun h ↦ by simp [h]⟩
  by_cases hi : i = π⁻¹ ⟨0, hn⟩
  · rw [ite_eq_left (h0.mpr hi), ite_eq_left hi]
  · rw [ite_eq_right (mt h0.mp hi), ite_eq_right hi]

/-- Under `simplexCoordMap W`, the `j`-th column of a regular simplex frame `W` (`n ≥ 3`) maps to
the `k = 1` canonical 2-block vector permuted by `Equiv.swap ⟨0, _⟩ j`. -/
theorem simplexCoordMap_frameCol_eq {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (j : Fin n) :
    simplexCoordMap W (W.frameCol j).ofLp =
      (Equiv.swap ⟨0, by omega⟩ j).permMatrix ℝ *ᵥ
        twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) := by
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))).ne'
  have hpos1 : Real.sqrt (((n : ℝ) - 1) / n) = twoValPos n 1 := by rw [twoValPos_def]; simp
  ext i
  rw [simplexCoordMap_apply, transpose_mulVec_frameCol_apply (by omega) hW j i,
    permMatrix_mulVec_twoBlockVec_one_apply (by omega),
    show (Equiv.swap ⟨0, by omega⟩ j)⁻¹ ⟨0, by omega⟩ = j by simp, hpos1]
  split_ifs
  · exact mul_one _
  · have hrel := mul_twoValPos_add_mul_twoValNeg (le_refl 1) (by omega : 1 < n)
    rw [Nat.cast_one, one_mul] at hrel; field_simp [hn1_ne]; linarith

/-- For `n ≥ 3` and any `π`, the `k = 1` permuted 2-block vector equals
`simplexCoordMap W (W.frameCol j).ofLp` for a column `j`, with inverse `(W.frameCol j).ofLp`. -/
theorem exists_frameCol_of_permMatrix_twoBlockVec_one {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (π : Equiv.Perm (Fin n)) :
    ∃ j : Fin n,
      π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) =
        simplexCoordMap W (W.frameCol j).ofLp ∧
      simplexCoordInv W (π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) =
        (W.frameCol j).ofLp := by
  let j : Fin n := π⁻¹ ⟨0, by omega⟩
  have heq : π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) =
      simplexCoordMap W (W.frameCol j).ofLp := by
    rw [simplexCoordMap_frameCol_eq hn hW j]; ext i
    rw [permMatrix_mulVec_twoBlockVec_one_apply (by omega),
      permMatrix_mulVec_twoBlockVec_one_apply (by omega)]; simp [j]
  exact ⟨j, heq, by rw [heq, simplexCoordInv_simplexCoordMap (by omega) hW]⟩

/-- Every column `(W.frameCol j).ofLp` of a regular simplex frame `W` (`n ≥ 3`) forms a real
E-eigenpair of `regularSimplexTensor m W` (`m ≥ 1`) with eigenvalue
`1 - (-1 / (n - 1)) ^ (m - 1)`. -/
theorem isZEigenpair_regularSimplexTensor_frameCol {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (j : Fin n) :
    (regularSimplexTensor m W).IsZEigenpair
      (1 - (-1 / ((n : ℝ) - 1)) ^ (m - 1)) (W.frameCol j).ofLp := by
  rw [CubicTensor.isZEigenpair_iff]
  refine ⟨by simpa [Matrix.mulVec, dotProduct, Matrix.frameCol_apply] using
    transpose_mulVec_frameCol_apply (by omega) hW j j, ?_⟩
  rw [vecContract_regularSimplexTensor hm]
  let c₂ : ℝ := (-1 / ((n : ℝ) - 1)) ^ (m - 1)
  have hvec : (fun k : Fin n ↦ ((Wᵀ *ᵥ (W.frameCol j).ofLp) k) ^ (m - 1)) =
      (1 - c₂) • (fun k : Fin n ↦ if k = j then (1 : ℝ) else 0) + c₂ • onesVec n := by
    ext k; rw [transpose_mulVec_frameCol_apply (by omega) hW j k]
    by_cases hkj : k = j <;> simp [hkj, c₂]
  have hej : W *ᵥ (fun k : Fin n ↦ if k = j then (1 : ℝ) else 0) = (W.frameCol j).ofLp := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.frameCol_apply]
  rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hej,
    mulVec_onesVec_eq_zero (by omega) hW, smul_zero, add_zero]

end Papers.arxiv_2303_00274
