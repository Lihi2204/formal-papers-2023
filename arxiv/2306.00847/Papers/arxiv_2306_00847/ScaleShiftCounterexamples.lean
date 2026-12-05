module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.ReturnUbiquity

/-!
# Sparse-Scale Shift Counterexamples for `arXiv:2306.00847v2`

Formalizes the counterexamples (`sparse_scale_shift_counterexample` and
`actual_matrix_scale_shift_counterexample`) showing that the unguarded `2^(ℓ_i) ↦ u_i` scale shift
in the divergence check at `main.tex:738–740` fails for `0 < ε < 1` along sparse return
sequences, while Theorem 1.3 itself holds unconditionally via `ExactMain.lean`.
All results use only standard Lean axioms.

## Main declarations

* `sparse_scale_shift_counterexample`: abstract sparse sequence `ℓ_i = 2^i` and decreasing positive
  weight `ψ` with `∑ 2^(ℓ_i) ψ(2^(ℓ_i)) = ∞` and `∑ 2^(ℓ_i) ψ(2 · 2^(ℓ_i)) < ∞`.
* `actual_matrix_scale_shift_counterexample`: concrete non-singular `1 × 1` matrix `A`, `ε = 1/3`,
  and decreasing positive weight `ψ` with `∑ 2^(ℓ_i) ψ(2^(ℓ_i)) = ∞` while
  `∑ ψ(u_i) / ρ(u_i) < ∞`.

## Source correspondence

* `main.tex` (Section 4, lines 738–740): analyzes the asserted
  equivalence between `∑ ψ(u_i)^s / ρ(u_i)^m` and `∑ ψ(2^(ℓ_i))^s / ρ(2^(ℓ_i))^m` in the proof
  of Theorem 1.3.

## Formalization notes

Whenever `0 < ε < 1`, the scale factor `(1 / 2) * (ε^(-m) + 1) > 1` pushes `u_i` strictly past
`2^(ℓ_i)`. For sparse return sequences and step-like decreasing weights `ψ`, replacing `2^(ℓ_i)`
by `u_i` turns a divergent series into a convergent one. Theorem 1.3 itself remains true without
any extra hypothesis on `ψ` or `ε` and is proved unconditionally at exact scale `2^(ℓ_i)` in
`ExactMain.lean` (`kurzweil_nonSingular_hausdorffMeasure_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Sparse-Scale Counterexamples (`main.tex:738–740`) -/

/-- For a sparse increasing sequence `ℓ_i = 2 ^ i` and scale factor `c = 2`, there exists a
strictly positive decreasing weight `ψ` (`IsDecreasingWeight ψ`) such that
`∑_{i=0}^∞ 2^(ℓ_i) ψ(2^(ℓ_i)) = ∞` while `∑_{i=0}^∞ 2^(ℓ_i) ψ(2 · 2^(ℓ_i)) < ∞`. This
shows that the unguarded scale-shift proof step from `2^(ℓ_i)` to
`u_i = ⌊(1/2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊ > 2^(ℓ_i)` at `main.tex:738–740` does not hold in general
for sparse return sequences, while the main Hausdorff divergence result itself holds unconditionally
via `ExactMain.lean`. -/
theorem sparse_scale_shift_counterexample :
    ∃ (ℓ : ℕ → ℕ) (ψ : ℝ → ℝ),
      StrictMono ℓ ∧
      IsDecreasingWeight ψ ∧
      ¬Summable (fun i : ℕ ↦ (2 : ℝ) ^ (ℓ i) * ψ ((2 : ℝ) ^ (ℓ i))) ∧
      Summable (fun i : ℕ ↦ (2 : ℝ) ^ (ℓ i) * ψ (2 * (2 : ℝ) ^ (ℓ i))) := by
  classical
  let ℓ : ℕ → ℕ := fun i ↦ 2 ^ i
  let ψ : ℝ → ℝ := fun r ↦
    if h : ∃ i : ℕ, r ≤ (2 : ℝ) ^ (ℓ i) then ((2 : ℝ) ^ (ℓ (Nat.find h)))⁻¹ else 0
  have hex_all : ∀ r : ℝ, ∃ i : ℕ, r ≤ (2 : ℝ) ^ (ℓ i) := fun r ↦ by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt r one_lt_two
    exact ⟨i, hi.le.trans (pow_le_pow_right₀ one_le_two Nat.lt_two_pow_self.le)⟩
  have hℓ_gap : ∀ i : ℕ, ℓ i + 1 ≤ ℓ (i + 1) := fun i ↦ by
    dsimp only [ℓ]; have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; rw [pow_succ']; omega
  have hℓ_mono : StrictMono ℓ := strictMono_nat_of_lt_succ fun i ↦ by have := hℓ_gap i; omega
  have hψ_at : ∀ i : ℕ, ψ ((2 : ℝ) ^ (ℓ i)) = ((2 : ℝ) ^ (ℓ i))⁻¹ := fun i ↦ by
    have hex : ∃ k : ℕ, (2 : ℝ) ^ (ℓ i) ≤ (2 : ℝ) ^ (ℓ k) := ⟨i, le_rfl⟩
    dsimp only [ψ]; simp only [hex, ↓reduceDIte]
    have hge : i ≤ Nat.find hex := by
      by_contra! hlt
      linarith [Nat.find_spec hex, pow_lt_pow_right₀ (one_lt_two : (1 : ℝ) < 2) (hℓ_mono hlt)]
    rw [le_antisymm (Nat.find_min' hex le_rfl) hge]
  have hψ_two_at : ∀ i : ℕ, ψ (2 * (2 : ℝ) ^ (ℓ i)) = ((2 : ℝ) ^ (ℓ (i + 1)))⁻¹ := fun i ↦ by
    have hle_next : 2 * (2 : ℝ) ^ (ℓ i) ≤ (2 : ℝ) ^ (ℓ (i + 1)) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (hℓ_gap i)
    have hex : ∃ k : ℕ, 2 * (2 : ℝ) ^ (ℓ i) ≤ (2 : ℝ) ^ (ℓ k) := ⟨i + 1, hle_next⟩
    dsimp only [ψ]; simp only [hex, ↓reduceDIte]
    have hge : i + 1 ≤ Nat.find hex := by
      by_contra! hlt
      have hpow_le : (2 : ℝ) ^ (ℓ (Nat.find hex)) ≤ (2 : ℝ) ^ (ℓ i) :=
        pow_le_pow_right₀ one_le_two (hℓ_mono.monotone (Nat.lt_succ_iff.mp hlt))
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ i) := by positivity
      linarith [Nat.find_spec hex]
    rw [le_antisymm (Nat.find_min' hex hle_next) hge]
  have hψ_pos : ∀ r > 0, 0 < ψ r := fun r _ ↦ by
    have h := hex_all r; dsimp only [ψ]; simp only [h, ↓reduceDIte]; positivity
  have hψ_anti : AntitoneOn ψ (Set.Ioi 0) := fun a _ b _ hab ↦ by
    have ha := hex_all a; have hb := hex_all b
    dsimp only [ψ]; simp only [ha, hb, ↓reduceDIte]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (hℓ_mono.monotone
        (Nat.find_min' ha (hab.trans (Nat.find_spec hb)))))
  refine ⟨ℓ, ψ, hℓ_mono, ⟨hψ_anti, hψ_pos⟩, ?_, ?_⟩
  · have hconst : (fun i : ℕ ↦ (2 : ℝ) ^ (ℓ i) * ψ ((2 : ℝ) ^ (ℓ i))) = fun _ ↦ 1 := by
      ext i; rw [hψ_at i, mul_inv_cancel₀ (by positivity)]
    rw [hconst, summable_const_iff]; exact one_ne_zero
  · have hbound : ∀ i : ℕ, (2 : ℝ) ^ (ℓ i) * ψ (2 * (2 : ℝ) ^ (ℓ i)) ≤ (1 / 2 : ℝ) ^ i := fun i ↦ by
      rw [hψ_two_at i, show ℓ (i + 1) = ℓ i + ℓ i by dsimp only [ℓ]; rw [pow_succ', two_mul],
        pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ one_le_two Nat.lt_two_pow_self.le)).trans_eq (by rw [one_div, inv_pow])
    exact Summable.of_nonneg_of_le (fun i ↦ by
        have := hψ_pos (2 * (2 : ℝ) ^ (ℓ i)) (by positivity); positivity) hbound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private def liouvilleExp : ℕ → ℕ
  | 0 => 4
  | k + 1 => 4 * liouvilleExp k + 10

private lemma liouvilleExp_ge_four (k : ℕ) : 4 ≤ liouvilleExp k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => dsimp [liouvilleExp]; omega

private lemma liouvilleExp_strictMono : StrictMono liouvilleExp :=
  strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [liouvilleExp]; have := liouvilleExp_ge_four k; omega

private lemma liouvilleExp_add_le (k j : ℕ) : liouvilleExp k + j ≤ liouvilleExp (j + k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := liouvilleExp_strictMono (show j + k < j + 1 + k by omega)
    omega

/-- Concrete non-singular `1 × 1` matrix counterexample to the unguarded `2^(ℓ_i) ↦ u_i`
scale-shift step in the ubiquity divergence check at `main.tex:738–740` (while the main
Hausdorff divergence result itself holds unconditionally via `ExactMain.lean`): there exist a
non-singular matrix `A ∈ M_{1,1}(ℝ)`, `ε > 0` with infinite `returnSet A ε`, and a strictly
positive decreasing weight `ψ` such that `∑ 2^(ℓ_i) ψ(2^(ℓ_i)) = ∞` while
`∑ ψ(u_i) / ρ(u_i) < ∞`. -/
theorem actual_matrix_scale_shift_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (ε : ℝ) (ψ : ℝ → ℝ),
      0 < ε ∧ IsNonSingularMatrix A ∧ (returnSet A ε).Infinite ∧
      IsDecreasingWeight ψ ∧
      ¬Summable (fun i : ℕ ↦
        (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (1 : ℝ)) *
          (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ (1 : ℝ)) ∧
      Summable (fun i : ℕ ↦
        (ψ (returnUpperSeq A ε i)) ^ (1 : ℝ) /
          (returnUbiquityFn 1 1 ε (returnUpperSeq A ε i)) ^ (1 : ℝ)) := by
  classical
  have hsum_α : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (liouvilleExp j)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ pow_le_pow_of_le_one (by positivity) (by norm_num)
        (liouvilleExp_strictMono.id_le j))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let α : ℝ := ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (liouvilleExp j)
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ α)
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ (liouvilleExp j)
  let R : ℕ → ℝ := fun k ↦ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (liouvilleExp (j + (k + 1)))
  let M : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range (k + 1), 2 ^ (liouvilleExp k - liouvilleExp j)
  have hα_split : ∀ k : ℕ, S k + R k = α := fun k ↦ hsum_α.sum_add_tsum_nat_add (k + 1)
  have hR_nn : ∀ k : ℕ, 0 ≤ R k := fun _ ↦ tsum_nonneg fun _ ↦ by positivity
  have hR_le : ∀ k : ℕ, R k ≤ 2 * (2 : ℝ)⁻¹ ^ (liouvilleExp (k + 1)) := fun k ↦ by
    have hsum_R : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (liouvilleExp (j + (k + 1)))) :=
      (summable_nat_add_iff (k + 1)).mpr hsum_α
    have hsum_dom : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (liouvilleExp (k + 1)) * (2 : ℝ)⁻¹ ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle := hsum_R.tsum_le_tsum (fun j ↦ by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (liouvilleExp_add_le (k + 1) j))
      hsum_dom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      mul_comm] at hle
    exact hle.trans_eq (by norm_num)
  have hS_eq : ∀ k : ℕ, S k = (M k : ℝ) * (2 : ℝ)⁻¹ ^ (liouvilleExp k) := fun k ↦ by
    dsimp only [S, M]; rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : liouvilleExp j ≤ liouvilleExp k :=
      liouvilleExp_strictMono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, inv_pow, ← one_div, ← one_div,
      mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
    norm_cast
    rw [← pow_add, Nat.sub_add_cancel hjk]
  have hM_odd : ∀ k : ℕ, M k % 2 = 1 := fun k ↦ by
    dsimp only [M]; rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have hdvd : 2 ∣ ∑ j ∈ Finset.range k, 2 ^ (liouvilleExp k - liouvilleExp j) :=
      Finset.dvd_sum fun j hj ↦ dvd_pow_self 2 (by
        have := liouvilleExp_strictMono (Finset.mem_range.mp hj); omega)
    omega
  have hdist_eq : ∀ q : Fin 1 → ℤ,
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) = |(q 0 : ℝ) * α - round ((q 0 : ℝ) * α)| := fun q ↦ by
    rw [distIntVec_eq_sup']
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  have hnorm_q : ∀ q : Fin 1 → ℤ, ‖q‖ = ((q 0).natAbs : ℝ) := fun q ↦ by
    rw [Pi.norm_def]; simp [coe_nnNorm, Int.norm_eq_abs, Int.cast_abs]
  have h_e_mem : ∀ k : ℕ, liouvilleExp k ∈ returnSet A (1 / 3) := fun k ↦ by
    refine ⟨by have := liouvilleExp_ge_four k; omega, fun q hq hqn ↦ ?_⟩
    set z : ℤ := q 0
    have hz_ne : z ≠ 0 := fun h0 ↦ hq (funext fun i ↦ by fin_cases i; exact h0)
    have hz_abs_lt : z.natAbs < 2 ^ (liouvilleExp k) := by
      have : (z.natAbs : ℝ) < ((2 ^ (liouvilleExp k) : ℕ) : ℝ) := by
        simpa [hnorm_q q] using hqn
      exact_mod_cast this
    set p : ℤ := round ((z : ℝ) * α)
    have hnum_ne : z * (M k : ℤ) - p * (2 ^ (liouvilleExp k) : ℤ) ≠ 0 := fun h0 ↦ by
      have heq : z * (M k : ℤ) = p * (2 ^ (liouvilleExp k) : ℤ) := sub_eq_zero.mp h0
      have hnat : z.natAbs * M k = p.natAbs * 2 ^ (liouvilleExp k) := by
        have := congrArg Int.natAbs heq; simpa [Int.natAbs_mul] using this
      have hdvd : 2 ^ (liouvilleExp k) ∣ z.natAbs * M k := ⟨p.natAbs, by rw [hnat, mul_comm]⟩
      have hcop : Nat.Coprime (2 ^ (liouvilleExp k)) (M k) :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hM_odd k))).pow_left _
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz_ne) (hcop.dvd_of_dvd_mul_right hdvd)
      omega
    have hS_lb : (2 : ℝ)⁻¹ ^ (liouvilleExp k) ≤ |(z : ℝ) * S k - (p : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |((z * (M k : ℤ) - p * (2 ^ (liouvilleExp k) : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hnum_ne
      have hfac : |(z : ℝ) * S k - (p : ℝ)| =
          |((z * (M k : ℤ) - p * (2 ^ (liouvilleExp k) : ℤ) : ℤ) : ℝ)| *
            (2 : ℝ)⁻¹ ^ (liouvilleExp k) := by
        rw [← abs_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (liouvilleExp k) by positivity),
          ← abs_mul, hS_eq k]
        congr 1; push_cast
        rw [sub_mul, inv_pow, mul_assoc, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rw [hfac]; nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (liouvilleExp k) by positivity]
    have hR_ub : |(z : ℝ) * R k| ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (liouvilleExp k) := by
      have hz_le : |(z : ℝ)| ≤ (2 : ℝ) ^ (liouvilleExp k) := by
        have : |(z : ℝ)| = (z.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [this]; exact_mod_cast hz_abs_lt.le
      rw [abs_mul, abs_of_nonneg (hR_nn k)]
      have h1 : |(z : ℝ)| * R k ≤ (2 : ℝ) ^ (liouvilleExp k) *
          (2 * (2 : ℝ)⁻¹ ^ (liouvilleExp (k + 1))) :=
        mul_le_mul hz_le (hR_le k) (hR_nn k) (by positivity)
      have hexp : 2 * liouvilleExp k + 3 ≤ liouvilleExp (k + 1) := by
        dsimp [liouvilleExp]; have := liouvilleExp_ge_four k; omega
      have h2 : (2 : ℝ)⁻¹ ^ (liouvilleExp (k + 1)) ≤ (2 : ℝ)⁻¹ ^ (2 * liouvilleExp k + 3) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hexp
      refine h1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 zero_le_two) (by positivity)).trans_eq ?_)
      rw [show 2 * liouvilleExp k + 3 = liouvilleExp k + liouvilleExp k + 3 by omega,
        pow_add, pow_add, inv_pow, inv_pow]
      have hne : (2 : ℝ) ^ (liouvilleExp k) ≠ 0 := by positivity
      field_simp [hne]; ring
    have htri : |(z : ℝ) * S k - (p : ℝ)| - |(z : ℝ) * R k| ≤ |(z : ℝ) * α - (p : ℝ)| := by
      have heq : (z : ℝ) * α - (p : ℝ) = ((z : ℝ) * S k - (p : ℝ)) + (z : ℝ) * R k := by
        rw [← hα_split k]; ring
      rw [heq]; linarith [abs_sub_abs_le_abs_add ((z : ℝ) * S k - (p : ℝ)) ((z : ℝ) * R k)]
    rw [hdist_eq q, show (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * (liouvilleExp k : ℝ)) =
        (2 : ℝ)⁻¹ ^ (liouvilleExp k) by
      simp [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]]
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (liouvilleExp k) := by positivity
    change (2 : ℝ)⁻¹ ^ (liouvilleExp k) ≤ |(z : ℝ) * S k - (p : ℝ)| at hS_lb
    change |(z : ℝ) * R k| ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (liouvilleExp k) at hR_ub
    change (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (liouvilleExp k) ≤ |(z : ℝ) * α - (p : ℝ)|
    linarith
  have h_gap_not_mem : ∀ k ℓ : ℕ, liouvilleExp k + 1 ≤ ℓ →
      ℓ ≤ liouvilleExp (k + 1) - liouvilleExp k - 3 → ℓ ∉ returnSet A (1 / 3) := by
    intro k ℓ hlo hhi hmem
    let q : Fin 1 → ℤ := fun _ ↦ (2 ^ (liouvilleExp k) : ℤ)
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; dsimp [q] at this; exact (pow_ne_zero _ two_ne_zero) this
    have hq_norm : ‖q‖ < (2 : ℝ) ^ ℓ := by
      rw [hnorm_q q]; dsimp [q]
      rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_lt_pow_right₀ one_lt_two (by omega)
    have hlb := hmem.2 q hq_ne hq_norm
    have hub : distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ := by
      rw [hdist_eq q]
      have hround := round_le ((q 0 : ℝ) * α) (M k : ℤ)
      have hmul_eq : (q 0 : ℝ) * α - ((M k : ℤ) : ℝ) = (2 : ℝ) ^ (liouvilleExp k) * R k := by
        dsimp [q]; rw [← hα_split k, hS_eq k]; push_cast
        rw [mul_add, mul_left_comm ((2 : ℝ) ^ (liouvilleExp k)), inv_pow,
          mul_inv_cancel₀ (by positivity), mul_one, add_sub_cancel_left]
      rw [hmul_eq, abs_of_nonneg (mul_nonneg (by positivity) (hR_nn k))] at hround
      have h1 := hround.trans (mul_le_mul_of_nonneg_left (hR_le k) (by positivity))
      have h2 : (2 : ℝ)⁻¹ ^ (liouvilleExp (k + 1)) ≤ (2 : ℝ)⁻¹ ^ (liouvilleExp k + ℓ + 3) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      refine h1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 zero_le_two) (by positivity)).trans_eq ?_)
      rw [pow_add, pow_add, inv_pow, inv_pow]
      have hne : (2 : ℝ) ^ (liouvilleExp k) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [show (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * (ℓ : ℝ)) = (2 : ℝ)⁻¹ ^ ℓ by
      simp [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]] at hlb
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ := by positivity
    linarith
  have hinf : (returnSet A (1 / 3)).Infinite :=
    (Set.infinite_range_of_injective liouvilleExp_strictMono.injective).mono
      (by rintro _ ⟨k, rfl⟩; exact h_e_mem k)
  have hns : IsNonSingularMatrix A :=
    (isNonSingularMatrix_iff_exists_infinite_returnSet A).mpr ⟨1 / 3, by norm_num, hinf⟩
  have hm_ex : ∀ k : ℕ, ∃ ℓ : ℕ, ℓ ∈ returnSet A (1 / 3) ∧ liouvilleExp k < ℓ := fun k ↦
    ⟨liouvilleExp (k + 1), h_e_mem (k + 1), liouvilleExp_strictMono (Nat.lt_succ_self k)⟩
  let mseq : ℕ → ℕ := fun k ↦ Nat.find (hm_ex k)
  have hm_mem : ∀ k : ℕ, mseq k ∈ returnSet A (1 / 3) := fun k ↦ (Nat.find_spec (hm_ex k)).1
  have hm_gt : ∀ k : ℕ, liouvilleExp k < mseq k := fun k ↦ (Nat.find_spec (hm_ex k)).2
  have hm_le : ∀ k : ℕ, mseq k ≤ liouvilleExp (k + 1) := fun k ↦
    Nat.find_min' (hm_ex k) ⟨h_e_mem (k + 1), liouvilleExp_strictMono (Nat.lt_succ_self k)⟩
  have hm_gap : ∀ k : ℕ, liouvilleExp (k + 1) - liouvilleExp k - 2 ≤ mseq k := fun k ↦ by
    by_contra! hlt
    exact h_gap_not_mem k (mseq k) (by have := hm_gt k; omega) (by omega) (hm_mem k)
  have hm_mono : StrictMono mseq := strictMono_nat_of_lt_succ fun k ↦
    (hm_le k).trans_lt (hm_gt (k + 1))
  let ψ : ℝ → ℝ := fun r ↦
    if h : ∃ k : ℕ, r ≤ (2 : ℝ) ^ (mseq k) then ((2 : ℝ) ^ (mseq (Nat.find h)))⁻¹ else 0
  have hex_all : ∀ r : ℝ, ∃ k : ℕ, r ≤ (2 : ℝ) ^ (mseq k) := fun r ↦ by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r one_lt_two
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ one_le_two (hm_mono.id_le k))⟩
  have hψ_pos : ∀ r > 0, 0 < ψ r := fun r _ ↦ by
    have h := hex_all r; dsimp only [ψ]; simp only [h, ↓reduceDIte]; positivity
  have hψ_anti : AntitoneOn ψ (Set.Ioi 0) := fun a _ b _ hab ↦ by
    have ha := hex_all a; have hb := hex_all b
    dsimp only [ψ]; simp only [ha, hb, ↓reduceDIte]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (hm_mono.monotone
        (Nat.find_min' ha (hab.trans (Nat.find_spec hb)))))
  have hψ_at_m : ∀ k : ℕ, ψ ((2 : ℝ) ^ (mseq k)) = ((2 : ℝ) ^ (mseq k))⁻¹ := fun k ↦ by
    have hex : ∃ j : ℕ, (2 : ℝ) ^ (mseq k) ≤ (2 : ℝ) ^ (mseq j) := ⟨k, le_rfl⟩
    dsimp only [ψ]; simp only [hex, ↓reduceDIte]
    have hge : k ≤ Nat.find hex := by
      by_contra! hlt
      linarith [Nat.find_spec hex, pow_lt_pow_right₀ (one_lt_two : (1 : ℝ) < 2) (hm_mono hlt)]
    rw [le_antisymm (Nat.find_min' hex le_rfl) hge]
  refine ⟨A, 1 / 3, ψ, by norm_num, hns, hinf, ⟨hψ_anti, hψ_pos⟩, ?_, ?_⟩
  · intro hsum
    have htend := hsum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, returnSeq A (1 / 3) N < mseq k :=
      ⟨returnSeq A (1 / 3) N + 1,
        (Nat.lt_succ_self _).trans_le (hm_mono.id_le (returnSeq A (1 / 3) N + 1))⟩
    have hmem_range : mseq k ∈ Set.range (returnSeq A (1 / 3)) :=
      (Nat.range_nth_of_infinite hinf) ▸ hm_mem k
    obtain ⟨i, hi⟩ := hmem_range
    have hNi : N ≤ i := by
      by_contra! hlt
      have := returnSeq_strictMono hinf hlt
      omega
    have hval : (2 : ℝ) ^ ((returnSeq A (1 / 3) i : ℝ) * (1 : ℝ)) *
        (ψ ((2 : ℝ) ^ (returnSeq A (1 / 3) i))) ^ (1 : ℝ) = 1 := by
      rw [hi, mul_one, Real.rpow_natCast, Real.rpow_one, hψ_at_m k,
        mul_inv_cancel₀ (by positivity)]
    have hlt := hN i hNi
    rw [hval, Real.dist_eq, sub_zero, abs_one] at hlt
    norm_num at hlt
  · have hscale_eq : ∀ i : ℕ, returnUpperSeq A (1 / 3) i = 2 * 2 ^ (returnSeq A (1 / 3) i) := by
      intro i
      rw [returnUpperSeq_apply, show (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ (-((1 : ℕ) : ℝ)) + 1) = 2 by
        rw [Nat.cast_one, Real.rpow_neg_one]; norm_num,
        show (2 : ℝ) * (2 : ℝ) ^ (returnSeq A (1 / 3) i) =
          ((2 * 2 ^ (returnSeq A (1 / 3) i) : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    have hterm_eq : ∀ i : ℕ,
        (ψ (returnUpperSeq A (1 / 3) i)) ^ (1 : ℝ) /
          (returnUbiquityFn 1 1 (1 / 3) (returnUpperSeq A (1 / 3) i)) ^ (1 : ℝ) =
        (3 / 2 : ℝ) * ((2 : ℝ) ^ (returnSeq A (1 / 3) i) *
          ψ (2 * (2 : ℝ) ^ (returnSeq A (1 / 3) i))) := fun i ↦ by
      rw [hscale_eq i, Real.rpow_one, Real.rpow_one]
      have hρ : returnUbiquityFn 1 1 (1 / 3) ((2 * 2 ^ (returnSeq A (1 / 3) i) : ℕ) : ℝ) =
          (2 / 3 : ℝ) * ((2 : ℝ) ^ (returnSeq A (1 / 3) i))⁻¹ := by
        rw [returnUbiquityFn_apply, returnUbiquityConst_apply]
        rw [Nat.cast_one, div_self one_ne_zero, neg_div, div_self one_ne_zero,
          Real.rpow_neg_one, Real.rpow_neg_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
          Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hne : (2 : ℝ) ^ (returnSeq A (1 / 3) i) ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hρ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 : ℝ) ^ (returnSeq A (1 / 3) i) ≠ 0 := by positivity
      field_simp [hne]
    simp_rw [hterm_eq]
    let g : ℕ → ℝ := fun ℓ ↦
      if ℓ ∈ returnSet A (1 / 3) then (2 : ℝ) ^ ℓ * ψ (2 * (2 : ℝ) ^ ℓ) else 0
    have hg_le : ∀ ℓ ≥ mseq 0, g ℓ ≤ (1 / 2 : ℝ) ^ ℓ := fun ℓ hℓ0 ↦ by
      dsimp only [g]
      split_ifs with hmem
      · have hex_gt : ∃ j : ℕ, ℓ < mseq j :=
          ⟨ℓ + 1, (Nat.lt_succ_self _).trans_le (hm_mono.id_le (ℓ + 1))⟩
        set j := Nat.find hex_gt
        have hj_gt : ℓ < mseq j := Nat.find_spec hex_gt
        have hj_pos : 1 ≤ j := by
          by_contra! hj0; have : j = 0 := by omega
          rw [this] at hj_gt; omega
        set k := j - 1
        have hkj : k + 1 = j := by omega
        have hmk_le : mseq k ≤ ℓ := by
          have := Nat.find_min hex_gt (show k < j by omega); omega
        have hℓ_le_e : ℓ ≤ liouvilleExp (k + 1) := by
          by_contra! hgt_e
          have := Nat.find_min' (hm_ex (k + 1)) ⟨hmem, hgt_e⟩
          change mseq (k + 1) ≤ ℓ at this; rw [hkj] at this; omega
        have hψ_val : ψ (2 * (2 : ℝ) ^ ℓ) = ((2 : ℝ) ^ (mseq (k + 1)))⁻¹ := by
          have h2_le : 2 * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (mseq (k + 1)) := by
            rw [← pow_succ']
            rw [← hkj] at hj_gt
            exact pow_le_pow_right₀ one_le_two hj_gt
          have hex : ∃ r : ℕ, 2 * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (mseq r) := ⟨k + 1, h2_le⟩
          dsimp only [ψ]; simp only [hex, ↓reduceDIte]
          have hge : k + 1 ≤ Nat.find hex := by
            by_contra! hlt
            have hle_mk : mseq (Nat.find hex) ≤ mseq k :=
              hm_mono.monotone (Nat.lt_succ_iff.mp hlt)
            have hpow_le : (2 : ℝ) ^ (mseq (Nat.find hex)) ≤ (2 : ℝ) ^ ℓ :=
              pow_le_pow_right₀ one_le_two (hle_mk.trans hmk_le)
            have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
            linarith [Nat.find_spec hex]
          rw [le_antisymm (Nat.find_min' hex h2_le) hge]
        have h2ℓ_le : 2 * ℓ ≤ mseq (k + 1) := by
          have hgap := hm_gap (k + 1)
          have hdef : liouvilleExp (k + 1 + 1) = 4 * liouvilleExp (k + 1) + 10 := rfl
          have h4 : 4 ≤ liouvilleExp (k + 1) := liouvilleExp_ge_four (k + 1)
          omega
        rw [hψ_val, one_div, inv_pow, show (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (mseq (k + 1)))⁻¹ =
            ((2 : ℝ) ^ (mseq (k + 1) - ℓ))⁻¹ by
          rw [← one_div, ← one_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity),
            one_mul]
          norm_cast
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      · positivity
    have hsum_g : Summable g := (summable_nat_add_iff (mseq 0)).mp
      (Summable.of_nonneg_of_le (fun ℓ ↦ by
          dsimp only [g]; split_ifs
          · have := hψ_pos (2 * (2 : ℝ) ^ (ℓ + mseq 0)) (by positivity); positivity
          · exact le_rfl)
        (fun ℓ ↦ hg_le (ℓ + mseq 0) (Nat.le_add_left _ _))
        ((summable_nat_add_iff (mseq 0)).mpr
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))))
    have hsum_sub := hsum_g.comp_injective (returnSeq_strictMono hinf).injective
    refine (hsum_sub.mul_left (3 / 2 : ℝ)).congr fun i ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (returnSeq_mem hinf i) hnot]

end

end Papers.arxiv_2306_00847
