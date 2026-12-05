module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v1), https://arxiv.org/abs/2305.19777v1. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.FullRankLift
public import Papers.arxiv_2305_19777.ShortModPrime

import Mathlib.Data.Nat.Prime.Basic

/-!
# Concrete Lattice Constructions (`dim = 43, 28, 18`)

This module formalizes the concrete $q = 2$ lattice constructions and explicit matrix claims of Yael
Eisenberg, Itamar Rot, and Muli Safra, *On the Shortest Lattice Vector vs. the Shortest Basis*,
`arXiv:2305.19777v1`:
- constructive $43$-dimensional full-rank Euclidean counterexample
  (`exists_no_shortest_basis_dim43`, Theorem 1.1, `intro.tex:76–82`) via
  `sigma43 := twoThreeVec 18 24` modulo `17`;
- $28$-dimensional full-rank Euclidean counterexample (`exists_no_shortest_basis_dim28`,
  `main.tex:757–759`) via `sigma13`;
- $18$-dimensional full-rank Euclidean counterexamples
  (`exists_nonstandard_no_shortest_basis_dim18`, `exists_no_min_lq_basis_dim18`, `main.tex:481`,
  `intro.tex:104`) via `sigma19`, together with the explicit rational $19 \times 18$ repaired basis
  matrix `repairedBasis19x18`.

## Main declarations

- **Full-rank $q = 2$ helper**: `exists_fullRank_q2_no_shortest_basis`,
  `exists_fullRank_q2_no_min_lq_basis`.
- **Theorem 1.1 (`n = 43`) and `p = 13` (`n = 28`)**: `sigma43`, `sigma43_def`,
  `sigma43_mem_two_three`, `sigma43_norm_sq`, `sigma43_strict_min`,
  `exists_no_shortest_basis_dim43`, `exists_no_shortest_basis_dim28`.
- **Dimension `18` (`q = 2`)**: `repairedBasis19x18`, `repairedBasis19x18_def`,
  `repairedBasis19x18_no_shortest_basis`, `exists_nonstandard_no_shortest_basis_dim18`,
  `exists_no_min_lq_basis_dim18`.

## Source correspondence

- `intro.tex:76–82`: `sigma43`,
  `exists_no_shortest_basis_dim43`.
- `main.tex:756–759` (`p = 17` repair and `p = 13`, `n = 28`):
  `sigma43`, `exists_no_shortest_basis_dim28`.
- `main.tex:481, 761` & `intro.tex:103–104` (`n = 18` for `q = 2`):
  `repairedBasis19x18`, `repairedBasis19x18_no_shortest_basis`,
  `exists_nonstandard_no_shortest_basis_dim18`, `exists_no_min_lq_basis_dim18`.

## Formalization Notes

- On `main.tex:756`, `(2^{13}, 3^{19})` sums mod `17` to `223 ≠ 17^2 - 1` (`sigma17Paper_norm_sq_ne`
  in `ShortModPrime.lean`); replacing it with `sigma43 := twoThreeVec 18 24` gives sum of squares
  `288 = 17^2 - 1` and a direct constructive proof of `Theorem 1.1` in `ℝ^{43}`.
- On `main.tex:761`, `(2^3, 3^3, 4^1, 5^4, 6^3, 7^2)` has `16` coordinates summing to `361 = 19^2`
  (`sigma19Paper_norm_sq_ne`); replacing `(2^3, 3^3)` with `(2^5, 3^2)` yields the 17-entry
  vector `sigma19`, the repaired $19 \times 18$ rank-18 basis `repairedBasis19x18`, and the
  full-rank 18-dimensional counterexamples `exists_nonstandard_no_shortest_basis_dim18` and
  `exists_no_min_lq_basis_dim18`.
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

private def natAbsMod' (p : ℕ) (a : ℤ) : ℕ :=
  min (a % (p : ℤ)).toNat (p - (a % (p : ℤ)).toNat)

private lemma absMod_intCast_eq_natAbsMod' {p : ℕ} (hp : 0 < p) (a : ℤ) :
    absMod p (a : ℝ) = (natAbsMod' p a : ℝ) := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  let r : ℕ := (a % (p : ℤ)).toNat
  have hr_coe : (r : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hpZ)
  have hr_lt : r < p := by
    have : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hpZ_pos
    omega
  have hmod_r : a ≡ (r : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd, hr_coe]
    exact ⟨-(a / (p : ℤ)), by linarith [Int.mul_ediv_add_emod a (p : ℤ)]⟩
  have hmod_pr : a ≡ -((p - r : ℕ) : ℤ) [ZMOD p] := by
    rw [Nat.cast_sub hr_lt.le]
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_r
    exact Int.modEq_iff_dvd.mpr ⟨c - 1, by linear_combination hc⟩
  dsimp [natAbsMod']
  by_cases hle : r ≤ p - r
  · rw [min_eq_left hle]
    exact (absMod_intCast_eq_iff_modeq hp (Nat.cast_nonneg r) (by omega)).mpr (.inl hmod_r)
  · rw [min_eq_right (Nat.le_of_not_ge hle)]
    exact (absMod_intCast_eq_iff_modeq hp (Nat.cast_nonneg (p - r)) (by omega)).mpr (.inr hmod_pr)

private lemma lqNormMod_two_pow_eq_sum_natAbsMod' {p m : ℕ} (hp : 0 < p) (v : Fin m → ℤ) :
    lqNormMod 2 p (fun i ↦ (v i : ℝ)) ^ 2 = ((∑ i : Fin m, natAbsMod' p (v i) ^ 2 : ℕ) : ℝ) := by
  rw [lqNormMod_pow_eq_sum (by decide : 1 ≤ 2)]
  simp only [absMod_intCast_eq_natAbsMod' hp, Nat.cast_sum, Nat.cast_pow]

/-! ## General Full-Rank Realization Helper for `q = 2` -/

/-- General full-rank `q = 2` realization in `ℝⁿ`: any `p, n, σ` satisfying the Stage I and
Stage II hypotheses yields a discrete full-rank lattice `L ≤ ℝⁿ`
(`IsZLattice ℝ L`, `¬ IsLqStandard 2 L`) whose shortest $\ell^2$-bases all exclude a shortest
nonzero vector. -/
theorem exists_fullRank_q2_no_shortest_basis {p n : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod 2 p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)))
    (hσ_min : ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
      lqNormMod 2 p (fun i ↦ (σ i : ℝ)) < lqNormMod 2 p (fun i ↦ ((k * σ i : ℤ) : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) :
    ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ ¬ IsLqStandard 2 L ∧
      ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
        IsShortestBasis 2 M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) := by
  have hq2 : 1 ≤ 2 := by decide
  have hp_pos : (0 : ℝ) < p := by positivity
  obtain ⟨R, hR, hR_ball⟩ := exists_radius_amendedGridLattice hq2 hp hp3 hn hσ_box hσ_norm hσ_min
  let C : ℝ := ((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1
  have hC_pos : 0 < C := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have : (0 : ℝ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
    dsimp [C]; nlinarith
  have hRp : 0 < R ^ 2 - (p : ℝ) ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hR hp_pos.le (by decide))
  let B₀ : ℝ := (R ^ 2 - (p : ℝ) ^ 2) / (2 * (C / (p : ℝ)) ^ 2)
  have hB₀_pos : 0 < B₀ := div_pos hRp (by positivity)
  let ε : ℝ := min (min ((R - (p : ℝ)) / 4) 1) B₀
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) zero_lt_one) hB₀_pos
  have hε_half : ε < (R - (p : ℝ)) / 2 := by
    have : ε ≤ (R - (p : ℝ)) / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_B₀ : ε ≤ B₀ := min_le_right _ _
  have hε_bound : (((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ 2 / (p : ℝ) ^ 2 * ε ^ 2 <
      R ^ 2 - (p : ℝ) ^ 2 := by
    have hnum : ((n - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1 = C := rfl
    rw [hnum, ← div_pow]
    have hε_sq : ε ^ 2 ≤ ε := pow_le_of_le_one hε_pos.le hε_le1 (by decide)
    have h1 : (C / (p : ℝ)) ^ 2 * ε ^ 2 ≤ (C / (p : ℝ)) ^ 2 * ε :=
      mul_le_mul_of_nonneg_left hε_sq (by positivity)
    have h2 : (C / (p : ℝ)) ^ 2 * ε ≤ (C / (p : ℝ)) ^ 2 * B₀ :=
      mul_le_mul_of_nonneg_left hε_le_B₀ (by positivity)
    have hcancel : (C / (p : ℝ)) ^ 2 * B₀ = (R ^ 2 - (p : ℝ) ^ 2) / 2 := by
      dsimp [B₀]; field_simp
    linarith
  obtain ⟨-, hno⟩ := shakenLattice_no_shortest_basis hq2 hp hp3 hn hσ_box hσ_norm hσ_ne_pm1
    hR hR_ball hε_pos hε_half hε_bound hsum_gt_p
  obtain ⟨L_full, φ, hdisc, hlat, _, hφ_norm, _, _, hsucc_eq, hshort_map, -⟩ :=
    exists_fullRank_q2_of_sublattice (isLatticeBasis_shakenAltBasis hp.pos hn σ ε)
  have hmain : ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
      IsShortestBasis 2 M L_full →
        ∀ j : Fin k, lqSuccessiveMin 2 L_full 0 < lqNorm 2 (M.col j) :=
    fun {k} M hM j ↦ by
      let M_lift : Matrix (Fin (n + 1)) (Fin k) ℝ := Matrix.of fun i r ↦ φ (M.col r) i
      have hcol : M_lift.col j = φ (M.col j) := rfl
      rw [hsucc_eq, ← hφ_norm (M.col j), ← hcol]
      exact hno M_lift (hshort_map M hM) j
  have hrank : 0 < Module.finrank ℤ L_full := by
    rw [(ZLattice.rank ℝ L_full).trans (Module.finrank_fin_fun ℝ)]; exact hn
  exact ⟨L_full, hdisc, hlat, not_isLqStandard_of_forall_isShortestBasis_gt hq2 hrank
    (fun M hM ↦ hmain M hM), hmain⟩

/-- General full-rank `q = 2` realization for $\ell^{q'}$-minimal bases (`1 ≤ q'`): any `p, n, σ`
satisfying the Stage I and Stage II hypotheses yields, for each `1 ≤ q'`, a discrete full-rank
lattice `L ≤ ℝⁿ` whose $\ell^{q'}$-minimal bases all exclude a shortest nonzero vector. -/
theorem exists_fullRank_q2_no_min_lq_basis {p n : ℕ} {q' : ℝ} (hq' : 1 ≤ q') (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hn : 1 ≤ n) {σ : Fin (n - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod 2 p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)))
    (hσ_min : ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
      lqNormMod 2 p (fun i ↦ (σ i : ℝ)) < lqNormMod 2 p (fun i ↦ ((k * σ i : ℤ) : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (n - 1), (σ i : ℝ)) + 1) :
    ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧
      ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
        IsMinLqBasis 2 q' M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) := by
  have hq2 : 1 ≤ 2 := by decide
  obtain ⟨R, hR, hR_ball⟩ := exists_radius_amendedGridLattice hq2 hp hp3 hn hσ_box hσ_norm hσ_min
  obtain ⟨ε, -, hno⟩ := shakenLattice_no_min_lq_basis hq2 hq' hp hp3 hn hσ_box hσ_norm hσ_ne_pm1
    hR hR_ball hsum_gt_p
  obtain ⟨L_full, φ, hdisc, hlat, _, hφ_norm, _, _, hsucc_eq, -, hmin_map⟩ :=
    exists_fullRank_q2_of_sublattice (isLatticeBasis_shakenAltBasis hp.pos hn σ ε)
  refine ⟨L_full, hdisc, hlat, fun M hM j ↦ ?_⟩
  let M_lift : Matrix (Fin (n + 1)) (Fin _) ℝ := Matrix.of fun i r ↦ φ (M.col r) i
  have hcol : M_lift.col j = φ (M.col j) := rfl
  rw [hsucc_eq, ← hφ_norm (M.col j), ← hcol]
  exact hno M_lift (hmin_map M hM) j

/-! ## Theorem 1.1 (`dim = 43`, `p = 17`) and `dim = 28` (`p = 13`) -/

/-- The `42`-coordinate $\{2, 3\}$-vector `(2^{18}, 3^{24})` over `p = 17`, correcting the
arithmetic typo on `main.tex:756` and giving a constructive proof of Theorem 1.1 in `ℝ^{43}`. -/
def sigma43 : Fin 42 → ℤ := twoThreeVec 18 24

theorem sigma43_def : sigma43 = twoThreeVec 18 24 := by rfl

/-- Every coordinate of `sigma43` is `2` or `3`. -/
theorem sigma43_mem_two_three (i : Fin 42) : sigma43 i = 2 ∨ sigma43 i = 3 :=
  twoThreeVec_mem_two_three 18 24 i

private lemma sum_twoThreeVec_eq {α : Type*} [AddCommMonoid α] (n₁ n₂ : ℕ) (f : ℤ → α) :
    (∑ i : Fin (n₁ + n₂), f (twoThreeVec n₁ n₂ i)) = n₁ • f 2 + n₂ • f 3 := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₁, f (twoThreeVec n₁ n₂ (Fin.castAdd n₂ i)) = f 2 := fun i ↦ by
    simp [twoThreeVec_def, i.isLt]
  have h2 : ∀ i : Fin n₂, f (twoThreeVec n₁ n₂ (Fin.natAdd n₁ i)) = f 3 := fun i ↦ by
    simp [twoThreeVec_def]
  simp [h1, h2]

/-- `sigma43` has squared $\ell^2$ norm modulo `17` equal to `288 = 17^2 - 1`. -/
theorem sigma43_norm_sq :
    lqNormMod 2 17 (fun i ↦ (sigma43 i : ℝ)) ^ 2 = 288 := by
  change lqNormMod 2 ((17 : ℕ) : ℝ) (fun i ↦ (sigma43 i : ℝ)) ^ 2 = ((288 : ℕ) : ℝ)
  rw [lqNormMod_two_pow_eq_sum_natAbsMod' (by decide : 0 < 17)]
  have hsum : (∑ i : Fin 42, natAbsMod' 17 (sigma43 i) ^ 2) = 288 := by
    rw [sigma43_def, sum_twoThreeVec_eq 18 24 (fun z ↦ natAbsMod' 17 z ^ 2)]
    decide
  exact_mod_cast hsum

/-- For every `k` not congruent to `0, ±1` modulo `17`, `k • sigma43` has strictly larger $\ell^2$
norm modulo `17` than `sigma43` (at least `474 > 288`). -/
theorem sigma43_strict_min (k : ℤ) (hk0 : ¬ ((17 : ℤ) ∣ k))
    (hk1 : ¬ ((17 : ℤ) ∣ k - 1)) (hkm1 : ¬ ((17 : ℤ) ∣ k + 1)) :
    lqNormMod 2 17 (fun i ↦ (sigma43 i : ℝ)) <
      lqNormMod 2 17 (fun i ↦ ((k * sigma43 i : ℤ) : ℝ)) := by
  refine lt_of_pow_lt_pow_left₀ 2 (lqNormMod_nonneg _ _ _) ?_
  rw [sigma43_norm_sq]
  change ((288 : ℕ) : ℝ) < lqNormMod 2 ((17 : ℕ) : ℝ) (fun i ↦ ((k * sigma43 i : ℤ) : ℝ)) ^ 2
  rw [lqNormMod_two_pow_eq_sum_natAbsMod' (by decide : 0 < 17)]
  have hr_coe : ((k % 17).toNat : ℤ) = k % 17 :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hr_lt : (k % 17).toNat < 17 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 17); omega
  let r : Fin 17 := ⟨(k % 17).toNat, hr_lt⟩
  have hr_eq : ∀ x : ℤ, natAbsMod' 17 (k * x) = natAbsMod' 17 ((r.val : ℤ) * x) := fun x ↦ by
    dsimp [natAbsMod', r]
    rw [hr_coe, Int.mul_emod k x 17, Int.mul_emod (k % 17) x 17, Int.emod_emod]
  have hr0 : r.val ≠ 0 := fun h0 ↦ hk0 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h0; omega))
  have hr1 : r.val ≠ 1 := fun h1 ↦ hk1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h1; omega))
  have hr16 : r.val ≠ 16 := fun h16 ↦ hkm1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h16; omega))
  have hdec : ∀ s : Fin 17, s.val ≠ 0 → s.val ≠ 1 → s.val ≠ 16 →
      288 < 18 * natAbsMod' 17 ((s.val : ℤ) * 2) ^ 2 +
        24 * natAbsMod' 17 ((s.val : ℤ) * 3) ^ 2 := by decide
  have hsum_eq : (∑ i : Fin 42, natAbsMod' 17 (k * sigma43 i) ^ 2) =
      18 * natAbsMod' 17 ((r.val : ℤ) * 2) ^ 2 + 24 * natAbsMod' 17 ((r.val : ℤ) * 3) ^ 2 := by
    calc ∑ i : Fin 42, natAbsMod' 17 (k * sigma43 i) ^ 2
        = ∑ i : Fin 42, natAbsMod' 17 ((r.val : ℤ) * sigma43 i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hr_eq (sigma43 i)]
      _ = 18 * natAbsMod' 17 ((r.val : ℤ) * 2) ^ 2 +
            24 * natAbsMod' 17 ((r.val : ℤ) * 3) ^ 2 := by
          rw [sigma43_def]
          simpa [nsmul_eq_mul] using
            sum_twoThreeVec_eq 18 24 fun z ↦ natAbsMod' 17 ((r.val : ℤ) * z) ^ 2
  rw [hsum_eq]
  exact_mod_cast hdec r hr0 hr1 hr16

/-- Theorem 1.1 (`\label{thm:shvo}`, `intro.tex:76–82`): there exists a full-rank `ℤ`-lattice
`L ≤ ℝ^{43}` (`IsZLattice ℝ L`, `¬ IsLqStandard 2 L`) such that no shortest $\ell^2$-basis of `L`
contains a shortest nonzero vector of `L`. -/
theorem exists_no_shortest_basis_dim43 :
    ∃ (L : Submodule ℤ (Fin 43 → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ ¬ IsLqStandard 2 L ∧
      ∀ {k : ℕ} (M : Matrix (Fin 43) (Fin k) ℝ),
        IsShortestBasis 2 M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) := by
  have hnorm : lqNormMod 2 17 (fun i ↦ (sigma43 i : ℝ)) = ((17 : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)) := by
    have hq2 : (2 : ℝ) ≠ 0 := by norm_num
    calc lqNormMod 2 17 (fun i ↦ (sigma43 i : ℝ))
        = (lqNormMod 2 17 (fun i ↦ (sigma43 i : ℝ)) ^ 2) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (lqNormMod_nonneg _ _ _),
            mul_one_div_cancel hq2, Real.rpow_one]
      _ = ((17 : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)) := by rw [sigma43_norm_sq]; norm_num
  have hbox : ∀ i : Fin 42, |(sigma43 i : ℝ)| ≤ ((17 : ℝ) - 1) / 2 := fun i ↦ by
    rcases sigma43_mem_two_three i with h | h <;> rw [h] <;> norm_num
  have hpm1 : ∀ i : Fin 42, sigma43 i ≠ 1 ∧ sigma43 i ≠ -1 := fun i ↦ by
    rcases sigma43_mem_two_three i with h | h <;> rw [h] <;> omega
  have hsum : (17 : ℝ) < 2 * (∑ i : Fin 42, (sigma43 i : ℝ)) + 1 := by
    have hZ : ∑ i : Fin 42, sigma43 i = 108 := by
      rw [sigma43_def]
      simpa [nsmul_eq_mul] using sum_twoThreeVec_eq 18 24 (fun z : ℤ ↦ z)
    have hR : ∑ i : Fin 42, (sigma43 i : ℝ) = ((108 : ℤ) : ℝ) := by
      rw [← Int.cast_sum, hZ]
    rw [hR]; norm_num
  exact exists_fullRank_q2_no_shortest_basis (by decide : Nat.Prime 17) (by decide : 3 ≤ 17)
    (by decide : 1 ≤ 43) hbox hnorm sigma43_strict_min hpm1 hsum

/-- Constructive `p = 13`, `n = 28` full-rank Euclidean counterexample (`main.tex:757–759`) via
`sigma13 := twoThreeVec 15 12`. -/
theorem exists_no_shortest_basis_dim28 :
    ∃ (L : Submodule ℤ (Fin 28 → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ ¬ IsLqStandard 2 L ∧
      ∀ {k : ℕ} (M : Matrix (Fin 28) (Fin k) ℝ),
        IsShortestBasis 2 M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) := by
  have hnorm : lqNormMod 2 13 (fun i ↦ (sigma13 i : ℝ)) = ((13 : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)) := by
    have hq2 : (2 : ℝ) ≠ 0 := by norm_num
    calc lqNormMod 2 13 (fun i ↦ (sigma13 i : ℝ))
        = (lqNormMod 2 13 (fun i ↦ (sigma13 i : ℝ)) ^ 2) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (lqNormMod_nonneg _ _ _),
            mul_one_div_cancel hq2, Real.rpow_one]
      _ = ((13 : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)) := by rw [sigma13_norm_sq]; norm_num
  have hbox : ∀ i : Fin 27, |(sigma13 i : ℝ)| ≤ ((13 : ℝ) - 1) / 2 := fun i ↦ by
    rcases twoThreeVec_mem_two_three 15 12 i with h | h <;> rw [sigma13_def, h] <;> norm_num
  have hpm1 : ∀ i : Fin 27, sigma13 i ≠ 1 ∧ sigma13 i ≠ -1 := fun i ↦ by
    rcases twoThreeVec_mem_two_three 15 12 i with h | h <;> rw [sigma13_def, h] <;> omega
  have hsum : (13 : ℝ) < 2 * (∑ i : Fin 27, (sigma13 i : ℝ)) + 1 := by
    have hZ : ∑ i : Fin 27, sigma13 i = 66 := by
      rw [sigma13_def]
      simpa [nsmul_eq_mul] using sum_twoThreeVec_eq 15 12 (fun z : ℤ ↦ z)
    have hR : ∑ i : Fin 27, (sigma13 i : ℝ) = ((66 : ℤ) : ℝ) := by
      rw [← Int.cast_sum, hZ]
    rw [hR]; norm_num
  exact exists_fullRank_q2_no_shortest_basis (by decide : Nat.Prime 13) (by decide : 3 ≤ 13)
    (by decide : 1 ≤ 28) hbox hnorm sigma13_strict_min hpm1 hsum

/-! ## Dimension `18` Counterexamples (`q = 2`, `p = 19`) -/

private lemma sigma19_norm :
    lqNormMod 2 19 (fun i ↦ (sigma19 i : ℝ)) = ((19 : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)) := by
  have hq2 : (2 : ℝ) ≠ 0 := by norm_num
  calc lqNormMod 2 19 (fun i ↦ (sigma19 i : ℝ))
      = (lqNormMod 2 19 (fun i ↦ (sigma19 i : ℝ)) ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (lqNormMod_nonneg _ _ _),
          mul_one_div_cancel hq2, Real.rpow_one]
    _ = ((19 : ℝ) ^ 2 - 1) ^ (1 / (2 : ℝ)) := by rw [sigma19_norm_sq]; norm_num

private lemma sigma19_box : ∀ i : Fin 17, |(sigma19 i : ℝ)| ≤ ((19 : ℝ) - 1) / 2 := fun i ↦ by
  have hi : (|(sigma19 i : ℝ)|) ≤ (9 : ℝ) := by exact_mod_cast sigma19_abs_le i
  linarith

private lemma sigma19_sum_gt : (19 : ℝ) < 2 * (∑ i : Fin 17, (sigma19 i : ℝ)) + 1 := by
  have hR : ∑ i : Fin 17, (sigma19 i : ℝ) = ((72 : ℤ) : ℝ) := by rw [← Int.cast_sum, sigma19_sum]
  rw [hR]; norm_num

/-- Explicit repaired `19 × 18` rational basis matrix `[ũ, v₂, ..., v₁₈]` with `p = 19`, `n = 18`,
`σ = sigma19`, and `ε = 1 / 2000`. -/
noncomputable def repairedBasis19x18 : Matrix (Fin 19) (Fin 18) ℝ :=
  shakenAltBasis 19 18 sigma19 (1 / 2000)

theorem repairedBasis19x18_def :
    repairedBasis19x18 = shakenAltBasis 19 18 sigma19 (1 / 2000) := by rfl

/-- The lattice generated by `repairedBasis19x18` has no shortest $\ell^2$-basis containing a
shortest nonzero vector. -/
theorem repairedBasis19x18_no_shortest_basis :
    IsLatticeBasis repairedBasis19x18 (shakenLattice 19 18 sigma19 (1 / 2000)) ∧
      ∀ {k : ℕ} (M : Matrix (Fin 19) (Fin k) ℝ),
        IsShortestBasis 2 M (shakenLattice 19 18 sigma19 (1 / 2000)) →
          ∀ j : Fin k,
            lqSuccessiveMin 2 (shakenLattice 19 18 sigma19 (1 / 2000)) 0 < lqNorm 2 (M.col j) := by
  have hq2 : 1 ≤ 2 := by decide
  have hR : (19 : ℝ) < Real.sqrt 362 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hR_ball : ∀ x ∈ amendedGridLattice 19 18 sigma19, lqNorm 2 x < Real.sqrt 362 →
      x = 0 ∨ (∃ i : Fin 18, x = Pi.single i (19 : ℝ) ∨ x = -Pi.single i (19 : ℝ)) ∨
        x = stageOneVec 18 sigma19 ∨ x = -stageOneVec 18 sigma19 := by
    intro x hx hlt
    by_cases hx0 : x = 0
    · exact .inl hx0
    · right
      have hx_int := amendedGridLattice_le_intSpan 19 18 sigma19 hx
      obtain ⟨z, hz⟩ := (mem_colSubmodule_iff (1 : Matrix (Fin 18) (Fin 18) ℝ) x).mp hx_int
      have hcoord : ∀ i : Fin 18, x i = (z i : ℝ) := fun i ↦ by
        have hi := congrFun hz i
        simpa [Matrix.one_mulVec] using hi.symm
      have hpow_eq : lqNorm 2 x ^ 2 = ((∑ i : Fin 18, (z i).natAbs ^ 2 : ℕ) : ℝ) := by
        rw [lqNorm_pow_eq_sum hq2]
        calc ∑ i : Fin 18, |x i| ^ 2
            = ∑ i : Fin 18, ((z i).natAbs : ℝ) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [hcoord i, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ = ((∑ i : Fin 18, (z i).natAbs ^ 2 : ℕ) : ℝ) := by
              simp only [Nat.cast_sum, Nat.cast_pow]
      have hpow_lt : lqNorm 2 x ^ 2 < 362 := by
        have := pow_lt_pow_left₀ hlt (lqNorm_nonneg 2 x) (by decide : 2 ≠ 0)
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 362)] using this
      have hnat_lt : ∑ i : Fin 18, (z i).natAbs ^ 2 < 362 := by exact_mod_cast hpow_eq ▸ hpow_lt
      have hpow_le : lqNorm 2 x ^ 2 ≤ (19 : ℝ) ^ 2 := by
        rw [hpow_eq]; exact_mod_cast (by omega : ∑ i : Fin 18, (z i).natAbs ^ 2 ≤ 19 ^ 2)
      have hx_le : lqNorm 2 x ≤ 19 :=
        le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow_le
      exact amendedGridLattice_short_vectors hq2 (by decide : Nat.Prime 19) (by decide : 3 ≤ 19)
        (by decide : 1 ≤ 18) sigma19_box sigma19_norm sigma19_strict_min hx hx0 hx_le
  have hε_half : (1 : ℝ) / 2000 < (Real.sqrt 362 - 19) / 2 := by
    have h1901 : (1901 / 100 : ℝ) < Real.sqrt 362 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hε_bound :
      (((18 - 1 : ℕ) : ℝ) * ((19 : ℝ) - 1) + 1) ^ 2 / (19 : ℝ) ^ 2 * ((1 : ℝ) / 2000) ^ 2 <
        Real.sqrt 362 ^ 2 - (19 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨-, hno⟩ := shakenLattice_no_shortest_basis hq2 (by decide : Nat.Prime 19)
    (by decide : 3 ≤ 19) (by decide : 1 ≤ 18) sigma19_box sigma19_norm sigma19_ne_pm1 hR hR_ball
    (by norm_num) hε_half hε_bound sigma19_sum_gt
  exact ⟨isLatticeBasis_shakenAltBasis (by decide : 0 < 19) (by decide : 1 ≤ 18) sigma19 _,
    fun M hM j ↦ hno M hM j⟩

/-- `18`-dimensional full-rank Euclidean counterexample (`main.tex:481`, `intro.tex:104`): there
exists a discrete full-rank `ℤ`-lattice `L ≤ ℝ^{18}` (`IsZLattice ℝ L`, `¬ IsLqStandard 2 L`) such
that no shortest $\ell^2$-basis of `L` contains a shortest nonzero vector. -/
theorem exists_nonstandard_no_shortest_basis_dim18 :
    ∃ (L : Submodule ℤ (Fin 18 → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ ¬ IsLqStandard 2 L ∧
      ∀ {k : ℕ} (M : Matrix (Fin 18) (Fin k) ℝ),
        IsShortestBasis 2 M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) :=
  exists_fullRank_q2_no_shortest_basis (by decide : Nat.Prime 19) (by decide : 3 ≤ 19)
    (by decide : 1 ≤ 18) sigma19_box sigma19_norm sigma19_strict_min sigma19_ne_pm1
    sigma19_sum_gt

/-- For every `1 ≤ q'`, there exists an `18`-dimensional full-rank `ℤ`-lattice `L ≤ ℝ^{18}` whose
$\ell^{q'}$-minimal bases all exclude a shortest nonzero vector (`q = 2`). -/
theorem exists_no_min_lq_basis_dim18 {q' : ℝ} (hq' : 1 ≤ q') :
    ∃ (L : Submodule ℤ (Fin 18 → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧
      ∀ {k : ℕ} (M : Matrix (Fin 18) (Fin k) ℝ),
        IsMinLqBasis 2 q' M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) :=
  exists_fullRank_q2_no_min_lq_basis hq' (by decide : Nat.Prime 19) (by decide : 3 ≤ 19)
    (by decide : 1 ≤ 18) sigma19_box sigma19_norm sigma19_strict_min sigma19_ne_pm1
    sigma19_sum_gt

end Papers.arxiv_2305_19777
