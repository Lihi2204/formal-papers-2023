module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12123.IrregularGrading
public import Papers.arxiv_2311_12123.LandscapeReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Landscape Reduction Examples 5--6 and General 3d Mirror Quiver Subtraction

Formalization of Sections 4.2 (`subsec:isoex`) and 4.3 (`subsec:iso3dmatch`) of
Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v2`):

1. **Example 5 (`L2415--L2601`)**: $D_3^4(\mathfrak{sl}_5, [1^5]) \cong
   D_3(\mathfrak{sl}_7, [2, 1^5])$, Coulomb branch spectrum, flavour central charges
   $(22/3, 14/3)$, central charges $(65/12, 5)$, $T_{[2, 1^5]}^{[3, 2^2]}(\mathfrak{su}(7))$ 3d
   mirror identification with `mirrorQuiverLt witness345`, and inverted quiver subtraction.
2. **Example 6 (`L2604--L2804`)**: $D_4^2(\mathfrak{sl}_4, [1^4]) \cong
   D_4(\mathfrak{sl}_{10}, [3^2, 1^4])$, Coulomb branch spectrum, flavour central charges $(7, 5)$,
   central charges $(22/3, 83/12)$, $T_{[3^2, 1^4]}^{[3^2, 2^2]}(\mathfrak{su}(10))$ 3d mirror
   identification with `mirrorQuiverGt witness424` after decoupling/ungauging, and inverted
   quiver subtraction `[3,6,7,6,5,4,3,2,1] - [2,4,4,4,4,4,3,2,1] = [1,2,3,2,1,0,0,0,0]`.
3. **General 3d mirror quiver subtraction (`L2806--L2960`)**: `landscapeReducedDatum`,
   `subQuiverRank`, `mirrorLtTypeISpineRank`, complete proof of 3d mirror quiver subtraction for
   both `p > b` (`mirror_subtraction_gt`) and `p < b` (`mirror_subtraction_lt`), plus the
   confirmed source-statement discrepancies at `eq:subquiver` (L2828, `$N-1$` vs `$N$` times) and
   L2959 (`p < b` copy-paste parameters).

## Source correspondence (`main.tex`, `arXiv:2311.12123v2`)

- `subsec:isoex` (`eq:CBSpecEx5`, `eq:acex5`, `eq:ex5quiv1`, `eq:Genex5`, `eq:ex5quiv2`,
  `eq:ex6ST`, `eq:ex6quiv1`--`eq:ex6quiv4`, `eq:Genex6`, L2415--2804):
  `part3_2_2`, `part3_2_2_2`, `example5_landscape`, `example6_landscape`.
- `subsec:iso3dmatch` (`eq:bigiso`, `eq:subquiver`, `eq:befsub`, `eq:befsub2`, L2806--2960):
  `landscapeReducedDatum`, `subQuiverRank`, `mirrorLtTypeISpineRank`, `mirror_subtraction_gt`,
  `mirror_subtraction_lt`, `erratum_L2828_subquiver_length_counterexample`,
  `erratum_L2959_mirror_lt_params_counterexample`.

## Source notes (`arXiv:2311.12123v2`)

- L2828 (`eq:subquiver`): plateau label `$N - 1$ times` gives total chain length $N' - 2$ rather
  than $N' - 1$ (confirmed on Examples 5 and 6); `$N$ times` gives exact length $N' - 1$
  (`erratum_L2828_subquiver_length_counterexample`).
- L2959 (`The case p < b`): claims $\nu' = n$ and $(N'+k')/m - \nu' = k$; disproved on
  `witness345` (`1 ≠ 4`, `2 ≠ -1`, `erratum_L2959_mirror_lt_params_counterexample`).
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

/-! ### 1. General 3d Mirror Quiver Subtraction (Section 4.3) -/

section GeneralMirrorSubtraction

/-- Irregular Hitchin datum for the maximal-puncture Type I target
$D_p(\mathfrak{sl}_{(N - b)p + b}, [1^{(N - b)p + b}])$ associated to `d` (`L2847`). -/
def landscapeReducedDatum {N : ℕ} (d : IrregularHitchinDatum N) :
    IrregularHitchinDatum ((N - d.b) * d.p + d.b) where
  n := (N - d.b) * d.q + d.n
  m := d.m
  k := d.k - ((N - d.b : ℕ) : ℤ) * (d.q : ℤ)
  hn := Nat.add_pos_right _ d.hn
  hm := d.hm
  hmn := by
    have hp := d.p_def
    have hb := d.b_def
    exact le_of_eq (calc
      d.m * ((N - d.b) * d.q + d.n) = (N - d.b) * (d.m * d.q) + d.m * d.n := by ring
      _ = (N - d.b) * d.p + d.b := by rw [← hp, ← hb])
  hk := by have := d.hk; omega
  hcop := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    set n' := (N - d.b) * d.q + d.n
    set k' := d.k - ((N - d.b : ℕ) : ℤ) * (d.q : ℤ)
    have h1 : Nat.gcd k'.natAbs n' ∣ k'.natAbs := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd k'.natAbs n' ∣ n' := Nat.gcd_dvd_right _ _
    have h1z : (Nat.gcd k'.natAbs n' : ℤ) ∣ k' := Int.natCast_dvd.mpr h1
    have h2z : (Nat.gcd k'.natAbs n' : ℤ) ∣ (n' : ℤ) := Int.natCast_dvd_natCast.mpr h2
    have hqz : (Nat.gcd k'.natAbs n' : ℤ) ∣ (d.q : ℤ) := by
      have hsum : (n' : ℤ) + k' = (d.q : ℤ) := by
        dsimp [n', k']; rw [d.q_coe_eq_qInt, d.qInt_def]; ring
      rw [← hsum]; exact dvd_add h2z h1z
    have hq : Nat.gcd k'.natAbs n' ∣ d.q := Int.natCast_dvd_natCast.mp hqz
    have hn : Nat.gcd k'.natAbs n' ∣ d.n :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hq (N - d.b))).mp h2
    exact d.coprime_q_n.gcd_eq_one ▸ Nat.dvd_gcd hq hn
  Y := TauCeti.Nat.Partition.ones ((N - d.b) * d.p + d.b)

@[simp] theorem landscapeReducedDatum_n {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).n = (N - d.b) * d.q + d.n := by rfl

@[simp] theorem landscapeReducedDatum_m {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).m = d.m := by rfl

@[simp] theorem landscapeReducedDatum_k {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).k = d.k - ((N - d.b : ℕ) : ℤ) * (d.q : ℤ) := by rfl

@[simp] theorem landscapeReducedDatum_q {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).q = d.q := by
  apply Int.natCast_inj.mp
  rw [(landscapeReducedDatum d).q_coe_eq_qInt, IrregularHitchinDatum.qInt_def,
    landscapeReducedDatum_n, landscapeReducedDatum_k]
  push_cast
  rw [d.q_coe_eq_qInt, d.qInt_def]
  ring

@[simp] theorem landscapeReducedDatum_p {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).p = d.p := by
  rw [IrregularHitchinDatum.p_def, landscapeReducedDatum_m, landscapeReducedDatum_q, ← d.p_def]

@[simp] theorem landscapeReducedDatum_b {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).b = (N - d.b) * d.p + d.b := by
  rw [IrregularHitchinDatum.b_def, landscapeReducedDatum_m, landscapeReducedDatum_n, mul_add,
    ← mul_assoc, mul_comm d.m (N - d.b), mul_assoc, ← d.p_def, ← d.b_def]

theorem landscapeReducedDatum_isTypeI {N : ℕ} (d : IrregularHitchinDatum N) :
    (landscapeReducedDatum d).IsTypeI := by
  rw [IrregularHitchinDatum.isTypeI_iff]
  exact landscapeReducedDatum_b d

theorem landscapeReducedDatum_p_lt {N : ℕ} (d : IrregularHitchinDatum N) (hbN : d.b < N) :
    (landscapeReducedDatum d).p < (N - d.b) * d.p + d.b := by
  rw [landscapeReducedDatum_p]
  have h1 : 1 ≤ N - d.b := by omega
  have h2 := Nat.mul_le_mul_right d.p h1
  have hb := d.b_pos
  omega

/-- Gauge rank at node `i` (`0 ≤ i < (N - b)*p + b - 1`) of the repaired quiver `eq:subquiver`
subtracted to implement `[1^{(N-b)p+b}] → [(p-1)^{N-b}, 1^N]` (with `N` copies of
`(N - b)*(p - 2)` in the plateau). -/
def subQuiverRank (p b N i : ℕ) : ℕ :=
  let k0 := (N - b) * (p - 2) - 1
  let N' := (N - b) * p + b
  if i < k0 then i + 1
  else if i < k0 + N then (N - b) * (p - 2)
  else (N' - 1 - i) * (p - 2)

theorem subQuiverRank_def (p b N i : ℕ) :
    subQuiverRank p b N i =
      let k0 := (N - b) * (p - 2) - 1
      let N' := (N - b) * p + b
      if i < k0 then i + 1
      else if i < k0 + N then (N - b) * (p - 2)
      else (N' - 1 - i) * (p - 2) := by rfl

/-- Left-to-right linear-spine rank (`0 ≤ i < N - 1` when `d.IsTypeI`) of `mirrorQuiverLt d`,
ordered from `tailA 0` up to `tailA (N - μ - 2)` and then down from `tailBUpper (μ - 1)` to
`tailBUpper 0`. -/
def mirrorLtTypeISpineRank {N : ℕ} (d : IrregularHitchinDatum N) (i : ℕ) : ℕ :=
  let μ := d.n / d.q
  if i < N - μ - 1 then i + 1 else (N - 1 - i) * (d.p - 1)

theorem mirrorLtTypeISpineRank_def {N : ℕ} (d : IrregularHitchinDatum N) (i : ℕ) :
    mirrorLtTypeISpineRank d i =
      let μ := d.n / d.q
      if i < N - μ - 1 then i + 1 else (N - 1 - i) * (d.p - 1) := by rfl

private theorem typeI_lt_params {N : ℕ} (d : IrregularHitchinDatum N) (hI : d.IsTypeI)
    (hpN : d.p < N) (hp2 : 2 ≤ d.p) :
    1 ≤ d.n / d.q ∧ d.n / d.q + 2 ≤ N ∧ (N - d.n / d.q - 1) + d.n / d.q = N - 1 := by
  rw [IrregularHitchinDatum.isTypeI_iff] at hI
  have hp' := d.p_def; have hb' := d.b_def; have hm := d.hm
  have hpb : d.p < d.b := by omega
  have hqn : d.q < d.n := by rw [hp', hb'] at hpb; nlinarith
  have hmu1 : 1 ≤ d.n / d.q := Nat.div_pos hqn.le d.q_pos
  have hle : d.n / d.q + 2 ≤ N := by
    by_cases hq1 : d.q = 1
    · have hm2 : 2 ≤ d.m := by rw [hq1, mul_one] at hp'; omega
      have hdiv : d.n / d.q = d.n := by rw [hq1, Nat.div_one]
      rw [hdiv]
      have h2n : 2 * d.n ≤ d.b := by rw [hb']; nlinarith
      omega
    · have hq2 : 2 ≤ d.q := by have := d.q_pos; omega
      have hdn : d.n ≤ d.b := by rw [hb']; nlinarith
      rcases eq_or_lt_of_le hmu1 with h1 | h2
      · omega
      · have hqmu : 2 * (d.n / d.q) ≤ d.n := by
          calc 2 * (d.n / d.q) ≤ d.q * (d.n / d.q) := Nat.mul_le_mul_right _ hq2
            _ ≤ d.n := Nat.mul_div_le d.n d.q
        omega
  exact ⟨hmu1, hle, by omega⟩

/-- Exact identification of `mirrorLtTypeISpineRank` with `(mirrorQuiverLt d).rank` on Type I
theories with `d.p < N`. -/
theorem mirrorLtTypeISpineRank_eq_mirrorQuiverLt {N : ℕ} (d : IrregularHitchinDatum N)
    (hI : d.IsTypeI) (hpN : d.p < N) :
    (∀ i : Fin (N - d.n / d.q - 1),
        mirrorLtTypeISpineRank d i.val = (mirrorQuiverLt d).rank (.tailA i)) ∧
      (∀ j : Fin (d.n / d.q),
        mirrorLtTypeISpineRank d ((N - d.n / d.q - 1) + (d.n / d.q - 1 - j.val)) =
          (mirrorQuiverLt d).rank (.tailBUpper j)) := by
  by_cases hp2 : 2 ≤ d.p
  · obtain ⟨_, hμN, hlen⟩ := typeI_lt_params d hI hpN hp2
    rw [IrregularHitchinDatum.isTypeI_iff] at hI
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := i.isLt
      rw [mirrorLtTypeISpineRank_def, ite_eq_left hi, mirrorQuiverLt_rank_tailA]
    · have hj := j.isLt
      have hge :
          ¬ ((N - d.n / d.q - 1) + (d.n / d.q - 1 - j.val) < N - d.n / d.q - 1) := by
        omega
      have hsub :
          N - 1 - ((N - d.n / d.q - 1) + (d.n / d.q - 1 - j.val)) = j.val + 1 := by
        omega
      rw [mirrorLtTypeISpineRank_def, ite_eq_right hge, hsub, mirrorQuiverLt_rank_tailBUpper, hI,
        Nat.sub_self, add_zero]
  · have hp1 : d.p = 1 := by have := d.p_pos; omega
    have hm1 : d.m = 1 := by
      have hp' := d.p_def; rw [hp1] at hp'
      have := d.hm; have := d.q_pos; nlinarith
    have hq1 : d.q = 1 := by
      have hp' := d.p_def; rw [hp1, hm1, one_mul] at hp'; exact hp'.symm
    rw [IrregularHitchinDatum.isTypeI_iff] at hI
    have hb' := d.b_def
    have hnN : d.n = N := by rw [hm1, one_mul] at hb'; omega
    have hdiv : d.n / d.q = N := by rw [hnN, hq1, Nat.div_one]
    refine ⟨fun i ↦ by have := i.isLt; omega, fun j ↦ ?_⟩
    have hnot :
        ¬ ((N - d.n / d.q - 1) + (d.n / d.q - 1 - j.val) < N - d.n / d.q - 1) := by
      omega
    rw [mirrorLtTypeISpineRank_def, ite_eq_right hnot, mirrorQuiverLt_rank_tailBUpper, hI,
      Nat.sub_self, add_zero, hp1, Nat.sub_self, mul_zero, mul_zero]

private theorem div_mul_add_div_eq {a b q : ℕ} (hq : 0 < q) :
    (a * q + b) / q = a + b / q ∧ (a * q + b) % q = b % q := by
  rw [add_comm (a * q) b, Nat.add_mul_div_right _ _ hq, Nat.add_mul_mod_self_right, add_comm]
  exact ⟨rfl, rfl⟩

/-- **General 3d mirror quiver subtraction for $p > b$** (`subsec:iso3dmatch`, L2850--L2907):
for `2 ≤ d.p`, `d.b < N`, and `d.b < d.p`, subtracting `subQuiverRank d.p d.b N` from
`mirrorLtTypeISpineRank (landscapeReducedDatum d)` vanishes on the first `(N - d.b)*(d.p - 2)`
nodes and reproduces `mirrorQuiverGt d` on the remaining `(N - 1) + (N - d.b)` spine nodes, with
identical `d.m` complete-graph nodes, edge multiplicities, and `hFree`. -/
theorem mirror_subtraction_gt {N : ℕ} (d : IrregularHitchinDatum N) (hp2 : 2 ≤ d.p)
    (hbN : d.b < N) (hbp : d.b < d.p) :
    let d' := landscapeReducedDatum d
    let N' := (N - d.b) * d.p + d.b
    let c := (N - d.b) * (d.p - 2)
    d'.IsTypeI ∧ d'.p < N' ∧
      d'.n / d'.q = N - d.b ∧ d'.n % d'.q = d.n ∧
      d'.m = d.m ∧
      (mirrorQuiverLt d').hFree = (mirrorQuiverGt d).hFree ∧
      (∀ (i j : Fin d.m),
        (mirrorQuiverLt d').mult
          (.complete ⟨i.val, by rw [landscapeReducedDatum_m]; exact i.isLt⟩)
          (.complete ⟨j.val, by rw [landscapeReducedDatum_m]; exact j.isLt⟩) =
        (mirrorQuiverGt d).mult (.complete i) (.complete j)) ∧
      (∀ (i : Fin d.m) (hA : 0 < N' - d'.n / d'.q - 1) (hB : 0 < d'.n / d'.q)
        (hAd : 0 < N - 1) (hBd : 0 < N - d.b),
        (mirrorQuiverLt d').mult
          (.complete ⟨i.val, by rw [landscapeReducedDatum_m]; exact i.isLt⟩)
          (.tailA ⟨N' - d'.n / d'.q - 2, by omega⟩) =
        (mirrorQuiverGt d).mult (.complete i) (.tailA ⟨N - 2, by omega⟩) ∧
        (mirrorQuiverLt d').mult
          (.complete ⟨i.val, by rw [landscapeReducedDatum_m]; exact i.isLt⟩)
          (.tailBUpper ⟨d'.n / d'.q - 1, by omega⟩) =
        (mirrorQuiverGt d).mult (.complete i) (.tailB ⟨N - d.b - 1, by omega⟩)) ∧
      (∀ i < N' - 1, subQuiverRank d.p d.b N i ≤ mirrorLtTypeISpineRank d' i) ∧
      (∀ i < c, mirrorLtTypeISpineRank d' i - subQuiverRank d.p d.b N i = 0) ∧
      (∀ j : Fin (N - 1),
        mirrorLtTypeISpineRank d' (c + j.val) - subQuiverRank d.p d.b N (c + j.val) =
          (mirrorQuiverGt d).rank (.tailA j)) ∧
      (∀ r : Fin (N - d.b),
        mirrorLtTypeISpineRank d' (c + (N - 1) + r.val) -
          subQuiverRank d.p d.b N (c + (N - 1) + r.val) =
          (mirrorQuiverGt d).rank (.tailB ⟨N - d.b - 1 - r.val, by omega⟩)) := by
  intro d' N' c
  have hnq : d.n < d.q := by
    have := d.p_def; have := d.b_def; have := d.hm
    nlinarith
  obtain ⟨hdiv, hmod⟩ := div_mul_add_div_eq (a := N - d.b) (b := d.n) d.q_pos
  have hdiv' : d'.n / d'.q = N - d.b := by
    dsimp [d']; rw [landscapeReducedDatum_n, landscapeReducedDatum_q, hdiv,
      Nat.div_eq_of_lt hnq, add_zero]
  have hmod' : d'.n % d'.q = d.n := by
    dsimp [d']; rw [landscapeReducedDatum_n, landscapeReducedDatum_q, hmod,
      Nat.mod_eq_of_lt hnq]
  have hc_add : c + (N - 1) = N' - (N - d.b) - 1 := by
    dsimp [c, N']
    have h1 : (N - d.b) * (d.p - 2) + 2 * (N - d.b) = (N - d.b) * d.p := by
      calc (N - d.b) * (d.p - 2) + 2 * (N - d.b) = (N - d.b) * ((d.p - 2) + 2) := by ring
        _ = (N - d.b) * d.p := by rw [Nat.sub_add_cancel hp2]
    omega
  have hc_total : c + (N - 1) + (N - d.b) = N' - 1 := by
    have hb := d.b_pos
    have hnb : 1 ≤ N - d.b := by omega
    have hle_p : N - d.b ≤ (N - d.b) * d.p := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [N'] at hc_add ⊢; omega
  have hk0_pos : 2 < d.p → ((N - d.b) * (d.p - 2) - 1) + N = c + (N - 1) := by
    intro hp2gt
    have h1 : 1 ≤ (N - d.b) * (d.p - 2) := Nat.mul_pos (by omega) (by omega)
    dsimp [c]; omega
  refine ⟨landscapeReducedDatum_isTypeI d, landscapeReducedDatum_p_lt d hbN, hdiv', hmod', rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mirrorQuiverLt_hFree, mirrorQuiverGt_hFree, hmod', landscapeReducedDatum_m,
      landscapeReducedDatum_q]
  · intro i j
    rw [mirrorQuiverLt_mult_complete_complete, mirrorQuiverGt_mult_complete_complete, hmod',
      landscapeReducedDatum_q]
    simp only [Fin.ext_iff, ne_eq]
  · intro i hA hB hAd hBd
    dsimp only [N'] at hA
    rw [mirrorQuiverLt_mult_complete_tailA, mirrorQuiverGt_mult_complete_tailA,
      mirrorQuiverLt_mult_complete_tailBUpper, mirrorQuiverGt_mult_complete_tailB]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left (by dsimp only [N']; omega), ite_eq_left (by dsimp only; omega)]
      exact hmod'
    · rw [ite_eq_left (by dsimp only; omega), ite_eq_left (by dsimp only; omega), hmod',
        landscapeReducedDatum_q]
  · intro i hi
    rcases lt_or_ge i c with hic | hic
    · have hp2gt : 2 < d.p := by
        rcases eq_or_lt_of_le hp2 with h2 | hgt
        · exfalso; dsimp [c] at hic; rw [h2] at hic; simp at hic
        · exact hgt
      have hsp : mirrorLtTypeISpineRank d' i = i + 1 := by
        rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
      have hsq : subQuiverRank d.p d.b N i = i + 1 := by
        rw [subQuiverRank_def]
        rcases lt_or_ge i ((N - d.b) * (d.p - 2) - 1) with h1 | h1
        · exact ite_eq_left h1
        · have hce : i = c - 1 := by dsimp [c] at hic h1 ⊢; omega
          have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
            have := hk0_pos hp2gt; dsimp [c] at this h1 ⊢; omega
          rw [ite_eq_right (by omega), ite_eq_left hltN]
          dsimp [c] at hce; omega
      omega
    · rcases lt_or_ge i (c + (N - 1)) with hiA | hiB
      · have hsp : mirrorLtTypeISpineRank d' i = i + 1 := by
          rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
        have hsq : subQuiverRank d.p d.b N i = c := by
          rw [subQuiverRank_def]
          rcases eq_or_lt_of_le hp2 with h2 | hp2gt
          · have hc0 : c = 0 := by dsimp [c]; rw [h2]; simp
            rw [hc0, h2]
            simp only [tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
            exact ite_eq_left (by omega)
          · have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
              have := hk0_pos hp2gt; omega
            rw [ite_eq_right (by dsimp [c] at hic; omega), ite_eq_left hltN]
        rw [hsp, hsq]; omega
      · have hsp : mirrorLtTypeISpineRank d' i = (N' - 1 - i) * (d.p - 1) := by
          rw [mirrorLtTypeISpineRank_def, hdiv', landscapeReducedDatum_p]
          exact ite_eq_right (by omega)
        have hsq : subQuiverRank d.p d.b N i = (N' - 1 - i) * (d.p - 2) := by
          rw [subQuiverRank_def]
          rcases eq_or_lt_of_le hp2 with h2 | hp2gt
          · simp only [h2, tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
            split_ifs <;> simp
          · have hltN : ¬ i < ((N - d.b) * (d.p - 2) - 1) + N := by
              have := hk0_pos hp2gt; omega
            rw [ite_eq_right (by dsimp [c] at hiB; omega), ite_eq_right hltN]
        rw [hsp, hsq]; exact Nat.mul_le_mul_left _ (by omega)
  · intro i hic
    have hp2gt : 2 < d.p := by
      rcases eq_or_lt_of_le hp2 with h2 | hgt
      · exfalso; dsimp [c] at hic; rw [h2] at hic; simp at hic
      · exact hgt
    have hsp : mirrorLtTypeISpineRank d' i = i + 1 := by
      rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
    have hsq : subQuiverRank d.p d.b N i = i + 1 := by
      rw [subQuiverRank_def]
      rcases lt_or_ge i ((N - d.b) * (d.p - 2) - 1) with h1 | h1
      · exact ite_eq_left h1
      · have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; dsimp [c] at hic h1 ⊢; omega
        rw [ite_eq_right (by omega), ite_eq_left hltN]
        dsimp [c] at hic h1 ⊢; omega
    omega
  · intro j
    have hj := j.isLt
    have hsp : mirrorLtTypeISpineRank d' (c + j.val) = c + j.val + 1 := by
      rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
    have hsq : subQuiverRank d.p d.b N (c + j.val) = c := by
      rw [subQuiverRank_def]
      rcases eq_or_lt_of_le hp2 with h2 | hp2gt
      · have hc0 : c = 0 := by dsimp [c]; rw [h2]; simp
        rw [hc0, h2]
        simp only [tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
        exact ite_eq_left (by omega)
      · have hltN : c + j.val < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; omega
        rw [ite_eq_right (by dsimp [c]; omega), ite_eq_left hltN]
    rw [hsp, hsq, mirrorQuiverGt_rank_tailA]; omega
  · intro r
    have hr := r.isLt
    have hsp : mirrorLtTypeISpineRank d' (c + (N - 1) + r.val) =
        (N - d.b - r.val) * (d.p - 1) := by
      rw [mirrorLtTypeISpineRank_def, hdiv', landscapeReducedDatum_p, ite_eq_right (by omega)]
      have hsub : N' - 1 - (c + (N - 1) + r.val) = N - d.b - r.val := by omega
      rw [hsub]
    have hsq : subQuiverRank d.p d.b N (c + (N - 1) + r.val) =
        (N - d.b - r.val) * (d.p - 2) := by
      rw [subQuiverRank_def]
      have hsub : N' - 1 - (c + (N - 1) + r.val) = N - d.b - r.val := by omega
      rcases eq_or_lt_of_le hp2 with h2 | hp2gt
      · simp only [h2, tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
        split_ifs <;> simp
      · have hltN : ¬ c + (N - 1) + r.val < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; omega
        rw [ite_eq_right (by dsimp [c]; omega), ite_eq_right hltN, hsub]
    rw [hsp, hsq, mirrorQuiverGt_rank_tailB]
    change (N - d.b - r.val) * (d.p - 1) - (N - d.b - r.val) * (d.p - 2) =
      (N - d.b - 1 - r.val) + 1
    have hmul : (N - d.b - r.val) * (d.p - 1) - (N - d.b - r.val) * (d.p - 2) =
        N - d.b - r.val := by
      have : (N - d.b - r.val) * (d.p - 1) =
          (N - d.b - r.val) * (d.p - 2) + (N - d.b - r.val) := by
        calc (N - d.b - r.val) * (d.p - 1) = (N - d.b - r.val) * ((d.p - 2) + 1) := by
                rw [show d.p - 1 = (d.p - 2) + 1 by omega]
          _ = (N - d.b - r.val) * (d.p - 2) + (N - d.b - r.val) := by ring
      omega
    rw [hmul]; omega

private theorem mirrorLt_params_local {N : ℕ} (d : IrregularHitchinDatum N)
    (hp2 : 2 ≤ d.p) (hpb : d.p < d.b) :
    1 ≤ d.n / d.q ∧ d.n / d.q + 2 ≤ N ∧ (N - d.n / d.q - 1) + d.n / d.q = N - 1 := by
  have hp' := d.p_def; have hb' := d.b_def; have hm := d.hm; have hble := d.b_le
  have hqn : d.q < d.n := by nlinarith
  have hmu1 : 1 ≤ d.n / d.q := Nat.div_pos hqn.le d.q_pos
  have hle : d.n / d.q + 2 ≤ N := by
    by_cases hq1 : d.q = 1
    · have hm2 : 2 ≤ d.m := by rw [hq1, mul_one] at hp'; omega
      have hdiv : d.n / d.q = d.n := by rw [hq1, Nat.div_one]
      rw [hdiv]
      have h2n : 2 * d.n ≤ N := by nlinarith
      omega
    · have hq2 : 2 ≤ d.q := by have := d.q_pos; omega
      have hdn : d.n ≤ N := by nlinarith
      rcases eq_or_lt_of_le hmu1 with h1 | h2
      · omega
      · have hqmu : 2 * (d.n / d.q) ≤ d.n := by
          calc 2 * (d.n / d.q) ≤ d.q * (d.n / d.q) := Nat.mul_le_mul_right _ hq2
            _ ≤ d.n := Nat.mul_div_le d.n d.q
        omega
  exact ⟨hmu1, hle, by omega⟩

/-- **General 3d mirror quiver subtraction for $p < b$** (`subsec:iso3dmatch`, L2910--L2960):
for `2 ≤ d.p`, `d.b < N`, and `d.p < d.b`, subtracting `subQuiverRank d.p d.b N` from
`mirrorLtTypeISpineRank (landscapeReducedDatum d)` vanishes on the first `(N - d.b)*(d.p - 2)`
nodes and reproduces the complete spine `tailA`, `tailBUpper`, and `tailBLower` of
`mirrorQuiverLt d`, with identical `d.m` complete-graph nodes, edge multiplicities, and `hFree`. -/
theorem mirror_subtraction_lt {N : ℕ} (d : IrregularHitchinDatum N) (hp2 : 2 ≤ d.p)
    (hbN : d.b < N) (hpb : d.p < d.b) :
    let d' := landscapeReducedDatum d
    let N' := (N - d.b) * d.p + d.b
    let c := (N - d.b) * (d.p - 2)
    let μ := d.n / d.q
    let ν := d.n % d.q
    d'.IsTypeI ∧ d'.p < N' ∧
      d'.n / d'.q = (N - d.b) + μ ∧ d'.n % d'.q = ν ∧
      d'.m = d.m ∧
      (mirrorQuiverLt d').hFree = (mirrorQuiverLt d).hFree ∧
      (∀ (i j : Fin d.m),
        (mirrorQuiverLt d').mult
          (.complete ⟨i.val, by rw [landscapeReducedDatum_m]; exact i.isLt⟩)
          (.complete ⟨j.val, by rw [landscapeReducedDatum_m]; exact j.isLt⟩) =
        (mirrorQuiverLt d).mult (.complete i) (.complete j)) ∧
      (∀ (i : Fin d.m) (hA : 0 < N' - d'.n / d'.q - 1) (hB : 0 < d'.n / d'.q)
        (hAd : 0 < N - μ - 1) (hBd : 0 < μ),
        (mirrorQuiverLt d').mult
          (.complete ⟨i.val, by rw [landscapeReducedDatum_m]; exact i.isLt⟩)
          (.tailA ⟨N' - d'.n / d'.q - 2, by omega⟩) =
        (mirrorQuiverLt d).mult (.complete i) (.tailA ⟨N - μ - 2, by omega⟩) ∧
        (mirrorQuiverLt d').mult
          (.complete ⟨i.val, by rw [landscapeReducedDatum_m]; exact i.isLt⟩)
          (.tailBUpper ⟨d'.n / d'.q - 1, by omega⟩) =
        (mirrorQuiverLt d).mult (.complete i) (.tailBUpper ⟨μ - 1, by omega⟩)) ∧
      (∀ i < N' - 1, subQuiverRank d.p d.b N i ≤ mirrorLtTypeISpineRank d' i) ∧
      (∀ i < c, mirrorLtTypeISpineRank d' i - subQuiverRank d.p d.b N i = 0) ∧
      (∀ j : Fin (N - μ - 1),
        mirrorLtTypeISpineRank d' (c + j.val) - subQuiverRank d.p d.b N (c + j.val) =
          (mirrorQuiverLt d).rank (.tailA j)) ∧
      (∀ s : Fin μ,
        mirrorLtTypeISpineRank d' (c + (N - μ - 1) + s.val) -
          subQuiverRank d.p d.b N (c + (N - μ - 1) + s.val) =
          (mirrorQuiverLt d).rank (.tailBUpper ⟨μ - 1 - s.val, by omega⟩)) ∧
      (∀ r : Fin (N - d.b),
        mirrorLtTypeISpineRank d' (c + (N - 1) + r.val) -
          subQuiverRank d.p d.b N (c + (N - 1) + r.val) =
          (mirrorQuiverLt d).rank (.tailBLower ⟨N - d.b - 1 - r.val, by omega⟩)) := by
  intro d' N' c μ ν
  obtain ⟨hμ1, hμN, hlen⟩ := mirrorLt_params_local d hp2 hpb
  change 1 ≤ μ at hμ1; change μ + 2 ≤ N at hμN; change (N - μ - 1) + μ = N - 1 at hlen
  obtain ⟨hdiv, hmod⟩ := div_mul_add_div_eq (a := N - d.b) (b := d.n) d.q_pos
  have hdiv' : d'.n / d'.q = (N - d.b) + μ := by
    dsimp [d', μ]; rw [landscapeReducedDatum_n, landscapeReducedDatum_q, hdiv]
  have hmod' : d'.n % d'.q = ν := by
    dsimp [d', ν]; rw [landscapeReducedDatum_n, landscapeReducedDatum_q, hmod]
  have hcut : c + (N - μ - 1) = N' - ((N - d.b) + μ) - 1 := by
    dsimp [c, N']
    have h1 : (N - d.b) * (d.p - 2) + 2 * (N - d.b) = (N - d.b) * d.p := by
      calc (N - d.b) * (d.p - 2) + 2 * (N - d.b) = (N - d.b) * ((d.p - 2) + 2) := by ring
        _ = (N - d.b) * d.p := by rw [Nat.sub_add_cancel hp2]
    omega
  have hc_top : c + (N - 1) = N' - (N - d.b) - 1 := by
    dsimp [c, N']
    have h1 : (N - d.b) * (d.p - 2) + 2 * (N - d.b) = (N - d.b) * d.p := by
      calc (N - d.b) * (d.p - 2) + 2 * (N - d.b) = (N - d.b) * ((d.p - 2) + 2) := by ring
        _ = (N - d.b) * d.p := by rw [Nat.sub_add_cancel hp2]
    omega
  have hc_total : c + (N - 1) + (N - d.b) = N' - 1 := by
    have hb := d.b_pos
    have hnb : 1 ≤ N - d.b := by omega
    have hle_p : N - d.b ≤ (N - d.b) * d.p := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [N'] at hc_top ⊢; omega
  have hk0_pos : 2 < d.p → ((N - d.b) * (d.p - 2) - 1) + N = c + (N - 1) := by
    intro hp2gt
    have h1 : 1 ≤ (N - d.b) * (d.p - 2) := Nat.mul_pos (by omega) (by omega)
    dsimp [c]; omega
  refine ⟨landscapeReducedDatum_isTypeI d, landscapeReducedDatum_p_lt d hbN, hdiv', hmod', rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mirrorQuiverLt_hFree, mirrorQuiverLt_hFree, hmod', landscapeReducedDatum_m,
      landscapeReducedDatum_q]
  · intro i j
    rw [mirrorQuiverLt_mult_complete_complete, mirrorQuiverLt_mult_complete_complete, hmod',
      landscapeReducedDatum_q]
    simp only [ν, Fin.ext_iff, ne_eq]
  · intro i hA hB hAd hBd
    dsimp only [N'] at hA; dsimp only [μ] at hAd hBd
    rw [mirrorQuiverLt_mult_complete_tailA, mirrorQuiverLt_mult_complete_tailA,
      mirrorQuiverLt_mult_complete_tailBUpper, mirrorQuiverLt_mult_complete_tailBUpper]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left (by dsimp only [N']; omega), ite_eq_left (by dsimp only [μ]; omega)]
      exact hmod'
    · rw [ite_eq_left (by dsimp only; omega), ite_eq_left (by dsimp only [μ]; omega),
        hmod', landscapeReducedDatum_q]
  · intro i hi
    rcases lt_or_ge i c with hic | hic
    · have hp2gt : 2 < d.p := by
        rcases eq_or_lt_of_le hp2 with h2 | hgt
        · exfalso; dsimp [c] at hic; rw [h2] at hic; simp at hic
        · exact hgt
      have hsp : mirrorLtTypeISpineRank d' i = i + 1 := by
        rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
      have hsq : subQuiverRank d.p d.b N i = i + 1 := by
        rw [subQuiverRank_def]
        rcases lt_or_ge i ((N - d.b) * (d.p - 2) - 1) with h1 | h1
        · exact ite_eq_left h1
        · have hce : i = c - 1 := by dsimp [c] at hic h1 ⊢; omega
          have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
            have := hk0_pos hp2gt; dsimp [c] at this h1 ⊢; omega
          rw [ite_eq_right (by omega), ite_eq_left hltN]
          dsimp [c] at hce; omega
      omega
    · rcases lt_or_ge i (c + (N - μ - 1)) with hiA | hiB
      · have hsp : mirrorLtTypeISpineRank d' i = i + 1 := by
          rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
        have hsq : subQuiverRank d.p d.b N i = c := by
          rw [subQuiverRank_def]
          rcases eq_or_lt_of_le hp2 with h2 | hp2gt
          · have hc0 : c = 0 := by dsimp [c]; rw [h2]; simp
            rw [hc0, h2]
            simp only [tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
            exact ite_eq_left (by omega)
          · have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
              have := hk0_pos hp2gt; omega
            rw [ite_eq_right (by dsimp [c] at hic; omega), ite_eq_left hltN]
        rw [hsp, hsq]; omega
      · rcases lt_or_ge i (c + (N - 1)) with hiBU | hiBL
        · have hsp : mirrorLtTypeISpineRank d' i = (N' - 1 - i) * (d.p - 1) := by
            rw [mirrorLtTypeISpineRank_def, hdiv', landscapeReducedDatum_p]
            exact ite_eq_right (by omega)
          have hsq : subQuiverRank d.p d.b N i = c := by
            rw [subQuiverRank_def]
            rcases eq_or_lt_of_le hp2 with h2 | hp2gt
            · have hc0 : c = 0 := by dsimp [c]; rw [h2]; simp
              rw [hc0, h2]
              simp only [tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
              exact ite_eq_left (by omega)
            · have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
                have := hk0_pos hp2gt; omega
              rw [ite_eq_right (by dsimp [c] at hic; omega), ite_eq_left hltN]
          have hmul : (N - d.b) * (d.p - 2) ≤ (N' - 1 - i) * (d.p - 1) := by
            have hle1 : N - d.b < N' - 1 - i := by omega
            exact Nat.mul_le_mul hle1.le (by omega)
          rw [hsp, hsq]; exact hmul
        · have hsp : mirrorLtTypeISpineRank d' i = (N' - 1 - i) * (d.p - 1) := by
            rw [mirrorLtTypeISpineRank_def, hdiv', landscapeReducedDatum_p]
            exact ite_eq_right (by omega)
          have hsq : subQuiverRank d.p d.b N i = (N' - 1 - i) * (d.p - 2) := by
            rw [subQuiverRank_def]
            rcases eq_or_lt_of_le hp2 with h2 | hp2gt
            · simp only [h2, tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
              split_ifs <;> simp
            · have hltN : ¬ i < ((N - d.b) * (d.p - 2) - 1) + N := by
                have := hk0_pos hp2gt; omega
              rw [ite_eq_right (by dsimp [c] at hiBL; omega), ite_eq_right hltN]
          rw [hsp, hsq]; exact Nat.mul_le_mul_left _ (by omega)
  · intro i hic
    have hp2gt : 2 < d.p := by
      rcases eq_or_lt_of_le hp2 with h2 | hgt
      · exfalso; dsimp [c] at hic; rw [h2] at hic; simp at hic
      · exact hgt
    have hsp : mirrorLtTypeISpineRank d' i = i + 1 := by
      rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
    have hsq : subQuiverRank d.p d.b N i = i + 1 := by
      rw [subQuiverRank_def]
      rcases lt_or_ge i ((N - d.b) * (d.p - 2) - 1) with h1 | h1
      · exact ite_eq_left h1
      · have hltN : i < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; dsimp [c] at hic h1 ⊢; omega
        rw [ite_eq_right (by omega), ite_eq_left hltN]
        dsimp [c] at hic h1 ⊢; omega
    omega
  · intro j
    have hj := j.isLt
    have hsp : mirrorLtTypeISpineRank d' (c + j.val) = c + j.val + 1 := by
      rw [mirrorLtTypeISpineRank_def, hdiv']; exact ite_eq_left (by omega)
    have hsq : subQuiverRank d.p d.b N (c + j.val) = c := by
      rw [subQuiverRank_def]
      rcases eq_or_lt_of_le hp2 with h2 | hp2gt
      · have hc0 : c = 0 := by dsimp [c]; rw [h2]; simp
        rw [hc0, h2]
        simp only [tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
        exact ite_eq_left (by omega)
      · have hltN : c + j.val < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; omega
        rw [ite_eq_right (by dsimp [c]; omega), ite_eq_left hltN]
    rw [hsp, hsq, mirrorQuiverLt_rank_tailA]; omega
  · intro s
    have hs := s.isLt
    have hsp : mirrorLtTypeISpineRank d' (c + (N - μ - 1) + s.val) =
        ((N - d.b) + (μ - s.val)) * (d.p - 1) := by
      rw [mirrorLtTypeISpineRank_def, hdiv', landscapeReducedDatum_p, ite_eq_right (by omega)]
      have hsub : N' - 1 - (c + (N - μ - 1) + s.val) = (N - d.b) + (μ - s.val) := by omega
      rw [hsub]
    have hsq : subQuiverRank d.p d.b N (c + (N - μ - 1) + s.val) = c := by
      rw [subQuiverRank_def]
      rcases eq_or_lt_of_le hp2 with h2 | hp2gt
      · have hc0 : c = 0 := by dsimp [c]; rw [h2]; simp
        rw [hc0, h2]
        simp only [tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
        exact ite_eq_left (by omega)
      · have hltN : c + (N - μ - 1) + s.val < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; omega
        rw [ite_eq_right (by dsimp [c]; omega), ite_eq_left hltN]
    rw [hsp, hsq, mirrorQuiverLt_rank_tailBUpper]
    have hexp : ((N - d.b) + (μ - s.val)) * (d.p - 1) =
        c + ((μ - 1 - s.val + 1) * (d.p - 1) + (N - d.b)) := by
      dsimp [c]
      rw [show μ - 1 - s.val + 1 = μ - s.val by omega, add_mul]
      have h1 : (N - d.b) * (d.p - 1) = (N - d.b) * (d.p - 2) + (N - d.b) := by
        calc (N - d.b) * (d.p - 1) = (N - d.b) * ((d.p - 2) + 1) := by
                rw [show d.p - 1 = (d.p - 2) + 1 by omega]
          _ = (N - d.b) * (d.p - 2) + (N - d.b) := by ring
      omega
    rw [hexp, Nat.add_sub_cancel_left]
  · intro r
    have hr := r.isLt
    have hsp : mirrorLtTypeISpineRank d' (c + (N - 1) + r.val) =
        (N - d.b - r.val) * (d.p - 1) := by
      rw [mirrorLtTypeISpineRank_def, hdiv', landscapeReducedDatum_p, ite_eq_right (by omega)]
      have hsub : N' - 1 - (c + (N - 1) + r.val) = N - d.b - r.val := by omega
      rw [hsub]
    have hsq : subQuiverRank d.p d.b N (c + (N - 1) + r.val) =
        (N - d.b - r.val) * (d.p - 2) := by
      rw [subQuiverRank_def]
      have hsub : N' - 1 - (c + (N - 1) + r.val) = N - d.b - r.val := by omega
      rcases eq_or_lt_of_le hp2 with h2 | hp2gt
      · simp only [h2, tsub_self, mul_zero, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte]
        split_ifs <;> simp
      · have hltN : ¬ c + (N - 1) + r.val < ((N - d.b) * (d.p - 2) - 1) + N := by
          have := hk0_pos hp2gt; omega
        rw [ite_eq_right (by dsimp [c]; omega), ite_eq_right hltN, hsub]
    rw [hsp, hsq, mirrorQuiverLt_rank_tailBLower]
    change (N - d.b - r.val) * (d.p - 1) - (N - d.b - r.val) * (d.p - 2) =
      (N - d.b - 1 - r.val) + 1
    have hmul : (N - d.b - r.val) * (d.p - 1) - (N - d.b - r.val) * (d.p - 2) =
        N - d.b - r.val := by
      calc (N - d.b - r.val) * (d.p - 1) - (N - d.b - r.val) * (d.p - 2)
          = ((N - d.b - r.val) * (d.p - 2) + (N - d.b - r.val)) -
              (N - d.b - r.val) * (d.p - 2) := by
              rw [show d.p - 1 = (d.p - 2) + 1 by omega, mul_add, mul_one]
        _ = N - d.b - r.val := by omega
    rw [hmul]; omega

/-- Literal node count of `eq:subquiver` (L2828) with the misprinted `$N - 1$ times` plateau. -/
def subquiverLiteralLen (p b N : ℕ) : ℕ := ((N - b) * (p - 2) - 1) + (N - 1) + (N - b)

/-- Repaired node count of `eq:subquiver` with `$N$ times` in the plateau. -/
def subquiverRepairedLen (p b N : ℕ) : ℕ := ((N - b) * (p - 2) - 1) + N + (N - b)

/-- **Statement discrepancy at `eq:subquiver` (L2828, `arXiv:2311.12123v2`)**:
writing `$N - 1$ times` in the plateau of `eq:subquiver` produces length `(N - b)*p + b - 2 =
N' - 2`, failing on Example 5 (`5 ≠ 6`) and Example 6 (`8 ≠ 9`), whereas `$N$ times` restores
exact length `(N - b)*p + b - 1 = N' - 1` for all `2 < p` and `b < N`. -/
theorem erratum_L2828_subquiver_length_counterexample :
    (subquiverLiteralLen 3 4 5 = 5 ∧ subquiverRepairedLen 3 4 5 = 6 ∧
        subquiverLiteralLen 3 4 5 ≠ ((5 - 4) * 3 + 4 - 1)) ∧
      (subquiverLiteralLen 4 2 4 = 8 ∧ subquiverRepairedLen 4 2 4 = 9 ∧
        subquiverLiteralLen 4 2 4 ≠ ((4 - 2) * 4 + 2 - 1)) ∧
      (∀ p b N : ℕ, 2 < p → b < N →
        subquiverLiteralLen p b N = (N - b) * p + b - 2 ∧
        subquiverLiteralLen p b N ≠ (N - b) * p + b - 1 ∧
        subquiverRepairedLen p b N = (N - b) * p + b - 1) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_⟩
  intro p b N hp hbN
  have h1 : 1 ≤ (N - b) * (p - 2) := Nat.mul_pos (by omega) (by omega)
  have h2 : (N - b) * (p - 2) + 2 * (N - b) = (N - b) * p := by
    calc (N - b) * (p - 2) + 2 * (N - b) = (N - b) * ((p - 2) + 2) := by ring
      _ = (N - b) * p := by rw [Nat.sub_add_cancel (by omega)]
  dsimp [subquiverLiteralLen, subquiverRepairedLen]; omega

/-- **Statement discrepancy at L2959 (`arXiv:2311.12123v2`)**:
in `The case p < b`, the prose asserts $\nu' = n$ and $(N' + k') / m - \nu' = k$. On the
genuine Type II theory $D_3^4(\mathfrak{sl}_5, [1^5])$ (`witness345`, $p = 3 < 4 = b$),
`d' = landscapeReducedDatum witness345` has $N' = 7$, $k' = -4$, $\nu' = 1 \ne 4 = n$, and
$(N' + k')/m - \nu' = 2 \ne -1 = k$, while the repaired formulas $\nu' = n \bmod q$ and
$(N' + k')/m - \nu' = q - \nu'$ of `eq:befsub2` (L2917) hold. -/
theorem erratum_L2959_mirror_lt_params_counterexample :
    let d := witness345
    let d' := landscapeReducedDatum d
    let N' := (5 - d.b) * d.p + d.b
    let k' := (d'.p : ℤ) - (N' : ℤ)
    d.p < d.b ∧ d'.n % d'.q = 1 ∧ d.n = 4 ∧ d'.n % d'.q ≠ d.n ∧
      ((N' : ℤ) + k') / (d'.m : ℤ) - (d'.n % d'.q : ℤ) = 2 ∧ d.k = -1 ∧
      ((N' : ℤ) + k') / (d'.m : ℤ) - (d'.n % d'.q : ℤ) ≠ d.k ∧
      d'.n % d'.q = d.n % d.q ∧
      ((N' : ℤ) + k') / (d'.m : ℤ) - (d'.n % d'.q : ℤ) = (d.q : ℤ) - (d.n % d.q : ℤ) := by
  intro d d' N' k'
  obtain ⟨hp, hb, hn, hm, hk, _, _⟩ := witness345_spec
  have hq : d.q = 3 := by
    have := d.p_def; rw [hp, hm, one_mul] at this; exact this.symm
  have hN' : N' = 7 := by dsimp [N']; rw [hp, hb]
  have hd'p : d'.p = 3 := by dsimp [d']; rw [landscapeReducedDatum_p, hp]
  have hd'm : d'.m = 1 := by dsimp [d']; rw [landscapeReducedDatum_m, hm]
  have hd'q : d'.q = 3 := by dsimp [d']; rw [landscapeReducedDatum_q, hq]
  have hd'n : d'.n = 7 := by dsimp [d']; rw [landscapeReducedDatum_n, hb, hq, hn]
  have hk' : k' = -4 := by dsimp [k']; rw [hd'p, hN']; norm_num
  have hmod : d'.n % d'.q = 1 := by rw [hd'n, hd'q]
  refine ⟨by rw [hp, hb]; decide, hmod, hn, by rw [hmod, hn]; decide,
    by rw [hN', hk', hd'm, hd'n, hd'q]; norm_num, hk,
    by rw [hN', hk', hd'm, hd'n, hd'q, hk]; norm_num,
    by rw [hmod, hn, hq], by rw [hN', hk', hd'm, hd'n, hd'q, hn, hq]; norm_num⟩

end GeneralMirrorSubtraction

/-! ### 2. Examples 5 and 6 (Section 4.2) -/

section Examples5And6

private def mkPart (N : ℕ) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = N) :
    Nat.Partition N where
  parts := (L : Multiset ℕ)
  parts_pos := fun hx ↦ hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

private theorem sort_ge_of_pairwise {N : ℕ} (P : Nat.Partition N) (L : List ℕ)
    (hP : P.parts = (L : Multiset ℕ)) (hs : L.Pairwise fun a b ↦ decide (a ≥ b) = true) :
    P.parts.sort (· ≥ ·) = L := by
  rw [hP, Multiset.coe_sort]; exact List.mergeSort_of_pairwise hs

private theorem coulombSpectrum_of_pairs {p b N : ℕ} {Y : Nat.Partition N} {L : List ℕ}
    (hY : Y.parts = (L : Multiset ℕ)) {P : List (ℕ × ℕ)}
    (hP : (List.range' 2 (N + 1 - 2)).flatMap (fun i ↦
      ((List.range' 1 (p - 1)).filter fun k ↦
        i ≤ (L.map (min k)).sum ∧ p < i * p - k * b).map (i, ·)) = P)
    {R : List ℚ} (hR : P.map (fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ)) = R) :
    coulombSpectrum p b N Y = (R : Multiset ℚ) := by
  have hc : coulombPairs p b N Y = P := by
    have hbox : ∀ k, boxesUpToCol Y k = (L.map (min k)).sum := fun k ↦ by
      rw [boxesUpToCol_def, hY]; simp
    rw [coulombPairs_def]; simp_rw [hbox]; exact hP
  rw [coulombSpectrum_def, hc, hR]

/-- Partition `[3, 2^2]` of `7` (`typeI3dRedPartition 3 7`, Example 5). -/
def part3_2_2 : Nat.Partition 7 := mkPart 7 [3, 2, 2] (by decide) (by decide)
/-- Parts of `part3_2_2`. -/
theorem part3_2_2_parts : part3_2_2.parts = ([3, 2, 2] : List ℕ) := by rfl

/-- Partition `[3^2, 2^2]` of `10` (`typeI3dRedPartition 4 10`, Example 6). -/
def part3_2_2_2 : Nat.Partition 10 := mkPart 10 [3, 3, 2, 2] (by decide) (by decide)
/-- Parts of `part3_2_2_2`. -/
theorem part3_2_2_2_parts : part3_2_2_2.parts = ([3, 3, 2, 2] : List ℕ) := by rfl

/-- Quiver index parameters `(m, b, n / q) = (1, 4, 1)` for `witness345` (`Example 5`). -/
theorem witness345_quiver_params :
    witness345.m = 1 ∧ witness345.b = 4 ∧ witness345.n / witness345.q = 1 := by
  obtain ⟨hp, hb, hn, hm, _, _, _⟩ := witness345_spec
  have hq : witness345.q = 3 := by
    have := witness345.p_def; rw [hp, hm, one_mul] at this; exact this.symm
  exact ⟨hm, hb, by rw [hn, hq]⟩

/-- Quiver index parameters `(m, b) = (2, 2)` for `witness424` (`Example 6`). -/
theorem witness424_quiver_params : witness424.m = 2 ∧ witness424.b = 2 :=
  ⟨witness424_spec.2.2.2.1, witness424_spec.2.1⟩

/-- **Example 5** (`subsec:isoex`, `eq:CBSpecEx5`--`eq:ex5quiv2`, L2415--2601):
$D_3^4(\mathfrak{sl}_5, [1^5]) \cong D_3(\mathfrak{sl}_7, [2, 1^5])$ (`witness345`):
- `higgsPartitionR2 3 4 5` equals `part2_1_5`;
- identical Coulomb branch spectrum `{4/3, 5/3, 7/3, 8/3, 11/3}` and central charges
  `(c, a) = (65/12, 5)`;
- IR flavour central charges `k_{su(5)} = 22/3` and `k_{irreg} = 14/3`;
- 3d direct reduction partition `typeI3dRedPartition 3 7 = [3, 2^2]` (`part3_2_2`);
- `T_{[2,1^5]}^{[3,2^2]}(su(7))` has gauge ranks `[1, 3, 3, 2, 1]` and flavors `[0, 2, 1, 0, 0]`,
  matching `mirrorQuiverLt witness345` (`m = 1, μ = 1, ν = 1, hFree = 0`) and inverted quiver
  subtraction `[1, 2, 3, 4, 4, 2] - [1, 1, 1, 1, 1, 1] = [0, 1, 2, 3, 3, 1]` from
  `T_{[1^7]}^{[3,2^2]}(su(7))`. -/
theorem example5_landscape :
    (higgsPartitionR2 3 4 5 (by decide) (by decide)).parts = part2_1_5.parts ∧
      coulombSpectrum 3 4 5 (TauCeti.Nat.Partition.ones 5) =
        ↑([4 / 3, 5 / 3, 7 / 3, 8 / 3, 11 / 3] : List ℚ) ∧
      coulombSpectrum 3 7 7 part2_1_5 =
        coulombSpectrum 3 4 5 (TauCeti.Nat.Partition.ones 5) ∧
      cCentralChargeUV 3 4 5 = 65 / 12 ∧ aCentralChargeUV 3 4 5 = 5 ∧
      cCentralChargeIR 3 7 7 part2_1_5 = 65 / 12 ∧ aCentralChargeIR 3 7 7 part2_1_5 = 5 ∧
      flavourCentralChargeIR 3 7 7 part2_1_5 1 = 22 / 3 ∧
      flavourCentralChargeIR 3 7 7 part2_1_5 2 = 14 / 3 ∧
      (typeI3dRedPartition 3 7 (by decide)).parts = part3_2_2.parts ∧
      part3_2_2.conjugate.Dominates part2_1_5 ∧
      (List.range' 1 5).map (tRhoSigmaGaugeInt part2_1_5 part3_2_2) = [1, 3, 3, 2, 1] ∧
      (List.range' 1 5).map (tRhoSigmaFlavor part3_2_2) = [0, 2, 1, 0, 0] ∧
      (List.range' 1 6).map (tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 7) part3_2_2) =
        [2, 4, 4, 3, 2, 1] ∧
      (List.range 6).map (fun i ↦
        mirrorLtTypeISpineRank (landscapeReducedDatum witness345) i -
          subQuiverRank 3 4 5 i) = [0, 1, 2, 3, 3, 1] ∧
      (mirrorQuiverLt witness345).hFree = 0 ∧
      (mirrorQuiverLt witness345).rank
          (.tailA ⟨0, by rw [witness345_quiver_params.2.2]; decide⟩) = 1 ∧
      (mirrorQuiverLt witness345).rank
          (.tailA ⟨1, by rw [witness345_quiver_params.2.2]; decide⟩) = 2 ∧
      (mirrorQuiverLt witness345).rank
          (.tailA ⟨2, by rw [witness345_quiver_params.2.2]; decide⟩) = 3 ∧
      (mirrorQuiverLt witness345).rank
          (.tailBUpper ⟨0, by rw [witness345_quiver_params.2.2]; decide⟩) = 3 ∧
      (mirrorQuiverLt witness345).rank
          (.tailBLower ⟨0, by rw [witness345_quiver_params.2.1]; decide⟩) = 1 ∧
      (mirrorQuiverLt witness345).mult
          (.complete ⟨0, by rw [witness345_quiver_params.1]; decide⟩)
          (.tailA ⟨2, by rw [witness345_quiver_params.2.2]; decide⟩) = 1 ∧
      (mirrorQuiverLt witness345).mult
          (.complete ⟨0, by rw [witness345_quiver_params.1]; decide⟩)
          (.tailBUpper ⟨0, by rw [witness345_quiver_params.2.2]; decide⟩) = 2 := by
  have hR2 : (higgsPartitionR2 3 4 5 (by decide) (by decide)).parts = part2_1_5.parts := by
    rw [higgsPartitionR2_parts, part2_1_5_parts]; decide
  have hR2eq : higgsPartitionR2 3 4 5 (by decide) (by decide) = part2_1_5 :=
    Nat.Partition.ext hR2
  have hR2_ones : higgsPartitionR2 3 4 5 (by decide) (by decide) =
      higgsPartitionR1 3 4 5 (by decide) (by decide) (TauCeti.Nat.Partition.ones 5) :=
    Nat.Partition.ext (by
      rw [higgsPartitionR2_parts, higgsPartitionR1_parts, TauCeti.Nat.Partition.ones_parts])
  have hcb5 : coulombSpectrum 3 4 5 (TauCeti.Nat.Partition.ones 5) =
      ↑([4 / 3, 5 / 3, 7 / 3, 8 / 3, 11 / 3] : List ℚ) :=
    (coulombSpectrum_of_pairs (TauCeti.Nat.Partition.ones_parts 5)
      (P := [(3, 1), (4, 1), (4, 2), (5, 1), (5, 2)])
      (R := [5 / 3, 8 / 3, 4 / 3, 11 / 3, 7 / 3]) (by decide) (by norm_num)).trans
      (by simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
  have hcbeq : coulombSpectrum 3 7 7 part2_1_5 =
      coulombSpectrum 3 4 5 (TauCeti.Nat.Partition.ones 5) := by
    rw [← hR2eq, hR2_ones]
    exact coulombSpectrum_landscapeReduction (p := 3) (b := 4) (N := 5) (by decide) (by decide) _
  have hex5 := example5_centralCharges
  have hflv1 : flavourCentralChargeIR 3 7 7 part2_1_5 1 = 22 / 3 := by
    rw [← hR2eq, hR2_ones,
      flavourCentralChargeIR_higgsPartitionR1_of_le (p := 3) (b := 4) (N := 5) (α := 1)
        (by decide) (by decide) (by decide) (by decide) _,
      flavourCentralChargeIR_ones, flavourCentralChargeUV_def]
    norm_num
  have hflv2 : flavourCentralChargeIR 3 7 7 part2_1_5 2 = 14 / 3 := by
    rw [← hR2eq, hR2_ones,
      flavourCentralChargeIR_higgsPartitionR1_pred (p := 3) (b := 4) (N := 5) (by decide)
        (by decide) _ (fun y hy ↦ by
          rw [TauCeti.Nat.Partition.ones_parts] at hy
          rw [Multiset.eq_of_mem_replicate hy]; decide),
      flavourCentralChargeIrreg_def]
    norm_num
  have hred : (typeI3dRedPartition 3 7 (by decide)).parts = part3_2_2.parts := by
    rw [typeI3dRedPartition_parts_of_le (by decide) (by decide), typeI3dRedMB_def,
      typeI3dRedMA_def, part3_2_2_parts]
    decide
  have hsort215 : part2_1_5.parts.sort (· ≥ ·) = [2, 1, 1, 1, 1, 1] :=
    sort_ge_of_pairwise part2_1_5 [2, 1, 1, 1, 1, 1] part2_1_5_parts (by decide)
  have hsort7 : (TauCeti.Nat.Partition.ones 7).parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1, 1] :=
    sort_ge_of_pairwise _ [1, 1, 1, 1, 1, 1, 1] (TauCeti.Nat.Partition.ones_parts 7) (by decide)
  have hg : (List.range' 1 5).map (tRhoSigmaGaugeInt part2_1_5 part3_2_2) = [1, 3, 3, 2, 1] := by
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      tRhoSigmaGaugeInt_eq_boxes_sub, hsort215, boxesUpToCol_def, part3_2_2_parts]
    decide
  have hdom : part3_2_2.conjugate.Dominates part2_1_5 := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi2
    have hcard : part2_1_5.parts.card = 6 := by rw [part2_1_5_parts]; decide
    rw [hcard] at hi2
    have h6 : tRhoSigmaGaugeInt part2_1_5 part3_2_2 6 = 0 := by
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort215, boxesUpToCol_def, part3_2_2_parts]; decide
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_def, part3_2_2_parts]
  have hf : (List.range' 1 5).map (tRhoSigmaFlavor part3_2_2) = [0, 2, 1, 0, 0] := by
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      tRhoSigmaFlavor_def, part3_2_2_parts]
    decide
  have hmax : (List.range' 1 6).map
      (tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 7) part3_2_2) = [2, 4, 4, 3, 2, 1] := by
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      tRhoSigmaGaugeInt_eq_boxes_sub, hsort7, boxesUpToCol_def, part3_2_2_parts]
    decide
  obtain ⟨hp, hb, hn, hm, _, _, _⟩ := witness345_spec
  have hq : witness345.q = 3 := by
    have := witness345.p_def; rw [hp, hm, one_mul] at this; exact this.symm
  have hsub : (List.range 6).map (fun i ↦
      mirrorLtTypeISpineRank (landscapeReducedDatum witness345) i -
        subQuiverRank 3 4 5 i) = [0, 1, 2, 3, 3, 1] := by
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_singleton,
      List.nil_append, mirrorLtTypeISpineRank_def, subQuiverRank_def, landscapeReducedDatum_n,
      landscapeReducedDatum_q, landscapeReducedDatum_p, hp, hb, hn, hq]
    decide
  refine ⟨hR2, hcb5, hcbeq, hex5.1, hex5.2.1, hex5.2.2.1, hex5.2.2.2, hflv1, hflv2, hred, hdom,
    hg, hf, hmax, hsub,
    by rw [mirrorQuiverLt_hFree, hm, hn, hq],
    by rw [mirrorQuiverLt_rank_tailA],
    by rw [mirrorQuiverLt_rank_tailA],
    by rw [mirrorQuiverLt_rank_tailA],
    by rw [mirrorQuiverLt_rank_tailBUpper, Fin.val_mk, hp, hb],
    by rw [mirrorQuiverLt_rank_tailBLower],
    by rw [mirrorQuiverLt_mult_complete_tailA, Fin.val_mk, hn, hq]; decide,
    by rw [mirrorQuiverLt_mult_complete_tailBUpper, Fin.val_mk, hn, hq]; decide⟩

/-- **Example 6** (`subsec:isoex`, `eq:ex6ST`--`eq:ex6quiv4`, `eq:Genex6`, L2604--2804):
$D_4^2(\mathfrak{sl}_4, [1^4]) \cong D_4(\mathfrak{sl}_{10}, [3^2, 1^4])$ (`witness424`):
- `higgsPartitionR2 4 2 4` equals `part3_2_1_4`;
- identical Coulomb branch spectrum `{3/2, 3/2, 2, 5/2, 5/2, 3, 7/2}` and `2a - c = 13/2`,
  with Type I `(c, a) = (22/3, 83/12)`;
- IR flavour central charges `k_{su(4)} = 7` and `k_{su(2)} = 5`;
- 3d direct reduction partition `typeI3dRedPartition 4 10 = [3^2, 2^2]` (`part3_2_2_2`);
- `T_{[3^2,1^4]}^{[3^2,2^2]}(su(10))` has gauge ranks `[1, 2, 3, 2, 1]` and flavors
  `[0, 2, 2, 0, 0]`, matching `mirrorQuiverGt witness424` (`m = 2, n = 1, q = 2, hFree = 0`)
  after decoupling/ungauging the complete graph of two `u(1)` nodes;
- inverted quiver subtraction `[1, 2, 3, 4, 5, 6, 7, 6, 3] - [1, 2, 3, 4, 4, 4, 4, 4, 2] =
  [0, 0, 0, 0, 1, 2, 3, 2, 1]` (equivalently `[3,6,7,6,5,4,3,2,1] - [2,4,4,4,4,4,3,2,1] =
  [1,2,3,2,1,0,0,0,0]`) reproduces the 3d mirror quiver. -/
theorem example6_landscape :
    (higgsPartitionR2 4 2 4 (by decide) (by decide)).parts = part3_2_1_4.parts ∧
      coulombSpectrum 4 2 4 (TauCeti.Nat.Partition.ones 4) =
        ↑([3 / 2, 3 / 2, 2, 5 / 2, 5 / 2, 3, 7 / 2] : List ℚ) ∧
      coulombSpectrum 4 10 10 part3_2_1_4 =
        coulombSpectrum 4 2 4 (TauCeti.Nat.Partition.ones 4) ∧
      shapereTachikawa (coulombSpectrum 4 2 4 (TauCeti.Nat.Partition.ones 4)) = 13 / 2 ∧
      cCentralChargeIR 4 10 10 part3_2_1_4 = 22 / 3 ∧
      aCentralChargeIR 4 10 10 part3_2_1_4 = 83 / 12 ∧
      flavourCentralChargeIR 4 10 10 part3_2_1_4 1 = 7 ∧
      flavourCentralChargeIR 4 10 10 part3_2_1_4 3 = 5 ∧
      (typeI3dRedPartition 4 10 (by decide)).parts = part3_2_2_2.parts ∧
      part3_2_2_2.conjugate.Dominates part3_2_1_4 ∧
      (List.range' 1 5).map (tRhoSigmaGaugeInt part3_2_1_4 part3_2_2_2) = [1, 2, 3, 2, 1] ∧
      (List.range' 1 5).map (tRhoSigmaFlavor part3_2_2_2) = [0, 2, 2, 0, 0] ∧
      (List.range' 1 9).map (tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 10) part3_2_2_2) =
        [3, 6, 7, 6, 5, 4, 3, 2, 1] ∧
      (List.range 9).map (subQuiverRank 4 2 4) = [1, 2, 3, 4, 4, 4, 4, 4, 2] ∧
      (List.range 9).map (fun i ↦
        mirrorLtTypeISpineRank (landscapeReducedDatum witness424) i -
          subQuiverRank 4 2 4 i) = [0, 0, 0, 0, 1, 2, 3, 2, 1] ∧
      (mirrorQuiverGt witness424).hFree = 0 ∧
      (mirrorQuiverGt witness424).rank (.tailA ⟨0, by decide⟩) = 1 ∧
      (mirrorQuiverGt witness424).rank (.tailA ⟨1, by decide⟩) = 2 ∧
      (mirrorQuiverGt witness424).rank (.tailA ⟨2, by decide⟩) = 3 ∧
      (mirrorQuiverGt witness424).rank (.tailB ⟨1, by rw [witness424_quiver_params.2]; decide⟩) =
        2 ∧
      (mirrorQuiverGt witness424).rank (.tailB ⟨0, by rw [witness424_quiver_params.2]; decide⟩) =
        1 ∧
      (mirrorQuiverGt witness424).mult (.complete ⟨0, by rw [witness424_quiver_params.1]; decide⟩)
          (.complete ⟨1, by rw [witness424_quiver_params.1]; decide⟩) = 1 ∧
      (∑ i : Fin 2, (mirrorQuiverGt witness424).mult
          (.complete ⟨i.val, by rw [witness424_quiver_params.1]; exact i.isLt⟩)
          (.tailA ⟨2, by decide⟩)) = 2 ∧
      (∑ i : Fin 2, (mirrorQuiverGt witness424).mult
          (.complete ⟨i.val, by rw [witness424_quiver_params.1]; exact i.isLt⟩)
          (.tailB ⟨1, by rw [witness424_quiver_params.2]; decide⟩)) = 2 := by
  have hR2 : (higgsPartitionR2 4 2 4 (by decide) (by decide)).parts = part3_2_1_4.parts := by
    rw [higgsPartitionR2_parts, part3_2_1_4_parts]; decide
  have hR2eq : higgsPartitionR2 4 2 4 (by decide) (by decide) = part3_2_1_4 :=
    Nat.Partition.ext hR2
  have hR2_ones : higgsPartitionR2 4 2 4 (by decide) (by decide) =
      higgsPartitionR1 4 2 4 (by decide) (by decide) (TauCeti.Nat.Partition.ones 4) :=
    Nat.Partition.ext (by
      rw [higgsPartitionR2_parts, higgsPartitionR1_parts, TauCeti.Nat.Partition.ones_parts])
  have hcb6 : coulombSpectrum 4 2 4 (TauCeti.Nat.Partition.ones 4) =
      ↑([3 / 2, 3 / 2, 2, 5 / 2, 5 / 2, 3, 7 / 2] : List ℚ) :=
    (coulombSpectrum_of_pairs (TauCeti.Nat.Partition.ones_parts 4)
      (P := [(2, 1), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3)])
      (R := [3 / 2, 5 / 2, 2, 3 / 2, 7 / 2, 3, 5 / 2]) (by decide) (by norm_num)).trans
      (by simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
  have hcbeq : coulombSpectrum 4 10 10 part3_2_1_4 =
      coulombSpectrum 4 2 4 (TauCeti.Nat.Partition.ones 4) := by
    rw [← hR2eq, hR2_ones]
    exact coulombSpectrum_landscapeReduction (p := 4) (b := 2) (N := 4) (by decide) (by decide) _
  have hex6 := example6_centralCharges
  have hflv1 : flavourCentralChargeIR 4 10 10 part3_2_1_4 1 = 7 := by
    rw [← hR2eq, hR2_ones,
      flavourCentralChargeIR_higgsPartitionR1_of_le (p := 4) (b := 2) (N := 4) (α := 1)
        (by decide) (by decide) (by decide) (by decide) _,
      flavourCentralChargeIR_ones, flavourCentralChargeUV_def]
    norm_num
  have hflv3 : flavourCentralChargeIR 4 10 10 part3_2_1_4 3 = 5 := by
    rw [← hR2eq, hR2_ones,
      flavourCentralChargeIR_higgsPartitionR1_pred (p := 4) (b := 2) (N := 4) (by decide)
        (by decide) _ (fun y hy ↦ by
          rw [TauCeti.Nat.Partition.ones_parts] at hy
          rw [Multiset.eq_of_mem_replicate hy]; decide),
      flavourCentralChargeIrreg_def]
    norm_num
  have hred : (typeI3dRedPartition 4 10 (by decide)).parts = part3_2_2_2.parts := by
    rw [typeI3dRedPartition_parts_of_le (by decide) (by decide), typeI3dRedMB_def,
      typeI3dRedMA_def, part3_2_2_2_parts]
    decide
  have hsort3214 : part3_2_1_4.parts.sort (· ≥ ·) = [3, 3, 1, 1, 1, 1] :=
    sort_ge_of_pairwise part3_2_1_4 [3, 3, 1, 1, 1, 1] part3_2_1_4_parts (by decide)
  have hsort10 : (TauCeti.Nat.Partition.ones 10).parts.sort (· ≥ ·) =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] :=
    sort_ge_of_pairwise _ _ (TauCeti.Nat.Partition.ones_parts 10) (by decide)
  have hg : (List.range' 1 5).map (tRhoSigmaGaugeInt part3_2_1_4 part3_2_2_2) =
      [1, 2, 3, 2, 1] := by
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      tRhoSigmaGaugeInt_eq_boxes_sub, hsort3214, boxesUpToCol_def, part3_2_2_2_parts]
    decide
  have hdom : part3_2_2_2.conjugate.Dominates part3_2_1_4 := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi2
    have hcard : part3_2_1_4.parts.card = 6 := by rw [part3_2_1_4_parts]; decide
    rw [hcard] at hi2
    have h6 : tRhoSigmaGaugeInt part3_2_1_4 part3_2_2_2 6 = 0 := by
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, hsort3214, boxesUpToCol_def, part3_2_2_2_parts]; decide
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_def, part3_2_2_2_parts]
  have hf : (List.range' 1 5).map (tRhoSigmaFlavor part3_2_2_2) = [0, 2, 2, 0, 0] := by
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      tRhoSigmaFlavor_def, part3_2_2_2_parts]
    decide
  have hmax : (List.range' 1 9).map
      (tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 10) part3_2_2_2) =
      [3, 6, 7, 6, 5, 4, 3, 2, 1] := by
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      tRhoSigmaGaugeInt_eq_boxes_sub, hsort10, boxesUpToCol_def, part3_2_2_2_parts]
    decide
  obtain ⟨hp, hb, hn, hm, _, _, _⟩ := witness424_spec
  have hq : witness424.q = 2 := by
    have := witness424.p_def; rw [hp, hm] at this; omega
  have hsubq : (List.range 9).map (subQuiverRank 4 2 4) = [1, 2, 3, 4, 4, 4, 4, 4, 2] := by
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_singleton,
      List.nil_append, subQuiverRank_def]
    decide
  have hsub : (List.range 9).map (fun i ↦
      mirrorLtTypeISpineRank (landscapeReducedDatum witness424) i -
        subQuiverRank 4 2 4 i) = [0, 0, 0, 0, 1, 2, 3, 2, 1] := by
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_singleton,
      List.nil_append, mirrorLtTypeISpineRank_def, subQuiverRank_def, landscapeReducedDatum_n,
      landscapeReducedDatum_q, landscapeReducedDatum_p, hp, hb, hn, hq]
    decide
  have hmA : ∀ (i : Fin witness424.m),
      (mirrorQuiverGt witness424).mult (.complete i) (.tailA ⟨2, by decide⟩) = 1 := by
    intro i; rw [mirrorQuiverGt_mult_complete_tailA, hn]; decide
  have hmB : ∀ (i : Fin witness424.m),
      (mirrorQuiverGt witness424).mult (.complete i)
        (.tailB ⟨1, by rw [witness424_quiver_params.2]; decide⟩) = 1 := by
    intro i; rw [mirrorQuiverGt_mult_complete_tailB]
    change (if 1 + 1 = 4 - witness424.b then witness424.q - witness424.n else 0) = 1
    rw [hb, hn, hq]; decide
  refine ⟨hR2, hcb6, hcbeq, hex6.1, hex6.2.2.1, hex6.2.2.2, hflv1, hflv3, hred, hdom,
    hg, hf, hmax, hsubq, hsub,
    by rw [mirrorQuiverGt_hFree, hm, hn, hq],
    by rw [mirrorQuiverGt_rank_tailA],
    by rw [mirrorQuiverGt_rank_tailA],
    by rw [mirrorQuiverGt_rank_tailA],
    by rw [mirrorQuiverGt_rank_tailB],
    by rw [mirrorQuiverGt_rank_tailB],
    by rw [mirrorQuiverGt_mult_complete_complete, hn, hq,
         ite_eq_left (by simp [Fin.ext_iff])],
    by simp only [hmA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul],
    by simp only [hmB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]⟩

end Examples5And6

end Papers.arxiv_2311_12123
