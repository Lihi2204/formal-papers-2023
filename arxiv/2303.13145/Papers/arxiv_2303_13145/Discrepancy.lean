/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Normalized Laplacian
   eigenvalues of hypergraphs", arXiv:2303.13145, https://arxiv.org/abs/2303.13145. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13145.CheegerInequality
public import Papers.arxiv_2303_13145.EigenvalueBounds

/-!
# Discrepancy Inequality and Independence Bound for Uniform Hypergraphs

Chung-type discrepancy inequality and spectral independence-number upper bound for finite
`k`-uniform hypergraphs (`arXiv:2303.13145v3`, Section 6), together with an explicit tightness
witness on the `(k + 1)`-vertex `k`-uniform complete hypergraph family `K_{k+1}^k`.

## Main declarations

- **Normalized Laplacian spectral gap**:
  `Papers.arxiv_2303_13145.Hypergraph.normLapSpectralGap`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapSpectralGap_def`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapSpectralGap_eq_sup'`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapSpectralGap_nonneg`,
  `Papers.arxiv_2303_13145.Hypergraph.abs_one_sub_normLapEig₁_le_normLapSpectralGap`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapSpectralGap_le_iff`,
  `Papers.arxiv_2303_13145.Hypergraph.exists_eq_normLapSpectralGap`.
- **Discrepancy inequality and independence bound**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.discrepancy_inequality`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.indepNum_le_discrepancy_bound`.
- **Exact invariants and tightness on `K_{k+1}^k`**:
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_size`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_minDegree`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_normLapEig₁_of_mem_Icc`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_normLapSpectralGap`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_indepNum`,
  `Papers.arxiv_2303_13145.Hypergraph.discrepancy_and_indepNum_tight_on_completeMinusOneFin_three`.

## Source correspondence

`main.tex` (`arXiv:2303.13145v3`), Section 6:
- Spectral gap parameter `λ`:
  `Papers.arxiv_2303_13145.Hypergraph.normLapSpectralGap`.
- Theorem 6.1:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.discrepancy_inequality` (proved for both
  connected and disconnected `k`-uniform hypergraphs without isolated vertices).
- Corollary 6.1 (independence-number bound):
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.indepNum_le_discrepancy_bound`.

## Formalization notes

None in the statements of Theorem 6.1 or Corollary 6.1. Note that intermediate displays in
`main.tex` (Section 6) write `\sum_{u \in X} \sum_{v \in Y} e_{uv}` while the definition of
`m(X, Y)` via `\sum_{u \in e \cap X} |e \cap Y \setminus \{u\}|` and `m(X, X) = 0` for
independent `X` exclude diagonal terms `u = v`
(`Papers.arxiv_2303_13145.Hypergraph.cutMul`).
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open scoped InnerProductSpace Matrix
open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Normalized Laplacian Spectral Gap -/

section SpectralGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The nontrivial normalized Laplacian spectral gap
`λ = max { |1 - λ_i(H)| : 1 ≤ i ≤ |V| - 1 }` (`0` when `|V| ≤ 1`). -/
noncomputable def normLapSpectralGap (H : Hypergraph V) : ℝ :=
  if h : 2 ≤ Fintype.card V then
    (Finset.Icc 1 (Fintype.card V - 1)).sup'
      (Finset.nonempty_Icc.mpr (by omega)) fun i ↦ |1 - normLapEig₁ H i|
  else 0

/-- Definitional unfolding of `Hypergraph.normLapSpectralGap`. -/
lemma normLapSpectralGap_def (H : Hypergraph V) :
    normLapSpectralGap H =
      if h : 2 ≤ Fintype.card V then
        (Finset.Icc 1 (Fintype.card V - 1)).sup'
          (Finset.nonempty_Icc.mpr (by omega)) fun i ↦ |1 - normLapEig₁ H i|
      else 0 := rfl

/-- When `2 ≤ Fintype.card V`, `normLapSpectralGap H` equals the `Finset.sup'` over
`Finset.Icc 1 (Fintype.card V - 1)`. -/
theorem normLapSpectralGap_eq_sup' (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) :
    normLapSpectralGap H =
      (Finset.Icc 1 (Fintype.card V - 1)).sup'
        (Finset.nonempty_Icc.mpr (by omega)) fun i ↦ |1 - normLapEig₁ H i| := by
  rw [normLapSpectralGap_def, dite_eq_left hcard]

/-- The normalized Laplacian spectral gap is always nonnegative. -/
theorem normLapSpectralGap_nonneg (H : Hypergraph V) : 0 ≤ normLapSpectralGap H := by
  rw [normLapSpectralGap_def]
  split_ifs with hcard
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |1 - normLapEig₁ H i|) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  · exact le_rfl

/-- Every `i ∈ Finset.Icc 1 (Fintype.card V - 1)` satisfies
`|1 - normLapEig₁ H i| ≤ normLapSpectralGap H`. -/
theorem abs_one_sub_normLapEig₁_le_normLapSpectralGap (H : Hypergraph V) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V - 1) :
    |1 - normLapEig₁ H i| ≤ normLapSpectralGap H := by
  have hcard : 2 ≤ Fintype.card V := by omega
  rw [normLapSpectralGap_eq_sup' H hcard]
  exact Finset.le_sup' (fun j ↦ |1 - normLapEig₁ H j|) (Finset.mem_Icc.mpr ⟨hi1, hin⟩)

/-- Characterization of upper bounds on `normLapSpectralGap H` when `2 ≤ Fintype.card V`. -/
theorem normLapSpectralGap_le_iff (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) {c : ℝ} :
    normLapSpectralGap H ≤ c ↔
      ∀ i ∈ Finset.Icc 1 (Fintype.card V - 1), |1 - normLapEig₁ H i| ≤ c := by
  rw [normLapSpectralGap_eq_sup' H hcard, Finset.sup'_le_iff]

/-- When `2 ≤ Fintype.card V`, `normLapSpectralGap H` is attained by some index
`i ∈ Finset.Icc 1 (Fintype.card V - 1)`. -/
theorem exists_eq_normLapSpectralGap (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) :
    ∃ i ∈ Finset.Icc 1 (Fintype.card V - 1),
      normLapSpectralGap H = |1 - normLapEig₁ H i| := by
  rw [normLapSpectralGap_eq_sup' H hcard]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_Icc.mpr (by omega : 1 ≤ Fintype.card V - 1))
    (fun j ↦ |1 - normLapEig₁ H j|)
  exact ⟨i, hi, heq⟩

end SpectralGap

/-! ### 2. Discrepancy Inequality and Independence-Number Corollary -/

section DiscrepancyTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma norm_toLp_sqrtDegVec_sq (H : Hypergraph V) :
    ‖WithLp.toLp 2 (sqrtDegVec H)‖ ^ 2 = (volume H Finset.univ : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, sqrtDegVec_def,
    Real.sq_sqrt (Nat.cast_nonneg _), volume_def, Nat.cast_sum]

private lemma inner_toLp_sqrtDeg_indicator_eq_volume (H : Hypergraph V) (X : Finset V) :
    let uX : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (sqrtDegMatrix H *ᵥ fun u ↦ if u ∈ X then (1 : ℝ) else 0)
    ⟪uX, WithLp.toLp 2 (sqrtDegVec H)⟫_ℝ = (volume H X : ℝ) := by
  intro uX
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, uX, sqrtDegMatrix_def,
    Matrix.mulVec_diagonal, sqrtDegVec_def]
  have hterm : ∀ u : V,
      Real.sqrt (H.degree u) * (Real.sqrt (H.degree u) * if u ∈ X then (1 : ℝ) else 0) =
        if u ∈ X then (H.degree u : ℝ) else 0 := fun u ↦ by
    by_cases hu : u ∈ X
    · rw [ite_eq_left hu, ite_eq_left hu, mul_one, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · rw [ite_eq_right hu, ite_eq_right hu, mul_zero, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    volume_def, Nat.cast_sum]

private lemma norm_sq_toLp_sqrtDeg_indicator_eq_volume (H : Hypergraph V) (X : Finset V) :
    ‖WithLp.toLp 2 (sqrtDegMatrix H *ᵥ fun u ↦ if u ∈ X then (1 : ℝ) else 0)‖ ^ 2 =
      (volume H X : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, sqrtDegMatrix_def, Matrix.mulVec_diagonal]
  have hterm : ∀ u : V,
      (Real.sqrt (H.degree u) * if u ∈ X then (1 : ℝ) else 0) ^ 2 =
        if u ∈ X then (H.degree u : ℝ) else 0 := fun u ↦ by
    by_cases hu : u ∈ X
    · rw [ite_eq_left hu, ite_eq_left hu, mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]
    · rw [ite_eq_right hu, ite_eq_right hu, mul_zero, zero_pow two_ne_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    volume_def, Nat.cast_sum]

private lemma inner_orth_sub_normLap_le [Nonempty V] {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (hcard : 2 ≤ Fintype.card V)
    {v₀ pX pY : EuclideanSpace ℝ V} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (normLapMatrix H).toEuclideanLin v₀ = 0)
    (hpX : ⟪pX, v₀⟫_ℝ = 0) :
    |⟪pX, pY - (normLapMatrix H).toEuclideanLin pY⟫_ℝ| ≤
      normLapSpectralGap H * (‖pX‖ * ‖pY‖) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normLapMatrix H)
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hid : ⟪pX, pY - (normLapMatrix H).toEuclideanLin pY⟫_ℝ =
      ∑ i : Fin (Fintype.card V),
        (1 - normLapEig₀ H i) * b.repr pX i * b.repr pY i := by
    have hpX_exp : pX = ∑ i : Fin (Fintype.card V), b.repr pX i • b i := (b.sum_repr pX).symm
    have hpY_exp : pY = ∑ j : Fin (Fintype.card V), b.repr pY j • b j := (b.sum_repr pY).symm
    have hL_exp : (normLapMatrix H).toEuclideanLin pY =
        ∑ j : Fin (Fintype.card V), (normLapEig₀ H j * b.repr pY j) • b j := by
      conv_lhs => rw [hpY_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace j, smul_smul, mul_comm]; rfl
    have hdiff_exp : pY - (normLapMatrix H).toEuclideanLin pY =
        ∑ j : Fin (Fintype.card V), ((1 - normLapEig₀ H j) * b.repr pY j) • b j := by
      calc pY - (normLapMatrix H).toEuclideanLin pY
          = (∑ j : Fin (Fintype.card V), b.repr pY j • b j) -
              ∑ j : Fin (Fintype.card V), (normLapEig₀ H j * b.repr pY j) • b j := by
            rw [← hpY_exp, hL_exp]
        _ = ∑ j : Fin (Fintype.card V), ((1 - normLapEig₀ H j) * b.repr pY j) • b j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← sub_smul]; congr 1; ring
    have hinner_b : ∀ i j : Fin (Fintype.card V), ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    have hid_sum : ∀ x : Fin (Fintype.card V),
        ⟪(b.repr pX x • b x),
          ∑ j : Fin (Fintype.card V), ((1 - normLapEig₀ H j) * b.repr pY j) • b j⟫_ℝ =
          (1 - normLapEig₀ H x) * b.repr pX x * b.repr pY x := fun x ↦ by
      rw [inner_sum, Finset.sum_eq_single x]
      · rw [real_inner_smul_left, real_inner_smul_right, hinner_b x x, ite_eq_left rfl]; ring
      · intro j _ hjx
        rw [real_inner_smul_left, real_inner_smul_right, hinner_b x j, ite_eq_right hjx.symm,
          mul_zero, mul_zero]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    conv_lhs => rw [hpX_exp, hdiff_exp]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun x _ ↦ hid_sum x
  have hterm : ∀ i : Fin (Fintype.card V),
      |(1 - normLapEig₀ H i) * b.repr pX i * b.repr pY i| ≤
        normLapSpectralGap H * (|b.repr pX i| * |b.repr pY i|) := fun i ↦ by
    rw [abs_mul, abs_mul]
    have hcoeff : |1 - normLapEig₀ H i| * |b.repr pX i| ≤
        normLapSpectralGap H * |b.repr pX i| := by
      by_cases hil : i = lastIdx
      · subst hil
        by_cases hzero : normLapEig₁ H (Fintype.card V - 1) = 0
        · have hle : |1 - normLapEig₀ H lastIdx| ≤ normLapSpectralGap H := by
            have hlast : normLapEig₀ H lastIdx = 0 := by
              rw [← normLapEig₁_eq H Fintype.card_pos le_rfl]
              exact HasCardGeTwoEdges.normLapEig₁_last_eq_zero hge
            have hsub1 : (1 : ℝ) = |1 - normLapEig₁ H (Fintype.card V - 1)| := by
              rw [hzero, sub_zero, abs_one]
            rw [hlast, sub_zero, abs_one, hsub1]
            exact abs_one_sub_normLapEig₁_le_normLapSpectralGap H (by omega) le_rfl
          exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        · have hpos : 0 < normLapEig₁ H (Fintype.card V - 1) :=
            lt_of_le_of_ne (HasCardGeTwoEdges.normLapEig₁_nonneg hge (Fintype.card V - 1))
              (Ne.symm hzero)
          have hlam_eq : normLapEig₁ H (Fintype.card V - 1) =
              normLapEig₀ H ⟨Fintype.card V - 2, by omega⟩ :=
            normLapEig₁_eq H (by omega) (by omega)
          have hv₀_repr : ∀ k : Fin (Fintype.card V), k ≠ lastIdx → b.repr v₀ k = 0 := by
            intro k hk
            have hk_le : k.1 ≤ Fintype.card V - 2 := by
              have hlt := k.2
              have hne : k.1 ≠ Fintype.card V - 1 := fun heq ↦ hk (Fin.ext heq)
              omega
            have hsymm := hT (b k) v₀
            rw [hv₀_eig, inner_zero_right,
              hT.apply_eigenvectorBasis finrank_euclideanSpace k, real_inner_smul_left] at hsymm
            have hk_pos : 0 < (isHermitian_normLapMatrix H).eigenvalues₀ k := by
              rw [← normLapEig₀_def]
              exact lt_of_lt_of_le (hlam_eq ▸ hpos)
                (normLapEig₀_antitone H (by rw [Fin.le_def]; exact hk_le))
            rw [b.repr_apply_apply]
            exact (mul_eq_zero.mp hsymm).resolve_left hk_pos.ne'
          have hv₀_span : v₀ = b.repr v₀ lastIdx • b lastIdx := by
            conv_lhs => rw [← b.sum_repr v₀]
            rw [Finset.sum_eq_single lastIdx]
            · intro k _ hkne; rw [hv₀_repr k hkne, zero_smul]
            · exact fun hnot ↦ (hnot (Finset.mem_univ lastIdx)).elim
          have hc_ne : b.repr v₀ lastIdx ≠ 0 := fun h0 ↦ by
            rw [h0, zero_smul] at hv₀_span
            rw [hv₀_span, norm_zero] at hv₀_norm
            norm_num at hv₀_norm
          have hpX_last : b.repr pX lastIdx = 0 := by
            have horth := hpX
            rw [hv₀_span, real_inner_smul_right, real_inner_comm, ← b.repr_apply_apply] at horth
            exact (mul_eq_zero.mp horth).resolve_left hc_ne
          simp [hpX_last]
      · have hilt : i.1 < Fintype.card V - 1 := by
          have := i.2
          have : i.1 ≠ Fintype.card V - 1 := fun heq ↦ hil (Fin.ext heq)
          omega
        have heig : normLapEig₀ H i = normLapEig₁ H (i.1 + 1) := by
          rw [normLapEig₁_eq H (by omega) (by omega)]
          exact congrArg (normLapEig₀ H) (Fin.ext (by simp))
        have hle : |1 - normLapEig₀ H i| ≤ normLapSpectralGap H := by
          rw [heig]
          exact abs_one_sub_normLapEig₁_le_normLapSpectralGap H (by omega) (by omega)
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    calc |1 - normLapEig₀ H i| * |b.repr pX i| * |b.repr pY i|
        ≤ (normLapSpectralGap H * |b.repr pX i|) * |b.repr pY i| :=
          mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = normLapSpectralGap H * (|b.repr pX i| * |b.repr pY i|) := mul_assoc _ _ _
  have hsum_abs :
      |∑ i : Fin (Fintype.card V), (1 - normLapEig₀ H i) * b.repr pX i * b.repr pY i| ≤
        normLapSpectralGap H * ∑ i : Fin (Fintype.card V), |b.repr pX i| * |b.repr pY i| := by
    calc |∑ i, (1 - normLapEig₀ H i) * b.repr pX i * b.repr pY i|
        ≤ ∑ i, |(1 - normLapEig₀ H i) * b.repr pX i * b.repr pY i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, normLapSpectralGap H * (|b.repr pX i| * |b.repr pY i|) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = normLapSpectralGap H * ∑ i, |b.repr pX i| * |b.repr pY i| := (Finset.mul_sum _ _ _).symm
  have hcs :
      (∑ i : Fin (Fintype.card V), |b.repr pX i| * |b.repr pY i|) ^ 2 ≤
        (‖pX‖ * ‖pY‖) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Fintype.card V)))
      (fun i ↦ |b.repr pX i|) (fun i ↦ |b.repr pY i|)
    have hparseX : ∑ i : Fin (Fintype.card V), |b.repr pX i| ^ 2 = ‖pX‖ ^ 2 := by
      simp_rw [sq_abs]
      simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right pX
    have hparseY : ∑ i : Fin (Fintype.card V), |b.repr pY i| ^ 2 = ‖pY‖ ^ 2 := by
      simp_rw [sq_abs]
      simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right pY
    rw [hparseX, hparseY, ← mul_pow] at h1
    exact h1
  have hsum_cs : ∑ i : Fin (Fintype.card V), |b.repr pX i| * |b.repr pY i| ≤ ‖pX‖ * ‖pY‖ :=
    le_of_sq_le_sq hcs (by positivity)
  rw [hid]
  exact hsum_abs.trans (mul_le_mul_of_nonneg_left hsum_cs (normLapSpectralGap_nonneg H))

/-- Discrepancy inequality for uniform hypergraphs: in a `k`-uniform hypergraph (`2 ≤ k`) on a
finite nonempty vertex type with `V(H) = Set.univ` and no isolated vertices, for all subsets
`X Y : Finset V`,
`|m(X, Y) / (k - 1) - vol(X) * vol(Y) / vol(V)| ≤ λ * √(vol(X) * vol(Xᶜ) * vol(Y) * vol(Yᶜ)) /
vol(V)`. -/
theorem IsUniform.discrepancy_inequality [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ)
    (X Y : Finset V) :
    |(cutMul H X Y : ℝ) / ((k : ℝ) - 1) -
        (volume H X : ℝ) * (volume H Y : ℝ) / (volume H Finset.univ : ℝ)| ≤
      normLapSpectralGap H *
        Real.sqrt ((volume H X : ℝ) * (volume H Xᶜ : ℝ) *
          (volume H Y : ℝ) * (volume H Yᶜ : ℝ)) /
        (volume H Finset.univ : ℝ) := by
  have hge : HasCardGeTwoEdges H := IsUniform.hasCardGeTwoEdges hu hk
  have hcard : 2 ≤ Fintype.card V := NoIsolated.two_le_card hno hge hV
  have hvol_pos : (0 : ℝ) < volume H Finset.univ :=
    Nat.cast_pos.mpr (NoIsolated.volume_univ_pos hno hV)
  have hsqrt_vol_pos : 0 < Real.sqrt (volume H Finset.univ : ℝ) := Real.sqrt_pos.mpr hvol_pos
  let zX : V → ℝ := fun u ↦ if u ∈ X then 1 else 0
  let zY : V → ℝ := fun u ↦ if u ∈ Y then 1 else 0
  let uX : EuclideanSpace ℝ V := WithLp.toLp 2 (sqrtDegMatrix H *ᵥ zX)
  let uY : EuclideanSpace ℝ V := WithLp.toLp 2 (sqrtDegMatrix H *ᵥ zY)
  let s : EuclideanSpace ℝ V := WithLp.toLp 2 (sqrtDegVec H)
  let v₀ : EuclideanSpace ℝ V := (Real.sqrt (volume H Finset.univ : ℝ))⁻¹ • s
  have hs_norm_sq : ‖s‖ ^ 2 = (volume H Finset.univ : ℝ) := norm_toLp_sqrtDegVec_sq H
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hvsq : ‖v₀‖ ^ 2 = 1 := by
      dsimp only [v₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_vol_pos.le),
        mul_pow, inv_pow, Real.sq_sqrt hvol_pos.le, hs_norm_sq, inv_mul_cancel₀ hvol_pos.ne']
    exact sq_eq_one_iff.mp hvsq |>.resolve_right (by linarith [norm_nonneg v₀])
  have hv₀_inner_self : ⟪v₀, v₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow]
  have hv₀_eig : (normLapMatrix H).toEuclideanLin v₀ = 0 := by
    dsimp only [v₀]
    rw [map_smul]
    have hs_eig : (normLapMatrix H).toEuclideanLin s = 0 := by
      ext u; exact congrFun (HasCardGeTwoEdges.normLapMatrix_mulVec_sqrtDegVec hge) u
    rw [hs_eig, smul_zero]
  let a : ℝ := ⟪uX, v₀⟫_ℝ
  let b : ℝ := ⟪uY, v₀⟫_ℝ
  have ha_eq : a = (volume H X : ℝ) / Real.sqrt (volume H Finset.univ : ℝ) := by
    dsimp only [a, v₀]
    rw [real_inner_smul_right, inner_toLp_sqrtDeg_indicator_eq_volume, inv_mul_eq_div]
  have hb_eq : b = (volume H Y : ℝ) / Real.sqrt (volume H Finset.univ : ℝ) := by
    dsimp only [b, v₀]
    rw [real_inner_smul_right, inner_toLp_sqrtDeg_indicator_eq_volume, inv_mul_eq_div]
  have hab_eq : a * b = (volume H X : ℝ) * (volume H Y : ℝ) / (volume H Finset.univ : ℝ) := by
    rw [ha_eq, hb_eq, div_mul_div_comm, ← sq, Real.sq_sqrt hvol_pos.le]
  let pX : EuclideanSpace ℝ V := uX - a • v₀
  let pY : EuclideanSpace ℝ V := uY - b • v₀
  have hpX_orth : ⟪pX, v₀⟫_ℝ = 0 := by
    dsimp only [pX]
    rw [inner_sub_left, real_inner_smul_left, hv₀_inner_self, mul_one, sub_self]
  have hpY_orth : ⟪pY, v₀⟫_ℝ = 0 := by
    dsimp only [pY]
    rw [inner_sub_left, real_inner_smul_left, hv₀_inner_self, mul_one, sub_self]
  have hinner_diff :
      ⟪uX, uY - (normLapMatrix H).toEuclideanLin uY⟫_ℝ =
        a * b + ⟪pX, pY - (normLapMatrix H).toEuclideanLin pY⟫_ℝ := by
    have huX_eq : uX = pX + a • v₀ := (sub_add_cancel uX (a • v₀)).symm
    have huY_eq : uY = pY + b • v₀ := (sub_add_cancel uY (b • v₀)).symm
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normLapMatrix H)
    have hLv₀_pY : ⟪v₀, (normLapMatrix H).toEuclideanLin pY⟫_ℝ = 0 := by
      rw [← hT v₀ pY, hv₀_eig, inner_zero_left]
    have huY_sub : uY - (normLapMatrix H).toEuclideanLin uY =
        (pY - (normLapMatrix H).toEuclideanLin pY) + b • v₀ := by
      rw [huY_eq, map_add, map_smul, hv₀_eig, smul_zero, add_zero]; abel
    have hcross : ⟪pX, b • v₀⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hpX_orth, mul_zero]
    have hv₀_p : ⟪a • v₀, pY - (normLapMatrix H).toEuclideanLin pY⟫_ℝ = 0 := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_comm pY v₀, hpY_orth, hLv₀_pY,
        sub_zero, mul_zero]
    have hv₀_v₀ : ⟪a • v₀, b • v₀⟫_ℝ = a * b := by
      rw [real_inner_smul_left, real_inner_smul_right, hv₀_inner_self]; ring
    rw [huX_eq, huY_sub, inner_add_left, inner_add_right, inner_add_right, hcross, hv₀_p, hv₀_v₀]
    ring
  have hinner_cut :
      ⟪uX, uY - (normLapMatrix H).toEuclideanLin uY⟫_ℝ =
        (cutMul H X Y : ℝ) / ((k : ℝ) - 1) := by
    have hdot_u : ⟪uX, uY - (normLapMatrix H).toEuclideanLin uY⟫_ℝ =
        (sqrtDegMatrix H *ᵥ zX) ⬝ᵥ ((1 - normLapMatrix H) *ᵥ (sqrtDegMatrix H *ᵥ zY)) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, uX, uY, PiLp.sub_apply, Matrix.toLpLin_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      ring
    have hsymm_sqrt : (sqrtDegMatrix H *ᵥ zX) ⬝ᵥ
        ((1 - normLapMatrix H) *ᵥ (sqrtDegMatrix H *ᵥ zY)) =
        zX ⬝ᵥ (banerjeeAdjMatrix H *ᵥ zY) := by
      have hvec : sqrtDegMatrix H *ᵥ zX = zX ᵥ* sqrtDegMatrix H := by
        rw [← Matrix.vecMul_transpose, sqrtDegMatrix_def, (Matrix.isSymm_diagonal _).eq]
      have hassoc : zX ⬝ᵥ (banerjeeAdjMatrix H *ᵥ zY) =
          (zX ᵥ* sqrtDegMatrix H) ⬝ᵥ ((1 - normLapMatrix H) *ᵥ (sqrtDegMatrix H *ᵥ zY)) := by
        rw [← sqrtDegMatrix_mul_one_sub_normLapMatrix_mul_sqrtDegMatrix_eq_banerjeeAdjMatrix H,
          Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.dotProduct_mulVec]
      rw [hvec, ← hassoc]
    rw [hdot_u, hsymm_sqrt, IsUniform.dotProduct_banerjeeAdjMatrix_indicator hu X Y]
  have hnorm_pX_sq :
      ‖pX‖ ^ 2 = (volume H X : ℝ) * (volume H Xᶜ : ℝ) / (volume H Finset.univ : ℝ) := by
    have hpyth : ‖uX‖ ^ 2 = ‖pX‖ ^ 2 + ‖a • v₀‖ ^ 2 := by
      have huX_eq : uX = pX + a • v₀ := (sub_add_cancel uX (a • v₀)).symm
      rw [huX_eq, norm_add_sq_real, real_inner_smul_right, hpX_orth, mul_zero, mul_zero, add_zero]
    have hnorm_av₀ : ‖a • v₀‖ ^ 2 = a ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs]
    have huX_sq : ‖uX‖ ^ 2 = (volume H X : ℝ) := norm_sq_toLp_sqrtDeg_indicator_eq_volume H X
    have hvol_sum : (volume H X : ℝ) + (volume H Xᶜ : ℝ) = (volume H Finset.univ : ℝ) := by
      exact_mod_cast Papers.arxiv_2303_13145.Hypergraph.volume_add_volume_compl H X
    rw [hnorm_av₀, huX_sq, ha_eq, div_pow, Real.sq_sqrt hvol_pos.le] at hpyth
    have hcalc : ‖pX‖ ^ 2 = (volume H X : ℝ) - (volume H X : ℝ) ^ 2 / (volume H Finset.univ : ℝ) :=
      by linarith
    rw [hcalc]
    field_simp [hvol_pos.ne']
    rw [← hvol_sum]; ring
  have hnorm_pY_sq :
      ‖pY‖ ^ 2 = (volume H Y : ℝ) * (volume H Yᶜ : ℝ) / (volume H Finset.univ : ℝ) := by
    have hpyth : ‖uY‖ ^ 2 = ‖pY‖ ^ 2 + ‖b • v₀‖ ^ 2 := by
      have huY_eq : uY = pY + b • v₀ := (sub_add_cancel uY (b • v₀)).symm
      rw [huY_eq, norm_add_sq_real, real_inner_smul_right, hpY_orth, mul_zero, mul_zero, add_zero]
    have hnorm_bv₀ : ‖b • v₀‖ ^ 2 = b ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs]
    have huY_sq : ‖uY‖ ^ 2 = (volume H Y : ℝ) := norm_sq_toLp_sqrtDeg_indicator_eq_volume H Y
    have hvol_sum : (volume H Y : ℝ) + (volume H Yᶜ : ℝ) = (volume H Finset.univ : ℝ) := by
      exact_mod_cast Papers.arxiv_2303_13145.Hypergraph.volume_add_volume_compl H Y
    rw [hnorm_bv₀, huY_sq, hb_eq, div_pow, Real.sq_sqrt hvol_pos.le] at hpyth
    have hcalc : ‖pY‖ ^ 2 = (volume H Y : ℝ) - (volume H Y : ℝ) ^ 2 / (volume H Finset.univ : ℝ) :=
      by linarith
    rw [hcalc]
    field_simp [hvol_pos.ne']
    rw [← hvol_sum]; ring
  have hnorm_prod :
      ‖pX‖ * ‖pY‖ =
        Real.sqrt ((volume H X : ℝ) * (volume H Xᶜ : ℝ) *
          (volume H Y : ℝ) * (volume H Yᶜ : ℝ)) / (volume H Finset.univ : ℝ) := by
    have hpX_eq : ‖pX‖ = Real.sqrt ((volume H X : ℝ) * (volume H Xᶜ : ℝ) /
        (volume H Finset.univ : ℝ)) := by
      rw [← hnorm_pX_sq, Real.sqrt_sq (norm_nonneg _)]
    have hpY_eq : ‖pY‖ = Real.sqrt ((volume H Y : ℝ) * (volume H Yᶜ : ℝ) /
        (volume H Finset.univ : ℝ)) := by
      rw [← hnorm_pY_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hpX_eq, hpY_eq, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      div_mul_div_comm, ← Real.sqrt_mul (by positivity), ← sq, Real.sq_sqrt hvol_pos.le]
    ring_nf
  have hsub : (cutMul H X Y : ℝ) / ((k : ℝ) - 1) -
      (volume H X : ℝ) * (volume H Y : ℝ) / (volume H Finset.univ : ℝ) =
      ⟪pX, pY - (normLapMatrix H).toEuclideanLin pY⟫_ℝ := by
    linarith [hinner_diff, hinner_cut, hab_eq]
  rw [hsub]
  calc |⟪pX, pY - (normLapMatrix H).toEuclideanLin pY⟫_ℝ|
      ≤ normLapSpectralGap H * (‖pX‖ * ‖pY‖) :=
        inner_orth_sub_normLap_le hge hcard hv₀_norm hv₀_eig hpX_orth
    _ = normLapSpectralGap H *
          Real.sqrt ((volume H X : ℝ) * (volume H Xᶜ : ℝ) *
            (volume H Y : ℝ) * (volume H Yᶜ : ℝ)) /
          (volume H Finset.univ : ℝ) := by rw [hnorm_prod, mul_div_assoc]

omit [DecidableEq V] in
private lemma cutMul_self_eq_zero_of_isIndepSet {H : Hypergraph V} {X : Finset V}
    (hX : IsIndepSet H (X : Set V)) : cutMul H X X = 0 := by
  classical
  rw [cutMul_eq_sum_coDegree H]
  refine Finset.sum_eq_zero fun u huX ↦ Finset.sum_eq_zero fun v hvX ↦ ?_
  by_cases hvu : v = u
  · simp [hvu]
  · rw [ite_eq_right hvu, coDegree_def, Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      (isIndepSet_iff.mp hX).2 huX hvX (Ne.symm hvu)
        ⟨e, (mem_coEdges_iff.mp he).1, (mem_coEdges_iff.mp he).2⟩, Set.ncard_empty]

/-- Spectral discrepancy upper bound on the independence number: in a `k`-uniform hypergraph
(`2 ≤ k`) on a finite nonempty vertex type with `V(H) = Set.univ` and no isolated vertices,
`α(H) ≤ (k * m * λ) / ((1 + λ) * δ(H))`. -/
theorem IsUniform.indepNum_le_discrepancy_bound [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    (indepNum H : ℝ) ≤
      ((k : ℝ) * (H.size : ℝ) * normLapSpectralGap H) /
        ((1 + normLapSpectralGap H) * (minDegree H : ℝ)) := by
  obtain ⟨X, hX, hXcard⟩ := exists_isIndepSet_card_eq_indepNum H
  have hlam_nn : 0 ≤ normLapSpectralGap H := normLapSpectralGap_nonneg H
  have h1lam_pos : 0 < 1 + normLapSpectralGap H := by linarith
  have hdelta_pos : (0 : ℝ) < (minDegree H : ℝ) :=
    Nat.cast_pos.mpr (NoIsolated.one_le_minDegree hno hV)
  have hvol_pos : (0 : ℝ) < volume H Finset.univ :=
    Nat.cast_pos.mpr (NoIsolated.volume_univ_pos hno hV)
  have hle_vol : (indepNum H : ℝ) * (minDegree H : ℝ) ≤ (volume H X : ℝ) := by
    have hnat : minDegree H * #X ≤ volume H X := minDegree_mul_card_le_volume hV X
    rw [hXcard, mul_comm] at hnat
    exact_mod_cast hnat
  by_cases hX0 : (volume H X : ℝ) = 0
  · have hprod0 : (indepNum H : ℝ) * (minDegree H : ℝ) ≤ 0 := hX0 ▸ hle_vol
    have hind0 : (indepNum H : ℝ) ≤ 0 :=
      nonpos_of_mul_nonpos_left hprod0 hdelta_pos
    exact hind0.trans (by positivity)
  · have hX_pos : (0 : ℝ) < volume H X :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hX0)
    have hdisc := IsUniform.discrepancy_inequality hu hk hno hV X X
    rw [cutMul_self_eq_zero_of_isIndepSet hX, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)] at hdisc
    have hsqrt_eq :
        Real.sqrt ((volume H X : ℝ) * (volume H Xᶜ : ℝ) *
          (volume H X : ℝ) * (volume H Xᶜ : ℝ)) =
          (volume H X : ℝ) * (volume H Xᶜ : ℝ) := by
      rw [show (volume H X : ℝ) * (volume H Xᶜ : ℝ) * (volume H X : ℝ) * (volume H Xᶜ : ℝ) =
          ((volume H X : ℝ) * (volume H Xᶜ : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq] at hdisc
    have hmul_univ :
        (volume H X : ℝ) * (volume H X : ℝ) ≤
          normLapSpectralGap H * ((volume H X : ℝ) * (volume H Xᶜ : ℝ)) := by
      have hclear := mul_le_mul_of_nonneg_right hdisc hvol_pos.le
      rw [div_mul_cancel₀ _ hvol_pos.ne', div_mul_cancel₀ _ hvol_pos.ne'] at hclear
      linarith [show (volume H X : ℝ) * (volume H X : ℝ) =
          (volume H X : ℝ) * (volume H X : ℝ) from rfl]
    have hvol_le : (volume H X : ℝ) ≤ normLapSpectralGap H * (volume H Xᶜ : ℝ) :=
      le_of_mul_le_mul_left (by linarith [hmul_univ] :
        (volume H X : ℝ) * (volume H X : ℝ) ≤
          (volume H X : ℝ) * (normLapSpectralGap H * (volume H Xᶜ : ℝ))) hX_pos
    have hkm : (volume H X : ℝ) + (volume H Xᶜ : ℝ) = (k : ℝ) * (H.size : ℝ) := by
      exact_mod_cast IsUniform.volume_add_volume_compl hu X
    have hvol_km : (1 + normLapSpectralGap H) * (volume H X : ℝ) ≤
        (k : ℝ) * (H.size : ℝ) * normLapSpectralGap H := by
      nlinarith [hvol_le, hkm]
    rw [le_div_iff₀ (mul_pos h1lam_pos hdelta_pos)]
    calc (indepNum H : ℝ) * ((1 + normLapSpectralGap H) * (minDegree H : ℝ))
        = (1 + normLapSpectralGap H) * ((indepNum H : ℝ) * (minDegree H : ℝ)) := by ring
      _ ≤ (1 + normLapSpectralGap H) * (volume H X : ℝ) :=
          mul_le_mul_of_nonneg_left hle_vol h1lam_pos.le
      _ ≤ (k : ℝ) * (H.size : ℝ) * normLapSpectralGap H := hvol_km

end DiscrepancyTheorems

/-! ### 3. Exact Spectral Gap, Independence Number, and Tightness on `K_{k+1}^k` -/

section TightnessWitness

/-- The hypergraph `completeMinusOneFin k` has exactly `k + 1` hyperedges. -/
theorem completeMinusOneFin_size {k : ℕ} (hk : 1 ≤ k) :
    (completeMinusOneFin k).size = k + 1 := by
  have hsum := IsUniform.volume_univ (completeMinusOneFin_isUniform k)
  rw [volume_def, Finset.sum_congr rfl fun u _ ↦ completeMinusOneFin_degree k u,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
  exact Nat.eq_of_mul_eq_mul_left hk hsum.symm

/-- Every vertex of `completeMinusOneFin k` has degree `k`, so its minimum degree is `k`. -/
theorem completeMinusOneFin_minDegree (k : ℕ) :
    minDegree (completeMinusOneFin k) = k := by
  rw [minDegree_def]
  have himg : (completeMinusOneFin k).degree '' V(completeMinusOneFin k) = {k} := by
    ext d
    simp only [Set.mem_image, completeMinusOneFin_vertexSet, Set.mem_univ, true_and,
      completeMinusOneFin_degree, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hd⟩ ↦ hd.symm, fun hd ↦ ⟨0, hd.symm⟩⟩
  rw [himg]; exact csInf_singleton k

/-- Every nontrivial normalized Laplacian eigenvalue `λ_i(K_{k+1}^k)` (`1 ≤ i ≤ k`) equals
`(k + 1) / k`. -/
theorem completeMinusOneFin_normLapEig₁_of_mem_Icc {k : ℕ} (hk : 2 ≤ k)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    normLapEig₁ (completeMinusOneFin k) i = ((k : ℝ) + 1) / (k : ℝ) := by
  have hno := completeMinusOneFin_noIsolated (by omega : 1 ≤ k)
  have hge := IsUniform.hasCardGeTwoEdges (completeMinusOneFin_isUniform k) hk
  have hV := completeMinusOneFin_vertexSet k
  have hsum := NoIsolated.sum_normLapEig₁_eq_card hno hV
  rw [Fintype.card_fin] at hsum
  have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hsum
  have hlast : normLapEig₁ (completeMinusOneFin k) (k + 1) = 0 := by
    simpa only [Fintype.card_fin] using HasCardGeTwoEdges.normLapEig₁_last_eq_zero hge
  rw [hlast, zero_add] at hsum
  have hk_eig : normLapEig₁ (completeMinusOneFin k) k = ((k : ℝ) + 1) / (k : ℝ) :=
    completeMinusOneFin_normLapEig₁ hk
  have hge_eig : ∀ j ∈ Finset.Icc 1 k,
      ((k : ℝ) + 1) / (k : ℝ) ≤ normLapEig₁ (completeMinusOneFin k) j := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    rw [← hk_eig]
    exact normLapEig₁_antitone_on (completeMinusOneFin k) hj'.1 hj'.2
      (by rw [Fintype.card_fin]; omega)
  have hsum_const : ∑ _j ∈ Finset.Icc 1 k, (((k : ℝ) + 1) / (k : ℝ)) = (k : ℝ) + 1 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show k + 1 - 1 = k by omega,
      mul_div_cancel₀ _ hk_ne]
  have hsum_eq : ∑ j ∈ Finset.Icc 1 k, normLapEig₁ (completeMinusOneFin k) j =
      ∑ _j ∈ Finset.Icc 1 k, (((k : ℝ) + 1) / (k : ℝ)) := by
    rw [hsum_const]; exact_mod_cast hsum
  exact ((Finset.sum_eq_sum_iff_of_le hge_eig).mp hsum_eq.symm i hi).symm

/-- For `2 ≤ k`, the normalized Laplacian spectral gap of `completeMinusOneFin k` is `1 / k`. -/
theorem completeMinusOneFin_normLapSpectralGap {k : ℕ} (hk : 2 ≤ k) :
    normLapSpectralGap (completeMinusOneFin k) = 1 / (k : ℝ) := by
  have hcard : 2 ≤ Fintype.card (Fin (k + 1)) := by rw [Fintype.card_fin]; omega
  rw [normLapSpectralGap_eq_sup' (completeMinusOneFin k) hcard]
  have hIcc : Finset.Icc 1 (Fintype.card (Fin (k + 1)) - 1) = Finset.Icc 1 k := by
    rw [Fintype.card_fin, Nat.add_sub_cancel]
  have hval : ∀ i ∈ Finset.Icc 1 (Fintype.card (Fin (k + 1)) - 1),
      |1 - normLapEig₁ (completeMinusOneFin k) i| = 1 / (k : ℝ) := fun i hi ↦ by
    rw [hIcc] at hi
    rw [completeMinusOneFin_normLapEig₁_of_mem_Icc hk hi]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (1 : ℝ) - ((k : ℝ) + 1) / (k : ℝ) = -(1 / (k : ℝ)) by
      field_simp [hk_pos.ne']; ring, abs_neg, abs_of_pos (one_div_pos.mpr hk_pos)]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ (hval i hi).le) ?_
  have h1 : 1 ∈ Finset.Icc 1 (Fintype.card (Fin (k + 1)) - 1) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  exact (hval 1 h1).symm.trans_le
    (Finset.le_sup' (fun i ↦ |1 - normLapEig₁ (completeMinusOneFin k) i|) h1)

/-- For `2 ≤ k`, the independence number of `completeMinusOneFin k` is `1`. -/
theorem completeMinusOneFin_indepNum {k : ℕ} (hk : 2 ≤ k) :
    indepNum (completeMinusOneFin k) = 1 := by
  have hadj : ∀ u v : Fin (k + 1), u ≠ v → (completeMinusOneFin k).Adj u v := fun u v huv ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega : 0 < #((Finset.univ.erase u).erase v))
    refine ⟨(Finset.univ.erase w : Set (Fin (k + 1))),
      (mem_completeMinusOneFin_edgeSet_iff k _).mpr ⟨w, rfl⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun hwu ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 hwu.symm
    · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun hwv ↦ (Finset.mem_erase.mp hw).1 hwv.symm
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX, hXcard⟩ := exists_isIndepSet_card_eq_indepNum (completeMinusOneFin k)
    rw [← hXcard]
    exact Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra huv
      exact (isIndepSet_iff.mp hX).2 hu hv huv (hadj u v huv)
  · have hsing : IsIndepSet (completeMinusOneFin k) (({0} : Finset (Fin (k + 1))) : Set _) :=
      ⟨Set.subset_univ _, fun u hu v hv huv ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
        exact (huv (hu.trans hv.symm)).elim⟩
    simpa only [Finset.card_singleton] using IsIndepSet.card_le_indepNum hsing

/-- Joint hypothesis satisfaction and exact equality in both the discrepancy inequality and the
spectral independence bound on `K_4^3` (`completeMinusOneFin 3`). -/
theorem discrepancy_and_indepNum_tight_on_completeMinusOneFin_three :
    (completeMinusOneFin 3).IsUniform 3 ∧
      NoIsolated (completeMinusOneFin 3) ∧
      V(completeMinusOneFin 3) = Set.univ ∧
      normLapSpectralGap (completeMinusOneFin 3) = 1 / 3 ∧
      indepNum (completeMinusOneFin 3) = 1 ∧
      (indepNum (completeMinusOneFin 3) : ℝ) =
        ((3 : ℝ) * ((completeMinusOneFin 3).size : ℝ) *
            normLapSpectralGap (completeMinusOneFin 3)) /
          ((1 + normLapSpectralGap (completeMinusOneFin 3)) *
            (minDegree (completeMinusOneFin 3) : ℝ)) ∧
      let X : Finset (Fin 4) := {0, 1}
      let Y : Finset (Fin 4) := {2, 3}
      |(cutMul (completeMinusOneFin 3) X Y : ℝ) / ((3 : ℝ) - 1) -
          (volume (completeMinusOneFin 3) X : ℝ) * (volume (completeMinusOneFin 3) Y : ℝ) /
            (volume (completeMinusOneFin 3) Finset.univ : ℝ)| =
        normLapSpectralGap (completeMinusOneFin 3) *
          Real.sqrt ((volume (completeMinusOneFin 3) X : ℝ) *
            (volume (completeMinusOneFin 3) Xᶜ : ℝ) *
            (volume (completeMinusOneFin 3) Y : ℝ) *
            (volume (completeMinusOneFin 3) Yᶜ : ℝ)) /
          (volume (completeMinusOneFin 3) Finset.univ : ℝ) := by
  have hu : (completeMinusOneFin 3).IsUniform 3 := completeMinusOneFin_isUniform 3
  have hno : NoIsolated (completeMinusOneFin 3) := completeMinusOneFin_noIsolated (by omega)
  have hV : V(completeMinusOneFin 3) = Set.univ := completeMinusOneFin_vertexSet 3
  have hgap : normLapSpectralGap (completeMinusOneFin 3) = 1 / 3 :=
    completeMinusOneFin_normLapSpectralGap (by omega)
  have hind : indepNum (completeMinusOneFin 3) = 1 := completeMinusOneFin_indepNum (by omega)
  have hsz : (completeMinusOneFin 3).size = 4 := completeMinusOneFin_size (by omega)
  have hmin : minDegree (completeMinusOneFin 3) = 3 := completeMinusOneFin_minDegree 3
  refine ⟨hu, hno, hV, hgap, hind, ?_, ?_⟩
  · rw [hind, hsz, hgap, hmin]; norm_num
  · intro X Y
    have hvol : ∀ S : Finset (Fin 4), volume (completeMinusOneFin 3) S = #S * 3 := fun S ↦ by
      rw [volume_def, Finset.sum_congr rfl fun u _ ↦ completeMinusOneFin_degree 3 u,
        Finset.sum_const, smul_eq_mul]
    have hcut : cutMul (completeMinusOneFin 3) X Y = 8 := by
      rw [cutMul_eq_sum_coDegree (completeMinusOneFin 3)]
      have hne : ∀ u ∈ X, ∀ v ∈ Y, v ≠ u := fun u huX v hvY hvu ↦ by
        simp only [X, Y, Finset.mem_insert, Finset.mem_singleton] at huX hvY
        subst hvu
        rcases huX with rfl | rfl <;> rcases hvY with h | h <;> exact absurd h (by decide)
      have hterm : ∑ u ∈ X, ∑ v ∈ Y,
          (if v = u then 0 else coDegree (completeMinusOneFin 3) u v) =
          ∑ u ∈ X, ∑ v ∈ Y, 2 :=
        Finset.sum_congr rfl fun u huX ↦ Finset.sum_congr rfl fun v hvY ↦ by
          rw [ite_eq_right (hne u huX v hvY), completeMinusOneFin_coDegree 3 (hne u huX v hvY).symm]
      rw [hterm, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hXc : #X = 2 := by decide
      have hYc : #Y = 2 := by decide
      rw [hXc, hYc]
    have hXc : #X = 2 := by decide
    have hYc : #Y = 2 := by decide
    have hXcc : #Xᶜ = 2 := by rw [Finset.card_compl, Fintype.card_fin, hXc]
    have hYcc : #Yᶜ = 2 := by rw [Finset.card_compl, Fintype.card_fin, hYc]
    rw [hcut, hvol X, hvol Y, hvol Xᶜ, hvol Yᶜ, hvol Finset.univ, hXc, hYc, hXcc, hYcc,
      Finset.card_univ, Fintype.card_fin, hgap]
    norm_num
    rw [show (1296 : ℝ) = 36 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

end TightnessWitness

end Hypergraph

end Papers.arxiv_2303_13145
