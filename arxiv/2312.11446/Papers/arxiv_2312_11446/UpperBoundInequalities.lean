module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Papers.arxiv_2312_11446.ClosedSets

import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-!
# Majorization Inequalities and Vertex-Contribution Bounds for TCMs

This module formalizes the convex/majorization preliminaries and the vertex-contribution bound
from Section 4.3 (`\subsection{Proofs of Theorem \ref{thm:upperbds} and Theorem
\ref{thm:generalupperbds}}`) of Wallace Peaslee, Attila Sali, and Jun Yan, *An intermediate case
of exponential multivalued forbidden matrix configuration* (`arXiv:2312.11446v1`), generalized to
arbitrary exponential bases `1 ≤ α`, under standard Lean axioms.

## Main declarations

- `karamata_weak_counterexample`, `karamata_of_sum_eq`, `karamata_of_monotoneOn`: counterexample to
  unqualified weak-submajorization Karamata and the two sharp repaired forms (equal total sums vs.
  nondecreasing convex functions).
- `weighted_sum_le_of_partial_sums_le`, `weighted_sum_le_of_weaklySubmajorizedBy`: Abel-summation
  comparison for nonnegative antitone weights against dominated prefix sums.
- `existsUnique_greedyCutoff`, `greedyFill`, `greedyFill_def`, `sum_greedyFill`,
  `sum_sq_sub_le_greedyFill`: greedy prefix-filling vector maximizing `∑ j, (a j - x j) ^ 2` under
  box and total-sum constraints.
- `TCM.sum_pow_edgeMult_compl_le`, `TCM.sum_two_pow_edgeMult_compl_le`: upper bound on the
  exponential edge-multiplicity contribution from vertices outside a maximal closed set `A_i` to a
  fixed vertex `v ∈ A_i` for all `1 ≤ α` (and `α = 2`).

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`), Section 4.3:

- Lemma 4.8 (`\label{karamata}`, `mainr_3.tex:736`): `karamata_weak_counterexample`,
  `karamata_of_sum_eq`, `karamata_of_monotoneOn`.
- Lemma 4.9 (`\label{lem:majorise}`, `mainr_3.tex:743`): `weighted_sum_le_of_partial_sums_le`,
  `weighted_sum_le_of_weaklySubmajorizedBy`.
- Lemma 4.10 (`\label{minimisexiai}`, `mainr_3.tex:762`): `existsUnique_greedyCutoff`, `greedyFill`,
  `sum_sq_sub_le_greedyFill`.
- Lemma 4.11 (`\label{vertexcontribution}`, `mainr_3.tex:773`): `TCM.sum_pow_edgeMult_compl_le`,
  `TCM.sum_two_pow_edgeMult_compl_le`.

## Formalization Notes

- Lemma 4.8 (`\label{karamata}`, `arXiv:2312.11446v1`, p. 15, `mainr_3.tex:736`) states Karamata's
  inequality under weak prefix-sum dominance `∑_{i=1}^k λ_i ≤ ∑_{i=1}^k μ_i` (`1 ≤ k ≤ n`) for an
  arbitrary convex function `f` without assuming either `∑_{i=1}^n λ_i = ∑_{i=1}^n μ_i`
  (majorization) or that `f` is nondecreasing on `I` (weak submajorization). For `n = 1`, `I = ℝ`,
  `f(x) = -x`, `λ_1 = 0`, and `μ_1 = 1`, all printed hypotheses hold while
  `f(λ_1) = 0 > -1 = f(μ_1)` (`karamata_weak_counterexample`). Every downstream use in the paper
  satisfies one of the two standard conditions: Lemma 4.10 has equal total sums
  (`karamata_of_sum_eq`), Lemma 4.11 applies the nondecreasing convex function `x ↦ 2^x`
  (`karamata_of_monotoneOn`), and Lemma 4.9 holds directly by Abel summation
  (`weighted_sum_le_of_partial_sums_le`).
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

/-! ### Karamata's inequality repairs and weak-submajorization counterexample -/

section KaramataAndAbel

/-- Concrete `Fin 1` counterexample showing that convex-sum comparison under weak prefix-sum
dominance fails without either equal total sums or monotonicity of `f`: for `f x = -x` on
`Set.univ`, `lam = ![0]`, and `mu = ![1]`, all printed hypotheses hold while
`∑ i, f (mu i) = -1 < 0 = ∑ i, f (lam i)`. -/
theorem karamata_weak_counterexample :
    let f : ℝ → ℝ := fun x ↦ -x
    let lam : Fin 1 → ℝ := ![0]
    let mu : Fin 1 → ℝ := ![1]
    ConvexOn ℝ Set.univ f ∧
      (∀ i, lam i ∈ (Set.univ : Set ℝ)) ∧ (∀ i, mu i ∈ (Set.univ : Set ℝ)) ∧
      Antitone lam ∧ Antitone mu ∧
      (∀ k : Fin 1, ∑ i ∈ Finset.Iic k, lam i ≤ ∑ i ∈ Finset.Iic k, mu i) ∧
      ∑ i, f (lam i) = 0 ∧ ∑ i, f (mu i) = -1 ∧ ∑ i, f (mu i) < ∑ i, f (lam i) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩,
    fun _ ↦ trivial, fun _ ↦ trivial,
    fun i j _ ↦ by fin_cases i; fin_cases j; simp,
    fun i j _ ↦ by fin_cases i; fin_cases j; simp,
    fun k ↦ by fin_cases k; simp,
    by simp, by simp, by simp⟩

/-- Repaired Karamata inequality under equal total sums: if `f` is convex on `I`, `lam` and `mu`
are antitone tuples with coordinates of `mu` in `I`, every prefix sum of `lam` is at most the
corresponding prefix sum of `mu`, and `∑ i, lam i = ∑ i, mu i`, then
`∑ i, f (lam i) ≤ ∑ i, f (mu i)`. -/
theorem karamata_of_sum_eq {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {lam mu : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hmuI : ∀ i, mu i ∈ I)
    (hlam : Antitone lam) (hmu : Antitone mu)
    (hpart : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, lam i ≤ ∑ i ∈ Finset.Iic k, mu i)
    (hsum : ∑ i, lam i = ∑ i, mu i) :
    ∑ i, f (lam i) ≤ ∑ i, f (mu i) := by
  have hweak : TauCeti.WeaklySubmajorizedBy lam mu := by
    rw [TauCeti.weaklySubmajorizedBy_iff_forall_fin,
      TauCeti.decSort_eq_self_of_antitone hlam, TauCeti.decSort_eq_self_of_antitone hmu]
    exact hpart
  have hmaj : TauCeti.MajorizedBy lam mu :=
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hweak, hsum⟩
  exact hmaj.sum_comp_le_of_convexOn hf hmuI

/-- Repaired Karamata inequality for nondecreasing convex functions: if `f` is convex and
monotone on `I`, `lam` and `mu` are antitone tuples in `I`, and every prefix sum of `lam` is at
most the corresponding prefix sum of `mu`, then `∑ i, f (lam i) ≤ ∑ i, f (mu i)`. -/
theorem karamata_of_monotoneOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {lam mu : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hmono : MonotoneOn f I)
    (hlamI : ∀ i, lam i ∈ I) (hmuI : ∀ i, mu i ∈ I)
    (hlam : Antitone lam) (hmu : Antitone mu)
    (hpart : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, lam i ≤ ∑ i ∈ Finset.Iic k, mu i) :
    ∑ i, f (lam i) ≤ ∑ i, f (mu i) := by
  have hweak : TauCeti.WeaklySubmajorizedBy lam mu := by
    rw [TauCeti.weaklySubmajorizedBy_iff_forall_fin,
      TauCeti.decSort_eq_self_of_antitone hlam, TauCeti.decSort_eq_self_of_antitone hmu]
    exact hpart
  exact (hweak.comp_convexOn_mono hf hmono hlamI hmuI).sum_le

/-- Exact Abel summation identity on `Fin n`: setting `a_n = 0`,
`∑ i, v i * a i = ∑ k, (a k - a_{k+1}) * ∑_{i ≤ k} v i`. -/
private lemma sum_mul_eq_sum_diff_mul_Iic {n : ℕ} (a v : Fin n → ℝ) :
    ∑ i : Fin n, v i * a i =
      ∑ k : Fin n,
        (a k - if hk : k.1 + 1 < n then a ⟨k.1 + 1, hk⟩ else 0) *
          ∑ i ∈ Finset.Iic k, v i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit_lhs : ∑ i : Fin (m + 1), v i * a i =
        (∑ i : Fin m, v i.castSucc * (a i.castSucc - a (Fin.last m))) +
          a (Fin.last m) * ∑ i : Fin (m + 1), v i := by
      rw [Fin.sum_univ_castSucc (f := fun i ↦ v i * a i),
        Fin.sum_univ_castSucc (f := v), mul_add]
      have hsum : ∑ i : Fin m, v i.castSucc * a i.castSucc =
          (∑ i : Fin m, v i.castSucc * (a i.castSucc - a (Fin.last m))) +
            a (Fin.last m) * ∑ i : Fin m, v i.castSucc := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; ring
    rw [hsplit_lhs, ih (fun i ↦ a i.castSucc - a (Fin.last m)) (fun i ↦ v i.castSucc)]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (k.castSucc : Fin (m + 1)).1 + 1 < m + 1 := Nat.add_lt_add_right k.isLt 1
      have hIic : ∑ i ∈ Finset.Iic k, v i.castSucc =
          ∑ i ∈ Finset.Iic k.castSucc, v i := by
        refine Finset.sum_bij (fun i _ ↦ i.castSucc)
          (fun i hi ↦ Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hi)))
          (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
          (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        have hle : j.1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Iic.mp hj)
        exact ⟨⟨j.1, lt_of_le_of_lt hle k.isLt⟩,
          Finset.mem_Iic.mpr (Fin.le_def.mpr hle), Fin.ext rfl⟩
      rw [hIic]
      congr 1
      by_cases hkm : k.1 + 1 < m
      · simp only [hkm, hk1, ↓reduceDIte]
        have heq : (⟨k.1 + 1, hkm⟩ : Fin m).castSucc = ⟨(k.castSucc : Fin (m + 1)).1 + 1, hk1⟩ :=
          Fin.ext rfl
        rw [heq]; ring
      · have hkeq : k.1 + 1 = m := by omega
        simp only [hkm, hk1, ↓reduceDIte, sub_zero]
        have heq : (⟨(k.castSucc : Fin (m + 1)).1 + 1, hk1⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext hkeq
        rw [heq]
    · have hIic_last : (Finset.Iic (Fin.last m) : Finset (Fin (m + 1))) = Finset.univ := by
        ext i; simp [Fin.le_last]
      simp [hIic_last]

/-- Weighted prefix-sum comparison via Abel summation: if `a : Fin n → ℝ` is antitone and
nonnegative, and every prefix sum of `lam` is at most the corresponding prefix sum of `mu`, then
`∑ i, lam i * a i ≤ ∑ i, mu i * a i`. -/
theorem weighted_sum_le_of_partial_sums_le {n : ℕ} {a lam mu : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hpart : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, lam i ≤ ∑ i ∈ Finset.Iic k, mu i) :
    ∑ i, lam i * a i ≤ ∑ i, mu i * a i := by
  rw [sum_mul_eq_sum_diff_mul_Iic a lam, sum_mul_eq_sum_diff_mul_Iic a mu]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hpart k) ?_
  split_ifs with hk
  · exact sub_nonneg.mpr (ha (Fin.le_def.mpr (Nat.le_succ k.1)))
  · simpa using ha0 k

/-- Sorted weak-submajorization form of weighted prefix-sum comparison: if `lam` and `mu` are
antitone with `WeaklySubmajorizedBy lam mu`, and `a` is antitone and nonnegative, then
`∑ i, lam i * a i ≤ ∑ i, mu i * a i`. -/
theorem weighted_sum_le_of_weaklySubmajorizedBy {n : ℕ} {a lam mu : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hlam : Antitone lam) (hmu : Antitone mu)
    (hweak : TauCeti.WeaklySubmajorizedBy lam mu) :
    ∑ i, lam i * a i ≤ ∑ i, mu i * a i := by
  refine weighted_sum_le_of_partial_sums_le ha ha0 fun k ↦ ?_
  have h := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp hweak k
  rwa [TauCeti.decSort_eq_self_of_antitone hlam, TauCeti.decSort_eq_self_of_antitone hmu] at h

end KaramataAndAbel

/-! ### Greedy prefix filling and quadratic maximization -/

section GreedyQuadratic

/-- Unique cutoff index `q : Fin k` satisfying `∑_{i < q} a_i ≤ n' < ∑_{i ≤ q} a_i` whenever
`a` is nonnegative and `0 ≤ n' < ∑_j a_j`. -/
theorem existsUnique_greedyCutoff {k : ℕ} {a : Fin k → ℝ} {n' : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hn'0 : 0 ≤ n') (hn' : n' < ∑ j, a j) :
    ∃! q : Fin k, (∑ i ∈ Finset.Iio q, a i ≤ n') ∧ n' < ∑ i ∈ Finset.Iic q, a i := by
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq; simp at hn'; linarith
  let S : Finset (Fin k) := Finset.univ.filter fun q ↦ n' < ∑ i ∈ Finset.Iic q, a i
  have hlast_mem : (⟨k - 1, by omega⟩ : Fin k) ∈ S := by
    have hIic : (Finset.Iic (⟨k - 1, by omega⟩ : Fin k)) = Finset.univ := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
    simp [S, hIic, hn']
  let q₀ : Fin k := S.min' ⟨_, hlast_mem⟩
  have hq₀_hi : n' < ∑ i ∈ Finset.Iic q₀, a i := (Finset.mem_filter.mp (S.min'_mem _)).2
  have hq₀_lo : ∑ i ∈ Finset.Iio q₀, a i ≤ n' := by
    rcases Nat.eq_zero_or_pos q₀.1 with h0 | hpos
    · have hIio : (Finset.Iio q₀ : Finset (Fin k)) = ∅ := by
        ext j; simp [Fin.lt_def, h0]
      rw [hIio, Finset.sum_empty]; exact hn'0
    · let prev : Fin k := ⟨q₀.1 - 1, by omega⟩
      have hlt : prev < q₀ := Fin.lt_def.mpr (by dsimp [prev]; omega)
      have hnotS : prev ∉ S := fun hm ↦ not_le.mpr hlt (S.min'_le prev hm)
      have hle : ∑ i ∈ Finset.Iic prev, a i ≤ n' := by
        simpa [S] using hnotS
      have hIio : (Finset.Iio q₀ : Finset (Fin k)) = Finset.Iic prev := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, prev]; omega
      rwa [hIio]
  refine ⟨q₀, ⟨hq₀_lo, hq₀_hi⟩, fun q ⟨hlo, hhi⟩ ↦ ?_⟩
  rcases lt_trichotomy q q₀ with hlt | rfl | hgt
  · have hsub : Finset.Iic q ⊆ Finset.Iio q₀ := fun i hi ↦
      Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hi) hlt)
    have hsum_le : ∑ i ∈ Finset.Iic q, a i ≤ ∑ i ∈ Finset.Iio q₀, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ha i
    linarith
  · rfl
  · have hsub : Finset.Iic q₀ ⊆ Finset.Iio q := fun i hi ↦
      Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hi) hgt)
    have hsum_le : ∑ i ∈ Finset.Iic q₀, a i ≤ ∑ i ∈ Finset.Iio q, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ha i
    linarith

/-- Greedy prefix-filling tuple on `Fin k`: fills coordinates `j < q` to capacity `a j`, puts the
remaining mass `n' - ∑_{i < q} a i` at coordinate `q`, and sets `j > q` to `0`. -/
def greedyFill {k : ℕ} (a : Fin k → ℝ) (n' : ℝ) (q : Fin k) (j : Fin k) : ℝ :=
  if j < q then a j else if j = q then n' - ∑ i ∈ Finset.Iio q, a i else 0

theorem greedyFill_def {k : ℕ} (a : Fin k → ℝ) (n' : ℝ) (q j : Fin k) :
    greedyFill a n' q j =
      if j < q then a j else if j = q then n' - ∑ i ∈ Finset.Iio q, a i else 0 := by rfl

/-- The coordinates of `greedyFill a n' q` sum to `n'`. -/
theorem sum_greedyFill {k : ℕ} (a : Fin k → ℝ) (n' : ℝ) (q : Fin k) :
    ∑ j : Fin k, greedyFill a n' q j = n' := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      Finset.Iio q ∪ insert q (Finset.Ioi q) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_Ioi, true_iff]
    exact lt_trichotomy j q
  have hdisj1 : Disjoint (Finset.Iio q) (insert q (Finset.Ioi q)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hlt := Finset.mem_Iio.mp hj1
    rcases Finset.mem_insert.mp hj2 with rfl | hj3
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (Finset.mem_Ioi.mp hj3)
  have hq_not : q ∉ Finset.Ioi q := by simp
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_insert hq_not]
  have h1 : ∑ j ∈ Finset.Iio q, greedyFill a n' q j = ∑ j ∈ Finset.Iio q, a j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [greedyFill_def, Finset.mem_Iio.mp hj]
  have h2 : greedyFill a n' q q = n' - ∑ i ∈ Finset.Iio q, a i := by simp [greedyFill_def]
  have h3 : ∑ j ∈ Finset.Ioi q, greedyFill a n' q j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hgt := Finset.mem_Ioi.mp hj
      simp [greedyFill_def, not_lt_of_gt hgt, hgt.ne']
  rw [h1, h2, h3]; ring

private lemma sum_Iic_eq_sum_Iio_add {k : ℕ} (f : Fin k → ℝ) (q : Fin k) :
    ∑ i ∈ Finset.Iic q, f i = (∑ i ∈ Finset.Iio q, f i) + f q := by
  have heq : Finset.Iic q = insert q (Finset.Iio q) := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact ⟨fun h ↦ h.eq_or_lt, fun h ↦ h.elim (·.le) (·.le)⟩
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_Iic_rev_eq_sum_Ici {k : ℕ} (f : Fin k → ℝ) (m : Fin k) :
    ∑ r ∈ Finset.Iic m, f r.rev = ∑ j ∈ Finset.Ici m.rev, f j := by
  refine Finset.sum_bij (fun (r : Fin k) _ ↦ r.rev)
    (fun r hr ↦ Finset.mem_Ici.mpr (Fin.rev_le_rev.mpr (Finset.mem_Iic.mp hr)))
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, Finset.mem_Iic.mpr ?_, Fin.rev_rev j⟩)
    (fun _ _ ↦ rfl)
  have hle := Fin.rev_le_rev.mpr (Finset.mem_Ici.mp hj)
  simpa using hle

/-- Quadratic maximization under box and sum constraints: if `a : Fin k → ℝ` is monotone,
`0 ≤ x j ≤ a j` for all `j`, and `q : Fin k` satisfies
`∑_{i < q} a i ≤ ∑_j x j < ∑_{i ≤ q} a i`, then
`∑ j, (a j - x j) ^ 2 ≤ ∑ j, (a j - greedyFill a (∑ i, x i) q j) ^ 2`. -/
theorem sum_sq_sub_le_greedyFill {k : ℕ} {a x : Fin k → ℝ} {q : Fin k}
    (ha_mono : Monotone a) (hx_nonneg : ∀ j, 0 ≤ x j) (hx_le : ∀ j, x j ≤ a j)
    (hq_lo : ∑ i ∈ Finset.Iio q, a i ≤ ∑ j, x j)
    (hq_hi : ∑ j, x j < ∑ i ∈ Finset.Iic q, a i) :
    ∑ j, (a j - x j) ^ 2 ≤ ∑ j, (a j - greedyFill a (∑ i, x i) q j) ^ 2 := by
  set n' := ∑ i, x i
  set u : Fin k → ℝ := fun j ↦ a j - x j
  set y : Fin k → ℝ := greedyFill a n' q
  set v : Fin k → ℝ := fun j ↦ a j - y j
  have hu_nonneg : ∀ j, 0 ≤ u j := fun j ↦ sub_nonneg.mpr (hx_le j)
  have hv_lt : ∀ j, j < q → v j = 0 := fun j hj ↦ by
    simp [v, y, greedyFill_def, hj]
  have hv_eq : v q = (∑ i ∈ Finset.Iic q, a i) - n' := by
    simp only [v, y, greedyFill_def, lt_irrefl, ↓reduceIte, sum_Iic_eq_sum_Iio_add a q]; ring
  have hv_gt : ∀ j, q < j → v j = a j := fun j hj ↦ by
    simp [v, y, greedyFill_def, not_lt_of_gt hj, hj.ne']
  have hvq_nonneg : 0 ≤ v q := by rw [hv_eq]; linarith
  have hvq_le_aq : v q ≤ a q := by
    rw [hv_eq, sum_Iic_eq_sum_Iio_add a q]; linarith
  have hv_mono : Monotone v := by
    intro i j hij
    rcases lt_trichotomy i q with hiq | rfl | hqi
    · rw [hv_lt i hiq]
      rcases lt_trichotomy j q with hjq | rfl | hqj
      · rw [hv_lt j hjq]
      · exact hvq_nonneg
      · rw [hv_gt j hqj]; exact hvq_nonneg.trans (hvq_le_aq.trans (ha_mono hqj.le))
    · rcases hij.eq_or_lt with rfl | hqj
      · exact le_rfl
      · rw [hv_gt j hqj]; exact hvq_le_aq.trans (ha_mono hqj.le)
    · have hqj : q < j := lt_of_lt_of_le hqi hij
      rw [hv_gt i hqi, hv_gt j hqj]; exact ha_mono hij
  let σ : Equiv.Perm (Fin k) := Tuple.sort u
  let lam : Fin k → ℝ := fun r ↦ u (σ r.rev)
  let mu : Fin k → ℝ := fun r ↦ v r.rev
  have hlam_anti : Antitone lam := (Tuple.monotone_sort u).comp_antitone Fin.rev_anti
  have hmu_anti : Antitone mu := hv_mono.comp_antitone Fin.rev_anti
  have hsum_uv : ∑ j, u j = ∑ j, v j := by
    simp only [u, v, Finset.sum_sub_distrib, y, sum_greedyFill, n']
  have hsum_eq : ∑ r, lam r = ∑ r, mu r := by
    have h1 : ∑ r, lam r = ∑ j, u j := Equiv.sum_comp (Fin.revPerm.trans σ) u
    have h2 : ∑ r, mu r = ∑ j, v j := Equiv.sum_comp Fin.revPerm v
    exact h1.trans (hsum_uv.trans h2.symm)
  have hpart : ∀ m : Fin k, ∑ r ∈ Finset.Iic m, lam r ≤ ∑ r ∈ Finset.Iic m, mu r := by
    intro m
    rw [sum_Iic_rev_eq_sum_Ici (fun j ↦ u (σ j)) m, sum_Iic_rev_eq_sum_Ici v m]
    set k' := m.rev
    by_cases hk' : k' ≤ q
    · have hv_zero_before : ∑ j ∈ Finset.Iio k', v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hv_lt j (lt_of_lt_of_le (Finset.mem_Iio.mp hj) hk')
      have hv_all : ∑ j ∈ Finset.Ici k', v j = ∑ j, v j := by
        have huniv : (Finset.univ : Finset (Fin k)) = Finset.Iio k' ∪ Finset.Ici k' := by
          ext j; simp [lt_or_ge]
        have hdisj : Disjoint (Finset.Iio k') (Finset.Ici k') :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦
            not_le.mpr (Finset.mem_Iio.mp h1) (Finset.mem_Ici.mp h2)
        rw [huniv, Finset.sum_union hdisj, hv_zero_before, zero_add]
      have hu_all : ∑ j ∈ Finset.Ici k', u (σ j) ≤ ∑ j, u (σ j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ hu_nonneg (σ j)
      rw [hv_all, ← hsum_uv, ← Equiv.sum_comp σ u]
      exact hu_all
    · have hqk' : q < k' := not_le.mp hk'
      have hv_tail : ∑ j ∈ Finset.Ici k', v j = ∑ j ∈ Finset.Ici k', a j :=
        Finset.sum_congr rfl fun j hj ↦ hv_gt j (lt_of_lt_of_le hqk' (Finset.mem_Ici.mp hj))
      rw [hv_tail]
      have hu_le_a : ∑ j ∈ Finset.Ici k', u (σ j) ≤ ∑ j ∈ Finset.Ici k', a (σ j) :=
        Finset.sum_le_sum fun j _ ↦ sub_le_self (a (σ j)) (hx_nonneg (σ j))
      refine hu_le_a.trans ?_
      let T : Finset (Fin k) := (Finset.Ici k').map σ.toEmbedding
      have hmap : ∑ j ∈ Finset.Ici k', a (σ j) = ∑ j ∈ T, a j :=
        (Finset.sum_map (Finset.Ici k') σ.toEmbedding a).symm
      have hTcard : T.card = m.1 + 1 := by
        rw [Finset.card_map]
        have hbij : (Finset.Ici k').card = (Finset.Iic m).card := by
          refine Finset.card_bij (fun (j : Fin k) _ ↦ j.rev)
            (fun j hj ↦ Finset.mem_Iic.mpr ?_)
            (fun _ _ _ _ h ↦ Fin.rev_injective h)
            (fun r hr ↦ ⟨r.rev, Finset.mem_Ici.mpr (Fin.rev_le_rev.mpr (Finset.mem_Iic.mp hr)),
              Fin.rev_rev r⟩)
          have hle := Fin.rev_le_rev.mpr (Finset.mem_Ici.mp hj)
          simpa [k'] using hle
        have hIic_card : (Finset.Iic m).card = m.1 + 1 := by
          have hc : (Finset.Iic m).card = (Finset.range (m.1 + 1)).card :=
            Finset.card_bij (fun r _ ↦ r.1)
              (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp
                (Finset.mem_Iic.mp hr))))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun idx hidx ↦ ⟨⟨idx, lt_of_lt_of_le (Finset.mem_range.mp hidx) m.isLt⟩,
                Finset.mem_Iic.mpr (Fin.le_def.mpr
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))), rfl⟩)
          rw [hc, Finset.card_range]
        rw [hbij, hIic_card]
      have hdec : TauCeti.decSort a = a ∘ Fin.rev := by
        rw [TauCeti.decSort_def, TauCeti.incSort_eq_self_of_monotone ha_mono]
      have hps : TauCeti.prefixSum (m.1 + 1) (TauCeti.decSort a) = ∑ j ∈ Finset.Ici k', a j := by
        rw [TauCeti.prefixSum_def, hdec, ← sum_Iic_rev_eq_sum_Ici a m]
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
        omega
      rw [hmap]
      exact (hTcard ▸ TauCeti.sum_le_prefixSum_decSort a T).trans hps.le
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide : Even 2)
  have hkar := karamata_of_sum_eq hconv (fun _ ↦ trivial) hlam_anti hmu_anti hpart hsum_eq
  have hL : ∑ r, (lam r) ^ 2 = ∑ j, (u j) ^ 2 :=
    Equiv.sum_comp (Fin.revPerm.trans σ) (fun t ↦ (u t) ^ 2)
  have hR : ∑ r, (mu r) ^ 2 = ∑ j, (v j) ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun t ↦ (v t) ^ 2)
  exact hL.symm.trans_le (hkar.trans_eq hR)

end GreedyQuadratic

/-! ### Vertex contribution across maximal closed sets -/

namespace TCM

section VertexContribution

variable {V : Type*}

private lemma card_triple_vc [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

private lemma choice_eq_of_eq_vc (G : TCM V) {T₁ T₂ : Finset V}
    (h₁ : T₁.card = 3) (h₂ : T₂.card = 3) (heq : T₁ = T₂) :
    G.choice T₁ h₁ = G.choice T₂ h₂ := by
  subst heq; rfl

/-- Off-diagonal symmetric bilinear sum identity on `Fin k`:
`2 * ∑ r, ∑ r' ∈ Ioi r, x r * x r' = (∑ r, x r) ^ 2 - ∑ r, (x r) ^ 2`. -/
private lemma two_mul_sum_Ioi_mul {k : ℕ} (x : Fin k → ℝ) :
    2 * (∑ r : Fin k, ∑ r' ∈ Finset.Ioi r, x r * x r') =
      (∑ r : Fin k, x r) ^ 2 - ∑ r : Fin k, (x r) ^ 2 := by
  have hsq : (∑ r : Fin k, x r) ^ 2 = ∑ r : Fin k, ∑ r' : Fin k, x r * x r' := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  have hsplit_inner : ∀ r : Fin k, ∑ r' : Fin k, x r * x r' =
      (∑ r' ∈ Finset.Iio r, x r * x r') + (x r) ^ 2 + ∑ r' ∈ Finset.Ioi r, x r * x r' := by
    intro r
    have huniv : (Finset.univ : Finset (Fin k)) =
        Finset.Iio r ∪ insert r (Finset.Ioi r) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
        Finset.mem_Ioi, true_iff]; exact lt_trichotomy j r
    have hd : Disjoint (Finset.Iio r) (insert r (Finset.Ioi r)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_insert.mp hj2 with rfl | hj3
      · exact lt_irrefl _ (Finset.mem_Iio.mp hj1)
      · exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj3)
    rw [huniv, Finset.sum_union hd, Finset.sum_insert (by simp), sq, add_assoc]
  have hsymm : (∑ r : Fin k, ∑ r' ∈ Finset.Iio r, x r * x r') =
      ∑ r : Fin k, ∑ r' ∈ Finset.Ioi r, x r * x r' := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ h ↦ by
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hq ⊢
        exact hq, rfl⟩)
      (fun p _ ↦ mul_comm (x p.1) (x p.2))
  rw [hsq]
  have htot : ∑ r : Fin k, ∑ r' : Fin k, x r * x r' =
      (∑ r : Fin k, ∑ r' ∈ Finset.Iio r, x r * x r') + (∑ r : Fin k, (x r) ^ 2) +
        ∑ r : Fin k, ∑ r' ∈ Finset.Ioi r, x r * x r' := by
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
  linarith

/-- Re-indexing `∑ r, ∑ r' ∈ Ioi r, x r * y r'` into `∑ r', y r' * ∑ r ∈ Iio r', x r`. -/
private lemma sum_Ioi_mul_eq_sum_Iio {k : ℕ} (x y : Fin k → ℝ) :
    ∑ r : Fin k, ∑ r' ∈ Finset.Ioi r, x r * y r' =
      ∑ r' : Fin k, y r' * ∑ r ∈ Finset.Iio r', x r := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] at hp ⊢
      exact hp)
    (fun p₁ _ p₂ _ h ↦ by rcases p₁; rcases p₂; cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] at hq ⊢
      exact hq, rfl⟩)
    (fun p _ ↦ mul_comm (x p.1) (y p.2))

/-- Natural-number multiplicity sum bound for a subset `U ⊆ V \ A₀` partitioned across pairwise
disjoint closed sets `B : Fin k₁ → Finset V` disjoint from a closed set `A₀` containing `v`. -/
private lemma sum_edgeMult_subset_add_pairs_le [Fintype V] [DecidableEq V] (G : TCM V)
    {A₀ : Finset V} (hA₀ : G.IsClosedSet (A₀ : Set V)) {v : V} (hv : v ∈ A₀)
    {k₁ : ℕ} (B : Fin k₁ → Finset V)
    (hB_closed : ∀ r, G.IsClosedSet (B r : Set V))
    (hB_disj_A₀ : ∀ r, Disjoint (B r) A₀)
    (hB_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂))
    {U : Finset V} (hU : U ⊆ Finset.univ.biUnion B) :
    (∑ u ∈ U, G.edgeMult u v) +
        (∑ r : Fin k₁, ∑ r' ∈ Finset.Ioi r, (U ∩ B r).card * (U ∩ B r').card) ≤
      ∑ r : Fin k₁, (U ∩ B r).card * (Fintype.card V - (B r).card - A₀.card) := by
  have hU_part : U = Finset.univ.biUnion fun r ↦ U ∩ B r := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    exact ⟨fun hu ↦ by
      obtain ⟨r, _, hur⟩ := Finset.mem_biUnion.mp (hU hu); exact ⟨r, hu, hur⟩,
      fun ⟨_, hu, _⟩ ↦ hu⟩
  have hUr_disj : ((Finset.univ : Finset (Fin k₁)) : Set (Fin k₁)).PairwiseDisjoint
      (fun r ↦ U ∩ B r) :=
    fun r₁ _ r₂ _ hne ↦ Disjoint.mono inf_le_right inf_le_right (hB_disj r₁ r₂ hne)
  let AllW : Fin k₁ → Finset V := fun r ↦ Finset.univ \ (B r ∪ A₀)
  have hAllW_card : ∀ r, (AllW r).card = Fintype.card V - (B r).card - A₀.card := fun r ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint (hB_disj_A₀ r)]
    omega
  let Ch : V → Finset V := fun u ↦ (Finset.univ \ {u, v}).filter fun w ↦
    if h : ({u, v, w} : Finset V).card = 3 then G.choice {u, v, w} h = s(u, v) else False
  have hCh_sub : ∀ r, ∀ u ∈ U ∩ B r, Ch u ⊆ AllW r := by
    intro r u hu w hw
    have huB : u ∈ B r := (Finset.mem_inter.mp hu).2
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hB_disj_A₀ r) (h ▸ huB) hv
    simp only [Ch, AllW, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, not_or, true_and] at hw ⊢
    rcases hw with ⟨⟨hwu₀, hwv₀⟩, hch⟩
    have hwu : w ≠ u := hwu₀
    have hwv : w ≠ v := hwv₀
    have h3 := card_triple_vc huv hwu hwv
    simp only [h3, ↓reduceDIte] at hch
    refine ⟨fun hwB ↦ ?_, fun hwA₀ ↦ ?_⟩
    · have hv_notB : v ∉ (B r : Set V) :=
        Finset.disjoint_right.mp (hB_disj_A₀ r) hv
      have h3' := card_triple_vc hwu.symm huv.symm hwv.symm
      have hc := (hB_closed r).choice_triple huB hwB hv_notB hwu.symm h3'
      have heqT : ({u, v, w} : Finset V) = {u, w, v} := congrArg (insert u) (Finset.pair_comm v w)
      rw [G.choice_eq_of_eq_vc h3 h3' heqT, hc] at hch
      rcases Sym2.eq_iff.mp hch with ⟨_, hvw⟩ | ⟨huv', _⟩
      · exact hwv hvw
      · exact huv huv'
    · have hu_notA₀ : u ∉ (A₀ : Set V) :=
        Finset.disjoint_left.mp (hB_disj_A₀ r) huB
      have h3' := card_triple_vc hwv.symm huv hwu.symm
      have hc := hA₀.choice_triple hv hwA₀ hu_notA₀ hwv.symm h3'
      have heqT : ({u, v, w} : Finset V) = {v, w, u} := by
        rw [Finset.insert_comm u v, Finset.pair_comm u w]
      rw [G.choice_eq_of_eq_vc h3 h3' heqT, hc] at hch
      rcases Sym2.eq_iff.mp hch with ⟨hvu, _⟩ | ⟨_, hwu'⟩
      · exact huv hvu.symm
      · exact hwu hwu'
  have hmult_add : ∀ r, ∀ u ∈ U ∩ B r,
      G.edgeMult u v + (AllW r \ Ch u).card = Fintype.card V - (B r).card - A₀.card := by
    intro r u hu
    have huB : u ∈ B r := (Finset.mem_inter.mp hu).2
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hB_disj_A₀ r) (h ▸ huB) hv
    rw [G.edgeMult_eq_card_third huv, add_comm,
      Finset.card_sdiff_add_card_eq_card (hCh_sub r u hu), hAllW_card]
  have hRHS_split : ∑ r : Fin k₁, (U ∩ B r).card * (Fintype.card V - (B r).card - A₀.card) =
      (∑ u ∈ U, G.edgeMult u v) +
        ∑ r : Fin k₁, ∑ u ∈ U ∩ B r, (AllW r \ Ch u).card := by
    have hsum_u : ∑ u ∈ U, G.edgeMult u v =
        ∑ r : Fin k₁, ∑ u ∈ U ∩ B r, G.edgeMult u v := by
      conv_lhs => rw [hU_part]
      exact Finset.sum_biUnion hUr_disj
    rw [hsum_u, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_const_nat (fun u hu ↦ hmult_add r u hu)]
  rw [hRHS_split]
  refine Nat.add_le_add_left ?_ _
  have hnonCh_ge : ∀ r : Fin k₁, ∀ u ∈ U ∩ B r,
      ∑ r' ∈ Finset.univ.erase r, ((U ∩ B r') \ Ch u).card ≤ (AllW r \ Ch u).card := by
    intro r u _
    have hdisj_other : (Finset.univ.erase r : Set (Fin k₁)).PairwiseDisjoint
        (fun r' ↦ (U ∩ B r') \ Ch u) :=
      fun r₁ _ r₂ _ hne ↦ Disjoint.mono (sdiff_le.trans inf_le_right)
        (sdiff_le.trans inf_le_right) (hB_disj r₁ r₂ hne)
    rw [← Finset.card_biUnion hdisj_other]
    refine Finset.card_le_card fun w hw ↦ ?_
    obtain ⟨r', hr'er, hw_mem⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwUB, hw_notCh⟩ := Finset.mem_sdiff.mp hw_mem
    have hwB' : w ∈ B r' := (Finset.mem_inter.mp hwUB).2
    have hr'ne : r' ≠ r := (Finset.mem_erase.mp hr'er).1
    have hw_notBr : w ∉ B r := Finset.disjoint_left.mp (hB_disj r' r hr'ne) hwB'
    have hw_notA₀ : w ∉ A₀ := Finset.disjoint_left.mp (hB_disj_A₀ r') hwB'
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
      Finset.mem_union.not.mpr (not_or.mpr ⟨hw_notBr, hw_notA₀⟩)⟩, hw_notCh⟩
  have hpair_le : ∀ r : Fin k₁, ∀ r' ∈ Finset.Ioi r,
      (U ∩ B r).card * (U ∩ B r').card ≤
        (∑ u ∈ U ∩ B r, ((U ∩ B r') \ Ch u).card) +
          ∑ u' ∈ U ∩ B r', ((U ∩ B r) \ Ch u').card := by
    intro r r' hr'
    have hne_rr' : r ≠ r' := (Finset.mem_Ioi.mp hr').ne
    have hprod : (U ∩ B r).card * (U ∩ B r').card =
        ∑ u ∈ U ∩ B r, ∑ _u' ∈ U ∩ B r', 1 := by simp
    have h1 : ∑ u ∈ U ∩ B r, ((U ∩ B r') \ Ch u).card =
        ∑ u ∈ U ∩ B r, ∑ u' ∈ U ∩ B r', if u' ∉ Ch u then 1 else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext u'; simp [Finset.mem_sdiff]
    have h2 : ∑ u' ∈ U ∩ B r', ((U ∩ B r) \ Ch u').card =
        ∑ u ∈ U ∩ B r, ∑ u' ∈ U ∩ B r', if u ∉ Ch u' then 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u' _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext u; simp [Finset.mem_sdiff]
    rw [hprod, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u' hu' ↦ ?_
    by_cases h_in1 : u' ∈ Ch u
    · by_cases h_in2 : u ∈ Ch u'
      · exfalso
        have huB : u ∈ B r := (Finset.mem_inter.mp hu).2
        have hu'B : u' ∈ B r' := (Finset.mem_inter.mp hu').2
        have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hB_disj_A₀ r) (h ▸ huB) hv
        have hu'v : u' ≠ v := fun h ↦ Finset.disjoint_left.mp (hB_disj_A₀ r') (h ▸ hu'B) hv
        have huu' : u ≠ u' := fun h ↦ Finset.disjoint_left.mp (hB_disj r r' hne_rr') huB (h ▸ hu'B)
        have h3_1 := card_triple_vc huv huu'.symm hu'v
        have h3_2 := card_triple_vc hu'v huu' huv
        have hc1 := (Finset.mem_filter.mp h_in1).2; simp only [h3_1, ↓reduceDIte] at hc1
        have hc2 := (Finset.mem_filter.mp h_in2).2; simp only [h3_2, ↓reduceDIte] at hc2
        have heqT : ({u, v, u'} : Finset V) = {u', v, u} := by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [G.choice_eq_of_eq_vc h3_1 h3_2 heqT, hc2] at hc1
        rcases Sym2.eq_iff.mp hc1 with ⟨huu'', _⟩ | ⟨_, hv_u⟩
        · exact huu' huu''.symm
        · exact huv hv_u.symm
      · simp [h_in1, h_in2]
    · by_cases h_in2 : u ∈ Ch u' <;> simp [h_in1, h_in2]
  calc ∑ r : Fin k₁, ∑ r' ∈ Finset.Ioi r, (U ∩ B r).card * (U ∩ B r').card
      ≤ ∑ r : Fin k₁, ∑ r' ∈ Finset.Ioi r,
          ((∑ u ∈ U ∩ B r, ((U ∩ B r') \ Ch u).card) +
            ∑ u' ∈ U ∩ B r', ((U ∩ B r) \ Ch u').card) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun r' hr' ↦ hpair_le r r' hr'
    _ = ∑ r : Fin k₁, ∑ r' ∈ Finset.univ.erase r,
          ∑ u ∈ U ∩ B r, ((U ∩ B r') \ Ch u).card := by
        simp_rw [Finset.sum_add_distrib]
        have hswap : (∑ x : Fin k₁, ∑ r' ∈ Finset.Ioi x,
            ∑ u' ∈ U ∩ B r', ((U ∩ B x) \ Ch u').card) =
            ∑ r : Fin k₁, ∑ r' ∈ Finset.Iio r,
              ∑ u ∈ U ∩ B r, ((U ∩ B r') \ Ch u).card := by
          rw [Finset.sum_sigma' (Finset.univ : Finset (Fin k₁)) (fun x ↦ Finset.Ioi x),
            Finset.sum_sigma' (Finset.univ : Finset (Fin k₁)) (fun r ↦ Finset.Iio r)]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
            (fun p hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
                true_and] at hp ⊢
              exact hp)
            (fun p₁ _ p₂ _ h ↦ by rcases p₁; rcases p₂; cases h; rfl)
            (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
                true_and] at hq ⊢
              exact hq, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2))]
        congr 1; ext r'
        simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.elim (·.ne') (·.ne), fun h ↦ (lt_or_gt_of_ne h).symm⟩
    _ = ∑ r : Fin k₁, ∑ u ∈ U ∩ B r,
          ∑ r' ∈ Finset.univ.erase r, ((U ∩ B r') \ Ch u).card :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ ≤ ∑ r : Fin k₁, ∑ u ∈ U ∩ B r, (AllW r \ Ch u).card :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u hu ↦ hnonCh_ge r u hu

/-- Upper bound on the exponential edge-multiplicity contribution to `v ∈ A_i` from all vertices
outside a maximal closed set `A_i`, where `A : Fin k ≃ (G.maximalClosedSetPartition hV).parts`
orders the maximal closed sets by nondecreasing size (`1 ≤ α`). -/
theorem sum_pow_edgeMult_compl_le [Fintype V] [DecidableEq V] (G : TCM V)
    (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (A : Fin k ≃ (G.maximalClosedSetPartition hV).parts)
    (hA : Monotone fun j : Fin k ↦ (A j).1.card)
    (i : Fin k) {v : V} (hv : v ∈ (A i).1) {α : ℝ} (hα : 1 ≤ α) :
    ∑ u ∈ Finset.univ \ (A i).1, α ^ G.edgeMult u v ≤
      ∑ j ∈ Finset.univ.erase i,
        ((A j).1.card : ℝ) *
          α ^ (Fintype.card V - (A i).1.card -
            ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), (A j').1.card) := by
  let P := G.maximalClosedSetPartition hV
  let J : Finset (Fin k) := Finset.univ.erase i
  let k₁ : ℕ := J.card
  let eJ : Fin k₁ ≃o J := J.orderIsoOfFin rfl
  let B : Fin k₁ → Finset V := fun r ↦ (A (eJ r).1).1
  let b : Fin k₁ → ℕ := fun r ↦ (B r).card
  have hb_mono : Monotone b := fun r₁ r₂ hle ↦ hA (eJ.monotone hle)
  have hAi_max : G.IsMaximalClosedSet ((A i).1 : Set V) :=
    (G.mem_maximalClosedSetPartition_iff hV).mp (A i).2
  have hB_max : ∀ r : Fin k₁, G.IsMaximalClosedSet (B r : Set V) := fun r ↦
    (G.mem_maximalClosedSetPartition_iff hV).mp (A (eJ r).1).2
  have hb_pos : ∀ r : Fin k₁, 0 < b r := fun r ↦
    Finset.card_pos.mpr (by simpa using (hB_max r).nonempty hV)
  have hA_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (A j₁).1 (A j₂).1 := by
    intro j₁ j₂ hne
    have hne_set : ((A j₁).1 : Set V) ≠ ((A j₂).1 : Set V) := fun h ↦
      hne (A.injective (Subtype.ext (Finset.coe_inj.mp h)))
    exact Finset.disjoint_coe.mp
      (((G.mem_maximalClosedSetPartition_iff hV).mp (A j₁).2).disjoint_of_ne
        ((G.mem_maximalClosedSetPartition_iff hV).mp (A j₂).2) hne_set)
  have hB_disj_Ai : ∀ r : Fin k₁, Disjoint (B r) (A i).1 := fun r ↦
    hA_disj (eJ r).1 i (Finset.mem_erase.mp (eJ r).2).1
  have hB_disj : ∀ r₁ r₂ : Fin k₁, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂) := fun r₁ r₂ hne ↦
    hA_disj (eJ r₁).1 (eJ r₂).1 fun h ↦ hne (eJ.injective (Subtype.ext h))
  have huniv_part : (Finset.univ : Finset (Fin k)).biUnion (fun j ↦ (A j).1) = Finset.univ := by
    have hbi : P.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion]; exact P.sup_parts
    ext w
    have hw_iff : w ∈ P.parts.biUnion id ↔ w ∈ (Finset.univ : Finset V) := by rw [hbi]
    rw [← hw_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun ⟨j, hw⟩ ↦ ⟨(A j).1, (A j).2, hw⟩,
      fun ⟨C, hC, hw⟩ ↦ ⟨A.symm ⟨C, hC⟩, by simpa using hw⟩⟩
  have hcompl_eq : Finset.univ \ (A i).1 = Finset.univ.biUnion B := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, B]
    constructor
    · intro hw_not
      have hw_all : w ∈ (Finset.univ : Finset (Fin k)).biUnion (fun j ↦ (A j).1) :=
        huniv_part.symm ▸ Finset.mem_univ w
      obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hw_all
      have hji : j ≠ i := fun h ↦ hw_not (h ▸ hwj)
      exact ⟨eJ.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩, by simp [hwj]⟩
    · rintro ⟨r, hwr⟩
      exact Finset.disjoint_left.mp (hB_disj_Ai r) hwr
  let m := Fintype.card V
  let n := (Finset.univ \ (A i).1).card
  have hAi_le : (A i).1.card ≤ m := by simpa [m] using Finset.card_le_univ (A i).1
  have hn_eq : n = m - (A i).1.card := by
    dsimp only [n, m]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hsum_b : ∑ r : Fin k₁, b r = n := by
    have hpd : (Set.univ : Set (Fin k₁)).PairwiseDisjoint B :=
      fun r₁ _ r₂ _ hne ↦ hB_disj r₁ r₂ hne
    rw [← Finset.card_biUnion (s := Finset.univ) (by simpa using hpd), ← hcompl_eq]
  let s : Fin k₁ → ℕ := fun r ↦ ∑ r' ∈ Finset.Iic r, b r'
  let pref : Fin k₁ → ℕ := fun r ↦ ∑ r' ∈ Finset.Iio r, b r'
  have hs_eq_pref_add : ∀ r : Fin k₁, s r = pref r + b r := fun r ↦ by
    have heq : Finset.Iic r = insert r (Finset.Iio r) := by
      ext r'; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
      exact ⟨fun h ↦ h.eq_or_lt, fun h ↦ h.elim (·.le) (·.le)⟩
    dsimp only [s, pref]
    rw [heq, Finset.sum_insert (by simp), add_comm]
  have hs_le_n : ∀ r : Fin k₁, s r ≤ n := fun r ↦ by
    rw [← hsum_b]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hRHS_reindex : ∑ j ∈ J, ((A j).1.card : ℝ) *
        α ^ (m - (A i).1.card - ∑ j' ∈ J.filter (· ≤ j), (A j').1.card) =
      ∑ r : Fin k₁, (b r : ℝ) * α ^ (n - s r) := by
    rw [hn_eq]
    refine Finset.sum_bij (fun j hj ↦ eJ.symm ⟨j, hj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ congrArg Subtype.val (eJ.symm.injective h))
      (fun r _ ↦ ⟨(eJ r).1, (eJ r).2, by simp⟩)
      (fun j hj ↦ ?_)
    set r := eJ.symm ⟨j, hj⟩
    have hj_eq : (eJ r).1 = j := by simp [r]
    have hbr : b r = (A j).1.card := by simp [b, B, hj_eq]
    have hsr : ∑ j' ∈ J.filter (· ≤ j), (A j').1.card = s r := by
      refine Finset.sum_bij
        (fun j' hj' ↦ eJ.symm ⟨j', (Finset.mem_filter.mp hj').1⟩)
        (fun j' hj' ↦ Finset.mem_Iic.mpr (by
          have hle := (Finset.mem_filter.mp hj').2
          exact eJ.symm.monotone (Subtype.mk_le_mk.mpr hle)))
        (fun j₁ hj₁ j₂ hj₂ h ↦ congrArg Subtype.val (eJ.symm.injective h))
        (fun r' hr' ↦ ⟨(eJ r').1, Finset.mem_filter.mpr ⟨(eJ r').2, by
          rw [← hj_eq]; exact eJ.monotone (Finset.mem_Iic.mp hr')⟩, by simp⟩)
        (fun j' hj' ↦ by simp [b, B])
    rw [hbr, hsr]
  rw [hRHS_reindex]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hemp : Finset.univ \ (A i).1 = ∅ := Finset.card_eq_zero.mp hn0
    have hsum0 : ∑ r : Fin k₁, b r = 0 := hsum_b.trans hn0
    have hk₁0 : k₁ = 0 := by
      by_contra hk₁_ne
      have h0 : 0 < k₁ := Nat.pos_of_ne_zero hk₁_ne
      have := hb_pos ⟨0, h0⟩
      have hle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (b r))
        (Finset.mem_univ (⟨0, h0⟩ : Fin k₁))
      omega
    rw [hemp, Finset.sum_empty]
    exact Finset.sum_nonneg fun r _ ↦ by exfalso; exact Nat.not_lt_zero r.1 (hk₁0 ▸ r.2)
  have hblk_ex : ∀ ℓ : Fin n,
      ∃! r : Fin k₁, ((pref r : ℝ) ≤ (ℓ.1 : ℝ)) ∧ ((ℓ.1 : ℝ) < (s r : ℝ)) := by
    intro ℓ
    have hlt : (ℓ.1 : ℝ) < ∑ r : Fin k₁, (b r : ℝ) := by
      exact_mod_cast (ℓ.isLt.trans_eq hsum_b.symm)
    simpa [pref, s] using existsUnique_greedyCutoff (a := fun r ↦ (b r : ℝ))
      (fun r ↦ Nat.cast_nonneg (b r)) (Nat.cast_nonneg ℓ.1) hlt
  let blk : Fin n → Fin k₁ := fun ℓ ↦ (hblk_ex ℓ).choose
  have hblk_spec : ∀ ℓ : Fin n, pref (blk ℓ) ≤ ℓ.1 ∧ ℓ.1 < s (blk ℓ) := fun ℓ ↦ by
    have h := (hblk_ex ℓ).choose_spec.1
    dsimp only [blk]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hblk_eq_iff : ∀ (ℓ : Fin n) (r : Fin k₁),
      blk ℓ = r ↔ pref r ≤ ℓ.1 ∧ ℓ.1 < s r := fun ℓ r ↦
    ⟨fun h ↦ h ▸ hblk_spec ℓ, fun ⟨h1, h2⟩ ↦
      ((hblk_ex ℓ).choose_spec.2 r ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩).symm⟩
  have hblk_mono : Monotone blk := by
    intro ℓ₁ ℓ₂ hle
    by_contra hlt
    have hgt : blk ℓ₂ < blk ℓ₁ := not_le.mp hlt
    have hsub : Finset.Iic (blk ℓ₂) ⊆ Finset.Iio (blk ℓ₁) := fun r hr ↦
      Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hr) hgt)
    have hsum_le : s (blk ℓ₂) ≤ pref (blk ℓ₁) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    have h1 := (hblk_spec ℓ₁).1
    have h2 := (hblk_spec ℓ₂).2
    have hle_val : ℓ₁.1 ≤ ℓ₂.1 := Fin.le_def.mp hle
    omega
  let mu : Fin n → ℝ := fun ℓ ↦ ((n - s (blk ℓ) : ℕ) : ℝ)
  have hmu_anti : Antitone mu := fun ℓ₁ ℓ₂ hle ↦ by
    have hs_mono : s (blk ℓ₁) ≤ s (blk ℓ₂) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hr).trans (hblk_mono hle)))
        (fun _ _ _ ↦ Nat.zero_le _)
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left hs_mono n)
  let eC : Fin n ≃ ↥(Finset.univ \ (A i).1) := (Finset.univ \ (A i).1).equivFin.symm
  let raw : Fin n → ℝ := fun ℓ ↦ (G.edgeMult (eC ℓ).1 v : ℝ)
  let lam : Fin n → ℝ := TauCeti.decSort raw
  have hlam_anti : Antitone lam := TauCeti.decSort_antitone raw
  have hcard_fiber_lt : ∀ (N : ℕ) (hN : N ≤ n) (r : Fin k₁),
      ((Finset.univ.filter fun ℓ : Fin n ↦ ℓ.1 < N ∧ blk ℓ = r)).card =
        min N (s r) - min N (pref r) := by
    intro N hN r
    have hbij : ((Finset.univ.filter fun ℓ : Fin n ↦ ℓ.1 < N ∧ blk ℓ = r)).card =
        (Finset.Ico (min N (pref r)) (min N (s r))).card := by
      refine Finset.card_bij (fun ℓ _ ↦ ℓ.1)
        (fun ℓ hℓ ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun idx hidx ↦ ?_)
      · obtain ⟨hℓN, hℓr⟩ := (Finset.mem_filter.mp hℓ).2
        obtain ⟨h1, h2⟩ := (hblk_eq_iff ℓ r).mp hℓr
        exact Finset.mem_Ico.mpr ⟨(min_le_right N (pref r)).trans h1, lt_min hℓN h2⟩
      · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hidx
        have hidx_N : idx < N := lt_of_lt_of_le hhi (min_le_left N (s r))
        have hidx_s : idx < s r := lt_of_lt_of_le hhi (min_le_right N (s r))
        have hpref_le : pref r ≤ idx := by
          by_contra hlt_p
          have hmin_eq : min N (pref r) = N := min_eq_left (by omega)
          omega
        refine ⟨⟨idx, lt_of_lt_of_le hidx_N hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_N,
          (hblk_eq_iff ⟨idx, lt_of_lt_of_le hidx_N hN⟩ r).mpr ⟨hpref_le, hidx_s⟩⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hpart : ∀ ℓ₀ : Fin n, ∑ ℓ ∈ Finset.Iic ℓ₀, lam ℓ ≤ ∑ ℓ ∈ Finset.Iic ℓ₀, mu ℓ := by
    intro ℓ₀
    set n' := ℓ₀.1 + 1
    have hn'_le : n' ≤ n := ℓ₀.isLt
    let emb : Fin n ↪ V :=
      (Tuple.sortDesc raw).toEmbedding.trans (eC.toEmbedding.trans (Function.Embedding.subtype _))
    let U : Finset V := (Finset.Iic ℓ₀).map emb
    have hU_sub : U ⊆ Finset.univ.biUnion B := by
      intro w hw
      rw [← hcompl_eq]
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_map.mp hw
      exact (eC (Tuple.sortDesc raw ℓ)).2
    have hIic_card : (Finset.Iic ℓ₀).card = n' := by
      have hc : (Finset.Iic ℓ₀).card = (Finset.range n').card :=
        Finset.card_bij (fun ℓ _ ↦ ℓ.1)
          (fun ℓ hℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp
            (Finset.mem_Iic.mp hℓ))))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun idx hidx ↦ ⟨⟨idx, lt_of_lt_of_le (Finset.mem_range.mp hidx) hn'_le⟩,
            Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))),
            rfl⟩)
      rw [hc, Finset.card_range]
    have hU_card : U.card = n' := (Finset.card_map emb).trans hIic_card
    have hlam_sum : ∑ ℓ ∈ Finset.Iic ℓ₀, lam ℓ = ∑ u ∈ U, (G.edgeMult u v : ℝ) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [lam, TauCeti.decSort_eq_comp_sortDesc, raw, emb]
    let xNat : Fin k₁ → ℕ := fun r ↦ (U ∩ B r).card
    let xR : Fin k₁ → ℝ := fun r ↦ (xNat r : ℝ)
    let bR : Fin k₁ → ℝ := fun r ↦ (b r : ℝ)
    have hx_sum : ∑ r : Fin k₁, xR r = (n' : ℝ) := by
      have hU_part : U = Finset.univ.biUnion fun r ↦ U ∩ B r := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
        exact ⟨fun hw ↦ by
          obtain ⟨r, _, hwr⟩ := Finset.mem_biUnion.mp (hU_sub hw); exact ⟨r, hw, hwr⟩,
          fun ⟨_, hw, _⟩ ↦ hw⟩
      have hdisj_U : (Set.univ : Set (Fin k₁)).PairwiseDisjoint (fun r ↦ U ∩ B r) :=
        fun r₁ _ r₂ _ hne ↦ Disjoint.mono inf_le_right inf_le_right (hB_disj r₁ r₂ hne)
      have hnat : ∑ r : Fin k₁, xNat r = n' := by
        rw [← hU_card]; conv_rhs => rw [hU_part]
        exact (Finset.card_biUnion (s := Finset.univ) (by simpa using hdisj_U)).symm
      simp only [xR, ← Nat.cast_sum, hnat]
    have heq5_nat := G.sum_edgeMult_subset_add_pairs_le hAi_max.1 hv B
      (fun r ↦ (hB_max r).1) hB_disj_Ai hB_disj hU_sub
    have hbr_le_n : ∀ r : Fin k₁, b r ≤ n := fun r ↦ by
      rw [← hsum_b]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hcast_cap : ∀ r : Fin k₁, ((m - b r - (A i).1.card : ℕ) : ℝ) = (n : ℝ) - bR r := by
      intro r
      have heq_nat : m - b r - (A i).1.card = n - b r := by omega
      rw [heq_nat, Nat.cast_sub (hbr_le_n r)]
    have heq5_real : (∑ u ∈ U, (G.edgeMult u v : ℝ)) ≤
        (∑ r : Fin k₁, xR r * ((n : ℝ) - bR r)) -
          ∑ r : Fin k₁, ∑ r' ∈ Finset.Ioi r, xR r * xR r' := by
      have hcast : ((∑ u ∈ U, G.edgeMult u v : ℕ) : ℝ) +
          ((∑ r : Fin k₁, ∑ r' ∈ Finset.Ioi r, xNat r * xNat r' : ℕ) : ℝ) ≤
          ((∑ r : Fin k₁, xNat r * (m - b r - (A i).1.card) : ℕ) : ℝ) := by
        exact_mod_cast heq5_nat
      push_cast at hcast
      simp_rw [hcast_cap] at hcast
      linarith
    let Q : (Fin k₁ → ℝ) → ℝ := fun z ↦
      (∑ r : Fin k₁, z r * ((n : ℝ) - bR r)) -
        ∑ r : Fin k₁, ∑ r' ∈ Finset.Ioi r, z r * z r'
    have hQ_quad : ∀ z : Fin k₁ → ℝ,
        Q z = (∑ r, z r) * (n : ℝ) - (1 / 2) * (∑ r, z r) ^ 2 -
          (1 / 2) * (∑ r, (bR r) ^ 2) + (1 / 2) * ∑ r, (bR r - z r) ^ 2 := by
      intro z
      have hpair := two_mul_sum_Ioi_mul z
      have hlin : ∑ r : Fin k₁, z r * ((n : ℝ) - bR r) =
          (∑ r, z r) * (n : ℝ) - ∑ r, z r * bR r := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsq_diff : ∑ r : Fin k₁, (bR r - z r) ^ 2 =
          (∑ r, (bR r) ^ 2) - 2 * (∑ r, z r * bR r) + ∑ r, (z r) ^ 2 := by
        have hexp : ∀ r, (bR r - z r) ^ 2 = (bR r) ^ 2 - 2 * (z r * bR r) + (z r) ^ 2 :=
          fun r ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [Q]
      linarith
    have hmu_prefix_fiber : ∑ ℓ ∈ Finset.Iic ℓ₀, mu ℓ =
        ∑ r : Fin k₁, (((min n' (s r) - min n' (pref r) : ℕ) : ℝ)) * ((n - s r : ℕ) : ℝ) := by
      have hfilt_eq : Finset.Iic ℓ₀ = Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n') := by
        ext ℓ; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_def, n']; omega
      rw [hfilt_eq, ← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfib : (Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n')).filter (fun ℓ ↦ blk ℓ = r) =
          Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n' ∧ blk ℓ = r) := by
        ext ℓ; simp
      have hconst : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n' ∧ blk ℓ = r), mu ℓ =
          ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n' ∧ blk ℓ = r),
            ((n - s r : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [mu, (Finset.mem_filter.mp hℓ).2.2]
      rw [hfib, hconst, Finset.sum_const, hcard_fiber_lt n' hn'_le r, nsmul_eq_mul]
    rcases hn'_le.eq_or_lt with hn'_eq | hn'_lt
    · -- Case `n' = n`: `xNat r = b r` for every `r`
      have hx_eq_b : xR = bR := by
        have hdiff0 : ∑ r : Fin k₁, (b r - xNat r) = 0 := by
          have hle_xb : ∀ r, xNat r ≤ b r := fun r ↦ Finset.card_le_card inf_le_right
          have hadd : (∑ r : Fin k₁, (b r - xNat r)) + ∑ r : Fin k₁, xNat r =
              ∑ r : Fin k₁, b r := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hle_xb r)
          have hx_nat : ∑ r : Fin k₁, xNat r = n := by
            have : (∑ r : Fin k₁, (xNat r : ℝ)) = (n : ℝ) := hx_sum.trans (by rw [hn'_eq])
            exact_mod_cast this
          omega
        ext r
        have hle_xb : xNat r ≤ b r := Finset.card_le_card inf_le_right
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hdiff0 r
          (Finset.mem_univ r)
        have heq_r : xNat r = b r := by omega
        simp [xR, bR, heq_r]
      have hQb : Q bR = ∑ ℓ ∈ Finset.Iic ℓ₀, mu ℓ := by
        rw [hmu_prefix_fiber, hn'_eq]
        dsimp only [Q]
        rw [sum_Ioi_mul_eq_sum_Iio bR bR, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hs_le : s r ≤ n := hs_le_n r
        have hp_le : pref r ≤ n :=
          (Nat.le_add_right _ (b r)).trans ((hs_eq_pref_add r).symm ▸ hs_le)
        have hmin_s : min n (s r) = s r := min_eq_right hs_le
        have hmin_p : min n (pref r) = pref r := min_eq_right hp_le
        have hdiff_sp : s r - pref r = b r := by rw [hs_eq_pref_add]; omega
        have hs_real : ((n - s r : ℕ) : ℝ) = (n : ℝ) - bR r - ∑ r₀ ∈ Finset.Iio r, bR r₀ := by
          rw [Nat.cast_sub hs_le, hs_eq_pref_add r, Nat.cast_add]
          simp only [pref, bR, Nat.cast_sum]; ring
        rw [hmin_s, hmin_p, hdiff_sp, hs_real]; ring
      rw [hlam_sum]
      refine heq5_real.trans ?_
      change Q xR ≤ _
      rw [hx_eq_b, hQb]
    · -- Case `n' < n`: apply `sum_sq_sub_le_greedyFill`
      have hn'_lt_sum : (n' : ℝ) < ∑ r : Fin k₁, bR r := by
        rw [← Nat.cast_sum, hsum_b]; exact_mod_cast hn'_lt
      obtain ⟨q, ⟨hq_lo, hq_hi⟩, _⟩ := existsUnique_greedyCutoff
        (fun r ↦ Nat.cast_nonneg (b r)) (Nat.cast_nonneg n') hn'_lt_sum
      have hq_lo_x : ∑ r ∈ Finset.Iio q, bR r ≤ ∑ r, xR r := hx_sum.symm ▸ hq_lo
      have hq_hi_x : ∑ r, xR r < ∑ r ∈ Finset.Iic q, bR r := hx_sum.symm ▸ hq_hi
      have hbR_mono : Monotone bR := fun r₁ r₂ h ↦ Nat.cast_le.mpr (hb_mono h)
      have hxR_nonneg : ∀ r, 0 ≤ xR r := fun r ↦ Nat.cast_nonneg _
      have hxR_le : ∀ r, xR r ≤ bR r := fun r ↦
        Nat.cast_le.mpr (Finset.card_le_card inf_le_right)
      have hsq_le := sum_sq_sub_le_greedyFill hbR_mono hxR_nonneg hxR_le hq_lo_x hq_hi_x
      set y := greedyFill bR (∑ r, xR r) q
      have hy_sum : ∑ r, y r = ∑ r, xR r := sum_greedyFill bR _ q
      have hQx_le_Qy : Q xR ≤ Q y := by
        rw [hQ_quad xR, hQ_quad y, hy_sum]; linarith
      have hy_eq_fib : ∀ r : Fin k₁,
          y r = ((min n' (s r) - min n' (pref r) : ℕ) : ℝ) := by
        intro r
        have hq_lo_nat : pref q ≤ n' := by
          have : ((pref q : ℕ) : ℝ) ≤ (n' : ℝ) := by simpa [pref, bR] using hq_lo
          exact_mod_cast this
        have hq_hi_nat : n' < s q := by
          have : (n' : ℝ) < ((s q : ℕ) : ℝ) := by simpa [s, bR] using hq_hi
          exact_mod_cast this
        dsimp only [y]
        rw [hx_sum, greedyFill_def]
        rcases lt_trichotomy r q with hrq | rfl | hqr
        · have hsr_le_pq : s r ≤ pref q :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hrq))
              (fun _ _ _ ↦ Nat.zero_le _)
          have hsr_le : s r ≤ n' := hsr_le_pq.trans hq_lo_nat
          have hpr_le : pref r ≤ n' :=
            (Nat.le_add_right _ (b r)).trans ((hs_eq_pref_add r).symm ▸ hsr_le)
          simp only [hrq, ↓reduceIte]
          rw [min_eq_right hsr_le, min_eq_right hpr_le, hs_eq_pref_add r, Nat.add_sub_cancel_left]
        · simp only [lt_irrefl, ↓reduceIte, min_eq_left hq_hi_nat.le, min_eq_right hq_lo_nat,
            Nat.cast_sub hq_lo_nat, pref, bR, Nat.cast_sum]
        · have hsq_le_pr : s q ≤ pref r :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hqr))
              (fun _ _ _ ↦ Nat.zero_le _)
          have hn'_le_pr : n' ≤ pref r := hq_hi_nat.le.trans hsq_le_pr
          have hn'_le_sr : n' ≤ s r := hn'_le_pr.trans
            ((Nat.le_add_right _ (b r)).trans (hs_eq_pref_add r).ge)
          simp [not_lt_of_gt hqr, hqr.ne', min_eq_left hn'_le_pr, min_eq_left hn'_le_sr]
      have hQy_eq_mu : Q y = ∑ ℓ ∈ Finset.Iic ℓ₀, mu ℓ := by
        rw [hmu_prefix_fiber]
        dsimp only [Q]
        rw [sum_Ioi_mul_eq_sum_Iio y y, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hy_eq_fib r]
        dsimp only [y]
        rw [hx_sum, greedyFill_def]
        rcases lt_trichotomy r q with hrq | rfl | hqr
        · simp only [hrq, ↓reduceIte]
          have hpre_y : ∑ r₀ ∈ Finset.Iio r, greedyFill bR (n' : ℝ) q r₀ =
              ∑ r₀ ∈ Finset.Iio r, bR r₀ :=
            Finset.sum_congr rfl fun r₀ hr₀ ↦ by
              simp [greedyFill_def, (Finset.mem_Iio.mp hr₀).trans hrq]
          have hs_real : ((n - s r : ℕ) : ℝ) = (n : ℝ) - bR r - ∑ r₀ ∈ Finset.Iio r, bR r₀ := by
            rw [Nat.cast_sub (hs_le_n r), hs_eq_pref_add r, Nat.cast_add]
            simp only [pref, bR, Nat.cast_sum]; ring
          rw [hpre_y, hs_real]; ring
        · simp only [lt_irrefl, ↓reduceIte]
          have hpre_y : ∑ r₀ ∈ Finset.Iio r, greedyFill bR (n' : ℝ) r r₀ =
              ∑ r₀ ∈ Finset.Iio r, bR r₀ :=
            Finset.sum_congr rfl fun r₀ hr₀ ↦ by
              simp [greedyFill_def, Finset.mem_Iio.mp hr₀]
          have hs_real : ((n - s r : ℕ) : ℝ) = (n : ℝ) - bR r - ∑ r₀ ∈ Finset.Iio r, bR r₀ := by
            rw [Nat.cast_sub (hs_le_n r), hs_eq_pref_add r, Nat.cast_add]
            simp only [pref, bR, Nat.cast_sum]; ring
          rw [hpre_y, hs_real]; ring
        · simp [not_lt_of_gt hqr, hqr.ne']
      rw [hlam_sum]
      exact (heq5_real.trans hQx_le_Qy).trans_eq hQy_eq_mu
  have hα_pos : 0 < α := by linarith
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ α ^ t) := convexOn_rpow_left hα_pos
  have hmono_rpow : MonotoneOn (fun t : ℝ ↦ α ^ t) Set.univ :=
    fun _ _ _ _ hle ↦ Real.rpow_le_rpow_of_exponent_le hα hle
  have hkar := karamata_of_monotoneOn hconv hmono_rpow (fun _ ↦ trivial) (fun _ ↦ trivial)
    hlam_anti hmu_anti hpart
  have hLHS_eq : ∑ u ∈ Finset.univ \ (A i).1, α ^ G.edgeMult u v = ∑ ℓ : Fin n, α ^ (lam ℓ) := by
    have h1 : ∑ ℓ : Fin n, α ^ (lam ℓ) = ∑ ℓ : Fin n, α ^ (raw ℓ) := by
      rw [show lam = raw ∘ Tuple.sortDesc raw from TauCeti.decSort_eq_comp_sortDesc raw]
      exact Equiv.sum_comp (Tuple.sortDesc raw) (fun ℓ ↦ α ^ (raw ℓ))
    have h2 : ∑ x ∈ (Finset.univ \ (A i).1).attach, α ^ G.edgeMult x.1 v =
        ∑ ℓ : Fin n, α ^ G.edgeMult (eC ℓ).1 v :=
      (Equiv.sum_comp eC (fun x : ↥(Finset.univ \ (A i).1) ↦ α ^ G.edgeMult x.1 v)).symm
    rw [h1, ← Finset.sum_attach (Finset.univ \ (A i).1) (fun u ↦ α ^ G.edgeMult u v), h2]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (Real.rpow_natCast α (G.edgeMult (eC ℓ).1 v)).symm
  have hRHS_eq : ∑ ℓ : Fin n, α ^ (mu ℓ) = ∑ r : Fin k₁, (b r : ℝ) * α ^ (n - s r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfib_eq : Finset.univ.filter (fun ℓ : Fin n ↦ blk ℓ = r) =
        Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n ∧ blk ℓ = r) := by
      ext ℓ; simp
    have hconst : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n ∧ blk ℓ = r), α ^ (mu ℓ) =
        ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < n ∧ blk ℓ = r), α ^ (n - s r) :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by
        simp only [mu, (Finset.mem_filter.mp hℓ).2.2, Real.rpow_natCast]
    have hs_le : s r ≤ n := hs_le_n r
    have hp_le : pref r ≤ n :=
      (Nat.le_add_right _ (b r)).trans ((hs_eq_pref_add r).symm ▸ hs_le)
    rw [hfib_eq, hconst, Finset.sum_const, hcard_fiber_lt n le_rfl r,
      min_eq_right hs_le, min_eq_right hp_le, hs_eq_pref_add r, Nat.add_sub_cancel_left,
      nsmul_eq_mul]
  exact hLHS_eq.trans_le (hkar.trans_eq hRHS_eq)

/-- Base-`2` specialization of `sum_pow_edgeMult_compl_le`: upper bound on
`∑ u ∉ A_i, 2 ^ m_{u v}` in terms of the nondecreasing sizes of the maximal closed sets of `G`. -/
theorem sum_two_pow_edgeMult_compl_le [Fintype V] [DecidableEq V] (G : TCM V)
    (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (A : Fin k ≃ (G.maximalClosedSetPartition hV).parts)
    (hA : Monotone fun j : Fin k ↦ (A j).1.card)
    (i : Fin k) {v : V} (hv : v ∈ (A i).1) :
    ∑ u ∈ Finset.univ \ (A i).1, (2 : ℝ) ^ G.edgeMult u v ≤
      ∑ j ∈ Finset.univ.erase i,
        ((A j).1.card : ℝ) *
          (2 : ℝ) ^ (Fintype.card V - (A i).1.card -
            ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), (A j').1.card) :=
  G.sum_pow_edgeMult_compl_le hV A hA i hv (by norm_num)

end VertexContribution

end TCM

end Papers.arxiv_2312_11446
