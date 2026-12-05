module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Zixuan Xu, "Essential Covers of the Hypercube require many Hyperplanes",
arXiv:2310.05775, https://arxiv.org/abs/2310.05775 (DOI: 10.1017/s0963548324000257). Original
paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_05775/README.md. -/

public import PaperLib.Combinatorics.SignCube
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2310_05775.UncoveredVertex

/-!
# Essential Cover Lower Bound for `arXiv:2310.05775`

Formalization of the main theorem (`\label{thm:bound}`, `intro.tex:26-28`, proved in
`outline.tex:72-74`) of Lisa Sauermann and Zixuan Xu, *Essential Covers of the Hypercube require
many Hyperplanes* (`arXiv:2310.05775`): for every $n \ge 2$, any essential cover of the
$n$-dimensional sign hypercube $\{\pm 1\}^n$ by $k$ hyperplanes satisfies
$10^{-2} \cdot n^{2/3} / (\log n)^{2/3} \le k$.

## Main declarations

- `SignCube.essentialCover_card_lower_bound`: main lower bound
  $10^{-2} n^{2/3} / (\log n)^{2/3} \le k$ for essential covers of $\{\pm 1\}^n$ (`2 ≤ n`).
- `SignCube.fintype_card_essentialCover_lower_bound`: arbitrary finite index-type specialization
  for `[Fintype ι] [Fintype κ]` with `2 ≤ Fintype.card ι`.
- `SignCube.essentialCover_card_lower_bound_of_hyperplane_eq`: hyperplane parametrization-invariant
  transfer of essentiality and the lower bound.
- `SignCube.essentialCover_lower_bound_fin_two_witness`: concrete non-vacuity witness on
  `n = 2`, `k = 2`.
- `SignCube.isEssentialCover_linialRadhakrishnan_signCube`: transfer of the Linial–Radhakrishnan
  $(m + 1)$-hyperplane essential cover from $\{0, 1\}^{2m}$ to $\{\pm 1\}^{2m}$.
- `SignCube.essentialCover_lower_bound_linialRadhakrishnan_witness`: concrete family witness
  instantiating `SignCube.essentialCover_card_lower_bound` on the Linial–Radhakrishnan cover for
  all `m ≥ 1`.
- `SignCube.exists_cover_E1_E3_lt_lower_bound_witness`,
  `SignCube.exists_cover_E1_E2_lt_lower_bound_witness`: hypothesis-sharpness witnesses on
  `n = 1000000` showing neither `(E2)` nor `(E3)` can be dropped.

## Source correspondence

Corresponds to `intro.tex` and
`outline.tex`:

- `\label{thm:bound}` (`intro.tex:26-28`, proved `outline.tex:72-74`):
  `SignCube.essentialCover_card_lower_bound` and `SignCube.fintype_card_essentialCover_lower_bound`.
- Hyperplane parametrization invariance (`intro.tex:18`):
  `SignCube.essentialCover_card_lower_bound_of_hyperplane_eq`.
- Linial–Radhakrishnan $\lceil n/2 \rceil + 1$ upper-bound construction (`intro.tex:21`):
  `SignCube.isEssentialCover_linialRadhakrishnan_signCube` and
  `SignCube.essentialCover_lower_bound_linialRadhakrishnan_witness`.
- Motivating non-essential hyperplane covers (`intro.tex:3-5`):
  `SignCube.exists_cover_E1_E3_lt_lower_bound_witness` and
  `SignCube.exists_cover_E1_E2_lt_lower_bound_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SignCube

open PaperLib

/-! ### Main Lower Bound Theorem -/

section MainTheorem

private lemma rpow_neg_two_eq_intCast : (10 : ℝ) ^ (-2 : ℝ) = (10 : ℝ) ^ (-2 : ℤ) := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]

private lemma card_le_of_lt_bound {n k : ℕ} (hn : 2 ≤ n)
    (hk_lt : (k : ℝ) < (10 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) /
      (Real.log n) ^ (2 / 3 : ℝ)) :
    k ≤ n := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hn2)
  have hlog_pow_gt : (1 / 2 : ℝ) < (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
    have hhalf_le : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
      calc
        (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact hhalf_le.trans_lt (Real.rpow_lt_rpow (by norm_num) hlogn (by norm_num))
  have hn_pow_le : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    calc
      (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hten_eq : (10 : ℝ) ^ (-2 : ℝ) = (1 / 100 : ℝ) := by
    rw [rpow_neg_two_eq_intCast]
    norm_num
  have hbound_le_n :
      (10 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / (Real.log n) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
    rw [hten_eq]
    have hnum_le : (1 / 100 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
      gcongr
    have hdiv_le :
        (1 / 100 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / (Real.log n) ^ (2 / 3 : ℝ) ≤
          (1 / 100 : ℝ) * (n : ℝ) / (1 / 2 : ℝ) := by
      have hlog_le : (1 / 2 : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := hlog_pow_gt.le
      gcongr
    linarith
  have hkn_real : (k : ℝ) < (n : ℝ) := hk_lt.trans_le hbound_le_n
  exact Nat.le_of_lt (by exact_mod_cast hkn_real)

/-- For `n ≥ 2`, any essential cover of the `n`-dimensional sign hypercube $\{\pm 1\}^n$ by `k`
hyperplanes satisfies `10 ^ (-2) * n ^ (2 / 3) / (Real.log n) ^ (2 / 3) ≤ k`. -/
theorem essentialCover_card_lower_bound {n k : ℕ} (hn : 2 ≤ n)
    {v : Fin k → Fin n → ℝ} {μ : Fin k → ℝ} (hcov : IsEssentialCover v μ) :
    (10 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / (Real.log n) ^ (2 / 3 : ℝ) ≤ (k : ℝ) := by
  by_contra hnot
  have hk_lt :
      (k : ℝ) < (10 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / (Real.log n) ^ (2 / 3 : ℝ) :=
    lt_of_not_ge hnot
  have hk_le :
      (k : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 / 3 : ℝ) / (Real.log n) ^ (2 / 3 : ℝ) := by
    rw [← rpow_neg_two_eq_intCast]
    exact hk_lt.le
  obtain ⟨K₁, K₂, K₃, N₁, N₂, hdec⟩ :=
    exists_structuredDecomposition_of_isEssentialCover v μ hn hcov hk_le
  have hk_le_n : k ≤ n := card_le_of_lt_bound hn hk_lt
  obtain ⟨w, hw⟩ := exists_uncovered_vertex_of_decomposition hn v μ hcov hdec hk_le_n
  obtain ⟨i, hi⟩ := hcov.isHyperplaneCover.exists_dotProduct_eq w
  exact hw i hi

/-- Arbitrary finite index-type version of `SignCube.essentialCover_card_lower_bound`: for any
finite types `ι` and `κ` with `2 ≤ Fintype.card ι`, every essential cover of $\{\pm 1\}^\iota$
indexed by `κ` satisfies
`10 ^ (-2) * |ι| ^ (2 / 3) / (Real.log |ι|) ^ (2 / 3) ≤ |κ|`. -/
theorem fintype_card_essentialCover_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hι : 2 ≤ Fintype.card ι) {v : κ → ι → ℝ} {μ : κ → ℝ} (hcov : IsEssentialCover v μ) :
    (10 : ℝ) ^ (-2 : ℝ) * (Fintype.card ι : ℝ) ^ (2 / 3 : ℝ) /
        (Real.log (Fintype.card ι)) ^ (2 / 3 : ℝ) ≤
      (Fintype.card κ : ℝ) := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hcov₁ : IsEssentialCover (fun i ↦ v (eκ.symm i)) (μ ∘ eκ.symm) :=
    (isEssentialCover_relabelRows_iff v μ eκ.symm).mpr hcov
  have hcov₂ : IsEssentialCover (fun i j ↦ v (eκ.symm i) (eι.symm j)) (μ ∘ eκ.symm) :=
    (isEssentialCover_relabelCols_iff (fun i ↦ v (eκ.symm i)) (μ ∘ eκ.symm) eι.symm).mpr hcov₁
  exact essentialCover_card_lower_bound hι hcov₂

/-- Hyperplane parametrization invariance for the essential-cover lower bound: if `(v, μ)` and
`(w, ν)` have nonzero normal vectors defining the exact same affine hyperplanes in `Fin n → ℝ`
(`2 ≤ n`) and `(v, μ)` is an essential cover, then `(w, ν)` is also an essential cover and
satisfies `10 ^ (-2) * n ^ (2 / 3) / (Real.log n) ^ (2 / 3) ≤ k`. -/
theorem essentialCover_card_lower_bound_of_hyperplane_eq {n k : ℕ} (hn : 2 ≤ n)
    {v w : Fin k → Fin n → ℝ} {μ ν : Fin k → ℝ}
    (hv : ∀ i : Fin k, v i ≠ 0) (hw : ∀ i : Fin k, w i ≠ 0)
    (heq : ∀ i : Fin k,
      {x : Fin n → ℝ | v i ⬝ᵥ x = μ i} = {x : Fin n → ℝ | w i ⬝ᵥ x = ν i})
    (hcov : IsEssentialCover v μ) :
    IsEssentialCover w ν ∧
      (10 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / (Real.log n) ^ (2 / 3 : ℝ) ≤ (k : ℝ) := by
  have hw_cov : IsEssentialCover w ν := (isEssentialCover_of_hyperplane_eq hv hw heq).mp hcov
  exact ⟨hw_cov, essentialCover_card_lower_bound hn hw_cov⟩

end MainTheorem

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `n = 2`, `k = 2` instantiating
`SignCube.essentialCover_card_lower_bound`. -/
theorem essentialCover_lower_bound_fin_two_witness :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ),
      IsEssentialCover v μ ∧
      (10 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) / (Real.log 2) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) := by
  obtain ⟨v, μ, hcov⟩ := exists_isEssentialCover_fin_two
  refine ⟨v, μ, hcov, ?_⟩
  simpa only [Nat.cast_ofNat] using essentialCover_card_lower_bound (by decide : 2 ≤ 2) hcov

/-- Transfer of the Linial–Radhakrishnan `(m + 1)`-hyperplane essential cover from $\{0, 1\}^{2m}$
to the sign hypercube $\{\pm 1\}^{2m}$ via the affine vertex correspondence. -/
theorem isEssentialCover_linialRadhakrishnan_signCube (m : ℕ) :
    IsEssentialCover (BooleanCube.linialRadhakrishnanVec m)
      (fun i ↦ 2 * BooleanCube.linialRadhakrishnanThreshold m i -
        ∑ j : Fin (2 * m), BooleanCube.linialRadhakrishnanVec m i j) := by
  rw [isEssentialCover_iff_booleanCube]
  have hthresh :
      (fun i : Fin (m + 1) ↦
        (2 * BooleanCube.linialRadhakrishnanThreshold m i -
            ∑ j : Fin (2 * m), BooleanCube.linialRadhakrishnanVec m i j +
          ∑ j : Fin (2 * m), BooleanCube.linialRadhakrishnanVec m i j) / 2) =
        BooleanCube.linialRadhakrishnanThreshold m := by
    ext i
    ring
  rw [hthresh]
  exact BooleanCube.isEssentialCover_linialRadhakrishnan m

/-- Concrete family witness for every `m ≥ 1`: the Linial–Radhakrishnan `(m + 1)`-hyperplane
essential cover of $\{\pm 1\}^{2m}$ satisfies the lower bound
`10 ^ (-2) * (2 * m) ^ (2 / 3) / (Real.log (2 * m)) ^ (2 / 3) ≤ m + 1`. -/
theorem essentialCover_lower_bound_linialRadhakrishnan_witness {m : ℕ} (hm : 1 ≤ m) :
    IsEssentialCover (BooleanCube.linialRadhakrishnanVec m)
        (fun i ↦ 2 * BooleanCube.linialRadhakrishnanThreshold m i -
          ∑ j : Fin (2 * m), BooleanCube.linialRadhakrishnanVec m i j) ∧
      (10 : ℝ) ^ (-2 : ℝ) * (2 * (m : ℝ)) ^ (2 / 3 : ℝ) /
          (Real.log (2 * (m : ℝ))) ^ (2 / 3 : ℝ) ≤
        (m : ℝ) + 1 := by
  have hcov := isEssentialCover_linialRadhakrishnan_signCube m
  refine ⟨hcov, ?_⟩
  have hbound := essentialCover_card_lower_bound (by omega : 2 ≤ 2 * m) hcov
  push_cast at hbound
  exact hbound

private lemma three_lt_lower_bound_million :
    (3 : ℝ) <
      (10 : ℝ) ^ (-2 : ℝ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
        (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_lt14 : Real.log ((1000000 : ℕ) : ℝ) < 14 := by
    have hexp14 : ((1000000 : ℕ) : ℝ) < Real.exp 14 := by
      have hnum : ((1000000 : ℕ) : ℝ) < (2.7 : ℝ) ^ 14 := by norm_num
      have hpow : (2.7 : ℝ) ^ 14 < (Real.exp 1) ^ 14 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have heq : (Real.exp 1) ^ 14 = Real.exp 14 := by
        rw [← Real.exp_nat_mul]
        norm_num
      exact hnum.trans (hpow.trans_eq heq)
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp14
  have hlog_gt1 : (1 : ℝ) ≤ Real.log ((1000000 : ℕ) : ℝ) := by
    have hexp_lt : Real.exp 1 < ((1000000 : ℕ) : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp_lt.le
  have hlog_pos : 0 < Real.log ((1000000 : ℕ) : ℝ) := by linarith
  have hlog_pow_le : (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ 14 := by
    calc
      (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
          ≤ (Real.log ((1000000 : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog_gt1 (by norm_num)
      _ = Real.log ((1000000 : ℕ) : ℝ) := Real.rpow_one _
      _ ≤ 14 := hlog_lt14.le
  have hpow_n : ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 10000 := by
    rw [show ((1000000 : ℕ) : ℝ) = (100 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnum_eq : (10 : ℝ) ^ (-2 : ℝ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 100 := by
    rw [rpow_neg_two_eq_intCast, hpow_n]
    norm_num
  rw [hnum_eq]
  have hlog_pow_pos : 0 < (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hlog_pos _
  rw [lt_div_iff₀ hlog_pow_pos]
  linarith

/-- Sharpness witness for condition `(E2)`: on `n = 1000000`, the two hyperplanes `x₀ = 1` and
`x₀ = -1` satisfy `(E1)` and `(E3)`, fail `(E2)` (hence are not an essential cover), and violate
the lower bound `10 ^ (-2) * n ^ (2 / 3) / (Real.log n) ^ (2 / 3) ≤ 2`. -/
theorem exists_cover_E1_E3_lt_lower_bound_witness :
    ∃ (v : Fin 2 → Fin 1000000 → ℝ) (μ : Fin 2 → ℝ),
      IsHyperplaneCover v μ ∧
      (∀ i : Fin 2, ∃ x : Fin 1000000 → Bool,
        v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : Fin 2, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i') ∧
      ¬ IsEssentialCover v μ ∧
      (2 : ℝ) <
        (10 : ℝ) ^ (-2 : ℝ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
          (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  let v : Fin 2 → Fin 1000000 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hdot : ∀ (i : Fin 2) (x : Fin 1000000 → Bool),
      v i ⬝ᵥ vertex x = vertex x 0 := fun i x ↦ by
    change ∑ j : Fin 1000000, v i j * vertex x j = vertex x 0
    refine (Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)).trans
      ?_
    · simp [v, hj]
    · simp [v]
  refine ⟨v, μ, (isHyperplaneCover_iff v μ).mpr fun x ↦ ?_, fun i ↦ ?_, fun hcov ↦ ?_,
    lt_trans (by norm_num) three_lt_lower_bound_million⟩
  · cases hx0 : x 0
    · exact ⟨1, by rw [hdot 1 x, vertex_apply, hx0]; simp [μ]⟩
    · exact ⟨0, by rw [hdot 0 x, vertex_apply, hx0]; simp [μ]⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · refine ⟨fun _ ↦ true, by rw [hdot 0 _, vertex_apply]; simp [μ], fun i' hi' ↦ ?_⟩
      have hi'1 : i' = 1 := Fin.ext (by omega)
      subst hi'1
      rw [hdot 1 _, vertex_apply]
      simp [μ]
      norm_num
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      refine ⟨fun _ ↦ false, by rw [hdot 1 _, vertex_apply]; simp [μ], fun i' hi' ↦ ?_⟩
      have hi'0 : i' = 0 := Fin.ext (by omega)
      subst hi'0
      rw [hdot 0 _, vertex_apply]
      simp [μ]
      norm_num
  · obtain ⟨i, hi⟩ := hcov.exists_entry_ne_zero ⟨1, by decide⟩
    exact hi (by simp [v])

/-- Sharpness witness for condition `(E3)`: on `n = 1000000`, the three hyperplanes `x₀ = 1`,
`x₀ = -1`, and `∑ j, x j = 0` satisfy `(E1)` and `(E2)`, fail `(E3)` (hence are not an essential
cover), and violate the lower bound `10 ^ (-2) * n ^ (2 / 3) / (Real.log n) ^ (2 / 3) ≤ 3`. -/
theorem exists_cover_E1_E2_lt_lower_bound_witness :
    ∃ (v : Fin 3 → Fin 1000000 → ℝ) (μ : Fin 3 → ℝ),
      IsHyperplaneCover v μ ∧
      (∀ j : Fin 1000000, ∃ i : Fin 3, v i j ≠ 0) ∧
      ¬ IsEssentialCover v μ ∧
      (3 : ℝ) <
        (10 : ℝ) ^ (-2 : ℝ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
          (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  let v : Fin 3 → Fin 1000000 → ℝ := fun i j ↦
    if i = 2 then 1 else if j = 0 then 1 else 0
  let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hdot01 : ∀ (i : Fin 3) (hi : i ≠ 2) (x : Fin 1000000 → Bool),
      v i ⬝ᵥ vertex x = vertex x 0 := fun i hi x ↦ by
    change ∑ j : Fin 1000000, v i j * vertex x j = vertex x 0
    refine (Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)).trans
      ?_
    · simp [v, hi, hj]
    · simp [v, hi]
  have hμ0 : μ 0 = 1 := rfl
  have hμ1 : μ 1 = -1 := rfl
  refine ⟨v, μ, (isHyperplaneCover_iff v μ).mpr fun x ↦ ?_, fun j ↦ ⟨2, by simp [v]⟩,
    fun hcov ↦ ?_, three_lt_lower_bound_million⟩
  · cases hx0 : x 0
    · exact ⟨1, by rw [hdot01 1 (by decide) x, vertex_apply, hx0, hμ1]; simp⟩
    · exact ⟨0, by rw [hdot01 0 (by decide) x, vertex_apply, hx0, hμ0]; simp⟩
  · obtain ⟨x, _, huniq⟩ := hcov.exists_unique_vertex 2
    cases hx0 : x 0
    · exact huniq 1 (by decide) (by rw [hdot01 1 (by decide) x, vertex_apply, hx0, hμ1]; simp)
    · exact huniq 0 (by decide) (by rw [hdot01 0 (by decide) x, vertex_apply, hx0, hμ0]; simp)

end Witnesses

end SignCube
