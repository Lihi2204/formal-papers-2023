/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Lalin, Anwesh Ray, "On the
   distribution of eigenvalues in families of Cayley graphs", arXiv:2303.11822v2,
   https://arxiv.org/abs/2303.11822, DOI: https://doi.org/10.1007/s40879-024-00763-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11822.SliceCounting

import PaperLib.NumberTheory.ArithmeticFunction.DivisorTotientBound
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Lattice Point Counting and Main Eigenvalue Distribution Theorems

This module completes the formalization of `main.tex` by proving
the lattice-point volume asymptotic in the half-box (Proposition 5.2, `main.tex:526-529`),
the slice and full-family cosine-sum asymptotics (Proposition 5.3, `main.tex:554-558`, and
Proposition 5.4, `main.tex:568-572`), Theorem 5.5 (`main.tex:586-589`), and Theorem 1.1
(`main.tex:223-228`) both over symmetric subsets and directly over the family of $r$-regular Cayley
multigraphs `cayleyFamilyAtHeight`. It also formalizes the statement-discrepancy counterexamples
and sharp repairs for Lemma 5.1 (`main.tex:516-518`), the shifted interval bound
$[c, d] \subseteq [-k, k]$ in Theorem 1.1, and the $\epsilon$-dependence of the implicit constant
in Theorem 1.1 (`main.tex:227`).

## Main declarations

* `cos_sum_shift_mem_Icc`, `shift_mem_halfBoxInterval`: unconditional cosine-sum shift bound
  and interior-guarded repair of Lemma 5.1 (`main.tex:516-518`).
* `abs_card_omegaSetInterval_sub_le`: sharp error bound
  `|#Ω_n([c, d]) - n^k * Vol(B_k([c, d]))| ≤ k * n^(k - 1)`
  (Proposition 5.2, `main.tex:526-529`).
* `abs_card_sliceGoodInterval_sub_mul_le`, `abs_card_allSlicesGoodInterval_sub_le_rpow`:
  single-slice (Proposition 5.3, `main.tex:554-558`) and total-good-slice
  (Proposition 5.4, `main.tex:568-572`) asymptotic estimates.
* `probInterval_sub_integral_le_rpow`, `tendsto_probInterval`: Theorem 5.5 (`main.tex:586-589`)
  and its convergence along odd $n \to \infty$.
* `cayleyFamilyAtHeight`, `graphAdjMatrix`, `graphSpectrum`, `main_theorem_A`,
  `main_theorem_A_cayleyFamily`, `tendsto_main_theorem_A`, `tendsto_main_theorem_A_cayleyFamily`:
  Theorem 1.1 (`main.tex:223-228`) for symmetric generating sets and genuine $r$-regular Cayley
  multigraphs.
* `erratum_lemma5_1_boundary_failure`, `erratum_halfShiftInterval_not_subset`,
  `erratum_thm1_1_const_depends_on_eps`: Section 5 / Theorem 1.1 discrepancy counterexamples,
  plus intended-domain non-vacuity checks `nonvacuity_even_r4_n7` and `nonvacuity_odd_r3_n5`.

## Source correspondence

Corresponds to `main.tex` Section 1.1 and Section 5:
* Lemma 5.1 (`main.tex:516-518`): `cos_sum_shift_mem_Icc`, `shift_mem_halfBoxInterval`,
  `erratum_lemma5_1_boundary_failure`.
* Proposition 5.2 (`main.tex:526-529`): `abs_card_omegaSetInterval_sub_le`.
* Proposition 5.3 (`main.tex:554-558`): `abs_card_sliceGoodInterval_sub_mul_le`.
* Proposition 5.4 (`main.tex:568-572`): `abs_card_allSlicesGoodInterval_sub_le_rpow`.
* Theorem 5.5 (`main.tex:586-589`): `probInterval_sub_integral_le_rpow`, `tendsto_probInterval`.
* Theorem 1.1 (`main.tex:223-228`): `main_theorem_A`, `main_theorem_A_cayleyFamily`,
  `tendsto_main_theorem_A`, `tendsto_main_theorem_A_cayleyFamily`,
  `erratum_halfShiftInterval_not_subset`, `erratum_thm1_1_const_depends_on_eps`.

## Formalization Notes

1. Lemma 5.1 (`main.tex:516-518`) omits the boundary condition $2(a_i + 1) < n$ keeping the shifted
   point inside $B_k = [0, 1/2)^k$; witnessed at $n = 3, k = 1, a_1 = 1, I = [-1, 1]$.
2. The proof of Proposition 5.2 (`main.tex:531-552`) relies on that unguarded shift and
   assumes $\delta^{(k)}$ is bounded on compact subintervals of $(-k, k)$ (false at $u = 0$ for
   $k = 2$). The statement itself holds unconditionally and is proved here directly via
   downward-closed coordinate boxes.
3. The statement $[c, d] \subseteq [-k, k]$ in Theorem 1.1 (`main.tex:224`) and Section 3
   (`main.tex:305-309`) fails when $r \ge 3$ is odd and $a < 1 - r$ (e.g., $r = 3, J = [-3, 3]$
   gives $[c, d] = [-2, 1]$). The main asymptotic remains valid for all $a \le b$ because
   $\mathrm{Vol}(B_k([c, d])) = 2^{-k} \int_c^d \delta^{(k)}(u)\,du$ holds globally.
4. Theorem 1.1 (`main.tex:223-228`) adds the non-emptiness guard $r \le n$ (equivalently
   $k \le (n - 1) / 2$ for odd $n$ and $n > 1$, as in `main.tex:214, 323`) so that the height-$n$
   slice of $\mathcal{F}_r$ is nonempty and the spectral ratio has positive denominator.
5. Theorem 1.1 (`main.tex:227`) asserts that the implicit constant in $O_r(n^{-1 + \epsilon})$
   depends only on $r$ (inheriting the omitted $\epsilon$-dependence in $d(n) = O(n^\epsilon)$ at
   `main.tex:386`). That $\epsilon$-uniformity fails already for $r = 2$ and $J = [0, 2]$ along
   $n = 5^t$ (`erratum_thm1_1_const_depends_on_eps`), so `main_theorem_A` and
   `main_theorem_A_cayleyFamily` state $C = C(r, \epsilon) > 0$.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal Graph Topology

namespace Papers.arxiv_2303_11822

/-! ### 1. Shift Lemma (Lemma 5.1) and Boundary Guard -/

section ShiftLemma

/-- Shifting each lattice coordinate by `1 / n` shifts `∑ i, cos(2π a_i / n)` by at most
`2π k / n`. -/
theorem cos_sum_shift_mem_Icc {n k : ℕ} (hn : 1 ≤ n) (a : Fin k → ℕ) {c d : ℝ}
    (ha : (∑ i : Fin k, Real.cos (2 * Real.pi * ((a i : ℝ) / (n : ℝ)))) ∈ Set.Icc c d) :
    (∑ i : Fin k, Real.cos (2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ)))) ∈
      Set.Icc (c - 2 * Real.pi * (k : ℝ) / (n : ℝ)) (d + 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff_i : ∀ i : Fin k,
      |Real.cos (2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ))) -
          Real.cos (2 * Real.pi * ((a i : ℝ) / (n : ℝ)))| ≤
        2 * Real.pi / (n : ℝ) := fun i ↦ by
    have hstep := Real.abs_cos_sub_cos_le
      (2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ)))
      (2 * Real.pi * ((a i : ℝ) / (n : ℝ)))
    have harg :
        2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ)) -
          2 * Real.pi * ((a i : ℝ) / (n : ℝ)) = 2 * Real.pi / (n : ℝ) := by
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [harg, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hn_pos.le)] at hstep
    exact hstep
  have hdiff_sum :
      |(∑ i : Fin k, Real.cos (2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ)))) -
          (∑ i : Fin k, Real.cos (2 * Real.pi * ((a i : ℝ) / (n : ℝ))))| ≤
        2 * Real.pi * (k : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin k,
            (Real.cos (2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ))) -
              Real.cos (2 * Real.pi * ((a i : ℝ) / (n : ℝ))))|
        ≤ ∑ i : Fin k,
            |Real.cos (2 * Real.pi * (((a i + 1 : ℕ) : ℝ) / (n : ℝ))) -
              Real.cos (2 * Real.pi * ((a i : ℝ) / (n : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (2 * Real.pi / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hdiff_i i
      _ = 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  rw [Set.mem_Icc] at ha ⊢
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_sum
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- If `(a_i / n)` lies in `B_k([c, d])` and satisfies the interior guard `2 * (a_i + 1) < n`
for all `i`, then `((a_i + 1) / n)` lies in `B_k([c - 2π k / n, d + 2π k / n])`. -/
theorem shift_mem_halfBoxInterval {n k : ℕ} (hn : 1 ≤ n) {a : Fin k → ℕ}
    (hbound : ∀ i : Fin k, 2 * (a i + 1) < n) {c d : ℝ}
    (ha : latticeScale n k a ∈ halfBoxInterval k (Set.Icc c d)) :
    latticeScale n k (fun i ↦ a i + 1) ∈
      halfBoxInterval k (Set.Icc (c - 2 * Real.pi * (k : ℝ) / (n : ℝ))
        (d + 2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mem_halfBoxInterval_iff] at ha ⊢
  refine ⟨(mem_halfBox_iff k _).mpr fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [latticeScale_def]
    positivity
  · simp only [latticeScale_def]
    rw [div_lt_iff₀ hn_pos]
    have hlt : (2 * (a i + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hbound i
    linarith
  · simp only [latticeScale_def] at ha ⊢
    exact cos_sum_shift_mem_Icc hn a ha.2

end ShiftLemma

/-! ### 2. Lattice Point Counting in Half-Boxes (Proposition 5.2) -/

section LatticePointCounting

private lemma volume_pi_Ico_eq {n k : ℕ} (hn : 1 ≤ n) (f g : Fin k → ℝ)
    (hdiff : ∀ i : Fin k, g i - f i = 1 / (n : ℝ)) :
    volume (Set.univ.pi fun i : Fin k ↦ Set.Ico (f i) (g i)) = ((n : ℝ≥0∞)⁻¹) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [volume_pi_pi]
  have hterm : ∀ i : Fin k, volume (Set.Ico (f i) (g i)) = (n : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [Real.volume_Ico, hdiff i, one_div, ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_natCast]
  simp_rw [hterm, Finset.prod_const, Finset.card_fin]

private lemma card_latticeNatTuples_exists_zero_le (n k : ℕ) :
    ((latticeNatTuples n k).filter fun b ↦ ∃ i : Fin k, b i = 0).card ≤ k * n ^ (k - 1) := by
  classical
  rcases k with _ | r
  · have hemp : (latticeNatTuples n 0).filter (fun b ↦ ∃ i : Fin 0, b i = 0) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨i, _⟩
      exact Fin.elim0 i
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · simp only [Nat.add_sub_cancel]
    let f : (Fin (r + 1) → ℕ) → Fin (r + 1) × (Fin r → ℕ) := fun b ↦
      if h : ∃ i : Fin (r + 1), b i = 0 then
        let i := Classical.choose h
        (i, fun t ↦ b (i.succAbove t))
      else (0, fun t ↦ b ((0 : Fin (r + 1)).succAbove t))
    let dom := (Finset.univ : Finset (Fin (r + 1))) ×ˢ latticeNatTuples n r
    have hinj :
        ((latticeNatTuples n (r + 1)).filter fun b ↦ ∃ i : Fin (r + 1), b i = 0).card ≤
          dom.card := by
      refine Finset.card_le_card_of_injOn f (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
      · obtain ⟨hbL, hex⟩ := Finset.mem_filter.mp hb
        rw [mem_latticeNatTuples_iff] at hbL
        simp only [f, hex, ↓reduceDIte, Finset.mem_coe, dom, Finset.mem_product,
          Finset.mem_univ, true_and, mem_latticeNatTuples_iff]
        intro t
        exact hbL _
      · obtain ⟨_, hex₁⟩ := Finset.mem_filter.mp hb₁
        obtain ⟨_, hex₂⟩ := Finset.mem_filter.mp hb₂
        simp only [f, hex₁, hex₂, ↓reduceDIte] at heq
        have hi : Classical.choose hex₁ = Classical.choose hex₂ := congrArg Prod.fst heq
        have hrest : (fun t : Fin r ↦ b₁ ((Classical.choose hex₁).succAbove t)) =
            fun t : Fin r ↦ b₂ ((Classical.choose hex₂).succAbove t) := congrArg Prod.snd heq
        ext s
        rcases eq_or_ne s (Classical.choose hex₁) with rfl | hs
        · rw [Classical.choose_spec hex₁, hi, Classical.choose_spec hex₂]
        · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hs
          have hts := congrFun hrest t
          rw [← ht]
          simpa [hi] using hts
    calc ((latticeNatTuples n (r + 1)).filter fun b ↦ ∃ i : Fin (r + 1), b i = 0).card
        ≤ dom.card := hinj
      _ = (r + 1) * (latticeNatTuples n r).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ (r + 1) * n ^ r := Nat.mul_le_mul_left _ (card_latticeNatTuples_le n r)

private lemma downward_closed_lattice_count_bounds {n k : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin k → ℝ)} (hU_sub : U ⊆ halfBox k) (_hU_meas : MeasurableSet U)
    (hU_down : ∀ ⦃x y : Fin k → ℝ⦄, x ∈ U → (∀ i : Fin k, 0 ≤ y i ∧ y i ≤ x i) → y ∈ U) :
    let S :=
      let _ := Classical.decPred fun b : Fin k → ℕ ↦ latticeScale n k b ∈ U
      (latticeNatTuples n k).filter fun b ↦ latticeScale n k b ∈ U
    (0 : ℝ) ≤ (S.card : ℝ) - (n : ℝ) ^ k * volume.real U ∧
      (S.card : ℝ) - (n : ℝ) ^ k * volume.real U ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hU_fin : volume U ≠ ⊤ :=
    ne_of_lt (((measure_mono hU_sub).trans_eq (volume_halfBox_enn k)).trans_lt
      (ENNReal.pow_lt_top (by simp)))
  let S := (latticeNatTuples n k).filter fun b ↦ latticeScale n k b ∈ U
  let posBox : (Fin k → ℕ) → Set (Fin k → ℝ) := fun b ↦
    Set.univ.pi fun i : Fin k ↦ Set.Ico ((b i : ℝ) / (n : ℝ)) (((b i : ℝ) + 1) / (n : ℝ))
  have hU_cover : U ⊆ ⋃ b ∈ S, posBox b := by
    intro x hx
    have hx_box := (mem_halfBox_iff k x).mp (hU_sub hx)
    let b : Fin k → ℕ := fun i ↦ ⌊(n : ℝ) * x i⌋.toNat
    have hb_coe : ∀ i : Fin k, (b i : ℝ) = (⌊(n : ℝ) * x i⌋ : ℝ) := fun i ↦ by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hn_pos.le (hx_box i).1))
    have hb_bounds : ∀ i : Fin k,
        (b i : ℝ) ≤ (n : ℝ) * x i ∧ (n : ℝ) * x i < (b i : ℝ) + 1 := fun i ↦ by
      rw [hb_coe i]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hb_tup : b ∈ latticeNatTuples n k := (mem_latticeNatTuples_iff n k b).mpr fun i ↦ by
      exact_mod_cast (by nlinarith [(hb_bounds i).1, (hx_box i).2] : 2 * (b i : ℝ) < n)
    have hb_memU : latticeScale n k b ∈ U := hU_down hx fun i ↦
      ⟨by simp only [latticeScale_def]; positivity,
       by rw [latticeScale_def, div_le_iff₀ hn_pos, mul_comm]; exact (hb_bounds i).1⟩
    refine Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_tup, hb_memU⟩, ?_⟩
    simp only [posBox, Set.mem_univ_pi, Set.mem_Ico]
    exact fun i ↦ ⟨(div_le_iff₀ hn_pos).mpr (by linarith [(hb_bounds i).1]),
      (lt_div_iff₀ hn_pos).mpr (by linarith [(hb_bounds i).2])⟩
  have hvol_posBox : ∀ b : Fin k → ℕ, volume (posBox b) = ((n : ℝ≥0∞)⁻¹) ^ k := fun _ ↦
    volume_pi_Ico_eq hn _ _ fun _ ↦ by ring
  have hle_enn : volume U ≤ (S.card : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹) ^ k := by
    calc volume U ≤ volume (⋃ b ∈ S, posBox b) := measure_mono hU_cover
      _ ≤ ∑ b ∈ S, volume (posBox b) := measure_biUnion_finset_le S posBox
      _ = (S.card : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹) ^ k := by
          simp_rw [hvol_posBox, Finset.sum_const, nsmul_eq_mul]
  have hupper_vol : (n : ℝ) ^ k * volume.real U ≤ (S.card : ℝ) := by
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (by simp [show n ≠ 0 by omega]))) hle_enn
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at htoReal
    calc (n : ℝ) ^ k * volume.real U
        ≤ (n : ℝ) ^ k * ((S.card : ℝ) * (n : ℝ)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left htoReal (by positivity)
      _ = (S.card : ℝ) * ((n : ℝ) * (n : ℝ)⁻¹) ^ k := by rw [mul_pow]; ring
      _ = (S.card : ℝ) := by rw [mul_inv_cancel₀ hn_pos.ne', one_pow, mul_one]
  let S_pos := S.filter fun b ↦ ∀ i : Fin k, 1 ≤ b i
  let negBox : (Fin k → ℕ) → Set (Fin k → ℝ) := fun b ↦
    Set.univ.pi fun i : Fin k ↦ Set.Ico (((b i : ℝ) - 1) / (n : ℝ)) ((b i : ℝ) / (n : ℝ))
  have hneg_sub : ∀ b ∈ S_pos, negBox b ⊆ U := fun b hb y hy ↦ by
    obtain ⟨hbS, hb_pos⟩ := Finset.mem_filter.mp hb
    simp only [negBox, Set.mem_univ_pi, Set.mem_Ico] at hy
    refine hU_down (Finset.mem_filter.mp hbS).2 fun i ↦
      ⟨?_, by rw [latticeScale_def]; exact (hy i).2.le⟩
    exact (div_nonneg (by linarith [show (1 : ℝ) ≤ (b i : ℝ) by exact_mod_cast hb_pos i])
      hn_pos.le).trans (hy i).1
  have hneg_disj : (S_pos : Set (Fin k → ℕ)).PairwiseDisjoint negBox := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, negBox, Set.mem_univ_pi,
      Set.mem_Ico]
    rintro ⟨hy1, hy2⟩
    refine hne (funext fun i ↦ ?_)
    have hi1 := (div_le_iff₀ hn_pos).mp (hy1 i).1
    have hi1' := (lt_div_iff₀ hn_pos).mp (hy1 i).2
    have hi2 := (div_le_iff₀ hn_pos).mp (hy2 i).1
    have hi2' := (lt_div_iff₀ hn_pos).mp (hy2 i).2
    have h1 : b₁ i < b₂ i + 1 := by exact_mod_cast (by linarith : (b₁ i : ℝ) < (b₂ i : ℝ) + 1)
    have h2 : b₂ i < b₁ i + 1 := by exact_mod_cast (by linarith : (b₂ i : ℝ) < (b₁ i : ℝ) + 1)
    omega
  have hge_enn : (S_pos.card : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹) ^ k ≤ volume U := by
    have hvol : ∀ b : Fin k → ℕ, volume (negBox b) = ((n : ℝ≥0∞)⁻¹) ^ k := fun _ ↦
      volume_pi_Ico_eq hn _ _ fun _ ↦ by ring
    calc (S_pos.card : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹) ^ k
        = ∑ b ∈ S_pos, volume (negBox b) := by
          simp_rw [hvol, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ b ∈ S_pos, negBox b) :=
          (measure_biUnion_finset hneg_disj fun _ _ ↦
            MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).symm
      _ ≤ volume U := measure_mono (Set.iUnion₂_subset hneg_sub)
  have hlower_pos : (S_pos.card : ℝ) ≤ (n : ℝ) ^ k * volume.real U := by
    have htoReal := ENNReal.toReal_mono hU_fin hge_enn
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at htoReal
    calc (S_pos.card : ℝ)
        = (n : ℝ) ^ k * ((S_pos.card : ℝ) * (n : ℝ)⁻¹ ^ k) := by
          rw [← mul_assoc, mul_comm ((n : ℝ) ^ k) (S_pos.card : ℝ), mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hn_pos.ne', one_pow, mul_one]
      _ ≤ (n : ℝ) ^ k * volume.real U := mul_le_mul_of_nonneg_left htoReal (by positivity)
  have hcard_split : S.card ≤ S_pos.card + k * n ^ (k - 1) := by
    have hsub : S \ S_pos ⊆ (latticeNatTuples n k).filter fun b ↦ ∃ i : Fin k, b i = 0 := by
      intro b hb
      obtain ⟨hbS, hb_not⟩ := Finset.mem_sdiff.mp hb
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbS).1, ?_⟩
      by_contra hno; push Not at hno
      exact hb_not (Finset.mem_filter.mpr ⟨hbS, fun i ↦ Nat.pos_of_ne_zero (hno i)⟩)
    have hsplit : (S \ S_pos).card + S_pos.card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsdiff_le := (Finset.card_le_card hsub).trans (card_latticeNatTuples_exists_zero_le n k)
    omega
  have hcard_splitR : (S.card : ℝ) ≤ (S_pos.card : ℝ) + (k : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast hcard_split
  exact ⟨by linarith, by linarith⟩

private lemma card_omegaSet_filter_eq_lattice {n k : ℕ} (hn : 1 ≤ n) (U : Set (Fin k → ℝ)) :
    let _ := Classical.decPred (· ∈ U)
    ((omegaSet n k).filter (· ∈ U)).card =
      ((latticeNatTuples n k).filter fun b ↦ latticeScale n k b ∈ U).card := by
  classical
  refine (Finset.card_bij (fun b _ ↦ latticeScale n k b) (fun b hb ↦ ?_)
    (fun b₁ _ b₂ _ heq ↦ latticeScale_injective hn k heq) (fun x hx ↦ ?_)).symm
  · obtain ⟨hbL, hbU⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨by rw [omegaSet_def]; exact Finset.mem_image_of_mem _ hbL, hbU⟩
  · obtain ⟨hx_om, hxU⟩ := Finset.mem_filter.mp hx
    rw [omegaSet_def, Finset.mem_image] at hx_om
    obtain ⟨b, hbL, rfl⟩ := hx_om
    exact ⟨b, Finset.mem_filter.mpr ⟨hbL, hxU⟩, rfl⟩

private lemma halfBoxInterval_downward_closed (k : ℕ) {T : Set ℝ}
    (hT : ∀ ⦃u v : ℝ⦄, u ∈ T → u ≤ v → v ∈ T) ⦃x y : Fin k → ℝ⦄
    (hx : x ∈ halfBoxInterval k T) (hy : ∀ i : Fin k, 0 ≤ y i ∧ y i ≤ x i) :
    y ∈ halfBoxInterval k T := by
  rw [mem_halfBoxInterval_iff, mem_halfBox_iff] at hx ⊢
  refine ⟨fun i ↦ ⟨(hy i).1, (hy i).2.trans_lt (hx.1 i).2⟩, hT hx.2 ?_⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hy_mem : 2 * Real.pi * y i ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (hy i).1,
      by nlinarith [(hy i).2, (hx.1 i).2, Real.pi_pos]⟩
  have hx_mem : 2 * Real.pi * x i ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (hx.1 i).1,
      by nlinarith [(hx.1 i).2, Real.pi_pos]⟩
  exact Real.antitoneOn_cos hy_mem hx_mem (by nlinarith [(hy i).2, Real.pi_pos])

private lemma abs_card_omegaSetInterval_upper_bounds {n k : ℕ} (hn : 1 ≤ n) {T : Set ℝ}
    (hT_meas : MeasurableSet T) (hT_up : ∀ ⦃u v : ℝ⦄, u ∈ T → u ≤ v → v ∈ T) :
    (0 : ℝ) ≤ ((omegaSetInterval n k T).card : ℝ) -
        (n : ℝ) ^ k * volume.real (halfBoxInterval k T) ∧
      ((omegaSetInterval n k T).card : ℝ) -
        (n : ℝ) ^ k * volume.real (halfBoxInterval k T) ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) := by
  classical
  have hcard : (omegaSetInterval n k T).card =
      ((latticeNatTuples n k).filter fun b ↦ latticeScale n k b ∈ halfBoxInterval k T).card := by
    rw [← card_omegaSet_filter_eq_lattice hn (halfBoxInterval k T)]
    congr 1
    ext x
    simp only [Finset.mem_filter, mem_omegaSetInterval_iff, mem_halfBoxInterval_iff]
    exact ⟨fun ⟨hx, hsum⟩ ↦ ⟨hx, omegaSet_subset_halfBox n k hx, hsum⟩,
      fun ⟨hx, _, hsum⟩ ↦ ⟨hx, hsum⟩⟩
  rw [hcard]
  exact downward_closed_lattice_count_bounds hn (halfBoxInterval_subset_halfBox k T)
    (measurableSet_halfBoxInterval k hT_meas) (halfBoxInterval_downward_closed k hT_up)

/-- For every `1 ≤ n`, `k : ℕ`, and `c d : ℝ`,
`|#Ω_n([c, d]) - n^k * Vol(B_k([c, d]))| ≤ k * n^(k - 1)`. -/
theorem abs_card_omegaSetInterval_sub_le {n k : ℕ} (hn : 1 ≤ n) (c d : ℝ) :
    |((omegaSetInterval n k (Set.Icc c d)).card : ℝ) -
        (n : ℝ) ^ k * volume.real (halfBoxInterval k (Set.Icc c d))| ≤
      (k : ℝ) * (n : ℝ) ^ (k - 1) := by
  classical
  by_cases hcd : c ≤ d
  · have hIcc_eq : Set.Icc c d = Set.Ici c \ Set.Ioi d := by
      ext u; simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, not_lt]
    have hbox_sub : halfBoxInterval k (Set.Ioi d) ⊆ halfBoxInterval k (Set.Ici c) :=
      halfBoxInterval_mono k fun _ hu ↦ hcd.trans hu.le
    have hbox_eq :
        halfBoxInterval k (Set.Icc c d) =
          halfBoxInterval k (Set.Ici c) \ halfBoxInterval k (Set.Ioi d) := by
      ext x
      simp only [mem_halfBoxInterval_iff, hIcc_eq, Set.mem_sdiff]
      tauto
    have hom_sub : omegaSetInterval n k (Set.Ioi d) ⊆ omegaSetInterval n k (Set.Ici c) := by
      intro x hx
      rw [mem_omegaSetInterval_iff] at hx ⊢
      exact ⟨hx.1, hcd.trans hx.2.le⟩
    have hom_eq :
        omegaSetInterval n k (Set.Icc c d) =
          omegaSetInterval n k (Set.Ici c) \ omegaSetInterval n k (Set.Ioi d) := by
      ext x
      simp only [mem_omegaSetInterval_iff, Finset.mem_sdiff, hIcc_eq, Set.mem_sdiff]
      tauto
    have hfin1 : volume (halfBoxInterval k (Set.Ici c)) ≠ ⊤ :=
      ne_of_lt (((measure_mono (halfBoxInterval_subset_halfBox k _)).trans_eq
        (volume_halfBox_enn k)).trans_lt (ENNReal.pow_lt_top (by simp)))
    have hvol_diff :
        volume.real (halfBoxInterval k (Set.Icc c d)) =
          volume.real (halfBoxInterval k (Set.Ici c)) -
            volume.real (halfBoxInterval k (Set.Ioi d)) := by
      rw [hbox_eq,
        measureReal_sdiff hbox_sub (measurableSet_halfBoxInterval k measurableSet_Ioi) hfin1]
    have hcard_diff :
        ((omegaSetInterval n k (Set.Icc c d)).card : ℝ) =
          ((omegaSetInterval n k (Set.Ici c)).card : ℝ) -
            ((omegaSetInterval n k (Set.Ioi d)).card : ℝ) := by
      rw [hom_eq, Finset.card_sdiff_of_subset hom_sub, Nat.cast_sub (Finset.card_le_card hom_sub)]
    have hbd1 := abs_card_omegaSetInterval_upper_bounds hn (k := k) (measurableSet_Ici (a := c))
      fun _ _ hu huv ↦ hu.trans huv
    have hbd2 := abs_card_omegaSetInterval_upper_bounds hn (k := k) (measurableSet_Ioi (a := d))
      fun _ _ hu huv ↦ hu.trans_le huv
    rw [hcard_diff, hvol_diff, mul_sub, abs_le]
    exact ⟨by linarith [hbd1.1, hbd2.2], by linarith [hbd1.2, hbd2.1]⟩
  · have hemp : Set.Icc c d = ∅ := Set.Icc_eq_empty hcd
    rw [show omegaSetInterval n k (Set.Icc c d) = ∅ by ext; simp [mem_omegaSetInterval_iff, hemp],
      show halfBoxInterval k (Set.Icc c d) = ∅ by ext; simp [mem_halfBoxInterval_iff, hemp],
      Finset.card_empty, Nat.cast_zero, measureReal_empty, mul_zero, sub_zero, abs_zero]
    positivity

end LatticePointCounting

/-! ### 3. Slice and All-Slice Cosine-Sum Asymptotics (Propositions 5.3 and 5.4) -/

section AverageSliceBounds

private lemma succ_pow_sub_pow_le {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ k - (n : ℝ) ^ k ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1) := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgeom := geom_sum₂_mul ((n : ℝ) + 1) (n : ℝ) k
  have hsub1 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
  rw [hsub1, mul_one] at hgeom
  rw [← hgeom]
  calc ∑ i ∈ Finset.range k, ((n : ℝ) + 1) ^ i * (n : ℝ) ^ (k - 1 - i)
      ≤ ∑ i ∈ Finset.range k, (2 * (n : ℝ)) ^ i * (2 * (n : ℝ)) ^ (k - 1 - i) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = ∑ _i ∈ Finset.range k, (2 * (n : ℝ)) ^ (k - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega]
    _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
        ring

/-- For `1 ≤ k`, odd `n`, `m : ℕ`, and `c d₀ : ℝ`,
`|#S_I'(n, k, m) - #S'(n, k, m) * 2^k * Vol(B_k(I))| ≤ (2 * k^2 + 2 * k) * gcd m n * n^(k - 1)`
where `I = [c, d₀]`. -/
theorem abs_card_sliceGoodInterval_sub_mul_le {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n)
    (c d₀ : ℝ) :
    |((sliceGoodInterval n k m (Set.Icc c d₀)).card : ℝ) -
        ((sliceGood n k m).card : ℝ) * (2 : ℝ) ^ k *
          volume.real (halfBoxInterval k (Set.Icc c d₀))| ≤
      (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) * (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1) := by
  let I := Set.Icc c d₀
  rcases eq_or_ne m 0 with rfl | hm0
  · have hemp : sliceGoodInterval n k 0 I = ∅ := by
      ext a
      simp [mem_sliceGoodInterval_iff]
    rw [hemp, sliceGood_zero, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, sub_zero,
      abs_zero]
    positivity
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let d := Nat.gcd m n
    let n₁ := n / d
    have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
    have hdn_eq : (d : ℝ) * (n₁ : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
    have hdk_n1 : (d : ℝ) ^ k * (n₁ : ℝ) ^ (k - 1) = (d : ℝ) * (n : ℝ) ^ (k - 1) := by
      calc (d : ℝ) ^ k * (n₁ : ℝ) ^ (k - 1)
          = (d : ℝ) ^ ((k - 1) + 1) * (n₁ : ℝ) ^ (k - 1) := by
            rw [Nat.sub_add_cancel hk]
        _ = (d : ℝ) * ((d : ℝ) ^ (k - 1) * (n₁ : ℝ) ^ (k - 1)) := by rw [pow_succ']; ring
        _ = (d : ℝ) * ((d : ℝ) * (n₁ : ℝ)) ^ (k - 1) := by rw [← mul_pow]
        _ = (d : ℝ) * (n : ℝ) ^ (k - 1) := by rw [hdn_eq]
    have hfact_ge : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hvol_le : (2 : ℝ) ^ k * volume.real (halfBoxInterval k I) ≤ 1 := by
      have hv := volume_real_halfBoxInterval_le k I
      calc (2 : ℝ) ^ k * volume.real (halfBoxInterval k I)
          ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k := (mul_pow _ _ _).symm
        _ = 1 := by norm_num
    have h1 : |((sliceGoodInterval n k m I).card : ℝ) -
        (d : ℝ) ^ k * ((omegaSetInterval n₁ k I).card : ℝ) / (k.factorial : ℝ)| ≤
        (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) :=
      abs_card_sliceGoodInterval_sub_le hk hodd hm I
    have h2 : |(d : ℝ) ^ k * ((omegaSetInterval n₁ k I).card : ℝ) / (k.factorial : ℝ) -
        (d : ℝ) ^ k * (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I) / (k.factorial : ℝ)| ≤
        (k : ℝ) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
      have hdiff2 :
          (d : ℝ) ^ k * ((omegaSetInterval n₁ k I).card : ℝ) / (k.factorial : ℝ) -
            (d : ℝ) ^ k * (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I) / (k.factorial : ℝ) =
          ((d : ℝ) ^ k / (k.factorial : ℝ)) *
            (((omegaSetInterval n₁ k I).card : ℝ) -
              (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I)) := by ring
      rw [hdiff2, abs_mul, abs_of_nonneg (by positivity)]
      calc ((d : ℝ) ^ k / (k.factorial : ℝ)) *
            |((omegaSetInterval n₁ k I).card : ℝ) -
              (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I)|
          ≤ (d : ℝ) ^ k * ((k : ℝ) * (n₁ : ℝ) ^ (k - 1)) :=
            mul_le_mul (div_le_self (by positivity) hfact_ge)
              (abs_card_omegaSetInterval_sub_le hodd_n₁.pos c d₀) (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * ((d : ℝ) ^ k * (n₁ : ℝ) ^ (k - 1)) := by ring
        _ = (k : ℝ) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by rw [hdk_n1]; ring
    have hom_eq : ((omegaSet n₁ k).card : ℝ) * (2 : ℝ) ^ k = ((n₁ : ℝ) + 1) ^ k := by
      rw [card_omegaSet_odd hodd_n₁ k, Nat.cast_pow, ← mul_pow]
      have hhalf : (((n₁ + 1) / 2 : ℕ) : ℝ) * 2 = (n₁ : ℝ) + 1 := by
        obtain ⟨t, ht⟩ := hodd_n₁
        have hdiv : (n₁ + 1) / 2 = t + 1 := by omega
        rw [hdiv, ht]
        push_cast
        ring
      rw [hhalf]
    have h3 : |(d : ℝ) ^ k * (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I) / (k.factorial : ℝ) -
        (d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) * ((2 : ℝ) ^ k *
          volume.real (halfBoxInterval k I)) / (k.factorial : ℝ)| ≤
        (k : ℝ) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
      have hdiff3 :
          (d : ℝ) ^ k * (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I) / (k.factorial : ℝ) -
            (d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) * ((2 : ℝ) ^ k *
              volume.real (halfBoxInterval k I)) / (k.factorial : ℝ) =
          -((d : ℝ) ^ k / (k.factorial : ℝ)) * volume.real (halfBoxInterval k I) *
            (((n₁ : ℝ) + 1) ^ k - (n₁ : ℝ) ^ k) := by
        rw [← hom_eq]
        ring
      rw [hdiff3, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg measureReal_nonneg]
      have hdiff_nonneg : 0 ≤ ((n₁ : ℝ) + 1) ^ k - (n₁ : ℝ) ^ k := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n₁) (by linarith : (n₁ : ℝ) ≤ n₁ + 1) k
        linarith
      have htwo : (2 : ℝ) ^ (k - 1) * (2 : ℝ)⁻¹ ^ k = 1 / 2 := by
        have hinv : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hinv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, one_div]
      rw [abs_of_nonneg hdiff_nonneg]
      calc ((d : ℝ) ^ k / (k.factorial : ℝ)) * volume.real (halfBoxInterval k I) *
            (((n₁ : ℝ) + 1) ^ k - (n₁ : ℝ) ^ k)
          ≤ (d : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k *
              ((k : ℝ) * (2 : ℝ) ^ (k - 1) * (n₁ : ℝ) ^ (k - 1)) := by
            refine mul_le_mul (mul_le_mul (div_le_self (by positivity) hfact_ge)
              (volume_real_halfBoxInterval_le k I) measureReal_nonneg (by positivity))
              (succ_pow_sub_pow_le hk hodd_n₁.pos) hdiff_nonneg (by positivity)
        _ = (k : ℝ) * ((2 : ℝ) ^ (k - 1) * (2 : ℝ)⁻¹ ^ k) *
              ((d : ℝ) ^ k * (n₁ : ℝ) ^ (k - 1)) := by ring
        _ = (k : ℝ) * (1 / 2 : ℝ) * ((d : ℝ) * (n : ℝ) ^ (k - 1)) := by rw [htwo, hdk_n1]
        _ ≤ (k : ℝ) * 1 * ((d : ℝ) * (n : ℝ) ^ (k - 1)) := by
            have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
            gcongr
            norm_num
        _ = (k : ℝ) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by ring
    have h4 : |(d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) * ((2 : ℝ) ^ k *
          volume.real (halfBoxInterval k I)) / (k.factorial : ℝ) -
        ((sliceGood n k m).card : ℝ) * (2 : ℝ) ^ k * volume.real (halfBoxInterval k I)| ≤
        (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
      have hdiff4 :
          (d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) * ((2 : ℝ) ^ k *
              volume.real (halfBoxInterval k I)) / (k.factorial : ℝ) -
            ((sliceGood n k m).card : ℝ) * (2 : ℝ) ^ k * volume.real (halfBoxInterval k I) =
          ((2 : ℝ) ^ k * volume.real (halfBoxInterval k I)) *
            ((d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) / (k.factorial : ℝ) -
              ((sliceGood n k m).card : ℝ)) := by ring
      rw [hdiff4, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      calc ((2 : ℝ) ^ k * volume.real (halfBoxInterval k I)) *
            |((sliceGood n k m).card : ℝ) -
              (d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) / (k.factorial : ℝ)|
          ≤ 1 * ((k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1)) :=
            mul_le_mul hvol_le (abs_card_sliceGood_sub_le hk hodd hm) (abs_nonneg _) zero_le_one
        _ = (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) := one_mul _
    linarith [h1, h2, h3, h4,
      abs_sub_le ((sliceGoodInterval n k m I).card : ℝ)
        ((d : ℝ) ^ k * ((omegaSetInterval n₁ k I).card : ℝ) / (k.factorial : ℝ))
        ((d : ℝ) ^ k * (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I) / (k.factorial : ℝ)),
      abs_sub_le ((sliceGoodInterval n k m I).card : ℝ)
        ((d : ℝ) ^ k * (n₁ : ℝ) ^ k * volume.real (halfBoxInterval k I) / (k.factorial : ℝ))
        ((d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) * ((2 : ℝ) ^ k *
          volume.real (halfBoxInterval k I)) / (k.factorial : ℝ)),
      abs_sub_le ((sliceGoodInterval n k m I).card : ℝ)
        ((d : ℝ) ^ k * ((omegaSet n₁ k).card : ℝ) * ((2 : ℝ) ^ k *
          volume.real (halfBoxInterval k I)) / (k.factorial : ℝ))
        (((sliceGood n k m).card : ℝ) * (2 : ℝ) ^ k * volume.real (halfBoxInterval k I))]

private lemma sum_Ico_gcd_le_mul_card_divisors {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) ≤ (n : ℝ) * (n.divisors.card : ℝ) := by
  have hle_Icc : ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 n, (Nat.gcd m n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦ Nat.cast_nonneg _
  have hpow1 := Nat.sum_Icc_gcd_pow_eq_sum_divisors_real n 1 hn
  simp only [pow_one] at hpow1
  have hswap : ∑ d ∈ n.divisors, (d : ℝ) * ((n / d).totient : ℝ) =
      ∑ d ∈ n.divisors, (n : ℝ) * ((d.totient : ℝ) / (d : ℝ)) := by
    rw [← Nat.sum_div_divisors n (fun d : ℕ ↦ (d : ℝ) * ((n / d).totient : ℝ))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [Nat.div_div_self hd_dvd (by omega), Nat.cast_div hd_dvd hd_ne]
    ring
  have hle_sum : ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) ≤ (n.divisors.card : ℝ) := by
    calc ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd ↦ by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
          rw [div_le_one hd_pos]
          exact_mod_cast Nat.totient_le d
      _ = (n.divisors.card : ℝ) := by simp
  calc ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 n, (Nat.gcd m n : ℝ) := hle_Icc
    _ = (n : ℝ) * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) := by
        rw [hpow1, hswap, ← Finset.mul_sum]
    _ ≤ (n : ℝ) * (n.divisors.card : ℝ) := mul_le_mul_of_nonneg_left hle_sum (by positivity)

/-- For `1 ≤ k` and `0 < ε`, there exists `C > 0` such that for all odd `n ≥ 1` and all
`c d₀ : ℝ`, `|#S_I'(n, k) - #S'(n, k) * 2^k * Vol(B_k(I))| ≤ C * n^(k + ε)` where
`I = [c, d₀]`. -/
theorem abs_card_allSlicesGoodInterval_sub_le_rpow (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Odd n → ∀ c d₀ : ℝ,
      |((allSlicesGoodInterval n k (Set.Icc c d₀)).card : ℝ) -
          ((allSlicesGood n k).card : ℝ) * (2 : ℝ) ^ k *
            volume.real (halfBoxInterval k (Set.Icc c d₀))| ≤
        C * (n : ℝ) ^ ((k : ℝ) + ε) := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  let ck : ℝ := 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ)
  have hck_pos : 0 < ck := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [ck]
    positivity
  refine ⟨ck * Cdiv, mul_pos hck_pos hCdiv_pos, fun n hn hodd c d₀ ↦ ?_⟩
  let I := Set.Icc c d₀
  have hzero_I : (sliceGoodInterval n k 0 I).card = 0 := by
    have hemp : sliceGoodInterval n k 0 I = ∅ := by
      ext a
      simp [mem_sliceGoodInterval_iff]
    rw [hemp, Finset.card_empty]
  rw [card_allSlicesGoodInterval_eq_sum, card_allSlicesGood_eq_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hn, hzero_I, sliceGood_zero, Finset.card_empty, Nat.cast_zero,
    zero_mul, zero_mul, sub_zero, zero_add]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_nk : (n : ℝ) ^ (k - 1) * (n : ℝ) = (n : ℝ) ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  calc |∑ m ∈ Finset.Ico 1 n,
          (((sliceGoodInterval n k m I).card : ℝ) -
            ((sliceGood n k m).card : ℝ) * (2 : ℝ) ^ k * volume.real (halfBoxInterval k I))|
      ≤ ∑ m ∈ Finset.Ico 1 n,
          |((sliceGoodInterval n k m I).card : ℝ) -
            ((sliceGood n k m).card : ℝ) * (2 : ℝ) ^ k * volume.real (halfBoxInterval k I)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Ico 1 n, ck * (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1) :=
        Finset.sum_le_sum fun m _ ↦ abs_card_sliceGoodInterval_sub_mul_le hk hodd c d₀
    _ = ck * (n : ℝ) ^ (k - 1) * ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ck * (n : ℝ) ^ (k - 1) * ((n : ℝ) * (n.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_gcd_le_mul_card_divisors hn) (by positivity)
    _ ≤ ck * (n : ℝ) ^ (k - 1) * ((n : ℝ) * (Cdiv * (n : ℝ) ^ ε)) := by
        gcongr
        exact hdiv n
    _ = (ck * Cdiv) * ((n : ℝ) ^ (k - 1) * (n : ℝ) * (n : ℝ) ^ ε) := by ring
    _ = (ck * Cdiv) * ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ ε) := by rw [hpow_nk, Real.rpow_natCast]
    _ = (ck * Cdiv) * (n : ℝ) ^ ((k : ℝ) + ε) := by rw [Real.rpow_add hn_pos]

end AverageSliceBounds

/-! ### 4. Main Probability and Cayley Spectrum Asymptotics (Theorem 5.5 and Theorem A) -/

section MainTheorems

/-- For fixed `1 ≤ k` and `0 < ε`, there exists `C > 0` (uniform in `c ≤ d`) such that for all
odd `n ≥ 2 * k + 1` and all `c ≤ d`,
`|Prob_{[c, d]}(n, k) - ∫ u in c..d, δ^(k)(u) du| ≤ C * n ^ (-1 + ε)`. -/
theorem probInterval_sub_integral_le_rpow (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → 2 * k + 1 ≤ n → ∀ c d : ℝ, c ≤ d →
      |probInterval n k (Set.Icc c d) - ∫ u in c..d, deltaConv k u| ≤
        C * (n : ℝ) ^ (-1 + ε) := by
  obtain ⟨Cbad, hCbad_pos, hbad⟩ := card_allSlicesBad_le_rpow k hk hε
  obtain ⟨Cgood, hCgood_pos, hgood⟩ := abs_card_allSlicesGoodInterval_sub_le_rpow k hk hε
  let D : ℝ := (3 * (k : ℝ)) ^ k * (k.factorial : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  refine ⟨(Cgood + 2 * Cbad) * D, mul_pos (by positivity) hD_pos, fun n hodd hn c d hcd ↦ ?_⟩
  let I := Set.Icc c d
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hint_eq : (2 : ℝ) ^ k * volume.real (halfBoxInterval k I) = ∫ u in c..d, deltaConv k u := by
    rw [volume_halfBoxInterval_Icc k hk hcd, ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero' ℝ)), one_mul]
  let p := ∫ u in c..d, deltaConv k u
  have hp_nonneg : 0 ≤ p := by
    dsimp only [p]
    rw [← hint_eq]
    exact mul_nonneg (by positivity) measureReal_nonneg
  have hp_le_one : p ≤ 1 := by
    dsimp only [p]
    rw [← hint_eq]
    calc (2 : ℝ) ^ k * volume.real (halfBoxInterval k I)
        ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_left (volume_real_halfBoxInterval_le k I) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hsplit_num : ((allSlicesIntervalSet n k I).card : ℝ) =
      ((allSlicesGoodInterval n k I).card : ℝ) + ((allSlicesBadInterval n k I).card : ℝ) := by
    exact_mod_cast (card_allSlicesGoodInterval_add_card_allSlicesBadInterval n k I).symm
  have hsplit_den : ((allSlices n k).card : ℝ) =
      ((allSlicesGood n k).card : ℝ) + ((allSlicesBad n k).card : ℝ) := by
    exact_mod_cast (card_allSlicesGood_add_card_allSlicesBad n k).symm
  have hdiff_num :
      |((allSlicesIntervalSet n k I).card : ℝ) - ((allSlices n k).card : ℝ) * p| ≤
        (Cgood + 2 * Cbad) * (n : ℝ) ^ ((k : ℝ) + ε) := by
    have hrew : ((allSlicesIntervalSet n k I).card : ℝ) - ((allSlices n k).card : ℝ) * p =
        (((allSlicesGoodInterval n k I).card : ℝ) - ((allSlicesGood n k).card : ℝ) * p) +
          (((allSlicesBadInterval n k I).card : ℝ) - ((allSlicesBad n k).card : ℝ) * p) := by
      rw [hsplit_num, hsplit_den]
      ring
    have hbadI_le : ((allSlicesBadInterval n k I).card : ℝ) ≤ Cbad * (n : ℝ) ^ ((k : ℝ) + ε) :=
      le_trans (by exact_mod_cast card_allSlicesBadInterval_le n k I) (hbad n hn1)
    have hbad_p_le : ((allSlicesBad n k).card : ℝ) * p ≤ Cbad * (n : ℝ) ^ ((k : ℝ) + ε) := by
      calc ((allSlicesBad n k).card : ℝ) * p
          ≤ (Cbad * (n : ℝ) ^ ((k : ℝ) + ε)) * 1 :=
            mul_le_mul (hbad n hn1) hp_le_one hp_nonneg (by positivity)
        _ = Cbad * (n : ℝ) ^ ((k : ℝ) + ε) := mul_one _
    have hgood_bd :
        |((allSlicesGoodInterval n k I).card : ℝ) - ((allSlicesGood n k).card : ℝ) * p| ≤
          Cgood * (n : ℝ) ^ ((k : ℝ) + ε) := by
      have hg := hgood n hn1 hodd c d
      dsimp only [I, p]
      simpa only [← hint_eq, mul_assoc] using hg
    rw [hrew]
    calc |(((allSlicesGoodInterval n k I).card : ℝ) - ((allSlicesGood n k).card : ℝ) * p) +
            (((allSlicesBadInterval n k I).card : ℝ) - ((allSlicesBad n k).card : ℝ) * p)|
        ≤ |((allSlicesGoodInterval n k I).card : ℝ) - ((allSlicesGood n k).card : ℝ) * p| +
            |((allSlicesBadInterval n k I).card : ℝ) - ((allSlicesBad n k).card : ℝ) * p| :=
          abs_add_le _ _
      _ ≤ Cgood * (n : ℝ) ^ ((k : ℝ) + ε) +
            (((allSlicesBadInterval n k I).card : ℝ) + ((allSlicesBad n k).card : ℝ) * p) := by
          gcongr
          rw [abs_le]
          exact ⟨by linarith [show (0 : ℝ) ≤ ((allSlicesBadInterval n k I).card : ℝ) by positivity],
            by linarith [show (0 : ℝ) ≤ ((allSlicesBad n k).card : ℝ) * p by positivity]⟩
      _ ≤ Cgood * (n : ℝ) ^ ((k : ℝ) + ε) +
            (Cbad * (n : ℝ) ^ ((k : ℝ) + ε) + Cbad * (n : ℝ) ^ ((k : ℝ) + ε)) := by gcongr
      _ = (Cgood + 2 * Cbad) * (n : ℝ) ^ ((k : ℝ) + ε) := by ring
  have hden_ge : (n : ℝ) ^ (k + 1) / D ≤ ((allSlices n k).card : ℝ) := by
    rw [card_allSlices, Nat.cast_mul, pow_succ', mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (choose_sub_one_div_two_ge hk hodd hn) hn_pos.le
  have hden_pos : (0 : ℝ) < ((allSlices n k).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hdiff_div :
      probInterval n k I - p =
        (((allSlicesIntervalSet n k I).card : ℝ) - ((allSlices n k).card : ℝ) * p) /
          ((allSlices n k).card : ℝ) := by
    rw [probInterval_def]
    field_simp [hden_pos.ne']
  change |probInterval n k I - p| ≤ _
  rw [hdiff_div, abs_div, abs_of_pos hden_pos]
  calc |((allSlicesIntervalSet n k I).card : ℝ) - ((allSlices n k).card : ℝ) * p| /
        ((allSlices n k).card : ℝ)
      ≤ ((Cgood + 2 * Cbad) * (n : ℝ) ^ ((k : ℝ) + ε)) / ((n : ℝ) ^ (k + 1) / D) :=
        div_le_div₀ (by positivity) hdiff_num (by positivity) hden_ge
    _ = ((Cgood + 2 * Cbad) * D) *
          ((n : ℝ) ^ ((k : ℝ) + ε) * ((n : ℝ) ^ ((k + 1 : ℕ) : ℝ))⁻¹) := by
        rw [Real.rpow_natCast, div_div_eq_mul_div, div_eq_mul_inv]
        ring
    _ = ((Cgood + 2 * Cbad) * D) * (n : ℝ) ^ (-1 + ε) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 2
        push_cast
        ring

/-- For `1 ≤ k` and `c ≤ d`, `Prob_{[c, d]}(n, k) → ∫ u in c..d, δ^(k)(u) du` along
odd `n → ∞`. -/
theorem tendsto_probInterval (k : ℕ) (hk : 1 ≤ k) {c d : ℝ} (hcd : c ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ probInterval n k (Set.Icc c d))
      (Filter.atTop ⊓ Filter.principal {n : ℕ | Odd n})
      (nhds (∫ u in c..d, deltaConv k u)) := by
  obtain ⟨C, _, hbd⟩ := probInterval_sub_integral_le_rpow k hk (by norm_num : (0 : ℝ) < 1 / 2)
  have hexp : (-1 + (1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  have hlim_zero :
      Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-1 + (1 / 2 : ℝ)))
        (Filter.atTop ⊓ Filter.principal {n : ℕ | Odd n}) (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have hnat : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-1 + (1 / 2 : ℝ)))
        Filter.atTop (nhds (C * 0)) := by
      simp_rw [hexp]
      exact (tendsto_const_nhds (x := C)).mul (hneg.comp tendsto_natCast_atTop_atTop)
    simpa [mul_zero] using hnat.mono_left inf_le_left
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [sub_zero] using hlim_zero.const_sub (∫ u in c..d, deltaConv k u))
    (by simpa [add_zero] using hlim_zero.const_add (∫ u in c..d, deltaConv k u)) ?_ ?_
  · refine (Filter.eventually_inf_principal.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop (2 * k + 1)] with n hn hodd
    have hle := abs_le.mp (hbd n hodd hn c d hcd)
    linarith [hle.1]
  · refine (Filter.eventually_inf_principal.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop (2 * k + 1)] with n hn hodd
    have hle := abs_le.mp (hbd n hodd hn c d hcd)
    linarith [hle.2]

/-- The finite family of undirected `r`-regular Cayley multigraphs on `ZMod n`
(`h(X) = n`). -/
@[expose, nolint defsWithUnderscore] noncomputable def cayleyFamilyAtHeight (n r : ℕ) [NeZero n] :
    Finset (Graph (ZMod n) (Sym2 (ZMod n))) :=
  let _ := Classical.decEq (Graph (ZMod n) (Sym2 (ZMod n)))
  (symmSubsets n r).attach.image fun S ↦
    cayleyGraph n S.1 ((mem_symmSubsets_iff n r S.1).mp S.2).2

/-- Definitional unfolding of `cayleyFamilyAtHeight`. -/
lemma cayleyFamilyAtHeight_def (n r : ℕ) [NeZero n] :
    cayleyFamilyAtHeight n r =
      let _ := Classical.decEq (Graph (ZMod n) (Sym2 (ZMod n)))
      (symmSubsets n r).attach.image fun S ↦
        cayleyGraph n S.1 ((mem_symmSubsets_iff n r S.1).mp S.2).2 := rfl

/-- Membership characterization for `cayleyFamilyAtHeight`. -/
@[simp, grind =]
theorem mem_cayleyFamilyAtHeight_iff (n r : ℕ) [NeZero n]
    (X : Graph (ZMod n) (Sym2 (ZMod n))) :
    X ∈ cayleyFamilyAtHeight n r ↔
      ∃ S : Finset (ZMod n), ∃ hS : ∀ s ∈ S, -s ∈ S, S.card = r ∧ X = cayleyGraph n S hS := by
  classical
  rw [cayleyFamilyAtHeight_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨S, hS_mem⟩, _, rfl⟩
    rw [mem_symmSubsets_iff] at hS_mem
    exact ⟨S, hS_mem.2, hS_mem.1, rfl⟩
  · rintro ⟨S, hS, hcard, rfl⟩
    refine ⟨⟨S, (mem_symmSubsets_iff n r S).mpr ⟨hcard, hS⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Every graph in `cayleyFamilyAtHeight n r` is `r`-regular. -/
theorem isRegularOfDegree_of_mem_cayleyFamilyAtHeight {n r : ℕ} [NeZero n]
    {X : Graph (ZMod n) (Sym2 (ZMod n))} (hX : X ∈ cayleyFamilyAtHeight n r) :
    X.IsRegularOfDegree r := by
  obtain ⟨S, hS, hcard, rfl⟩ := (mem_cayleyFamilyAtHeight_iff n r X).mp hX
  simpa [hcard] using isRegularOfDegree_cayleyGraph n S hS

/-- The number of Cayley multigraphs in `cayleyFamilyAtHeight n r` (odd `n`) equals
`((n - 1) / 2).choose (r / 2)`. -/
theorem card_cayleyFamilyAtHeight {n r : ℕ} [NeZero n] (hodd : Odd n) :
    (cayleyFamilyAtHeight n r).card = ((n - 1) / 2).choose (r / 2) := by
  classical
  rw [← card_symmSubsets (n := n) (r := r) hodd]
  refine (Finset.card_bij
    (fun (S : {S : Finset (ZMod n) // S ∈ symmSubsets n r}) _ ↦
      cayleyGraph n S.1 ((mem_symmSubsets_iff n r S.1).mp S.2).2)
    (fun S _ ↦ Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    (fun S₁ _ S₂ _ h ↦ Subtype.ext (cayleyGraph_injective h))
    (fun X hX ↦ by
      rw [cayleyFamilyAtHeight_def, Finset.mem_image] at hX
      obtain ⟨S, _, rfl⟩ := hX
      exact ⟨S, Finset.mem_attach _ _, rfl⟩)).symm.trans (Finset.card_attach)

/-- The adjacency matrix of an undirected multigraph `X` on `ZMod n` over `R`, with
`(x, y)`-entry equal to the link multiplicity `{e | X.IsLink e x y}.ncard`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def graphAdjMatrix (n : ℕ) (X : Graph (ZMod n) (Sym2 (ZMod n))) (R : Type*)
    [NatCast R] : Matrix (ZMod n) (ZMod n) R :=
  Matrix.of fun x y ↦ (Set.ncard {e | X.IsLink e x y} : R)

/-- Definitional unfolding of `graphAdjMatrix`. -/
lemma graphAdjMatrix_def (n : ℕ) (X : Graph (ZMod n) (Sym2 (ZMod n))) (R : Type*) [NatCast R] :
    graphAdjMatrix n X R = Matrix.of fun x y ↦ (Set.ncard {e | X.IsLink e x y} : R) := rfl

/-- The adjacency-matrix spectrum multiset of an undirected multigraph `X` on `ZMod n`, given by
the roots of the characteristic polynomial of `graphAdjMatrix n X ℝ` counted with
multiplicity. -/
@[expose, nolint defsWithUnderscore] noncomputable def graphSpectrum (n : ℕ) [NeZero n]
    (X : Graph (ZMod n) (Sym2 (ZMod n))) : Multiset ℝ :=
  (graphAdjMatrix n X ℝ).charpoly.roots

/-- Definitional unfolding of `graphSpectrum`. -/
lemma graphSpectrum_def (n : ℕ) [NeZero n] (X : Graph (ZMod n) (Sym2 (ZMod n))) :
    graphSpectrum n X = (graphAdjMatrix n X ℝ).charpoly.roots := rfl

/-- For every Cayley multigraph `cayleyGraph n S hS`, `graphSpectrum` agrees with
`cayleySpectrum n S`. -/
@[simp]
theorem graphSpectrum_cayleyGraph (n : ℕ) [NeZero n] (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) :
    graphSpectrum n (cayleyGraph n S hS) = cayleySpectrum n S := by
  rw [graphSpectrum_def, cayleySpectrum_def]
  have hmat : graphAdjMatrix n (cayleyGraph n S hS) ℝ = cayleyAdjMatrix n S ℝ := by
    ext x y
    exact (cayleyAdjMatrix_eq_edgeMultiplicity n S hS x y).symm
  rw [hmat]

private lemma odd_le_iff_two_mul_half_add_one_le {n r : ℕ} (hodd : Odd n) :
    r ≤ n ↔ 2 * (r / 2) + 1 ≤ n := by
  obtain ⟨t, ht⟩ := hodd
  omega

private lemma sum_cayleyFamily_eq_sum_symmSubsets {n r : ℕ} [NeZero n]
    (f : Finset (ZMod n) → ℕ) (g : Graph (ZMod n) (Sym2 (ZMod n)) → ℕ)
    (hfg : ∀ S (hS : ∀ s ∈ S, -s ∈ S), g (cayleyGraph n S hS) = f S) :
    ∑ X ∈ cayleyFamilyAtHeight n r, g X = ∑ S ∈ symmSubsets n r, f S := by
  classical
  rw [cayleyFamilyAtHeight_def, Finset.sum_image
    fun S₁ _ S₂ _ h ↦ Subtype.ext (cayleyGraph_injective h)]
  have hterm : ∀ S ∈ (symmSubsets n r).attach,
      g (cayleyGraph n S.1 ((mem_symmSubsets_iff n r S.1).mp S.2).2) = f S.1 :=
    fun S _ ↦ hfg S.1 ((mem_symmSubsets_iff n r S.1).mp S.2).2
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_attach (symmSubsets n r) f

/-- For `2 ≤ r` (`k = r / 2`) and `0 < ε`, there exists `C > 0` (uniform in `a ≤ b`) such that
for every odd `n ≥ r` (`[NeZero n]`) and every `a ≤ b`,
`|#{(S, α) | α ∈ Sp(X_S), α ∈ [a, b]} / #{(S, α) | α ∈ Sp(X_S)} - ∫_c^d δ^(k)(u) du|` is at
most `C * n^(-1 + ε)`, where `[c, d] = [a / 2, b / 2]` for even `r` and
`[(a - 1) / 2, (b - 1) / 2]` for odd `r`. -/
theorem main_theorem_A (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], Odd n → r ≤ n → ∀ a b : ℝ, a ≤ b →
      let c := if Even r then a / 2 else (a - 1) / 2
      let d := if Even r then b / 2 else (b - 1) / 2
      |((∑ S ∈ symmSubsets n r,
          ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card : ℝ) /
        (∑ S ∈ symmSubsets n r, (cayleySpectrum n S).card : ℝ)) -
        ∫ u in c..d, deltaConv (r / 2) u| ≤ C * (n : ℝ) ^ (-1 + ε) := by
  have hk : 1 ≤ r / 2 := by omega
  obtain ⟨C, hC_pos, hbd⟩ := probInterval_sub_integral_le_rpow (r / 2) hk hε
  refine ⟨C, hC_pos, fun n _ hodd hrn a b hab ↦ ?_⟩
  let c := if Even r then a / 2 else (a - 1) / 2
  let d := if Even r then b / 2 else (b - 1) / 2
  have hcd : c ≤ d := by dsimp only [c, d]; split_ifs <;> linarith
  have hI_eq : halfShiftInterval r a b = Set.Icc c d := by
    rw [halfShiftInterval_def]
    dsimp only [c, d]
    split_ifs <;> rfl
  have hnum :
      (∑ S ∈ symmSubsets n r,
          ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card) =
        (allSlicesIntervalSet n (r / 2) (halfShiftInterval r a b)).card :=
    sum_count_cayleySpectrum_filter_eq hodd a b
  have hratio :
      ((∑ S ∈ symmSubsets n r,
          ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card : ℝ) /
        (∑ S ∈ symmSubsets n r, (cayleySpectrum n S).card : ℝ)) =
      probInterval n (r / 2) (Set.Icc c d) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hnum, sum_card_cayleySpectrum_eq hodd, hI_eq,
      probInterval_def]
  rw [hratio]
  exact hbd n hodd ((odd_le_iff_two_mul_half_add_one_le hodd).mp hrn) c d hcd

/-- Spectral distribution asymptotic over the `r`-regular undirected Cayley multigraph family
`cayleyFamilyAtHeight n r` and `graphSpectrum n X`. -/
theorem main_theorem_A_cayleyFamily (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], Odd n → r ≤ n → ∀ a b : ℝ, a ≤ b →
      let c := if Even r then a / 2 else (a - 1) / 2
      let d := if Even r then b / 2 else (b - 1) / 2
      |((∑ X ∈ cayleyFamilyAtHeight n r,
          ((graphSpectrum n X).filter (fun α ↦ α ∈ Set.Icc a b)).card : ℝ) /
        (∑ X ∈ cayleyFamilyAtHeight n r, (graphSpectrum n X).card : ℝ)) -
        ∫ u in c..d, deltaConv (r / 2) u| ≤ C * (n : ℝ) ^ (-1 + ε) := by
  obtain ⟨C, hC_pos, hmain⟩ := main_theorem_A r hr hε
  refine ⟨C, hC_pos, fun n _ hodd hrn a b hab ↦ ?_⟩
  have hsum_num :
      (∑ X ∈ cayleyFamilyAtHeight n r,
          ((graphSpectrum n X).filter (fun α ↦ α ∈ Set.Icc a b)).card) =
        ∑ S ∈ symmSubsets n r, ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card :=
    sum_cayleyFamily_eq_sum_symmSubsets _ _ fun S hS ↦ by rw [graphSpectrum_cayleyGraph]
  have hsum_den :
      (∑ X ∈ cayleyFamilyAtHeight n r, (graphSpectrum n X).card) =
        ∑ S ∈ symmSubsets n r, (cayleySpectrum n S).card :=
    sum_cayleyFamily_eq_sum_symmSubsets _ _ fun S hS ↦ by rw [graphSpectrum_cayleyGraph]
  dsimp only
  rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_num, hsum_den, Nat.cast_sum, Nat.cast_sum]
  exact hmain n hodd hrn a b hab

/-- For `2 ≤ r` and `a ≤ b`, the proportion of eigenvalues in `[a, b]` across `symmSubsets n r`
converges to `∫ u in c..d, δ^(r / 2)(u) du` along odd `n : ℕ+`. -/
theorem tendsto_main_theorem_A (r : ℕ) (hr : 2 ≤ r) {a b : ℝ} (hab : a ≤ b) :
    let c := if Even r then a / 2 else (a - 1) / 2
    let d := if Even r then b / 2 else (b - 1) / 2
    Filter.Tendsto (fun n : ℕ+ ↦
        ((∑ S ∈ symmSubsets (n : ℕ) r,
            ((cayleySpectrum (n : ℕ) S).filter (fun α ↦ α ∈ Set.Icc a b)).card : ℝ) /
          (∑ S ∈ symmSubsets (n : ℕ) r, (cayleySpectrum (n : ℕ) S).card : ℝ)))
      (Filter.atTop ⊓ Filter.principal {n : ℕ+ | Odd (n : ℕ)})
      (nhds (∫ u in c..d, deltaConv (r / 2) u)) := by
  let c := if Even r then a / 2 else (a - 1) / 2
  let d := if Even r then b / 2 else (b - 1) / 2
  have hcd : c ≤ d := by dsimp only [c, d]; split_ifs <;> linarith
  have hk : 1 ≤ r / 2 := by omega
  have ht := tendsto_probInterval (r / 2) hk hcd
  have hcomp : Filter.Tendsto (fun n : ℕ+ ↦ (n : ℕ))
      (Filter.atTop ⊓ Filter.principal {n : ℕ+ | Odd (n : ℕ)})
      (Filter.atTop ⊓ Filter.principal {m : ℕ | Odd m}) := by
    refine Filter.tendsto_inf.mpr ⟨?_, ?_⟩
    · refine Filter.tendsto_atTop.mpr fun N ↦ ?_
      refine Filter.eventually_inf_principal.mpr ?_
      filter_upwards [Filter.eventually_ge_atTop ⟨max N 1, by positivity⟩] with n hn _
      exact le_trans (le_max_left N 1) hn
    · exact Filter.tendsto_principal.mpr (Filter.eventually_inf_principal.mpr
        (Filter.Eventually.of_forall fun _ h ↦ h))
  refine (ht.comp hcomp).congr' ?_
  refine Filter.eventually_inf_principal.mpr ?_
  filter_upwards with n hodd
  have hI_eq : halfShiftInterval r a b = Set.Icc c d := by
    rw [halfShiftInterval_def]
    dsimp only [c, d]
    split_ifs <;> rfl
  have hnum :
      (∑ S ∈ symmSubsets (n : ℕ) r,
          ((cayleySpectrum (n : ℕ) S).filter (fun α ↦ α ∈ Set.Icc a b)).card) =
        (allSlicesIntervalSet (n : ℕ) (r / 2) (halfShiftInterval r a b)).card :=
    sum_count_cayleySpectrum_filter_eq hodd a b
  simp only [Function.comp_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum, hnum, sum_card_cayleySpectrum_eq hodd, hI_eq,
    probInterval_def]

/-- For `2 ≤ r` and `a ≤ b`, the proportion of eigenvalues in `[a, b]` across
`cayleyFamilyAtHeight n r` converges to `∫ u in c..d, δ^(r / 2)(u) du` along odd `n : ℕ+`. -/
theorem tendsto_main_theorem_A_cayleyFamily (r : ℕ) (hr : 2 ≤ r) {a b : ℝ} (hab : a ≤ b) :
    let c := if Even r then a / 2 else (a - 1) / 2
    let d := if Even r then b / 2 else (b - 1) / 2
    Filter.Tendsto (fun n : ℕ+ ↦
        ((∑ X ∈ cayleyFamilyAtHeight (n : ℕ) r,
            ((graphSpectrum (n : ℕ) X).filter (fun α ↦ α ∈ Set.Icc a b)).card : ℝ) /
          (∑ X ∈ cayleyFamilyAtHeight (n : ℕ) r, (graphSpectrum (n : ℕ) X).card : ℝ)))
      (Filter.atTop ⊓ Filter.principal {n : ℕ+ | Odd (n : ℕ)})
      (nhds (∫ u in c..d, deltaConv (r / 2) u)) := by
  refine (tendsto_main_theorem_A r hr hab).congr (fun n ↦ ?_)
  have hsum_num :
      (∑ X ∈ cayleyFamilyAtHeight (n : ℕ) r,
          ((graphSpectrum (n : ℕ) X).filter (fun α ↦ α ∈ Set.Icc a b)).card) =
        ∑ S ∈ symmSubsets (n : ℕ) r,
          ((cayleySpectrum (n : ℕ) S).filter (fun α ↦ α ∈ Set.Icc a b)).card :=
    sum_cayleyFamily_eq_sum_symmSubsets _ _ fun S hS ↦ by rw [graphSpectrum_cayleyGraph]
  have hsum_den :
      (∑ X ∈ cayleyFamilyAtHeight (n : ℕ) r, (graphSpectrum (n : ℕ) X).card) =
        ∑ S ∈ symmSubsets (n : ℕ) r, (cayleySpectrum (n : ℕ) S).card :=
    sum_cayleyFamily_eq_sum_symmSubsets _ _ fun S hS ↦ by rw [graphSpectrum_cayleyGraph]
  simp_rw [← Nat.cast_sum, hsum_num, hsum_den]

end MainTheorems

/-! ### 5. Section 5 / Theorem A Errata Counterexamples and Non-Vacuity Witnesses -/

section Section5ErrataAndWitnesses

/-- At `n = 3`, `k = 1`, `a = fun _ ↦ 1`, and `I = [-1, 1] ⊆ [-1, 1]`, we have `(1 / 3) ∈ B_1(I)`
while `(2 / 3) ∉ B_1([-1 - 2π/3, 1 + 2π/3])` because `2 / 3 ≥ 1 / 2`. -/
theorem erratum_lemma5_1_boundary_failure :
    let n : ℕ := 3
    let k : ℕ := 1
    let a : Fin 1 → ℕ := fun _ ↦ 1
    let I := Set.Icc (-1 : ℝ) 1
    Odd n ∧ 1 < n ∧ 1 ≤ k ∧ I ⊆ Set.Icc (-(k : ℝ)) (k : ℝ) ∧
      latticeScale n k a ∈ halfBoxInterval k I ∧
      latticeScale n k (fun i ↦ a i + 1) ∉
        halfBoxInterval k (Set.Icc (-1 - 2 * Real.pi * (k : ℝ) / (n : ℝ))
          (1 + 2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
  have hmem : latticeScale 3 1 (fun _ ↦ 1) ∈ halfBoxInterval 1 (Set.Icc (-1 : ℝ) 1) := by
    rw [mem_halfBoxInterval_iff, mem_halfBox_iff]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · simp only [latticeScale_def]; constructor <;> norm_num
    · simpa using Real.cos_mem_Icc (2 * Real.pi * latticeScale 3 1 (fun _ ↦ 1) 0)
  have hnot :
      latticeScale 3 1 (fun _ ↦ 2) ∉
        halfBoxInterval 1 (Set.Icc (-1 - 2 * Real.pi * (1 : ℕ) / (3 : ℕ))
          (1 + 2 * Real.pi * (1 : ℕ) / (3 : ℕ))) := by
    intro h
    rw [mem_halfBoxInterval_iff, mem_halfBox_iff] at h
    have hlt := (h.1 0).2
    simp only [latticeScale_def] at hlt
    norm_num at hlt
  exact ⟨⟨1, rfl⟩, by decide, le_rfl, by simp, hmem, hnot⟩

/-- When `r = 3` (`k = 1`) and `J = [-3, 3]`, the shifted interval
`halfShiftInterval 3 (-3) 3 = [-2, 1]` is not contained in `[-k, k] = [-1, 1]`, witnessed at
`-2`. -/
theorem erratum_halfShiftInterval_not_subset :
    let r : ℕ := 3
    let k := r / 2
    2 ≤ r ∧ Odd r ∧ Set.Icc (-3 : ℝ) 3 ⊆ Set.Icc (-(r : ℝ)) (r : ℝ) ∧
      ¬ (halfShiftInterval r (-3) 3 ⊆ Set.Icc (-(k : ℝ)) (k : ℝ)) := by
  refine ⟨by decide, ⟨1, rfl⟩, Set.Subset.rfl, fun hsub ↦ ?_⟩
  have hm2 : (-2 : ℝ) ∈ halfShiftInterval 3 (-3) 3 := by
    rw [halfShiftInterval_def]
    simp only [show ¬ Even 3 by decide, ↓reduceIte, Set.mem_Icc]
    norm_num
  have hbad := hsub hm2
  simp only [Set.mem_Icc] at hbad
  norm_num at hbad

private lemma integral_deltaConv_one_Icc_zero_one :
    ∫ u in (0 : ℝ)..1, deltaConv 1 u = 1 / 2 := by
  have hbox : halfBoxInterval 1 (Set.Icc (0 : ℝ) 1) =
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 4) := by
    ext x
    simp only [mem_halfBoxInterval_iff, mem_halfBox_iff, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Set.mem_Icc, Set.mem_univ_pi]
    refine ⟨fun ⟨hx, hcos⟩ i ↦ ⟨(hx i).1, by
      fin_cases i; by_contra hgt
      have hgt' : 1 / 4 < x 0 := lt_of_not_ge hgt
      have hlt_cos := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, (hx 0).1], by nlinarith [Real.pi_pos, (hx 0).2]⟩
        (by nlinarith [Real.pi_pos] : Real.pi / 2 < 2 * Real.pi * x 0)
      rw [Real.cos_pi_div_two] at hlt_cos; linarith [hcos.1]⟩, fun hx ↦
      ⟨fun i ↦ ⟨(hx i).1, by linarith [(hx i).2]⟩, ⟨by
        have hle_cos := Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, (hx 0).1], by nlinarith [Real.pi_pos, (hx 0).2]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos, (hx 0).2] : 2 * Real.pi * x 0 ≤ Real.pi / 2)
        rwa [Real.cos_pi_div_two] at hle_cos, Real.cos_le_one _⟩⟩⟩
  have hvol_real : volume.real (halfBoxInterval 1 (Set.Icc (0 : ℝ) 1)) = 1 / 4 := by
    rw [measureReal_def, hbox, volume_pi_pi]
    simp [Real.volume_Icc]
  linarith [hvol_real, volume_halfBoxInterval_Icc 1 le_rfl (c := (0 : ℝ)) (d := 1) (by norm_num)]

private lemma five_pow_mod_four (j : ℕ) : (5 ^ j) % 4 = 1 := by
  induction j with | zero => decide | succ j ih => rw [pow_succ]; omega

private lemma cos_two_pi_div_nonneg_iff {n b : ℕ} (hn : n % 4 = 1) (hb : 2 * b < n) :
    0 ≤ Real.cos (2 * Real.pi * (b : ℝ) / (n : ℝ)) ↔ b ≤ (n - 1) / 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  constructor
  · intro hcos
    by_contra hgt
    have h1 : (n : ℝ) < 4 * (b : ℝ) := by exact_mod_cast (by omega : n < 4 * b)
    have h2 : 2 * (b : ℝ) < (n : ℝ) := by exact_mod_cast hb
    have hlt_cos := Real.strictAntiOn_cos ⟨by positivity, by linarith⟩
      ⟨by positivity, ((div_lt_iff₀ hnR).mpr (by nlinarith)).le⟩
      ((lt_div_iff₀ hnR).mpr (by nlinarith) : Real.pi / 2 < 2 * Real.pi * (b : ℝ) / (n : ℝ))
    rw [Real.cos_pi_div_two] at hlt_cos; linarith
  · intro hle
    have h1 : 4 * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * b ≤ n)
    have harg : 2 * Real.pi * (b : ℝ) / (n : ℝ) ≤ Real.pi / 2 :=
      (div_le_iff₀ hnR).mpr (by nlinarith)
    have hle_cos := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
      ⟨by positivity, by linarith⟩ harg
    rwa [Real.cos_pi_div_two] at hle_cos

private lemma card_sliceIntervalSet_one_Icc_zero_one {n m : ℕ} (hodd : Odd n)
    (hm : 1 ≤ m) (hmn : m < n) (hn1_mod : (n / Nat.gcd m n) % 4 = 1) :
    4 * (sliceIntervalSet n 1 m (Set.Icc (0 : ℝ) 1)).card = n + Nat.gcd m n - 2 := by
  let I : Set ℝ := Set.Icc 0 1
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hodd.pos
  have hn_eq : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hodd_d : Odd d := hodd.of_dvd_nat (Nat.gcd_dvd_right m n)
  have hodd_n1 : Odd n₁ := odd_div_gcd hodd m
  have hn1_pos : 1 ≤ n₁ := hodd_n1.pos
  have hsg_eq : sliceGood n 1 m = orderedTuples n 1 := by
    ext a; rw [mem_sliceGood_iff]
    exact ⟨fun h ↦ h.2.1, fun ha ↦ ⟨by omega, ha, fun i j hij ↦ by omega⟩⟩
  have hsplit : (sliceIntervalSet n 1 m I).card =
      (slicePosGoodInterval n 1 m I).card + (sliceZeroGoodInterval n 1 m I).card := by
    rw [sliceIntervalSet_def, ← hsg_eq, ← sliceGoodInterval_def,
      card_slicePosGoodInterval_add_card_sliceZeroGoodInterval]
  have hpos_eq : (slicePosGoodInterval n 1 m I).card =
      d * (omegaPosDistinctIntervalSet n₁ 1 I).card := by
    have hreal := card_slicePosGoodInterval_eq_mul_omegaPosDistinctIntervalSet (k := 1) hodd hm I
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hreal
    exact_mod_cast hreal
  have hOm_eq : (omegaPosDistinctIntervalSet n₁ 1 I).card = (n₁ - 1) / 4 := by
    rw [← show (Finset.Icc 1 ((n₁ - 1) / 4)).card = (n₁ - 1) / 4 by simp]
    symm
    refine Finset.card_bij (fun b _ ↦ latticeScale n₁ 1 (fun _ ↦ b))
      (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ congrFun (latticeScale_injective hn1_pos 1 h) 0)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_Icc] at hb
      have h2b : 2 * b < n₁ := by omega
      have hb_pos : 0 < b := hb.1
      have hb_posR : (0 : ℝ) < (b : ℝ) / (n₁ : ℝ) := by positivity
      refine (mem_omegaPosDistinctIntervalSet_iff _ _ _ _).mpr
        ⟨(mem_omegaPosDistinctSet_iff _ _ _).mpr
          ⟨(mem_omegaDistinctSet_iff _ _ _).mpr ⟨(mem_omegaSet_iff hn1_pos 1 _).mpr
            ⟨(mem_halfBox_iff 1 _).mpr fun _ ↦ ⟨hb_posR.le, by
              rw [latticeScale_def, div_lt_iff₀ (by positivity)]
              linarith [show (2 : ℝ) * (b : ℝ) < n₁ by exact_mod_cast h2b]⟩,
             fun _ ↦ (b : ℤ), rfl⟩, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩,
           fun _ ↦ hb_posR⟩, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, latticeScale_def,
        I, Set.mem_Icc, ← mul_div_assoc]
      exact ⟨(cos_two_pi_div_nonneg_iff hn1_mod h2b).mpr hb.2, Real.cos_le_one _⟩
    · rw [mem_omegaPosDistinctIntervalSet_iff, mem_omegaPosDistinctSet_iff,
        mem_omegaDistinctSet_iff, mem_omegaSet_iff hn1_pos] at hx
      obtain ⟨⟨⟨⟨hx_box, a, rfl⟩, _⟩, hx_pos⟩, hx_sum⟩ := hx
      have ha0_pos : 0 < a 0 :=
        Int.cast_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp (hx_pos 0))
      have ha0_lt : 2 * a 0 < (n₁ : ℤ) := by
        have h := ((mem_halfBox_iff 1 _).mp hx_box 0).2
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n₁ : ℝ))] at h
        exact_mod_cast (by linarith : (2 : ℝ) * (a 0 : ℝ) < n₁)
      lift a 0 to ℕ using ha0_pos.le with b hb
      have hb_pos : 1 ≤ b := Nat.succ_le_of_lt (by exact_mod_cast ha0_pos)
      have h2b : 2 * b < n₁ := by exact_mod_cast ha0_lt
      have hcos : 0 ≤ Real.cos (2 * Real.pi * (b : ℝ) / (n₁ : ℝ)) := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, I,
          Set.mem_Icc] at hx_sum
        simpa [← hb, mul_div_assoc] using hx_sum.1
      refine ⟨b, Finset.mem_Icc.mpr ⟨hb_pos, (cos_two_pi_div_nonneg_iff hn1_mod h2b).mp hcos⟩, ?_⟩
      ext i; fin_cases i; simp [latticeScale_def, ← hb]
  have hzero_eq : (sliceZeroGoodInterval n 1 m I).card = (d - 1) / 2 := by
    rw [← show (Finset.Icc 1 ((d - 1) / 2)).card = (d - 1) / 2 by simp]
    symm
    refine Finset.card_bij (fun q _ _ ↦ q * n₁) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hn1_pos (congrFun h 0)) (fun a ha ↦ ?_)
    · rw [Finset.mem_Icc] at hq
      have hle_bd : q * n₁ ≤ (n - 1) / 2 := by
        have h2q : 2 * q ≤ d - 1 := by omega
        have h1 : 2 * (q * n₁) ≤ (d - 1) * n₁ := by nlinarith
        have h2 : (d - 1) * n₁ = n - n₁ := by rw [Nat.sub_mul, one_mul, hn_eq]
        omega
      refine (mem_sliceZeroGoodInterval_iff _ _ _ _ _).mpr ⟨(mem_sliceZeroGood_iff _ _ _ _).mpr
        ⟨(mem_sliceGood_iff _ _ _ _).mpr ⟨by omega, (mem_orderedTuples_iff _ _ _).mpr
          ⟨fun i j hij ↦ by omega, fun _ ↦ ⟨by nlinarith [hq.1], hle_bd⟩⟩,
          fun i j hij ↦ by omega⟩, ⟨0, ⟨q, by ring⟩⟩⟩, ?_⟩
      have harg : 2 * Real.pi * (m : ℝ) * ((q * n₁ : ℕ) : ℝ) / (n : ℝ) =
          ((m₁ * q : ℕ) : ℝ) * (2 * Real.pi) := by
        have h1 : (d : ℝ) * (n₁ : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
        have h2 : (m : ℝ) = (d : ℝ) * (m₁ : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
        push_cast; field_simp [(Nat.cast_pos.mpr hodd.pos).ne']; rw [h2, ← h1]; ring
      simp only [tauSum_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, I,
        Set.mem_Icc, harg, Real.cos_nat_mul_two_pi]
      norm_num
    · rw [mem_sliceZeroGoodInterval_iff, mem_sliceZeroGood_iff, mem_sliceGood_iff,
        mem_orderedTuples_iff] at ha
      obtain ⟨⟨⟨_, ⟨_, ha_bd⟩, _⟩, i, q, hq⟩, _⟩ := ha
      fin_cases i
      have hq' : a 0 = q * n₁ := by simpa [mul_comm] using hq
      have h2a : 2 * a 0 < n := by have := (ha_bd 0).2; omega
      have h2q : 2 * q * n₁ < d * n₁ := by rw [hq', ← hn_eq] at h2a; linarith
      refine ⟨q, Finset.mem_Icc.mpr ⟨by have := (ha_bd 0).1; nlinarith [hq'],
        by have := Nat.lt_of_mul_lt_mul_right h2q; omega⟩, ?_⟩
      ext j; fin_cases j; exact hq'.symm
  rw [hsplit, hpos_eq, hOm_eq, hzero_eq]
  obtain ⟨u, hu⟩ := hodd_d
  let q₁ := (n₁ - 1) / 4
  have hq1 : n₁ = 4 * q₁ + 1 := by have : n₁ % 4 = 1 := hn1_mod; omega
  rw [show (d - 1) / 2 = u by omega]
  change 4 * (d * q₁ + u) = n + d - 2
  zify [show 2 ≤ n + d by omega]
  rw [show (n : ℤ) = (d : ℤ) * (n₁ : ℤ) from by exact_mod_cast hn_eq.symm,
    show (n₁ : ℤ) = 4 * (q₁ : ℤ) + 1 from by exact_mod_cast hq1,
    show (d : ℤ) = 2 * (u : ℤ) + 1 from by exact_mod_cast hu]
  ring

private lemma sum_gcd_five_pow_ge (t : ℕ) :
    t * 5 ^ (t - 1) ≤ ∑ m ∈ Finset.Ico 1 (5 ^ t), Nat.gcd m (5 ^ t) := by
  cases t with
  | zero => simp
  | succ t =>
    let dom := (Finset.range (t + 1)).sigma fun s ↦ Finset.range (5 ^ (t - s))
    let f : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ 5 ^ p.1 * (5 * p.2 + 1)
    have hgcd_f : ∀ s ≤ t, ∀ j, Nat.gcd (5 ^ s * (5 * j + 1)) (5 ^ (t + 1)) = 5 ^ s := by
      intro s hs j
      have hcop5 : Nat.Coprime (5 * j + 1) 5 :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega))
      rw [show 5 ^ (t + 1) = 5 ^ s * 5 ^ (t + 1 - s) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)],
        Nat.gcd_mul_left, hcop5.pow_right _, mul_one]
    have hinj : Set.InjOn f (dom : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨s₁, j₁⟩ h₁ ⟨s₂, j₂⟩ h₂ heq
      simp only [dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      have heq_gcd : 5 ^ s₁ = 5 ^ s₂ := by
        rw [← hgcd_f s₁ (by omega) j₁, ← hgcd_f s₂ (by omega) j₂]
        exact congrArg (Nat.gcd · (5 ^ (t + 1))) heq
      have hs_eq : s₁ = s₂ := Nat.pow_right_injective (by decide : 1 < 5) heq_gcd
      subst hs_eq
      have hmul : 5 * j₁ + 1 = 5 * j₂ + 1 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) heq
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; rfl
    have hsub : dom.image f ⊆ Finset.Ico 1 (5 ^ (t + 1)) := by
      intro m hm
      obtain ⟨⟨s, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hm
      simp only [dom, Finset.mem_sigma, Finset.mem_range] at hmem
      have hs_pow : 0 < 5 ^ s := pow_pos (by decide) _
      have hexp : 5 ^ (t + 1 - s) = 5 * 5 ^ (t - s) := by
        rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ']
      refine Finset.mem_Ico.mpr ⟨Nat.mul_pos hs_pow (by omega), ?_⟩
      calc 5 ^ s * (5 * j + 1) < 5 ^ s * 5 ^ (t + 1 - s) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hs_pow
        _ = 5 ^ (t + 1) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hterm : ∀ s ∈ Finset.range (t + 1), 5 ^ s * 5 ^ (t - s) = 5 ^ t := fun s hs ↦ by
      rw [Finset.mem_range] at hs; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc (t + 1) * 5 ^ (t + 1 - 1)
        = ∑ s ∈ Finset.range (t + 1), 5 ^ s * 5 ^ (t - s) := by
          rw [Nat.add_sub_cancel, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
            smul_eq_mul]
      _ = ∑ s ∈ Finset.range (t + 1), ∑ _j ∈ Finset.range (5 ^ (t - s)), 5 ^ s :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ = ∑ p ∈ dom, Nat.gcd (f p) (5 ^ (t + 1)) := by
          rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun j _ ↦
            (hgcd_f s (by rw [Finset.mem_range] at hs; omega) j).symm
      _ = ∑ m ∈ dom.image f, Nat.gcd m (5 ^ (t + 1)) :=
          (Finset.sum_image (f := fun m ↦ Nat.gcd m (5 ^ (t + 1)))
            (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
      _ ≤ ∑ m ∈ Finset.Ico 1 (5 ^ (t + 1)), Nat.gcd m (5 ^ (t + 1)) :=
          Finset.sum_le_sum_of_subset hsub

/-- For `r = 2` (`k = 1`) and `J = [0, 2] ⊆ [-2, 2]` (with `[c, d] = [0, 1] ⊆ [-1, 1]`),
no single constant `C > 0` independent of `ε > 0` can satisfy the `O_r(n^(-1 + ε))` bound
of Theorem 1.1: along `n = 5^t`, `n * (Prob_{[0,1]}(n, 1) - 1/2)` grows linearly in `t`. -/
theorem erratum_thm1_1_const_depends_on_eps :
    ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∃ (n : ℕ) (_ : NeZero n), Odd n ∧ 2 ≤ n ∧
      let a : ℝ := 0
      let b : ℝ := 2
      let c : ℝ := 0
      let d : ℝ := 1
      Set.Icc a b ⊆ Set.Icc (-2 : ℝ) 2 ∧ Set.Icc c d ⊆ Set.Icc (-1 : ℝ) 1 ∧
        C * (n : ℝ) ^ (-1 + ε) <
          |((∑ S ∈ symmSubsets n 2,
              ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card : ℝ) /
            (∑ S ∈ symmSubsets n 2, (cayleySpectrum n S).card : ℝ)) -
            ∫ u in c..d, deltaConv 1 u| := by
  intro C
  let t : ℕ := Nat.ceil (10 * (max C 0 + 1)) + 1
  have ht_pos : 1 ≤ t := by omega
  let n : ℕ := 5 ^ t
  have hn_odd : Odd n := (show Odd 5 by decide).pow
  have hn_ge5 : 5 ≤ n := le_trans (by decide : 5 ≤ 5 ^ 1) (Nat.pow_le_pow_right (by decide) ht_pos)
  have hnz : NeZero n := ⟨by omega⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  let I : Set ℝ := Set.Icc 0 1
  have hI_eq : halfShiftInterval 2 0 2 = I := by
    rw [halfShiftInterval_def]; simp only [show Even 2 by decide, ↓reduceIte, zero_div]
    norm_num [I]
  have hratio_eq :
      ((∑ S ∈ symmSubsets n 2,
          ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc (0 : ℝ) 2)).card : ℝ) /
        (∑ S ∈ symmSubsets n 2, (cayleySpectrum n S).card : ℝ)) = probInterval n 1 I := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_count_cayleySpectrum_filter_eq hn_odd 0 2,
      sum_card_cayleySpectrum_eq hn_odd, show (2 / 2 : ℕ) = 1 by decide, hI_eq, probInterval_def]
  have hslice0 : (sliceIntervalSet n 1 0 I).card = (n - 1) / 2 := by
    have heq : sliceIntervalSet n 1 0 I = orderedTuples n 1 := by
      ext a; rw [mem_sliceIntervalSet_iff]
      exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, by rw [tauSum_zero]; simp [I]⟩⟩
    rw [heq, card_orderedTuples, Nat.choose_one_right]
  have hsum_slices :
      4 * (allSlicesIntervalSet n 1 I).card = n * (n - 1) + ∑ m ∈ Finset.Ico 1 n, Nat.gcd m n := by
    rw [card_allSlicesIntervalSet_eq_sum, show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), mul_add, hslice0]
    have h0_eq : 4 * ((n - 1) / 2) = 2 * (n - 1) := by obtain ⟨u, hu⟩ := hn_odd; omega
    have hm_eq : ∀ m ∈ Finset.Ico 1 n,
        4 * (sliceIntervalSet n 1 m I).card = n + Nat.gcd m n - 2 := by
      intro m hm; rw [Finset.mem_Ico] at hm
      obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m n))
      exact card_sliceIntervalSet_one_Icc_zero_one hn_odd hm.1 hm.2
        (by dsimp only [n]; rw [hj_eq]; exact five_pow_mod_four j)
    have h2 : ∑ _x ∈ Finset.Ico 1 n, 2 = 2 * (n - 1) := by simp [mul_comm]
    calc 4 * ((n - 1) / 2) + 4 * ∑ m ∈ Finset.Ico 1 n, (sliceIntervalSet n 1 m I).card
        = ∑ m ∈ Finset.Ico 1 n, (n + Nat.gcd m n - 2) + 2 * (n - 1) := by
          rw [h0_eq, Finset.mul_sum, Finset.sum_congr rfl hm_eq, Nat.add_comm]
      _ = ∑ m ∈ Finset.Ico 1 n, (n + Nat.gcd m n) := by
          rw [← h2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ Nat.sub_add_cancel (by omega)
      _ = n * (n - 1) + ∑ m ∈ Finset.Ico 1 n, Nat.gcd m n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]
  have hden_eq : 2 * (allSlices n 1).card = n * (n - 1) := by
    calc 2 * (allSlices n 1).card = n * (2 * ((n - 1) / 2)) := by
          rw [card_allSlices, Nat.choose_one_right]; ring
      _ = n * (n - 1) := by congr 1; obtain ⟨u, hu⟩ := hn_odd; omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (5 : ℝ) ≤ n by exact_mod_cast hn_ge5]
  have hprob_sub : probInterval n 1 I - 1 / 2 =
      ((∑ m ∈ Finset.Ico 1 n, Nat.gcd m n : ℕ) : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
    rw [probInterval_def]
    have hden_pos : (0 : ℝ) < ((allSlices n 1).card : ℝ) := by
      exact_mod_cast (by have := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n - 1); omega :
        0 < (allSlices n 1).card)
    have hdenR : 2 * ((allSlices n 1).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hc : ((2 * (allSlices n 1).card : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hden_eq
      simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hc
    have hnumR : 4 * ((allSlicesIntervalSet n 1 I).card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) + ((∑ m ∈ Finset.Ico 1 n, Nat.gcd m n : ℕ) : ℝ) := by
      have hc : ((4 * (allSlicesIntervalSet n 1 I).card : ℕ) : ℝ) =
          ((n * (n - 1) + ∑ m ∈ Finset.Ico 1 n, Nat.gcd m n : ℕ) : ℝ) := by
        exact_mod_cast hsum_slices
      simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hc
    field_simp [hden_pos.ne', hn_posR.ne', hn1_pos.ne']; nlinarith [hdenR, hnumR]
  have hprob_ge : ((t : ℝ) / 10) * (n : ℝ) ^ (-1 : ℝ) ≤ probInterval n 1 I - 1 / 2 := by
    rw [hprob_sub]
    have hgcd_lb : ((t * 5 ^ (t - 1) : ℕ) : ℝ) ≤
        ((∑ m ∈ Finset.Ico 1 n, Nat.gcd m n : ℕ) : ℝ) := by exact_mod_cast sum_gcd_five_pow_ge t
    have h5_eq : ((5 ^ (t - 1) : ℕ) : ℝ) * 5 = (n : ℝ) := by
      exact_mod_cast (show 5 ^ (t - 1) * 5 = 5 ^ t by rw [← pow_succ, Nat.sub_add_cancel ht_pos])
    have hden_pos : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by positivity
    calc ((t : ℝ) / 10) * (n : ℝ) ^ (-1 : ℝ)
        = ((t : ℝ) * ((5 ^ (t - 1) : ℕ) : ℝ)) / (2 * (n : ℝ) * (n : ℝ)) := by
          rw [Real.rpow_neg_one]; field_simp [hn_posR.ne']; linarith [h5_eq]
      _ ≤ ((t * 5 ^ (t - 1) : ℕ) : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
          rw [Nat.cast_mul]; exact div_le_div_of_nonneg_left (by positivity) hden_pos (by nlinarith)
      _ ≤ ((∑ m ∈ Finset.Ico 1 n, Nat.gcd m n : ℕ) : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hgcd_lb hden_pos.le
  have ht_gt : max C 0 + 1 ≤ (t : ℝ) / 10 := by
    have hceil : 10 * (max C 0 + 1) ≤ (Nat.ceil (10 * (max C 0 + 1)) : ℝ) := Nat.le_ceil _
    have htR : (t : ℝ) = (Nat.ceil (10 * (max C 0 + 1)) : ℝ) + 1 := by
      dsimp only [t]; push_cast; ring
    linarith
  have hpos_rpow : 0 < (n : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hn_posR (-1)
  have hdiff_gt : (max C 0 + 1 / 2) * (n : ℝ) ^ (-1 : ℝ) < probInterval n 1 I - 1 / 2 := by
    calc (max C 0 + 1 / 2) * (n : ℝ) ^ (-1 : ℝ)
        < (max C 0 + 1) * (n : ℝ) ^ (-1 : ℝ) := by nlinarith
      _ ≤ ((t : ℝ) / 10) * (n : ℝ) ^ (-1 : ℝ) := by gcongr
      _ ≤ probInterval n 1 I - 1 / 2 := hprob_ge
  have hcont : Continuous fun ε : ℝ ↦ C * (n : ℝ) ^ (-1 + ε) :=
    continuous_const.mul (Continuous.rpow continuous_const (continuous_const.add continuous_id)
      (fun _ ↦ Or.inl hn_posR.ne'))
  have htend : Filter.Tendsto (fun ε : ℝ ↦ C * (n : ℝ) ^ (-1 + ε)) (nhds 0)
      (nhds (C * (n : ℝ) ^ (-1 : ℝ))) := by simpa using hcont.tendsto 0
  have hlim_lt : C * (n : ℝ) ^ (-1 : ℝ) < (max C 0 + 1 / 2) * (n : ℝ) ^ (-1 : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith [le_max_left C 0]) hpos_rpow
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp htend)
    ((max C 0 + 1 / 2) * (n : ℝ) ^ (-1 : ℝ) - C * (n : ℝ) ^ (-1 : ℝ)) (sub_pos.mpr hlim_lt))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt : C * (n : ℝ) ^ (-1 + ε) < (max C 0 + 1 / 2) * (n : ℝ) ^ (-1 : ℝ) := by
    have h := hδ_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  refine ⟨ε, hε_pos, n, hnz, hn_odd, by omega,
    fun _ hx ↦ by simp only [Set.mem_Icc] at hx ⊢; constructor <;> linarith,
    fun _ hx ↦ by simp only [Set.mem_Icc] at hx ⊢; constructor <;> linarith, ?_⟩
  rw [hratio_eq, integral_deltaConv_one_Icc_zero_one, abs_of_pos (by
    have : 0 < (max C 0 + 1 / 2) * (n : ℝ) ^ (-1 : ℝ) :=
      mul_pos (by linarith [le_max_right C 0]) hpos_rpow
    linarith)]
  exact lt_trans hε_lt hdiff_gt

/-- Intended-domain non-vacuity witness (even degree `r = 4`, `n = 7`, `S = {1, 2, 5, 6}`):
jointly verifies `2 ≤ r`, `Odd n`, `r ≤ n`, `S ∈ symmSubsets 7 4`, `4`-regularity of
`cayleyGraph 7 S _ ∈ cayleyFamilyAtHeight 7 4`, `7`-element real spectrum inside `[-4, 4]`, and
positive denominator `∑ S ∈ symmSubsets 7 4, (cayleySpectrum 7 S).card = 21`. -/
theorem nonvacuity_even_r4_n7 :
    let S : Finset (ZMod 7) := {1, 2, 5, 6}
    let hS : ∀ s ∈ S, -s ∈ S := by decide
    2 ≤ (4 : ℕ) ∧ Odd (7 : ℕ) ∧ (4 : ℕ) ≤ 7 ∧ S ∈ symmSubsets 7 4 ∧
      cayleyGraph 7 S hS ∈ cayleyFamilyAtHeight 7 4 ∧
      (cayleyGraph 7 S hS).IsRegularOfDegree 4 ∧
      (cayleySpectrum 7 S).card = 7 ∧
      (∀ α ∈ cayleySpectrum 7 S, α ∈ Set.Icc (-4 : ℝ) 4) ∧
      ∑ S' ∈ symmSubsets 7 4, (cayleySpectrum 7 S').card = 21 := by
  let S : Finset (ZMod 7) := {1, 2, 5, 6}
  have hS : ∀ s ∈ S, -s ∈ S := by decide
  have hcardS : S.card = 4 := by decide
  have hodd7 : Odd (7 : ℕ) := ⟨3, rfl⟩
  refine ⟨by decide, hodd7, by decide, (mem_symmSubsets_iff 7 4 S).mpr ⟨hcardS, hS⟩,
    (mem_cayleyFamilyAtHeight_iff 7 4 _).mpr ⟨S, hS, hcardS, rfl⟩,
    by simpa [hcardS] using isRegularOfDegree_cayleyGraph 7 S hS,
    cayleySpectrum_card 7 S hS, fun α hα ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := (mem_cayleySpectrum_iff 7 S hS α).mp hα
    simpa [hcardS] using cayleyEig_mem_Icc 7 S m
  · rw [sum_card_cayleySpectrum_eq hodd7, card_allSlices]; decide

/-- Intended-domain non-vacuity witness (odd degree `r = 3` with self-loops, `n = 5`,
`S = {0, 1, 4}`): jointly verifies `2 ≤ r`, `Odd n`, `r ≤ n`, `S ∈ symmSubsets 5 3`,
`3`-regularity of `cayleyGraph 5 S _ ∈ cayleyFamilyAtHeight 5 3`, `5`-element real spectrum inside
`[-3, 3]`, and positive denominator `∑ S ∈ symmSubsets 5 3, (cayleySpectrum 5 S).card = 10`. -/
theorem nonvacuity_odd_r3_n5 :
    let S : Finset (ZMod 5) := {0, 1, 4}
    let hS : ∀ s ∈ S, -s ∈ S := by decide
    2 ≤ (3 : ℕ) ∧ Odd (5 : ℕ) ∧ (3 : ℕ) ≤ 5 ∧ S ∈ symmSubsets 5 3 ∧
      cayleyGraph 5 S hS ∈ cayleyFamilyAtHeight 5 3 ∧
      (cayleyGraph 5 S hS).IsRegularOfDegree 3 ∧
      (cayleySpectrum 5 S).card = 5 ∧
      (∀ α ∈ cayleySpectrum 5 S, α ∈ Set.Icc (-3 : ℝ) 3) ∧
      ∑ S' ∈ symmSubsets 5 3, (cayleySpectrum 5 S').card = 10 := by
  let S : Finset (ZMod 5) := {0, 1, 4}
  have hS : ∀ s ∈ S, -s ∈ S := by decide
  have hcardS : S.card = 3 := by decide
  have hodd5 : Odd (5 : ℕ) := ⟨2, rfl⟩
  refine ⟨by decide, hodd5, by decide, (mem_symmSubsets_iff 5 3 S).mpr ⟨hcardS, hS⟩,
    (mem_cayleyFamilyAtHeight_iff 5 3 _).mpr ⟨S, hS, hcardS, rfl⟩,
    by simpa [hcardS] using isRegularOfDegree_cayleyGraph 5 S hS,
    cayleySpectrum_card 5 S hS, fun α hα ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := (mem_cayleySpectrum_iff 5 S hS α).mp hα
    simpa [hcardS] using cayleyEig_mem_Icc 5 S m
  · rw [sum_card_cayleySpectrum_eq hodd5, card_allSlices]; decide

end Section5ErrataAndWitnesses

end Papers.arxiv_2303_11822
