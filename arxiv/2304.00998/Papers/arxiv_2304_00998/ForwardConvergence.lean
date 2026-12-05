module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "Forward and Inverse Problems for Subdiffusion Equation with Time-Dependent
   Coefficients", arXiv:2304.00998 (v1), https://arxiv.org/abs/2304.00998. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00998.Basic

import PaperLib.Analysis.SpecialFunctions.KilbasSaigoBounds
import PaperLib.Analysis.SpecialFunctions.KilbasSaigoMonotonicity
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Forward Subdiffusion Problem: Fourier Partial-Sum Estimates and Strong Continuity

Formalizes the Fourier–Kilbas–Saigo partial sums `forwardPartialSum`, the candidate series
solution `forwardSolutionSeries` (`main.tex`, eq. `(1.5)` / `\label{ux1}`), and the Bessel/Parseval
$L^2$ and operator-domain estimates (`main.tex`, Section 3, lines 367–470, including the series
form `(3.3)` at lines 422–424 and using the sufficient order-$1$ bound in place of `(2.1)` and the
sharper lines 444–456 decay bound) of `arXiv:2304.00998v1`, establishing
$u \in C((0, \infty); H)$, $u(t) \in D(A)$ for $t > 0$, and $A u \in C((0, \infty); H)$.

## Main declarations

- `Papers.«arxiv-2304.00998».forwardPartialSum`: $n$-th Fourier partial sum $S_n(t)$.
- `Papers.«arxiv-2304.00998».forwardSolutionSeries`: infinite Fourier–Kilbas–Saigo series
  $u(t) = \sum_{k=0}^\infty u_k(t) v_k$.
- `Papers.«arxiv-2304.00998».norm_sq_forwardPartialSum_le_bessel`,
  `Papers.«arxiv-2304.00998».norm_sq_forwardPartialSum_le`, and
  `Papers.«arxiv-2304.00998».norm_sq_operator_forwardPartialSum_le`: Bessel/Parseval partial-sum
  estimates (`main.tex`, Section 3, lines 367–467).
- `Papers.«arxiv-2304.00998».continuousOn_forwardSolutionSeries`,
  `Papers.«arxiv-2304.00998».inFractionalDomain_forwardSolutionSeries`,
  `Papers.«arxiv-2304.00998».fractionalPowApply_forwardSolutionSeries`, and
  `Papers.«arxiv-2304.00998».continuousOn_operator_forwardSolutionSeries`: strong continuity and
  operator-domain regularity on $(0, \infty)$.
-/

open Filter MeasureTheory PaperLib Set
open scoped InnerProductSpace Topology lp

namespace Papers.arxiv_2304_00998

/-! ### Fourier Partial Sums and Formal Solution Series -/

@[expose] public section

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $n$-th Fourier partial sum $S_n(t) = \sum_{k=0}^{n-1} u_k(t) v_k$ of the formal solution
series (`main.tex`, Section 3). -/
noncomputable def forwardPartialSum (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (α β μ : ℝ)
    (φ f : H) (n : ℕ) (t : ℝ) : H :=
  ∑ k ∈ Finset.range n,
    modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t • v k

/-- Definitional unfolding of `forwardPartialSum`. -/
theorem forwardPartialSum_def (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (α β μ : ℝ)
    (φ f : H) (n : ℕ) (t : ℝ) :
    forwardPartialSum v ev α β μ φ f n t =
      ∑ k ∈ Finset.range n,
        modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t • v k := rfl

@[simp, grind =] theorem forwardPartialSum_zero (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (α β μ : ℝ) (φ f : H) (t : ℝ) :
    forwardPartialSum v ev α β μ φ f 0 t = 0 := by
  simp [forwardPartialSum_def]

theorem forwardPartialSum_succ (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (α β μ : ℝ)
    (φ f : H) (n : ℕ) (t : ℝ) :
    forwardPartialSum v ev α β μ φ f (n + 1) t =
      forwardPartialSum v ev α β μ φ f n t +
        modeKernelSolution α β μ (ev n) (v.repr φ n) (v.repr f n) t • v n := by
  simp [forwardPartialSum_def, Finset.sum_range_succ]

/-- Formal Fourier-series solution $u(t) = \sum_{k=0}^\infty u_k(t) v_k$ of the forward
subdiffusion problem (`main.tex`, Theorem 1.2, eq. `(1.5)`). -/
noncomputable def forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (α β μ : ℝ)
    (φ f : H) (t : ℝ) : H :=
  ∑' k : ℕ, modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t • v k

/-- Definitional unfolding of `forwardSolutionSeries`. -/
theorem forwardSolutionSeries_def (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (α β μ : ℝ)
    (φ f : H) (t : ℝ) :
    forwardSolutionSeries v ev α β μ φ f t =
      ∑' k : ℕ, modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t • v k := rfl

end Definitions

end

public section

/-! ### Hilbert-Basis $\ell^2$ Expansion and Uniform Convergence Helpers -/

section HilbertSeriesHelpers

private lemma modeKernelSolution_eq (α β μ lam φk fk t : ℝ) :
    modeKernelSolution α β μ lam φk fk t =
      φk * Real.kilbasSaigoHomKernel α β lam t +
        fk * Real.kilbasSaigoInhomKernel α β μ lam t := rfl

private lemma memℓp_two_of_summable_sq {c : ℕ → ℝ} (hc : Summable fun k : ℕ ↦ (c k) ^ 2) :
    Memℓp c 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hc)

private lemma hasSum_basis_smul_of_summable_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (c k) ^ 2) :
    HasSum (fun k : ℕ ↦ c k • v k) (v.repr.symm ⟨c, memℓp_two_of_summable_sq hc⟩) :=
  v.hasSum_repr_symm ⟨c, memℓp_two_of_summable_sq hc⟩

private lemma summable_basis_smul_of_summable_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (c k) ^ 2) :
    Summable fun k : ℕ ↦ c k • v k :=
  (hasSum_basis_smul_of_summable_sq v hc).summable

private lemma repr_tsum_basis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (c k) ^ 2) (m : ℕ) :
    v.repr (∑' k : ℕ, c k • v k) m = c m := by
  rw [(hasSum_basis_smul_of_summable_sq v hc).tsum_eq]; simp

private lemma norm_sq_tsum_basis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (c k) ^ 2) :
    ‖∑' k : ℕ, c k • v k‖ ^ 2 = ∑' k : ℕ, (c k) ^ 2 := by
  rw [← v.tsum_norm_sq_inner (∑' k : ℕ, c k • v k)]
  exact tsum_congr fun k ↦ by
    rw [← v.repr_apply_apply, repr_tsum_basis_smul v hc k, Real.norm_eq_abs, sq_abs]

private lemma repr_finset_range_basis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) (c : ℕ → ℝ) (n m : ℕ) :
    v.repr (∑ k ∈ Finset.range n, c k • v k) m = if m < n then c m else 0 := by
  rw [v.repr_apply_apply, inner_sum]; simp only [inner_smul_right]
  by_cases hm : m < n
  · rw [Finset.sum_eq_single m]
    · simp [hm, v.orthonormal.1 m]
    · intro k _ hkm; simp [v.orthonormal.2 (Ne.symm hkm)]
    · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [v.orthonormal.2 (show m ≠ k from fun h ↦ hm (h ▸ Finset.mem_range.mp hk))]

private lemma tsum_ite_lt_range {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (n : ℕ) (f : ℕ → α) :
    (∑' k : ℕ, if k < n then f k else 0) = ∑ k ∈ Finset.range n, f k := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h
  · intro k hk; exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hk

private lemma norm_sq_finset_range_basis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) (c : ℕ → ℝ) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, c k • v k‖ ^ 2 = ∑ k ∈ Finset.range n, (c k) ^ 2 := by
  let c₀ : ℕ → ℝ := fun k ↦ if k < n then c k else 0
  have hc₀ : Summable fun k : ℕ ↦ (c₀ k) ^ 2 := summable_of_ne_finset_zero (s := Finset.range n)
    fun k hk ↦ by simp [c₀, Finset.mem_range.not.mp hk]
  have heq : (∑ k ∈ Finset.range n, c k • v k) = ∑' k : ℕ, c₀ k • v k := by
    apply v.repr.injective; ext m; rw [repr_tsum_basis_smul v hc₀ m, repr_finset_range_basis_smul]
  rw [heq, norm_sq_tsum_basis_smul v hc₀,
    show (fun k : ℕ ↦ (c₀ k) ^ 2) = fun k : ℕ ↦ if k < n then (c k) ^ 2 else 0 by
      ext k; dsimp only [c₀]; split_ifs <;> simp, tsum_ite_lt_range]

private lemma norm_sq_tsum_sub_range_basis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (c k) ^ 2) (n : ℕ) :
    ‖(∑' k : ℕ, c k • v k) - ∑ k ∈ Finset.range n, c k • v k‖ ^ 2 =
      (∑' k : ℕ, (c k) ^ 2) - ∑ k ∈ Finset.range n, (c k) ^ 2 := by
  let c₀ : ℕ → ℝ := fun k ↦ if k < n then c k else 0
  let c' : ℕ → ℝ := fun k ↦ if k < n then 0 else c k
  have hc₀ : Summable fun k : ℕ ↦ (c₀ k) ^ 2 := summable_of_ne_finset_zero (s := Finset.range n)
    fun k hk ↦ by simp [c₀, Finset.mem_range.not.mp hk]
  have hc' : Summable fun k : ℕ ↦ (c' k) ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by dsimp only [c']; split_ifs <;> simp [sq_nonneg]) hc
  have heq : (∑' k : ℕ, c k • v k) - ∑ k ∈ Finset.range n, c k • v k = ∑' k : ℕ, c' k • v k := by
    apply v.repr.injective; ext m
    rw [v.repr_apply_apply, inner_sub_right, ← v.repr_apply_apply, ← v.repr_apply_apply,
      repr_tsum_basis_smul v hc m, repr_tsum_basis_smul v hc' m, repr_finset_range_basis_smul]
    dsimp only [c']; split_ifs <;> ring
  have hadd : (∑' k : ℕ, (c₀ k) ^ 2) + (∑' k : ℕ, (c' k) ^ 2) = ∑' k : ℕ, (c k) ^ 2 := by
    rw [← hc₀.tsum_add hc']; exact tsum_congr fun k ↦ by dsimp only [c₀, c']; split_ifs <;> ring
  have hfin : (∑' k : ℕ, (c₀ k) ^ 2) = ∑ k ∈ Finset.range n, (c k) ^ 2 := by
    rw [show (fun k : ℕ ↦ (c₀ k) ^ 2) = fun k : ℕ ↦ if k < n then (c k) ^ 2 else 0 by
      ext k; dsimp only [c₀]; split_ifs <;> simp, tsum_ite_lt_range]
  rw [heq, norm_sq_tsum_basis_smul v hc']; linarith

private lemma continuousOn_finset_range_basis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) {c : ℝ → ℕ → ℝ} {s : Set ℝ}
    (hcont : ∀ k : ℕ, ContinuousOn (fun t ↦ c t k) s) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ∑ k ∈ Finset.range n, c t k • v k) s := by
  induction n with
  | zero => simpa using continuousOn_const
  | succ n ih =>
    rw [show (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), c t k • v k) =
      fun t : ℝ ↦ (∑ k ∈ Finset.range n, c t k • v k) + c t n • v n by
      ext t; exact Finset.sum_range_succ _ n]
    exact ih.add ((hcont n).smul continuousOn_const)

private lemma tendstoUniformlyOn_basis_smul_of_sq_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H)
    {c : ℝ → ℕ → ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hu : Summable u) (hbound : ∀ t ∈ s, ∀ k : ℕ, (c t k) ^ 2 ≤ u k) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ Finset.range n, c t k • v k)
      (fun t : ℝ ↦ ∑' k : ℕ, c t k • v k) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htail : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, u k) - ∑ k ∈ Finset.range n, u k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu.hasSum.tendsto_sum_nat
  filter_upwards [htail.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn t ht
  have hc_sq : Summable fun k : ℕ ↦ (c t k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hbound t ht) hu
  have hsplit_c := hc_sq.sum_add_tsum_nat_add n
  have hsplit_u := hu.sum_add_tsum_nat_add n
  have htail_le : (∑' k : ℕ, (c t (k + n)) ^ 2) ≤ ∑' k : ℕ, u (k + n) :=
    Summable.tsum_le_tsum (fun k ↦ hbound t ht (k + n))
      (hc_sq.comp_injective (add_left_injective n)) (hu.comp_injective (add_left_injective n))
  have hsub_le : (∑' k : ℕ, (c t k) ^ 2) - ∑ k ∈ Finset.range n, (c t k) ^ 2 ≤
      (∑' k : ℕ, u k) - ∑ k ∈ Finset.range n, u k := by linarith
  have hnorm_sq : ‖(∑' k : ℕ, c t k • v k) - ∑ k ∈ Finset.range n, c t k • v k‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_tsum_sub_range_basis_smul v hc_sq n]
    exact hsub_le.trans_lt hn
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((∑' k : ℕ, c t k • v k) - ∑ k ∈ Finset.range n, c t k • v k), hε]

private lemma continuousOn_basis_smul_of_sq_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H)
    {c : ℝ → ℕ → ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hcont : ∀ k : ℕ, ContinuousOn (fun t ↦ c t k) s)
    (hu : Summable u) (hbound : ∀ t ∈ s, ∀ k : ℕ, (c t k) ^ 2 ≤ u k) :
    ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, c t k • v k) s :=
  (tendstoUniformlyOn_basis_smul_of_sq_bound v hu hbound).continuousOn
    (Eventually.of_forall (continuousOn_finset_range_basis_smul v hcont)).frequently

private lemma continuousOn_Ioi_of_Icc {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (h : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn f (Icc a b)) :
    ContinuousOn f (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  exact (((h (t / 2) (t + 1) (half_pos ht0) (by linarith)).mono Ioo_subset_Icc_self).continuousAt
    (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt

private lemma summable_repr_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : HilbertBasis ℕ ℝ H) (x : H) : Summable fun k : ℕ ↦ (v.repr x k) ^ 2 := by
  simpa only [v.repr_apply_apply, Real.norm_eq_abs, sq_abs] using v.summable_norm_sq_inner x

private lemma rpow_sq_eq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

private lemma rpow_mul_rpow_inv {t p q : ℝ} (ht : 0 < t) : t ^ p * (t ^ q)⁻¹ = t ^ (p - q) := by
  rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht, sub_eq_add_neg]

private lemma add_sq_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma exists_rpow_bound_Icc (a b p : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, t ^ p ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne' :
      ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b))
  refine ⟨|M|, abs_nonneg M, fun t ht ↦ ?_⟩
  have h0 : |t ^ p| ≤ |M| := (hM t ht).trans (le_abs_self M)
  rwa [abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha ht.1) p)] at h0

private lemma continuousOn_tsum_rpow_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : HilbertBasis ℕ ℝ H) (φ f : H)
    {c : ℝ → ℕ → ℝ} (hcont : ∀ k : ℕ, ContinuousOn (fun t ↦ c t k) (Ioi 0))
    {A₁ A₂ p₁ p₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hbound : ∀ t > 0, ∀ k : ℕ,
      (c t k) ^ 2 ≤ A₁ * t ^ p₁ * (v.repr φ k) ^ 2 + A₂ * t ^ p₂ * (v.repr f k) ^ 2) :
    ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, c t k • v k) (Ioi 0) := by
  refine continuousOn_Ioi_of_Icc fun a b ha _ ↦ ?_
  have hIcc_pos : ∀ t ∈ Icc a b, 0 < t := fun t ht ↦ lt_of_lt_of_le ha ht.1
  obtain ⟨M₁, _, hM₁⟩ := exists_rpow_bound_Icc a b p₁ ha
  obtain ⟨M₂, _, hM₂⟩ := exists_rpow_bound_Icc a b p₂ ha
  refine continuousOn_basis_smul_of_sq_bound v
    (fun k ↦ (hcont k).mono fun t ht ↦ hIcc_pos t ht)
    (((summable_repr_sq v φ).mul_left (A₁ * M₁)).add
      ((summable_repr_sq v f).mul_left (A₂ * M₂))) fun t ht k ↦ ?_
  have h1 : A₁ * t ^ p₁ * (v.repr φ k) ^ 2 ≤ A₁ * M₁ * (v.repr φ k) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM₁ t ht) hA₁) (sq_nonneg _)
  have h2 : A₂ * t ^ p₂ * (v.repr f k) ^ 2 ≤ A₂ * M₂ * (v.repr f k) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM₂ t ht) hA₂) (sq_nonneg _)
  linarith [hbound t (hIcc_pos t ht) k]

private lemma one_add_div_pos {α β : ℝ} (hα0 : 0 < α) (hαβ : -α < β) : 0 < 1 + β / α := by
  have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
  rw [this]; exact div_pos (by linarith) hα0

end HilbertSeriesHelpers

/-! ### Kilbas–Saigo Kernel Decay Bounds and Bessel/Parseval Partial-Sum Estimates -/

section PartialSumBounds

private lemma gamma_ratio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.Gamma a / Real.Gamma b :=
  div_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)

private lemma kilbasSaigo_neg_le_one_div_sub_inv {α m t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (ht : 0 ≤ t) :
    Real.kilbasSaigo α m (m - 1 / α) (-t) ≤
      1 / (1 + (Real.Gamma (1 + α * (2 * m - 1 / α)) /
        Real.Gamma (1 + α * (1 + (2 * m - 1 / α)))) * t) := by
  have hαl : 0 < α * (m - 1 / α) + 1 := by
    have : α * (m - 1 / α) + 1 = α * m := by field_simp [hα0.ne']; ring
    linarith [mul_pos hα0 hm]
  have hanti :=
    (Real.isContinuousCompletelyMonotoneOnIoi_kilbasSaigo_neg hα0 hα1 hm le_rfl).antitoneOn
  have hmono : Real.kilbasSaigo α m (m - 1 / α) (-t) ≤
      Real.kilbasSaigo α m (2 * m - 1 / α) (-t) := by
    rw [show (2 * m - 1 / α : ℝ) = (m - 1 / α) + m by ring,
      Real.kilbasSaigo_add_self_neg_eq_integral_beta hα0 hm hαl t]
    have hbeta_pos : 0 < ProbabilityTheory.beta (α * (m - 1 / α) + 1) α :=
      ProbabilityTheory.beta_pos hαl hα0
    have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (α * (m - 1 / α)) * (1 - u) ^ (α - 1))
        (Ioo (0 : ℝ) 1) := by
      simpa [add_sub_cancel_right] using
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
          (a := α * (m - 1 / α) + 1) (b := α)).mpr ⟨hαl, hα0⟩
    have hint2 : IntegrableOn
        (fun u : ℝ ↦ u ^ (α * (m - 1 / α)) * (1 - u) ^ (α - 1) *
          Real.kilbasSaigo α m (m - 1 / α) (-(t * u ^ (α * m)))) (Ioo (0 : ℝ) 1) := by
      have hcont1 : ContinuousOn (fun u : ℝ ↦ u ^ (α * (m - 1 / α))) (Ioo (0 : ℝ) 1) :=
        (continuousOn_id (s := Ioo (0 : ℝ) 1)).rpow_const fun _ hu ↦ Or.inl hu.1.ne'
      have hcont2 : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (α - 1)) (Ioo (0 : ℝ) 1) :=
        (continuousOn_const.sub (continuousOn_id (s := Ioo (0 : ℝ) 1))).rpow_const
          fun _ hu ↦ Or.inl (sub_pos.mpr hu.2).ne'
      have hcont3 : ContinuousOn
          (fun u : ℝ ↦ Real.kilbasSaigo α m (m - 1 / α) (-(t * u ^ (α * m)))) (Ioo (0 : ℝ) 1) :=
        (Real.contDiff_kilbasSaigo hα0 hm (m - 1 / α)).continuous.comp_continuousOn
          (continuousOn_const.mul
            ((continuousOn_id (s := Ioo (0 : ℝ) 1)).rpow_const
              fun _ hu ↦ Or.inl hu.1.ne')).neg
      refine hbase.mono'
        (((hcont1.mul hcont2).mul hcont3).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have harg : 0 ≤ t * u ^ (α * m) := mul_nonneg ht (Real.rpow_nonneg hu.1.le _)
      have hw : 0 ≤ u ^ (α * (m - 1 / α)) * (1 - u) ^ (α - 1) :=
        mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
      rw [Real.norm_of_nonneg
        (mul_nonneg hw (Real.kilbasSaigo_neg_nonneg hα0 hα1 hm le_rfl harg))]
      exact mul_le_of_le_one_right hw
        (Real.kilbasSaigo_neg_le_one_of_sub_inv_le hα0 hα1 hm le_rfl harg)
    have hbeta_eq : (∫ u in Ioo (0 : ℝ) 1, u ^ (α * (m - 1 / α)) * (1 - u) ^ (α - 1)) =
        ProbabilityTheory.beta (α * (m - 1 / α) + 1) α := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      simpa [add_sub_cancel_right] using
        TauCeti.integral_rpow_mul_one_sub_rpow (a := α * (m - 1 / α) + 1) (b := α) hαl hα0
    calc Real.kilbasSaigo α m (m - 1 / α) (-t)
        = (ProbabilityTheory.beta (α * (m - 1 / α) + 1) α)⁻¹ *
            ∫ u in Ioo (0 : ℝ) 1, u ^ (α * (m - 1 / α)) * (1 - u) ^ (α - 1) *
              Real.kilbasSaigo α m (m - 1 / α) (-t) := by
          rw [integral_mul_const, hbeta_eq, inv_mul_cancel_left₀ hbeta_pos.ne']
      _ ≤ (ProbabilityTheory.beta (α * (m - 1 / α) + 1) α)⁻¹ *
            ∫ u in Ioo (0 : ℝ) 1, u ^ (α * (m - 1 / α)) * (1 - u) ^ (α - 1) *
              Real.kilbasSaigo α m (m - 1 / α) (-(t * u ^ (α * m))) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hbase.mul_const _) hint2 measurableSet_Ioo fun u hu ↦ ?_)
            (inv_nonneg.mpr hbeta_pos.le)
          exact mul_le_mul_of_nonneg_left
            (hanti (Set.mem_Ici.mpr (mul_nonneg ht (Real.rpow_nonneg hu.1.le _)))
              (Set.mem_Ici.mpr ht)
              (mul_le_of_le_one_right ht
                (Real.rpow_le_one hu.1.le hu.2.le (mul_pos hα0 hm).le)))
            (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))
  exact hmono.trans (Real.kilbasSaigo_neg_le hα0 hα1 hm (by linarith) ht)

private noncomputable def homKernelDecayConst (α β : ℝ) : ℝ :=
  (1 / Real.Gamma α) *
    (Real.Gamma (1 + α * (2 * (1 + β / α) - 1 / α)) /
      Real.Gamma (1 + α * (1 + (2 * (1 + β / α) - 1 / α))))⁻¹

private noncomputable def inhomKernelDecayConst (α β μ : ℝ) : ℝ :=
  (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) *
    (Real.Gamma (1 + α * (1 + (β + μ) / α)) / Real.Gamma (1 + α * (2 + (β + μ) / α)))⁻¹

private lemma homKernelGammaRatio_pos {α β : ℝ} (hα0 : 0 < α) (hαβ : -α < β) :
    0 < Real.Gamma (1 + α * (2 * (1 + β / α) - 1 / α)) /
      Real.Gamma (1 + α * (1 + (2 * (1 + β / α) - 1 / α))) := by
  refine gamma_ratio_pos ?_ ?_
  · have : 1 + α * (2 * (1 + β / α) - 1 / α) = 2 * (α + β) := by field_simp [hα0.ne']; ring
    linarith
  · have : 1 + α * (1 + (2 * (1 + β / α) - 1 / α)) = 3 * α + 2 * β := by
      field_simp [hα0.ne']; ring
    linarith

private lemma inhomKernelGammaRatio_pos {α β μ : ℝ} (hα0 : 0 < α) (hαβ : -α < β) (hmu : -1 < μ) :
    0 < Real.Gamma (1 + α * (1 + (β + μ) / α)) /
      Real.Gamma (1 + α * (2 + (β + μ) / α)) := by
  refine gamma_ratio_pos ?_ ?_
  · have : 1 + α * (1 + (β + μ) / α) = α + β + μ + 1 := by field_simp [hα0.ne']; ring
    linarith
  · have : 1 + α * (2 + (β + μ) / α) = 2 * α + β + μ + 1 := by field_simp [hα0.ne']; ring
    linarith

private lemma homKernelDecayConst_pos {α β : ℝ} (hα0 : 0 < α) (hαβ : -α < β) :
    0 < homKernelDecayConst α β :=
  mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos hα0))
    (inv_pos.mpr (homKernelGammaRatio_pos hα0 hαβ))

private lemma inhomKernelDecayConst_pos {α β μ : ℝ} (hα0 : 0 < α) (hαβ : -α < β) (hmu : -1 < μ) :
    0 < inhomKernelDecayConst α β μ :=
  mul_pos (gamma_ratio_pos (by linarith) (by linarith))
    (inv_pos.mpr (inhomKernelGammaRatio_pos hα0 hαβ hmu))

private lemma abs_kilbasSaigoHomKernel_le {α β lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hlam : 0 < lam) (ht : 0 < t) :
    |Real.kilbasSaigoHomKernel α β lam t| ≤
      homKernelDecayConst α β * lam⁻¹ * t ^ (-(1 + β)) := by
  let m : ℝ := 1 + β / α
  have hm : 0 < m := one_add_div_pos hα0 hαβ
  have hl_eq : 1 + (β - 1) / α = m - 1 / α := by dsimp only [m]; field_simp [hα0.ne']; ring
  let c₁ : ℝ :=
    Real.Gamma (1 + α * (2 * m - 1 / α)) / Real.Gamma (1 + α * (1 + (2 * m - 1 / α)))
  let z : ℝ := lam * t ^ (α + β)
  have hz_pos : 0 < z := mul_pos hlam (Real.rpow_pos_of_pos ht _)
  have hE_le : Real.kilbasSaigo α m (m - 1 / α) (-z) ≤ (c₁ * z)⁻¹ :=
    (kilbasSaigo_neg_le_one_div_sub_inv hα0 hα1 hm hz_pos.le).trans
      (by rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le
            (mul_pos (homKernelGammaRatio_pos hα0 hαβ) hz_pos) (by linarith))
  rw [Real.kilbasSaigoHomKernel_def, hl_eq, show -lam * t ^ (α + β) = -z by dsimp only [z]; ring,
    abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hα0)),
    abs_of_nonneg (Real.kilbasSaigo_neg_nonneg hα0 hα1 hm le_rfl hz_pos.le)]
  calc (t ^ (α - 1) / Real.Gamma α) * Real.kilbasSaigo α m (m - 1 / α) (-z)
      ≤ (t ^ (α - 1) / Real.Gamma α) * (c₁ * z)⁻¹ :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = ((1 / Real.Gamma α) * c₁⁻¹) * lam⁻¹ * (t ^ (α - 1) * (t ^ (α + β))⁻¹) := by
        dsimp only [z]; rw [mul_inv, mul_inv]; ring
    _ = homKernelDecayConst α β * lam⁻¹ * t ^ (-(1 + β)) := by
        rw [rpow_mul_rpow_inv ht, show (α - 1) - (α + β) = -(1 + β) by ring]; rfl

private lemma abs_kilbasSaigoInhomKernel_le {α β μ lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hlam : 0 < lam) (ht : 0 < t) :
    |Real.kilbasSaigoInhomKernel α β μ lam t| ≤
      inhomKernelDecayConst α β μ * lam⁻¹ * t ^ (μ - β) := by
  let m : ℝ := 1 + β / α
  have hm : 0 < m := one_add_div_pos hα0 hαβ
  let l : ℝ := 1 + (β + μ) / α
  have hl : m - 1 / α < l := by
    have : l - (m - 1 / α) = (μ + 1) / α := by dsimp only [l, m]; field_simp [hα0.ne']; ring
    linarith [div_pos (by linarith : 0 < μ + 1) hα0]
  let c₂ : ℝ := Real.Gamma (1 + α * l) / Real.Gamma (1 + α * (1 + l))
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂, l]
    rw [show 1 + (1 + (β + μ) / α) = 2 + (β + μ) / α by ring]
    exact inhomKernelGammaRatio_pos hα0 hαβ hmu
  let z : ℝ := lam * t ^ (α + β)
  have hz_pos : 0 < z := mul_pos hlam (Real.rpow_pos_of_pos ht _)
  have hE_le : Real.kilbasSaigo α m l (-z) ≤ (c₂ * z)⁻¹ :=
    (Real.kilbasSaigo_neg_le hα0 hα1 hm hl hz_pos.le).trans
      (by rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (mul_pos hc₂_pos hz_pos) (by linarith))
  have hpref : 0 < (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * t ^ (α + μ) :=
    mul_pos (gamma_ratio_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos ht _)
  rw [Real.kilbasSaigoInhomKernel_def, show -lam * t ^ (α + β) = -z by dsimp only [z]; ring,
    abs_mul, abs_of_pos hpref,
    abs_of_nonneg (Real.kilbasSaigo_neg_nonneg hα0 hα1 hm hl.le hz_pos.le)]
  calc ((Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * t ^ (α + μ)) *
          Real.kilbasSaigo α m l (-z)
      ≤ ((Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * t ^ (α + μ)) * (c₂ * z)⁻¹ :=
        mul_le_mul_of_nonneg_left hE_le hpref.le
    _ = ((Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * c₂⁻¹) * lam⁻¹ *
          (t ^ (α + μ) * (t ^ (α + β))⁻¹) := by dsimp only [z]; rw [mul_inv, mul_inv]; ring
    _ = inhomKernelDecayConst α β μ * lam⁻¹ * t ^ (μ - β) := by
        rw [rpow_mul_rpow_inv ht, show (α + μ) - (α + β) = μ - β by ring]
        dsimp only [inhomKernelDecayConst, c₂, l]
        rw [show 1 + (1 + (β + μ) / α) = 2 + (β + μ) / α by ring]

private lemma sq_le_of_abs_le_prod {x A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (habs : |x| ≤ A * B * |c|) :
    x ^ 2 ≤ A ^ 2 * B ^ 2 * c ^ 2 := by
  have hsq := sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (by positivity : 0 ≤ A * B * |c|)).symm)
  calc x ^ 2 ≤ (A * B * |c|) ^ 2 := hsq
    _ = A ^ 2 * B ^ 2 * c ^ 2 := by rw [mul_pow, mul_pow, sq_abs]

private lemma mul_rpow_sq_le_of_abs_le {c x C t p q : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (habs : |x| ≤ C * t ^ p) (hp : 2 * p = q) :
    (c * x) ^ 2 ≤ C ^ 2 * t ^ q * c ^ 2 := by
  have h1 : |c * x| ≤ C * t ^ p * |c| := by
    rw [abs_mul, mul_comm |c|]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg c)
  have h2 := sq_le_of_abs_le_prod hC (Real.rpow_nonneg ht.le p) h1
  rwa [rpow_sq_eq ht.le, hp] at h2

private lemma modeKernelSolution_sq_le {α β μ lam₀ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (hlam₀ : 0 < lam₀) (hlam : lam₀ ≤ lam) (ht : 0 < t) :
    (modeKernelSolution α β μ lam φk fk t) ^ 2 ≤
      2 * ((homKernelDecayConst α β) ^ 2 * lam₀ ^ (-2 : ℝ) * t ^ (-2 * (1 + β)) * φk ^ 2) +
      2 * ((inhomKernelDecayConst α β μ) ^ 2 * lam₀ ^ (-2 : ℝ) * t ^ (2 * (μ - β)) * fk ^ 2) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam
  have hlam_inv : lam⁻¹ ≤ lam₀⁻¹ := inv_anti₀ hlam₀ hlam
  have hlam_sq : (lam₀⁻¹) ^ 2 = lam₀ ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one, rpow_sq_eq hlam₀.le]; norm_num
  have h1 := mul_rpow_sq_le_of_abs_le (c := φk) (x := Real.kilbasSaigoHomKernel α β lam t)
    (p := -(1 + β)) (q := -2 * (1 + β))
    (mul_nonneg (homKernelDecayConst_pos hα0 hαβ).le (inv_nonneg.mpr hlam₀.le)) ht
    ((abs_kilbasSaigoHomKernel_le hα0 hα1 hαβ hlam_pos ht).trans
      (by have := (homKernelDecayConst_pos hα0 hαβ).le
          have := Real.rpow_nonneg ht.le (-(1 + β))
          gcongr)) (by ring)
  have h2 := mul_rpow_sq_le_of_abs_le (c := fk) (x := Real.kilbasSaigoInhomKernel α β μ lam t)
    (p := μ - β) (q := 2 * (μ - β))
    (mul_nonneg (inhomKernelDecayConst_pos hα0 hαβ hmu).le (inv_nonneg.mpr hlam₀.le)) ht
    ((abs_kilbasSaigoInhomKernel_le hα0 hα1 hαβ hmu hlam_pos ht).trans
      (by have := (inhomKernelDecayConst_pos hα0 hαβ hmu).le
          have := Real.rpow_nonneg ht.le (μ - β)
          gcongr)) rfl
  simp only [mul_pow, hlam_sq] at h1 h2
  rw [modeKernelSolution_eq]
  exact (add_sq_le_two_mul _ _).trans (by linarith)

private lemma operator_modeKernelSolution_sq_le {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hlam : 0 < lam) (ht : 0 < t) :
    (lam * modeKernelSolution α β μ lam φk fk t) ^ 2 ≤
      2 * ((homKernelDecayConst α β) ^ 2 * t ^ (-2 * (1 + β)) * φk ^ 2) +
      2 * ((inhomKernelDecayConst α β μ) ^ 2 * t ^ (2 * (μ - β)) * fk ^ 2) := by
  have h1 := mul_rpow_sq_le_of_abs_le (c := φk) (x := lam * Real.kilbasSaigoHomKernel α β lam t)
    (p := -(1 + β)) (q := -2 * (1 + β)) (homKernelDecayConst_pos hα0 hαβ).le ht
    (by rw [abs_mul, abs_of_pos hlam]
        calc lam * |Real.kilbasSaigoHomKernel α β lam t|
            ≤ homKernelDecayConst α β * (lam * lam⁻¹) * t ^ (-(1 + β)) :=
              (mul_le_mul_of_nonneg_left (abs_kilbasSaigoHomKernel_le hα0 hα1 hαβ hlam ht)
                hlam.le).trans_eq (by ring)
          _ = homKernelDecayConst α β * t ^ (-(1 + β)) := by
              rw [mul_inv_cancel₀ hlam.ne', mul_one])
    (by ring)
  have h2 := mul_rpow_sq_le_of_abs_le (c := fk)
    (x := lam * Real.kilbasSaigoInhomKernel α β μ lam t)
    (p := μ - β) (q := 2 * (μ - β)) (inhomKernelDecayConst_pos hα0 hαβ hmu).le ht
    (by rw [abs_mul, abs_of_pos hlam]
        calc lam * |Real.kilbasSaigoInhomKernel α β μ lam t|
            ≤ inhomKernelDecayConst α β μ * (lam * lam⁻¹) * t ^ (μ - β) :=
              (mul_le_mul_of_nonneg_left (abs_kilbasSaigoInhomKernel_le hα0 hα1 hαβ hmu hlam ht)
                hlam.le).trans_eq (by ring)
          _ = inhomKernelDecayConst α β μ * t ^ (μ - β) := by
              rw [mul_inv_cancel₀ hlam.ne', mul_one])
    rfl
  rw [modeKernelSolution_eq, mul_add]
  exact (add_sq_le_two_mul _ _).trans (by linarith)

section ForwardConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bessel/Parseval partial-sum decomposition $\|S_n(t)\|^2 \le 2 S_n^1(t) + 2 S_n^2(t)$
(`main.tex`, Section 3, lines 367–396). -/
theorem norm_sq_forwardPartialSum_le_bessel (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (α β μ : ℝ) (φ f : H) (n : ℕ) (t : ℝ) :
    ‖forwardPartialSum v ev α β μ φ f n t‖ ^ 2 ≤
      2 * (∑ k ∈ Finset.range n,
        (v.repr φ k * Real.kilbasSaigoHomKernel α β (ev k) t) ^ 2) +
      2 * (∑ k ∈ Finset.range n,
        (v.repr f k * Real.kilbasSaigoInhomKernel α β μ (ev k) t) ^ 2) := by
  rw [forwardPartialSum_def, norm_sq_finset_range_basis_smul]
  simp only [v.repr_apply_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by rw [modeKernelSolution_eq]; exact add_sq_le_two_mul _ _

/-- Uniform quantitative decay bound for the $n$-th Fourier partial sum $S_n(t)$ for $t > 0$,
with constants $C_1, C_2 > 0$ independent of $\varphi, f, n, t$
(`main.tex`, Section 3, lines 397–412). -/
theorem norm_sq_forwardPartialSum_le (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (φ f : H) (n : ℕ) (t : ℝ), 0 < t →
      ‖forwardPartialSum v ev α β μ φ f n t‖ ^ 2 ≤
        2 * (C₁ * t ^ (-2 * (1 + β)) * ∑ k ∈ Finset.range n, (v.repr φ k) ^ 2) +
        2 * (C₂ * t ^ (2 * (μ - β)) * ∑ k ∈ Finset.range n, (v.repr f k) ^ 2) := by
  refine ⟨(homKernelDecayConst α β) ^ 2 * (ev 0) ^ (-2 : ℝ),
    mul_pos (sq_pos_of_pos (homKernelDecayConst_pos hα0 hαβ)) (Real.rpow_pos_of_pos (hev.1 0) _),
    (inhomKernelDecayConst α β μ) ^ 2 * (ev 0) ^ (-2 : ℝ),
    mul_pos (sq_pos_of_pos (inhomKernelDecayConst_pos hα0 hαβ hmu))
      (Real.rpow_pos_of_pos (hev.1 0) _),
    fun φ f n t ht ↦ ?_⟩
  rw [forwardPartialSum_def, norm_sq_finset_range_basis_smul]
  simp only [v.repr_apply_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hmk := modeKernelSolution_sq_le (φk := ⟪v k, φ⟫_ℝ) (fk := ⟪v k, f⟫_ℝ)
    hα0 hα1 hαβ hmu (hev.1 0) (hev.2.1 (Nat.zero_le k)) ht
  linarith

/-- Uniform quantitative decay bound for the operator partial sum $A S_n(t)$ for $t > 0$,
with constants $C_1, C_2 > 0$ independent of $\varphi, f, n, t$
(`main.tex`, Section 3, eq. `(3.3)` LHS at lines 422–424; using the sufficient order-$1$ upper
bound giving decay $t^{-2(1 + \beta)}$ and $t^{2(\mu - \beta)}$ in place of `(2.1)` and the
sharper lines 444–456 bound). -/
theorem norm_sq_operator_forwardPartialSum_le (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (φ f : H) (n : ℕ) (t : ℝ), 0 < t →
      ‖∑ k ∈ Finset.range n,
        (ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) • v k‖ ^ 2 ≤
        2 * (C₁ * t ^ (-2 * (1 + β)) * ∑ k ∈ Finset.range n, (v.repr φ k) ^ 2) +
        2 * (C₂ * t ^ (2 * (μ - β)) * ∑ k ∈ Finset.range n, (v.repr f k) ^ 2) := by
  refine ⟨(homKernelDecayConst α β) ^ 2, sq_pos_of_pos (homKernelDecayConst_pos hα0 hαβ),
    (inhomKernelDecayConst α β μ) ^ 2, sq_pos_of_pos (inhomKernelDecayConst_pos hα0 hαβ hmu),
    fun φ f n t ht ↦ ?_⟩
  rw [norm_sq_finset_range_basis_smul]
  simp only [v.repr_apply_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hmk := operator_modeKernelSolution_sq_le (φk := ⟪v k, φ⟫_ℝ) (fk := ⟪v k, f⟫_ℝ)
    hα0 hα1 hαβ hmu (hev.1 k) ht
  linarith

private lemma continuousOn_modeKernelSolution {α β μ lam φk fk : ℝ}
    (hα0 : 0 < α) (hαβ : -α < β) :
    ContinuousOn (modeKernelSolution α β μ lam φk fk) (Ioi 0) := by
  have hm := one_add_div_pos hα0 hαβ
  have harg : Continuous fun t : ℝ ↦ -lam * t ^ (α + β) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  have hp : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne'
  have hhom : ContinuousOn (Real.kilbasSaigoHomKernel α β lam) (Ioi 0) := by
    rw [funext (Real.kilbasSaigoHomKernel_def α β lam)]
    exact (hp.div_const _).mul
      ((Real.contDiff_kilbasSaigo hα0 hm (1 + (β - 1) / α)).continuous.comp harg).continuousOn
  have hinhom : ContinuousOn (Real.kilbasSaigoInhomKernel α β μ lam) (Ioi 0) := by
    rw [funext (Real.kilbasSaigoInhomKernel_def α β μ lam)]
    exact (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne')).mul
      ((Real.contDiff_kilbasSaigo hα0 hm (1 + (β + μ) / α)).continuous.comp harg).continuousOn
  exact (continuousOn_const.mul hhom).add (continuousOn_const.mul hinhom)

/-- Square-summability of the Fourier coefficients of `forwardSolutionSeries` at every $t > 0$. -/
theorem summable_modeKernelSolution_sq (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (((summable_repr_sq v φ).mul_left
      (2 * ((homKernelDecayConst α β) ^ 2 * (ev 0) ^ (-2 : ℝ) * t ^ (-2 * (1 + β))))).add
      ((summable_repr_sq v f).mul_left
        (2 * ((inhomKernelDecayConst α β μ) ^ 2 * (ev 0) ^ (-2 : ℝ) * t ^ (2 * (μ - β))))))
  have hmk := modeKernelSolution_sq_le (φk := v.repr φ k) (fk := v.repr f k)
    hα0 hα1 hαβ hmu (hev.1 0) (hev.2.1 (Nat.zero_le k)) ht
  linarith

/-- Unconditional convergence of `forwardSolutionSeries` in $H$ for every $t > 0$. -/
theorem summable_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t • v k :=
  summable_basis_smul_of_summable_sq v
    (summable_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f ht)

/-- Exact $k$-th Fourier coefficient of `forwardSolutionSeries` for $t > 0$. -/
@[simp] theorem repr_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    v.repr (forwardSolutionSeries v ev α β μ φ f t) k =
      modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t :=
  repr_tsum_basis_smul v (summable_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f ht) k

/-- Inner product of `forwardSolutionSeries` with $v_k$ for $t > 0$. -/
theorem inner_basis_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ⟪v k, forwardSolutionSeries v ev α β μ φ f t⟫_ℝ =
      modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t := by
  rw [← v.repr_apply_apply]; exact repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht k

/-- Strong continuity $u \in C((0, \infty); H)$ of `forwardSolutionSeries` (`main.tex`,
line 414). -/
theorem continuousOn_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) :
    ContinuousOn (forwardSolutionSeries v ev α β μ φ f) (Ioi 0) := by
  have hA₁ : 0 ≤ 2 * ((homKernelDecayConst α β) ^ 2 * (ev 0) ^ (-2 : ℝ)) := by
    have := homKernelDecayConst_pos hα0 hαβ; have := Real.rpow_pos_of_pos (hev.1 0) (-2 : ℝ)
    positivity
  have hA₂ : 0 ≤ 2 * ((inhomKernelDecayConst α β μ) ^ 2 * (ev 0) ^ (-2 : ℝ)) := by
    have := inhomKernelDecayConst_pos hα0 hαβ hmu; have := Real.rpow_pos_of_pos (hev.1 0) (-2 : ℝ)
    positivity
  exact continuousOn_tsum_rpow_pair v φ f (p₁ := -2 * (1 + β)) (p₂ := 2 * (μ - β))
    (fun _ ↦ continuousOn_modeKernelSolution hα0 hαβ) hA₁ hA₂ fun t ht k ↦ by
      have hmk := modeKernelSolution_sq_le (φk := v.repr φ k) (fk := v.repr f k)
        hα0 hα1 hαβ hmu (hev.1 0) (hev.2.1 (Nat.zero_le k)) ht
      linarith

/-- Regularity $u(t) \in D(A)$ for every $t > 0$ (`main.tex`, Section 3, lines 425–465). -/
theorem inFractionalDomain_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    InFractionalDomain v ev 1 (forwardSolutionSeries v ev α β μ φ f t) := by
  rw [inFractionalDomain_iff]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (hev.1 k).le _) (sq_nonneg _)) (fun k ↦ ?_)
    (((summable_repr_sq v φ).mul_left
      (2 * ((homKernelDecayConst α β) ^ 2 * t ^ (-2 * (1 + β))))).add
      ((summable_repr_sq v f).mul_left
        (2 * ((inhomKernelDecayConst α β μ) ^ 2 * t ^ (2 * (μ - β))))))
  rw [repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht k,
    show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, ← mul_pow]
  have hmk := operator_modeKernelSolution_sq_le (φk := v.repr φ k) (fk := v.repr f k)
    hα0 hα1 hαβ hmu (hev.1 k) ht
  linarith

private lemma summable_operator_modeKernelSolution_sq (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦
      (ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 := by
  have hdom := inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht
  rw [inFractionalDomain_iff] at hdom
  refine hdom.congr fun k ↦ ?_
  rw [repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht k,
    show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]

/-- Spectral series expansion of $A u(t)$ for $t > 0$ (`main.tex`, Section 3, lines 425–465). -/
theorem fractionalPowApply_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    fractionalPowApply v (fun k ↦ (hev.1 k).le) 1 (forwardSolutionSeries v ev α β μ φ f t)
      (inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht) =
      ∑' k : ℕ, (ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) • v k := by
  apply v.repr.injective; ext k
  rw [v.repr_apply_apply, inner_basis_operatorApply, ← v.repr_apply_apply,
    repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht k,
    repr_tsum_basis_smul v
      (summable_operator_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f ht) k]

/-- Strong continuity $A u \in C((0, \infty); H)$ (`main.tex`, Section 3, lines 466–470). -/
theorem continuousOn_operator_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) :
    ContinuousOn
      (fun t : ℝ ↦ if ht : 0 < t then
        fractionalPowApply v (fun k ↦ (hev.1 k).le) 1 (forwardSolutionSeries v ev α β μ φ f t)
          (inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht)
      else 0) (Ioi 0) := by
  have hA₁ : 0 ≤ 2 * (homKernelDecayConst α β) ^ 2 := by
    have := homKernelDecayConst_pos hα0 hαβ; positivity
  have hA₂ : 0 ≤ 2 * (inhomKernelDecayConst α β μ) ^ 2 := by
    have := inhomKernelDecayConst_pos hα0 hαβ hmu; positivity
  refine (continuousOn_tsum_rpow_pair v φ f
    (c := fun t k ↦ ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t)
    (p₁ := -2 * (1 + β)) (p₂ := 2 * (μ - β))
    (fun _ ↦ continuousOn_const.mul (continuousOn_modeKernelSolution hα0 hαβ))
    hA₁ hA₂ fun t ht k ↦ by
      have hmk := operator_modeKernelSolution_sq_le (φk := v.repr φ k) (fk := v.repr f k)
        hα0 hα1 hαβ hmu (hev.1 k) ht
      linarith).congr fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  simp only [ht0, ↓reduceDIte]
  exact fractionalPowApply_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht0

end ForwardConvergence

end PartialSumBounds

end

end Papers.arxiv_2304_00998
