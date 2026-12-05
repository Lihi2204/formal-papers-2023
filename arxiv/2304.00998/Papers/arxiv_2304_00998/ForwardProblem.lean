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

public import Papers.arxiv_2304_00998.ForwardConvergence

import PaperLib.Analysis.SpecialFunctions.KilbasSaigoBounds
import PaperLib.Analysis.SpecialFunctions.KilbasSaigoMonotonicity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Forward Riemann–Liouville Subdiffusion Problem: Existence and Uniqueness

Formalizes Section 3 and Theorem 1.2 (`\label{th1}`, `\label{ux1}`, `main.tex:205-216`, `333-501`)
of `arXiv:2304.00998v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Term-by-term commutation of `forwardSolutionSeries` with the Riemann–Liouville fractional
  integral $I_{0^+}^{1-\alpha}$ and fractional derivative $\partial_t^\alpha$, initial boundary
  trace $\lim_{t \to 0^+} I_{0^+}^{1-\alpha} u(t) = \varphi$, and verification of the fractional
  PDE $\partial_t^\alpha u(t) + t^\beta A u(t) = t^\mu f$ on $(0, \infty)$.
- Existence (`forwardSolutionSeries_isForwardSolution`), uniqueness on $(0, T]$
  (`eq_forwardSolutionSeries_of_isForwardSolution`), and combined existence and uniqueness
  (`existsUnique_forwardSolution`, Theorem 1.2 `\label{th1}`).
-/

open Filter MeasureTheory PaperLib Set
open scoped InnerProductSpace Topology lp

namespace Papers.arxiv_2304_00998

public section

/-! ### Self-Contained Series and Decay Helpers -/

section ForwardHelpers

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

private lemma sub_sq_le_two_mul (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma exists_rpow_bound_Icc (a b p : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, t ^ p ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne' :
      ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b))
  refine ⟨|M|, abs_nonneg M, fun t ht ↦ ?_⟩
  have h0 : |t ^ p| ≤ |M| := (hM t ht).trans (le_abs_self M)
  rwa [abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha ht.1) p)] at h0

private lemma one_add_div_pos {α β : ℝ} (hα0 : 0 < α) (hαβ : -α < β) : 0 < 1 + β / α := by
  have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
  rw [this]; exact div_pos (by linarith) hα0

private lemma gamma_ratio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.Gamma a / Real.Gamma b :=
  div_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)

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

private lemma kilbasSaigo_neg_le_one_div_sub_inv' {α m t : ℝ}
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

private noncomputable def homKernelDecayConst' (α β : ℝ) : ℝ :=
  (1 / Real.Gamma α) *
    (Real.Gamma (1 + α * (2 * (1 + β / α) - 1 / α)) /
      Real.Gamma (1 + α * (1 + (2 * (1 + β / α) - 1 / α))))⁻¹

private noncomputable def inhomKernelDecayConst' (α β μ : ℝ) : ℝ :=
  (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) *
    (Real.Gamma (1 + α * (1 + (β + μ) / α)) / Real.Gamma (1 + α * (2 + (β + μ) / α)))⁻¹

private lemma homKernelDecayConst'_pos {α β : ℝ} (hα0 : 0 < α) (hαβ : -α < β) :
    0 < homKernelDecayConst' α β := by
  refine mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos hα0)) (inv_pos.mpr (gamma_ratio_pos ?_ ?_))
  · have : 1 + α * (2 * (1 + β / α) - 1 / α) = 2 * (α + β) := by field_simp [hα0.ne']; ring
    linarith
  · have : 1 + α * (1 + (2 * (1 + β / α) - 1 / α)) = 3 * α + 2 * β := by
      field_simp [hα0.ne']; ring
    linarith

private lemma inhomKernelDecayConst'_pos {α β μ : ℝ} (hα0 : 0 < α) (hαβ : -α < β) (hmu : -1 < μ) :
    0 < inhomKernelDecayConst' α β μ := by
  refine mul_pos (gamma_ratio_pos (by linarith) (by linarith))
    (inv_pos.mpr (gamma_ratio_pos ?_ ?_))
  · have : 1 + α * (1 + (β + μ) / α) = α + β + μ + 1 := by field_simp [hα0.ne']; ring
    linarith
  · have : 1 + α * (2 + (β + μ) / α) = 2 * α + β + μ + 1 := by field_simp [hα0.ne']; ring
    linarith

private lemma operator_modeKernelSolution_sq_le' {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hlam : 0 < lam) (ht : 0 < t) :
    (lam * modeKernelSolution α β μ lam φk fk t) ^ 2 ≤
      2 * ((homKernelDecayConst' α β) ^ 2 * t ^ (-2 * (1 + β)) * φk ^ 2) +
      2 * ((inhomKernelDecayConst' α β μ) ^ 2 * t ^ (2 * (μ - β)) * fk ^ 2) := by
  let m : ℝ := 1 + β / α
  have hm : 0 < m := one_add_div_pos hα0 hαβ
  have hl_eq : 1 + (β - 1) / α = m - 1 / α := by dsimp only [m]; field_simp [hα0.ne']; ring
  have hl2 : m - 1 / α < 1 + (β + μ) / α := by
    have : 1 + (β + μ) / α - (m - 1 / α) = (μ + 1) / α := by
      dsimp only [m]; field_simp [hα0.ne']; ring
    linarith [div_pos (by linarith : 0 < μ + 1) hα0]
  let z : ℝ := lam * t ^ (α + β)
  have hz_pos : 0 < z := mul_pos hlam (Real.rpow_pos_of_pos ht _)
  let c₁ : ℝ :=
    Real.Gamma (1 + α * (2 * m - 1 / α)) / Real.Gamma (1 + α * (1 + (2 * m - 1 / α)))
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁, m]
    refine gamma_ratio_pos ?_ ?_
    · have : 1 + α * (2 * (1 + β / α) - 1 / α) = 2 * (α + β) := by field_simp [hα0.ne']; ring
      linarith
    · have : 1 + α * (1 + (2 * (1 + β / α) - 1 / α)) = 3 * α + 2 * β := by
        field_simp [hα0.ne']; ring
      linarith
  let c₂ : ℝ :=
    Real.Gamma (1 + α * (1 + (β + μ) / α)) / Real.Gamma (1 + α * (2 + (β + μ) / α))
  have hc₂ : 0 < c₂ := by
    refine gamma_ratio_pos ?_ ?_
    · have : 1 + α * (1 + (β + μ) / α) = α + β + μ + 1 := by field_simp [hα0.ne']; ring
      linarith
    · have : 1 + α * (2 + (β + μ) / α) = 2 * α + β + μ + 1 := by field_simp [hα0.ne']; ring
      linarith
  have h1 := mul_rpow_sq_le_of_abs_le (c := φk) (x := lam * Real.kilbasSaigoHomKernel α β lam t)
    (p := -(1 + β)) (q := -2 * (1 + β)) (homKernelDecayConst'_pos hα0 hαβ).le ht
    (by rw [Real.kilbasSaigoHomKernel_def, hl_eq,
          show -lam * t ^ (α + β) = -z by dsimp only [z]; ring,
          abs_mul, abs_mul, abs_of_pos hlam,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hα0)),
          abs_of_nonneg (Real.kilbasSaigo_neg_nonneg hα0 hα1 hm le_rfl hz_pos.le)]
        have hE : Real.kilbasSaigo α m (m - 1 / α) (-z) ≤ (c₁ * z)⁻¹ :=
          (kilbasSaigo_neg_le_one_div_sub_inv' hα0 hα1 hm hz_pos.le).trans
            (by rw [inv_eq_one_div]
                exact one_div_le_one_div_of_le (mul_pos hc₁ hz_pos) (by linarith))
        calc lam * ((t ^ (α - 1) / Real.Gamma α) *
              Real.kilbasSaigo α m (m - 1 / α) (-z))
            ≤ lam * ((t ^ (α - 1) / Real.Gamma α) * (c₁ * z)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) hlam.le
          _ = homKernelDecayConst' α β * (lam * lam⁻¹) * (t ^ (α - 1) * (t ^ (α + β))⁻¹) := by
              dsimp only [homKernelDecayConst', c₁, m, z]
              rw [mul_inv, mul_inv]; ring
          _ = homKernelDecayConst' α β * t ^ (-(1 + β)) := by
              rw [mul_inv_cancel₀ hlam.ne', mul_one, rpow_mul_rpow_inv ht,
                show (α - 1) - (α + β) = -(1 + β) by ring])
    (by ring)
  have h2 := mul_rpow_sq_le_of_abs_le (c := fk)
    (x := lam * Real.kilbasSaigoInhomKernel α β μ lam t)
    (p := μ - β) (q := 2 * (μ - β)) (inhomKernelDecayConst'_pos hα0 hαβ hmu).le ht
    (by have hpref : 0 < (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * t ^ (α + μ) :=
          mul_pos (gamma_ratio_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos ht _)
        rw [Real.kilbasSaigoInhomKernel_def, show -lam * t ^ (α + β) = -z by dsimp only [z]; ring,
          abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos hpref,
          abs_of_nonneg (Real.kilbasSaigo_neg_nonneg hα0 hα1 hm hl2.le hz_pos.le)]
        have hE : Real.kilbasSaigo α m (1 + (β + μ) / α) (-z) ≤ (c₂ * z)⁻¹ := by
          refine (Real.kilbasSaigo_neg_le hα0 hα1 hm hl2 hz_pos.le).trans ?_
          rw [inv_eq_one_div,
            show 1 + (1 + (β + μ) / α) = 2 + (β + μ) / α by ring]
          exact one_div_le_one_div_of_le (mul_pos hc₂ hz_pos) (by linarith)
        calc lam * (((Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * t ^ (α + μ)) *
              Real.kilbasSaigo α m (1 + (β + μ) / α) (-z))
            ≤ lam * (((Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * t ^ (α + μ)) *
              (c₂ * z)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hpref.le) hlam.le
          _ = inhomKernelDecayConst' α β μ * (lam * lam⁻¹) *
                (t ^ (α + μ) * (t ^ (α + β))⁻¹) := by
              dsimp only [inhomKernelDecayConst', c₂, z]
              rw [mul_inv, mul_inv]; ring
          _ = inhomKernelDecayConst' α β μ * t ^ (μ - β) := by
              rw [mul_inv_cancel₀ hlam.ne', mul_one, rpow_mul_rpow_inv ht,
                show (α + μ) - (α + β) = μ - β by ring])
    rfl
  rw [modeKernelSolution_eq, mul_add]
  exact (add_sq_le_two_mul _ _).trans (by linarith)

end ForwardHelpers

/-! ### Term-by-Term Fractional Integration, Differentiation, and PDE Verification -/

section FractionalCalculusForward

private lemma continuousOn_sub_rpow_Ioo (t p : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo 0 t) :=
  (continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
    Or.inl (sub_ne_zero.mpr (ne_of_gt hs.2))

private lemma integrableOn_rpow_kernel_aux {α γ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : -1 < γ)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Ioo 0 t) := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have ht2 : 0 < t / 2 := by linarith
  have h0 : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Ioo 0 (t / 2)) := by
    have hint0 : IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 (t / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht2.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hγ)
    refine (hint0.const_mul ((t / 2) ^ (-α) / Real.Gamma (1 - α))).mono'
      (ContinuousOn.aestronglyMeasurable
        (((continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
          Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2])).div_const _ |>.mul
          (continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.1.ne')) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg
      (div_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) hG1α.le)
      (Real.rpow_nonneg hs.1.le _))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht2 (by linarith [hs.2]) (by linarith)) hG1α.le)
      (Real.rpow_nonneg hs.1.le _)
  have h2 : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Ico (t / 2) t) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm]
    simpa [smul_eq_mul, show (1 - α) - 1 = -α by ring] using
      riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable h1α
        (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (by dsimp at *; linarith [hs.1])))
  have hunion : Ioo 0 t = Ioo 0 (t / 2) ∪ Ico (t / 2) t := by
    ext s; simp only [mem_Ioo, mem_union, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge s (t / 2)).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩⟩
  rw [hunion]; exact h0.union h2

private lemma abs_kilbasSaigo_neg_le_one {α m l z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hl : m - 1 / α ≤ l) (hz : 0 ≤ z) :
    |Real.kilbasSaigo α m l (-z)| ≤ 1 := by
  rw [abs_of_nonneg (Real.kilbasSaigo_neg_nonneg hα0 hα1 hm hl hz)]
  exact Real.kilbasSaigo_neg_le_one_of_sub_inv_le hα0 hα1 hm hl hz

private lemma abs_kilbasSaigoHomKernel_le_rpow {α β lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hlam : 0 ≤ lam) (hs : 0 < s) :
    |Real.kilbasSaigoHomKernel α β lam s| ≤ s ^ (α - 1) / Real.Gamma α := by
  have hl_eq : 1 + (β - 1) / α = (1 + β / α) - 1 / α := by field_simp [hα0.ne']; ring
  rw [Real.kilbasSaigoHomKernel_def, abs_mul,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos hα0)),
    hl_eq, show -lam * s ^ (α + β) = -(lam * s ^ (α + β)) by ring]
  exact mul_le_of_le_one_right (by positivity) (abs_kilbasSaigo_neg_le_one hα0 hα1
    (one_add_div_pos hα0 hαβ) le_rfl (mul_nonneg hlam (Real.rpow_nonneg hs.le _)))

private lemma abs_kilbasSaigoInhomKernel_le_rpow {α β μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hlam : 0 ≤ lam) (hs : 0 < s) :
    |Real.kilbasSaigoInhomKernel α β μ lam s| ≤
      (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * s ^ (α + μ) := by
  have hl : (1 + β / α) - 1 / α ≤ 1 + (β + μ) / α := by
    have : (1 + (β + μ) / α) - ((1 + β / α) - 1 / α) = (μ + 1) / α := by
      field_simp [hα0.ne']; ring
    linarith [div_pos (by linarith : 0 < μ + 1) hα0]
  have hpref : 0 < (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) * s ^ (α + μ) :=
    mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos hs _)
  rw [Real.kilbasSaigoInhomKernel_def, abs_mul, abs_of_pos hpref,
    show -lam * s ^ (α + β) = -(lam * s ^ (α + β)) by ring]
  exact mul_le_of_le_one_right hpref.le (abs_kilbasSaigo_neg_le_one hα0 hα1
    (one_add_div_pos hα0 hαβ) hl (mul_nonneg hlam (Real.rpow_nonneg hs.le _)))

private lemma riemannLiouvilleIntegrable_modeKernelSolution {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (modeKernelSolution α β μ lam φk fk) t := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hm := one_add_div_pos hα0 hαβ
  have harg : Continuous fun s : ℝ ↦ -lam * s ^ (α + β) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((Real.contDiff_kilbasSaigo hα0 hm (1 + (β - 1) / α)).continuous.comp harg).continuousOn
      (s := Icc 0 t))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((Real.contDiff_kilbasSaigo hα0 hm (1 + (β + μ) / α)).continuous.comp harg).continuousOn
      (s := Icc 0 t))
  let c0 : ℝ := Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)
  rw [riemannLiouvilleIntegrable_iff]
  refine (((integrableOn_rpow_kernel_aux hα0 hα1 (by linarith : -1 < α - 1) ht).const_mul
      (|φk| * (|M₁| / Real.Gamma α))).add
    ((integrableOn_rpow_kernel_aux hα0 hα1 (by linarith : -1 < α + μ) ht).const_mul
      (|fk| * (|c0| * |M₂|)))).mono'
    (ContinuousOn.aestronglyMeasurable
      (((continuousOn_sub_rpow_Ioo t ((1 - α) - 1)).div_const _).smul
        ((continuousOn_modeKernelSolution hα0 hαβ).mono Ioo_subset_Ioi_self)) measurableSet_Ioo)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [show (1 - α) - 1 = -α by ring, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG1α)]
  have hmode_abs : |modeKernelSolution α β μ lam φk fk s| ≤
      |φk| * (|M₁| / Real.Gamma α) * s ^ (α - 1) + |fk| * (|c0| * |M₂|) * s ^ (α + μ) := by
    rw [modeKernelSolution_eq, Real.kilbasSaigoHomKernel_def, Real.kilbasSaigoInhomKernel_def]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hs.1 _) hGα),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    have h1 := (hM₁ s (Ioo_subset_Icc_self hs)).trans (le_abs_self M₁)
    have h2 := (hM₂ s (Ioo_subset_Icc_self hs)).trans (le_abs_self M₂)
    have h1_term :
        |φk| * (s ^ (α - 1) / Real.Gamma α *
          |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * s ^ (α + β))|) ≤
          |φk| * (|M₁| / Real.Gamma α) * s ^ (α - 1) := by
      calc |φk| * (s ^ (α - 1) / Real.Gamma α *
            |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * s ^ (α + β))|)
          ≤ |φk| * (s ^ (α - 1) / Real.Gamma α * |M₁|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1
                (div_nonneg (Real.rpow_nonneg hs.1.le _) hGα.le))
              (abs_nonneg φk)
        _ = |φk| * (|M₁| / Real.Gamma α) * s ^ (α - 1) := by ring
    have h2_term :
        |fk| * (|Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)| * s ^ (α + μ) *
          |Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * s ^ (α + β))|) ≤
          |fk| * (|c0| * |M₂|) * s ^ (α + μ) := by
      calc |fk| * (|Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)| * s ^ (α + μ) *
            |Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * s ^ (α + β))|)
          ≤ |fk| * (|c0| * s ^ (α + μ) * |M₂|) := by
            dsimp only [c0]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2
                (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hs.1.le _)))
              (abs_nonneg fk)
        _ = |fk| * (|c0| * |M₂|) * s ^ (α + μ) := by ring
    exact add_le_add h1_term h2_term
  refine (mul_le_mul_of_nonneg_left hmode_abs
    (div_nonneg (Real.rpow_nonneg hts.le _) hG1α.le)).trans_eq ?_
  simp only [Pi.add_apply]; ring

private lemma riemannLiouvilleIntegral_modeKernelSolution_eq {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (ht : 0 < t) :
    riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk) t =
      φk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) t +
        fk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) t := by
  have hint_fn : ∀ (a b : ℝ) (g : ℝ → ℝ),
      (∀ s ∈ Ioo 0 t, modeKernelSolution α β μ lam a b s = g s) →
      RiemannLiouvilleIntegrable (1 - α) 0 g t := fun a b g hfg ↦
    riemannLiouvilleIntegrable_iff.mpr
      ((riemannLiouvilleIntegrable_modeKernelSolution (φk := a) (fk := b)
        (lam := lam) hα0 hα1 hαβ hmu ht).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; rw [hfg s hs]))
  have h1 := hint_fn 1 0 (Real.kilbasSaigoHomKernel α β lam) fun _ _ ↦ by
    rw [modeKernelSolution_eq]; ring
  have h2 := hint_fn 0 1 (Real.kilbasSaigoInhomKernel α β μ lam) fun _ _ ↦ by
    rw [modeKernelSolution_eq]; ring
  rw [show modeKernelSolution α β μ lam φk fk =
      (φk • Real.kilbasSaigoHomKernel α β lam) + (fk • Real.kilbasSaigoInhomKernel α β μ lam)
      from rfl, riemannLiouvilleIntegral_add (h1.smul φk) (h2.smul fk),
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul,
    smul_eq_mul, smul_eq_mul]

private lemma differentiableAt_riemannLiouvilleIntegral_modeKernelSolution {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (ht : 0 < t) :
    DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk)) t := by
  have hd1 := Real.differentiableAt_riemannLiouvilleIntegral_kilbasSaigoHomKernel
    (α := α) (β := β) (lam := lam) hα0 hα1 (by linarith) ht
  have hd2 := Real.differentiableAt_riemannLiouvilleIntegral_kilbasSaigoInhomKernel
    (α := α) (β := β) (mu := μ) (lam := lam) hα0 hα1 (by linarith) hmu ht
  refine ((hd1.const_mul φk).add (hd2.const_mul fk)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact riemannLiouvilleIntegral_modeKernelSolution_eq hα0 hα1 hαβ hmu hs

private lemma abs_riemannLiouvilleIntegral_le_of_bound {α γ C t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : -1 < γ) (ht : 0 < t)
    (hg_bd : ∀ s ∈ Ioo 0 t, |g s| ≤ C * s ^ γ) :
    |riemannLiouvilleIntegral (1 - α) 0 g t| ≤
      C * (Real.Gamma (γ + 1) / Real.Gamma ((1 - α) + γ + 1)) * t ^ ((1 - α) + γ) := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hb : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (C * s ^ γ)) (Ioo 0 t) :=
    ((integrableOn_rpow_kernel_aux hα0 hα1 hγ ht).const_mul C).congr
      (Eventually.of_forall fun _ ↦ by ring)
  rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • g s‖
      ≤ ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (C * s ^ γ) := by
        refine norm_integral_le_of_norm_le hb ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [show (1 - α) - 1 = -α by ring, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG1α)]
        exact mul_le_mul_of_nonneg_left (hg_bd s hs)
          (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le)
    _ = C * riemannLiouvilleIntegral (1 - α) 0 (fun s : ℝ ↦ s ^ γ) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          rw [show (1 - α) - 1 = -α by ring, smul_eq_mul]; ring
    _ = C * (Real.Gamma (γ + 1) / Real.Gamma ((1 - α) + γ + 1)) * t ^ ((1 - α) + γ) := by
        have hrpow := riemannLiouvilleIntegral_sub_rpow h1α hγ ht
        simp only [sub_zero] at hrpow; rw [hrpow, mul_assoc]

private lemma abs_riemannLiouvilleIntegral_modeKernelSolution_le {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hlam : 0 ≤ lam) (ht : 0 < t) :
    |riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk) t| ≤
      |φk| + (t ^ (μ + 1) / (μ + 1)) * |fk| := by
  have hhom_int :
      |riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) t| ≤ 1 := by
    refine (abs_riemannLiouvilleIntegral_le_of_bound (g := Real.kilbasSaigoHomKernel α β lam)
      (C := 1 / Real.Gamma α) hα0 hα1 (by linarith : -1 < α - 1) ht
      fun s hs ↦ (abs_kilbasSaigoHomKernel_le_rpow hα0 hα1 hαβ hlam hs.1).trans_eq
        (by ring)).trans_eq ?_
    rw [show (α - 1) + 1 = α by ring, show (1 - α) + (α - 1) + 1 = 1 by ring,
      show (1 - α) + (α - 1) = 0 by ring, Real.Gamma_one, Real.rpow_zero]
    field_simp [(Real.Gamma_pos_of_pos hα0).ne']
  have hinhom_int :
      |riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) t| ≤
        t ^ (μ + 1) / (μ + 1) := by
    refine (abs_riemannLiouvilleIntegral_le_of_bound
      (g := Real.kilbasSaigoInhomKernel α β μ lam) hα0 hα1 (by linarith : -1 < α + μ) ht
      fun s hs ↦ abs_kilbasSaigoInhomKernel_le_rpow hα0 hα1 hαβ hmu hlam hs.1).trans_eq ?_
    rw [show (α + μ) + 1 = μ + α + 1 by ring, show (1 - α) + (α + μ) = μ + 1 by ring,
      Real.Gamma_add_one (by linarith : μ + 1 ≠ 0)]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < μ + α + 1)).ne', (by linarith : μ + 1 ≠ 0)]
  rw [riemannLiouvilleIntegral_modeKernelSolution_eq hα0 hα1 hαβ hmu ht]
  calc |φk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) t +
        fk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) t|
      ≤ |φk| * |riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) t| +
        |fk| * |riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) t| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ |φk| * 1 + |fk| * (t ^ (μ + 1) / (μ + 1)) := by gcongr
    _ = |φk| + (t ^ (μ + 1) / (μ + 1)) * |fk| := by ring

private lemma continuousOn_Ici_of_zero_and_Ioi {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) (hIoi : ContinuousOn g (Ioi 0)) :
    ContinuousOn g (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
  · rw [ContinuousWithinAt, show Ici (0 : ℝ) = {0} ∪ Ioi 0 by ext x; simp [le_iff_eq_or_lt],
      nhdsWithin_union, nhdsWithin_singleton]
    exact Tendsto.sup (tendsto_pure_nhds g 0) hlim
  · exact (hIoi t hpos).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos))

private noncomputable def modeRlIntegralExt (α β μ lam φk fk t : ℝ) : ℝ :=
  if 0 < t then riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk) t else φk

private lemma continuousOn_modeRlIntegralExt {α β μ lam φk fk : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) :
    ContinuousOn (modeRlIntegralExt α β μ lam φk fk) (Ici 0) := by
  refine continuousOn_Ici_of_zero_and_Ioi ?_ ?_
  · rw [show modeRlIntegralExt α β μ lam φk fk 0 = φk by simp [modeRlIntegralExt]]
    refine (tendsto_riemannLiouvilleIntegral_modeKernelSolution (α := α) (β := β) (μ := μ)
      (lam := lam) (φk := φk) (fk := fk) hα0 hα1 (by linarith) hmu).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [modeRlIntegralExt, Set.mem_Ioi.mp ht]
  · intro t ht
    refine ((differentiableAt_riemannLiouvilleIntegral_modeKernelSolution
      (α := α) (β := β) (μ := μ) (lam := lam) (φk := φk) (fk := fk)
      hα0 hα1 hαβ hmu ht).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds ht] with s hs; simp [modeRlIntegralExt, Set.mem_Ioi.mp hs]

private lemma modeRlIntegralExt_sq_le {α β μ lam φk fk T₀ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hlam : 0 ≤ lam)
    (hT₀ : 0 < T₀) (ht : t ∈ Icc 0 T₀) :
    (modeRlIntegralExt α β μ lam φk fk t) ^ 2 ≤
      2 * φk ^ 2 + 2 * ((T₀ ^ (μ + 1) / (μ + 1)) ^ 2 * fk ^ 2) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp only [modeRlIntegralExt, lt_self_iff_false, ↓reduceIte]
    nlinarith [sq_nonneg φk, sq_nonneg ((T₀ ^ (μ + 1) / (μ + 1)) * fk)]
  · simp only [modeRlIntegralExt, hpos, ↓reduceIte]
    have h1 := abs_riemannLiouvilleIntegral_modeKernelSolution_le
      (φk := φk) (fk := fk) hα0 hα1 hαβ hmu hlam hpos
    have ht_pow : t ^ (μ + 1) ≤ T₀ ^ (μ + 1) := Real.rpow_le_rpow hpos.le ht.2 (by linarith)
    have hμ_pos : 0 < μ + 1 := by linarith
    have h2 : |riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk) t| ≤
        |φk| + (T₀ ^ (μ + 1) / (μ + 1)) * |fk| := by
      have : (t ^ (μ + 1) / (μ + 1)) * |fk| ≤ (T₀ ^ (μ + 1) / (μ + 1)) * |fk| := by gcongr
      linarith
    calc (riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk) t) ^ 2
        ≤ (|φk| + (T₀ ^ (μ + 1) / (μ + 1)) * |fk|) ^ 2 :=
          sq_le_sq.mpr (h2.trans_eq (abs_of_nonneg (by positivity)).symm)
      _ ≤ 2 * |φk| ^ 2 + 2 * ((T₀ ^ (μ + 1) / (μ + 1)) * |fk|) ^ 2 := add_sq_le_two_mul _ _
      _ = 2 * φk ^ 2 + 2 * ((T₀ ^ (μ + 1) / (μ + 1)) ^ 2 * fk ^ 2) := by
          rw [sq_abs, mul_pow, sq_abs]

section ForwardPDEProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_forwardSolutionSeries_le_rpow (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {s : ℝ} (hs : 0 < s) :
    ‖forwardSolutionSeries v ev α β μ φ f s‖ ≤
      Real.sqrt (2 * (1 / Real.Gamma α) ^ 2 * ∑' k : ℕ, (v.repr φ k) ^ 2) * s ^ (α - 1) +
        Real.sqrt (2 * (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) ^ 2 *
          ∑' k : ℕ, (v.repr f k) ^ 2) * s ^ (α + μ) := by
  let Cφ : ℝ := Real.sqrt (2 * (1 / Real.Gamma α) ^ 2 * ∑' k : ℕ, (v.repr φ k) ^ 2)
  let Cf : ℝ := Real.sqrt (2 * (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) ^ 2 *
    ∑' k : ℕ, (v.repr f k) ^ 2)
  have hsq : ‖forwardSolutionSeries v ev α β μ φ f s‖ ^ 2 ≤
      (Cφ * s ^ (α - 1) + Cf * s ^ (α + μ)) ^ 2 := by
    rw [forwardSolutionSeries_def,
      norm_sq_tsum_basis_smul v (summable_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f hs)]
    let Kφ : ℝ := 2 * (1 / Real.Gamma α) ^ 2 * s ^ (2 * (α - 1))
    let Kf : ℝ := 2 * (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) ^ 2 * s ^ (2 * (α + μ))
    have htsum_le := Summable.tsum_le_tsum (fun k ↦ by
        have h1 := mul_rpow_sq_le_of_abs_le (c := v.repr φ k)
          (x := Real.kilbasSaigoHomKernel α β (ev k) s)
          (p := α - 1) (q := 2 * (α - 1)) (one_div_nonneg.mpr (Real.Gamma_pos_of_pos hα0).le) hs
          ((abs_kilbasSaigoHomKernel_le_rpow hα0 hα1 hαβ (hev.1 k).le hs).trans_eq (by ring)) rfl
        have h2 := mul_rpow_sq_le_of_abs_le (c := v.repr f k)
          (x := Real.kilbasSaigoInhomKernel α β μ (ev k) s)
          (p := α + μ) (q := 2 * (α + μ)) (gamma_ratio_pos (by linarith) (by linarith)).le hs
          (abs_kilbasSaigoInhomKernel_le_rpow hα0 hα1 hαβ hmu (hev.1 k).le hs) rfl
        rw [modeKernelSolution_eq]
        exact (add_sq_le_two_mul _ _).trans (by dsimp only [Kφ, Kf]; linarith))
      (summable_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f hs)
      (((summable_repr_sq v φ).mul_left Kφ).add ((summable_repr_sq v f).mul_left Kf))
    rw [((summable_repr_sq v φ).mul_left Kφ).tsum_add ((summable_repr_sq v f).mul_left Kf),
      tsum_mul_left, tsum_mul_left] at htsum_le
    have hCφ_sq : Cφ ^ 2 = 2 * (1 / Real.Gamma α) ^ 2 * ∑' k : ℕ, (v.repr φ k) ^ 2 :=
      Real.sq_sqrt (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))
    have hCf_sq : Cf ^ 2 = 2 * (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) ^ 2 *
        ∑' k : ℕ, (v.repr f k) ^ 2 :=
      Real.sq_sqrt (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))
    have hcross : 0 ≤ 2 * (Cφ * s ^ (α - 1)) * (Cf * s ^ (α + μ)) := by positivity
    calc ∑' k : ℕ, (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) s) ^ 2
        ≤ Cφ ^ 2 * (s ^ (α - 1)) ^ 2 + Cf ^ 2 * (s ^ (α + μ)) ^ 2 := by
          rw [hCφ_sq, hCf_sq, rpow_sq_eq hs.le, rpow_sq_eq hs.le]; dsimp only [Kφ, Kf] at htsum_le
          linarith
      _ ≤ (Cφ * s ^ (α - 1) + Cf * s ^ (α + μ)) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (forwardSolutionSeries v ev α β μ φ f s),
    show 0 ≤ Cφ * s ^ (α - 1) + Cf * s ^ (α + μ) by positivity]

private lemma integrableOn_rlKernel_rpow_pair {α μ Cφ Cf t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hmu : -1 < μ) (ht : 0 < t) :
    IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (Cφ * s ^ (α - 1) + Cf * s ^ (α + μ)))
      (Ioo 0 t) :=
  (((integrableOn_rpow_kernel_aux hα0 hα1 (by linarith : -1 < α - 1) ht).const_mul Cφ).add
    ((integrableOn_rpow_kernel_aux hα0 hα1 (by linarith : -1 < α + μ) ht).const_mul Cf)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)

omit [CompleteSpace H] in
/-- Integrability of the Riemann–Liouville fractional integral of order $1 - \alpha$ of
`forwardSolutionSeries` at every $t > 0$. -/
theorem riemannLiouvilleIntegrable_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f) t := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  rw [riemannLiouvilleIntegrable_iff]
  refine (integrableOn_rlKernel_rpow_pair
    (Cφ := Real.sqrt (2 * (1 / Real.Gamma α) ^ 2 * ∑' k : ℕ, (v.repr φ k) ^ 2))
    (Cf := Real.sqrt (2 * (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) ^ 2 *
      ∑' k : ℕ, (v.repr f k) ^ 2)) hα0 hα1 hmu ht).mono'
    (ContinuousOn.aestronglyMeasurable
      (((continuousOn_sub_rpow_Ioo t ((1 - α) - 1)).div_const _).smul
        ((continuousOn_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f).mono Ioo_subset_Ioi_self))
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [show (1 - α) - 1 = -α by ring, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG1α]
  exact mul_le_mul_of_nonneg_left
    (norm_forwardSolutionSeries_le_rpow v hev hα0 hα1 hαβ hmu φ f hs.1)
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le)

omit [CompleteSpace H] in
private lemma summable_modeRlIntegral_smul (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {s : ℝ} (hs : 0 < s) :
    Summable fun k : ℕ ↦
      riemannLiouvilleIntegral (1 - α) 0
        (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k)) s • v k := by
  refine summable_basis_smul_of_summable_sq v ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (((summable_repr_sq v φ).mul_left 2).add
      ((summable_repr_sq v f).mul_left (2 * (s ^ (μ + 1) / (μ + 1)) ^ 2)))
  have hbd := modeRlIntegralExt_sq_le (φk := v.repr φ k) (fk := v.repr f k)
    hα0 hα1 hαβ hmu (hev.1 k).le hs ⟨hs.le, le_rfl⟩
  simp only [modeRlIntegralExt, hs, ↓reduceIte] at hbd; linarith

/-- Term-by-term Riemann–Liouville fractional integral identity
$(I_{0^+}^{1 - \alpha} u)(t) = \sum_{k=0}^\infty (I_{0^+}^{1 - \alpha} u_k)(t) v_k$ for $t > 0$. -/
theorem riemannLiouvilleIntegral_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleIntegral (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f) t =
      ∑' k : ℕ,
        riemannLiouvilleIntegral (1 - α) 0
          (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k)) t • v k := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let Cφ : ℝ := Real.sqrt (2 * (1 / Real.Gamma α) ^ 2 * ∑' k : ℕ, (v.repr φ k) ^ 2)
  let Cf : ℝ := Real.sqrt (2 * (Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)) ^ 2 *
    ∑' k : ℕ, (v.repr f k) ^ 2)
  let bound : ℝ → ℝ := fun s ↦
    ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (Cφ * s ^ (α - 1) + Cf * s ^ (α + μ))
  have hbound_int : Integrable bound (volume.restrict (Ioo 0 t)) :=
    integrableOn_rlKernel_rpow_pair hα0 hα1 hmu ht
  let Fseq : ℕ → ℝ → H := fun n s ↦
    ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • forwardPartialSum v ev α β μ φ f n s
  have hFseq_meas : ∀ n : ℕ, AEStronglyMeasurable (Fseq n) (volume.restrict (Ioo 0 t)) := fun n ↦
    ContinuousOn.aestronglyMeasurable
      (((continuousOn_sub_rpow_Ioo t ((1 - α) - 1)).div_const _).smul
        (continuousOn_finset_range_basis_smul v
          (fun _ ↦ (continuousOn_modeKernelSolution hα0 hαβ).mono Ioo_subset_Ioi_self) n))
      measurableSet_Ioo
  have hFseq_bound : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖Fseq n s‖ ≤ bound s := by
    intro n; filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [Fseq, bound]
    rw [show (1 - α) - 1 = -α by ring, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG1α]
    have hSn_le_u : ‖forwardPartialSum v ev α β μ φ f n s‖ ≤
        ‖forwardSolutionSeries v ev α β μ φ f s‖ := by
      have hsq : ‖forwardPartialSum v ev α β μ φ f n s‖ ^ 2 ≤
          ‖forwardSolutionSeries v ev α β μ φ f s‖ ^ 2 := by
        rw [forwardPartialSum_def, norm_sq_finset_range_basis_smul, forwardSolutionSeries_def,
          norm_sq_tsum_basis_smul v (summable_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f hs.1)]
        exact Summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)
          (summable_modeKernelSolution_sq v hev hα0 hα1 hαβ hmu φ f hs.1)
      nlinarith [norm_nonneg (forwardPartialSum v ev α β μ φ f n s),
        norm_nonneg (forwardSolutionSeries v ev α β μ φ f s)]
    exact mul_le_mul_of_nonneg_left
      (hSn_le_u.trans (norm_forwardSolutionSeries_le_rpow v hev hα0 hα1 hαβ hmu φ f hs.1))
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le)
  have hlim_int := tendsto_integral_of_dominated_convergence bound hFseq_meas hbound_int hFseq_bound
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (summable_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f
          hs.1).hasSum.tendsto_sum_nat.const_smul _)
  have hpartial_eq : ∀ n : ℕ, (∫ s in Ioo 0 t, Fseq n s) =
      ∑ k ∈ Finset.range n,
        riemannLiouvilleIntegral (1 - α) 0
          (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k)) t • v k := by
    intro n; induction n with
    | zero => simp [Fseq, forwardPartialSum_zero]
    | succ n ih =>
      have hk_rl := riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_modeKernelSolution
        (φk := v.repr φ n) (fk := v.repr f n) (lam := ev n) hα0 hα1 hαβ hmu ht)
      have heq_last : (fun s : ℝ ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
          (modeKernelSolution α β μ (ev n) (v.repr φ n) (v.repr f n) s • v n)) =
          fun s : ℝ ↦ (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
            modeKernelSolution α β μ (ev n) (v.repr φ n) (v.repr f n) s) • v n := by
        ext s; rw [smul_smul, smul_eq_mul]
      have hfun : Fseq (n + 1) = Fseq n + fun s : ℝ ↦
          ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
            (modeKernelSolution α β μ (ev n) (v.repr φ n) (v.repr f n) s • v n) := by
        ext s; dsimp only [Fseq, Pi.add_apply]; rw [forwardPartialSum_succ, smul_add]
      rw [hfun]; simp only [Pi.add_apply]
      rw [integral_add (hbound_int.mono' (hFseq_meas n) (hFseq_bound n))
        (heq_last ▸ hk_rl.smul_const (v n)), ih, Finset.sum_range_succ, heq_last,
        integral_smul_const, riemannLiouvilleIntegral_def]
  rw [riemannLiouvilleIntegral_def]
  exact tendsto_nhds_unique (hlim_int.congr hpartial_eq)
    (summable_modeRlIntegral_smul v hev hα0 hα1 hαβ hmu φ f ht).hasSum.tendsto_sum_nat

/-- Continuity of the extended fractional integral $t \mapsto \mathrm{update}(I_{0^+}^{1-\alpha} u,
0, \varphi)(t)$ on $[0, \infty)$ (`main.tex`, Definition 1.1). -/
theorem continuousOn_update_riemannLiouvilleIntegral_forwardSolutionSeries
    (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) :
    ContinuousOn
      (Function.update
        (riemannLiouvilleIntegral (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f)) 0 φ)
      (Ici 0) := by
  let Fext : ℝ → H := fun t ↦ ∑' k : ℕ,
    modeRlIntegralExt α β μ (ev k) (v.repr φ k) (v.repr f k) t • v k
  have hFext_cont : ContinuousOn Fext (Ici 0) := by
    intro t ht
    let T₀ : ℝ := t + 1
    have hT₀ : 0 < T₀ := by dsimp only [T₀]; linarith [Set.mem_Ici.mp ht]
    have hIcc : ContinuousOn Fext (Icc 0 T₀) := continuousOn_basis_smul_of_sq_bound v
      (fun _ ↦ (continuousOn_modeRlIntegralExt hα0 hα1 hαβ hmu).mono Icc_subset_Ici_self)
      (((summable_repr_sq v φ).mul_left 2).add
        ((summable_repr_sq v f).mul_left (2 * (T₀ ^ (μ + 1) / (μ + 1)) ^ 2)))
      fun s hs k ↦ (modeRlIntegralExt_sq_le (φk := v.repr φ k) (fk := v.repr f k)
        hα0 hα1 hαβ hmu (hev.1 k).le hT₀ hs).trans_eq (by ring)
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
    · exact (hIcc 0 ⟨le_rfl, hT₀.le⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds hT₀))
    · exact ((hIcc.mono Ioo_subset_Icc_self).continuousAt
        (Ioo_mem_nhds hpos (by dsimp only [T₀]; linarith))).continuousWithinAt
  refine hFext_cont.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
  · simp only [Function.update_self]; dsimp only [Fext]
    rw [show (fun k : ℕ ↦ modeRlIntegralExt α β μ (ev k) (v.repr φ k) (v.repr f k) 0 • v k) =
      fun k : ℕ ↦ v.repr φ k • v k by ext k; simp [modeRlIntegralExt], (v.hasSum_repr φ).tsum_eq]
  · simp only [Function.update_of_ne hpos.ne']
    rw [riemannLiouvilleIntegral_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f hpos]
    exact tsum_congr fun k ↦ by simp [modeRlIntegralExt, hpos]

/-- Continuity of $t \mapsto (I_{0^+}^{1 - \alpha} u)(t)$ on $(0, \infty)$. -/
theorem continuousOn_riemannLiouvilleIntegral_forwardSolutionSeries
    (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) :
    ContinuousOn
      (riemannLiouvilleIntegral (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f)) (Ioi 0) :=
  ((continuousOn_update_riemannLiouvilleIntegral_forwardSolutionSeries
    v hev hα0 hα1 hαβ hmu φ f).mono Ioi_subset_Ici_self).congr fun _ ht ↦
      (Function.update_of_ne (Set.mem_Ioi.mp ht).ne' _ _).symm

/-- Initial boundary trace $\lim_{t \to 0^+} (I_{0^+}^{1 - \alpha} u)(t) = \varphi$
(`main.tex`, eq. `(1.2)`). -/
theorem tendsto_riemannLiouvilleIntegral_forwardSolutionSeries
    (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) :
    Tendsto (riemannLiouvilleIntegral (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f))
      (𝓝[>] 0) (𝓝 φ) := by
  have hcont := continuousOn_update_riemannLiouvilleIntegral_forwardSolutionSeries
    v hev hα0 hα1 hαβ hmu φ f 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
  rw [ContinuousWithinAt, Function.update_self] at hcont
  refine (hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [Function.update_of_ne (Set.mem_Ioi.mp ht).ne']

/-- Differentiability of $t \mapsto (I_{0^+}^{1 - \alpha} u)(t)$ on $(0, \infty)$, exact
term-by-term fractional derivative formula, and continuity of $\partial_t^\alpha u$ on
$(0, \infty)$ (`main.tex`, Section 3, lines 466–470). -/
theorem differentiableOn_and_riemannLiouvilleDeriv_forwardSolutionSeries
    (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) :
    DifferentiableOn ℝ
        (riemannLiouvilleIntegral (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f)) (Ioi 0) ∧
      (∀ {t : ℝ}, 0 < t →
        riemannLiouvilleDeriv α 0 (forwardSolutionSeries v ev α β μ φ f) t =
          ∑' k : ℕ,
            (t ^ μ * v.repr f k -
              ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) •
                v k) ∧
      ContinuousOn (riemannLiouvilleDeriv α 0 (forwardSolutionSeries v ev α β μ φ f)) (Ioi 0) := by
  let F : ℝ → H := fun t ↦ ∑' k : ℕ,
    riemannLiouvilleIntegral (1 - α) 0
      (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k)) t • v k
  let D : ℝ → H := fun t ↦ ∑' k : ℕ,
    (t ^ μ * v.repr f k -
      ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) • v k
  have hD_bound_Icc : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ w : ℕ → ℝ, Summable w ∧
        ∀ t ∈ Icc a b, ∀ k : ℕ,
          (t ^ μ * v.repr f k -
            ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 ≤
              w k := by
    intro a b ha _
    obtain ⟨M₁, _, hM₁⟩ := exists_rpow_bound_Icc a b (2 * μ) ha
    obtain ⟨M₂, _, hM₂⟩ := exists_rpow_bound_Icc a b (-2 : ℝ) ha
    let Cφ : ℝ := 4 * (homKernelDecayConst' α β) ^ 2 * M₂
    let Cf : ℝ := 2 * M₁ + 4 * (inhomKernelDecayConst' α β μ) ^ 2 * M₁
    refine ⟨fun k ↦ Cφ * (v.repr φ k) ^ 2 + Cf * (v.repr f k) ^ 2,
      ((summable_repr_sq v φ).mul_left Cφ).add ((summable_repr_sq v f).mul_left Cf),
      fun t ht k ↦ ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hterm1 : (t ^ μ * v.repr f k) ^ 2 ≤ M₁ * (v.repr f k) ^ 2 := by
      rw [mul_pow, rpow_sq_eq ht0.le]; exact mul_le_mul_of_nonneg_right (hM₁ t ht) (sq_nonneg _)
    have hop := operator_modeKernelSolution_sq_le' (φk := v.repr φ k) (fk := v.repr f k)
      hα0 hα1 hαβ hmu (hev.1 k) ht0
    have hpow2 : t ^ (2 * β) * t ^ (-2 * (1 + β)) ≤ M₂ := by
      rw [← Real.rpow_add ht0, show 2 * β + -2 * (1 + β) = (-2 : ℝ) by ring]; exact hM₂ t ht
    have hpow3 : t ^ (2 * β) * t ^ (2 * (μ - β)) ≤ M₁ := by
      rw [← Real.rpow_add ht0, show 2 * β + 2 * (μ - β) = 2 * μ by ring]; exact hM₁ t ht
    have hp1 : 2 * (homKernelDecayConst' α β) ^ 2 * (t ^ (2 * β) * t ^ (-2 * (1 + β))) *
        (v.repr φ k) ^ 2 ≤ 2 * (homKernelDecayConst' α β) ^ 2 * M₂ * (v.repr φ k) ^ 2 := by
      gcongr
    have hp2 : 2 * (inhomKernelDecayConst' α β μ) ^ 2 * (t ^ (2 * β) * t ^ (2 * (μ - β))) *
        (v.repr f k) ^ 2 ≤ 2 * (inhomKernelDecayConst' α β μ) ^ 2 * M₁ * (v.repr f k) ^ 2 := by
      gcongr
    have hterm2 :
        (ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 ≤
          2 * (homKernelDecayConst' α β) ^ 2 * M₂ * (v.repr φ k) ^ 2 +
          2 * (inhomKernelDecayConst' α β μ) ^ 2 * M₁ * (v.repr f k) ^ 2 := by
      rw [show (ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 =
        t ^ (2 * β) * (ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 by
        rw [← rpow_sq_eq ht0.le]; ring]
      exact (mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg ht0.le _)).trans (by linarith)
    dsimp only [Cφ, Cf]; exact (sub_sq_le_two_mul _ _).trans (by linarith)
  have hF_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt F (D t) t := by
    intro t ht
    obtain ⟨w, hw_sum, hw_bd⟩ := hD_bound_Icc (t / 2) (t + 1) (half_pos ht) (by linarith)
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((tendstoUniformlyOn_basis_smul_of_sq_bound v hw_sum hw_bd).mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun n s hs ↦ ?_)
      (fun s hs ↦ (summable_modeRlIntegral_smul v hev hα0 hα1 hαβ hmu φ f
        (by linarith [hs.1])).hasSum.tendsto_sum_nat)
      ⟨by linarith, by linarith⟩
    have hs0 : 0 < s := by linarith [hs.1]
    simpa [Finset.sum_apply] using HasDerivAt.fun_sum (u := Finset.range n) fun k _ ↦ by
      have hd := differentiableAt_riemannLiouvilleIntegral_modeKernelSolution
        (α := α) (β := β) (μ := μ) (lam := ev k) (φk := v.repr φ k) (fk := v.repr f k)
        hα0 hα1 hαβ hmu hs0
      have hode := riemannLiouvilleDeriv_modeKernelSolution
        (α := α) (β := β) (μ := μ) (lam := ev k) (φk := v.repr φ k) (fk := v.repr f k)
        hα0 hα1 (by linarith) hmu hs0
      rw [riemannLiouvilleDeriv_def] at hode
      simpa [show deriv (riemannLiouvilleIntegral (1 - α) 0
          (modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k))) s =
          s ^ μ * v.repr f k -
            ev k * s ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) s by
        linarith] using hd.hasDerivAt.smul_const (v k)
  have hrl_hasDeriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt
        (riemannLiouvilleIntegral (1 - α) 0 (forwardSolutionSeries v ev α β μ φ f)) (D t) t :=
    fun {t} ht ↦ (hF_hasDeriv t ht).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs
          exact riemannLiouvilleIntegral_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f hs)
  have hD_cont : ContinuousOn D (Ioi 0) := by
    refine continuousOn_Ioi_of_Icc fun a b ha hab ↦ ?_
    obtain ⟨w, hw_sum, hw_bd⟩ := hD_bound_Icc a b ha hab
    have hIcc_pos : ∀ t ∈ Icc a b, 0 < t := fun t ht ↦ lt_of_lt_of_le ha ht.1
    exact continuousOn_basis_smul_of_sq_bound v (fun k ↦
      ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_pos t ht).ne').mul
        continuousOn_const).sub
      ((continuousOn_const.mul
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_pos t ht).ne')).mul
        ((continuousOn_modeKernelSolution hα0 hαβ).mono fun t ht ↦ hIcc_pos t ht))) hw_sum hw_bd
  refine ⟨fun t ht ↦ (hrl_hasDeriv ht).differentiableAt.differentiableWithinAt,
    fun {t} ht ↦ ?_, ?_⟩
  · rw [riemannLiouvilleDeriv_def, (hrl_hasDeriv ht).deriv]
  · exact hD_cont.congr fun t ht ↦ by rw [riemannLiouvilleDeriv_def, (hrl_hasDeriv ht).deriv]

/-- Verification of the fractional partial differential equation
$\partial_t^\alpha u(t) + t^\beta A u(t) = t^\mu f$ for all $t > 0$ (`main.tex`, eq. `(1.2)`). -/
theorem pde_forwardSolutionSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ)
    (φ f : H) {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleDeriv α 0 (forwardSolutionSeries v ev α β μ φ f) t +
      (t ^ β) • fractionalPowApply v (fun k ↦ (hev.1 k).le) 1
        (forwardSolutionSeries v ev α β μ φ f t)
        (inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht) =
      (t ^ μ) • f := by
  obtain ⟨_, hderiv_eq, _⟩ :=
    differentiableOn_and_riemannLiouvilleDeriv_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f
  have hdom := inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht
  rw [inFractionalDomain_iff] at hdom
  have hop_sq : Summable fun k : ℕ ↦
      (ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 :=
    hdom.congr fun k ↦ by
      rw [repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht k,
        show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have hD_sq : Summable fun k : ℕ ↦
      (t ^ μ * v.repr f k -
        ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have h1 : (t ^ μ * v.repr f k) ^ 2 = (t ^ μ) ^ 2 * (v.repr f k) ^ 2 := by ring
      have h2 : (ev k * t ^ β * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 =
          (t ^ β) ^ 2 *
            (ev k * modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k) t) ^ 2 := by
        ring
      exact (sub_sq_le_two_mul _ _).trans (by linarith))
      (((summable_repr_sq v f).mul_left (2 * (t ^ μ) ^ 2)).add
        (hop_sq.mul_left (2 * (t ^ β) ^ 2)))
  apply v.repr.injective; ext k
  rw [v.repr_apply_apply, inner_add_right, inner_smul_right,
    v.repr_apply_apply (t ^ μ • f) k, inner_smul_right,
    hderiv_eq ht, ← v.repr_apply_apply, repr_tsum_basis_smul v hD_sq k,
    inner_basis_operatorApply v (fun k ↦ (hev.1 k).le)
      (forwardSolutionSeries v ev α β μ φ f t)
      (inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht) k,
    ← v.repr_apply_apply, repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht k,
    v.repr_apply_apply f k]
  ring

/-- Existence of a strong solution to the forward problem (`main.tex`, Theorem 1.2, `\label{th1}`,
eq. `(1.5)`): for any $\varphi, f \in H$, the Fourier–Kilbas–Saigo series
`forwardSolutionSeries v ev α β μ φ f` satisfies all regularity, initial trace, and PDE conditions
of Definition 1.1. -/
theorem forwardSolutionSeries_isForwardSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (φ f : H) :
    IsForwardSolution v (fun k ↦ (hev.1 k).le) α β μ T φ f
      (forwardSolutionSeries v ev α β μ φ f) where
  continuousOn_pos := continuousOn_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f
  rlIntegrable_pos _ ht :=
    riemannLiouvilleIntegrable_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht
  continuousOn_rlIntegral :=
    continuousOn_update_riemannLiouvilleIntegral_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f
  differentiableOn_rlIntegral :=
    (differentiableOn_and_riemannLiouvilleDeriv_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f).1
  continuousOn_rlDeriv :=
    (differentiableOn_and_riemannLiouvilleDeriv_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f).2.2
  mem_domain_pos _ ht :=
    inFractionalDomain_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht
  continuousOn_operator :=
    continuousOn_operator_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f
  pde _ ht := pde_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht.1
  init := tendsto_riemannLiouvilleIntegral_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f

end ForwardPDEProof

end FractionalCalculusForward

/-! ### Uniqueness of Strong Solutions and Theorem 1.2 -/

section Uniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniqueness of strong solutions to the forward problem on $(0, T]$ (`main.tex`, Section 3,
lines 472–500). -/
theorem eq_forwardSolutionSeries_of_isForwardSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hT : 0 < T)
    {φ f : H} {u : ℝ → H}
    (hsol : IsForwardSolution v (fun k ↦ (hev.1 k).le) α β μ T φ f u) :
    ∀ t ∈ Ioc 0 T, u t = forwardSolutionSeries v ev α β μ φ f t := by
  intro t ht
  apply v.repr.injective; ext k
  rw [v.repr_apply_apply, repr_forwardSolutionSeries v hev hα0 hα1 hαβ hmu φ f ht.1 k]
  let u_ex : ℝ → ℝ := modeKernelSolution α β μ (ev k) (v.repr φ k) (v.repr f k)
  let y : ℝ → ℝ := fun s ↦ ⟪v k, u s⟫_ℝ - u_ex s
  have hu_k_int : ∀ {s : ℝ}, 0 < s →
      RiemannLiouvilleIntegrable (1 - α) 0 (fun r ↦ ⟪v k, u r⟫_ℝ) s := fun {s} hs ↦
    riemannLiouvilleIntegrable_iff.mpr (((innerSL ℝ (v k)).integrable_comp
      (riemannLiouvilleIntegrable_iff.mp (hsol.rlIntegrable_pos s hs))).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
          simp [innerSL_apply_apply, smul_eq_mul]))
  have hy_F_eq : ∀ {s : ℝ}, 0 < s →
      riemannLiouvilleIntegral (1 - α) 0 y s =
        ⟪v k, riemannLiouvilleIntegral (1 - α) 0 u s⟫_ℝ -
          riemannLiouvilleIntegral (1 - α) 0 u_ex s := fun {s} hs ↦ by
    rw [show y = (fun r ↦ ⟪v k, u r⟫_ℝ) - u_ex from rfl,
      riemannLiouvilleIntegral_sub (hu_k_int hs)
        (riemannLiouvilleIntegrable_modeKernelSolution hα0 hα1 hαβ hmu hs),
      inner_basis_riemannLiouvilleIntegral v α (hsol.rlIntegrable_pos s hs) k]
  have hy_F_ev : ∀ {s : ℝ}, 0 < s →
      riemannLiouvilleIntegral (1 - α) 0 y =ᶠ[nhds s]
        fun r ↦ ⟪v k, riemannLiouvilleIntegral (1 - α) 0 u r⟫_ℝ -
          riemannLiouvilleIntegral (1 - α) 0 u_ex r := fun {s} hs ↦ by
    filter_upwards [Ioi_mem_nhds hs] with r hr; exact hy_F_eq hr
  have hy_F_zero : riemannLiouvilleIntegral (1 - α) 0 y 0 = 0 :=
    riemannLiouvilleIntegral_of_le le_rfl y
  have hy_F_lim : Tendsto (riemannLiouvilleIntegral (1 - α) 0 y) (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun s : ℝ ↦ riemannLiouvilleIntegral (1 - α) 0 (fun r ↦ ⟪v k, u r⟫_ℝ) s -
        riemannLiouvilleIntegral (1 - α) 0 u_ex s) (𝓝[>] 0) (𝓝 0) := by
      simpa [u_ex, v.repr_apply_apply] using (hsol.mode_init v k).sub
        (tendsto_riemannLiouvilleIntegral_modeKernelSolution (α := α) (β := β) (μ := μ)
          (lam := ev k) (φk := ⟪v k, φ⟫_ℝ) (fk := ⟪v k, f⟫_ℝ) hα0 hα1 (by linarith) hmu)
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hpos : 0 < s := Set.mem_Ioi.mp hs
    rw [hy_F_eq hpos, inner_basis_riemannLiouvilleIntegral v α (hsol.rlIntegrable_pos s hpos) k]
  have hy_F_hasDeriv : ∀ {s : ℝ}, 0 < s →
      HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 y)
        (⟪v k, riemannLiouvilleDeriv α 0 u s⟫_ℝ - riemannLiouvilleDeriv α 0 u_ex s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun r ↦ ⟪v k, riemannLiouvilleIntegral (1 - α) 0 u r⟫_ℝ)
        (⟪v k, riemannLiouvilleDeriv α 0 u s⟫_ℝ) s := by
      simpa only [Function.comp_def, innerSL_apply_apply, riemannLiouvilleDeriv_def] using
        (innerSL ℝ (v k)).hasFDerivAt.comp_hasDerivAt s
          ((hsol.differentiableOn_rlIntegral s hs).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have hd2 := (differentiableAt_riemannLiouvilleIntegral_modeKernelSolution
      (α := α) (β := β) (μ := μ) (lam := ev k) (φk := v.repr φ k) (fk := v.repr f k)
      hα0 hα1 hαβ hmu hs).hasDerivAt
    exact (hd1.sub hd2).congr_of_eventuallyEq (hy_F_ev hs)
  have hy_zero := Real.eq_zero_of_riemannLiouvilleDeriv_add_rpow_mul_eq_zero hα0 hα1 hαβ hT
    ((((innerSL ℝ (v k)).continuous.comp_continuousOn hsol.continuousOn_pos).sub
      (continuousOn_modeKernelSolution hα0 hαβ)).mono Ioc_subset_Ioi_self)
    (fun _ hs ↦
      (hu_k_int hs.1).sub (riemannLiouvilleIntegrable_modeKernelSolution hα0 hα1 hαβ hmu hs.1))
    ((continuousOn_Ici_of_zero_and_Ioi (hy_F_zero.symm ▸ hy_F_lim)
      fun _ hs ↦ (hy_F_hasDeriv hs).differentiableAt.continuousAt.continuousWithinAt).mono
      Icc_subset_Ici_self)
    (fun _ hs ↦ (hy_F_hasDeriv hs.1).differentiableAt.differentiableWithinAt) hy_F_zero
    fun s hs ↦ by
      have hode1 := hsol.mode_ode v k hs
      rw [inner_basis_riemannLiouvilleDeriv v hsol hs.1 k] at hode1
      have hode2 := riemannLiouvilleDeriv_modeKernelSolution
        (α := α) (β := β) (μ := μ) (lam := ev k) (φk := v.repr φ k) (fk := v.repr f k)
        hα0 hα1 (by linarith) hmu hs.1
      rw [riemannLiouvilleDeriv_def]
      change deriv (riemannLiouvilleIntegral (1 - α) 0 y) s + ev k * s ^ β * y s = 0
      rw [(hy_F_hasDeriv hs.1).deriv]
      dsimp only [y, u_ex] at hode2 ⊢; simp only [← v.repr_apply_apply] at hode1 ⊢; linarith
  have hyt := hy_zero t ht
  simp only [Pi.sub_apply, Function.comp_apply, innerSL_apply_apply] at hyt
  linarith

/-- Existence and uniqueness of a strong solution $u(t)$ to the forward subdiffusion problem
(`main.tex`, Theorem 1.2, `\label{th1}`, eqs. `(1.2)`, `(1.5)`): for any $\varphi, f \in H$,
there exists a strong solution $u(t)$ given on $(0, T]$ by the unique Fourier–Kilbas–Saigo
series `forwardSolutionSeries v ev α β μ φ f`. -/
theorem existsUnique_forwardSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hmu : -1 < μ) (hT : 0 < T)
    (φ f : H) :
    ∃ u : ℝ → H,
      IsForwardSolution v (fun k ↦ (hev.1 k).le) α β μ T φ f u ∧
      (∀ u' : ℝ → H,
        IsForwardSolution v (fun k ↦ (hev.1 k).le) α β μ T φ f u' →
        ∀ t ∈ Ioc 0 T, u' t = u t) :=
  ⟨forwardSolutionSeries v ev α β μ φ f,
    forwardSolutionSeries_isForwardSolution v hev hα0 hα1 hαβ hmu φ f,
    fun _ hu' ↦ eq_forwardSolutionSeries_of_isForwardSolution v hev hα0 hα1 hαβ hmu hT hu'⟩

end Uniqueness

end

end Papers.arxiv_2304_00998
