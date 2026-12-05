module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.JacobiFiniteSection

import Mathlib.Data.Finset.Sort

/-!
# Sobolev Lifting, Whole-Line SSQV Eigenbasis, and Truncated Operator `B_α^{(N)}`

This module bridges the even/odd half-line spectral theory (`JacobiFiniteSection`) to the
whole-line spatial-spectral operator `wholeLineSSQVOp α` and its `(2N + 1)`-dimensional truncation
`B_α^{(N)}` on `AddCircle.Sobolev 1 1` (`Section 3`, `Theorem 2` of `arXiv:2304.13239`):

1. **Sobolev lifting (`sobolevOfSSQVDomain`)**: any Hermitian sequence in
   `(wholeLineSSQVOp α).domain` (`α > 0`) belongs to `AddCircle.Sobolev 1 1`, with `H^1` norm
   controlled by `‖ψ‖²` and `re ⟪ψ, wholeLineSSQVOp α ψ⟫`.
2. **Ordered merge and whole-line eigenbasis (`mergeEquiv`, `ssqvEigenbasis`, `ssqvEigenSobolev`)**:
   merging the strictly monotone disjoint real eigenbases of `opEven α` and `opOdd α` yields a
   Hermitian ordered eigenbasis of `wholeLineSSQVOp α`, strict monotonicity of its spectrum, and an
   `L²`-orthonormal sequence of `AddCircle.Sobolev 1 1` eigenvectors.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Matrix Real

namespace Papers.arxiv_2304_13239

local instance instFactZeroLtOneSSQV : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section SobolevLifting

/-- Lift any Hermitian element `ψ ∈ (wholeLineSSQVOp α).domain` (`α > 0`) to `AddCircle.Sobolev 1 1`
with matching Fourier coefficients. -/
def sobolevOfSSQVDomain {α : ℝ} (hα : 0 < α) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hψ : ψ ∈ (wholeLineSSQVOp α).domain) (hherm : ∀ k : ℤ, ψ (-k) = star (ψ k)) :
    AddCircle.Sobolev 1 1 :=
  ⟨⟨ψ, by
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    have hmem := (mem_wholeLineSSQVOp_domain_iff α ψ).mp hψ
    have hs := (memℓp_gen_iff (by norm_num)).mp hmem
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.real_smul] at hs
    refine (hs.mul_left (1 + 2 / α)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hw : TauCeti.CircleSobolev.weight ((1 : ℕ) : ℝ) k = 1 + |(k : ℝ)| := by
      rw [TauCeti.CircleSobolev.weight_def, Nat.cast_one, Real.rpow_one]
    rw [hw]
    change ((1 + |(k : ℝ)|) * ‖ψ k‖) ^ 2 ≤
      (1 + 2 / α) * ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ ^ 2
    have hsq1 : (1 + |(k : ℝ)|) ^ 2 ≤ 2 + 2 * (k : ℝ) ^ 2 := by
      have h1 : (1 + |(k : ℝ)|) ^ 2 = 1 + 2 * |(k : ℝ)| + (k : ℝ) ^ 2 := by
        rw [add_pow_two, one_pow, mul_one, sq_abs]
      nlinarith [sq_nonneg (|(k : ℝ)| - 1)]
    have hsq2 : 2 + 2 * (k : ℝ) ^ 2 ≤ (1 + 2 / α) * (α * (k : ℝ) ^ 2 + 2) ^ 2 := by
      have hk_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
      have hlin : 2 + 2 * (k : ℝ) ^ 2 ≤ (1 + 2 / α) * (α * (k : ℝ) ^ 2 + 2) := by
        have : (1 + 2 / α) * (α * (k : ℝ) ^ 2 + 2) - (2 + 2 * (k : ℝ) ^ 2) =
            α * (k : ℝ) ^ 2 + 4 / α := by
          field_simp [hα.ne']; ring
        have hnonneg : 0 ≤ α * (k : ℝ) ^ 2 + 4 / α := by positivity
        linarith
      have hsq_le : α * (k : ℝ) ^ 2 + 2 ≤ (α * (k : ℝ) ^ 2 + 2) ^ 2 := by
        nlinarith [mul_nonneg hα.le hk_nn]
      exact hlin.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    rw [mul_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    calc (1 + |(k : ℝ)|) ^ 2 * ‖ψ k‖ ^ 2
        ≤ ((1 + 2 / α) * (α * (k : ℝ) ^ 2 + 2) ^ 2) * ‖ψ k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hsq1.trans hsq2) (sq_nonneg _)
      _ = (1 + 2 / α) * ((α * (k : ℝ) ^ 2 + 2) ^ 2 * ‖ψ k‖ ^ 2) := by ring⟩, hherm⟩

@[simp]
theorem sobolevOfSSQVDomain_coeff {α : ℝ} (hα : 0 < α) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hψ : ψ ∈ (wholeLineSSQVOp α).domain) (hherm : ∀ k : ℤ, ψ (-k) = star (ψ k)) (k : ℤ) :
    (sobolevOfSSQVDomain hα ψ hψ hherm).coeff k = ψ k := by
  unfold sobolevOfSSQVDomain; rfl

theorem fourierSeqCLM_inclusion_sobolevOfSSQVDomain {α : ℝ} (hα : 0 < α)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (hψ : ψ ∈ (wholeLineSSQVOp α).domain)
    (hherm : ∀ k : ℤ, ψ (-k) = star (ψ k)) :
    fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
      (sobolevOfSSQVDomain hα ψ hψ hherm)) = ψ := by
  ext k
  rw [fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion, sobolevOfSSQVDomain_coeff]

theorem inner_toLp_sobolev_eq_re_lp {u v : AddCircle.Sobolev 1 1} :
    ⟪AddCircle.Sobolev.toLp 1 1 u, AddCircle.Sobolev.toLp 1 1 v⟫_ℝ =
      (⟪fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) u),
        fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) v)⟫_ℂ).re := by
  rw [inner_fourierSeqCLM_re, ← (AddCircle.Sobolev.equivLpZero 1).inner_map_map]
  simp only [← AddCircle.Sobolev.toLp_zero 1, AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1)]

/-- `H¹`-norm control on `AddCircle.Sobolev 1 1` in terms of `ℓ²`-norm and the `wholeLineSSQVOp α`
quadratic form. -/
theorem sobolev_norm_sq_le_wholeLineSSQVOp {α : ℝ} (hα : 0 < α) (u : AddCircle.Sobolev 1 1)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ∈ (wholeLineSSQVOp α).domain)
    (hcoeff : ∀ k : ℤ, u.coeff k = ψ k) :
    ‖u‖ ^ 2 ≤ ‖ψ‖ ^ 2 + (4 * Real.pi ^ 2 / α) * RCLike.re ⟪ψ, wholeLineSSQVOp α ⟨ψ, hψ⟩⟫_ℂ := by
  have hs0 : Summable (fun k : ℤ ↦ ‖ψ k‖ ^ 2) := summable_lp_norm_sq_z ψ
  have hs_α : Summable (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2) := by
    have hmem := (mem_wholeLineSSQVOp_domain_iff α ψ).mp hψ
    have hs := (memℓp_gen_iff (by norm_num)).mp hmem
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.real_smul] at hs
    refine ((hs.add hs0).mul_left (1 / 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk_le : α * (k : ℝ) ^ 2 ≤ ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have hm1 : α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 ≤
        ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ * ‖ψ k‖ * ‖ψ k‖ := by
      calc α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2
          ≤ ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ * ‖ψ k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
        _ = ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ * ‖ψ k‖ * ‖ψ k‖ := by ring
    change α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 ≤
      1 / 2 * (‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ ^ 2 + ‖ψ k‖ ^ 2)
    rw [norm_mul]
    exact hm1.trans (by
      nlinarith [sq_nonneg (‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ * ‖ψ k‖ - ‖ψ k‖)])
  have hnorm_u : ‖u‖ ^ 2 =
      ∑' k : ℤ, (‖ψ k‖ ^ 2 + (4 * Real.pi ^ 2 / α) * (α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2)) := by
    rw [AddCircle.Sobolev.norm_sq_eq_tsum u]
    refine tsum_congr fun k ↦ ?_
    rw [AddCircle.Sobolev.derivWeightSq_succ, AddCircle.Sobolev.derivWeightSq_zero_order, hcoeff k]
    have hpi : (2 * Real.pi * (k : ℝ) / 1) ^ 2 = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by ring
    rw [mul_one, one_mul, hpi]
    field_simp [hα.ne']
  rw [hnorm_u, hs0.tsum_add (hs_α.mul_left _), tsum_mul_left, ← lp_norm_sq_eq_tsum_int ψ]
  rw [re_inner_wholeLineSSQVOp_eq hα.le ⟨ψ, hψ⟩]
  have hdiff_nn : 0 ≤ ∑' k : ℤ, ‖ψ (k + 1) - ψ k‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ 4 * Real.pi ^ 2 / α := by positivity
  nlinarith

/-- `H¹`-norm difference bound in terms of the graph norm of `wholeLineSSQVOp α`. -/
theorem sobolev_norm_sub_sq_le_wholeLineSSQVOp {α : ℝ} (hα : 0 < α) (u v : AddCircle.Sobolev 1 1)
    {ψ φ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ∈ (wholeLineSSQVOp α).domain)
    (hφ : φ ∈ (wholeLineSSQVOp α).domain)
    (hu : ∀ k : ℤ, u.coeff k = ψ k) (hv : ∀ k : ℤ, v.coeff k = φ k) :
    ‖u - v‖ ^ 2 ≤
      ‖ψ - φ‖ ^ 2 + (4 * Real.pi ^ 2 / α) *
        (‖ψ - φ‖ * ‖wholeLineSSQVOp α ⟨ψ, hψ⟩ - wholeLineSSQVOp α ⟨φ, hφ⟩‖) := by
  have hsub_dom : ψ - φ ∈ (wholeLineSSQVOp α).domain :=
    (wholeLineSSQVOp α).domain.sub_mem hψ hφ
  have hbase := sobolev_norm_sq_le_wholeLineSSQVOp hα (u - v) hsub_dom fun k ↦ by
    simp only [AddCircle.Sobolev.coeff_sub, lp.coeFn_sub, Pi.sub_apply, hu k, hv k]
  have hinner_le :
      RCLike.re ⟪ψ - φ, wholeLineSSQVOp α ⟨ψ - φ, hsub_dom⟩⟫_ℂ ≤
        ‖ψ - φ‖ * ‖wholeLineSSQVOp α ⟨ψ, hψ⟩ - wholeLineSSQVOp α ⟨φ, hφ⟩‖ := by
    have hdiff_apply :
        (wholeLineSSQVOp α ⟨ψ - φ, hsub_dom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) =
          wholeLineSSQVOp α ⟨ψ, hψ⟩ - wholeLineSSQVOp α ⟨φ, hφ⟩ := by
      have hsub : (⟨ψ - φ, hsub_dom⟩ : (wholeLineSSQVOp α).domain) =
          ⟨ψ, hψ⟩ - ⟨φ, hφ⟩ := Subtype.ext rfl
      rw [hsub, LinearPMap.map_sub]
    rw [hdiff_apply]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  exact hbase.trans (add_le_add_right (mul_le_mul_of_nonneg_left hinner_le (by positivity)) _)

end SobolevLifting

section OrderedMerge

/-- Two-pointer state `(i, j) : ℕ × ℕ` for merging two sequences `f g : ℕ → ℝ`. -/
def mergeState (f g : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    let p := mergeState f g m
    if f p.1 ≤ g p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/-- `m`-th merged tag in `ℕ ⊕ ℕ` produced by merging `f` and `g`. -/
def mergeSum (f g : ℕ → ℝ) (m : ℕ) : ℕ ⊕ ℕ :=
  let p := mergeState f g m
  if f p.1 ≤ g p.2 then Sum.inl p.1 else Sum.inr p.2

private lemma mergeState_add (f g : ℕ → ℝ) (m : ℕ) :
    (mergeState f g m).1 + (mergeState f g m).2 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [mergeState]
    split_ifs <;> omega

private lemma mergeState_mono (f g : ℕ → ℝ) :
    Monotone (fun m ↦ (mergeState f g m).1) ∧ Monotone (fun m ↦ (mergeState f g m).2) := by
  have hstep : ∀ m : ℕ,
      (mergeState f g m).1 ≤ (mergeState f g (m + 1)).1 ∧
        (mergeState f g m).2 ≤ (mergeState f g (m + 1)).2 := fun m ↦ by
    dsimp only [mergeState]; split_ifs <;> omega
  exact ⟨monotone_nat_of_le_succ fun m ↦ (hstep m).1,
    monotone_nat_of_le_succ fun m ↦ (hstep m).2⟩

private lemma merge_strictMono_aux {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hdisj : ∀ j k : ℕ, f j ≠ g k) (m : ℕ) :
    (∀ t < m, Sum.elim f g (mergeSum f g t) < f (mergeState f g m).1 ∧
      Sum.elim f g (mergeSum f g t) < g (mergeState f g m).2) ∧
    (∀ s t, s < t → t ≤ m →
      Sum.elim f g (mergeSum f g s) < Sum.elim f g (mergeSum f g t)) := by
  induction m with
  | zero =>
    refine ⟨fun t ht ↦ by omega, fun s t hst ht ↦ by omega⟩
  | succ m ih =>
    set p := mergeState f g m
    have hval_m :
        Sum.elim f g (mergeSum f g m) < f (mergeState f g (m + 1)).1 ∧
          Sum.elim f g (mergeSum f g m) < g (mergeState f g (m + 1)).2 := by
      dsimp only [mergeState, mergeSum]
      split_ifs with hle
      · simp only [Sum.elim_inl]
        exact ⟨hf (Nat.lt_succ_self p.1), lt_of_le_of_ne hle (hdisj p.1 p.2)⟩
      · simp only [Sum.elim_inr]
        exact ⟨lt_of_not_ge hle, hg (Nat.lt_succ_self p.2)⟩
    have hbd_prev : ∀ t < m,
        Sum.elim f g (mergeSum f g t) < f (mergeState f g (m + 1)).1 ∧
          Sum.elim f g (mergeSum f g t) < g (mergeState f g (m + 1)).2 := fun t ht ↦ by
      have h1 := (ih.1 t ht).1
      have h2 := (ih.1 t ht).2
      have hf_le : f p.1 ≤ f (mergeState f g (m + 1)).1 :=
        hf.monotone ((mergeState_mono f g).1 (Nat.le_succ m))
      have hg_le : g p.2 ≤ g (mergeState f g (m + 1)).2 :=
        hg.monotone ((mergeState_mono f g).2 (Nat.le_succ m))
      exact ⟨lt_of_lt_of_le h1 hf_le, lt_of_lt_of_le h2 hg_le⟩
    refine ⟨fun t ht ↦ ?_, fun s t hst ht ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact hbd_prev t hlt
      · exact hval_m
    · rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · exact ih.2 s t hst (Nat.lt_succ_iff.mp hlt)
      · have hpair :
            Sum.elim f g (mergeSum f g s) < f (mergeState f g (m + 1)).1 ∧
              Sum.elim f g (mergeSum f g s) < g (mergeState f g (m + 1)).2 := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hst) with hs_lt | rfl
          · exact hbd_prev s hs_lt
          · exact hval_m
        nth_rw 2 [mergeSum]
        split_ifs
        · simp only [Sum.elim_inl]; exact hpair.1
        · simp only [Sum.elim_inr]; exact hpair.2

theorem strictMono_merge {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hdisj : ∀ j k : ℕ, f j ≠ g k) :
    StrictMono (fun m ↦ Sum.elim f g (mergeSum f g m)) := fun s t hst ↦
  (merge_strictMono_aux hf hg hdisj t).2 s t hst le_rfl

theorem exists_lt_mergeSum_inl {f g : ℕ → ℝ} {M j : ℕ} (hj : j < (mergeState f g M).1) :
    ∃ t < M, mergeSum f g t = Sum.inl j := by
  induction M with
  | zero => simp only [mergeState] at hj; omega
  | succ M ih =>
    by_cases hj0 : j < (mergeState f g M).1
    · obtain ⟨t, htM, ht⟩ := ih hj0
      exact ⟨t, Nat.lt_succ_of_lt htM, ht⟩
    · have heq : (mergeState f g M).1 = j := by
        dsimp only [mergeState] at hj; split_ifs at hj <;> omega
      have hstep : f (mergeState f g M).1 ≤ g (mergeState f g M).2 := by
        by_contra hnot
        dsimp only [mergeState] at hj
        rw [ite_eq_right hnot] at hj
        exact hj0 hj
      refine ⟨M, Nat.lt_succ_self M, ?_⟩
      dsimp only [mergeSum]
      rw [ite_eq_left hstep, heq]

theorem exists_lt_mergeSum_inr {f g : ℕ → ℝ} {M k : ℕ} (hk : k < (mergeState f g M).2) :
    ∃ t < M, mergeSum f g t = Sum.inr k := by
  induction M with
  | zero => simp only [mergeState] at hk; omega
  | succ M ih =>
    by_cases hk0 : k < (mergeState f g M).2
    · obtain ⟨t, htM, ht⟩ := ih hk0
      exact ⟨t, Nat.lt_succ_of_lt htM, ht⟩
    · have heq : (mergeState f g M).2 = k := by
        dsimp only [mergeState] at hk; split_ifs at hk <;> omega
      have hstep : ¬ f (mergeState f g M).1 ≤ g (mergeState f g M).2 := by
        intro hle
        dsimp only [mergeState] at hk
        rw [ite_eq_left hle] at hk
        exact hk0 hk
      refine ⟨M, Nat.lt_succ_self M, ?_⟩
      dsimp only [mergeSum]
      rw [ite_eq_right hstep, heq]

private lemma mergeSum_surj {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (htend_f : Tendsto f atTop atTop) (htend_g : Tendsto g atTop atTop) :
    Function.Surjective (mergeSum f g) := by
  intro x
  cases x with
  | inl K =>
    obtain ⟨J, hJ⟩ := Filter.tendsto_atTop_atTop.mp htend_g (f K + 1)
    have hbound : ∀ m : ℕ, (mergeState f g m).1 ≤ K → (mergeState f g m).2 ≤ J := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le J
      | succ m ih =>
        intro hm1
        have hm0 : (mergeState f g m).1 ≤ K :=
          ((mergeState_mono f g).1 (Nat.le_succ m)).trans hm1
        have hj0 := ih hm0
        dsimp only [mergeState]
        split_ifs with hle
        · exact hj0
        · have hlt : g (mergeState f g m).2 < f (mergeState f g m).1 := lt_of_not_ge hle
          have hltK : g (mergeState f g m).2 < f K + 1 :=
            lt_of_lt_of_le (lt_of_lt_of_le hlt (hf.monotone hm0)) (by linarith)
          have hj_lt : (mergeState f g m).2 < J := by
            by_contra! hge
            linarith [hJ _ hge]
          exact Nat.succ_le_of_lt hj_lt
    have hreach : K < (mergeState f g (K + J + 1)).1 := by
      by_contra! hle
      have hj := hbound (K + J + 1) hle
      have hadd := mergeState_add f g (K + J + 1)
      omega
    obtain ⟨t, _, ht⟩ := exists_lt_mergeSum_inl (f := f) (g := g) hreach
    exact ⟨t, ht⟩
  | inr L =>
    obtain ⟨I, hI⟩ := Filter.tendsto_atTop_atTop.mp htend_f (g L + 1)
    have hbound : ∀ m : ℕ, (mergeState f g m).2 ≤ L → (mergeState f g m).1 ≤ I := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le I
      | succ m ih =>
        intro hm1
        have hm0 : (mergeState f g m).2 ≤ L :=
          ((mergeState_mono f g).2 (Nat.le_succ m)).trans hm1
        have hi0 := ih hm0
        dsimp only [mergeState]
        split_ifs with hle
        · have hltL : f (mergeState f g m).1 < g L + 1 :=
            lt_of_le_of_lt (hle.trans (hg.monotone hm0)) (by linarith)
          have hi_lt : (mergeState f g m).1 < I := by
            by_contra! hge
            linarith [hI _ hge]
          exact Nat.succ_le_of_lt hi_lt
        · exact hi0
    have hreach : L < (mergeState f g (I + L + 1)).2 := by
      by_contra! hle
      have hi := hbound (I + L + 1) hle
      have hadd := mergeState_add f g (I + L + 1)
      omega
    obtain ⟨t, _, ht⟩ := exists_lt_mergeSum_inr (f := f) (g := g) hreach
    exact ⟨t, ht⟩

/-- Equivalence `ℕ ≃ ℕ ⊕ ℕ` enumerating the disjoint union of two strictly increasing sequences
tending to `+∞` in strictly ascending order. -/
def mergeEquiv {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hdisj : ∀ j k : ℕ, f j ≠ g k)
    (htend_f : Tendsto f atTop atTop) (htend_g : Tendsto g atTop atTop) : ℕ ≃ ℕ ⊕ ℕ :=
  Equiv.ofBijective (mergeSum f g)
    ⟨fun _ _ h ↦ (strictMono_merge hf hg hdisj).injective (by simp [h]),
      mergeSum_surj hf hg htend_f htend_g⟩

@[simp]
theorem mergeEquiv_apply {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hdisj : ∀ j k : ℕ, f j ≠ g k)
    (htend_f : Tendsto f atTop atTop) (htend_g : Tendsto g atTop atTop) (m : ℕ) :
    mergeEquiv hf hg hdisj htend_f htend_g m = mergeSum f g m := by
  unfold mergeEquiv; rfl

theorem tendsto_merge {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hdisj : ∀ j k : ℕ, f j ≠ g k)
    (htend_f : Tendsto f atTop atTop) (htend_g : Tendsto g atTop atTop) :
    Tendsto (fun m ↦ Sum.elim f g (mergeEquiv hf hg hdisj htend_f htend_g m)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp htend_f B
  obtain ⟨L, hL⟩ := Filter.tendsto_atTop_atTop.mp htend_g B
  let E := mergeEquiv hf hg hdisj htend_f htend_g
  let M₁ : ℕ := Finset.sup (Finset.range K) fun k ↦ E.symm (Sum.inl k)
  let M₂ : ℕ := Finset.sup (Finset.range L) fun l ↦ E.symm (Sum.inr l)
  let M₀ : ℕ := M₁ ⊔ M₂
  refine ⟨M₀ + 1, fun m hm ↦ ?_⟩
  cases hEm : E m with
  | inl k =>
    have hk : K ≤ k := by
      by_contra! hk_lt
      have h1 : E.symm (Sum.inl k) ≤ M₁ :=
        Finset.le_sup (f := fun k ↦ E.symm (Sum.inl k)) (Finset.mem_range.mpr hk_lt)
      have hle : E.symm (Sum.inl k) ≤ M₀ := h1.trans (le_sup_left (a := M₁) (b := M₂))
      have hm_eq : m = E.symm (Sum.inl k) := by rw [← hEm, E.symm_apply_apply]
      omega
    simpa [E, hEm] using hK k hk
  | inr l =>
    have hl : L ≤ l := by
      by_contra! hl_lt
      have h1 : E.symm (Sum.inr l) ≤ M₂ :=
        Finset.le_sup (f := fun l ↦ E.symm (Sum.inr l)) (Finset.mem_range.mpr hl_lt)
      have hle : E.symm (Sum.inr l) ≤ M₀ := h1.trans (le_sup_right (a := M₁) (b := M₂))
      have hm_eq : m = E.symm (Sum.inr l) := by rw [← hEm, E.symm_apply_apply]
      omega
    simpa [E, hEm] using hL l hl

theorem mergeState_add_eq (f g : ℕ → ℝ) (m : ℕ) :
    (mergeState f g m).1 + (mergeState f g m).2 = m :=
  mergeState_add f g m

theorem mergeSum_lt_bound {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hdisj : ∀ j k : ℕ, f j ≠ g k) {t M : ℕ} (ht : t < M) :
    Sum.elim f g (mergeSum f g t) < f (mergeState f g M).1 ∧
      Sum.elim f g (mergeSum f g t) < g (mergeState f g M).2 :=
  (merge_strictMono_aux hf hg hdisj M).1 t ht

private lemma mergeState_fst_eq_of_inl {f g : ℕ → ℝ} {m j : ℕ}
    (h : mergeSum f g m = Sum.inl j) :
    (mergeState f g m).1 = j ∧ (mergeState f g (m + 1)).1 = j + 1 := by
  dsimp only [mergeSum] at h
  dsimp only [mergeState]
  by_cases hle : f (mergeState f g m).1 ≤ g (mergeState f g m).2
  · rw [ite_eq_left hle] at h ⊢
    cases h
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hle] at h
    cases h

private lemma mergeState_snd_eq_of_inr {f g : ℕ → ℝ} {m k : ℕ}
    (h : mergeSum f g m = Sum.inr k) :
    (mergeState f g m).2 = k ∧ (mergeState f g (m + 1)).2 = k + 1 := by
  dsimp only [mergeSum] at h
  dsimp only [mergeState]
  by_cases hle : f (mergeState f g m).1 ≤ g (mergeState f g m).2
  · rw [ite_eq_left hle] at h
    cases h
  · rw [ite_eq_right hle] at h ⊢
    cases h
    exact ⟨rfl, rfl⟩

theorem mergeState_fst_lt_of_inl {f g : ℕ → ℝ} {m M j : ℕ} (hm : m < M)
    (h : mergeSum f g m = Sum.inl j) : j < (mergeState f g M).1 := by
  have h1 : j < (mergeState f g (m + 1)).1 := by
    rw [(mergeState_fst_eq_of_inl h).2]
    exact Nat.lt_succ_self j
  exact Nat.lt_of_lt_of_le h1 ((mergeState_mono f g).1 (Nat.succ_le_of_lt hm))

theorem mergeState_snd_lt_of_inr {f g : ℕ → ℝ} {m M k : ℕ} (hm : m < M)
    (h : mergeSum f g m = Sum.inr k) : k < (mergeState f g M).2 := by
  have h1 : k < (mergeState f g (m + 1)).2 := by
    rw [(mergeState_snd_eq_of_inr h).2]
    exact Nat.lt_succ_self k
  exact Nat.lt_of_lt_of_le h1 ((mergeState_mono f g).2 (Nat.succ_le_of_lt hm))

theorem mergeState_fst_le_of_inl {f g : ℕ → ℝ} {m M j : ℕ} (hm : m ≤ M)
    (h : mergeSum f g m = Sum.inl j) : j ≤ (mergeState f g M).1 :=
  (mergeState_fst_eq_of_inl h).1 ▸ (mergeState_mono f g).1 hm

theorem mergeState_snd_le_of_inr {f g : ℕ → ℝ} {m M k : ℕ} (hm : m ≤ M)
    (h : mergeSum f g m = Sum.inr k) : k ≤ (mergeState f g M).2 :=
  (mergeState_snd_eq_of_inr h).1 ▸ (mergeState_mono f g).2 hm

end OrderedMerge

section WholeLineEigenbasis

private noncomputable def ssqvRealSectorData {α : ℝ} (hα : 0 < α) :
    { eE : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) //
      (opEven α).IsOrderedEigenbasis eE (opEven α).sortedEigenvalue ∧
        ∀ m n : ℕ, (eE m n).im = 0 } ×
    { eO : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) //
      (opOdd α).IsOrderedEigenbasis eO (opOdd α).sortedEigenvalue ∧
        ∀ m n : ℕ, (eO m n).im = 0 } :=
  let hExE := JacobiOperator.exists_real_isOrderedEigenbasis_maximalHalfLineJacobi
    jacobiAEven_ne_zero abs_jacobiAEven_le (tendsto_jacobiBEven hα)
  let hExO := JacobiOperator.exists_real_isOrderedEigenbasis_maximalHalfLineJacobi
    jacobiAOdd_ne_zero abs_jacobiAOdd_le (tendsto_jacobiBOdd hα)
  ⟨⟨hExE.choose, by
      have heE' : (opEven α).IsOrderedEigenbasis hExE.choose hExE.choose_spec.choose := by
        simpa only [← opEven_def] using hExE.choose_spec.choose_spec.1
      have hlam : (opEven α).sortedEigenvalue = hExE.choose_spec.choose :=
        heE'.sortedEigenvalue_eq (isSelfAdjoint_opEven α).isFormalAdjoint
      exact ⟨hlam ▸ heE', hExE.choose_spec.choose_spec.2⟩⟩,
   ⟨hExO.choose, by
      have heO' : (opOdd α).IsOrderedEigenbasis hExO.choose hExO.choose_spec.choose := by
        simpa only [← opOdd_def] using hExO.choose_spec.choose_spec.1
      have hlam : (opOdd α).sortedEigenvalue = hExO.choose_spec.choose :=
        heO'.sortedEigenvalue_eq (isSelfAdjoint_opOdd α).isFormalAdjoint
      exact ⟨hlam ▸ heO', hExO.choose_spec.choose_spec.2⟩⟩⟩

/-- The canonical ordered merge equivalence `ℕ ≃ ℕ ⊕ ℕ` combining the even and odd spectra of
`wholeLineSSQVOp α`. -/
def ssqvMergeEquiv {α : ℝ} (hα : 0 < α) : ℕ ≃ ℕ ⊕ ℕ :=
  mergeEquiv (strictMono_sortedEigenvalue_opEven hα) (strictMono_sortedEigenvalue_opOdd hα)
    (ne_sortedEigenvalue_opEven_opOdd hα)
    ((ssqvRealSectorData hα).1.2.1.tendsto_atTop) ((ssqvRealSectorData hα).2.2.1.tendsto_atTop)

private noncomputable def ssqvBasisVec {α : ℝ} (hα : 0 < α) (m : ℕ) :
    lp (fun _ : ℤ ↦ ℂ) 2 :=
  match ssqvMergeEquiv hα m with
  | Sum.inl j => evenOddIsometry.symm (WithLp.toLp 2 ((ssqvRealSectorData hα).1.1 j, 0))
  | Sum.inr k => evenOddIsometry.symm (WithLp.toLp 2 (0, (ssqvRealSectorData hα).2.1 k))

private lemma orthonormal_ssqvBasisVec {α : ℝ} (hα : 0 < α) :
    Orthonormal ℂ (ssqvBasisVec hα) := by
  let eE := (ssqvRealSectorData hα).1.1
  let eO := (ssqvRealSectorData hα).2.1
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  dsimp only [ssqvBasisVec]
  cases hm₁ : ssqvMergeEquiv hα m₁ with
  | inl j₁ =>
    cases hm₂ : ssqvMergeEquiv hα m₂ with
    | inl j₂ =>
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp only [inner_zero_left, add_zero]
      rw [orthonormal_iff_ite.mp eE.orthonormal j₁ j₂]
      by_cases h12 : m₁ = m₂
      · subst h12
        have hj : j₁ = j₂ := Sum.inl.inj (hm₁.symm.trans hm₂)
        simp [hj]
      · have hj : j₁ ≠ j₂ := fun h ↦ h12 ((ssqvMergeEquiv hα).injective (by rw [hm₁, hm₂, h]))
        simp [h12, hj]
    | inr k₂ =>
      have hne : m₁ ≠ m₂ := fun h ↦ by subst h; rw [hm₁] at hm₂; cases hm₂
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp [hne]
  | inr k₁ =>
    cases hm₂ : ssqvMergeEquiv hα m₂ with
    | inl j₂ =>
      have hne : m₁ ≠ m₂ := fun h ↦ by subst h; rw [hm₁] at hm₂; cases hm₂
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp [hne]
    | inr k₂ =>
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp only [inner_zero_left, zero_add]
      rw [orthonormal_iff_ite.mp eO.orthonormal k₁ k₂]
      by_cases h12 : m₁ = m₂
      · subst h12
        have hk : k₁ = k₂ := Sum.inr.inj (hm₁.symm.trans hm₂)
        simp [hk]
      · have hk : k₁ ≠ k₂ := fun h ↦ h12 ((ssqvMergeEquiv hα).injective (by rw [hm₁, hm₂, h]))
        simp [h12, hk]

private lemma orthogonal_span_ssqvBasisVec_eq_bot {α : ℝ} (hα : 0 < α) :
    (Submodule.span ℂ (Set.range (ssqvBasisVec hα)))ᗮ = ⊥ := by
  let eE := (ssqvRealSectorData hα).1.1
  let eO := (ssqvRealSectorData hα).2.1
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hw_orth : ∀ m : ℕ, ⟪ssqvBasisVec hα m, w⟫_ℂ = 0 := fun m ↦
    hw _ (Submodule.subset_span ⟨m, rfl⟩)
  have hE0 : (evenOddIsometry w).fst = 0 := by
    refine eE.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    let m := (ssqvMergeEquiv hα).symm (Sum.inl j)
    have hm : ssqvMergeEquiv hα m = Sum.inl j := (ssqvMergeEquiv hα).apply_symm_apply (Sum.inl j)
    have h0 := hw_orth m
    dsimp only [ssqvBasisVec] at h0
    rw [hm, ← evenOddIsometry.inner_map_map] at h0
    simpa [WithLp.prod_inner_apply, eE] using h0
  have hO0 : (evenOddIsometry w).snd = 0 := by
    refine eO.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    let m := (ssqvMergeEquiv hα).symm (Sum.inr k)
    have hm : ssqvMergeEquiv hα m = Sum.inr k := (ssqvMergeEquiv hα).apply_symm_apply (Sum.inr k)
    have h0 := hw_orth m
    dsimp only [ssqvBasisVec] at h0
    rw [hm, ← evenOddIsometry.inner_map_map] at h0
    simpa [WithLp.prod_inner_apply, eO] using h0
  have hev0 : evenOddIsometry w = 0 := WithLp.ofLp_injective 2 (Prod.ext hE0 hO0)
  exact evenOddIsometry.injective (hev0.trans (map_zero _).symm)

/-- The canonical ordered Hermitian Hilbert eigenbasis of `wholeLineSSQVOp α` (`α > 0`), formed by
merging the real orthonormal eigenbases of `opEven α` and `opOdd α`. -/
def ssqvEigenbasis {α : ℝ} (hα : 0 < α) : HilbertBasis ℕ ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_ssqvBasisVec hα)
    (orthogonal_span_ssqvBasisVec_eq_bot hα)

private lemma ssqvEigenbasis_apply {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ssqvEigenbasis hα m = ssqvBasisVec hα m := by
  unfold ssqvEigenbasis
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

/-- The merged ascending eigenvalue sequence of `wholeLineSSQVOp α`. -/
def ssqvEigenvalue {α : ℝ} (hα : 0 < α) (m : ℕ) : ℝ :=
  Sum.elim (opEven α).sortedEigenvalue (opOdd α).sortedEigenvalue (ssqvMergeEquiv hα m)

theorem ssqvEigenvalue_def {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ssqvEigenvalue hα m =
      Sum.elim (opEven α).sortedEigenvalue (opOdd α).sortedEigenvalue (ssqvMergeEquiv hα m) := by
  unfold ssqvEigenvalue; rfl

theorem ssqvEigenvalue_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (ssqvEigenvalue hα) :=
  strictMono_merge (strictMono_sortedEigenvalue_opEven hα) (strictMono_sortedEigenvalue_opOdd hα)
    (ne_sortedEigenvalue_opEven_opOdd hα)

theorem tendsto_ssqvEigenvalue {α : ℝ} (hα : 0 < α) :
    Tendsto (ssqvEigenvalue hα) atTop atTop :=
  tendsto_merge (strictMono_sortedEigenvalue_opEven hα) (strictMono_sortedEigenvalue_opOdd hα)
    (ne_sortedEigenvalue_opEven_opOdd hα)
    ((ssqvRealSectorData hα).1.2.1.tendsto_atTop) ((ssqvRealSectorData hα).2.2.1.tendsto_atTop)

private lemma pmap_congr_fun' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by
  subst h; rfl

private lemma wholeLineSSQVOp_apply_evenOdd_symm {α : ℝ}
    {x y : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ (opEven α).domain) (hy : y ∈ (opOdd α).domain) :
    ∃ hw : evenOddIsometry.symm (WithLp.toLp 2 (x, y)) ∈ (wholeLineSSQVOp α).domain,
      wholeLineSSQVOp α ⟨evenOddIsometry.symm (WithLp.toLp 2 (x, y)), hw⟩ =
        evenOddIsometry.symm (WithLp.toLp 2 (opEven α ⟨x, hx⟩, opOdd α ⟨y, hy⟩)) := by
  have hprod : WithLp.toLp 2 (x, y) ∈ (prodDirectOp (opEven α) (opOdd α)).domain :=
    mem_prodDirectOp_domain.mpr ⟨hx, hy⟩
  have hw' : evenOddIsometry.symm (WithLp.toLp 2 (x, y)) ∈
      (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm]
    simpa using hprod
  have hw : evenOddIsometry.symm (WithLp.toLp 2 (x, y)) ∈ (wholeLineSSQVOp α).domain := by
    rw [wholeLineSSQVOp_def]; exact hw'
  refine ⟨hw, ?_⟩
  have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
    (prodDirectOp (opEven α) (opOdd α)) ⟨_, hw'⟩
  have heq : (⟨evenOddIsometry.symm.symm (evenOddIsometry.symm (WithLp.toLp 2 (x, y))),
      (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
        (A := prodDirectOp (opEven α) (opOdd α))).mp hw'⟩ :
      (prodDirectOp (opEven α) (opOdd α)).domain) = ⟨WithLp.toLp 2 (x, y), hprod⟩ :=
    Subtype.ext (by simp)
  rw [heq, prodDirectOp_apply_toLp ⟨x, hx⟩ ⟨y, hy⟩] at huc
  exact (pmap_congr_fun' (wholeLineSSQVOp_def α) hw hw').trans huc

private lemma evenOddIsometry_wholeLineSSQVOp_apply {α : ℝ}
    (ψ : (wholeLineSSQVOp α).domain) :
    ∃ (hE : (evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2)).fst ∈ (opEven α).domain)
      (hO : (evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2)).snd ∈ (opOdd α).domain),
      (evenOddIsometry (wholeLineSSQVOp α ψ)).fst =
          opEven α ⟨(evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2)).fst, hE⟩ ∧
        (evenOddIsometry (wholeLineSSQVOp α ψ)).snd =
          opOdd α ⟨(evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2)).snd, hO⟩ := by
  have hdom : (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ∈
      (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
    rw [← wholeLineSSQVOp_def]; exact ψ.2
  have hprod : evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ∈
      (prodDirectOp (opEven α) (opOdd α)).domain := by
    have h := hdom
    rwa [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at h
  obtain ⟨hE, hO⟩ := mem_prodDirectOp_domain.mp hprod
  have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
    (prodDirectOp (opEven α) (opOdd α)) ⟨ψ.1, hdom⟩
  have heq : (⟨evenOddIsometry.symm.symm ψ.1,
      (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
        (A := prodDirectOp (opEven α) (opOdd α))).mp hdom⟩ :
      (prodDirectOp (opEven α) (opOdd α)).domain) =
      ⟨evenOddIsometry ψ.1, hprod⟩ := Subtype.ext (by simp)
  rw [heq] at huc
  have hψeq : (wholeLineSSQVOp α ψ : lp (fun _ : ℤ ↦ ℂ) 2) =
      evenOddIsometry.symm (prodDirectOp (opEven α) (opOdd α)
        ⟨evenOddIsometry ψ.1, hprod⟩) :=
    (pmap_congr_fun' (wholeLineSSQVOp_def α) ψ.2 hdom).trans huc
  refine ⟨hE, hO, ?_, ?_⟩
  · have happ := congrArg (fun z ↦ (evenOddIsometry z).fst) hψeq
    simpa [LinearIsometryEquiv.apply_symm_apply, prodDirectOp_apply_fst] using happ
  · have happ := congrArg (fun z ↦ (evenOddIsometry z).snd) hψeq
    simpa [LinearIsometryEquiv.apply_symm_apply, prodDirectOp_apply_snd] using happ

theorem evenOddIsometry_ssqvEigenbasis_inl {α : ℝ} (hα : 0 < α) {m j : ℕ}
    (hm : ssqvMergeEquiv hα m = Sum.inl j) :
    ∃ hE : (evenOddIsometry (ssqvEigenbasis hα m)).fst ∈ (opEven α).domain,
      (evenOddIsometry (ssqvEigenbasis hα m)).snd = 0 ∧
        ‖(evenOddIsometry (ssqvEigenbasis hα m)).fst‖ = 1 ∧
        (∀ n : ℕ, ((evenOddIsometry (ssqvEigenbasis hα m)).fst n).im = 0) ∧
        opEven α ⟨(evenOddIsometry (ssqvEigenbasis hα m)).fst, hE⟩ =
          ((opEven α).sortedEigenvalue j : ℂ) •
            (evenOddIsometry (ssqvEigenbasis hα m)).fst := by
  have heq : ssqvEigenbasis hα m =
      evenOddIsometry.symm (WithLp.toLp 2 ((ssqvRealSectorData hα).1.1 j, 0)) := by
    rw [ssqvEigenbasis_apply, ssqvBasisVec, hm]
  have hfst : (evenOddIsometry (ssqvEigenbasis hα m)).fst = (ssqvRealSectorData hα).1.1 j := by
    rw [heq, evenOddIsometry.apply_symm_apply]; rfl
  have hsnd : (evenOddIsometry (ssqvEigenbasis hα m)).snd = 0 := by
    rw [heq, evenOddIsometry.apply_symm_apply]; rfl
  have hE : (evenOddIsometry (ssqvEigenbasis hα m)).fst ∈ (opEven α).domain := by
    rw [hfst]; exact (ssqvRealSectorData hα).1.2.1.mem_domain j
  refine ⟨hE, hsnd, ?_, ?_, ?_⟩
  · rw [hfst]; exact (ssqvRealSectorData hα).1.1.orthonormal.1 j
  · intro n; rw [hfst]; exact (ssqvRealSectorData hα).1.2.2 j n
  · have hsub : (⟨(evenOddIsometry (ssqvEigenbasis hα m)).fst, hE⟩ : (opEven α).domain) =
        ⟨(ssqvRealSectorData hα).1.1 j, (ssqvRealSectorData hα).1.2.1.mem_domain j⟩ :=
      Subtype.ext hfst
    rw [hsub, hfst]
    exact (ssqvRealSectorData hα).1.2.1.apply_eq j

theorem evenOddIsometry_ssqvEigenbasis_inr {α : ℝ} (hα : 0 < α) {m k : ℕ}
    (hm : ssqvMergeEquiv hα m = Sum.inr k) :
    ∃ hO : (evenOddIsometry (ssqvEigenbasis hα m)).snd ∈ (opOdd α).domain,
      (evenOddIsometry (ssqvEigenbasis hα m)).fst = 0 ∧
        ‖(evenOddIsometry (ssqvEigenbasis hα m)).snd‖ = 1 ∧
        (∀ n : ℕ, ((evenOddIsometry (ssqvEigenbasis hα m)).snd n).im = 0) ∧
        opOdd α ⟨(evenOddIsometry (ssqvEigenbasis hα m)).snd, hO⟩ =
          ((opOdd α).sortedEigenvalue k : ℂ) •
            (evenOddIsometry (ssqvEigenbasis hα m)).snd := by
  have heq : ssqvEigenbasis hα m =
      evenOddIsometry.symm (WithLp.toLp 2 (0, (ssqvRealSectorData hα).2.1 k)) := by
    rw [ssqvEigenbasis_apply, ssqvBasisVec, hm]
  have hfst : (evenOddIsometry (ssqvEigenbasis hα m)).fst = 0 := by
    rw [heq, evenOddIsometry.apply_symm_apply]; rfl
  have hsnd : (evenOddIsometry (ssqvEigenbasis hα m)).snd = (ssqvRealSectorData hα).2.1 k := by
    rw [heq, evenOddIsometry.apply_symm_apply]; rfl
  have hO : (evenOddIsometry (ssqvEigenbasis hα m)).snd ∈ (opOdd α).domain := by
    rw [hsnd]; exact (ssqvRealSectorData hα).2.2.1.mem_domain k
  refine ⟨hO, hfst, ?_, ?_, ?_⟩
  · rw [hsnd]; exact (ssqvRealSectorData hα).2.1.orthonormal.1 k
  · intro n; rw [hsnd]; exact (ssqvRealSectorData hα).2.2.2 k n
  · have hsub : (⟨(evenOddIsometry (ssqvEigenbasis hα m)).snd, hO⟩ : (opOdd α).domain) =
        ⟨(ssqvRealSectorData hα).2.1 k, (ssqvRealSectorData hα).2.2.1.mem_domain k⟩ :=
      Subtype.ext hsnd
    rw [hsub, hsnd]
    exact (ssqvRealSectorData hα).2.2.1.apply_eq k

theorem isOrderedEigenbasis_ssqvEigenbasis {α : ℝ} (hα : 0 < α) :
    (wholeLineSSQVOp α).IsOrderedEigenbasis (ssqvEigenbasis hα) (ssqvEigenvalue hα) := by
  rw [LinearPMap.isOrderedEigenbasis_def]
  refine ⟨(ssqvEigenvalue_strictMono hα).monotone, tendsto_ssqvEigenvalue hα, fun m ↦ ?_⟩
  rw [ssqvEigenbasis_apply, ssqvBasisVec, ssqvEigenvalue_def]
  cases hm : ssqvMergeEquiv hα m with
  | inl j =>
    have heE := (ssqvRealSectorData hα).1.2.1
    obtain ⟨hw, happly⟩ := wholeLineSSQVOp_apply_evenOdd_symm
      (heE.mem_domain j) (opOdd α).domain.zero_mem
    refine ⟨hw, ?_⟩
    have hz : (opOdd α ⟨0, (opOdd α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
      (opOdd α).map_zero
    rw [happly, heE.apply_eq j, hz]
    have hsmul : WithLp.toLp 2 (((opEven α).sortedEigenvalue j : ℂ) •
          (ssqvRealSectorData hα).1.1 j, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) =
        ((opEven α).sortedEigenvalue j : ℂ) •
          WithLp.toLp 2 ((ssqvRealSectorData hα).1.1 j, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero]
    rw [hsmul, map_smul]; rfl
  | inr k =>
    have heO := (ssqvRealSectorData hα).2.2.1
    obtain ⟨hw, happly⟩ := wholeLineSSQVOp_apply_evenOdd_symm
      (opEven α).domain.zero_mem (heO.mem_domain k)
    refine ⟨hw, ?_⟩
    have hz : (opEven α ⟨0, (opEven α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
      (opEven α).map_zero
    rw [happly, hz, heO.apply_eq k]
    have hsmul : WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2),
          ((opOdd α).sortedEigenvalue k : ℂ) • (ssqvRealSectorData hα).2.1 k) =
        ((opOdd α).sortedEigenvalue k : ℂ) •
          WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2), (ssqvRealSectorData hα).2.1 k) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero]
    rw [hsmul, map_smul]; rfl

theorem sortedEigenvalue_wholeLineSSQVOp_eq {α : ℝ} (hα : 0 < α) :
    (wholeLineSSQVOp α).sortedEigenvalue = ssqvEigenvalue hα :=
  (isOrderedEigenbasis_ssqvEigenbasis hα).sortedEigenvalue_eq
    (isSelfAdjoint_wholeLineSSQVOp α).isFormalAdjoint

theorem strictMono_sortedEigenvalue_wholeLineSSQVOp {α : ℝ} (hα : 0 < α) :
    StrictMono (wholeLineSSQVOp α).sortedEigenvalue := by
  rw [sortedEigenvalue_wholeLineSSQVOp_eq hα]
  exact ssqvEigenvalue_strictMono hα

theorem evenOddIsometry_symm_hermitian {u v : lp (fun _ : ℕ ↦ ℂ) 2}
    (hu : ∀ n : ℕ, (u n).im = 0) (hv : ∀ n : ℕ, (v n).im = 0) (k : ℤ) :
    evenOddIsometry.symm (WithLp.toLp 2 (u, v)) (-k) =
      star (evenOddIsometry.symm (WithLp.toLp 2 (u, v)) k) := by
  have hreal : ∀ z : ℂ, z.im = 0 → star z = z := fun z hz ↦ Complex.ext rfl (by simp [hz])
  have hrt2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := hreal _ (Complex.ofReal_im _)
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, neg_zero, evenOddIsometry_symm_zero,
        WithLp.toLp_fst]
      exact (hreal (u 0) (hu 0)).symm
    | succ m =>
      have hpos : Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) := rfl
      rw [hpos, evenOddIsometry_symm_neg_succ, evenOddIsometry_symm_nat_succ]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, star_div₀, star_sub, star_mul',
        Complex.star_def, Complex.conj_I, hreal (u (m + 1)) (hu (m + 1)),
        hreal (v m) (hv m), hrt2]
      ring
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, neg_neg, evenOddIsometry_symm_nat_succ, evenOddIsometry_symm_neg_succ]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, star_div₀, star_add, star_mul',
      Complex.star_def, Complex.conj_I, hreal (u (m + 1)) (hu (m + 1)),
      hreal (v m) (hv m), hrt2]
    ring

theorem ssqvEigenbasis_hermitian {α : ℝ} (hα : 0 < α) (m : ℕ) (k : ℤ) :
    ssqvEigenbasis hα m (-k) = star (ssqvEigenbasis hα m k) := by
  rw [ssqvEigenbasis_apply, ssqvBasisVec]
  cases hm : ssqvMergeEquiv hα m with
  | inl j =>
    exact evenOddIsometry_symm_hermitian ((ssqvRealSectorData hα).1.2.2 j) (fun _ ↦ rfl) k
  | inr l =>
    exact evenOddIsometry_symm_hermitian (fun _ ↦ rfl) ((ssqvRealSectorData hα).2.2.2 l) k

private lemma eigenvalue_mem_range_of_isOrderedEigenbasis
    {A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {z : ℂ} (u : A.domain)
    (hu_ne : (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hu : A u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∃ k : ℕ, z = (lam k : ℂ) := by
  by_contra! hne
  have hrep0 : ∀ k : ℕ, e.repr (u : lp (fun _ : ℕ ↦ ℂ) 2) k = 0 := fun k ↦ by
    have h1 := he.repr_apply hA u k
    rw [hu, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hdiff : (z - (lam k : ℂ)) * e.repr (u : lp (fun _ : ℕ ↦ ℂ) 2) k = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hne k))
  have h0 : e.repr (u : lp (fun _ : ℕ ↦ ℂ) 2) = 0 := lp.ext (funext hrep0)
  exact hu_ne (e.repr.injective (h0.trans (map_zero _).symm))

theorem wholeLineSSQVOp_eigenvector_collinear {α : ℝ} (hα : 0 < α) {z : ℂ}
    (ψ φ : (wholeLineSSQVOp α).domain) (hψ_ne : (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ≠ 0)
    (hψ : wholeLineSSQVOp α ψ = z • (ψ : lp (fun _ : ℤ ↦ ℂ) 2))
    (hφ : wholeLineSSQVOp α φ = z • (φ : lp (fun _ : ℤ ↦ ℂ) 2)) :
    ∃ c : ℂ, (φ : lp (fun _ : ℤ ↦ ℂ) 2) = c • (ψ : lp (fun _ : ℤ ↦ ℂ) 2) := by
  obtain ⟨hψE, hψO, hψE_eq, hψO_eq⟩ := evenOddIsometry_wholeLineSSQVOp_apply ψ
  obtain ⟨hφE, hφO, hφE_eq, hφO_eq⟩ := evenOddIsometry_wholeLineSSQVOp_apply φ
  have hψE_eig : opEven α ⟨(evenOddIsometry ψ.1).fst, hψE⟩ = z • (evenOddIsometry ψ.1).fst := by
    rw [← hψE_eq, hψ, map_smul]; rfl
  have hψO_eig : opOdd α ⟨(evenOddIsometry ψ.1).snd, hψO⟩ = z • (evenOddIsometry ψ.1).snd := by
    rw [← hψO_eq, hψ, map_smul]; rfl
  have hφE_eig : opEven α ⟨(evenOddIsometry φ.1).fst, hφE⟩ = z • (evenOddIsometry φ.1).fst := by
    rw [← hφE_eq, hφ, map_smul]; rfl
  have hφO_eig : opOdd α ⟨(evenOddIsometry φ.1).snd, hφO⟩ = z • (evenOddIsometry φ.1).snd := by
    rw [← hφO_eq, hφ, map_smul]; rfl
  have hdisj : ∀ {u : lp (fun _ : ℕ ↦ ℂ) 2} {hu : u ∈ (opEven α).domain}
      {v : lp (fun _ : ℕ ↦ ℂ) 2} {hv : v ∈ (opOdd α).domain},
      u ≠ 0 → opEven α ⟨u, hu⟩ = z • u → v ≠ 0 → opOdd α ⟨v, hv⟩ = z • v → False := by
    intro u hu v hv hu0 hue hv0 hvo
    obtain ⟨j, hj⟩ := eigenvalue_mem_range_of_isOrderedEigenbasis
      (isSelfAdjoint_opEven α).isFormalAdjoint (ssqvRealSectorData hα).1.2.1 ⟨u, hu⟩ hu0 hue
    obtain ⟨k, hk⟩ := eigenvalue_mem_range_of_isOrderedEigenbasis
      (isSelfAdjoint_opOdd α).isFormalAdjoint (ssqvRealSectorData hα).2.2.1 ⟨v, hv⟩ hv0 hvo
    have hre := congrArg Complex.re (hj.symm.trans hk)
    exact ne_sortedEigenvalue_opEven_opOdd hα j k (by simpa using hre)
  have hψ_split : (evenOddIsometry ψ.1).fst ≠ 0 ∨ (evenOddIsometry ψ.1).snd ≠ 0 := by
    by_contra! hboth
    have hev0 : evenOddIsometry ψ.1 = 0 := WithLp.ofLp_injective 2 (Prod.ext hboth.1 hboth.2)
    exact hψ_ne (evenOddIsometry.injective (hev0.trans (map_zero _).symm))
  rcases hψ_split with hψE_ne | hψO_ne
  · have hψO_z : (evenOddIsometry ψ.1).snd = 0 := by
      by_contra hne; exact hdisj hψE_ne hψE_eig hne hψO_eig
    have hφO_z : (evenOddIsometry φ.1).snd = 0 := by
      by_contra hne; exact hdisj hψE_ne hψE_eig hne hφO_eig
    obtain ⟨c, hc⟩ := opEven_eigenvector_collinear
      ⟨(evenOddIsometry ψ.1).fst, hψE⟩ ⟨(evenOddIsometry φ.1).fst, hφE⟩ hψE_ne hψE_eig hφE_eig
    dsimp only at hc
    refine ⟨c, evenOddIsometry.injective ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simpa [map_smul, WithLp.ofLp_smul] using hc
    · simp only [map_smul, WithLp.ofLp_smul, Prod.smul_snd]
      change (evenOddIsometry φ.1).snd = c • (evenOddIsometry ψ.1).snd
      rw [hψO_z, hφO_z, smul_zero]
  · have hψE_z : (evenOddIsometry ψ.1).fst = 0 := by
      by_contra hne; exact hdisj hne hψE_eig hψO_ne hψO_eig
    have hφE_z : (evenOddIsometry φ.1).fst = 0 := by
      by_contra hne; exact hdisj hne hφE_eig hψO_ne hψO_eig
    obtain ⟨c, hc⟩ := opOdd_eigenvector_collinear
      ⟨(evenOddIsometry ψ.1).snd, hψO⟩ ⟨(evenOddIsometry φ.1).snd, hφO⟩ hψO_ne hψO_eig hφO_eig
    dsimp only at hc
    refine ⟨c, evenOddIsometry.injective ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp only [map_smul, WithLp.ofLp_smul, Prod.smul_fst]
      change (evenOddIsometry φ.1).fst = c • (evenOddIsometry ψ.1).fst
      rw [hψE_z, hφE_z, smul_zero]
    · simpa [map_smul, WithLp.ofLp_smul] using hc

theorem wholeLineSSQVOp_hermitian_unit_eigenvector_eq {α : ℝ} (hα : 0 < α) {m : ℕ}
    (ψ : (wholeLineSSQVOp α).domain)
    (hnorm : ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2)‖ = 1)
    (hherm : ∀ k : ℤ, (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (-k) = star ((ψ : lp (fun _ : ℤ ↦ ℂ) 2) k))
    (heig : wholeLineSSQVOp α ψ =
      ((wholeLineSSQVOp α).sortedEigenvalue m : ℂ) • (ψ : lp (fun _ : ℤ ↦ ℂ) 2)) :
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) = ssqvEigenbasis hα m ∨
      (ψ : lp (fun _ : ℤ ↦ ℂ) 2) = -ssqvEigenbasis hα m := by
  let φ := ssqvEigenbasis hα m
  have hφ_dom := (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m
  have hφ_eig : wholeLineSSQVOp α ⟨φ, hφ_dom⟩ =
      ((wholeLineSSQVOp α).sortedEigenvalue m : ℂ) • φ := by
    rw [sortedEigenvalue_wholeLineSSQVOp_eq hα]
    exact (isOrderedEigenbasis_ssqvEigenbasis hα).apply_eq m
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hn := (ssqvEigenbasis hα).orthonormal.1 m
    change ‖φ‖ = 1 at hn
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨c, hc⟩ := wholeLineSSQVOp_eigenvector_collinear hα ⟨φ, hφ_dom⟩ ψ hφ_ne hφ_eig heig
  dsimp only at hc
  have hcnorm : ‖c‖ = 1 := by
    have hn := congrArg norm hc
    rw [hnorm, norm_smul, (ssqvEigenbasis hα).orthonormal.1 m, mul_one] at hn
    exact hn.symm
  have hk_ne : ∃ k : ℤ, φ k ≠ 0 := by
    by_contra! hzero
    exact hφ_ne (lp.ext (funext hzero))
  obtain ⟨k, hk⟩ := hk_ne
  have hc_conj : star c = c := by
    have h1 := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z (-k)) hc
    have h2 := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ star (z k)) hc
    have hφ_herm : φ (-k) = star (φ k) := ssqvEigenbasis_hermitian hα m k
    rw [hherm k] at h1
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul'] at h1 h2
    rw [hφ_herm] at h1
    have hmul : c * star (φ k) = star c * star (φ k) := h1.symm.trans h2
    exact (mul_right_cancel₀ (star_ne_zero.mpr hk) hmul).symm
  have hcim : c.im = 0 := by
    have him := congrArg Complex.im hc_conj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hcre : c = (c.re : ℂ) := Complex.ext rfl hcim
  rw [hcre, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hcnorm
  rcases hcnorm with h1 | h1
  · left; rw [hc, hcre, h1, Complex.ofReal_one, one_smul]
  · right; rw [hc, hcre, h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

end WholeLineEigenbasis

section SobolevEigenbasis

/-- The `m`-th normalized real eigenfunction of `wholeLineSSQVOp α` in `AddCircle.Sobolev 1 1`. -/
def ssqvEigenSobolev {α : ℝ} (hα : 0 < α) (m : ℕ) : AddCircle.Sobolev 1 1 :=
  sobolevOfSSQVDomain hα (ssqvEigenbasis hα m)
    ((isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m) (ssqvEigenbasis_hermitian hα m)

theorem ssqvEigenSobolev_coeff {α : ℝ} (hα : 0 < α) (m : ℕ) (k : ℤ) :
    (ssqvEigenSobolev hα m).coeff k = ssqvEigenbasis hα m k :=
  sobolevOfSSQVDomain_coeff hα _ _ _ k

theorem fourierSeqCLM_ssqvEigenSobolev {α : ℝ} (hα : 0 < α) (m : ℕ) :
    fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ssqvEigenSobolev hα m)) =
      ssqvEigenbasis hα m :=
  fourierSeqCLM_inclusion_sobolevOfSSQVDomain hα _ _ _

theorem orthonormal_toLp_ssqvEigenSobolev {α : ℝ} (hα : 0 < α) :
    Orthonormal ℝ (fun m : ℕ ↦ AddCircle.Sobolev.toLp 1 1 (ssqvEigenSobolev hα m)) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  rw [inner_toLp_sobolev_eq_re_lp, fourierSeqCLM_ssqvEigenSobolev, fourierSeqCLM_ssqvEigenSobolev]
  rw [orthonormal_iff_ite.mp (ssqvEigenbasis hα).orthonormal m₁ m₂]
  split_ifs <;> simp

theorem spatialSpectralQuadForm_ssqvEigenSobolev {α : ℝ} (hα : 0 < α) (m : ℕ) :
    spatialSpectralQuadForm α (ssqvEigenSobolev hα m) =
      (wholeLineSSQVOp α).sortedEigenvalue m := by
  have hmem :
      fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ssqvEigenSobolev hα m)) ∈
        (wholeLineSSQVOp α).domain := by
    rw [fourierSeqCLM_ssqvEigenSobolev]
    exact (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m
  have hsp := (spatialSpectralQuadForm_eq_re_inner hα.le (ssqvEigenSobolev hα m) hmem).2.2.1
  rw [hsp]
  have hsub :
      (⟨fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ssqvEigenSobolev hα m)),
          hmem⟩ : (wholeLineSSQVOp α).domain) =
        ⟨ssqvEigenbasis hα m, (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m⟩ :=
    Subtype.ext (fourierSeqCLM_ssqvEigenSobolev hα m)
  rw [hsub, sortedEigenvalue_wholeLineSSQVOp_eq hα,
    (isOrderedEigenbasis_ssqvEigenbasis hα).apply_eq m,
    fourierSeqCLM_ssqvEigenSobolev hα m, inner_smul_right,
    inner_self_eq_norm_sq_to_K, (ssqvEigenbasis hα).orthonormal.1 m]
  simp

theorem eq_or_neg_ssqvEigenSobolev_of_fourier {α : ℝ} (hα : 0 < α)
    {f : AddCircle.Sobolev 1 1} {m : ℕ}
    (h : fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f) = ssqvEigenbasis hα m ∨
      fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f) = -ssqvEigenbasis hα m) :
    f = ssqvEigenSobolev hα m ∨ f = -ssqvEigenSobolev hα m := by
  rcases h with h | h
  · left
    refine AddCircle.Sobolev.ext_coeff fun k ↦ ?_
    have hk := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) h
    simpa [fourierSeqCLM_apply, ssqvEigenSobolev_coeff] using hk
  · right
    refine AddCircle.Sobolev.ext_coeff fun k ↦ ?_
    have hk := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) h
    simpa [fourierSeqCLM_apply, ssqvEigenSobolev_coeff] using hk

/-- Real-linear isometry `EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] ℓ²(ℤ; ℂ)` obtained by composing an
`L²`-isometric map into `AddCircle.Sobolev 1 1` with `fourierSeqCLM`. -/
def sobolevToFourierIso {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toLinearMap :=
    fourierSeqCLM.toLinearMap.comp
      ((AddCircle.Sobolev.inclusion (Nat.zero_le 1)).toLinearMap.comp Φ)
  norm_map' y := by
    change ‖fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (Φ y))‖ = ‖y‖
    rw [fourierSeqCLM.norm_map, ← (AddCircle.Sobolev.equivLpZero 1).norm_map,
      ← AddCircle.Sobolev.toLp_zero 1, AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1),
      hiso y]

@[simp]
theorem sobolevToFourierIso_apply {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (y : EuclideanSpace ℝ (Fin d)) :
    sobolevToFourierIso Φ hiso y =
      fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (Φ y)) := by
  unfold sobolevToFourierIso; rfl

end SobolevEigenbasis

end Papers.arxiv_2304_13239

