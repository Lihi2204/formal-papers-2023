module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.EntropyFunctional
public import Papers.arxiv_2301_13292.RiemannJump

import PaperLib.Algebra.BigOperators.ByParts

/-!
# Feasible Tangent Cone, Cluster Optimality, and Jump Equivalence

Formalizes Section 4 (lines 366–394) and the cluster jump equivalence (Section 2, lines
184–211) of E. Yu. Panov, *On the structure of entropy solutions to the Riemann problem for a
degenerate nonlinear parabolic equation* (arXiv:2301.13292), under standard Lean axioms.

## Main declarations

- `feasibleDirCone`, `mem_feasibleDirCone_iff`, `feasibleDirCone_eq_univ_of_mem_openCone`,
  `isMinOn_riemannEntropy_iff_fderiv_nonneg`: feasible direction cone `T(ξ₀)` and the variational
  first-order optimality criterion.
- `sum_Ico_mul_nonneg_iff_sum_eq_zero_suffix_nonneg`: summation-by-parts block equivalence
  between monotone-cone nonnegativity and.
- `IsMaximalCluster`, `exists_maximalCluster`, `maximalCluster_unique`,
  `mem_feasibleDirCone_iff_maximalCluster`,
  `fderiv_riemannEntropy_nonneg_feasibleDirCone_iff_cluster`: maximal breakpoint clusters `[k, l]`
  and equivalence between `\label{extr}` and `\label{4a}`/`\label{4b}`.
- `riemannEntropyPartialDeriv_cluster_gt`, `riemannEntropyPartialDeriv_cluster_fst`,
  `sum_partialDeriv_cluster_eq`, `suffix_sum_partialDeriv_cluster_eq`,
  `cluster_optimality_iff_rh_oleinik`, `isMinOn_riemannEntropy_iff_all_clusters_rh_oleinik`:
  sharp cluster partial derivatives, exact equivalence with `\label{RGb}`/`\label{Olb}` and
  `\label{RG1a}`/`\label{RGa}`/`\label{Ola}`.
- `erratum_L388_counterexample`: genuine-carrier counterexample to the Section 4 (`L388`)
  partial-derivative formula when `k < l`.

## Source correspondence

`NonltDiff.tex`:
- Section 4, lines 366–373: `feasibleDirCone`, `mem_feasibleDirCone_iff`,
  `feasibleDirCone_eq_univ_of_mem_openCone`, `isMinOn_riemannEntropy_iff_fderiv_nonneg`.
- Section 4, lines 373–382:
  `sum_Ico_mul_nonneg_iff_sum_eq_zero_suffix_nonneg`, `IsMaximalCluster`,
  `fderiv_riemannEntropy_nonneg_feasibleDirCone_iff_cluster`.
- Section 4, lines 383–393 and Section 2, lines 184–211: `sum_partialDeriv_cluster_eq`,
  `suffix_sum_partialDeriv_cluster_eq`, `cluster_optimality_iff_rh_oleinik`,
  `isMinOn_riemannEntropy_iff_all_clusters_rh_oleinik`.

## Formalization Notes

- `NonltDiff.tex` (Section 4, lines 385–388): for a maximal
  cluster `ξ_k = ⋯ = ξ_l = c` with `k < l`, line 385 restricts
  `∂E/∂ξ_i = (u_i - u_{i-1})(ξ_i - v_{i-1})` to `k < i < l` and line 388 states
  `∂E/∂ξ_l = A(u)'(c+)`, omitting the left-neighbor quadratic contribution
  `(u_l - u_{l-1})(ξ_l - v_{l-1})` (and when `k = l`, combining the left and right terms).
  See `riemannEntropyPartialDeriv_cluster_gt`, `riemannEntropyPartialDeriv_cluster_fst`, and
  `erratum_L388_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Feasible direction / tangent cone (`T(ξ₀)` at `\label{extr}`) -/

section FeasibleTangentCone

private lemma monotone_fin_iff_succ {d : ℕ} (v : Fin d → ℝ) :
    Monotone v ↔ ∀ (i : ℕ) (hi : i + 1 < d), v ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ v ⟨i + 1, hi⟩ := by
  constructor
  · intro hv i hi; exact hv (Fin.mk_le_mk.mpr (Nat.le_succ i))
  · intro h a b hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    have hstep : ∀ m : ℕ, (hm : a.val + m < d) → v a ≤ v ⟨a.val + m, hm⟩ := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih => intro hm; exact (ih (Nat.lt_of_succ_lt hm)).trans (h (a.val + m) hm)
    have res := hstep k (hk ▸ b.isLt)
    rwa [show (⟨a.val + k, hk ▸ b.isLt⟩ : Fin d) = b from Fin.ext hk.symm] at res

/-- Feasible direction / tangent cone `T(ξ) = {p ∈ ℝ^d | ∃ h > 0, ξ + h • p ∈ Ω}` to
`riemannCone` at `ξ`. -/
def feasibleDirCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : Set (Fin (riemannDim hn aVal) → ℝ) :=
  {p | ∃ h : ℝ, 0 < h ∧ ξ + h • p ∈ riemannCone hn aVal}

/-- Defining formula for `feasibleDirCone`. -/
theorem feasibleDirCone_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    feasibleDirCone hn aVal ξ = {p | ∃ h : ℝ, 0 < h ∧ ξ + h • p ∈ riemannCone hn aVal} := by
  rw [feasibleDirCone]

/-- Existential membership characterization for `feasibleDirCone`. -/
theorem mem_feasibleDirCone_exists {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ p : Fin (riemannDim hn aVal) → ℝ) :
    p ∈ feasibleDirCone hn aVal ξ ↔ ∃ h : ℝ, 0 < h ∧ ξ + h • p ∈ riemannCone hn aVal := by
  rw [feasibleDirCone_def, Set.mem_ofPred_eq]

/-- Algebraic characterization of `feasibleDirCone` at `ξ ∈ riemannCone`: `p` is feasible iff
`p_i ≤ p_{i+1}` whenever `ξ_i = ξ_{i+1}`. -/
@[simp]
theorem mem_feasibleDirCone_iff {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    (p : Fin (riemannDim hn aVal) → ℝ) :
    p ∈ feasibleDirCone hn aVal ξ ↔
      ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
        ξ ⟨i, Nat.lt_of_succ_lt hi⟩ = ξ ⟨i + 1, hi⟩ →
          p ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ p ⟨i + 1, hi⟩ := by
  rw [mem_feasibleDirCone_exists]
  rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff] at hξ
  constructor
  · rintro ⟨h, hh, hp⟩ i hi heq
    rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff] at hp
    have hle := hp.1 (Fin.mk_le_mk.mpr (Nat.le_succ i) :
      (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin _) ≤ ⟨i + 1, hi⟩)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq] at hle
    exact le_of_mul_le_mul_left (by linarith) hh
  · intro hp
    by_cases hd : riemannDim hn aVal = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff]
      exact ⟨fun a _ _ ↦ (Nat.not_lt_zero a.val (hd ▸ a.isLt)).elim, fun _ hi _ ↦ by omega⟩
    · have hne : (Finset.univ : Finset (Fin (riemannDim hn aVal))).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
      let bound : Fin (riemannDim hn aVal) → ℝ := fun idx ↦
        if hi : idx.val + 1 < riemannDim hn aVal then
          if ξ idx < ξ ⟨idx.val + 1, hi⟩ then
            (ξ ⟨idx.val + 1, hi⟩ - ξ idx) / (|p idx - p ⟨idx.val + 1, hi⟩| + 1)
          else 1
        else 1
      have hbound_pos : ∀ idx, 0 < bound idx := fun idx ↦ by
        dsimp only [bound]; split_ifs with _ hlt
        · exact div_pos (sub_pos.mpr hlt) (by positivity)
        · exact zero_lt_one
        · exact zero_lt_one
      let h := Finset.univ.inf' hne bound
      have hh : 0 < h := (Finset.lt_inf'_iff hne).mpr fun idx _ ↦ hbound_pos idx
      have hgap : ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
          ξ ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ ⟨i + 1, hi⟩ →
            (ξ + h • p) ⟨i, Nat.lt_of_succ_lt hi⟩ < (ξ + h • p) ⟨i + 1, hi⟩ := by
        intro i hi hlt
        let idx : Fin (riemannDim hn aVal) := ⟨i, Nat.lt_of_succ_lt hi⟩
        have hle_b : h ≤ bound idx := Finset.inf'_le bound (Finset.mem_univ idx)
        have hb_eq : bound idx = (ξ ⟨i + 1, hi⟩ - ξ idx) / (|p idx - p ⟨i + 1, hi⟩| + 1) := by
          dsimp only [bound, idx]
          split_ifs; rfl
        rw [hb_eq] at hle_b
        have hden : 0 < |p idx - p ⟨i + 1, hi⟩| + 1 := by positivity
        have h1 : h * (p idx - p ⟨i + 1, hi⟩) ≤ h * |p idx - p ⟨i + 1, hi⟩| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hh.le
        have h2 : h * |p idx - p ⟨i + 1, hi⟩| < h * (|p idx - p ⟨i + 1, hi⟩| + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) hh
        have h3 : h * (|p idx - p ⟨i + 1, hi⟩| + 1) ≤ ξ ⟨i + 1, hi⟩ - ξ idx :=
          (le_div_iff₀ hden).mp hle_b
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, idx] at h1 h2 h3 ⊢; linarith
      refine ⟨h, hh, ?_⟩
      rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff]
      refine ⟨(monotone_fin_iff_succ (ξ + h • p)).mpr fun i hi ↦ ?_, fun i hi ha ↦ ?_⟩
      · rcases eq_or_lt_of_le (hξ.1 (Fin.mk_le_mk.mpr (Nat.le_succ i))) with heq | hlt
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq]
          linarith [mul_le_mul_of_nonneg_left (hp i hi heq) hh.le]
        · exact (hgap i hi hlt).le
      · exact hgap i hi (hξ.2 i hi ha)

/-- For any `ξ` and `η ∈ riemannCone`, the difference `η - ξ` belongs to `feasibleDirCone`. -/
theorem sub_mem_feasibleDirCone {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {η : Fin (riemannDim hn aVal) → ℝ}
    (hη : η ∈ riemannCone hn aVal) :
    η - ξ ∈ feasibleDirCone hn aVal ξ :=
  ⟨1, zero_lt_one, by simpa only [one_smul, add_sub_cancel] using hη⟩

/-- At an interior point `ξ ∈ riemannOpenCone` (`Int Ω`), the feasible direction cone equals
all of `Fin d → ℝ`. -/
theorem feasibleDirCone_eq_univ_of_mem_openCone {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannOpenCone hn aVal) :
    feasibleDirCone hn aVal ξ = Set.univ := by
  ext p
  rw [mem_feasibleDirCone_iff (riemannOpenCone_subset_riemannCone hn aVal hξ)]
  simp only [mem_univ, iff_true]
  intro i hi heq
  rw [mem_riemannOpenCone_iff] at hξ
  exact absurd heq (hξ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).ne

/-- Variational first-order optimality: `ξ₀ ∈ riemannCone` minimizes
`riemannEntropy` on `riemannCone` iff `0 ≤ fderiv ℝ E ξ₀ p` for all `p ∈ feasibleDirCone`. -/
theorem isMinOn_riemannEntropy_iff_fderiv_nonneg {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ₀ : Fin (riemannDim hn aVal) → ℝ} (hξ₀ : ξ₀ ∈ riemannCone hn aVal) :
    IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ₀ ↔
      ∀ p ∈ feasibleDirCone hn aVal ξ₀,
        0 ≤ fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ₀ p := by
  constructor
  · intro hmin p hp
    obtain ⟨h₀, hh₀, hcone⟩ := (mem_feasibleDirCone_exists hn aVal ξ₀ p).mp hp
    let g : ℝ → ℝ := fun t ↦ riemannEntropy hn uNode vVal aVal (ξ₀ + t • p)
    have hE_fderiv := hasFDerivAt_riemannEntropy hn uNode vVal aVal
      (riemannCone_subset_riemannDiffOpenSet hn aVal hξ₀)
    have hline : HasDerivAt (fun t : ℝ ↦ ξ₀ + t • p) p 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const p).const_add ξ₀)
    have h0 : ξ₀ + (0 : ℝ) • p = ξ₀ := by simp
    have hE0 : HasFDerivAt (riemannEntropy hn uNode vVal aVal)
        (fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ₀) (ξ₀ + (0 : ℝ) • p) := by
      rw [h0]; exact hE_fderiv.differentiableAt.hasFDerivAt
    have hg : HasDerivAt g (fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ₀ p) 0 :=
      hE0.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (g t - g 0)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ₀ p)) := by
      simpa only [zero_add] using hg.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (g t - g 0) := by
      refine eventually_of_mem (Ioo_mem_nhdsGT hh₀) fun t ht ↦ ?_
      have hseg : ξ₀ + t • p ∈ riemannCone hn aVal := by
        have heq : (1 - t / h₀) • ξ₀ + (t / h₀) • (ξ₀ + h₀ • p) = ξ₀ + t • p := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hh₀.ne']; ring
        rw [← heq]
        exact convex_riemannCone hn aVal hξ₀ hcone
          (sub_nonneg.mpr ((div_le_one hh₀).mpr ht.2.le))
          (div_nonneg ht.1.le hh₀.le) (sub_add_cancel _ _)
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (by simpa [g] using hmin hseg))
    exact ge_of_tendsto htend hev
  · intro hgrad
    exact isMinOn_riemannEntropy_of_fderiv_nonneg hu_mono vVal hξ₀ fun η hη ↦
      hgrad (η - ξ₀) (sub_mem_feasibleDirCone ξ₀ hη)

end FeasibleTangentCone

/-! ### 2. Summation-by-parts block equivalence -/

section SummationByParts

/-- Block equivalence (`\label{4a}` / `\label{4b}`): a weighted sum `∑_{i=k₀}^{l₀} g(i) p(i)`
is nonnegative for all vectors `p` monotone on `[k₀, l₀]` iff the total sum vanishes and every
proper suffix sum over `[j, l₀]` (`k₀ < j ≤ l₀`) is nonnegative. -/
theorem sum_Ico_mul_nonneg_iff_sum_eq_zero_suffix_nonneg (g : ℕ → ℝ) {k₀ l₀ : ℕ}
    (hkl : k₀ ≤ l₀) :
    (∀ p : ℕ → ℝ, (∀ i ∈ Finset.Ico k₀ l₀, p i ≤ p (i + 1)) →
      0 ≤ ∑ i ∈ Finset.Ico k₀ (l₀ + 1), g i * p i) ↔
    (∑ i ∈ Finset.Ico k₀ (l₀ + 1), g i = 0 ∧
      ∀ j ∈ Finset.Ioc k₀ l₀, 0 ≤ ∑ i ∈ Finset.Ico j (l₀ + 1), g i) := by
  constructor
  · intro H
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have h1 := H (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ le_rfl)
      have h2 := H (fun _ ↦ (-1 : ℝ)) (fun _ _ ↦ le_rfl)
      simp only [mul_one, mul_neg, Finset.sum_neg_distrib] at h1 h2; linarith
    · obtain ⟨hkj, hjl⟩ := Finset.mem_Ioc.mp hj
      let p : ℕ → ℝ := fun i ↦ if j ≤ i then 1 else 0
      have hp : ∀ i ∈ Finset.Ico k₀ l₀, p i ≤ p (i + 1) := fun i _ ↦ by
        dsimp only [p]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
      have hsum := H p hp
      rw [← Finset.sum_Ico_consecutive (fun i ↦ g i * p i) hkj.le (hjl.trans (Nat.le_succ _))]
        at hsum
      have hz : ∑ i ∈ Finset.Ico k₀ j, g i * p i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [p, not_le.mpr (Finset.mem_Ico.mp hi).2]
      have ho : ∑ i ∈ Finset.Ico j (l₀ + 1), g i * p i =
          ∑ i ∈ Finset.Ico j (l₀ + 1), g i := Finset.sum_congr rfl fun i hi ↦ by
        simp [p, (Finset.mem_Ico.mp hi).1]
      rwa [hz, zero_add, ho] at hsum
  · rintro ⟨hzero, hsuf⟩ p hp
    have hbp := Finset.sum_Ico_by_parts_Ico_suffix p g (Nat.lt_succ_of_le hkl)
    simp only [smul_eq_mul] at hbp
    rw [show (∑ i ∈ Finset.Ico k₀ (l₀ + 1), g i * p i) =
        ∑ i ∈ Finset.Ico k₀ (l₀ + 1), p i * g i from
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, hbp, hzero, mul_zero, zero_add]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    obtain ⟨hki, hil⟩ := Finset.mem_Ico.mp hi
    exact mul_nonneg (sub_nonneg.mpr (hp i hi))
      (hsuf (i + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hki, hil⟩))

end SummationByParts

/-! ### 3. Maximal clusters and equivalence between `\label{extr}` and `\label{4a}`/`\label{4b}` -/

section MaximalClusters

/-- A maximal breakpoint cluster `[k, l]` (`1 ≤ k ≤ l ≤ d`) of `ξ`: all breakpoints
`ξ_k = ⋯ = ξ_l = c` coincide, while `ξ_{k-1} < c < ξ_{l+1}` in `EReal`. -/
def IsMaximalCluster {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k l : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ l ∧ l ≤ riemannDim hn aVal ∧
    ∃ c : ℝ,
      (∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) ∧
      riemannBreak hn aVal ξ (k - 1) < (c : EReal) ∧
      (c : EReal) < riemannBreak hn aVal ξ (l + 1)

/-- Defining formula for `IsMaximalCluster`. -/
theorem isMaximalCluster_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k l : ℕ) :
    IsMaximalCluster hn aVal ξ k l ↔
      1 ≤ k ∧ k ≤ l ∧ l ≤ riemannDim hn aVal ∧
        ∃ c : ℝ,
          (∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) ∧
          riemannBreak hn aVal ξ (k - 1) < (c : EReal) ∧
          (c : EReal) < riemannBreak hn aVal ξ (l + 1) :=
  Iff.rfl

/-- Characterization of `IsMaximalCluster` without an existential quantifier. -/
theorem isMaximalCluster_iff {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k l : ℕ) :
    IsMaximalCluster hn aVal ξ k l ↔
      1 ≤ k ∧ k ≤ l ∧ l ≤ riemannDim hn aVal ∧
        (∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = riemannBreak hn aVal ξ k) ∧
        riemannBreak hn aVal ξ (k - 1) < riemannBreak hn aVal ξ k ∧
        riemannBreak hn aVal ξ l < riemannBreak hn aVal ξ (l + 1) := by
  constructor
  · rintro ⟨hk1, hkl, hld, c, hclust, hleft, hright⟩
    have hck := hclust k le_rfl hkl
    have hcl := hclust l hkl le_rfl
    exact ⟨hk1, hkl, hld, fun i hi1 hi2 ↦ (hclust i hi1 hi2).trans hck.symm,
      hck ▸ hleft, hcl ▸ hright⟩
  · rintro ⟨hk1, hkl, hld, hclust, hleft, hright⟩
    let c : ℝ := ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkl.trans hld)⟩
    have hck : riemannBreak hn aVal ξ k = (c : EReal) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1,
        riemannBreak_succ hn aVal ξ ((Nat.sub_lt hk1 zero_lt_one).trans_le (hkl.trans hld))]
    refine ⟨hk1, hkl, hld, c, fun i hi1 hi2 ↦ (hclust i hi1 hi2).trans hck, hck ▸ hleft, ?_⟩
    rw [← hck, ← hclust l hkl le_rfl]; exact hright

/-- Lower bound `1 ≤ k` on a maximal cluster `[k, l]`. -/
theorem IsMaximalCluster.one_le {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l) :
    1 ≤ k := h.1

/-- Ordering `k ≤ l` on a maximal cluster `[k, l]`. -/
theorem IsMaximalCluster.le {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l) :
    k ≤ l := h.2.1

/-- Upper bound `l ≤ riemannDim hn aVal` on a maximal cluster `[k, l]`. -/
theorem IsMaximalCluster.le_dim {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l) :
    l ≤ riemannDim hn aVal := h.2.2.1

/-- All breakpoints `riemannBreak i` (`k ≤ i ≤ l`) in a maximal cluster equal
`(ξ ⟨k - 1, _⟩ : EReal)`. -/
theorem IsMaximalCluster.riemannBreak_eq {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l)
    {i : ℕ} (hi1 : k ≤ i) (hi2 : i ≤ l) :
    riemannBreak hn aVal ξ i =
      (ξ ⟨k - 1, (Nat.sub_lt h.one_le zero_lt_one).trans_le (h.le.trans h.le_dim)⟩ : EReal) := by
  rcases h with ⟨hk1, hkl, hld, c, hclust, _, _⟩
  have hck := hclust k le_rfl hkl
  have hk_eq : (ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkl.trans hld)⟩ : EReal) = riemannBreak hn aVal ξ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk1, riemannBreak_succ hn aVal ξ
      ((Nat.sub_lt hk1 zero_lt_one).trans_le (hkl.trans hld))]
  exact (hclust i hi1 hi2).trans (hck.symm.trans hk_eq.symm)

/-- Strict gap on the left of a maximal cluster: `riemannBreak (k - 1) < (c : EReal)`. -/
theorem IsMaximalCluster.riemannBreak_left_lt {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l) :
    riemannBreak hn aVal ξ (k - 1) <
      (ξ ⟨k - 1, (Nat.sub_lt h.one_le zero_lt_one).trans_le (h.le.trans h.le_dim)⟩ : EReal) := by
  rw [← h.riemannBreak_eq le_rfl h.le]
  exact ((isMaximalCluster_iff hn aVal ξ k l).mp h).2.2.2.2.1

/-- Strict gap on the right of a maximal cluster: `(c : EReal) < riemannBreak (l + 1)`. -/
theorem IsMaximalCluster.lt_riemannBreak_right {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l) :
    (ξ ⟨k - 1, (Nat.sub_lt h.one_le zero_lt_one).trans_le (h.le.trans h.le_dim)⟩ : EReal) <
      riemannBreak hn aVal ξ (l + 1) := by
  rw [← h.riemannBreak_eq h.le le_rfl]
  exact ((isMaximalCluster_iff hn aVal ξ k l).mp h).2.2.2.2.2

/-- Equality of real coordinates `ξ_{i-1} = ξ_{k-1}` within a maximal cluster `[k, l]`. -/
theorem IsMaximalCluster.xi_eq {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (h : IsMaximalCluster hn aVal ξ k l)
    {i : ℕ} (hi1 : k ≤ i) (hi2 : i ≤ l) :
    ξ ⟨i - 1, (Nat.sub_lt (h.one_le.trans hi1) zero_lt_one).trans_le (hi2.trans h.le_dim)⟩ =
      ξ ⟨k - 1, (Nat.sub_lt h.one_le zero_lt_one).trans_le (h.le.trans h.le_dim)⟩ := by
  have heq := h.riemannBreak_eq hi1 hi2
  have hi_pos : 1 ≤ i := h.one_le.trans hi1
  conv_lhs at heq =>
    rw [← Nat.sub_add_cancel hi_pos, riemannBreak_succ hn aVal ξ
      ((Nat.sub_lt hi_pos zero_lt_one).trans_le (hi2.trans h.le_dim))]
  exact EReal.coe_eq_coe_iff.mp heq

/-- Uniqueness of the maximal cluster containing an index `i`: overlapping maximal clusters
coincide. -/
theorem maximalCluster_unique {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k₁ l₁ k₂ l₂ i : ℕ}
    (h₁ : IsMaximalCluster hn aVal ξ k₁ l₁) (h₂ : IsMaximalCluster hn aVal ξ k₂ l₂)
    (hi1 : k₁ ≤ i) (hil1 : i ≤ l₁) (hi2 : k₂ ≤ i) (hil2 : i ≤ l₂) :
    k₁ = k₂ ∧ l₁ = l₂ := by
  obtain ⟨_, _, _, c₁, hc₁, hl₁, hr₁⟩ := h₁
  obtain ⟨_, _, _, c₂, hc₂, hl₂, hr₂⟩ := h₂
  have hc_eq : c₁ = c₂ := EReal.coe_eq_coe_iff.mp ((hc₁ i hi1 hil1).symm.trans (hc₂ i hi2 hil2))
  subst hc_eq
  refine ⟨by_contradiction fun hne ↦ ?_, by_contradiction fun hne ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd (hc₁ (k₂ - 1) (by omega) (by omega)) hl₂.ne
    · exact absurd (hc₂ (k₁ - 1) (by omega) (by omega)) hl₁.ne
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd (hc₂ (l₁ + 1) (by omega) (by omega)) hr₁.ne'
    · exact absurd (hc₁ (l₂ + 1) (by omega) (by omega)) hr₂.ne'

/-- Every index `i` (`1 ≤ i ≤ riemannDim hn aVal`) of a monotone vector `ξ` lies in a maximal
cluster `[k, l]`. -/
theorem exists_maximalCluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {i : ℕ}
    (hi1 : 1 ≤ i) (hid : i ≤ riemannDim hn aVal) :
    ∃ k l, IsMaximalCluster hn aVal ξ k l ∧ k ≤ i ∧ i ≤ l := by
  let c : ℝ := ξ ⟨i - 1, (Nat.sub_lt hi1 zero_lt_one).trans_le hid⟩
  have hci : riemannBreak hn aVal ξ i = (c : EReal) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1,
      riemannBreak_succ hn aVal ξ ((Nat.sub_lt hi1 zero_lt_one).trans_le hid)]
  let sL : Finset ℕ := (Finset.range i).filter fun j ↦ riemannBreak hn aVal ξ j < (c : EReal)
  have h0_mem : 0 ∈ sL := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hi1, by rw [riemannBreak_zero]; exact EReal.bot_lt_coe c⟩
  let m := sL.max' ⟨0, h0_mem⟩
  have hm_mem := Finset.max'_mem sL ⟨0, h0_mem⟩
  have hm_lt : m < i := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  let sR : Finset ℕ := (Finset.Icc (i + 1) (riemannDim hn aVal + 1)).filter
    fun j ↦ (c : EReal) < riemannBreak hn aVal ξ j
  have hd_mem : riemannDim hn aVal + 1 ∈ sR := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_succ hid, le_rfl⟩,
      by rw [riemannBreak_succ_dim]; exact EReal.coe_lt_top c⟩
  let r := sR.min' ⟨riemannDim hn aVal + 1, hd_mem⟩
  have hr_mem := Finset.min'_mem sR ⟨riemannDim hn aVal + 1, hd_mem⟩
  have hr_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
  have hmono := monotone_riemannBreak hn aVal hξ
  refine ⟨m + 1, r - 1, ⟨Nat.succ_pos m, by omega, by omega, c, fun j hj1 hj2 ↦ ?_,
      by simpa using (Finset.mem_filter.mp hm_mem).2,
      by simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
        (Finset.mem_filter.mp hr_mem).2⟩, by omega, by omega⟩
  rcases le_total j i with hji | hij
  · apply le_antisymm ((hmono hji).trans_eq hci)
    rcases eq_or_lt_of_le hji with rfl | hji_lt
    · exact hci.ge
    · by_contra hlt; push Not at hlt
      exact absurd (Finset.le_max' sL j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hji_lt, hlt⟩)) (by omega)
  · apply le_antisymm _ (hci.symm.trans_le (hmono hij))
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact hci.le
    · by_contra hlt; push Not at hlt
      exact absurd (Finset.min'_le sR j (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hij_lt, by omega⟩, hlt⟩)) (by omega)

/-- Existence and uniqueness of the maximal cluster containing `i` (`1 ≤ i ≤ d`). -/
theorem existsUnique_maximalCluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {i : ℕ}
    (hi1 : 1 ≤ i) (hid : i ≤ riemannDim hn aVal) :
    ∃! p : ℕ × ℕ, IsMaximalCluster hn aVal ξ p.1 p.2 ∧ p.1 ≤ i ∧ i ≤ p.2 := by
  obtain ⟨k, l, hkl, hki, hil⟩ := exists_maximalCluster hξ hi1 hid
  refine ⟨(k, l), ⟨hkl, hki, hil⟩, fun ⟨k', l'⟩ ⟨hkl', hki', hil'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := maximalCluster_unique hkl' hkl hki' hil' hki hil; rfl

/-- `p ∈ feasibleDirCone` iff `p` is nondecreasing on every maximal cluster `[k, l]`. -/
theorem mem_feasibleDirCone_iff_maximalCluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    (p : Fin (riemannDim hn aVal) → ℝ) :
    p ∈ feasibleDirCone hn aVal ξ ↔
      ∀ k l, IsMaximalCluster hn aVal ξ k l →
        ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
          i ∈ Finset.Ico (k - 1) (l - 1) →
            p ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ p ⟨i + 1, hi⟩ := by
  rw [mem_feasibleDirCone_iff hξ]
  constructor
  · intro hp k l hkl i hi hmem
    obtain ⟨hki, hil⟩ := Finset.mem_Ico.mp hmem
    have heq := hkl.xi_eq (by omega : k ≤ i + 1) (by omega : i + 1 ≤ l)
    have heq' := hkl.xi_eq (by omega : k ≤ i + 2) (by omega : i + 2 ≤ l)
    exact hp i hi (by simpa [Nat.add_sub_cancel] using heq.trans heq'.symm)
  · intro hp i hi heq
    obtain ⟨k, l, hkl, hki, hil⟩ := exists_maximalCluster
      ((mem_riemannCone_iff hn aVal ξ).mp hξ).monotone (Nat.succ_pos i) hi.le
    have hi_lt : i + 1 < l := by
      by_contra hge
      have hle_eq : l = i + 1 := by omega
      have hlt := hkl.lt_riemannBreak_right
      rcases hle_eq with rfl
      rw [riemannBreak_succ hn aVal ξ hi, ← heq] at hlt
      have h1 := hkl.xi_eq hki hil
      simp only [Nat.succ_sub_one] at h1
      rw [h1] at hlt; exact lt_irrefl _ hlt
    exact hp k l hkl i hi (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Variational equivalence (`\label{extr} ↔ \label{4a} ∧ \label{4b}`): nonnegativity of
`fderiv ℝ E ξ` on `feasibleDirCone` holds iff every maximal cluster `[k, l]` satisfies
the cluster sum and suffix-sum optimality conditions. -/
theorem fderiv_riemannEntropy_nonneg_feasibleDirCone_iff_cluster {n : ℕ} {hn : 0 < n}
    (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) :
    (∀ p ∈ feasibleDirCone hn aVal ξ,
      0 ≤ fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ p) ↔
    ∀ k l, IsMaximalCluster hn aVal ξ k l →
      (∑ i ∈ Finset.Ico (k - 1) l,
        (if hi : i < riemannDim hn aVal then
          riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0)) = 0 ∧
      ∀ j ∈ Finset.Ioc k l,
        0 ≤ ∑ i ∈ Finset.Ico (j - 1) l,
          (if hi : i < riemannDim hn aVal then
            riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0) := by
  let d := riemannDim hn aVal
  let g : ℕ → ℝ := fun i ↦
    if hi : i < d then riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0
  have hfderiv : ∀ p : Fin d → ℝ,
      fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ p =
        ∑ i ∈ Finset.range d, g i * (if hi : i < d then p ⟨i, hi⟩ else 0) := fun p ↦ by
    rw [fderiv_riemannEntropy_apply hn uNode vVal aVal
      (riemannCone_subset_riemannDiffOpenSet hn aVal hξ) p, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun idx _ ↦ by simp [g]
  constructor
  · intro H k l hkl
    have hk1 := hkl.one_le
    have hkl_le := hkl.le
    have hld := hkl.le_dim
    have hl_succ : l - 1 + 1 = l := Nat.sub_add_cancel (hk1.trans hkl_le)
    have hblk := (sum_Ico_mul_nonneg_iff_sum_eq_zero_suffix_nonneg g
      (Nat.sub_le_sub_right hkl_le 1)).mp fun q hq ↦ by
      let p : Fin d → ℝ := fun idx ↦
        if k - 1 ≤ idx.val ∧ idx.val < l then q idx.val else 0
      have hp_cone : p ∈ feasibleDirCone hn aVal ξ := by
        rw [mem_feasibleDirCone_iff_maximalCluster hξ]
        intro k' l' hk'l' i hi hmem
        obtain ⟨hk'i, hil'⟩ := Finset.mem_Ico.mp hmem
        by_cases hin : k - 1 ≤ i ∧ i + 1 < l
        · have hq_i := hq i (Finset.mem_Ico.mpr ⟨hin.1, by omega⟩)
          have h1 : p ⟨i, Nat.lt_of_succ_lt hi⟩ = q i :=
            ite_eq_left (⟨hin.1, by omega⟩ : k - 1 ≤ i ∧ i < l)
          have h2 : p ⟨i + 1, hi⟩ = q (i + 1) :=
            ite_eq_left (⟨by omega, hin.2⟩ : k - 1 ≤ i + 1 ∧ i + 1 < l)
          rwa [h1, h2]
        · have hk1 := hkl.one_le
          have hk'1 := hk'l'.one_le
          have hnot1 : ¬ (k - 1 ≤ i ∧ i < l) := fun h ↦ by
            obtain ⟨rfl, rfl⟩ := maximalCluster_unique hkl hk'l'
              (i := i + 1) (by omega) (by omega) (by omega) (by omega)
            omega
          have hnot2 : ¬ (k - 1 ≤ i + 1 ∧ i + 1 < l) := fun h ↦ by
            obtain ⟨rfl, rfl⟩ := maximalCluster_unique hkl hk'l'
              (i := i + 2) (by omega) (by omega) (by omega) (by omega)
            omega
          dsimp only [p]
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
      have hnn := H p hp_cone
      rw [hfderiv p] at hnn
      have hrw : (∑ i ∈ Finset.range d, g i * (if hi : i < d then p ⟨i, hi⟩ else 0)) =
          ∑ i ∈ Finset.Ico (k - 1) l, g i * q i := by
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (fun i ↦ g i * if hi : i < d then p ⟨i, hi⟩ else 0)
            (Nat.zero_le l) hld,
          ← Finset.sum_Ico_consecutive (fun i ↦ g i * if hi : i < d then p ⟨i, hi⟩ else 0)
            (Nat.zero_le (k - 1)) (Nat.le_trans (Nat.sub_le k 1) hkl_le)]
        have hz1 : ∑ i ∈ Finset.Ico 0 (k - 1),
            g i * (if hi : i < d then p ⟨i, hi⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := (Finset.mem_Ico.mp hi).2
            by_cases hid : i < d
            · rw [dite_eq_left hid]; dsimp only [p]; rw [ite_eq_right (by omega), mul_zero]
            · rw [dite_eq_right hid, mul_zero]
        have hz2 : ∑ i ∈ Finset.Ico l d,
            g i * (if hi : i < d then p ⟨i, hi⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := (Finset.mem_Ico.mp hi).1
            by_cases hid : i < d
            · rw [dite_eq_left hid]; dsimp only [p]; rw [ite_eq_right (by omega), mul_zero]
            · rw [dite_eq_right hid, mul_zero]
        have hmid : (∑ i ∈ Finset.Ico (k - 1) l,
            g i * (if hi : i < d then p ⟨i, hi⟩ else 0)) =
            ∑ i ∈ Finset.Ico (k - 1) l, g i * q i :=
          Finset.sum_congr rfl fun i hi ↦ by
            obtain ⟨hki, hil⟩ := Finset.mem_Ico.mp hi
            rw [dite_eq_left (hil.trans_le hld)]; dsimp only [p]; rw [ite_eq_left ⟨hki, hil⟩]
        rw [hz1, hz2, zero_add, add_zero, hmid]
      rwa [hrw, ← hl_succ] at hnn
    rw [hl_succ] at hblk
    refine ⟨hblk.1, fun j hj ↦ ?_⟩
    obtain ⟨hkj, hjl⟩ := Finset.mem_Ioc.mp hj
    exact hblk.2 (j - 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  · intro Hcluster p hp
    rw [hfderiv p]
    let q : ℕ → ℝ := fun i ↦ if hi : i < d then p ⟨i, hi⟩ else 0
    have hind : ∀ m : ℕ, m ≤ d →
        (m = 0 ∨ riemannBreak hn aVal ξ m < riemannBreak hn aVal ξ (m + 1)) →
          0 ≤ ∑ i ∈ Finset.range m, g i * q i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm hgap
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have hgap' := hgap.resolve_left hm0
          obtain ⟨k, l, hkl, hkm, hml⟩ := exists_maximalCluster
            ((mem_riemannCone_iff hn aVal ξ).mp hξ).monotone (Nat.pos_of_ne_zero hm0) hm
          have hl_eq : l = m := by
            by_contra hne
            have hm1 : m + 1 ≤ l := lt_of_le_of_ne hml (Ne.symm hne)
            exact hgap'.ne ((hkl.riemannBreak_eq hkm hml).trans (hkl.riemannBreak_eq
              (hkm.trans (Nat.le_succ m)) hm1).symm)
          rcases hl_eq with rfl
          have hk1 := hkl.one_le
          have hl_succ : l - 1 + 1 = l := Nat.sub_add_cancel (hk1.trans hkm)
          have hprev : 0 ≤ ∑ i ∈ Finset.range (k - 1), g i * q i := by
            refine ih (k - 1) (by omega) (by omega) (Or.inr ?_)
            have hlt := hkl.riemannBreak_left_lt
            rwa [← hkl.riemannBreak_eq le_rfl hkm, ← Nat.sub_add_cancel hk1] at hlt
          have hblk : 0 ≤ ∑ i ∈ Finset.Ico (k - 1) l, g i * q i := by
            have hC := Hcluster k l hkl
            have hiff := (sum_Ico_mul_nonneg_iff_sum_eq_zero_suffix_nonneg g
              (Nat.sub_le_sub_right hkm 1)).mpr ⟨by
                rw [hl_succ]; exact hC.1, fun j hj ↦ by
                obtain ⟨hkj, hjl⟩ := Finset.mem_Ioc.mp hj
                simpa [hl_succ] using hC.2 (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)⟩
            rw [hl_succ] at hiff
            refine hiff q fun i hi ↦ ?_
            obtain ⟨_, hil⟩ := Finset.mem_Ico.mp hi
            have hid1 : i < d := by omega
            have hid2 : i + 1 < d := by omega
            dsimp only [q]; rw [dite_eq_left hid1, dite_eq_left hid2]
            exact (mem_feasibleDirCone_iff_maximalCluster hξ p).mp hp k l hkl i hid2 hi
          rw [← Finset.sum_range_add_sum_Ico (fun i ↦ g i * q i) (by omega : k - 1 ≤ l)]
          exact add_nonneg hprev hblk
    exact hind d le_rfl (Or.inr (by
      rw [riemannBreak_succ_dim]; exact riemannBreak_lt_top hn aVal ξ le_rfl))

end MaximalClusters

/-! ### 4. Sharp cluster partial derivatives and jump equivalence -/

section ClusterJumpEquivalence

private lemma sum_Ico_dite_eq_sum_filter {d a l : ℕ} (hl : l ≤ d) (f : Fin d → ℝ) :
    (∑ i ∈ Finset.Ico a l, if hi : i < d then f ⟨i, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ a ≤ i.val ∧ i.val < l), f i :=
  Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_Ico.mp hi).2.trans_le hl⟩ : Fin d))
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi⟩)
    (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
    (fun b hb ↦ ⟨b.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hb).2, Fin.eta b b.isLt⟩)
    (fun i hi ↦ by simp [(Finset.mem_Ico.mp hi).2.trans_le hl])

/-- Inside a maximal cluster `[k, l]` of `ξ ∈ riemannCone`, every interior coefficient `a_m`
(`k ≤ m < l`) is nonpositive (`a_m ≤ 0`). -/
theorem aVal_not_pos_of_maximalCluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) {k l m : ℕ}
    (hkl : IsMaximalCluster hn aVal ξ k l) (hkm : k ≤ m) (hml : m < l) :
    aVal ⟨m, hml.trans_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hlt := riemannBreak_lt_succ_of_admissible ((mem_riemannCone_iff hn aVal ξ).mp hξ)
    (hml.le.trans hkl.le_dim) (hml.trans_le (hkl.le_dim.trans (riemannDim_le hn aVal))) hpos
  rw [hkl.riemannBreak_eq hkm hml.le, hkl.riemannBreak_eq (hkm.trans (Nat.le_succ m)) hml] at hlt
  exact lt_irrefl _ hlt

/-- When `∀ i, 0 ≤ aVal i`, every interior coefficient `a_m` (`k ≤ m < l`) of a maximal cluster
vanishes (`a_m = 0`). -/
theorem aVal_eq_zero_of_maximalCluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ aVal i) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {k l m : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l)
    (hkm : k ≤ m) (hml : m < l) :
    aVal ⟨m, hml.trans_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ = 0 :=
  le_antisymm (aVal_not_pos_of_maximalCluster hξ hkl hkm hml) (ha_nonneg _)

private lemma riemannRightPartial_cluster_simplify {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {k l i : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l)
    (hki : k ≤ i) (hil : i ≤ l) :
    (if hi1_n : i - 1 + 1 < n then
      if 0 < aVal ⟨i - 1 + 1, hi1_n⟩ then
        (aVal ⟨i - 1 + 1, hi1_n⟩ * (uNode ⟨i - 1 + 2, Nat.succ_lt_succ hi1_n⟩ -
            uNode ⟨i - 1 + 1, Nat.lt_succ_of_lt hi1_n⟩) /
          (extGaussCDF ((riemannBreak hn aVal ξ (i - 1 + 2) - vVal ⟨i - 1 + 1, hi1_n⟩) /
              aVal ⟨i - 1 + 1, hi1_n⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ (i - 1 + 1) - vVal ⟨i - 1 + 1, hi1_n⟩) /
              aVal ⟨i - 1 + 1, hi1_n⟩))) *
          gaussianPDFReal 0 1 ((ξ ⟨i - 1, (Nat.sub_lt (hkl.one_le.trans hki)
            zero_lt_one).trans_le (hil.trans hkl.le_dim)⟩ - vVal ⟨i - 1 + 1, hi1_n⟩) /
              aVal ⟨i - 1 + 1, hi1_n⟩)
      else 0 else 0) =
      if i = l then riemannRightDiffDeriv hn uNode vVal aVal ξ l else 0 := by
  have hi_pos : 1 ≤ i := hkl.one_le.trans hki
  have hi_succ : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
  have hi_succ2 : i - 1 + 2 = i + 1 := by omega
  rcases eq_or_lt_of_le hil with rfl | hilt
  · rw [ite_eq_left rfl]
    by_cases hi1_n : i - 1 + 1 < n
    · have hln : i < n := by omega
      by_cases hpos : 0 < aVal ⟨i - 1 + 1, hi1_n⟩
      · have hpos' : 0 < aVal ⟨i, hln⟩ := by
          rwa [show (⟨i, hln⟩ : Fin n) = ⟨i - 1 + 1, hi1_n⟩ from Fin.ext hi_succ.symm]
        rw [dite_eq_left hi1_n, ite_eq_left hpos,
          riemannRightDiffDeriv_of_pos uNode vVal ξ hi_pos hkl.le_dim hln hpos']
        simp_rw [hi_succ, hi_succ2]
      · have hnp : aVal ⟨i, hln⟩ ≤ 0 := not_lt.mp <| by
          rwa [show (⟨i, hln⟩ : Fin n) = ⟨i - 1 + 1, hi1_n⟩ from Fin.ext hi_succ.symm]
        rw [dite_eq_left hi1_n, ite_eq_right hpos,
          riemannRightDiffDeriv_of_nonpos uNode vVal ξ fun _ ↦ hnp]
    · rw [dite_eq_right hi1_n,
        riemannRightDiffDeriv_of_nonpos uNode vVal ξ fun h ↦ absurd (by omega) hi1_n]
  · rw [ite_eq_right hilt.ne]
    split_ifs with hi1_n hpos
    · exfalso
      have hnp := aVal_not_pos_of_maximalCluster hξ hkl hki hilt
      rw [show (⟨i - 1 + 1, hi1_n⟩ : Fin n) = ⟨i, hilt.trans_le
        (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ from Fin.ext hi_succ] at hpos
      exact not_lt_of_ge hnp hpos
    · rfl
    · rfl

/-- True sharp partial derivative formula for `k < i ≤ l` (1-based `i`): includes the quadratic
term `(u_i - u_{i-1})(c - v_{i-1})` EVEN AT `i = l`, repairing `NonltDiff.tex:388`. -/
theorem riemannEntropyPartialDeriv_cluster_gt {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {k l i : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l)
    (hki : k < i) (hil : i ≤ l) {c : ℝ} (hc : riemannBreak hn aVal ξ k = (c : EReal)) :
    riemannEntropyPartialDeriv hn uNode vVal aVal ξ
        ⟨i - 1, (Nat.sub_lt (hkl.one_le.trans hki.le) zero_lt_one).trans_le
          (hil.trans hkl.le_dim)⟩ =
      (uNode ⟨i, Nat.lt_succ_of_le (hil.trans (hkl.le_dim.trans (riemannDim_le hn aVal)))⟩ -
       uNode ⟨i - 1, Nat.lt_succ_of_lt ((Nat.sub_lt (hkl.one_le.trans hki.le)
         zero_lt_one).trans_le (hil.trans (hkl.le_dim.trans (riemannDim_le hn aVal))))⟩) *
        (c - vVal ⟨i - 1, ((Nat.sub_lt (hkl.one_le.trans hki.le) zero_lt_one).trans_le
          (hil.trans hkl.le_dim)).trans_le (riemannDim_le hn aVal)⟩) +
      (if i = l then riemannRightDiffDeriv hn uNode vVal aVal ξ l else 0) := by
  have hi_pos : 1 ≤ i := hkl.one_le.trans hki.le
  have hi_succ : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
  have hnp := aVal_not_pos_of_maximalCluster hξ hkl (by omega : k ≤ i - 1) (by omega : i - 1 < l)
  have hc_eq : ξ ⟨k - 1, (Nat.sub_lt hkl.one_le zero_lt_one).trans_le
      (hkl.le.trans hkl.le_dim)⟩ = c := by
    have hbr := hkl.riemannBreak_eq le_rfl hkl.le
    rw [hc] at hbr; exact (EReal.coe_eq_coe_iff.mp hbr).symm
  have hxi : ξ ⟨i - 1, (Nat.sub_lt hi_pos zero_lt_one).trans_le (hil.trans hkl.le_dim)⟩ = c :=
    (hkl.xi_eq hki.le hil).trans hc_eq
  rw [riemannEntropyPartialDeriv_def, riemannRightPartial_cluster_simplify hn uNode vVal aVal hξ
    hkl hki.le hil, ite_eq_right (not_lt_of_ge hnp), hxi]
  simp_rw [hi_succ]

/-- Sharp partial derivative formula at the left endpoint `i = k` (1-based `k`) of a maximal
cluster `[k, l]`, handling both `k < l` and `k = l`. -/
theorem riemannEntropyPartialDeriv_cluster_fst {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {k l : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l)
    {c : ℝ} (hc : riemannBreak hn aVal ξ k = (c : EReal)) :
    riemannEntropyPartialDeriv hn uNode vVal aVal ξ
        ⟨k - 1, (Nat.sub_lt hkl.one_le zero_lt_one).trans_le (hkl.le.trans hkl.le_dim)⟩ =
      (if 0 < aVal ⟨k - 1, ((Nat.sub_lt hkl.one_le zero_lt_one).trans_le
          (hkl.le.trans hkl.le_dim)).trans_le (riemannDim_le hn aVal)⟩ then
         -riemannLeftDiffDeriv hn uNode vVal aVal ξ k
       else (uNode ⟨k, Nat.lt_succ_of_le
           ((hkl.le.trans hkl.le_dim).trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨k - 1, Nat.lt_succ_of_lt (((Nat.sub_lt hkl.one_le zero_lt_one).trans_le
           (hkl.le.trans hkl.le_dim)).trans_le (riemannDim_le hn aVal))⟩) *
           (c - vVal ⟨k - 1, ((Nat.sub_lt hkl.one_le zero_lt_one).trans_le
             (hkl.le.trans hkl.le_dim)).trans_le (riemannDim_le hn aVal)⟩)) +
      (if k = l then riemannRightDiffDeriv hn uNode vVal aVal ξ l else 0) := by
  have hk1 := hkl.one_le
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hkd : k ≤ riemannDim hn aVal := hkl.le.trans hkl.le_dim
  have hc_eq : ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ = c := by
    have hbr := hkl.riemannBreak_eq le_rfl hkl.le
    rw [hc] at hbr; exact (EReal.coe_eq_coe_iff.mp hbr).symm
  rw [riemannEntropyPartialDeriv_def, riemannRightPartial_cluster_simplify hn uNode vVal aVal hξ
    hkl le_rfl hkl.le]
  congr 1
  by_cases ha : 0 < aVal ⟨k - 1, ((Nat.sub_lt hk1 zero_lt_one).trans_le hkd).trans_le
      (riemannDim_le hn aVal)⟩
  · rw [ite_eq_left ha, ite_eq_left ha, riemannLeftDiffDeriv_of_pos uNode vVal ξ hk1 hkd ha]
    simp only [hk_succ]; ring
  · rw [ite_eq_right ha, ite_eq_right ha, hc_eq]
    simp_rw [hk_succ]

private lemma sum_Ico_right_indicator (a l : ℕ) (hal : a < l) (R : ℝ) :
    (∑ i ∈ Finset.Ico a l, if i + 1 = l then R else 0) = R := by
  have hmem : l - 1 ∈ Finset.Ico a l := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (l - 1) (fun i _ hne ↦ ite_eq_right (by omega))
    (fun h ↦ (h hmem).elim), ite_eq_left (by omega)]

/-- Exact identity between the cluster total partial-derivative sum and the
Rankine–Hugoniot jump expression. -/
theorem sum_partialDeriv_cluster_eq {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {k l : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l)
    {c : ℝ} (hc : riemannBreak hn aVal ξ k = (c : EReal)) :
    (∑ i ∈ Finset.Ico (k - 1) l,
      if hi : i < riemannDim hn aVal then
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩
      else 0) =
    -((∑ m ∈ Finset.Ico (riemannClusterLeftIdx aVal k) l,
        if hm : m < n then
          (vVal ⟨m, hm⟩ - c) *
            (uNode ⟨m + 1, Nat.succ_lt_succ hm⟩ - uNode ⟨m, Nat.lt_succ_of_lt hm⟩)
        else 0) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k)) := by
  have hk1 := hkl.one_le
  have hkl_le := hkl.le
  have hld := hkl.le_dim
  have hk_n : k ≤ n := (hkl_le.trans hld).trans (riemannDim_le hn aVal)
  have hk_lt : k - 1 < n := (Nat.sub_lt hk1 zero_lt_one).trans_le hk_n
  have hkd : k - 1 < riemannDim hn aVal := (Nat.sub_lt hk1 zero_lt_one).trans_le (hkl_le.trans hld)
  have hsing : Finset.Ico (k - 1) k = {k - 1} := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hsplit : (∑ i ∈ Finset.Ico (k - 1) l,
      if hi : i < riemannDim hn aVal then
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0) =
      riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨k - 1, hkd⟩ +
      ∑ i ∈ Finset.Ico k l,
        if hi : i < riemannDim hn aVal then
          riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0 := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : k - 1 ≤ k) hkl_le, hsing, Finset.sum_singleton,
      dite_eq_left hkd]
  have htail : (∑ i ∈ Finset.Ico k l,
      if hi : i < riemannDim hn aVal then
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0) =
      -(∑ m ∈ Finset.Ico k l,
          if hm : m < n then
            (vVal ⟨m, hm⟩ - c) *
              (uNode ⟨m + 1, Nat.succ_lt_succ hm⟩ - uNode ⟨m, Nat.lt_succ_of_lt hm⟩)
          else 0) +
        (if k < l then riemannRightDiffDeriv hn uNode vVal aVal ξ l else 0) := by
    rcases eq_or_lt_of_le hkl_le with rfl | hkl_lt
    · simp
    · have hcongr : (∑ i ∈ Finset.Ico k l,
          if hi : i < riemannDim hn aVal then
            riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0) =
          ∑ i ∈ Finset.Ico k l,
            (-(if hi : i < n then
                (vVal ⟨i, hi⟩ - c) *
                  (uNode ⟨i + 1, Nat.succ_lt_succ hi⟩ - uNode ⟨i, Nat.lt_succ_of_lt hi⟩)
              else 0) +
              if i + 1 = l then riemannRightDiffDeriv hn uNode vVal aVal ξ l else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hki, hil⟩ := Finset.mem_Ico.mp hi
        have hid : i < riemannDim hn aVal := hil.trans_le hld
        have hin : i < n := hid.trans_le (riemannDim_le hn aVal)
        rw [dite_eq_left hid, dite_eq_left hin]
        have hgt := riemannEntropyPartialDeriv_cluster_gt uNode vVal hξ hkl
          (by omega : k < i + 1) hil hc
        simp only [Nat.add_sub_cancel] at hgt
        rw [hgt]; ring
      rw [hcongr, Finset.sum_add_distrib, ite_eq_left hkl_lt,
        sum_Ico_right_indicator k l hkl_lt (riemannRightDiffDeriv hn uNode vVal aVal ξ l),
        Finset.sum_neg_distrib]
  by_cases ha : 0 < aVal ⟨k - 1, hk_lt⟩
  · have hkfst := riemannEntropyPartialDeriv_cluster_fst uNode vVal hξ hkl hc
    rw [ite_eq_left ha] at hkfst
    rw [hsplit, hkfst, htail, riemannClusterLeftIdx_of_pos hk1 hk_n ha]
    rcases eq_or_lt_of_le hkl_le with rfl | hkl_lt
    · simp only [Finset.Ico_self, Finset.sum_empty, lt_self_iff_false, ite_true, ite_false,
        neg_zero, zero_add]; ring
    · rw [ite_eq_right hkl_lt.ne, ite_eq_left hkl_lt]; ring
  · have hnp : aVal ⟨k - 1, hk_lt⟩ ≤ 0 := not_lt.mp ha
    have hkfst := riemannEntropyPartialDeriv_cluster_fst uNode vVal hξ hkl hc
    rw [ite_eq_right ha] at hkfst
    rw [hsplit, hkfst, htail, riemannClusterLeftIdx_of_nonpos hk1 hk_n hnp,
      riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hk1 (hkl_le.trans hld) hnp]
    have hsplit_m : (∑ m ∈ Finset.Ico (k - 1) l,
        if hm : m < n then
          (vVal ⟨m, hm⟩ - c) *
            (uNode ⟨m + 1, Nat.succ_lt_succ hm⟩ - uNode ⟨m, Nat.lt_succ_of_lt hm⟩)
        else 0) =
        (vVal ⟨k - 1, hk_lt⟩ - c) *
          (uNode ⟨k, Nat.lt_succ_of_le hk_n⟩ - uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩) +
        ∑ m ∈ Finset.Ico k l,
          if hm : m < n then
            (vVal ⟨m, hm⟩ - c) *
              (uNode ⟨m + 1, Nat.succ_lt_succ hm⟩ - uNode ⟨m, Nat.lt_succ_of_lt hm⟩)
          else 0 := by
      rw [← Finset.sum_Ico_consecutive _ (by omega : k - 1 ≤ k) hkl_le, hsing, Finset.sum_singleton,
        dite_eq_left hk_lt]
      congr 2; congr 2; exact Fin.ext (Nat.sub_add_cancel hk1)
    rw [hsplit_m]
    rcases eq_or_lt_of_le hkl_le with rfl | hkl_lt
    · simp only [Finset.Ico_self, Finset.sum_empty, lt_self_iff_false, ite_true, ite_false]; ring
    · rw [ite_eq_right hkl_lt.ne, ite_eq_left hkl_lt]; ring

/-- Exact identity between each cluster suffix sum (`\label{4b}`, `k < j ≤ l`) and the
nodal Oleinik expression. -/
theorem suffix_sum_partialDeriv_cluster_eq {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {k l j : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l)
    (hkj : k < j) (hjl : j ≤ l) {c : ℝ} (hc : riemannBreak hn aVal ξ k = (c : EReal)) :
    (∑ i ∈ Finset.Ico (j - 1) l,
      if hi : i < riemannDim hn aVal then
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩
      else 0) =
    -((∑ m ∈ Finset.Ico (j - 1) l,
        if hm : m < n then
          (vVal ⟨m, hm⟩ - c) *
            (uNode ⟨m + 1, Nat.succ_lt_succ hm⟩ - uNode ⟨m, Nat.lt_succ_of_lt hm⟩)
        else 0) -
      riemannRightDiffDeriv hn uNode vVal aVal ξ l) := by
  have hk1 := hkl.one_le
  have hld := hkl.le_dim
  have hjl_lt : j - 1 < l := by omega
  have hcongr : (∑ i ∈ Finset.Ico (j - 1) l,
      if hi : i < riemannDim hn aVal then
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0) =
      ∑ i ∈ Finset.Ico (j - 1) l,
        (-(if hi : i < n then
            (vVal ⟨i, hi⟩ - c) *
              (uNode ⟨i + 1, Nat.succ_lt_succ hi⟩ - uNode ⟨i, Nat.lt_succ_of_lt hi⟩)
          else 0) +
          if i + 1 = l then riemannRightDiffDeriv hn uNode vVal aVal ξ l else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hji, hil⟩ := Finset.mem_Ico.mp hi
    have hid : i < riemannDim hn aVal := hil.trans_le hld
    have hin : i < n := hid.trans_le (riemannDim_le hn aVal)
    rw [dite_eq_left hid, dite_eq_left hin]
    have hgt := riemannEntropyPartialDeriv_cluster_gt uNode vVal hξ hkl
      (by omega : k < i + 1) hil hc
    simp only [Nat.add_sub_cancel] at hgt
    rw [hgt]; ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_Ico_right_indicator (j - 1) l hjl_lt (riemannRightDiffDeriv hn uNode vVal aVal ξ l)]
  ring

/-- Equivalence on a maximal cluster `[k, l]` between and
(`RiemannJump`'s `\label{RGb}`). -/
theorem cluster_optimality_iff_rh_oleinik {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) {k l : ℕ}
    (hkl : IsMaximalCluster hn aVal ξ k l) :
    ((∑ i ∈ Finset.Ico (k - 1) l,
        if hi : i < riemannDim hn aVal then
          riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩
        else 0) = 0 ∧
      ∀ j ∈ Finset.Ioc k l,
        0 ≤ ∑ i ∈ Finset.Ico (j - 1) l,
          if hi : i < riemannDim hn aVal then
            riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩
          else 0) ↔
    ((∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦
          riemannClusterLeftIdx aVal k ≤ i.val ∧ i.val < l),
        (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
          (uNode ⟨i.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
           uNode ⟨i.val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩)) -
        (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
         riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0) ∧
      ∀ j : ℕ, riemannClusterLeftIdx aVal k < j → j < l →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦ j ≤ i.val ∧ i.val < l),
          (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
            (uNode ⟨i.val + 1,
                Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
             uNode ⟨i.val,
                Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩)) -
          riemannRightDiffDeriv hn uNode vVal aVal ξ l ≤ 0 := by
  have hk1 := hkl.one_le
  have hld := hkl.le_dim
  let c : ℝ := ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkl.le.trans hld)⟩
  have hc : riemannBreak hn aVal ξ k = (c : EReal) := hkl.riemannBreak_eq le_rfl hkl.le
  have hsum_eq : ∀ a : ℕ, k - 1 ≤ a →
      (∑ m ∈ Finset.Ico a l,
        if hm : m < n then
          (vVal ⟨m, hm⟩ - c) *
            (uNode ⟨m + 1, Nat.succ_lt_succ hm⟩ - uNode ⟨m, Nat.lt_succ_of_lt hm⟩)
        else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦ a ≤ i.val ∧ i.val < l),
        (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
          (uNode ⟨i.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
           uNode ⟨i.val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩) := by
    intro a ha
    rw [← sum_Ico_dite_eq_sum_filter hld]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, hml⟩ := Finset.mem_Ico.mp hm
    have hmd : m < riemannDim hn aVal := hml.trans_le hld
    have hmn : m < n := hmd.trans_le (riemannDim_le hn aVal)
    have hxm : ξ ⟨m, hmd⟩ = c := by
      simpa [Nat.add_sub_cancel] using hkl.xi_eq (by omega : k ≤ m + 1) hml
    rw [dite_eq_left hmn, dite_eq_left hmd, hxm]
  have hRH_iff :
      (∑ i ∈ Finset.Ico (k - 1) l,
        if hi : i < riemannDim hn aVal then
          riemannEntropyPartialDeriv hn uNode vVal aVal ξ ⟨i, hi⟩ else 0) = 0 ↔
      (∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦
            riemannClusterLeftIdx aVal k ≤ i.val ∧ i.val < l),
          (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
            (uNode ⟨i.val + 1,
                Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
             uNode ⟨i.val,
                Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩)) -
        (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
         riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 := by
    rw [sum_partialDeriv_cluster_eq uNode vVal hξ hkl hc,
      hsum_eq _ (pred_le_riemannClusterLeftIdx aVal k), neg_eq_zero]
  constructor
  · rintro ⟨h4a, h4b⟩
    refine ⟨hRH_iff.mp h4a, fun j hkj hjl ↦ ?_⟩
    have hkm : k - 1 < j := (pred_le_riemannClusterLeftIdx aVal k).trans_lt hkj
    have h4b_j := h4b (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
    rw [suffix_sum_partialDeriv_cluster_eq uNode vVal hξ hkl (by omega) (by omega) hc,
      Nat.add_sub_cancel, hsum_eq j hkm.le] at h4b_j
    linarith
  · rintro ⟨hRGb, hOlb⟩
    refine ⟨hRH_iff.mpr hRGb, fun j hj ↦ ?_⟩
    obtain ⟨hkj, hjl⟩ := Finset.mem_Ioc.mp hj
    rw [suffix_sum_partialDeriv_cluster_eq uNode vVal hξ hkl hkj hjl hc,
      hsum_eq (j - 1) (by omega)]
    rcases eq_or_lt_of_le ((riemannClusterLeftIdx_le aVal k).trans (by omega : k ≤ j - 1)) with
      heq | hlt
    · rw [← heq]
      linarith [riemannLeftDiffDeriv_nonneg hu_mono vVal ((mem_riemannCone_iff hn aVal ξ).mp hξ) k]
    · linarith [hOlb (j - 1) hlt (by omega)]

/-- Main equivalence (`Theorem 1` / Section 4): `ξ ∈ riemannCone` minimizes `riemannEntropy`
on `riemannCone` iff every maximal cluster `[k, l]` of `ξ` satisfies `[A(u)] = 0`,
the conservative Rankine–Hugoniot condition, and the Oleinik condition. -/
theorem isMinOn_riemannEntropy_iff_all_clusters_rh_oleinik {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) :
    IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ ↔
      ∀ k l (hkl : IsMaximalCluster hn aVal ξ k l),
        ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩,
            pwConstA uNode aVal s ^ 2) -
          (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
              ((riemannClusterLeftIdx_le aVal k).trans
                (hkl.le.trans (hkl.le_dim.trans (riemannDim_le hn aVal))))⟩,
            pwConstA uNode aVal s ^ 2) = 0) ∧
        (-ξ ⟨k - 1, (Nat.sub_lt hkl.one_le zero_lt_one).trans_le (hkl.le.trans hkl.le_dim)⟩ *
            (uNode ⟨l, Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ -
             uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
               ((riemannClusterLeftIdx_le aVal k).trans
                 (hkl.le.trans (hkl.le_dim.trans (riemannDim_le hn aVal))))⟩) +
          ((∫ s in (0 : ℝ)..uNode ⟨l,
                Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩,
              pwConstV uNode vVal s) -
           (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
              ((riemannClusterLeftIdx_le aVal k).trans
                (hkl.le.trans (hkl.le_dim.trans (riemannDim_le hn aVal))))⟩,
              pwConstV uNode vVal s)) -
          (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
           riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0) ∧
        (∀ w ∈ Set.Icc
            (uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
              ((riemannClusterLeftIdx_le aVal k).trans
                (hkl.le.trans (hkl.le_dim.trans (riemannDim_le hn aVal))))⟩)
            (uNode ⟨l, Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩),
          -ξ ⟨k - 1, (Nat.sub_lt hkl.one_le zero_lt_one).trans_le (hkl.le.trans hkl.le_dim)⟩ *
              (uNode ⟨l, Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ - w) +
            ((∫ s in (0 : ℝ)..uNode ⟨l,
                  Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩,
                pwConstV uNode vVal s) -
             (∫ s in (0 : ℝ)..w, pwConstV uNode vVal s)) -
            riemannRightDiffDeriv hn uNode vVal aVal ξ l ≤ 0) := by
  rw [isMinOn_riemannEntropy_iff_fderiv_nonneg hu_mono vVal hξ,
    fderiv_riemannEntropy_nonneg_feasibleDirCone_iff_cluster uNode vVal hξ]
  constructor
  · intro H k l hkl
    have hclust : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = _ :=
      fun i hi1 hi2 ↦ hkl.riemannBreak_eq hi1 hi2
    have h_adm := (mem_riemannCone_iff hn aVal ξ).mp hξ
    obtain ⟨hRGb, hOlb⟩ := (cluster_optimality_iff_rh_oleinik hu_mono vVal hξ hkl).mp (H k l hkl)
    have hRGa := (riemann_rankineHugoniot_iff hu_mono vVal ξ hkl.one_le hkl.le hkl.le_dim
      hclust).mpr hRGb
    have hOla := (riemann_oleinik_of_rh_iff hu_mono vVal h_adm hkl.one_le hkl.le hkl.le_dim
      hclust hRGa).mpr hOlb
    exact ⟨diffFlux_jump_eq_zero hu_mono ha_nonneg h_adm hkl.one_le hkl.le hkl.le_dim hclust,
      hRGa, hOla⟩
  · intro H k l hkl
    have hclust : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = _ :=
      fun i hi1 hi2 ↦ hkl.riemannBreak_eq hi1 hi2
    have h_adm := (mem_riemannCone_iff hn aVal ξ).mp hξ
    obtain ⟨_, hRGa, hOla⟩ := H k l hkl
    have hRGb := (riemann_rankineHugoniot_iff hu_mono vVal ξ hkl.one_le hkl.le hkl.le_dim
      hclust).mp hRGa
    have hOlb := (riemann_oleinik_of_rh_iff hu_mono vVal h_adm hkl.one_le hkl.le hkl.le_dim
      hclust hRGa).mp hOla
    exact (cluster_optimality_iff_rh_oleinik hu_mono vVal hξ hkl).mpr ⟨hRGb, hOlb⟩

end ClusterJumpEquivalence

/-! ### 5. Genuine-carrier counterexample for Section 4 (`L388`) erratum -/

section ErratumCounterexample

/-- Genuine-carrier counterexample to `NonltDiff.tex:388`: for `n = 2`, `uNode = ![0, 1, 2]`,
`vVal = ![1, -1]`, and `aVal = ![0, 0]`, the unique minimizer is `ξ₀ = ![0, 0]`, which forms a
single maximal cluster `k = 1 < l = 2` at `c = 0`. Here `A(u)'(c+) = 0`, yet
`∂E/∂ξ₂(ξ₀) = (u₂ - u₁)(0 - v₁) = 1 ≠ 0`. -/
theorem erratum_L388_counterexample :
    let uNode : Fin 3 → ℝ := ![0, 1, 2]
    let vVal : Fin 2 → ℝ := ![1, -1]
    let aVal : Fin 2 → ℝ := ![0, 0]
    let hn : 0 < (2 : ℕ) := by decide
    let ξ₀ := riemannEntropyMinimizer hn uNode vVal aVal
    StrictMono uNode ∧ (∀ k, 0 ≤ aVal k) ∧ riemannDim hn aVal = 2 ∧
      (∀ (hd : riemannDim hn aVal = 2), ξ₀ = ![0, 0] ∘ Fin.cast hd) ∧
      IsMaximalCluster hn aVal ξ₀ 1 2 ∧
      riemannRightDiffDeriv hn uNode vVal aVal ξ₀ 2 = 0 ∧
      ∀ (h1 : 1 < riemannDim hn aVal),
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ₀ ⟨1, h1⟩ = 1 ∧
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ₀ ⟨1, h1⟩ ≠
          riemannRightDiffDeriv hn uNode vVal aVal ξ₀ 2 := by
  intro uNode vVal aVal hn ξ₀
  have hu_mono : StrictMono uNode := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [uNode] at hij ⊢
  have ha_nonneg : ∀ k, 0 ≤ aVal k := fun k ↦ by fin_cases k <;> simp [aVal]
  have hd : riemannDim hn aVal = 2 := by rw [riemannDim_of_nonpos hn]; simp [aVal]
  let ξ_z : Fin (riemannDim hn aVal) → ℝ := 0
  have hξz_cone : ξ_z ∈ riemannCone hn aVal := by
    rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff]
    refine ⟨fun _ _ _ ↦ le_rfl, fun i hi ha ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [aVal] at ha
  have hpart0 : ∀ (i : Fin (riemannDim hn aVal)),
      riemannEntropyPartialDeriv hn uNode vVal aVal ξ_z i =
        if i.val = 0 then -1 else 1 := fun i ↦ by
    rcases i with ⟨_ | _ | iv, hiv⟩
    · rw [riemannEntropyPartialDeriv_def]
      have h0 : ¬ 0 < aVal 0 := by simp [aVal]
      have h1 : ¬ 0 < aVal 1 := by simp [aVal]
      simp [ξ_z, uNode, vVal, h0, h1]
    · rw [riemannEntropyPartialDeriv_def]
      have h1 : ¬ 0 < aVal 1 := by simp [aVal]
      simp [ξ_z, uNode, vVal, h1]; norm_num
    · exfalso; omega
  have hmin_z : IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ_z := by
    refine isMinOn_riemannEntropy_of_fderiv_nonneg hu_mono vVal hξz_cone fun η hη ↦ ?_
    rw [fderiv_riemannEntropy_apply hn uNode vVal aVal
      (riemannCone_subset_riemannDiffOpenSet hn aVal hξz_cone) (η - ξ_z)]
    let e : Fin 2 ≃ Fin (riemannDim hn aVal) := finCongr hd.symm
    rw [← e.sum_comp, Fin.sum_univ_two]
    have hle : η (e 0) ≤ η (e 1) :=
      ((mem_riemannCone_iff hn aVal η).mp hη).monotone (Fin.mk_le_mk.mpr zero_le_one)
    rw [hpart0 (e 0), hpart0 (e 1)]
    simp only [e, finCongr_apply] at hle
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero, Pi.sub_apply, ξ_z, Pi.zero_apply, sub_zero]
    linarith
  have hξ_eq_z : ξ₀ = ξ_z :=
    (riemannEntropyMinimizer_eq_of_isMinOn hu_mono vVal ha_nonneg hξz_cone hmin_z).symm
  have hclust : IsMaximalCluster hn aVal ξ₀ 1 2 := by
    refine ⟨le_rfl, by decide, hd.ge, 0, fun i hi1 hi2 ↦ ?_, ?_, ?_⟩
    · interval_cases i <;> rw [hξ_eq_z]
      · simp [riemannBreak_succ hn aVal ξ_z (by omega : 0 < riemannDim hn aVal), ξ_z]
      · simp [riemannBreak_succ hn aVal ξ_z (by omega : 1 < riemannDim hn aVal), ξ_z]
    · simp
    · simp [show (2 + 1 : ℕ) = riemannDim hn aVal + 1 by omega, riemannBreak_succ_dim]
  have hR_eq : riemannRightDiffDeriv hn uNode vVal aVal ξ₀ 2 = 0 :=
    riemannRightDiffDeriv_of_nonpos uNode vVal ξ₀ (fun h ↦ absurd h (by decide))
  refine ⟨hu_mono, ha_nonneg, hd, fun hd' ↦ ?_, hclust, hR_eq, fun h1 ↦ ?_⟩
  · ext ⟨_ | _ | iv, hiv⟩
    · rw [hξ_eq_z]; simp [ξ_z]
    · rw [hξ_eq_z]; simp [ξ_z]
    · exfalso; omega
  · have h_val : riemannEntropyPartialDeriv hn uNode vVal aVal ξ₀ ⟨1, h1⟩ = 1 := by
      rw [hξ_eq_z, hpart0 ⟨1, h1⟩]; simp
    exact ⟨h_val, by rw [h_val, hR_eq]; exact one_ne_zero⟩

end ErratumCounterexample

end Papers.arxiv_2301_13292
