module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_10831.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Simplex Domains, Discrete Seminorms, Test Classes, and Metrics

Simplex geometry, Wright–Fisher lattice grids, trimmed domains, discrete finite-difference
seminorms, smooth and discrete test function classes, probability metrics, and the box-Lipschitz
class for the prelimit generator comparison approach (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`).

## Main declarations

- **Simplex domains and Wright–Fisher grids** (`\label{eq:ds4}`): `openSimplex`, `closedSimplex`,
  `wfSimplexGrid`, `wfTrimmedGrid`, `closedTrimmedSimplex`, and the boundary margin estimate
  `one_sub_sum_le_of_not_mem_closedTrimmedSimplex`.
- **Discrete seminorm** (`\label{eq:Bi}`): `wfDiffSeminorm`, `abs_multiFwdDiff_le_wfDiffSeminorm`,
  `wfDiffSeminorm_le_of_forall`.
- **Test function classes and metrics** (`\label{def:Mj}`, `\label{eq:ddef}`):
  `discreteSmoothClass`, `smoothTestClass`, `smoothDist`, `smoothMetric`, `boxLipschitzClass`,
  `smoothTestClass_subset_discreteSmoothClass`, and `mem_boxLipschitzClass_of_contDiff_one`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 1 ($\nabla^K$,
  $\bar{\nabla}^K$, $\mathrm{int}(\bar{\nabla}^K)$, `\label{def:Mj}`); Section 2.1
  (`\label{eq:Bi}`); Section 2.2 ($\mathcal{M}_{\mathrm{disc}, j}$, `\label{eq:ds4}`);
  Appendix A (`\label{eq:ddef}`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-! ### Simplices, Wright–Fisher lattice, trimmed grid, and seminorm Bᵢ(f) -/

/-- The open standard $d$-simplex
$\mathrm{int}(\bar{\nabla}^{d+1}) = \{\bm{x} \in \mathbb{R}^d : x_i > 0,\ \sum_i x_i < 1\}$. -/
def openSimplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem openSimplex_def (d : ℕ) :
    openSimplex d = {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by rfl

@[simp, grind =]
theorem mem_openSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ openSimplex d ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by rfl

theorem isOpen_openSimplex (d : ℕ) : IsOpen (openSimplex d) := by
  have heq : openSimplex d =
      (⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ioi 0) ∩
        ((fun x : Fin d → ℝ ↦ ∑ i, x i) ⁻¹' Set.Iio 1) := by ext x; simp [openSimplex]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)).inter
    (isOpen_Iio.preimage (by fun_prop))

theorem convex_openSimplex (d : ℕ) : Convex ℝ (openSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.1 i
    · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · calc ∑ i, (a • x + b • y) i
        = a * ∑ i, x i + b * ∑ i, y i := by simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hy.2
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha_pos)
              (mul_le_mul_of_nonneg_left hy.2.le hb)
      _ = 1 := by linarith

/-- The closed standard $d$-simplex
$\bar{\nabla}^{d+1} = \{\bm{x} \in \mathbb{R}^d : x_i \ge 0,\ \sum_i x_i \le 1\}$. -/
def closedSimplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem closedSimplex_def (d : ℕ) :
    closedSimplex d = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by rfl

@[simp, grind =]
theorem mem_closedSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ closedSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by rfl

theorem openSimplex_subset_closedSimplex (d : ℕ) : openSimplex d ⊆ closedSimplex d :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩

theorem isClosed_closedSimplex (d : ℕ) : IsClosed (closedSimplex d) := by
  have heq : closedSimplex d =
      (⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ici 0) ∩
        ((fun x : Fin d → ℝ ↦ ∑ i, x i) ⁻¹' Set.Iic 1) := by ext x; simp [closedSimplex]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
    (isClosed_Iic.preimage (by fun_prop))

theorem isCompact_closedSimplex (d : ℕ) : IsCompact (closedSimplex d) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_closedSimplex d)
    fun _ hx i _ ↦
      ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

theorem convex_closedSimplex (d : ℕ) : Convex ℝ (closedSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  calc ∑ i, (a • x + b • y) i
      = a * ∑ i, x i + b * ∑ i, y i := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

theorem zero_mem_closedSimplex (d : ℕ) : (0 : Fin d → ℝ) ∈ closedSimplex d :=
  ⟨fun _ ↦ le_rfl, by simp⟩

theorem vecL1Norm_eq_sum_of_mem_closedSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ closedSimplex d) : vecL1Norm x = ∑ i, x i := by
  rw [vecL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.1 i)

theorem vecL1Norm_le_one_of_mem_closedSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ closedSimplex d) : vecL1Norm x ≤ 1 := by
  rw [vecL1Norm_eq_sum_of_mem_closedSimplex hx]; exact hx.2

/-- The Wright–Fisher discrete simplex grid
$\nabla^K = \bar{\nabla}^K \cap \frac{1}{N} \mathbb{Z}^{K-1}$. -/
def wfSimplexGrid (K N : ℕ) : Set (Fin (K - 1) → ℝ) :=
  closedSimplex (K - 1) ∩ scaledGrid (K - 1) (1 / (N : ℝ))

theorem wfSimplexGrid_def (K N : ℕ) :
    wfSimplexGrid K N = closedSimplex (K - 1) ∩ scaledGrid (K - 1) (1 / (N : ℝ)) := by rfl

@[simp, grind =]
theorem mem_wfSimplexGrid_iff {K N : ℕ} {u : Fin (K - 1) → ℝ} :
    u ∈ wfSimplexGrid K N ↔
      u ∈ closedSimplex (K - 1) ∧ u ∈ scaledGrid (K - 1) (1 / (N : ℝ)) := by rfl

theorem zero_mem_wfSimplexGrid (K N : ℕ) : (0 : Fin (K - 1) → ℝ) ∈ wfSimplexGrid K N :=
  ⟨zero_mem_closedSimplex (K - 1), zero_mem_scaledGrid (K - 1) (1 / (N : ℝ))⟩

theorem finite_wfSimplexGrid {K N : ℕ} (hN : 0 < N) : (wfSimplexGrid K N).Finite := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ((Set.Finite.pi fun _ ↦ Set.finite_Icc 0 (N : ℤ)).image
    (gridPoint (1 / (N : ℝ)))).subset ?_
  rintro u ⟨hu_simp, hu_grid⟩
  obtain ⟨k, rfl⟩ := mem_scaledGrid_iff.mp hu_grid
  refine ⟨k, fun j _ ↦ ?_, rfl⟩
  have h0 : 0 ≤ (1 / (N : ℝ)) * (k j : ℝ) := by
    simpa [gridPoint_apply] using hu_simp.1 j
  have h1 : (1 / (N : ℝ)) * (k j : ℝ) ≤ 1 := by
    have hle := (Finset.single_le_sum (fun i _ ↦ hu_simp.1 i) (Finset.mem_univ j)).trans hu_simp.2
    simpa [gridPoint_apply] using hle
  have h0' : (0 : ℝ) ≤ (k j : ℝ) := nonneg_of_mul_nonneg_right h0 (one_div_pos.mpr hN_pos)
  have h1' : (k j : ℝ) ≤ (N : ℝ) := by rw [one_div, inv_mul_le_one₀ hN_pos] at h1; exact h1
  exact ⟨by exact_mod_cast h0', by exact_mod_cast h1'⟩

/-- The trimmed Wright–Fisher grid
$\nabla^K_N = \{ \bm{u} \in \nabla^K : \sum_{i=1}^{K-1} u_i \le 1 - 10 K / \sqrt{N} \}$
(`\label{eq:ds4}`). -/
def wfTrimmedGrid (K N : ℕ) : Set (Fin (K - 1) → ℝ) :=
  {u ∈ wfSimplexGrid K N | ∑ i, u i ≤ 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ)}

theorem wfTrimmedGrid_def (K N : ℕ) :
    wfTrimmedGrid K N =
      {u ∈ wfSimplexGrid K N | ∑ i, u i ≤ 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ)} := by rfl

@[simp, grind =]
theorem mem_wfTrimmedGrid_iff {K N : ℕ} {u : Fin (K - 1) → ℝ} :
    u ∈ wfTrimmedGrid K N ↔
      u ∈ wfSimplexGrid K N ∧ ∑ i, u i ≤ 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ) := by rfl

/-- The closed trimmed simplex $\bar{\nabla}^K_N = \mathrm{Conv}(\nabla^K_N)$. -/
def closedTrimmedSimplex (K N : ℕ) : Set (Fin (K - 1) → ℝ) := convexHull ℝ (wfTrimmedGrid K N)

theorem closedTrimmedSimplex_def (K N : ℕ) :
    closedTrimmedSimplex K N = convexHull ℝ (wfTrimmedGrid K N) := by rfl

theorem convex_closedTrimmedSimplex (K N : ℕ) : Convex ℝ (closedTrimmedSimplex K N) :=
  convex_convexHull ℝ _

/-- The convex hull $\bar{\nabla}^K_N$ lies inside the closed simplex $\bar{\nabla}^K$. -/
theorem closedTrimmedSimplex_subset_closedSimplex (K N : ℕ) :
    closedTrimmedSimplex K N ⊆ closedSimplex (K - 1) :=
  (convex_closedSimplex (K - 1)).convexHull_subset_iff.mpr fun _ hu ↦ hu.1.1

/-- Every point of $\bar{\nabla}^K_N$ has nonnegative coordinates summing to at most
$1 - 10 K / \sqrt{N}$. -/
theorem sum_le_of_mem_closedTrimmedSimplex {K N : ℕ} {x : Fin (K - 1) → ℝ}
    (hx : x ∈ closedTrimmedSimplex K N) :
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ) := by
  let S : Set (Fin (K - 1) → ℝ) :=
    {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ)}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    calc ∑ i, (a • u + b • v) i
        = a * ∑ i, u i + b * ∑ i, v i := by simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * (1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ)) +
          b * (1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ) := by rw [← add_mul, hab, one_mul]
  exact (hS_conv.convexHull_subset_iff.mpr fun u (hu : u ∈ wfTrimmedGrid K N) ↦
    ⟨hu.1.1.1, hu.2⟩) hx

/-- Boundary margin estimate: any point of $\bar{\nabla}^K$ outside the trimmed convex hull
$\bar{\nabla}^K_N$ has remaining $K$-th coordinate $1 - \sum_i x_i \le 10 K / \sqrt{N} + 1 / N$. -/
theorem one_sub_sum_le_of_not_mem_closedTrimmedSimplex {K N : ℕ} (hN : 0 < N)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedSimplex (K - 1))
    (hx_not : x ∉ closedTrimmedSimplex K N) :
    1 - ∑ i, x i ≤ 10 * (K : ℝ) / Real.sqrt (N : ℝ) + 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let B : ℝ := 1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ)
  let m : ℤ := ⌊(N : ℝ) * B⌋
  by_cases hm : m < 0
  · have hNB_neg : (N : ℝ) * B < 0 := by
      by_contra hge; push Not at hge; have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hge; omega
    have hB_neg : B < 0 := by nlinarith
    have hsum_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx.1 i
    have h1_lt : 1 < 10 * (K : ℝ) / Real.sqrt (N : ℝ) := by dsimp [B] at hB_neg; linarith
    have hinv_nonneg : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  · push Not at hm
    have hm_real : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hNB_nonneg : 0 ≤ (N : ℝ) * B := le_trans hm_real (Int.floor_le ((N : ℝ) * B))
    have hB_nonneg : 0 ≤ B := by nlinarith
    have h0_mem : (0 : Fin (K - 1) → ℝ) ∈ wfTrimmedGrid K N :=
      ⟨zero_mem_wfSimplexGrid K N, by simpa [B] using hB_nonneg⟩
    have hsum_gt : (m : ℝ) / (N : ℝ) < ∑ i, x i := by
      by_contra hsum_le; push Not at hsum_le
      rcases eq_or_lt_of_le hm with hm0 | hm_pos
      · have hx_sum0 : ∑ i, x i = 0 :=
          le_antisymm (by simpa [← hm0] using hsum_le) (Finset.sum_nonneg fun i _ ↦ hx.1 i)
        have hx0 : x = 0 := by
          ext i; exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx.1 j).mp hx_sum0 i
            (Finset.mem_univ i)
        exact hx_not (hx0 ▸ subset_convexHull ℝ _ h0_mem)
      · let r : ℝ := (m : ℝ) / (N : ℝ)
        have hr_pos : 0 < r := div_pos (Int.cast_pos.mpr hm_pos) hN_pos
        have hr_le_B : r ≤ B := (div_le_iff₀ hN_pos).mpr
          (by simpa [mul_comm] using Int.floor_le ((N : ℝ) * B))
        have hr_le_one : r ≤ 1 := hr_le_B.trans (by
          have : 0 ≤ 10 * (K : ℝ) / Real.sqrt (N : ℝ) := by positivity
          dsimp [B]; linarith)
        let v : Option (Fin (K - 1)) → Fin (K - 1) → ℝ
          | none => 0
          | some i => r • Pi.single i (1 : ℝ)
        have hv_mem : ∀ o : Option (Fin (K - 1)), v o ∈ wfTrimmedGrid K N := by
          intro o; cases o with
          | none => exact h0_mem
          | some i =>
            classical
            have hv_sum : ∑ j, v (some i) j = r := by simp [v, Pi.single_apply]
            refine ⟨⟨⟨fun j ↦ ?_, hv_sum.le.trans hr_le_one⟩,
              mem_scaledGrid_iff.mpr ⟨Pi.single i m, ?_⟩⟩, hv_sum.le.trans hr_le_B⟩
            · simp only [v, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> positivity
            · ext j; simp only [gridPoint_apply, v, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              split_ifs <;> simp [r, div_eq_inv_mul]
        let w : Option (Fin (K - 1)) → ℝ
          | none => 1 - (∑ i, x i) / r
          | some i => x i / r
        have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin (K - 1)))), 0 ≤ w o := by
          intro o _; cases o with
          | none => simp only [w, sub_nonneg]; exact (div_le_one hr_pos).mpr hsum_le
          | some i => exact div_nonneg (hx.1 i) hr_pos.le
        have hw_sum : ∑ o : Option (Fin (K - 1)), w o = 1 := by
          rw [Fintype.sum_option]; simp only [w, ← Finset.sum_div]; ring
        have hx_comb : ∑ o : Option (Fin (K - 1)), w o • v o = x := by
          classical
          rw [Fintype.sum_option]; simp only [v, w, smul_zero, zero_add]; ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one]; field_simp [hr_pos.ne']
          · intro i _ hij; simp [hij.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact hx_not (by
          rw [closedTrimmedSimplex_def, ← hx_comb]
          exact (convex_convexHull ℝ (wfTrimmedGrid K N)).sum_mem hw_nonneg hw_sum
            fun o _ ↦ subset_convexHull ℝ _ (hv_mem o))
    have hfloor : (N : ℝ) * B < (m : ℝ) + 1 := Int.lt_floor_add_one ((N : ℝ) * B)
    have hB_lt : B < (m : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      rw [← add_div, lt_div_iff₀ hN_pos]; linarith
    dsimp [B] at hB_lt; linarith

/-- The discrete finite-difference seminorm
$B_i(f) = \sup \{ |\Delta^{\bm{a}} f(\bm{u})| : |\bm{a}|_1 = i,\ \bm{u} \in \nabla^K,\
\bm{u} + \delta\bm{a} \in \nabla^K \}$ (`\label{eq:Bi}`). -/
def wfDiffSeminorm (K N i : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ) : ℝ :=
  sSup ({0} ∪ {|multiFwdDiff (1 / (N : ℝ)) a f u| |
    (a : Fin (K - 1) → ℕ) (u : Fin (K - 1) → ℝ)
    (_ : multiIdxOrder a = i) (_ : u ∈ wfSimplexGrid K N)
    (_ : (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N)})

theorem wfDiffSeminorm_def (K N i : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ) :
    wfDiffSeminorm K N i f =
      sSup ({0} ∪ {|multiFwdDiff (1 / (N : ℝ)) a f u| |
        (a : Fin (K - 1) → ℕ) (u : Fin (K - 1) → ℝ)
        (_ : multiIdxOrder a = i) (_ : u ∈ wfSimplexGrid K N)
        (_ : (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N)}) := by rfl

theorem wfDiffSeminorm_nonneg (K N i : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ) :
    0 ≤ wfDiffSeminorm K N i f := by
  refine Real.sSup_nonneg ?_
  rintro x (rfl | ⟨a, u, _, _, _, rfl⟩) <;> [exact le_rfl; exact abs_nonneg _]

/-- Every valid simplex-grid forward difference of order $i$ is bounded by $B_i(f)$. -/
theorem abs_multiFwdDiff_le_wfDiffSeminorm {K N i : ℕ} (hN : 0 < N)
    {f : (Fin (K - 1) → ℝ) → ℝ} {a : Fin (K - 1) → ℕ} {u : Fin (K - 1) → ℝ}
    (ha : multiIdxOrder a = i) (hu : u ∈ wfSimplexGrid K N)
    (hua : (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N) :
    |multiFwdDiff (1 / (N : ℝ)) a f u| ≤ wfDiffSeminorm K N i f := by
  let A : Set (Fin (K - 1) → ℕ) := Set.pi Set.univ fun _ ↦ Set.Iic i
  have hT_fin : (A ×ˢ wfSimplexGrid K N).Finite :=
    (Set.Finite.pi fun _ ↦ Set.finite_Iic i).prod (finite_wfSimplexGrid hN)
  have hsub : {0} ∪ {|multiFwdDiff (1 / (N : ℝ)) a f u| |
      (a : Fin (K - 1) → ℕ) (u : Fin (K - 1) → ℝ)
      (_ : multiIdxOrder a = i) (_ : u ∈ wfSimplexGrid K N)
      (_ : (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N)} ⊆
      insert 0 ((fun p : (Fin (K - 1) → ℕ) × (Fin (K - 1) → ℝ) ↦
        |multiFwdDiff (1 / (N : ℝ)) p.1 f p.2|) '' (A ×ˢ wfSimplexGrid K N)) := by
    rintro x (rfl | ⟨a', u', ha', hu', hua', rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(a', u'), ⟨fun j _ ↦ (apply_le_multiIdxOrder a' j).trans_eq ha', hu'⟩, rfl⟩
  exact le_csSup (((hT_fin.image _).insert 0).bddAbove.mono hsub)
    (Or.inr ⟨a, u, ha, hu, hua, rfl⟩)

/-- Upper bound criterion for the discrete finite-difference seminorm $B_i(f)$. -/
theorem wfDiffSeminorm_le_of_forall {K N i : ℕ} {f : (Fin (K - 1) → ℝ) → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ (a : Fin (K - 1) → ℕ) (u : Fin (K - 1) → ℝ),
      multiIdxOrder a = i → u ∈ wfSimplexGrid K N →
      (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N →
      |multiFwdDiff (1 / (N : ℝ)) a f u| ≤ M) :
    wfDiffSeminorm K N i f ≤ M := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨a, u, ha, hu, hua, rfl⟩)
  · exact hM
  · exact hbound a u ha hu hua

/-! ### Test function classes and metrics -/

/-- The discrete smooth test function class $\mathcal{M}_{\mathrm{disc}, j}(c)$ of functions
whose forward differences of order $1 \le |\bm{a}|_1 \le j$ on $\delta \mathbb{Z}^d$ are bounded
by $c \delta^{|\bm{a}|_1}$. -/
def discreteSmoothClass (d : ℕ) (δ : ℝ) (j : ℕ) (c : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {h | ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ j → ∀ k : Fin d → ℤ,
    |multiFwdDiff δ a h (gridPoint δ k)| ≤ c * δ ^ multiIdxOrder a}

theorem discreteSmoothClass_def (d : ℕ) (δ : ℝ) (j : ℕ) (c : ℝ) :
    discreteSmoothClass d δ j c =
      {h | ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ j → ∀ k : Fin d → ℤ,
        |multiFwdDiff δ a h (gridPoint δ k)| ≤ c * δ ^ multiIdxOrder a} := by rfl

@[simp, grind =]
theorem mem_discreteSmoothClass_iff {d : ℕ} {δ : ℝ} {j : ℕ} {c : ℝ} {h : (Fin d → ℝ) → ℝ} :
    h ∈ discreteSmoothClass d δ j c ↔
      ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ j → ∀ k : Fin d → ℤ,
        |multiFwdDiff δ a h (gridPoint δ k)| ≤ c * δ ^ multiIdxOrder a := by rfl

theorem zero_mem_discreteSmoothClass {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) {c : ℝ}
    (hc : 0 ≤ c) : (0 : (Fin d → ℝ) → ℝ) ∈ discreteSmoothClass d δ j c := by
  intro a _ _ k
  change |multiFwdDiff δ a (fun _ ↦ (0 : ℝ)) (gridPoint δ k)| ≤ c * δ ^ multiIdxOrder a
  rw [multiFwdDiff_zero_fun, abs_zero]
  exact mul_nonneg hc (pow_nonneg hδ _)

theorem sub_const_mem_discreteSmoothClass {d : ℕ} {δ : ℝ} {j : ℕ} {c : ℝ}
    {h : (Fin d → ℝ) → ℝ} (hh : h ∈ discreteSmoothClass d δ j c) (b : ℝ) :
    (fun x ↦ h x - b) ∈ discreteSmoothClass d δ j c := by
  intro a ha1 haj k
  rw [multiFwdDiff_fun_sub, multiFwdDiff_const_of_pos δ ha1 b, sub_zero]
  exact hh a ha1 haj k

private lemma abs_gridPoint_add_nat_smul_sub_le {d : ℕ} {δ : ℝ} {j : ℕ} {c : ℝ}
    (hj : 1 ≤ j) {h : (Fin d → ℝ) → ℝ} (hh : h ∈ discreteSmoothClass d δ j c)
    (k₀ : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    |h (gridPoint δ (k₀ + (n : ℤ) • Pi.single i 1)) - h (gridPoint δ k₀)| ≤
      c * δ * (n : ℝ) ∧
    |h (gridPoint δ (k₀ - (n : ℤ) • Pi.single i 1)) - h (gridPoint δ k₀)| ≤
      c * δ * (n : ℝ) := by
  have hstep : ∀ k : Fin d → ℤ,
      |h (gridPoint δ (k + Pi.single i 1)) - h (gridPoint δ k)| ≤ c * δ := by
    intro k
    have h1 := hh (Pi.single i 1) (by simp) (by simpa using hj) k
    rw [multiIdxOrder_single, pow_one, multiFwdDiff_single, Function.iterate_one,
      stepFwdDiff_def] at h1
    have hpt : gridPoint δ k + δ • Pi.single i 1 = gridPoint δ (k + Pi.single i 1) := by
      classical
      ext l; by_cases hli : l = i
      · subst hli; simp [gridPoint_apply, mul_add]
      · simp [gridPoint_apply, hli]
    rwa [hpt] at h1
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · have hadd : (k₀ + ((n + 1 : ℕ) : ℤ) • Pi.single i 1) =
          (k₀ + (n : ℤ) • Pi.single i 1) + Pi.single i 1 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hadd]
      calc |h (gridPoint δ ((k₀ + (n : ℤ) • Pi.single i 1) + Pi.single i 1)) -
              h (gridPoint δ k₀)|
          ≤ |h (gridPoint δ ((k₀ + (n : ℤ) • Pi.single i 1) + Pi.single i 1)) -
              h (gridPoint δ (k₀ + (n : ℤ) • Pi.single i 1))| +
            |h (gridPoint δ (k₀ + (n : ℤ) • Pi.single i 1)) - h (gridPoint δ k₀)| :=
            abs_sub_le _ _ _
        _ ≤ c * δ + c * δ * (n : ℝ) := add_le_add (hstep _) ih.1
        _ = c * δ * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    · have hsub : k₀ - (n : ℤ) • Pi.single i 1 =
          (k₀ - ((n + 1 : ℕ) : ℤ) • Pi.single i 1) + Pi.single i 1 := by
        push_cast; rw [add_smul, one_smul]; abel
      have hback : |h (gridPoint δ (k₀ - ((n + 1 : ℕ) : ℤ) • Pi.single i 1)) -
          h (gridPoint δ (k₀ - (n : ℤ) • Pi.single i 1))| ≤ c * δ := by
        rw [abs_sub_comm, hsub]; exact hstep _
      calc |h (gridPoint δ (k₀ - ((n + 1 : ℕ) : ℤ) • Pi.single i 1)) - h (gridPoint δ k₀)|
          ≤ |h (gridPoint δ (k₀ - ((n + 1 : ℕ) : ℤ) • Pi.single i 1)) -
              h (gridPoint δ (k₀ - (n : ℤ) • Pi.single i 1))| +
            |h (gridPoint δ (k₀ - (n : ℤ) • Pi.single i 1)) - h (gridPoint δ k₀)| :=
            abs_sub_le _ _ _
        _ ≤ c * δ + c * δ * (n : ℝ) := add_le_add hback ih.2
        _ = c * δ * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Linear growth bound $|h(\delta \bm{k}) - h(0)| \le c \|\delta \bm{k}\|_1$ for
$h \in \mathcal{M}_{\mathrm{disc}, j}(c)$ with $j \ge 1$. -/
theorem abs_sub_zero_le_of_mem_discreteSmoothClass {d : ℕ} {δ : ℝ} {j : ℕ} {c : ℝ}
    (hδ : 0 < δ) (hj : 1 ≤ j) {h : (Fin d → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass d δ j c) (k : Fin d → ℤ) :
    |h (gridPoint δ k) - h 0| ≤ c * vecL1Norm (gridPoint δ k) := by
  let hybrid : ℕ → Fin d → ℤ := fun m l ↦ if l.1 < m then k l else 0
  have h0 : hybrid 0 = 0 := by ext l; simp [hybrid]
  have hd : hybrid d = k := by ext l; simp [hybrid, l.2]
  have htel := abs_hybrid_telescope (fun l ↦ h (gridPoint δ l)) hybrid
    (fun i ↦ c * |(gridPoint δ k) i|) fun m hm ↦ by
    let i : Fin d := ⟨m, hm⟩
    have hhyb : hybrid (m + 1) = hybrid m + (k i) • Pi.single i 1 := by
      classical
      ext l; by_cases hli : l = i
      · subst hli; simp [hybrid, i]
      · have hl_ne : l.1 ≠ m := fun h' ↦ hli (Fin.ext h')
        have hlt : l.1 < m + 1 ↔ l.1 < m := Nat.lt_succ_iff_lt_or_eq.trans (by simp [hl_ne])
        simp [hybrid, hli, hlt]
    rw [hhyb]
    have hbound : |h (gridPoint δ (hybrid m + (k i) • Pi.single i 1)) -
        h (gridPoint δ (hybrid m))| ≤ c * δ * |(k i : ℝ)| := by
      rcases Int.eq_nat_or_neg (k i) with ⟨n, hn | hn⟩
      · have hnat : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
        rw [hn, Int.cast_natCast, hnat]
        exact (abs_gridPoint_add_nat_smul_sub_le hj hh (hybrid m) i n).1
      · have hnat : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
        rw [hn, neg_smul, ← sub_eq_add_neg, Int.cast_neg, abs_neg, Int.cast_natCast, hnat]
        exact (abs_gridPoint_add_nat_smul_sub_le hj hh (hybrid m) i n).2
    refine hbound.trans_eq ?_
    rw [show (⟨m, hm⟩ : Fin d) = i from rfl, gridPoint_apply, abs_mul, abs_of_pos hδ, mul_assoc]
  rw [hd, h0, gridPoint_zero] at htel
  exact htel.trans_eq (by rw [← Finset.mul_sum, vecL1Norm_def])

/-- The smooth test function class $\mathcal{M}_j$ (`\label{def:Mj}`): $C^j$ functions on
$\mathbb{R}^d$ with all partial derivatives of order $1 \le |\bm{a}|_1 \le j$ bounded in absolute
value by $1$. -/
def smoothTestClass (d j : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {h | ContDiff ℝ j h ∧
    ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ j → ∀ x,
      |multiPartDeriv a h x| ≤ 1}

theorem smoothTestClass_def (d j : ℕ) :
    smoothTestClass d j =
      {h | ContDiff ℝ j h ∧
        ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ j → ∀ x,
          |multiPartDeriv a h x| ≤ 1} := by rfl

@[simp, grind =]
theorem mem_smoothTestClass_iff {d j : ℕ} {h : (Fin d → ℝ) → ℝ} :
    h ∈ smoothTestClass d j ↔
      ContDiff ℝ j h ∧
        ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ j → ∀ x,
          |multiPartDeriv a h x| ≤ 1 := by rfl

theorem zero_mem_smoothTestClass (d j : ℕ) : (0 : (Fin d → ℝ) → ℝ) ∈ smoothTestClass d j := by
  refine ⟨contDiff_zero_fun, fun a _ _ x ↦ ?_⟩
  change |multiPartDeriv a (fun _ ↦ (0 : ℝ)) x| ≤ 1; simp

theorem sub_const_mem_smoothTestClass {d j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : h ∈ smoothTestClass d j) (c : ℝ) : (fun x ↦ h x - c) ∈ smoothTestClass d j := by
  refine ⟨hh.1.sub contDiff_const, fun a ha1 haj x ↦ ?_⟩
  rw [multiPartDeriv_sub_const ha1]; exact hh.2 a ha1 haj x

/-- Functions in $\mathcal{M}_j$ ($j \ge 1$) are $1$-Lipschitz in the $\ell_1$-norm. -/
theorem abs_sub_le_vecL1Norm_of_mem_smoothTestClass {d j : ℕ} (hj : 1 ≤ j)
    {h : (Fin d → ℝ) → ℝ} (hh : h ∈ smoothTestClass d j) (x y : Fin d → ℝ) :
    |h x - h y| ≤ vecL1Norm (x - y) := by
  have hj_ne : ((j : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  have h1 := abs_sub_le_of_partDeriv_le (hh.1.differentiable hj_ne) x y fun i z _ _ ↦ by
    have hp := hh.2 (Pi.single i 1) (by simp) (by simpa using hj) z
    rwa [multiPartDeriv_single, Function.iterate_one] at hp
  simpa using h1

private lemma abs_multiFwdDiff_le_of_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (n : ℕ) (a : Fin d → ℕ), multiIdxOrder a = n →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (multiIdxOrder a) f →
      ∀ {M : ℝ}, 0 ≤ M → (∀ z, |multiPartDeriv a f z| ≤ M) →
      ∀ x, |multiFwdDiff δ a f x| ≤ M * δ ^ multiIdxOrder a
  | 0, a, ha, f, _, M, _, hbound, x => by
    obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha
    simpa using hbound x
  | n + 1, a, ha, f, hf, M, hM, hbound, x => by
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    let g : (Fin d → ℝ) → ℝ := stepFwdDiff δ i f
    have hfa' : ContDiff ℝ (multiIdxOrder a') f :=
      hf.of_le (by exact_mod_cast (by rw [ha, ha'_ord]; exact Nat.le_succ n))
    have hshift_cd : ContDiff ℝ (multiIdxOrder a') (fun y ↦ f (y + δ • Pi.single i 1)) :=
      hfa'.comp (contDiff_id.add contDiff_const)
    have hg_fun : g = fun y ↦ f (y + δ • Pi.single i 1) - f y :=
      funext fun y ↦ stepFwdDiff_def δ i f y
    have hg_cd : ContDiff ℝ (multiIdxOrder a') g := hg_fun ▸ hshift_cd.sub hfa'
    have hg_bound : ∀ z, |multiPartDeriv a' g z| ≤ M * δ := by
      intro z
      have hge : multiPartDeriv a' g z =
          multiPartDeriv a' f (z + δ • Pi.single i 1) - multiPartDeriv a' f z := by
        rw [hg_fun, multiPartDeriv_fun_sub hshift_cd hfa', multiPartDeriv_comp_add_const]
      rw [hge]
      have hF_diff : Differentiable ℝ (multiPartDeriv a' f) :=
        (contDiff_multiPartDeriv_of_le
          (by rw [ha, ha'_ord]; exact_mod_cast (by omega : 1 + n ≤ n + 1)) hf).differentiable
          one_ne_zero
      have hupd : z + δ • Pi.single i 1 = Function.update z i (z i + δ) := by
        classical
        ext l; by_cases hli : l = i
        · subst hli; simp
        · simp [hli]
      have hz_eq : z = Function.update z i (z i) := (Function.update_eq_self i z).symm
      rw [hupd]; nth_rw 2 [hz_eq]
      have hpart : partDeriv i (multiPartDeriv a' f) = multiPartDeriv a f := by
        rw [ha_eq]
        exact partDeriv_multiPartDeriv_of_contDiff
          (by rw [ha'_ord, ← Nat.cast_one, ← Nat.cast_add, ← ha]; exact hf)
      simpa [abs_of_nonneg hδ] using abs_update_sub_le hF_diff z i (Set.Icc (z i) (z i + δ))
        (convex_Icc _ _) (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        fun t _ ↦ by rw [hpart]; exact hbound (Function.update z i t)
    have ih_res := abs_multiFwdDiff_le_of_contDiff hδ n a' ha'_ord hg_cd
      (mul_nonneg hM hδ) hg_bound x
    have hg_eq : multiFwdDiff δ (Pi.single i 1) f = g := funext fun y ↦ by
      rw [multiFwdDiff_single, Function.iterate_one]
    conv_lhs => rw [ha_eq, multiFwdDiff_add, hg_eq]
    refine ih_res.trans_eq ?_
    rw [ha, ha'_ord, pow_succ]; ring

/-- Every function in $\mathcal{M}_j$ belongs to the discrete smooth class
$\mathcal{M}_{\mathrm{disc}, j}(1)$ on $\delta \mathbb{Z}^d$ for $\delta > 0$. -/
theorem smoothTestClass_subset_discreteSmoothClass {d j : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    smoothTestClass d j ⊆ discreteSmoothClass d δ j 1 := by
  intro h hh a ha1 haj k
  have hcd : ContDiff ℝ (multiIdxOrder a) h := hh.1.of_le (by exact_mod_cast haj)
  simpa [mul_comm] using abs_multiFwdDiff_le_of_contDiff hδ.le (multiIdxOrder a) a rfl hcd
    zero_le_one (hh.2 a ha1 haj) (gridPoint δ k)

/-- The smooth test-function distance $d_{\mathcal{M}_j}(\bm{V}, \bm{V}')$ between two
random vectors on $(\Omega, \mathbb{P})$. -/
def smoothDist {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (j : ℕ)
    (V V' : Ω → Fin d → ℝ) (ℙ : Measure Ω) : ℝ :=
  sSup {|∫ ω, h (V ω) ∂ℙ - ∫ ω, h (V' ω) ∂ℙ| | h ∈ smoothTestClass d j}
theorem smoothDist_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (j : ℕ)
    (V V' : Ω → Fin d → ℝ) (ℙ : Measure Ω) :
    smoothDist j V V' ℙ =
      sSup {|∫ ω, h (V ω) ∂ℙ - ∫ ω, h (V' ω) ∂ℙ| | h ∈ smoothTestClass d j} := by rfl

/-- The smooth test-function metric $d_{\mathcal{M}_j}(\mu, \nu)$ between two measures on
$\mathbb{R}^d$. -/
def smoothMetric {d : ℕ} (j : ℕ) (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  sSup {|∫ x, h x ∂μ - ∫ x, h x ∂ν| | h ∈ smoothTestClass d j}
theorem smoothMetric_def {d : ℕ} (j : ℕ) (μ ν : Measure (Fin d → ℝ)) :
    smoothMetric j μ ν = sSup {|∫ x, h x ∂μ - ∫ x, h x ∂ν| | h ∈ smoothTestClass d j} := by rfl

theorem smoothDist_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (j : ℕ)
    (V V' : Ω → Fin d → ℝ) (ℙ : Measure Ω) : 0 ≤ smoothDist j V V' ℙ := by
  refine Real.sSup_nonneg ?_; rintro x ⟨h, _, rfl⟩; exact abs_nonneg _
theorem smoothMetric_nonneg {d : ℕ} (j : ℕ) (μ ν : Measure (Fin d → ℝ)) :
    0 ≤ smoothMetric j μ ν := by
  refine Real.sSup_nonneg ?_; rintro x ⟨h, _, rfl⟩; exact abs_nonneg _

/-- Distributional form of `smoothDist` in terms of pushforward laws. -/
theorem smoothDist_eq_smoothMetric_map {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (j : ℕ)
    {V V' : Ω → Fin d → ℝ} {ℙ : Measure Ω} (hV : AEMeasurable V ℙ) (hV' : AEMeasurable V' ℙ) :
    smoothDist j V V' ℙ = smoothMetric j (ℙ.map V) (ℙ.map V') := by
  rw [smoothDist_def, smoothMetric_def]
  congr 1; ext r
  constructor <;> rintro ⟨h, hh, rfl⟩ <;> refine ⟨h, hh, ?_⟩ <;>
    rw [integral_map hV hh.1.continuous.aestronglyMeasurable,
      integral_map hV' hh.1.continuous.aestronglyMeasurable]

/-- Pointwise bound criterion for `smoothDist`. -/
theorem smoothDist_le_of_forall {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {j : ℕ}
    {V V' : Ω → Fin d → ℝ} {ℙ : Measure Ω} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ h ∈ smoothTestClass d j, |∫ ω, h (V ω) ∂ℙ - ∫ ω, h (V' ω) ∂ℙ| ≤ B) :
    smoothDist j V V' ℙ ≤ B :=
  Real.sSup_le (by rintro x ⟨h, hh, rfl⟩; exact hbound h hh) hB

/-- Pointwise bound criterion for `smoothMetric`. -/
theorem smoothMetric_le_of_forall {d : ℕ} {j : ℕ} {μ ν : Measure (Fin d → ℝ)} {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ h ∈ smoothTestClass d j, |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ B) :
    smoothMetric j μ ν ≤ B :=
  Real.sSup_le (by rintro x ⟨h, hh, rfl⟩; exact hbound h hh) hB

/-- The box-Lipschitz class $\mathcal{D}^d$ (`\label{eq:ddef}`) of functions whose increment
$|f(\bm{x}) - f(\bm{y})|$ is bounded by $\|\bm{x} - \bm{y}\|_1$ times the supremum of first
partial derivatives on the coordinate box $[\bm{x} \wedge \bm{y}, \bm{x} \vee \bm{y}]$. -/
def boxLipschitzClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | (∀ x y : Fin d → ℝ, BddAbove ({0} ∪ {|partDeriv i f z| |
        (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})) ∧
    ∀ x y : Fin d → ℝ, |f x - f y| ≤ vecL1Norm (x - y) *
      sSup ({0} ∪ {|partDeriv i f z| |
        (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})}
theorem boxLipschitzClass_def (d : ℕ) :
    boxLipschitzClass d =
      {f | (∀ x y : Fin d → ℝ, BddAbove ({0} ∪ {|partDeriv i f z| |
            (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})) ∧
        ∀ x y : Fin d → ℝ, |f x - f y| ≤ vecL1Norm (x - y) *
          sSup ({0} ∪ {|partDeriv i f z| |
            (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})} := by rfl
@[simp, grind =] theorem mem_boxLipschitzClass_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ boxLipschitzClass d ↔
      (∀ x y : Fin d → ℝ, BddAbove ({0} ∪ {|partDeriv i f z| |
        (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})) ∧
      ∀ x y : Fin d → ℝ, |f x - f y| ≤ vecL1Norm (x - y) *
        sSup ({0} ∪ {|partDeriv i f z| |
          (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)}) := by rfl

/-- Every $C^1$ function belongs to the box-Lipschitz class $\mathcal{D}^d$. -/
theorem mem_boxLipschitzClass_of_contDiff_one {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) : f ∈ boxLipschitzClass d := by
  have hbdd : ∀ x y : Fin d → ℝ, BddAbove ({0} ∪ {|partDeriv i f z| |
      (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)}) := by
    intro x y
    let K : Set (Fin d → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc ((x ⊓ y) j) ((x ⊔ y) j)
    have hK_compact : IsCompact K := isCompact_univ_pi fun j ↦ isCompact_Icc
    have hcont : ∀ i : Fin d, Continuous (fun z ↦ |partDeriv i f z|) := fun i ↦
      (contDiff_partDeriv (n := 0) hf).continuous.abs
    have hU_bdd : BddAbove (⋃ i : Fin d, (fun z ↦ |partDeriv i f z|) '' K) :=
      (isCompact_iUnion fun i ↦ hK_compact.image (hcont i)).bddAbove
    refine (hU_bdd.insert 0).mono ?_
    rintro r (rfl | ⟨i, z, ⟨hz1, hz2⟩, rfl⟩)
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 (Set.mem_iUnion.mpr ⟨i, z, fun j _ ↦ ⟨hz1 j, hz2 j⟩, rfl⟩)
  refine ⟨hbdd, fun x y ↦ ?_⟩
  let S : Set ℝ := {0} ∪ {|partDeriv i f z| |
    (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)}
  have hbound : ∀ (i : Fin d) (z : Fin d → ℝ), x ⊓ y ≤ z → z ≤ x ⊔ y →
      |partDeriv i f z| ≤ sSup S := fun i z hzx hzy ↦
    le_csSup (hbdd x y) (Or.inr ⟨i, z, ⟨hzx, hzy⟩, rfl⟩)
  exact (abs_sub_le_of_partDeriv_le (hf.differentiable one_ne_zero) x y hbound).trans_eq
    (mul_comm _ _)

end Papers.arxiv_2312_10831
