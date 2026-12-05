module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2308_06297.Defs
public import Papers.arxiv_2308_06297.SpecialFunctions

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.RatLemmas
import Papers.arxiv_2308_06297.Preliminaries

/-!
# Cantor–Dirichlet Constructions and Definition 2.12 Errata Counterexamples

This module formalizes the Cantor–Dirichlet constructions $f_C$ and $g_C$ of Definition 2.12,
Remark 2.13, and Table 3 (Rows 7 and 10) of `arXiv:2308.06297v1`:

1. **Raw Cantor–Dirichlet functions and erratum counterexamples at $1/4 \in C$**:
   `rawCantorTentDirichletFun` and `rawCantorCosDirichletFun` sum over the closed stage-$n$ Cantor
   intervals $[a_{n,k}, b_{n,k}]$. Because $1/4 \in C \cap \mathbb{Q}$ is interior to a stage-$n$
   interval at every $n \ge 1$, both raw functions are strictly positive at $1/4$ and hence
   discontinuous at $1/4$ (`not_continuousAt_rawCantorTentDirichletFun_quarter`,
   `not_continuousAt_rawCantorCosDirichletFun_quarter`).
2. **Linear-prefactor erratum counterexample at $0 \in C_{\mathrm{per}}$**:
   `linearCantorCosDirichletFun` uses $(b - a)^1$ instead of $(b - a)^2$ on the connected
   components of $C_{\mathrm{per}}^c$ and has rational difference quotients $4/3$ at $0$, hence is
   not differentiable at $0$ (`not_differentiableAt_linearCantorCosDirichletFun_zero`).
3. **Repaired periodic-complement Cantor–Dirichlet functions**:
   `cantorTentDirichletFun` and `cantorCosDirichletFun` satisfy
   $C_{f_C} = C_{\mathrm{per}}, D_{f_C} = \emptyset$ and $C_{g_C} = D_{g_C} = C_{\mathrm{per}}$.

## Main declarations

* `Papers.arxiv_2308_06297.rawCantorTentDirichletFun`,
  `Papers.arxiv_2308_06297.rawCantorCosDirichletFun`,
  `Papers.arxiv_2308_06297.linearCantorCosDirichletFun`: unamended Definition 2.12 formulas and
  counterexamples.
* `Papers.arxiv_2308_06297.periodicSet`, `Papers.arxiv_2308_06297.periodicCantorSet`,
  `Papers.arxiv_2308_06297.cantorTentDirichletFun`,
  `Papers.arxiv_2308_06297.cantorCosDirichletFun`: repaired periodic-complement functions
  realizing Table 3, Rows 7 and 10.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{minorfunctions}`, Remark 2.13, Table 3 Rows 7 & 10.

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 2) for full mathematical documentation of
the closed-interval overlap at $1/4 \in C$ and the linear $(b - a)$ prefactor at
$0 \in C_{\mathrm{per}}$.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2308_06297

/-! ### Raw Cantor–Dirichlet Functions and Discontinuity at $1/4 \in C$ (Definition 2.12) -/

/-- The raw Cantor–Dirichlet tent function $f_C(x) = (\sum_{n=1}^{\infty} \sum_{k=1}^{2^n}
T^{(1)}_{a_{n,k}, b_{n,k}}(x)) D(x)$ from Definition 2.12. -/
noncomputable def rawCantorTentDirichletFun (x : ℝ) : ℝ :=
  (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ (n + 1)),
    triangularFun (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k) x) *
    dirichletFun x

/-- The raw Cantor–Dirichlet cosine function $g_C(x) = (\sum_{n=1}^{\infty} \sum_{k=1}^{2^n}
T^{(2)}_{a_{n,k}, b_{n,k}}(x)) D(x)$ from Definition 2.12. -/
noncomputable def rawCantorCosDirichletFun (x : ℝ) : ℝ :=
  (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ (n + 1)),
    transformedCosFun (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k) x) *
    dirichletFun x

private lemma tsum_cantorInterval_eq_zero_of_notMem_Icc {f : ℝ → ℝ → ℝ → ℝ}
    (hf_zero : ∀ a b x, x ∉ Set.Icc a b → f a b x = 0) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ (n + 1)),
      f (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k) x) = 0 := by
  have hterm : ∀ n : ℕ, (∑ k ∈ Finset.range (2 ^ (n + 1)),
      f (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k) x) = 0 :=
    fun n ↦ Finset.sum_eq_zero fun k hk ↦ hf_zero _ _ _ fun hmem ↦
      have ⟨h0, h1⟩ := cantorInterval_mem_Icc (n + 1) (Finset.mem_range.mp hk)
      hx ⟨h0.trans hmem.1, hmem.2.trans h1⟩
  simp only [hterm, tsum_zero]

/-- `rawCantorTentDirichletFun` vanishes outside `[0, 1]`. -/
theorem rawCantorTentDirichletFun_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    rawCantorTentDirichletFun x = 0 := by
  rw [rawCantorTentDirichletFun,
    tsum_cantorInterval_eq_zero_of_notMem_Icc (fun _ _ _ h ↦ triangularFun_eq_zero_of_notMem h) hx,
    zero_mul]

/-- `rawCantorCosDirichletFun` vanishes outside `[0, 1]`. -/
theorem rawCantorCosDirichletFun_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    rawCantorCosDirichletFun x = 0 := by
  rw [rawCantorCosDirichletFun, tsum_cantorInterval_eq_zero_of_notMem_Icc
    (fun _ _ _ h ↦ transformedCosFun_eq_zero_of_notMem h) hx, zero_mul]

private lemma quarter_mem_interior_cantorInterval_one :
    ∃ k < 2 ^ 1, cantorIntervalLeft 1 k < (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) < cantorIntervalRight 1 k := by
  have hmem : (1 / 4 : ℝ) ∈ preCantorSet 1 := quarter_mem_preCantorSet 1
  rw [preCantorSet_eq_iUnion_Icc, Set.mem_iUnion] at hmem
  obtain ⟨⟨k, hk⟩, hle1, hle2⟩ := hmem
  have hlen : cantorIntervalRight 1 k - cantorIntervalLeft 1 k = 1 / 3 := by
    simpa using cantorIntervalRight_sub_left 1 hk
  have hsub1 : ∀ z ∈ preCantorSet 1, z ∈ Set.Icc (0 : ℝ) (1 / 3) ∪ Set.Icc (2 / 3) 1 := by
    intro z hz; simp only [preCantorSet_succ, preCantorSet_zero, Set.mem_union, Set.mem_image,
      Set.mem_Icc] at hz
    rcases hz with ⟨y, ⟨hy0, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hleft_mem : cantorIntervalLeft 1 k ∈ preCantorSet 1 := by
    rw [preCantorSet_eq_iUnion_Icc]
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Set.left_mem_Icc.mpr (by linarith)⟩
  have hright_mem : cantorIntervalRight 1 k ∈ preCantorSet 1 := by
    rw [preCantorSet_eq_iUnion_Icc]
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Set.right_mem_Icc.mpr (by linarith)⟩
  refine ⟨k, hk, lt_of_le_of_ne hle1 ?_, lt_of_le_of_ne hle2 ?_⟩
  · intro heq; rcases hsub1 _ hright_mem with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  · intro heq; rcases hsub1 _ hleft_mem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith

private lemma summable_cantorInterval_sum {f : ℝ → ℝ → ℝ → ℝ}
    (hf_nonneg : ∀ a b x, 0 ≤ f a b x)
    (hf_zero : ∀ a b x, x ∉ Set.Icc a b → f a b x = 0)
    (hf_bound : ∀ {a b}, a ≤ b → ∀ x, f a b x ≤ 2 * (b - a)) (x : ℝ) :
    Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 ^ (n + 1)),
      f (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k) x) := by
  have hgeom : Summable (fun n : ℕ ↦ 2 * ((1 / 3 : ℝ) ^ (n + 1))) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)).comp_injective
      (fun _ _ h ↦ Nat.succ_injective h)).mul_left 2
  refine Summable.of_nonneg_of_le
    (fun n ↦ Finset.sum_nonneg fun k _ ↦ hf_nonneg _ _ _) (fun n ↦ ?_) hgeom
  by_cases hex : ∃ k ∈ Finset.range (2 ^ (n + 1)),
      x ∈ Set.Icc (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k)
  · obtain ⟨k₀, hk₀_mem, hx_k₀⟩ := hex
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : k₀ < 2 ^ (n + 1) := Finset.mem_range.mp hk₀_mem
      calc f (cantorIntervalLeft (n + 1) k₀) (cantorIntervalRight (n + 1) k₀) x
          ≤ 2 * (cantorIntervalRight (n + 1) k₀ - cantorIntervalLeft (n + 1) k₀) :=
            hf_bound (hx_k₀.1.trans hx_k₀.2) x
        _ = 2 * ((1 / 3 : ℝ) ^ (n + 1)) := by rw [cantorIntervalRight_sub_left (n + 1) hk₀]
    · intro k hk hne; apply hf_zero; intro hx_k
      have hk_lt := Finset.mem_range.mp hk; have hk₀_lt := Finset.mem_range.mp hk₀_mem
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [cantorIntervalRight_lt_left (n + 1) hlt hk₀_lt, hx_k.2, hx_k₀.1]
      · linarith [cantorIntervalRight_lt_left (n + 1) hgt hk_lt, hx_k₀.2, hx_k.1]
    · intro hnot; exact absurd hk₀_mem hnot
  · push Not at hex; rw [Finset.sum_eq_zero fun k hk ↦ hf_zero _ _ _ (hex k hk)]; positivity

private lemma tsum_cantorInterval_quarter_pos {f : ℝ → ℝ → ℝ → ℝ}
    (hf_nonneg : ∀ a b x, 0 ≤ f a b x)
    (hf_zero : ∀ a b x, x ∉ Set.Icc a b → f a b x = 0)
    (hf_bound : ∀ {a b}, a ≤ b → ∀ x, f a b x ≤ 2 * (b - a))
    (hf_pos : ∀ {a b}, a < 1 / 4 → 1 / 4 < b → 0 < f a b (1 / 4)) :
    0 < (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ (n + 1)),
      f (cantorIntervalLeft (n + 1) k) (cantorIntervalRight (n + 1) k) (1 / 4)) *
      dirichletFun (1 / 4) := by
  have hrat : dirichletFun (1 / 4) = 1 := by
    have hq : ((1 / 4 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [← hq, dirichletFun_rat]
  rw [hrat, mul_one]
  obtain ⟨k₀, hk₀, hlt1, hlt2⟩ := quarter_mem_interior_cantorInterval_one
  exact (summable_cantorInterval_sum hf_nonneg hf_zero hf_bound (1 / 4)).tsum_pos
    (fun n ↦ Finset.sum_nonneg fun k _ ↦ hf_nonneg _ _ _) 0
    (Finset.sum_pos' (fun k _ ↦ hf_nonneg _ _ _) ⟨k₀, Finset.mem_range.mpr hk₀, hf_pos hlt1 hlt2⟩)

/-- At $1/4 \in C$, `rawCantorTentDirichletFun (1 / 4) > 0`. -/
theorem rawCantorTentDirichletFun_quarter_pos : 0 < rawCantorTentDirichletFun (1 / 4) := by
  have hsqrt_le : Real.sqrt 3 ≤ 4 := by
    simpa [show (16 : ℝ) = 4 ^ 2 by norm_num] using Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 16)
  refine tsum_cantorInterval_quarter_pos triangularFun_nonneg
    (fun _ _ _ h ↦ triangularFun_eq_zero_of_notMem h)
    (fun hab x ↦ le_trans (triangularFun_le hab x) (by nlinarith [sub_nonneg.mpr hab]))
    (fun {a b} ha hb ↦ ?_)
  rw [triangularFun_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha.le, hb.le⟩)]
  have habs : |(1 / 4 : ℝ) - (b + a) / 2| < (b - a) / 2 := by rw [abs_lt]; constructor <;> linarith
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr habs)

/-- At $1/4 \in C$, `rawCantorCosDirichletFun (1 / 4) > 0`. -/
theorem rawCantorCosDirichletFun_quarter_pos : 0 < rawCantorCosDirichletFun (1 / 4) := by
  refine tsum_cantorInterval_quarter_pos transformedCosFun_nonneg
    (fun _ _ _ h ↦ transformedCosFun_eq_zero_of_notMem h)
    (fun hab x ↦ transformedCosFun_le hab x) (fun {a b} ha hb ↦ ?_)
  rw [transformedCosFun_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha.le, hb.le⟩)]
  have hba : 0 < b - a := by linarith
  refine mul_pos hba (sub_pos.mpr ?_)
  have hfrac : ((1 / 4 : ℝ) - a) / (b - a) < 1 := by rw [div_lt_one hba]; linarith
  have := Real.pi_pos
  exact cos_lt_one_of_pos_of_lt_two_pi (by positivity) (by nlinarith)

private lemma tendsto_sqrt2_div_nat :
    Tendsto (fun n : ℕ ↦ Real.sqrt 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private lemma irrational_rat_add_sqrt2_div (q : ℚ) (n : ℕ) :
    Irrational ((q : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1)) := by
  rintro ⟨r, hr⟩
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsq : Real.sqrt 2 = ((r - q) * ((n : ℚ) + 1) : ℚ) := by
    push_cast
    have h1 : Real.sqrt 2 / ((n : ℝ) + 1) = (r : ℝ) - (q : ℝ) := by linarith
    calc Real.sqrt 2 = (Real.sqrt 2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := (div_mul_cancel₀ _ hn).symm
      _ = ((r : ℝ) - (q : ℝ)) * ((n : ℝ) + 1) := by rw [h1]
  exact irrational_sqrt_two ⟨(r - q) * ((n : ℚ) + 1), hsq.symm⟩

private lemma not_continuousAt_rawCantor_quarter {s : ℝ → ℝ}
    (hpos : 0 < s (1 / 4) * dirichletFun (1 / 4)) :
    ¬ ContinuousAt (fun x ↦ s x * dirichletFun x) (1 / 4) := by
  intro hc
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1))
      atTop (𝓝 (1 / 4)) := by simpa using tendsto_const_nhds.add tendsto_sqrt2_div_nat
  have hcomp := (hc.tendsto).comp hlim
  have hirr : ∀ n : ℕ, s ((1 / 4 : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1)) *
      dirichletFun ((1 / 4 : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
    have hq : ((1 / 4 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [dirichletFun_irrational (hq ▸ irrational_rat_add_sqrt2_div (1 / 4) n), mul_zero]
  simp only [Function.comp_def, hirr] at hcomp
  linarith [tendsto_nhds_unique hcomp tendsto_const_nhds]

/-- `rawCantorTentDirichletFun` is not continuous at $1/4 \in C$. -/
theorem not_continuousAt_rawCantorTentDirichletFun_quarter :
    ¬ ContinuousAt rawCantorTentDirichletFun (1 / 4) :=
  not_continuousAt_rawCantor_quarter rawCantorTentDirichletFun_quarter_pos

/-- `rawCantorCosDirichletFun` is not continuous at $1/4 \in C$. -/
theorem not_continuousAt_rawCantorCosDirichletFun_quarter :
    ¬ ContinuousAt rawCantorCosDirichletFun (1 / 4) :=
  not_continuousAt_rawCantor_quarter rawCantorCosDirichletFun_quarter_pos

/-! ### Periodic-Complement Cantor–Dirichlet Functions (Table 3, Rows 7 & 10) -/

/-- The 1-periodic extension of a set `A : Set ℝ` by fractional part `x - ⌊x⌋`. -/
noncomputable def periodicSet (A : Set ℝ) : Set ℝ := {x : ℝ | x - (⌊x⌋ : ℝ) ∈ A}

/-- The 1-periodic ternary Cantor set
$C_{\mathrm{per}} = \{x \in \mathbb{R} \mid x - \lfloor x \rfloor \in C\}$. -/
noncomputable def periodicCantorSet : Set ℝ := periodicSet cantorSet

/-- Characterization of membership in `periodicSet A`. -/
@[simp]
theorem mem_periodicSet_iff {A : Set ℝ} {x : ℝ} :
    x ∈ periodicSet A ↔ x - (⌊x⌋ : ℝ) ∈ A := by
  simp only [periodicSet, Set.mem_ofPred_eq]

/-- Characterization of membership in `periodicCantorSet`. -/
@[simp]
theorem mem_periodicCantorSet_iff {x : ℝ} :
    x ∈ periodicCantorSet ↔ x - (⌊x⌋ : ℝ) ∈ cantorSet := by
  simp only [periodicCantorSet, mem_periodicSet_iff]

/-- `periodicSet A` is invariant under integer translation. -/
theorem periodicSet_add_int (A : Set ℝ) (x : ℝ) (k : ℤ) :
    x + (k : ℝ) ∈ periodicSet A ↔ x ∈ periodicSet A := by
  simp only [mem_periodicSet_iff, Int.floor_add_intCast, Int.cast_add]; ring_nf

/-- Every integer belongs to `periodicSet A` whenever `0 ∈ A`. -/
theorem intCast_mem_periodicSet {A : Set ℝ} (h0 : (0 : ℝ) ∈ A) (k : ℤ) :
    (k : ℝ) ∈ periodicSet A := by
  simp [h0]

/-- `1 ∈ cantorSet`. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  simp only [cantorSet, Set.mem_iInter]
  intro n; induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- `periodicSet A` is closed whenever `A` is closed and `0 ∈ A`. -/
theorem isClosed_periodicSet {A : Set ℝ} (hA : IsClosed A) (h0 : (0 : ℝ) ∈ A) :
    IsClosed (periodicSet A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx; simp only [Set.mem_compl_iff, mem_periodicSet_iff] at hx
  have hnot_int : ∀ k : ℤ, x ≠ (k : ℝ) := by rintro k rfl; exact hx (by simpa using h0)
  let k : ℤ := ⌊x⌋
  refine Filter.mem_of_superset (IsOpen.mem_nhds
    (isOpen_Ioo.inter (hA.isOpen_compl.preimage (continuous_sub_right _)))
    ⟨⟨lt_of_le_of_ne (Int.floor_le x) (hnot_int k).symm, Int.lt_floor_add_one x⟩, hx⟩) ?_
  rintro y ⟨⟨hky, hyk1⟩, hynot⟩
  have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hky.le, hyk1⟩
  simp only [Set.mem_compl_iff, mem_periodicSet_iff, hfl]; exact hynot

/-- `periodicCantorSet` is closed in $\mathbb{R}$. -/
theorem isClosed_periodicCantorSet : IsClosed periodicCantorSet :=
  isClosed_periodicSet isClosed_cantorSet zero_mem_cantorSet

/-- `cantorSet` is a subset of `periodicCantorSet`. -/
theorem cantorSet_subset_periodicCantorSet : cantorSet ⊆ periodicCantorSet := by
  intro x hx; obtain ⟨h0, h1⟩ := cantorSet_subset_unitInterval hx
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [mem_periodicCantorSet_iff, Int.floor_one, Int.cast_one, sub_self]; exact zero_mem_cantorSet
  · rw [mem_periodicCantorSet_iff]
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using hlt⟩
    simpa [hfl] using hx

private lemma preCantorSet_subset_Icc_unit : ∀ n : ℕ, preCantorSet n ⊆ Set.Icc (0 : ℝ) 1
  | 0 => by simp [preCantorSet_zero]
  | n + 1 => by
      rw [preCantorSet_succ]
      rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · obtain ⟨h0, h1⟩ := preCantorSet_subset_Icc_unit n hy
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h0, h1⟩ := preCantorSet_subset_Icc_unit n hy
        exact ⟨by linarith, by linarith⟩

private lemma Icc_diam_le_of_subset_preCantorSet :
    ∀ {n : ℕ} {p q : ℝ} (_hpq : p ≤ q) (_hsub : Set.Icc p q ⊆ preCantorSet n),
      q - p ≤ (1 / 3 : ℝ) ^ n
  | 0, p, q, _, hsub => by
      have hp0 := (preCantorSet_zero ▸ hsub (Set.left_mem_Icc.mpr ‹p ≤ q›)).1
      have hq1 := (preCantorSet_zero ▸ hsub (Set.right_mem_Icc.mpr ‹p ≤ q›)).2
      simp only [pow_zero]; linarith
  | n + 1, p, q, hpq, hsub => by
      have hhalf_not : (1 / 2 : ℝ) ∉ preCantorSet (n + 1) := by
        rw [preCantorSet_succ]
        rintro (⟨y, hy, hy_eq⟩ | ⟨y, hy, hy_eq⟩)
        · have := (preCantorSet_subset_Icc_unit n hy).2; linarith
        · have := (preCantorSet_subset_Icc_unit n hy).1; linarith
      have hsplit : q < 1 / 2 ∨ 1 / 2 < p := by
        by_contra hnot; push Not at hnot; exact hhalf_not (hsub ⟨hnot.2, hnot.1⟩)
      rcases hsplit with hq_lt | hp_gt
      · have hsub' : Set.Icc (3 * p) (3 * q) ⊆ preCantorSet n := by
          intro y hy
          have hy3 : y / 3 ∈ preCantorSet (n + 1) :=
            hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [preCantorSet_succ] at hy3
          rcases hy3 with ⟨z, hz, hz_eq⟩ | ⟨z, hz, hz_eq⟩
          · obtain rfl : z = y := by linarith
            exact hz
          · have := (preCantorSet_subset_Icc_unit n hz).1
            linarith [hy.2]
        have ih := Icc_diam_le_of_subset_preCantorSet (by linarith) hsub'
        rw [pow_succ']
        linarith only [ih]
      · have hsub' : Set.Icc (3 * p - 2) (3 * q - 2) ⊆ preCantorSet n := by
          intro y hy
          have hy3 : (2 + y) / 3 ∈ preCantorSet (n + 1) :=
            hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [preCantorSet_succ] at hy3
          rcases hy3 with ⟨z, hz, hz_eq⟩ | ⟨z, hz, hz_eq⟩
          · have := (preCantorSet_subset_Icc_unit n hz).2
            linarith [hy.1]
          · obtain rfl : z = y := by linarith
            exact hz
        have ih := Icc_diam_le_of_subset_preCantorSet (by linarith) hsub'
        rw [pow_succ']
        linarith only [ih]

/-- The ternary Cantor set has empty interior (`interior cantorSet = ∅`). -/
theorem interior_cantorSet : interior cantorSet = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_interior]
  rintro ⟨U, hUsub, hUopen, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  have htend : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith only [hε])
  have hIcc_sub : Set.Icc (x - ε / 4) (x + ε / 4) ⊆ preCantorSet N := by
    intro y hy
    refine Set.iInter_subset preCantorSet N (hUsub (hball ?_))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith only [hy.1, hy.2, hε]
  have hdiam := Icc_diam_le_of_subset_preCantorSet (by linarith only [hε]) hIcc_sub
  have hN_lt : (1 / 3 : ℝ) ^ N < ε / 2 := by
    have := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
  linarith only [hε, hdiam, hN_lt]

/-- `periodicCantorSet` has empty interior (`interior periodicCantorSet = ∅`). -/
theorem interior_periodicCantorSet : interior periodicCantorSet = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_interior]
  rintro ⟨U, hUsub, hUopen, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  let z : ℝ := x + ε / 2; let k : ℤ := ⌊z⌋
  have hkz : (k : ℝ) ≤ z := Int.floor_le z; have hzk1 : z < (k : ℝ) + 1 := Int.lt_floor_add_one z
  let r : ℝ := min (ε / 4) ((k : ℝ) + 1 - z)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hIoo_cantor : Set.Ioo (z - (k : ℝ)) (z - (k : ℝ) + r) ⊆ cantorSet := by
    intro t ht
    have htr1 : t - (z - (k : ℝ)) < ε / 4 := lt_of_lt_of_le (by linarith [ht.2]) (min_le_left _ _)
    have htr2 : t - (z - (k : ℝ)) < (k : ℝ) + 1 - z :=
      lt_of_lt_of_le (by linarith [ht.2]) (min_le_right _ _)
    have htk_ball : t + (k : ℝ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hzk_eq : z - x = ε / 2 := by simp [z]
      constructor <;> linarith [ht.1]
    have hfl : ⌊t + (k : ℝ)⌋ = k := by rw [Int.floor_eq_iff]; constructor <;> linarith [ht.1]
    have hmem' := mem_periodicCantorSet_iff.mp (hUsub (hball htk_ball))
    rw [hfl] at hmem'; simpa using hmem'
  have hnonempty : (interior cantorSet).Nonempty :=
    ⟨z - (k : ℝ) + r / 2, mem_interior.mpr
      ⟨Set.Ioo (z - (k : ℝ)) (z - (k : ℝ) + r), hIoo_cantor, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩⟩
  rw [interior_cantorSet] at hnonempty; exact Set.not_nonempty_empty hnonempty

private lemma Ioo_one_third_two_third_subset_periodicCantorSet_compl :
    Set.Ioo (1 / 3 : ℝ) (2 / 3) ⊆ periodicCantorSetᶜ := by
  intro x hx
  have hfl : ⌊x⌋ = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [Set.mem_compl_iff, mem_periodicCantorSet_iff, hfl, Int.cast_zero, sub_zero]
  intro hmem
  have h1 : x ∈ preCantorSet 1 := Set.mem_iInter.mp hmem 1
  simp only [preCantorSet_succ, preCantorSet_zero, Set.mem_union, Set.mem_image,
    Set.mem_Icc] at h1
  rcases h1 with ⟨y, ⟨hy0, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩ <;> linarith [hx.1, hx.2]

/-- Both `periodicCantorSet` and its complement are uncountable (Remark 2.13). -/
theorem cardClass_periodicCantorSet :
    cardClass periodicCantorSet = .uncountable ∧ cardClass periodicCantorSetᶜ = .uncountable := by
  refine ⟨?_, ?_⟩
  · rw [cardClass_eq_uncountable_iff]; intro hcnt
    have hcard : #cantorSet ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr (hcnt.mono cantorSet_subset_periodicCantorSet)
    rw [card_cantorSet] at hcard; exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  · rw [cardClass_eq_uncountable_iff]; intro hcnt
    have hcard : #(Set.Ioo (1 / 3 : ℝ) (2 / 3) : Set ℝ) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr
        (hcnt.mono Ioo_one_third_two_third_subset_periodicCantorSet_compl)
    rw [Cardinal.mk_Ioo_real (by norm_num : (1 / 3 : ℝ) < 2 / 3)] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard

/-! #### Connected-component complement kernels -/

private lemma connectedComponentIn_compl_eq_Ioo {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) {x : ℝ} (hx : x ∈ Kᶜ) :
    let C := connectedComponentIn Kᶜ x
    C = Set.Ioo (sInf C) (sSup C) ∧ sInf C < x ∧ x < sSup C ∧ sInf C ∈ K ∧ sSup C ∈ K := by
  intro C
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCsub : C ⊆ Kᶜ := connectedComponentIn_subset Kᶜ x
  have hCord : C.OrdConnected :=
    (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).ordConnected
  obtain ⟨⟨l, hlx, hlK⟩, ⟨u, hxu, huK⟩⟩ := hbdd x
  have hBddB : BddBelow C := ⟨l, fun y hy ↦ by
    by_contra hyl; push Not at hyl; exact hCsub (hCord.out hy hxC ⟨hyl.le, hlx⟩) hlK⟩
  have hBddA : BddAbove C := ⟨u, fun y hy ↦ by
    by_contra hyu; push Not at hyu; exact hCsub (hCord.out hxC hy ⟨hxu, hyu.le⟩) huK⟩
  have hopen_nbhd : ∀ y ∈ C, sInf C < y ∧ y < sSup C := by
    intro y hy
    obtain ⟨r, hr, hball_y⟩ := Metric.isOpen_iff.mp hK.isOpen_compl.connectedComponentIn y hy
    have hstep : ∀ s : ℝ, |s| < r → y + s ∈ C := fun s hs ↦
      hball_y (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hym := hstep (-r / 2) (by rw [abs_of_neg (by linarith)]; linarith)
    have hyp := hstep (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hBddB hym) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hBddA hyp)⟩
  obtain ⟨hinf_lt, hsup_gt⟩ := hopen_nbhd x hxC
  have hC_eq : C = Set.Ioo (sInf C) (sSup C) := by
    ext y; refine ⟨hopen_nbhd y, fun ⟨hy1, hy2⟩ ↦ ?_⟩
    obtain ⟨y₁, hy₁C, hy₁_lt⟩ := exists_lt_of_csInf_lt ⟨x, hxC⟩ hy1
    obtain ⟨y₂, hy₂C, hy₂_gt⟩ := exists_lt_of_lt_csSup ⟨x, hxC⟩ hy2
    exact hCord.out hy₁C hy₂C ⟨hy₁_lt.le, hy₂_gt.le⟩
  have hinf_K : sInf C ∈ K := by
    by_contra hnot
    obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hK.isOpen_compl (sInf C) hnot
    obtain ⟨y, hyC, hy_lt⟩ := exists_lt_of_csInf_lt ⟨x, hxC⟩ (lt_add_of_pos_right _ (half_pos hr))
    have hle_y : sInf C ≤ y := csInf_le hBddB hyC
    have hCy : connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ x :=
      (connectedComponentIn_eq (show y ∈ connectedComponentIn Kᶜ x from hyC)).symm
    have hsub_C : Set.Ioo (sInf C - r / 2) (sInf C + r / 2) ⊆ connectedComponentIn Kᶜ x := by
      rw [← hCy]; refine isPreconnected_Ioo.subset_connectedComponentIn ?_ fun z hz ↦ hball_r ?_
      · exact ⟨by linarith, hy_lt⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
    linarith [csInf_le hBddB (hsub_C ⟨by linarith, by linarith⟩ : sInf C - r / 4 ∈ C)]
  have hsup_K : sSup C ∈ K := by
    by_contra hnot
    obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hK.isOpen_compl (sSup C) hnot
    obtain ⟨y, hyC, hy_gt⟩ := exists_lt_of_lt_csSup ⟨x, hxC⟩ (sub_lt_self _ (half_pos hr))
    have hge_y : y ≤ sSup C := le_csSup hBddA hyC
    have hCy : connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ x :=
      (connectedComponentIn_eq (show y ∈ connectedComponentIn Kᶜ x from hyC)).symm
    have hsub_C : Set.Ioo (sSup C - r / 2) (sSup C + r / 2) ⊆ connectedComponentIn Kᶜ x := by
      rw [← hCy]; refine isPreconnected_Ioo.subset_connectedComponentIn ?_ fun z hz ↦ hball_r ?_
      · exact ⟨hy_gt, by linarith⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
    linarith [le_csSup hBddA (hsub_C ⟨by linarith, by linarith⟩ : sSup C + r / 4 ∈ C)]
  exact ⟨hC_eq, hinf_lt, hsup_gt, hinf_K, hsup_K⟩

/-- Place `triangularFun` on each open connected component of `Kᶜ`, vanishing on `K`. -/
noncomputable def complementTentFun (K : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Kᶜ then
    triangularFun (sInf (connectedComponentIn Kᶜ x)) (sSup (connectedComponentIn Kᶜ x)) x
  else 0

/-- Place `repairedTransformedCosFun` on each open connected component of `Kᶜ`, vanishing on `K`. -/
noncomputable def complementCosFun (K : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Kᶜ then
    repairedTransformedCosFun (sInf (connectedComponentIn Kᶜ x))
      (sSup (connectedComponentIn Kᶜ x)) x
  else 0

private lemma complementTentFun_nonneg (K : Set ℝ) (x : ℝ) : 0 ≤ complementTentFun K x := by
  classical
  simp only [complementTentFun]
  split_ifs
  · exact triangularFun_nonneg _ _ _
  · exact le_rfl

private lemma complementCosFun_nonneg (K : Set ℝ) (x : ℝ) : 0 ≤ complementCosFun K x := by
  classical
  simp only [complementCosFun]
  split_ifs
  · exact repairedTransformedCosFun_nonneg _ _ _
  · exact le_rfl

private lemma connectedComponentIn_eq_of_mem_Ioo {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) {x y : ℝ} (hx : x ∈ Kᶜ)
    (hy : y ∈ Set.Ioo (sInf (connectedComponentIn Kᶜ x)) (sSup (connectedComponentIn Kᶜ x))) :
    y ∈ Kᶜ ∧ connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ x := by
  obtain ⟨hC_eq, _, _, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hx
  have hyC : y ∈ connectedComponentIn Kᶜ x := hC_eq ▸ hy
  exact ⟨connectedComponentIn_subset Kᶜ x hyC, (connectedComponentIn_eq hyC).symm⟩

private lemma complementTentFun_eq_on_component {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) {x : ℝ} (hx : x ∈ Kᶜ) :
    let a := sInf (connectedComponentIn Kᶜ x)
    let b := sSup (connectedComponentIn Kᶜ x)
    ∀ y ∈ Set.Ioo a b, complementTentFun K y = triangularFun a b y := by
  classical
  intro a b y hy
  obtain ⟨hyc, hcomp⟩ := connectedComponentIn_eq_of_mem_Ioo hK hbdd hx hy
  simp [complementTentFun, hyc, hcomp, a, b]

private lemma complementCosFun_eq_on_component {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) {x : ℝ} (hx : x ∈ Kᶜ) :
    let a := sInf (connectedComponentIn Kᶜ x)
    let b := sSup (connectedComponentIn Kᶜ x)
    ∀ y ∈ Set.Ioo a b, complementCosFun K y = repairedTransformedCosFun a b y := by
  classical
  intro a b y hy
  obtain ⟨hyc, hcomp⟩ := connectedComponentIn_eq_of_mem_Ioo hK hbdd hx hy
  simp [complementCosFun, hyc, hcomp, a, b]

private lemma dirichletFun_nonneg (x : ℝ) : 0 ≤ dirichletFun x := by
  by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rcases h with ⟨q, rfl⟩; simp
  · rw [dirichletFun_apply, Set.indicator_of_notMem h]

private lemma dirichletFun_le_one (x : ℝ) : dirichletFun x ≤ 1 := by
  by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rcases h with ⟨q, rfl⟩; simp
  · rw [dirichletFun_apply, Set.indicator_of_notMem h]; exact zero_le_one

/-- Multiplying `dirichletFun` by a function that is continuous and strictly positive at `x`
produces a function discontinuous at `x`. -/
theorem not_continuousAt_pos_mul_dirichletFun {g : ℝ → ℝ} {x : ℝ}
    (hg_cont : ContinuousAt g x) (hg_pos : 0 < g x) :
    ¬ ContinuousAt (fun t ↦ g t * dirichletFun t) x := by
  intro hc
  by_cases hrat_x : ∃ q : ℚ, (q : ℝ) = x
  · rcases hrat_x with ⟨q, rfl⟩
    have hlim : Tendsto (fun n : ℕ ↦ (q : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1))
        atTop (𝓝 (q : ℝ)) := by simpa using tendsto_const_nhds.add tendsto_sqrt2_div_nat
    have hcomp := (hc.tendsto).comp hlim
    have hzero : ∀ n : ℕ, g ((q : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1)) *
        dirichletFun ((q : ℝ) + Real.sqrt 2 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
      rw [dirichletFun_irrational (irrational_rat_add_sqrt2_div q n), mul_zero]
    simp only [Function.comp_def, hzero] at hcomp
    have heq := tendsto_nhds_unique hcomp tendsto_const_nhds
    rw [dirichletFun_rat, mul_one] at heq; linarith
  · have hx_irr : Irrational x := fun ⟨q, hq⟩ ↦ hrat_x ⟨q, hq⟩
    rw [Metric.continuousAt_iff] at hg_cont hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hg_cont (g x / 2) (half_pos hg_pos)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := hc (g x / 2) (half_pos hg_pos)
    obtain ⟨q, _, hqx⟩ := exists_rat_btwn (sub_lt_self x (lt_min hδ₁ hδ₂))
    have hdist : dist (q : ℝ) x < min δ₁ δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqx), neg_sub]; linarith
    have h1 := hball₁ (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hball₂ (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h1
    rw [Real.dist_eq, dirichletFun_irrational hx_irr, mul_zero, sub_zero,
      dirichletFun_rat, mul_one, abs_lt] at h2
    linarith [h1.1, h2.2]

private lemma continuitySet_complement_mul_dirichlet {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K))
    {f : ℝ → ℝ} (hf_zero : ∀ x ∈ K, f x = 0) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_cont_compl : ∀ x ∈ Kᶜ, ContinuousAt f x ∧ 0 < f x)
    (hf_bound : ∀ {x y : ℝ}, x ∈ K → y ∈ Kᶜ → |y - x| < 1 →
      let a := sInf (connectedComponentIn Kᶜ y)
      let b := sSup (connectedComponentIn Kᶜ y)
      (x ≤ a → f y ≤ 2 * Real.pi ^ 2 * (y - a)) ∧
      (b ≤ x → f y ≤ 2 * Real.pi ^ 2 * (b - y))) :
    continuitySet (fun x ↦ f x * dirichletFun x) = K := by
  ext x; simp only [mem_continuitySet_iff]
  by_cases hxK : x ∈ K
  · simp only [hxK, iff_true]
    have hx0 : f x * dirichletFun x = 0 := by rw [hf_zero x hxK, zero_mul]
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (2 * Real.pi ^ 2 + 1)), lt_min zero_lt_one (by positivity), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, hx0, sub_zero]
    by_cases hyK : y ∈ K
    · simp [hf_zero y hyK, hε]
    · have hy_compl : y ∈ Kᶜ := hyK
      obtain ⟨hC_eq, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hy_compl
      set a := sInf (connectedComponentIn Kᶜ y)
      set b := sSup (connectedComponentIn Kᶜ y)
      rw [abs_of_nonneg (mul_nonneg (hf_nonneg y) (dirichletFun_nonneg y))]
      have hle_f : f y * dirichletFun y ≤ f y := by
        simpa using mul_le_mul_of_nonneg_left (dirichletFun_le_one y) (hf_nonneg y)
      have hx_not_Ioo : x ∉ Set.Ioo a b := fun hx_in ↦
        (connectedComponentIn_subset Kᶜ y (hC_eq ▸ hx_in)) hxK
      rw [Real.dist_eq] at hy
      have hy_lt1 : |y - x| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
      have hy_lt2 : |y - x| < ε / (2 * Real.pi ^ 2 + 1) := lt_of_lt_of_le hy (min_le_right _ _)
      have hlt_eps : 2 * Real.pi ^ 2 * |y - x| < ε := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi ^ 2 + 1)] at hy_lt2
        nlinarith [abs_nonneg (y - x)]
      obtain ⟨hbL, hbR⟩ := hf_bound hxK hy_compl hy_lt1
      rcases le_or_gt x a with hxa | hax
      · have h1 := hbL hxa
        have h2 : y - a ≤ |y - x| := by rw [abs_of_pos (by linarith)]; linarith
        nlinarith [show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity]
      · have hbx : b ≤ x := le_of_not_gt fun hxb ↦ hx_not_Ioo ⟨hax, hxb⟩
        have h1 := hbR hbx
        have h2 : b - y ≤ |y - x| := by rw [abs_of_neg (by linarith), neg_sub]; linarith
        nlinarith [show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity]
  · simp only [hxK, iff_false]
    obtain ⟨hc, hp⟩ := hf_cont_compl x hxK
    exact not_continuousAt_pos_mul_dirichletFun hc hp

private lemma continuitySet_complementTentDirichlet {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) :
    continuitySet (fun x ↦ complementTentFun K x * dirichletFun x) = K := by
  classical
  have hpi2 : Real.sqrt 3 ≤ 2 * Real.pi ^ 2 := by
    have hs : Real.sqrt 3 ≤ 2 := by
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)
    have hp := Real.pi_gt_three; nlinarith
  refine continuitySet_complement_mul_dirichlet hK hbdd
    (fun x hxK ↦ by simp [complementTentFun, hxK]) (complementTentFun_nonneg K)
    (fun x hx ↦ ?_) (fun {x y} hxK hy _ ↦ ?_)
  · obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hx
    set a := sInf (connectedComponentIn Kᶜ x)
    set b := sSup (connectedComponentIn Kᶜ x)
    have hev : complementTentFun K =ᶠ[𝓝 x] triangularFun a b := by
      filter_upwards [Ioo_mem_nhds ha_lt hb_gt] with y hy
      exact complementTentFun_eq_on_component hK hbdd hx y hy
    refine ⟨((continuous_triangularFun (ha_lt.trans hb_gt)).continuousAt).congr_of_eventuallyEq hev,
      ?_⟩
    rw [complementTentFun_eq_on_component hK hbdd hx x ⟨ha_lt, hb_gt⟩,
      triangularFun_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha_lt.le, hb_gt.le⟩)]
    have habs : |x - (b + a) / 2| < (b - a) / 2 := by rw [abs_lt]; constructor <;> linarith
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr habs)
  · obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hy
    set a := sInf (connectedComponentIn Kᶜ y)
    set b := sSup (connectedComponentIn Kᶜ y)
    have hcomp : complementTentFun K y = triangularFun a b y := by
      simp [complementTentFun, hy, a, b]
    rw [hcomp]; refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have h1 := triangularFun_le_left (ha_lt.trans hb_gt).le ha_lt.le (x := y)
      nlinarith [sub_pos.mpr ha_lt]
    · have h1 := triangularFun_le_right (ha_lt.trans hb_gt).le hb_gt.le (x := y)
      nlinarith [sub_pos.mpr hb_gt]

private lemma continuitySet_complementCosDirichlet {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) :
    continuitySet (fun x ↦ complementCosFun K x * dirichletFun x) = K := by
  classical
  refine continuitySet_complement_mul_dirichlet hK hbdd
    (fun x hxK ↦ by simp [complementCosFun, hxK]) (complementCosFun_nonneg K)
    (fun x hx ↦ ?_) (fun {x y} hxK hy hy1 ↦ ?_)
  · obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hx
    set a := sInf (connectedComponentIn Kᶜ x)
    set b := sSup (connectedComponentIn Kᶜ x)
    have hev : complementCosFun K =ᶠ[𝓝 x] repairedTransformedCosFun a b := by
      filter_upwards [Ioo_mem_nhds ha_lt hb_gt] with y hy
      exact complementCosFun_eq_on_component hK hbdd hx y hy
    refine ⟨((differentiable_repairedTransformedCosFun (ha_lt.trans hb_gt) x).continuousAt)
      |>.congr_of_eventuallyEq hev, ?_⟩
    rw [complementCosFun_eq_on_component hK hbdd hx x ⟨ha_lt, hb_gt⟩,
      repairedTransformedCosFun_apply,
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha_lt.le, hb_gt.le⟩)]
    have hba : 0 < b - a := sub_pos.mpr (ha_lt.trans hb_gt)
    refine mul_pos (sq_pos_of_pos hba) (sub_pos.mpr ?_)
    have hfrac : (x - a) / (b - a) < 1 := by rw [div_lt_one hba]; linarith
    have := Real.pi_pos
    exact cos_lt_one_of_pos_of_lt_two_pi (by positivity) (by nlinarith)
  · obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hy
    set a := sInf (connectedComponentIn Kᶜ y)
    set b := sSup (connectedComponentIn Kᶜ y)
    have hcomp : complementCosFun K y = repairedTransformedCosFun a b y := by
      simp [complementCosFun, hy, a, b]
    rw [hcomp]; refine ⟨fun hxa ↦ ?_, fun hbx ↦ ?_⟩
    · have h1 := repairedTransformedCosFun_le_sq_left (ha_lt.trans hb_gt) y
      have h2 : y - a < 1 := by rw [abs_of_pos (by linarith)] at hy1; linarith
      have hsq_le : (y - a) ^ 2 ≤ y - a := by nlinarith [sub_pos.mpr ha_lt]
      nlinarith [show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity]
    · have h1 := repairedTransformedCosFun_le_sq_right (ha_lt.trans hb_gt) y
      have h2 : b - y < 1 := by rw [abs_of_neg (by linarith), neg_sub] at hy1; linarith
      have hsq : (y - b) ^ 2 = (b - y) ^ 2 := by ring
      have hsq_le : (b - y) ^ 2 ≤ b - y := by nlinarith [sub_pos.mpr hb_gt]
      nlinarith [show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity]

private lemma slope_complementCos_div_le {K : Set ℝ} {x a b y : ℝ}
    (hxK : x ∈ K) (hxa : x ≤ a) (hay : a < y) (hab : a < b)
    (hcomp : complementCosFun K y = repairedTransformedCosFun a b y) :
    dist (slope (fun t ↦ complementCosFun K t * dirichletFun t) x y) 0 ≤
      2 * Real.pi ^ 2 * (y - a) := by
  have hx0 : complementCosFun K x * dirichletFun x = 0 := by simp [complementCosFun, hxK]
  have hyx : 0 < y - x := by linarith
  have hya : 0 < y - a := sub_pos.mpr hay
  have hle_val : complementCosFun K y * dirichletFun y ≤ repairedTransformedCosFun a b y := by
    calc complementCosFun K y * dirichletFun y
        ≤ complementCosFun K y * 1 :=
          mul_le_mul_of_nonneg_left (dirichletFun_le_one y) (complementCosFun_nonneg K y)
      _ = repairedTransformedCosFun a b y := by rw [hcomp, mul_one]
  rw [Real.dist_eq, sub_zero, slope_def_field, hx0, sub_zero, abs_div,
    abs_of_nonneg (mul_nonneg (complementCosFun_nonneg K y) (dirichletFun_nonneg y)),
    abs_of_pos hyx]
  calc complementCosFun K y * dirichletFun y / (y - x)
      ≤ repairedTransformedCosFun a b y / (y - x) := div_le_div_of_nonneg_right hle_val hyx.le
    _ ≤ (2 * Real.pi ^ 2 * (y - a) ^ 2) / (y - x) :=
        div_le_div_of_nonneg_right (repairedTransformedCosFun_le_sq_left hab y) hyx.le
    _ ≤ (2 * Real.pi ^ 2 * (y - a) ^ 2) / (y - a) :=
        div_le_div_of_nonneg_left (by positivity) hya (by linarith)
    _ = 2 * Real.pi ^ 2 * (y - a) := by field_simp [hya.ne']

private lemma tendsto_slope_complementCosDirichlet_nhdsGT {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) {x : ℝ} (hxK : x ∈ K) :
    Tendsto (slope (fun t ↦ complementCosFun K t * dirichletFun t) x) (𝓝[>] x) (𝓝 0) := by
  classical
  have hx0 : complementCosFun K x * dirichletFun x = 0 := by simp [complementCosFun, hxK]
  have hpi_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  by_cases hR : ∃ b > x, Set.Ioo x b ⊆ Kᶜ
  · obtain ⟨b, hxb, hIoo⟩ := hR
    have hmid : (x + b) / 2 ∈ Kᶜ := hIoo ⟨by linarith, by linarith⟩
    obtain ⟨hC_eq, ha_lt, hb_gt, haK, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hmid
    set a := sInf (connectedComponentIn Kᶜ ((x + b) / 2))
    set b' := sSup (connectedComponentIn Kᶜ ((x + b) / 2))
    have ha_eq : a = x := le_antisymm
      (by by_contra hxa; push Not at hxa; exact hIoo ⟨hxa, lt_trans ha_lt (by linarith)⟩ haK)
      (by by_contra hax; push Not at hax
          exact (connectedComponentIn_subset Kᶜ ((x + b) / 2)
            (hC_eq ▸ ⟨hax, lt_trans (by linarith : x < (x + b) / 2) hb_gt⟩)) hxK)
    refine ⟨min (b' - x) (ε / (2 * Real.pi ^ 2)),
      lt_min (by linarith [ha_eq, ha_lt, hb_gt]) (by positivity), fun y (hy : x < y) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)] at hdist
    have hy_comp : y ∈ Set.Ioo a b' :=
      ⟨by linarith [ha_eq, hy], by linarith [lt_of_lt_of_le hdist (min_le_left _ _)]⟩
    have hle := slope_complementCos_div_le hxK (by linarith) hy_comp.1 (ha_lt.trans hb_gt)
      (complementCosFun_eq_on_component hK hbdd hmid y hy_comp)
    have hy_lt2 : y - a < ε / (2 * Real.pi ^ 2) := by
      rw [ha_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
    calc dist (slope (fun t ↦ complementCosFun K t * dirichletFun t) x y) 0
        ≤ 2 * Real.pi ^ 2 * (y - a) := hle
      _ < 2 * Real.pi ^ 2 * (ε / (2 * Real.pi ^ 2)) := mul_lt_mul_of_pos_left hy_lt2 hpi_pos
      _ = ε := by field_simp [hpi_pos.ne']
  · push Not at hR
    let r : ℝ := ε / (2 * Real.pi ^ 2)
    have hr_pos : 0 < r := by positivity
    obtain ⟨x₁, hx₁_Ioo, hx₁_not⟩ := Set.not_subset.mp (hR (x + r) (by linarith))
    rw [Set.mem_compl_iff, not_not] at hx₁_not
    refine ⟨x₁ - x, sub_pos.mpr hx₁_Ioo.1, fun y (hy : x < y) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)] at hdist
    by_cases hyK : y ∈ K
    · have hy0 : complementCosFun K y * dirichletFun y = 0 := by simp [complementCosFun, hyK]
      rw [Real.dist_eq, sub_zero, slope_def_field, hy0, hx0, sub_self, zero_div, abs_zero]; exact hε
    · have hy_compl : y ∈ Kᶜ := hyK
      obtain ⟨hC_eq, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hy_compl
      set a := sInf (connectedComponentIn Kᶜ y)
      set b := sSup (connectedComponentIn Kᶜ y)
      have hxa : x ≤ a := by
        by_contra hax; push Not at hax
        exact (connectedComponentIn_subset Kᶜ y (hC_eq ▸ ⟨hax, lt_trans hy hb_gt⟩)) hxK
      have hbx1 : b ≤ x₁ := by
        by_contra hx1b; push Not at hx1b
        exact (connectedComponentIn_subset Kᶜ y (hC_eq ▸ ⟨lt_trans ha_lt (by linarith), hx1b⟩))
          hx₁_not
      have hle := slope_complementCos_div_le hxK hxa ha_lt (ha_lt.trans hb_gt)
        (by simp [complementCosFun, hy_compl, a, b])
      calc dist (slope (fun t ↦ complementCosFun K t * dirichletFun t) x y) 0
          ≤ 2 * Real.pi ^ 2 * (y - a) := hle
        _ ≤ 2 * Real.pi ^ 2 * (b - a) := by nlinarith [show y - a ≤ b - a by linarith]
        _ < 2 * Real.pi ^ 2 * r := mul_lt_mul_of_pos_left (by linarith [hx₁_Ioo.2]) hpi_pos
        _ = ε := by dsimp only [r]; field_simp [hpi_pos.ne']

private lemma connectedComponentIn_neg_compl {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) {y : ℝ} (hy : y ∈ Kᶜ) :
    connectedComponentIn (Neg.neg ⁻¹' K)ᶜ (-y) =
      Set.Ioo (-sSup (connectedComponentIn Kᶜ y)) (-sInf (connectedComponentIn Kᶜ y)) := by
  obtain ⟨hC_eq, ha_lt, hb_gt, haK, hbK⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hy
  set a := sInf (connectedComponentIn Kᶜ y)
  set b := sSup (connectedComponentIn Kᶜ y)
  let K' := Neg.neg ⁻¹' K
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hord := (isPreconnected_connectedComponentIn (F := K'ᶜ) (x := -y)).ordConnected
    have hsub := connectedComponentIn_subset K'ᶜ (-y)
    have hny : -y ∈ connectedComponentIn K'ᶜ (-y) :=
      mem_connectedComponentIn (by simpa [K'] using hy)
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      exact hsub (hord.out hz hny ⟨hle, by linarith⟩) (by simpa [K'] using hbK)
    · by_contra hge; push Not at hge
      exact hsub (hord.out hny hz ⟨by linarith, hge⟩) (by simpa [K'] using haK)
  · have hsub_Ioo : Set.Ioo (-b) (-a) ⊆ K'ᶜ := fun w hw ↦ by
      simp only [K', Set.mem_compl_iff, Set.mem_preimage]
      intro hwK
      exact (connectedComponentIn_subset Kᶜ y (hC_eq ▸ ⟨by linarith [hw.2], by linarith [hw.1]⟩))
        hwK
    exact isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hsub_Ioo hz

private lemma complementCosFun_neg {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) (y : ℝ) :
    complementCosFun (Neg.neg ⁻¹' K) (-y) = complementCosFun K y := by
  classical
  by_cases hy : y ∈ Kᶜ
  · have hy' : -y ∈ (Neg.neg ⁻¹' K)ᶜ := by simpa using hy
    obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo hK hbdd hy
    set a := sInf (connectedComponentIn Kᶜ y)
    set b := sSup (connectedComponentIn Kᶜ y)
    have hcomp := connectedComponentIn_neg_compl hK hbdd hy
    have hinf : sInf (connectedComponentIn (Neg.neg ⁻¹' K)ᶜ (-y)) = -b := by
      rw [hcomp]; exact csInf_Ioo (by linarith)
    have hsup : sSup (connectedComponentIn (Neg.neg ⁻¹' K)ᶜ (-y)) = -a := by
      rw [hcomp]; exact csSup_Ioo (by linarith)
    simp only [complementCosFun, hy', hy, ↓reduceIte, hinf, hsup]
    rw [repairedTransformedCosFun_apply, repairedTransformedCosFun_apply]
    by_cases hy_mem : y ∈ Set.Icc a b
    · have hy_mem' : -y ∈ Set.Icc (-b) (-a) := ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
      rw [Set.indicator_of_mem hy_mem', Set.indicator_of_mem hy_mem]
      have hba : b - a ≠ 0 := (sub_pos.mpr (ha_lt.trans hb_gt)).ne'
      rw [show -a - -b = b - a by ring]
      have harg : 2 * Real.pi * ((-y - -b) / (b - a)) =
          2 * Real.pi - 2 * Real.pi * ((y - a) / (b - a)) := by field_simp [hba]; ring
      rw [harg, Real.cos_two_pi_sub]
    · have hy_not' : -y ∉ Set.Icc (-b) (-a) := fun h ↦ hy_mem ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hy_not', Set.indicator_of_notMem hy_mem]
  · have hyK : y ∈ K := not_not.mp hy
    simp [complementCosFun, hyK]

private lemma dirichletFun_neg (y : ℝ) : dirichletFun (-y) = dirichletFun y := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = y
  · rcases h with ⟨q, rfl⟩
    have hq : ((-q : ℚ) : ℝ) = -(q : ℝ) := by push_cast; ring
    rw [← hq, dirichletFun_rat, dirichletFun_rat]
  · have hy_irr : Irrational y := fun ⟨q, hq⟩ ↦ h ⟨q, hq⟩
    rw [dirichletFun_irrational hy_irr.neg, dirichletFun_irrational hy_irr]

private lemma differentiabilitySet_complementCosDirichlet {K : Set ℝ} (hK : IsClosed K)
    (hbdd : ∀ x : ℝ, (∃ l ≤ x, l ∈ K) ∧ (∃ u ≥ x, u ∈ K)) :
    differentiabilitySet (fun x ↦ complementCosFun K x * dirichletFun x) = K := by
  classical
  ext x; simp only [mem_differentiabilitySet_iff]
  by_cases hxK : x ∈ K
  · simp only [hxK, iff_true]
    have hx0 : complementCosFun K x * dirichletFun x = 0 := by simp [complementCosFun, hxK]
    have hderiv : HasDerivAt (fun t ↦ complementCosFun K t * dirichletFun t) 0 x := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hright := tendsto_slope_complementCosDirichlet_nhdsGT hK hbdd hxK
      have hbdd_neg : ∀ y : ℝ, (∃ l ≤ y, l ∈ Neg.neg ⁻¹' K) ∧ (∃ u ≥ y, u ∈ Neg.neg ⁻¹' K) := by
        intro y; obtain ⟨⟨l, hly, hlK⟩, ⟨u, hyu, huK⟩⟩ := hbdd (-y)
        exact ⟨⟨-u, by linarith, by simpa using huK⟩, ⟨-l, by linarith, by simpa using hlK⟩⟩
      have hright_neg := tendsto_slope_complementCosDirichlet_nhdsGT
        (hK.preimage continuous_neg) hbdd_neg (show -x ∈ Neg.neg ⁻¹' K by simpa using hxK)
      have htend_neg : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] x) (𝓝[>] (-x)) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ (hy : _ < x) ↦ neg_lt_neg hy⟩
      have hleft : Tendsto (slope (fun t ↦ complementCosFun K t * dirichletFun t) x)
          (𝓝[<] x) (𝓝 0) := by
        have hcomp := (hright_neg.comp htend_neg).neg; rw [neg_zero] at hcomp
        refine hcomp.congr' (eventually_nhdsWithin_of_forall fun y (hy : y < x) ↦ ?_)
        dsimp only [Function.comp_def, Pi.neg_apply]
        rw [slope_def_field, slope_def_field, complementCosFun_neg hK hbdd y,
          complementCosFun_neg hK hbdd x, dirichletFun_neg y, dirichletFun_neg x]
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hy.ne
        have hne2 : -y + x ≠ 0 := by linarith
        field_simp [hne, hne2]; ring
      rw [← Iio_union_Ioi, nhdsWithin_union]; exact Tendsto.sup hleft hright
    exact hderiv.differentiableAt
  · simp only [hxK, iff_false]; intro hd
    have hmem : x ∈ continuitySet (fun t ↦ complementCosFun K t * dirichletFun t) :=
      mem_continuitySet_iff.mpr hd.continuousAt
    rw [continuitySet_complementCosDirichlet hK hbdd] at hmem; exact hxK hmem

private lemma Icc_middleThird_disjoint_preCantorSet :
    ∀ (n : ℕ) {u v : ℝ} (_hIcc_sub : Set.Icc u v ⊆ preCantorSet n)
      (_hlen : v - u = (1 / 3 : ℝ) ^ n),
      Disjoint
        (Set.Ioo (u + (1 / 3 : ℝ) ^ (n + 1)) (v - (1 / 3 : ℝ) ^ (n + 1)))
        (preCantorSet (n + 1))
  | 0, u, v, hIcc_sub, hlen => by
      have huv : u ≤ v := by rw [pow_zero] at hlen; linarith
      have hu0 : 0 ≤ u := (preCantorSet_zero ▸ hIcc_sub (Set.left_mem_Icc.mpr huv)).1
      have hv1 : v ≤ 1 := (preCantorSet_zero ▸ hIcc_sub (Set.right_mem_Icc.mpr huv)).2
      rw [pow_zero] at hlen
      rw [Set.disjoint_left]; intro y hy hy1; rw [pow_one, Set.mem_Ioo] at hy
      simp only [preCantorSet_succ, preCantorSet_zero,
        Set.mem_union, Set.mem_image, Set.mem_Icc] at hy1
      rcases hy1 with ⟨z, ⟨hz0, hz1⟩, rfl⟩ | ⟨z, ⟨hz0, hz1⟩, rfl⟩ <;>
        linarith [hy.1, hy.2, hu0, hv1, hlen]
  | n + 1, u, v, hIcc_sub, hlen => by
      have huv : u ≤ v := by
        have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
        linarith
      have hvu_le : v - u ≤ 1 / 3 := by
        have hpow : (1 / 3 : ℝ) ^ (n + 1) ≤ (1 / 3 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
        rw [pow_one] at hpow
        linarith only [hlen, hpow]
      have hnot_mid : ∀ w ∈ preCantorSet (n + 1), w ≤ 1 / 3 ∨ 2 / 3 ≤ w := by
        intro w hw; simp only [preCantorSet_succ, Set.mem_union, Set.mem_image] at hw
        rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · exact Or.inl (by linarith [(preCantorSet_subset_Icc_unit n hz).2])
        · exact Or.inr (by linarith [(preCantorSet_subset_Icc_unit n hz).1])
      rw [Set.disjoint_left]; intro y hy hy_mem
      rw [Set.mem_Ioo] at hy
      have hy_mem' : y ∈ preCantorSet (n + 1 + 1) := hy_mem
      rw [preCantorSet_succ] at hy_mem'
      rcases hnot_mid ((u + v) / 2) (hIcc_sub (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)) with
        hle13 | hge23
      · have hv13 : v ≤ 1 / 3 := by
          by_contra hv_gt; push Not at hv_gt
          rcases hnot_mid ((1 / 3 + v) / 2)
              (hIcc_sub (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)) with h1 | h2 <;>
            linarith
        have h3_sub : Set.Icc (3 * u) (3 * v) ⊆ preCantorSet n := by
          intro w hw
          rw [Set.mem_Icc] at hw
          have hw3 : w / 3 ∈ preCantorSet (n + 1) :=
            hIcc_sub (Set.mem_Icc.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩)
          rw [preCantorSet_succ] at hw3
          rcases hw3 with ⟨z, hz, hzw⟩ | ⟨z, hz, hzw⟩
          · obtain rfl : z = w := by linarith
            exact hz
          · linarith [(preCantorSet_subset_Icc_unit n hz).1, hw.2]
        have hlen3 : 3 * v - 3 * u = (1 / 3 : ℝ) ^ n := by
          rw [pow_succ'] at hlen; linarith only [hlen]
        rcases hy_mem' with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · have hz_mem : z ∈ Set.Ioo (3 * u + (1 / 3 : ℝ) ^ (n + 1))
              (3 * v - (1 / 3 : ℝ) ^ (n + 1)) :=
            ⟨by linarith [hy.1, pow_succ' (1 / 3 : ℝ) (n + 1)],
             by linarith [hy.2, pow_succ' (1 / 3 : ℝ) (n + 1)]⟩
          exact Set.disjoint_left.mp (Icc_middleThird_disjoint_preCantorSet n h3_sub hlen3)
            hz_mem hz
        · have hpos : 0 < (1 / 3 : ℝ) ^ (n + 1 + 1) := by positivity
          linarith [hy.2, (preCantorSet_subset_Icc_unit (n + 1) hz).1]
      · have hu23 : 2 / 3 ≤ u := by
          by_contra hu_lt; push Not at hu_lt
          rcases hnot_mid ((u + 2 / 3) / 2)
              (hIcc_sub (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)) with h1 | h2 <;>
            linarith
        have h3_sub : Set.Icc (3 * u - 2) (3 * v - 2) ⊆ preCantorSet n := by
          intro w hw
          rw [Set.mem_Icc] at hw
          have hw3 : (w + 2) / 3 ∈ preCantorSet (n + 1) :=
            hIcc_sub (Set.mem_Icc.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩)
          rw [preCantorSet_succ] at hw3
          rcases hw3 with ⟨z, hz, hzw⟩ | ⟨z, hz, hzw⟩
          · linarith [(preCantorSet_subset_Icc_unit n hz).2, hw.1]
          · obtain rfl : z = w := by linarith
            exact hz
        have hlen3 : (3 * v - 2) - (3 * u - 2) = (1 / 3 : ℝ) ^ n := by
          rw [pow_succ'] at hlen; linarith only [hlen]
        rcases hy_mem' with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · have hpos : 0 < (1 / 3 : ℝ) ^ (n + 1 + 1) := by positivity
          linarith [hy.1, (preCantorSet_subset_Icc_unit (n + 1) hz).2]
        · have hz_mem : z ∈ Set.Ioo ((3 * u - 2) + (1 / 3 : ℝ) ^ (n + 1))
              ((3 * v - 2) - (1 / 3 : ℝ) ^ (n + 1)) :=
            ⟨by linarith [hy.1, pow_succ' (1 / 3 : ℝ) (n + 1)],
             by linarith [hy.2, pow_succ' (1 / 3 : ℝ) (n + 1)]⟩
          exact Set.disjoint_left.mp (Icc_middleThird_disjoint_preCantorSet n h3_sub hlen3)
            hz_mem hz

/-- Periodic-complement Cantor–Dirichlet cosine function using the unamended linear prefactor
$(b - a)$ from Definition 2.12 (`transformedCosFun`). -/
noncomputable def linearCantorCosDirichletFun (x : ℝ) : ℝ := by
  classical
  exact (if x ∈ periodicCantorSetᶜ then
    transformedCosFun (sInf (connectedComponentIn periodicCantorSetᶜ x))
      (sSup (connectedComponentIn periodicCantorSetᶜ x)) x
  else 0) * dirichletFun x

/-- Every $3^{-n}$ belongs to the ternary Cantor set. -/
theorem one_third_pow_mem_cantorSet : ∀ n : ℕ, (1 / 3 : ℝ) ^ n ∈ cantorSet
  | 0 => by simpa using one_mem_cantorSet
  | n + 1 => by
      simp only [cantorSet, Set.mem_iInter]
      rintro (_ | m)
      · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      · exact Or.inl ⟨(1 / 3 : ℝ) ^ n, Set.mem_iInter.mp (one_third_pow_mem_cantorSet n) m,
          by ring⟩

private lemma two_mul_one_third_pow_mem_cantorSet :
    ∀ n : ℕ, 2 * (1 / 3 : ℝ) ^ (n + 1) ∈ cantorSet
  | 0 => by
      simp only [cantorSet, Set.mem_iInter]
      rintro (_ | m)
      · norm_num
      · exact Or.inr ⟨0, Set.mem_iInter.mp zero_mem_cantorSet m, by norm_num⟩
  | n + 1 => by
      have hpow2 : 2 * (1 / 3 : ℝ) ^ (n + 1 + 1) ≤ 1 := by
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
          (by omega : 1 ≤ n + 1 + 1)
        linarith
      simp only [cantorSet, Set.mem_iInter]
      rintro (_ | m)
      · exact ⟨by positivity, hpow2⟩
      · exact Or.inl ⟨2 * (1 / 3 : ℝ) ^ (n + 1),
          Set.mem_iInter.mp (two_mul_one_third_pow_mem_cantorSet n) m, by ring⟩

private lemma Ioo_one_third_pow_subset_periodicCantorSet_compl :
    ∀ n : ℕ, Set.Ioo ((1 / 3 : ℝ) ^ (n + 1)) (2 * (1 / 3 : ℝ) ^ (n + 1)) ⊆ periodicCantorSetᶜ
  | 0 => by convert Ioo_one_third_two_third_subset_periodicCantorSet_compl using 2 <;> norm_num
  | n + 1 => by
      intro y hy
      have hp : 0 < (1 / 3 : ℝ) ^ (n + 1 + 1) := by positivity
      have hp_le : (1 / 3 : ℝ) ^ (n + 1 + 1) ≤ 1 / 9 := by
        calc (1 / 3 : ℝ) ^ (n + 1 + 1) ≤ (1 / 3 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 9 := by norm_num
      have hfl : ⌊y⌋ = 0 := by
        rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp only [Set.mem_compl_iff, mem_periodicCantorSet_iff, hfl, Int.cast_zero, sub_zero]
      intro hyC
      have h3y_C : 3 * y ∈ cantorSet := by
        simp only [cantorSet, Set.mem_iInter]; intro m
        have hm := Set.mem_iInter.mp hyC (m + 1)
        simp only [preCantorSet_succ, Set.mem_union, Set.mem_image] at hm
        rcases hm with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
        · have : 3 * y = z := by linarith
          rwa [this]
        · rw [preCantorSet_eq_iUnion_Icc] at hz
          obtain ⟨⟨k, hk⟩, hzk⟩ := Set.mem_iUnion.mp hz
          have hz0 : 0 ≤ z := (cantorInterval_mem_Icc m hk).1.trans hzk.1
          linarith [hy.2]
      exact Ioo_one_third_pow_subset_periodicCantorSet_compl n
        ⟨by rw [pow_succ] at hy; linarith [hy.1], by rw [pow_succ] at hy; linarith [hy.2]⟩
        (cantorSet_subset_periodicCantorSet h3y_C)

/-- Erratum counterexample: with Definition 2.12's linear prefactor $(b - a)$ in $T^{(2)}_{a,b}$,
the periodic-complement cosine–Dirichlet function is not differentiable at
$0 \in C_{\mathrm{per}}$. -/
theorem not_differentiableAt_linearCantorCosDirichletFun_zero :
    ¬ DifferentiableAt ℝ linearCantorCosDirichletFun 0 := by
  classical
  intro hd
  have h0_per : (0 : ℝ) ∈ periodicCantorSet := by
    simpa using intCast_mem_periodicSet zero_mem_cantorSet 0
  have hf0 : linearCantorCosDirichletFun 0 = 0 := by simp [linearCantorCosDirichletFun, h0_per]
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hslope_w : Tendsto (fun n : ℕ ↦ slope linearCantorCosDirichletFun 0
      (Real.sqrt 2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hirr : Irrational (Real.sqrt 2 / ((n : ℝ) + 1)) := by
      simpa using irrational_rat_add_sqrt2_div 0 n
    dsimp only; rw [slope_def_field, hf0]; dsimp only [linearCantorCosDirichletFun]
    rw [dirichletFun_irrational hirr, mul_zero, sub_zero, zero_div]
  have hwtend : Tendsto (fun n : ℕ ↦ Real.sqrt 2 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sqrt2_div_nat,
      Eventually.of_forall fun n ↦ show (0 : ℝ) < Real.sqrt 2 / ((n : ℝ) + 1) by positivity⟩
  have hL0 : deriv linearCantorCosDirichletFun 0 = 0 :=
    tendsto_nhds_unique ((hsl.mono_left (nhdsWithin_gt_le_ne 0)).comp hwtend) hslope_w
  let q : ℕ → ℚ := fun n ↦ (3 / 2 : ℚ) * (1 / 3 : ℚ) ^ (n + 1)
  have hq_cast : ∀ n : ℕ, (q n : ℝ) = (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := fun n ↦ by simp [q]
  have hslope_q : ∀ n : ℕ, slope linearCantorCosDirichletFun 0 (q n : ℝ) = 4 / 3 := by
    intro n
    set a := (1 / 3 : ℝ) ^ (n + 1)
    set b := 2 * (1 / 3 : ℝ) ^ (n + 1)
    have ha_pos : 0 < a := by positivity
    have hq_eq : (q n : ℝ) = (a + b) / 2 := by rw [hq_cast]; ring
    have hIoo_sub : Set.Ioo a b ⊆ periodicCantorSetᶜ :=
      Ioo_one_third_pow_subset_periodicCantorSet_compl n
    have hq_compl : (q n : ℝ) ∈ periodicCantorSetᶜ := hIoo_sub ⟨by linarith, by linarith⟩
    have ha_per : a ∈ periodicCantorSet :=
      cantorSet_subset_periodicCantorSet (one_third_pow_mem_cantorSet (n + 1))
    have hb_per : b ∈ periodicCantorSet :=
      cantorSet_subset_periodicCantorSet (two_mul_one_third_pow_mem_cantorSet n)
    have hcomp : connectedComponentIn periodicCantorSetᶜ (q n : ℝ) = Set.Ioo a b := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hord :=
          (isPreconnected_connectedComponentIn (F := periodicCantorSetᶜ)
            (x := (q n : ℝ))).ordConnected
        have hsub := connectedComponentIn_subset periodicCantorSetᶜ (q n : ℝ)
        have hqC := mem_connectedComponentIn hq_compl
        refine ⟨?_, ?_⟩
        · by_contra hle; push Not at hle; exact hsub (hord.out hz hqC ⟨hle, by linarith⟩) ha_per
        · by_contra hge; push Not at hge; exact hsub (hord.out hqC hz ⟨by linarith, hge⟩) hb_per
      · rw [← connectedComponentIn_eq (mem_connectedComponentIn hq_compl)]
        exact isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hIoo_sub hz
    have hinf : sInf (connectedComponentIn periodicCantorSetᶜ (q n : ℝ)) = a := by
      rw [hcomp]; exact csInf_Ioo (by linarith)
    have hsup : sSup (connectedComponentIn periodicCantorSetᶜ (q n : ℝ)) = b := by
      rw [hcomp]; exact csSup_Ioo (by linarith)
    have hba : b - a = (1 / 3 : ℝ) ^ (n + 1) := by dsimp only [a, b]; ring
    have hq_mem_Icc : (q n : ℝ) ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    rw [slope_def_field, hf0, sub_zero, sub_zero]
    simp only [linearCantorCosDirichletFun, hq_compl, ↓reduceIte, hinf, hsup, dirichletFun_rat,
      mul_one, transformedCosFun_apply, Set.indicator_of_mem hq_mem_Icc]
    have harg : 2 * Real.pi * (((q n : ℝ) - a) / (b - a)) = Real.pi := by
      rw [hq_eq]; field_simp [(by linarith : b - a ≠ 0)]; ring
    rw [harg, Real.cos_pi, hq_cast, hba]; field_simp [ha_pos.ne']; ring
  have hqtend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ show (0 : ℝ) < (q n : ℝ) by rw [hq_cast]; positivity⟩
    have hpow : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) atTop
        (𝓝 ((3 / 2 : ℝ) * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 3)
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (3 / 2 : ℝ)
    rw [mul_zero] at hpow
    exact hpow.congr fun n ↦ (hq_cast n).symm
  have hL43 : deriv linearCantorCosDirichletFun 0 = 4 / 3 :=
    tendsto_nhds_unique ((hsl.mono_left (nhdsWithin_gt_le_ne 0)).comp hqtend)
      (tendsto_const_nhds.congr fun n ↦ (hslope_q n).symm)
  linarith

/-- The repaired periodic-complement Cantor–Dirichlet tent function
$f_C(x) = \bigl(\sum_{(u,v) \subset C_{\mathrm{per}}^c} T^{(1)}_{u,v}(x)\bigr) D(x)$
(Table 3, Row 7). -/
noncomputable def cantorTentDirichletFun (x : ℝ) : ℝ :=
  complementTentFun periodicCantorSet x * dirichletFun x

/-- The repaired periodic-complement Cantor–Dirichlet cosine function
$g_C(x) = \bigl(\sum_{(u,v) \subset C_{\mathrm{per}}^c} \widetilde{T}^{(2)}_{u,v}(x)\bigr) D(x)$
(Table 3, Row 10). -/
noncomputable def cantorCosDirichletFun (x : ℝ) : ℝ :=
  complementCosFun periodicCantorSet x * dirichletFun x

private lemma periodicSet_bdd {A : Set ℝ} (h0 : (0 : ℝ) ∈ A) :
    ∀ x : ℝ, (∃ l ≤ x, l ∈ periodicSet A) ∧ (∃ u ≥ x, u ∈ periodicSet A) := by
  intro x
  refine ⟨⟨(⌊x⌋ : ℝ), Int.floor_le x, intCast_mem_periodicSet h0 ⌊x⌋⟩,
    ⟨((⌊x⌋ + 1 : ℤ) : ℝ), ?_, intCast_mem_periodicSet h0 (⌊x⌋ + 1)⟩⟩
  have hlt := Int.lt_floor_add_one x; push_cast; linarith

private lemma periodicCantorSet_compl_diam_le_one {x : ℝ} (hx : x ∈ periodicCantorSetᶜ) :
    sSup (connectedComponentIn periodicCantorSetᶜ x) -
      sInf (connectedComponentIn periodicCantorSetᶜ x) ≤ 1 := by
  obtain ⟨hC_eq, _, _, _, _⟩ := connectedComponentIn_compl_eq_Ioo
    isClosed_periodicCantorSet (periodicSet_bdd zero_mem_cantorSet) hx
  have hne : (connectedComponentIn periodicCantorSetᶜ x).Nonempty :=
    ⟨x, mem_connectedComponentIn hx⟩
  have hBddB : BddBelow (connectedComponentIn periodicCantorSetᶜ x) := by
    rw [hC_eq]; exact bddBelow_Ioo
  have hBddA : BddAbove (connectedComponentIn periodicCantorSetᶜ x) := by
    rw [hC_eq]; exact bddAbove_Ioo
  have hnot_int : ∀ k : ℤ, x ≠ (k : ℝ) := by
    rintro k rfl; exact hx (intCast_mem_periodicSet zero_mem_cantorSet k)
  have hfl_lt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hnot_int ⌊x⌋).symm
  have hceil_gt : x < ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one x
  have hsub := connectedComponentIn_subset periodicCantorSetᶜ x
  have hord :=
    (isPreconnected_connectedComponentIn (F := periodicCantorSetᶜ) (x := x)).ordConnected
  have hfl_le : (⌊x⌋ : ℝ) ≤ sInf (connectedComponentIn periodicCantorSetᶜ x) := by
    refine le_csInf hne fun y hy ↦ ?_
    by_contra hlt; push Not at hlt
    exact hsub (hord.out hy (mem_connectedComponentIn hx) ⟨hlt.le, hfl_lt.le⟩)
      (intCast_mem_periodicSet zero_mem_cantorSet ⌊x⌋)
  have hceil_ge : sSup (connectedComponentIn periodicCantorSetᶜ x) ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) := by
    refine csSup_le hne fun y hy ↦ ?_
    by_contra hgt; push Not at hgt
    exact hsub (hord.out (mem_connectedComponentIn hx) hy ⟨hceil_gt.le, hgt.le⟩)
      (intCast_mem_periodicSet zero_mem_cantorSet (⌊x⌋ + 1))
  push_cast at hceil_ge
  linarith

/-- `cantorTentDirichletFun` is nonnegative everywhere. -/
theorem cantorTentDirichletFun_nonneg (x : ℝ) : 0 ≤ cantorTentDirichletFun x :=
  mul_nonneg (complementTentFun_nonneg _ _) (dirichletFun_nonneg _)

/-- `cantorTentDirichletFun` is bounded above by `1` everywhere. -/
theorem cantorTentDirichletFun_le_one (x : ℝ) : cantorTentDirichletFun x ≤ 1 := by
  classical
  have h1 : complementTentFun periodicCantorSet x ≤ 1 := by
    simp only [complementTentFun]
    split_ifs with hx
    · obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo
        isClosed_periodicCantorSet (periodicSet_bdd zero_mem_cantorSet) hx
      have hdiam := periodicCantorSet_compl_diam_le_one hx
      have htri := triangularFun_le (ha_lt.trans hb_gt).le x
      have hsqrt : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg 3]
    · exact zero_le_one
  calc cantorTentDirichletFun x
    _ = complementTentFun periodicCantorSet x * dirichletFun x := rfl
    _ ≤ complementTentFun periodicCantorSet x * 1 :=
        mul_le_mul_of_nonneg_left (dirichletFun_le_one x) (complementTentFun_nonneg _ _)
    _ ≤ 1 := by linarith

/-- `cantorCosDirichletFun` is nonnegative everywhere. -/
theorem cantorCosDirichletFun_nonneg (x : ℝ) : 0 ≤ cantorCosDirichletFun x :=
  mul_nonneg (complementCosFun_nonneg _ _) (dirichletFun_nonneg _)

/-- `cantorCosDirichletFun` is bounded above by `2` everywhere. -/
theorem cantorCosDirichletFun_le_two (x : ℝ) : cantorCosDirichletFun x ≤ 2 := by
  classical
  have h1 : complementCosFun periodicCantorSet x ≤ 2 := by
    simp only [complementCosFun]
    split_ifs with hx
    · obtain ⟨_, ha_lt, hb_gt, _, _⟩ := connectedComponentIn_compl_eq_Ioo
        isClosed_periodicCantorSet (periodicSet_bdd zero_mem_cantorSet) hx
      have hdiam := periodicCantorSet_compl_diam_le_one hx
      set a := sInf (connectedComponentIn periodicCantorSetᶜ x)
      set b := sSup (connectedComponentIn periodicCantorSetᶜ x)
      rw [repairedTransformedCosFun_apply]
      by_cases hx_mem : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx_mem]
        have hcos : 1 - Real.cos (2 * Real.pi * ((x - a) / (b - a))) ≤ 2 := by
          linarith [Real.neg_one_le_cos (2 * Real.pi * ((x - a) / (b - a)))]
        have hba0 : 0 ≤ b - a := sub_nonneg.mpr (ha_lt.trans hb_gt).le
        nlinarith
      · rw [Set.indicator_of_notMem hx_mem]; norm_num
    · norm_num
  calc cantorCosDirichletFun x
    _ = complementCosFun periodicCantorSet x * dirichletFun x := rfl
    _ ≤ complementCosFun periodicCantorSet x * 1 :=
        mul_le_mul_of_nonneg_left (dirichletFun_le_one x) (complementCosFun_nonneg _ _)
    _ ≤ 2 := by linarith

/-- The continuity set of `cantorTentDirichletFun` is `periodicCantorSet`
($C_{f_C} = C_{\mathrm{per}}$). -/
theorem continuitySet_cantorTentDirichletFun :
    continuitySet cantorTentDirichletFun = periodicCantorSet :=
  continuitySet_complementTentDirichlet isClosed_periodicCantorSet
    (periodicSet_bdd zero_mem_cantorSet)

/-- `cantorTentDirichletFun` is nowhere differentiable on $\mathbb{R}$ ($D_{f_C} = \emptyset$). -/
theorem differentiabilitySet_cantorTentDirichletFun :
    differentiabilitySet cantorTentDirichletFun = ∅ := by
  classical
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_empty_iff_false, iff_false]
  intro hd
  by_cases hxK : x ∈ periodicCantorSet
  · have hx0 : cantorTentDirichletFun x = 0 := by
      simp [cantorTentDirichletFun, complementTentFun, hxK]
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    choose w hw_irr hw1 hw2 using fun n : ℕ ↦
      exists_irrational_btwn (lt_add_of_pos_right x (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have htend_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hwtend : Tendsto w atTop (𝓝[>] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ ↦ x) (h := fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add htend_inv)
        (fun n ↦ (hw1 n).le) (fun n ↦ (hw2 n).le), Eventually.of_forall hw1⟩
    have hslope_w : Tendsto (fun n : ℕ ↦ slope cantorTentDirichletFun x (w n)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only; rw [slope_def_field, hx0]; dsimp only [cantorTentDirichletFun]
      rw [dirichletFun_irrational (hw_irr n), mul_zero, sub_zero, zero_div]
    have hL0 : deriv cantorTentDirichletFun x = 0 :=
      tendsto_nhds_unique ((hsl.mono_left (nhdsWithin_gt_le_ne x)).comp hwtend) hslope_w
    let k : ℤ := ⌊x⌋
    have hex_q : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ≠ x ∧ |(q : ℝ) - x| ≤ (1 / 3 : ℝ) ^ (n + 1) ∧
        Real.sqrt 3 / 9 ≤ |slope cantorTentDirichletFun x (q : ℝ)| := by
      intro n
      have hmem_u : ∃ j : Fin (2 ^ (n + 1)),
          x - (k : ℝ) ∈ Set.Icc (cantorIntervalLeft (n + 1) j) (cantorIntervalRight (n + 1) j) :=
        Set.mem_iUnion.mp (preCantorSet_eq_iUnion_Icc (n + 1) ▸
          Set.iInter_subset preCantorSet (n + 1) (mem_periodicCantorSet_iff.mp hxK))
      obtain ⟨⟨j, hj⟩, hxj⟩ := hmem_u
      rw [Set.mem_Icc] at hxj
      set u := cantorIntervalLeft (n + 1) j
      set v := cantorIntervalRight (n + 1) j
      obtain ⟨hu0, hv1⟩ := cantorInterval_mem_Icc (n + 1) hj
      change 0 ≤ u at hu0; change v ≤ 1 at hv1
      have hlen : v - u = (1 / 3 : ℝ) ^ (n + 1) := cantorIntervalRight_sub_left (n + 1) hj
      let p3 : ℝ := (1 / 3 : ℝ) ^ (n + 3)
      have hp3_pos : 0 < p3 := by positivity
      have hp2 : (1 / 3 : ℝ) ^ (n + 2) = 3 * p3 := by dsimp only [p3]; rw [pow_succ]; ring
      have hp1 : (1 / 3 : ℝ) ^ (n + 1) = 9 * p3 := by
        dsimp only [p3]; rw [pow_succ, pow_succ]; ring
      let J' := Set.Ioo ((k : ℝ) + u + 3 * p3) ((k : ℝ) + v - 3 * p3)
      have hJ'_sub : J' ⊆ periodicCantorSetᶜ := by
        intro y hy
        rw [Set.mem_Ioo] at hy
        have hfl : ⌊y⌋ = k := by
          rw [Int.floor_eq_iff]; constructor <;> linarith [hy.1, hy.2, hu0, hv1, hp3_pos]
        simp only [Set.mem_compl_iff, mem_periodicCantorSet_iff, hfl]
        intro hyC
        have huv_sub : Set.Icc u v ⊆ preCantorSet (n + 1) := by
          rw [preCantorSet_eq_iUnion_Icc]; exact Set.subset_iUnion_of_subset ⟨j, hj⟩ Subset.rfl
        exact Set.disjoint_left.mp (Icc_middleThird_disjoint_preCantorSet (n + 1) huv_sub hlen)
          ⟨by linarith [hy.1, hp2], by linarith [hy.2, hp2]⟩ (Set.iInter_subset _ (n + 2) hyC)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show (k : ℝ) + u + 4 * p3 < (k : ℝ) + v - 4 * p3 by linarith)
      have hq_J' : (q : ℝ) ∈ J' := ⟨by linarith, by linarith⟩
      have hq_compl : (q : ℝ) ∈ periodicCantorSetᶜ := hJ'_sub hq_J'
      have hqx_ne : (q : ℝ) ≠ x := fun h ↦ hq_compl (h ▸ hxK)
      have hqx_dist : |(q : ℝ) - x| ≤ (1 / 3 : ℝ) ^ (n + 1) := by
        rw [abs_le]; constructor <;> linarith [hxj.1, hxj.2, hp3_pos]
      obtain ⟨_, ha_lt, hb_gt, haK, hbK⟩ := connectedComponentIn_compl_eq_Ioo
        isClosed_periodicCantorSet (periodicSet_bdd zero_mem_cantorSet) hq_compl
      set a := sInf (connectedComponentIn periodicCantorSetᶜ (q : ℝ))
      set b := sSup (connectedComponentIn periodicCantorSetᶜ (q : ℝ))
      have ha_le : a ≤ (k : ℝ) + u + 3 * p3 := by
        by_contra hlt; push Not at hlt; exact hJ'_sub ⟨by linarith, by linarith [hq_J'.2]⟩ haK
      have hb_ge : (k : ℝ) + v - 3 * p3 ≤ b := by
        by_contra hlt; push Not at hlt; exact hJ'_sub ⟨by linarith [hq_J'.1], by linarith⟩ hbK
      have hval : Real.sqrt 3 * p3 ≤ cantorTentDirichletFun (q : ℝ) := by
        have hcomp_q := complementTentFun_eq_on_component isClosed_periodicCantorSet
          (periodicSet_bdd zero_mem_cantorSet) hq_compl (q : ℝ) ⟨ha_lt, hb_gt⟩
        dsimp only [cantorTentDirichletFun]
        rw [dirichletFun_rat, mul_one, hcomp_q, triangularFun_apply,
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha_lt.le, hb_gt.le⟩)]
        have habs : |(q : ℝ) - (b + a) / 2| ≤ (b - a) / 2 - p3 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [Real.sqrt_nonneg 3]
      refine ⟨q, hqx_ne, hqx_dist, ?_⟩
      have hnonneg_q : 0 ≤ cantorTentDirichletFun (q : ℝ) :=
        mul_nonneg (complementTentFun_nonneg _ _) (dirichletFun_nonneg _)
      rw [slope_def_field, hx0, sub_zero, abs_div, abs_of_nonneg hnonneg_q,
        div_le_div_iff₀ (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hqx_ne))]
      nlinarith [Real.sqrt_nonneg 3]
    choose q hq_ne hq_dist hq_slope using hex_q
    have hqtend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[≠] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, Eventually.of_forall hq_ne⟩
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 3) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ)) tendsto_const_nhds hpow
        (fun _ ↦ dist_nonneg) (fun n ↦ by simpa [Real.dist_eq] using hq_dist n)
    have hlim0 : Tendsto (fun n : ℕ ↦ |slope cantorTentDirichletFun x (q n : ℝ)|) atTop (𝓝 0) := by
      simpa [hL0] using (hsl.comp hqtend).norm
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 9 := by positivity
    linarith [ge_of_tendsto' hlim0 hq_slope]
  · have hmem : x ∈ continuitySet cantorTentDirichletFun :=
      mem_continuitySet_iff.mpr hd.continuousAt
    rw [continuitySet_cantorTentDirichletFun] at hmem; exact hxK hmem

/-- The continuity set of `cantorCosDirichletFun` is `periodicCantorSet`
($C_{g_C} = C_{\mathrm{per}}$). -/
theorem continuitySet_cantorCosDirichletFun :
    continuitySet cantorCosDirichletFun = periodicCantorSet :=
  continuitySet_complementCosDirichlet isClosed_periodicCantorSet
    (periodicSet_bdd zero_mem_cantorSet)

/-- The differentiability set of `cantorCosDirichletFun` is `periodicCantorSet`
($D_{g_C} = C_{\mathrm{per}}$). -/
theorem differentiabilitySet_cantorCosDirichletFun :
    differentiabilitySet cantorCosDirichletFun = periodicCantorSet :=
  differentiabilitySet_complementCosDirichlet isClosed_periodicCantorSet
    (periodicSet_bdd zero_mem_cantorSet)

end Papers.arxiv_2308_06297
