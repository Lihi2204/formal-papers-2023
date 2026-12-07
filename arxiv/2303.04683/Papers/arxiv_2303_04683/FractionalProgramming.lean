module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v2), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2303_04683.EpigraphAndKKT

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Programming via Parametric Convex Optimization (§6 & Appendix F)

Formalizes Section 6 and Appendix F (`\label{secfractionalprogramming}`,
Eqs. A.53–A.55) of `arXiv:2303.04683v2`:
* `MinSumOfRatiosProgram`: Appendix F Problems $\mathbb{P}_4, \mathbb{P}_5,
  \mathbb{P}_6(\bm{\alpha}, \bm{\beta})$, `isGlobalMinP4_iff_isGlobalMinP5`, `convex_feasibleSet`,
  `convexOn_objP6`, and `isGlobalMinP6_of_isGlobalMinP5`.
* `SumOfRatiosProgram`: Section 6 maximization counterpart, `toMinSumOfRatiosProgram`,
  `isGlobalOptP4_iff_isGlobalOptP5`, `concaveOn_objP6`, and `isGlobalOptP6_of_isGlobalOptP5`.
* `FDMANetwork.toSumOfRatiosProgram` & `FDMANetwork.toMinSumOfRatiosProgram`: concrete realizations
  of Problem $\mathbb{P}_1$ with `↔` equivalences to `IsFeasibleP1` and `IsGlobalOptP1`.

## Main declarations

* `Papers.arxiv_2303_04683.MinSumOfRatiosProgram`, `SumOfRatiosProgram`
* `Papers.arxiv_2303_04683.MinSumOfRatiosProgram.isGlobalMinP4_iff_isGlobalMinP5`,
  `MinSumOfRatiosProgram.convexOn_objP6`, `MinSumOfRatiosProgram.isGlobalMinP6_of_isGlobalMinP5`
* `Papers.arxiv_2303_04683.SumOfRatiosProgram.isGlobalOptP4_iff_isGlobalOptP5`,
  `SumOfRatiosProgram.concaveOn_objP6`, `SumOfRatiosProgram.isGlobalOptP6_of_isGlobalOptP5`
* `Papers.arxiv_2303_04683.FDMANetwork.toSumOfRatiosProgram`,
  `FDMANetwork.toMinSumOfRatiosProgram`

## Source correspondence

* Section 6: `SumOfRatiosProgram`,
  `SumOfRatiosProgram.toMinSumOfRatiosProgram`,
  `SumOfRatiosProgram.isGlobalOptP4_iff_isGlobalOptP5`, `SumOfRatiosProgram.concaveOn_objP6`,
  `SumOfRatiosProgram.isGlobalOptP6_of_isGlobalOptP5`, `FDMANetwork.toSumOfRatiosProgram`.
* Appendix F (`\label{secfractionalprogramming}`, Eqs. `\ref{problem:4}`–`\ref{problem:6}`):
  `MinSumOfRatiosProgram`, `MinSumOfRatiosProgram.isGlobalMinP4_iff_isGlobalMinP5`,
  `MinSumOfRatiosProgram.convex_feasibleSet`, `MinSumOfRatiosProgram.convexOn_objP6`,
  `MinSumOfRatiosProgram.isGlobalMinP6_of_isGlobalMinP5`, `FDMANetwork.toMinSumOfRatiosProgram`.

## Formalization Notes
None in this module ($\mathbb{P}_4 \leftrightarrow \mathbb{P}_5$ needs only $B_n > 0$; $A_n \ge 0$
is used only when $B_n$ is concave rather than affine).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. Affine Maps and One-Dimensional Convex Right-Hand Limits -/

private lemma tendsto_sum_finset {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_sum_finset {E ι : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι)
    {S : Set E} (hS : Convex ℝ S) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | insert i t hit ih =>
    exact ((hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun x _ ↦ by
        simp [Finset.sum_insert hit]

private lemma concaveOn_sum_finset {E ι : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι)
    {S : Set E} (hS : Convex ℝ S) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) :=
  (convexOn_sum_finset s hS (f := fun i x ↦ -f i x) fun i hi ↦ (hf i hi).neg).neg.congr
    fun _ _ ↦ by simp [Finset.sum_neg_distrib]

/-- Any affine map $f : E \to_{\mathrm{aff}} \mathbb{R}$ is convex on every convex set
$S \subseteq E$. -/
theorem convexOn_of_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {S : Set E} (hS : Convex ℝ S) : ConvexOn ℝ S f :=
  ((f.linear.convexOn hS).add_const (f 0)).congr fun x _ ↦ by
    simpa [vadd_eq_add] using (f.map_vadd 0 x).symm

/-- Any affine map $f : E \to_{\mathrm{aff}} \mathbb{R}$ is concave on every convex set
$S \subseteq E$. -/
theorem concaveOn_of_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {S : Set E} (hS : Convex ℝ S) : ConcaveOn ℝ S f :=
  ((f.linear.concaveOn hS).add_const (f 0)).congr fun x _ ↦ by
    simpa [vadd_eq_add] using (f.map_vadd 0 x).symm

private lemma convexOn_Icc_comp_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) {x₀ x₁ : E} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ f ((1 - t) • x₀ + t • x₁)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x₀ + t • x₁ ∈ S := fun t ht ↦
    hf.1 hx₀ hx₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
  have hseg : (1 - (a • s + b • t)) • x₀ + (a • s + b • t) • x₁ =
      a • ((1 - s) • x₀ + s • x₁) + b • ((1 - t) • x₀ + t • x₁) := by
    have h1 : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by linear_combination -hab
    simp only [smul_eq_mul, h1, add_smul, smul_add, mul_smul]; abel
  dsimp only; rw [hseg]
  exact hf.2 (hmem s hs) (hmem t ht) ha hb hab

private lemma exists_tendsto_nhdsGT_le_of_convexOn_Icc {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) :
    ∃ M : ℝ, M ≤ f 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 M) := by
  let q : ℝ → ℝ := fun t ↦ (f t - f 1) / (1 - t)
  have hq_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t < 1 → q t ≤ q s := by
    intro s t hs0 hst ht1_lt
    have hs1 : 0 < 1 - s := by linarith
    have ht1 : 0 < 1 - t := by linarith
    let a : ℝ := (1 - t) / (1 - s)
    let b : ℝ := (t - s) / (1 - s)
    have ha : 0 ≤ a := div_nonneg ht1.le hs1.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hst) hs1.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hs1.ne']; ring
    have hcomb : a • s + b • (1 : ℝ) = t := by
      simp only [a, b, smul_eq_mul]; field_simp [hs1.ne']; ring
    have hconv := hf.2 ⟨hs0, by linarith⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
    have hsub : f t - f 1 ≤ (1 - t) / (1 - s) * (f s - f 1) := by
      have hstep : a * f s + b * f 1 - f 1 = (1 - t) / (1 - s) * (f s - f 1) := by
        simp only [a, b]; field_simp [hs1.ne']; ring
      linarith
    simp only [q]; rw [div_le_iff₀ ht1]
    calc f t - f 1 ≤ (1 - t) / (1 - s) * (f s - f 1) := hsub
      _ = (f s - f 1) / (1 - s) * (1 - t) := by ring
  let A : Set ℝ := q '' Ioo (0 : ℝ) 1
  have hA_ne : A.Nonempty := ⟨q (1 / 2), 1 / 2, by norm_num, rfl⟩
  have hA_bdd : BddAbove A := ⟨q 0, by rintro _ ⟨t, ht, rfl⟩; exact hq_anti le_rfl ht.1.le ht.2⟩
  let S : ℝ := sSup A
  have hS_le : S ≤ f 0 - f 1 :=
    csSup_le hA_ne (by rintro _ ⟨t, ht, rfl⟩; simpa [q] using hq_anti le_rfl ht.1.le ht.2)
  have hq_tend : Tendsto q (𝓝[>] 0) (𝓝 S) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hA_ne (by linarith : S - ε < S)
    refine ⟨t₀, ht₀.1, fun t ht_pos ht_dist ↦ ?_⟩
    have ht0_pos : 0 < t := mem_Ioi.mp ht_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0_pos] at ht_dist
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0_pos, ht_dist.trans ht₀.2⟩
    have hle1 : q t₀ ≤ q t := hq_anti ht_mem.1.le ht_dist.le ht₀.2
    have hle2 : q t ≤ S := le_csSup hA_bdd ⟨t, ht_mem, rfl⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  refine ⟨f 1 + S, by linarith, ?_⟩
  have ht_sub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  have hg_tend := tendsto_const_nhds (x := f 1).add (ht_sub.mul hq_tend)
  rw [sub_zero, one_mul] at hg_tend
  refine hg_tend.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  simp only [q]; rw [mul_div_cancel₀ _ (by linarith [ht.2] : 1 - t ≠ 0)]; ring

private lemma exists_tendsto_nhdsGT_le_comp_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) {x₀ x₁ : E} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) :
    ∃ M : ℝ, M ≤ f x₀ ∧ Tendsto (fun t : ℝ ↦ f ((1 - t) • x₀ + t • x₁)) (𝓝[>] 0) (𝓝 M) := by
  obtain ⟨M, hM, ht⟩ := exists_tendsto_nhdsGT_le_of_convexOn_Icc
    (convexOn_Icc_comp_segment hf hx₀ hx₁)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hM
  exact ⟨M, hM, ht⟩

private lemma exists_tendsto_nhdsGT_ge_comp_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {g : E → ℝ} (hg : ConcaveOn ℝ S g) {x₀ x₁ : E} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) :
    ∃ L : ℝ, g x₀ ≤ L ∧ Tendsto (fun t : ℝ ↦ g ((1 - t) • x₀ + t • x₁)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨M, hM, ht⟩ := exists_tendsto_nhdsGT_le_comp_segment hg.neg hx₀ hx₁
  simp only [Pi.neg_apply] at hM
  exact ⟨-M, by linarith, ht.neg.congr fun _ ↦ neg_neg _⟩

/-! ### 2. Minimization Sum-of-Ratios Program (`MinSumOfRatiosProgram`, Appendix F) -/

/-- General minimization sum-of-ratios fractional program $\mathbb{P}_4$ (Appendix F, Eq. A.53
`\label{problem:4}`): minimize $C(x) + \sum_{n=1}^N \frac{A_n(x)}{B_n(x)}$ over $x \in E$ subject
to $x \in \mathrm{domain}$, $g_m(x) \le 0$ ($m \in \mathrm{Fin}\ M$), and $h_\ell(x) = 0$
($\ell \in \mathrm{Fin}\ L$). -/
@[ext]
structure MinSumOfRatiosProgram (E : Type*) (N M L : ℕ) where
  /-- Ambient domain $S \subseteq E$ of the decision variable. -/
  domain : Set E
  /-- Additive base objective term $C : E \to \mathbb{R}$. -/
  baseObj : E → ℝ
  /-- Numerator functions $A_n : E \to \mathbb{R}$ ($n \in \mathrm{Fin}\ N$). -/
  num : Fin N → E → ℝ
  /-- Denominator functions $B_n : E \to \mathbb{R}$ ($n \in \mathrm{Fin}\ N$). -/
  den : Fin N → E → ℝ
  /-- Inequality constraint functions $g_m : E \to \mathbb{R}$ enforcing $g_m(x) \le 0$. -/
  ineq : Fin M → E → ℝ
  /-- Equality constraint functions $h_\ell : E \to \mathbb{R}$ enforcing $h_\ell(x) = 0$. -/
  eqCon : Fin L → E → ℝ

namespace MinSumOfRatiosProgram

variable {E : Type*} {N M L : ℕ}

/-- Feasibility of $x \in E$ for Problems $\mathbb{P}_4$ and
$\mathbb{P}_6(\bm{\alpha}, \bm{\beta})$ (Eqs. A.53a–A.53b and A.55a–A.55b). -/
def IsFeasible (prog : MinSumOfRatiosProgram E N M L) (x : E) : Prop :=
  x ∈ prog.domain ∧ (∀ m : Fin M, prog.ineq m x ≤ 0) ∧ (∀ l : Fin L, prog.eqCon l x = 0)
theorem isFeasible_def (prog : MinSumOfRatiosProgram E N M L) (x : E) :
    prog.IsFeasible x =
      (x ∈ prog.domain ∧ (∀ m : Fin M, prog.ineq m x ≤ 0) ∧ (∀ l : Fin L, prog.eqCon l x = 0)) :=
  rfl
@[simp, grind =]
theorem isFeasible_iff (prog : MinSumOfRatiosProgram E N M L) (x : E) :
    prog.IsFeasible x ↔
      x ∈ prog.domain ∧ (∀ m : Fin M, prog.ineq m x ≤ 0) ∧ (∀ l : Fin L, prog.eqCon l x = 0) :=
  Iff.rfl

/-- The feasible set $\{x \in E \mid \mathrm{prog.IsFeasible}\ x\}$. -/
def feasibleSet (prog : MinSumOfRatiosProgram E N M L) : Set E := {x | prog.IsFeasible x}
theorem feasibleSet_def (prog : MinSumOfRatiosProgram E N M L) :
    prog.feasibleSet = {x | prog.IsFeasible x} := rfl

/-- Standing strict positivity $B_n(x) > 0$ of all denominators on `prog.feasibleSet`
(Appendix F, line 4027). -/
def DenPosOnFeasible (prog : MinSumOfRatiosProgram E N M L) : Prop :=
  ∀ ⦃x : E⦄, x ∈ prog.feasibleSet → ∀ n : Fin N, 0 < prog.den n x
theorem denPosOnFeasible_def (prog : MinSumOfRatiosProgram E N M L) :
    prog.DenPosOnFeasible = (∀ ⦃x : E⦄, x ∈ prog.feasibleSet → ∀ n : Fin N, 0 < prog.den n x) :=
  rfl
@[simp, grind =]
theorem denPosOnFeasible_iff (prog : MinSumOfRatiosProgram E N M L) :
    prog.DenPosOnFeasible ↔ ∀ ⦃x : E⦄, x ∈ prog.feasibleSet → ∀ n : Fin N, 0 < prog.den n x :=
  Iff.rfl

/-- Objective function $C(x) + \sum_{n=1}^N \frac{A_n(x)}{B_n(x)}$ of Problem $\mathbb{P}_4$
(Appendix F, Eq. A.53 `\label{problem:4}`). -/
def objP4 (prog : MinSumOfRatiosProgram E N M L) (x : E) : ℝ :=
  prog.baseObj x + ∑ n : Fin N, prog.num n x / prog.den n x
theorem objP4_def (prog : MinSumOfRatiosProgram E N M L) (x : E) :
    prog.objP4 x = prog.baseObj x + ∑ n : Fin N, prog.num n x / prog.den n x := rfl

/-- Global optimality (minimization) of $x^*$ for Problem $\mathbb{P}_4$. -/
def IsGlobalMinP4 (prog : MinSumOfRatiosProgram E N M L) (x : E) : Prop :=
  prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP4 x ≤ prog.objP4 x'
theorem isGlobalMinP4_def (prog : MinSumOfRatiosProgram E N M L) (x : E) :
    prog.IsGlobalMinP4 x =
      (prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP4 x ≤ prog.objP4 x') := rfl
@[simp, grind =]
theorem isGlobalMinP4_iff (prog : MinSumOfRatiosProgram E N M L) (x : E) :
    prog.IsGlobalMinP4 x ↔
      prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP4 x ≤ prog.objP4 x' := Iff.rfl

/-- Optimal epigraph variable $\alpha_n^*(x) := \frac{A_n(x)}{B_n(x)}$ (Appendix F, line 4036). -/
def optimalAlpha (prog : MinSumOfRatiosProgram E N M L) (x : E) (n : Fin N) : ℝ :=
  prog.num n x / prog.den n x
theorem optimalAlpha_def (prog : MinSumOfRatiosProgram E N M L) (x : E) (n : Fin N) :
    prog.optimalAlpha x n = prog.num n x / prog.den n x := rfl

/-- Optimal parametric weight $\beta_n^*(x) := \frac{1}{B_n(x)}$ (Appendix F, Eq. A.55). -/
def optimalBeta (prog : MinSumOfRatiosProgram E N M L) (x : E) (n : Fin N) : ℝ :=
  1 / prog.den n x
theorem optimalBeta_def (prog : MinSumOfRatiosProgram E N M L) (x : E) (n : Fin N) :
    prog.optimalBeta x n = 1 / prog.den n x := rfl

/-- Strict positivity $\beta_n^*(x) > 0$ on `prog.feasibleSet` under `prog.DenPosOnFeasible`. -/
theorem optimalBeta_pos (prog : MinSumOfRatiosProgram E N M L) (hden : prog.DenPosOnFeasible)
    {x : E} (hx : prog.IsFeasible x) (n : Fin N) : 0 < prog.optimalBeta x n :=
  one_div_pos.mpr (hden hx n)

/-- Feasibility of $(x, \bm{\alpha})$ for epigraph Problem $\mathbb{P}_5$ (Eq. A.54
`\label{problem:5}`): $x$ is feasible and $A_n(x) - \alpha_n B_n(x) \le 0$ for all $n$. -/
def IsFeasibleP5 (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) : Prop :=
  prog.IsFeasible x ∧ ∀ n : Fin N, prog.num n x - α n * prog.den n x ≤ 0
theorem isFeasibleP5_def (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsFeasibleP5 x α =
      (prog.IsFeasible x ∧ ∀ n : Fin N, prog.num n x - α n * prog.den n x ≤ 0) := rfl
@[simp, grind =]
theorem isFeasibleP5_iff (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsFeasibleP5 x α ↔
      prog.IsFeasible x ∧ ∀ n : Fin N, prog.num n x - α n * prog.den n x ≤ 0 := Iff.rfl

/-- Objective function $C(x) + \sum_{n=1}^N \alpha_n$ of epigraph Problem $\mathbb{P}_5$
(Eq. A.54 `\label{problem:5}`). -/
def objP5 (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) : ℝ :=
  prog.baseObj x + ∑ n : Fin N, α n
theorem objP5_def (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.objP5 x α = prog.baseObj x + ∑ n : Fin N, α n := rfl

/-- Global optimality (minimization) of $(x^*, \bm{\alpha}^*)$ for Problem $\mathbb{P}_5$. -/
def IsGlobalMinP5 (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) : Prop :=
  prog.IsFeasibleP5 x α ∧
    ∀ (x' : E) (α' : Fin N → ℝ), prog.IsFeasibleP5 x' α' → prog.objP5 x α ≤ prog.objP5 x' α'
theorem isGlobalMinP5_def (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsGlobalMinP5 x α =
      (prog.IsFeasibleP5 x α ∧
        ∀ (x' : E) (α' : Fin N → ℝ),
          prog.IsFeasibleP5 x' α' → prog.objP5 x α ≤ prog.objP5 x' α') := rfl
@[simp, grind =]
theorem isGlobalMinP5_iff (prog : MinSumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsGlobalMinP5 x α ↔
      prog.IsFeasibleP5 x α ∧
        ∀ (x' : E) (α' : Fin N → ℝ),
          prog.IsFeasibleP5 x' α' → prog.objP5 x α ≤ prog.objP5 x' α' := Iff.rfl

/-- Parametric objective
$C(x) + \sum_{n=1}^N \alpha_n + \sum_{n=1}^N \beta_n (A_n(x) - \alpha_n B_n(x))$ of Problem
$\mathbb{P}_6(\bm{\alpha}, \bm{\beta})$ (Appendix F, Eq. A.55 `\label{problem:6}`). -/
def objP6 (prog : MinSumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) : ℝ :=
  prog.baseObj x + ∑ n : Fin N, α n + ∑ n : Fin N, β n * (prog.num n x - α n * prog.den n x)
theorem objP6_def (prog : MinSumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) :
    prog.objP6 α β x =
      prog.baseObj x + ∑ n : Fin N, α n + ∑ n : Fin N, β n * (prog.num n x - α n * prog.den n x) :=
  rfl

/-- Global optimality (minimization) of $x^{\#}$ for parametric Problem
$\mathbb{P}_6(\bm{\alpha}, \bm{\beta})$. -/
def IsGlobalMinP6 (prog : MinSumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) : Prop :=
  prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP6 α β x ≤ prog.objP6 α β x'
theorem isGlobalMinP6_def (prog : MinSumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) :
    prog.IsGlobalMinP6 α β x =
      (prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP6 α β x ≤ prog.objP6 α β x') :=
  rfl
@[simp, grind =]
theorem isGlobalMinP6_iff (prog : MinSumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) :
    prog.IsGlobalMinP6 α β x ↔
      prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP6 α β x ≤ prog.objP6 α β x' :=
  Iff.rfl

/-- Any feasible $x$ pairs with `prog.optimalAlpha x` to form a $\mathbb{P}_5$-feasible point. -/
theorem isFeasibleP5_optimalAlpha (prog : MinSumOfRatiosProgram E N M L)
    (hden : prog.DenPosOnFeasible) {x : E} (hx : prog.IsFeasible x) :
    prog.IsFeasibleP5 x (prog.optimalAlpha x) :=
  ⟨hx, fun n ↦ by rw [optimalAlpha_def, div_mul_cancel₀ _ (hden hx n).ne', sub_self]⟩

/-- Every $\mathbb{P}_5$-feasible tuple $(x, \bm{\alpha})$ satisfies
$\frac{A_n(x)}{B_n(x)} \le \alpha_n$ for all $n$. -/
theorem alpha_ge_optimalAlpha_of_isFeasibleP5 (prog : MinSumOfRatiosProgram E N M L)
    (hden : prog.DenPosOnFeasible) {x : E} {α : Fin N → ℝ} (hfeas5 : prog.IsFeasibleP5 x α)
    (n : Fin N) : prog.optimalAlpha x n ≤ α n := by
  rw [optimalAlpha_def, div_le_iff₀ (hden hfeas5.1 n)]; linarith [hfeas5.2 n]

/-- At any global minimum $(x^*, \bm{\alpha}^*)$ of $\mathbb{P}_5$, the epigraph constraints bind:
$\alpha_n^* = \frac{A_n(x^*)}{B_n(x^*)}$ for all $n$. -/
theorem alpha_eq_optimalAlpha_of_isGlobalMinP5 (prog : MinSumOfRatiosProgram E N M L)
    (hden : prog.DenPosOnFeasible) {x : E} {α : Fin N → ℝ} (hmin5 : prog.IsGlobalMinP5 x α)
    (n : Fin N) : α n = prog.optimalAlpha x n := by
  have hge := prog.alpha_ge_optimalAlpha_of_isFeasibleP5 hden hmin5.1
  have hle_obj := hmin5.2 x (prog.optimalAlpha x) (prog.isFeasibleP5_optimalAlpha hden hmin5.1.1)
  have hsum_eq : ∑ k : Fin N, prog.optimalAlpha x k = ∑ k : Fin N, α k := by
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hge k
    simp only [objP5_def] at hle_obj; linarith
  exact ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hge k).mp hsum_eq n (Finset.mem_univ n)).symm

/-- Exact epigraph equivalence between Problems $\mathbb{P}_4$ and $\mathbb{P}_5$ (Appendix F,
Eqs. A.53–A.54). -/
theorem isGlobalMinP4_iff_isGlobalMinP5 (prog : MinSumOfRatiosProgram E N M L)
    (hden : prog.DenPosOnFeasible) (x : E) (α : Fin N → ℝ) :
    (prog.IsGlobalMinP4 x ∧ ∀ n : Fin N, α n = prog.optimalAlpha x n) ↔
      prog.IsGlobalMinP5 x α := by
  constructor
  · rintro ⟨⟨hx, hmin4⟩, hα⟩
    refine ⟨⟨hx, fun n ↦ ?_⟩, fun x' α' hfeas5' ↦ ?_⟩
    · rw [hα n, optimalAlpha_def, div_mul_cancel₀ _ (hden hx n).ne', sub_self]
    · have hge' := prog.alpha_ge_optimalAlpha_of_isFeasibleP5 hden hfeas5'
      simp only [optimalAlpha_def] at hge'
      have hsum' : prog.objP4 x' ≤ prog.objP5 x' α' := by
        simp only [objP4_def, objP5_def]
        linarith [Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hge' n]
      have hobj_eq : prog.objP5 x α = prog.objP4 x := by
        simp only [objP5_def, objP4_def]
        exact congrArg (prog.baseObj x + ·)
          (Finset.sum_congr rfl fun n _ ↦ by rw [hα n, optimalAlpha_def])
      linarith [hmin4 x' hfeas5'.1]
  · intro hmin5
    have hα := prog.alpha_eq_optimalAlpha_of_isGlobalMinP5 hden hmin5
    refine ⟨⟨hmin5.1.1, fun x' hx' ↦ ?_⟩, hα⟩
    have hle := hmin5.2 x' (prog.optimalAlpha x') (prog.isFeasibleP5_optimalAlpha hden hx')
    have hobj_eq : prog.objP5 x α = prog.objP4 x := by
      simp only [objP5_def, objP4_def]
      exact congrArg (prog.baseObj x + ·)
        (Finset.sum_congr rfl fun n _ ↦ by rw [hα n, optimalAlpha_def])
    have hobj_eq' : prog.objP5 x' (prog.optimalAlpha x') = prog.objP4 x' := rfl
    linarith

/-- Convexity of `prog.feasibleSet` when `prog.domain` is convex, each $g_m$ is convex on
`prog.domain`, and each $h_\ell$ is affine on `prog.domain` (Appendix F, line 4055). -/
theorem convex_feasibleSet [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) (hdom : Convex ℝ prog.domain)
    (hineq : ∀ m : Fin M, ConvexOn ℝ prog.domain (prog.ineq m))
    (heq : ∀ l : Fin L,
      ConvexOn ℝ prog.domain (prog.eqCon l) ∧ ConcaveOn ℝ prog.domain (prog.eqCon l)) :
    Convex ℝ prog.feasibleSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨hdom hx.1 hy.1 ha hb hab, fun m ↦ ?_, fun l ↦ le_antisymm ?_ ?_⟩
  · calc prog.ineq m (a • x + b • y) ≤ a • prog.ineq m x + b • prog.ineq m y :=
        (hineq m).2 hx.1 hy.1 ha hb hab
      _ ≤ a • (0 : ℝ) + b • (0 : ℝ) := by simp only [smul_eq_mul]; nlinarith [hx.2.1 m, hy.2.1 m]
      _ = 0 := by simp
  · calc prog.eqCon l (a • x + b • y) ≤ a • prog.eqCon l x + b • prog.eqCon l y :=
        (heq l).1.2 hx.1 hy.1 ha hb hab
      _ = 0 := by simp [hx.2.2 l, hy.2.2 l]
  · calc (0 : ℝ) = a • prog.eqCon l x + b • prog.eqCon l y := by simp [hx.2.2 l, hy.2.2 l]
      _ ≤ prog.eqCon l (a • x + b • y) := (heq l).2.2 hx.1 hy.1 ha hb hab

/-- Specialization of `convex_feasibleSet` when every $h_\ell$ is a canonical `AffineMap ℝ E ℝ`. -/
theorem convex_feasibleSet_of_affineMap [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) (hdom : Convex ℝ prog.domain)
    (hineq : ∀ m : Fin M, ConvexOn ℝ prog.domain (prog.ineq m))
    (heq : ∀ l : Fin L, ∃ h : E →ᵃ[ℝ] ℝ, prog.eqCon l = h) :
    Convex ℝ prog.feasibleSet := by
  refine prog.convex_feasibleSet hdom hineq fun l ↦ ?_
  obtain ⟨h, hl⟩ := heq l; rw [hl]
  exact ⟨convexOn_of_affineMap h hdom, concaveOn_of_affineMap h hdom⟩

/-- Convexity of `prog.objP6 α β` on a convex set $S \subseteq E$ when $C$ and every $A_n$ are
convex on $S$, every $B_n$ is concave on $S$, and $\alpha_n \ge 0$, $\beta_n \ge 0$ (Appendix F,
line 4055). -/
theorem convexOn_objP6 [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) {S : Set E} (hS : Convex ℝ S)
    (hC : ConvexOn ℝ S prog.baseObj) (hnum : ∀ n : Fin N, ConvexOn ℝ S (prog.num n))
    (hden : ∀ n : Fin N, ConcaveOn ℝ S (prog.den n))
    {α β : Fin N → ℝ} (hα : ∀ n : Fin N, 0 ≤ α n) (hβ : ∀ n : Fin N, 0 ≤ β n) :
    ConvexOn ℝ S (prog.objP6 α β) := by
  have hsum := convexOn_sum_finset (Finset.univ : Finset (Fin N)) hS
    (f := fun n x ↦ β n * (prog.num n x - α n * prog.den n x)) fun n _ ↦ by
      have h1 : ConvexOn ℝ S (fun x ↦ -(α n * prog.den n x)) :=
        (by simpa only [smul_eq_mul] using (hden n).smul (hα n) : ConcaveOn ℝ S _).neg
      exact (((hnum n).add h1).smul (hβ n)).congr fun x _ ↦ by
        simp only [Pi.add_apply, smul_eq_mul]; ring
  exact ((hC.add (convexOn_const (∑ n : Fin N, α n) hS)).add hsum).congr fun x _ ↦ by
    simp only [objP6_def, Pi.add_apply]

/-- Convexity of `prog.objP6 α β` when the denominators $B_n$ are affine on $S$, requiring no sign
condition on $\bm{\alpha}$. -/
theorem convexOn_objP6_of_affine_den [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) {S : Set E} (hS : Convex ℝ S)
    (hC : ConvexOn ℝ S prog.baseObj) (hnum : ∀ n : Fin N, ConvexOn ℝ S (prog.num n))
    (hden : ∀ n : Fin N, ConvexOn ℝ S (prog.den n) ∧ ConcaveOn ℝ S (prog.den n))
    (α : Fin N → ℝ) {β : Fin N → ℝ} (hβ : ∀ n : Fin N, 0 ≤ β n) :
    ConvexOn ℝ S (prog.objP6 α β) := by
  have hsum := convexOn_sum_finset (Finset.univ : Finset (Fin N)) hS
    (f := fun n x ↦ β n * (prog.num n x - α n * prog.den n x)) fun n _ ↦ by
      have h1 : ConvexOn ℝ S (fun x ↦ -(α n * prog.den n x)) := by
        rcases le_or_gt 0 (α n) with hα_nn | hα_neg
        · exact (by simpa only [smul_eq_mul] using (hden n).2.smul hα_nn : ConcaveOn ℝ S _).neg
        · exact ((hden n).1.smul (by linarith : 0 ≤ -α n)).congr fun x _ ↦ by
            simp only [smul_eq_mul]; ring
      exact (((hnum n).add h1).smul (hβ n)).congr fun x _ ↦ by
        simp only [Pi.add_apply, smul_eq_mul]; ring
  exact ((hC.add (convexOn_const (∑ n : Fin N, α n) hS)).add hsum).congr fun x _ ↦ by
    simp only [objP6_def, Pi.add_apply]

private lemma step_pos_of_segment [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) (hfeas_conv : Convex ℝ prog.feasibleSet)
    (hC : ConvexOn ℝ prog.feasibleSet prog.baseObj)
    (hnum : ∀ n : Fin N, ConvexOn ℝ prog.feasibleSet (prog.num n))
    (hden_pos : prog.DenPosOnFeasible) {xstar x' : E} {α : Fin N → ℝ}
    (hxstar : prog.IsFeasible xstar)
    (hmin4 : ∀ z : E, prog.IsFeasible z → prog.objP4 xstar ≤ prog.objP4 z)
    (hα : ∀ n : Fin N, α n = prog.optimalAlpha xstar n) (hx' : prog.IsFeasible x')
    (hα_den : ∀ (n : Fin N) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      α n * ((1 - t) * prog.den n xstar + t * prog.den n x') ≤
        α n * prog.den n ((1 - t) • xstar + t • x'))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (prog.baseObj x' - prog.baseObj xstar) +
      ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') /
        prog.den n ((1 - t) • xstar + t • x') := by
  let γt : E := (1 - t) • xstar + t • x'
  have ht0 : 0 < t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hab : (1 - t) + t = 1 := by ring
  have hmem : γt ∈ prog.feasibleSet := hfeas_conv hxstar hx' ht1 ht0.le hab
  have hc_seg : prog.baseObj γt - prog.baseObj xstar ≤
      t * (prog.baseObj x' - prog.baseObj xstar) := by
    have h := hC.2 hxstar hx' ht1 ht0.le hab; simp only [smul_eq_mul] at h; linarith
  have hnum_seg : ∀ n : Fin N,
      (prog.num n γt - α n * prog.den n γt) / prog.den n γt ≤
        t * ((prog.num n x' - α n * prog.den n x') / prog.den n γt) := fun n ↦ by
    have ha_t := (hnum n).2 hxstar hx' ht1 ht0.le hab; simp only [smul_eq_mul] at ha_t
    have hbind : (1 - t) * (prog.num n xstar - α n * prog.den n xstar) = 0 := by
      rw [hα n, optimalAlpha_def, div_mul_cancel₀ _ (hden_pos hxstar n).ne', sub_self, mul_zero]
    have hnum_le : prog.num n γt - α n * prog.den n γt ≤
        t * (prog.num n x' - α n * prog.den n x') := by linarith [hα_den n t ht]
    exact (div_le_div_of_nonneg_right hnum_le (hden_pos hmem n).le).trans_eq (mul_div_assoc _ _ _)
  have hmin_t := hmin4 γt hmem
  have hdiff_nonneg : 0 ≤ (prog.baseObj γt - prog.baseObj xstar) +
      ∑ n : Fin N, (prog.num n γt - α n * prog.den n γt) / prog.den n γt := by
    have hsum_sub : (∑ n : Fin N, prog.num n γt / prog.den n γt) -
        (∑ n : Fin N, prog.num n xstar / prog.den n xstar) =
        ∑ n : Fin N, (prog.num n γt - α n * prog.den n γt) / prog.den n γt := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← prog.optimalAlpha_def xstar n, ← hα n, sub_div,
        mul_div_cancel_right₀ _ (hden_pos hmem n).ne']
    simp only [objP4_def] at hmin_t; linarith
  have hsum_le : ∑ n : Fin N, (prog.num n γt - α n * prog.den n γt) / prog.den n γt ≤
      t * ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') / prog.den n γt := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ hnum_seg n
  exact nonneg_of_mul_nonneg_right (by linarith) ht0

/-- Appendix F parametric necessity theorem (analogue of Lemma 7, lines 4045–4058): if
$(x^*, \bm{\alpha}^*)$ is a global minimum of $\mathbb{P}_5$ on a convex feasible set with $C, A_n$
convex, $B_n > 0$ concave, and $A_n \ge 0$ on `prog.feasibleSet`, then
$\alpha_n^* = \frac{A_n(x^*)}{B_n(x^*)} \ge 0$ and $x^*$ is a global minimum of
$\mathbb{P}_6(\bm{\alpha}^*, \bm{\beta}^*)$ at $\beta_n^* = \frac{1}{B_n(x^*)}$. -/
theorem isGlobalMinP6_of_isGlobalMinP5 [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) (hfeas_conv : Convex ℝ prog.feasibleSet)
    (hC : ConvexOn ℝ prog.feasibleSet prog.baseObj)
    (hnum : ∀ n : Fin N, ConvexOn ℝ prog.feasibleSet (prog.num n))
    (hden : ∀ n : Fin N, ConcaveOn ℝ prog.feasibleSet (prog.den n))
    (hden_pos : prog.DenPosOnFeasible)
    (hnum_nonneg : ∀ n : Fin N, ∀ ⦃x : E⦄, x ∈ prog.feasibleSet → 0 ≤ prog.num n x)
    {xstar : E} {α : Fin N → ℝ} (hmin5 : prog.IsGlobalMinP5 xstar α) :
    (∀ n : Fin N, α n = prog.optimalAlpha xstar n) ∧
      (∀ n : Fin N, 0 ≤ α n) ∧
      prog.IsGlobalMinP6 α (prog.optimalBeta xstar) xstar := by
  obtain ⟨⟨hxstar, hmin4⟩, hα⟩ :=
    (prog.isGlobalMinP4_iff_isGlobalMinP5 hden_pos xstar α).mpr hmin5
  have hα_nonneg : ∀ n : Fin N, 0 ≤ α n := fun n ↦ by
    rw [hα n, optimalAlpha_def]; exact div_nonneg (hnum_nonneg n hxstar) (hden_pos hxstar n).le
  refine ⟨hα, hα_nonneg, hxstar, fun x' hx' ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • xstar + t • x'
  have hγ_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → γ t ∈ prog.feasibleSet := fun ht ↦
    hfeas_conv hxstar hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  obtain ⟨MC, hMC_le, hMC_tend⟩ := exists_tendsto_nhdsGT_le_comp_segment hC hxstar hx'
  choose MA hMA_le hMA_tend using fun n ↦
    exists_tendsto_nhdsGT_le_comp_segment (hnum n) hxstar hx'
  choose LB hLB_ge hLB_tend using fun n ↦
    exists_tendsto_nhdsGT_ge_comp_segment (hden n) hxstar hx'
  have hLB_pos : ∀ n : Fin N, 0 < LB n := fun n ↦ (hden_pos hxstar n).trans_le (hLB_ge n)
  have hlim_obj4 : prog.baseObj xstar + ∑ n : Fin N, α n ≤ MC + ∑ n : Fin N, MA n / LB n := by
    have htend_rhs := hMC_tend.add <| tendsto_sum_finset Finset.univ fun n _ ↦
      (hMA_tend n).div (hLB_tend n) (hLB_pos n).ne'
    refine ge_of_tendsto htend_rhs <| eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have h4 := hmin4 (γ t) (hγ_mem ⟨ht.1.le, ht.2.le⟩)
    have hsum_α : ∑ n : Fin N, prog.num n xstar / prog.den n xstar = ∑ n : Fin N, α n :=
      Finset.sum_congr rfl fun n _ ↦ by rw [← optimalAlpha_def, hα n]
    simp only [objP4_def] at h4; dsimp only [Pi.div_apply]; linarith
  have hterm_le1 : ∀ n : Fin N, MA n / LB n ≤ prog.num n xstar / LB n := fun n ↦
    div_le_div_of_nonneg_right (hMA_le n) (hLB_pos n).le
  have hterm_le2 : ∀ n : Fin N, prog.num n xstar / LB n ≤ α n := fun n ↦ by
    rw [hα n, optimalAlpha_def]
    exact div_le_div_of_nonneg_left (hnum_nonneg n hxstar) (hden_pos hxstar n) (hLB_ge n)
  have hsum_eq : ∑ n : Fin N, MA n / LB n = ∑ n : Fin N, α n := by
    have hle := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ (hterm_le1 n).trans (hterm_le2 n)
    linarith
  have hnum_zero_or_LB_eq : ∀ n : Fin N, prog.num n xstar = 0 ∨ LB n = prog.den n xstar := by
    intro n
    have heq_n : MA n / LB n = α n :=
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦ (hterm_le1 k).trans (hterm_le2 k)).mp
        hsum_eq n (Finset.mem_univ n)
    have hmid : prog.num n xstar / LB n = prog.num n xstar / prog.den n xstar := by
      have hα_def : α n = prog.num n xstar / prog.den n xstar := hα n
      linarith [hterm_le1 n, hterm_le2 n]
    rcases eq_or_ne (prog.num n xstar) 0 with h0 | hne
    · exact Or.inl h0
    · right
      rw [div_eq_div_iff (hLB_pos n).ne' (hden_pos hxstar n).ne'] at hmid
      exact mul_left_cancel₀ hne hmid.symm
  have hstep_pos : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ (prog.baseObj x' - prog.baseObj xstar) +
        ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') / prog.den n (γ t) :=
    fun t ht ↦ prog.step_pos_of_segment hfeas_conv hC hnum hden_pos hxstar hmin4 hα hx'
      (fun n s hs ↦ by
        have hb_s := (hden n).2 hxstar hx' (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
        simp only [smul_eq_mul] at hb_s
        exact mul_le_mul_of_nonneg_left hb_s (hα_nonneg n)) ht
  have hlim_ineq : 0 ≤ (prog.baseObj x' - prog.baseObj xstar) +
      ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') / LB n :=
    ge_of_tendsto (tendsto_const_nhds.add <| tendsto_sum_finset Finset.univ fun n _ ↦
      tendsto_const_nhds.div (hLB_tend n) (hLB_pos n).ne')
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
        dsimp only [Pi.div_apply]; exact hstep_pos t ht)
  have hterm_dom : ∀ n : Fin N,
      (prog.num n x' - α n * prog.den n x') / LB n ≤
        prog.optimalBeta xstar n * (prog.num n x' - α n * prog.den n x') := fun n ↦ by
    rw [optimalBeta_def, one_div_mul_eq_div]
    rcases hnum_zero_or_LB_eq n with h0 | hLB_eq
    · have hα0 : α n = 0 := by simp [hα n, optimalAlpha_def, h0]
      rw [hα0, zero_mul, sub_zero]
      exact div_le_div_of_nonneg_left (hnum_nonneg n hx') (hden_pos hxstar n) (hLB_ge n)
    · rw [hLB_eq]
  have hsum_dom := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hterm_dom n
  have hstar_zero :
      ∑ n : Fin N, prog.optimalBeta xstar n * (prog.num n xstar - α n * prog.den n xstar) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      rw [hα n, optimalAlpha_def, div_mul_cancel₀ _ (hden_pos hxstar n).ne', sub_self, mul_zero]
  simp only [objP6_def, hstar_zero, add_zero]; linarith

/-- Parametric necessity theorem when the denominators $B_n$ are affine on `prog.feasibleSet`,
requiring no sign restriction on the numerators $A_n$. -/
theorem isGlobalMinP6_of_isGlobalMinP5_affine_den [AddCommGroup E] [Module ℝ E]
    (prog : MinSumOfRatiosProgram E N M L) (hfeas_conv : Convex ℝ prog.feasibleSet)
    (hC : ConvexOn ℝ prog.feasibleSet prog.baseObj)
    (hnum : ∀ n : Fin N, ConvexOn ℝ prog.feasibleSet (prog.num n))
    (hden : ∀ n : Fin N,
      ConvexOn ℝ prog.feasibleSet (prog.den n) ∧ ConcaveOn ℝ prog.feasibleSet (prog.den n))
    (hden_pos : prog.DenPosOnFeasible)
    {xstar : E} {α : Fin N → ℝ} (hmin5 : prog.IsGlobalMinP5 xstar α) :
    (∀ n : Fin N, α n = prog.optimalAlpha xstar n) ∧
      prog.IsGlobalMinP6 α (prog.optimalBeta xstar) xstar := by
  obtain ⟨⟨hxstar, hmin4⟩, hα⟩ :=
    (prog.isGlobalMinP4_iff_isGlobalMinP5 hden_pos xstar α).mpr hmin5
  refine ⟨hα, hxstar, fun x' hx' ↦ ?_⟩
  have hden_aff : ∀ (n : Fin N) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      prog.den n ((1 - t) • xstar + t • x') =
        (1 - t) * prog.den n xstar + t * prog.den n x' := fun n t ht ↦ by
    have h1 := (hden n).1.2 hxstar hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have h2 := (hden n).2.2 hxstar hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_eq_mul] at h1 h2; exact le_antisymm h1 h2
  have hstep_pos : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ (prog.baseObj x' - prog.baseObj xstar) +
        ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') /
          ((1 - t) * prog.den n xstar + t * prog.den n x') := fun t ht ↦ by
    have h := prog.step_pos_of_segment hfeas_conv hC hnum hden_pos hxstar hmin4 hα hx'
      (fun n s hs ↦ le_of_eq (congrArg (α n * ·) (hden_aff n s ⟨hs.1.le, hs.2.le⟩).symm)) ht
    have hsum_eq : ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') /
          prog.den n ((1 - t) • xstar + t • x') =
        ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') /
          ((1 - t) * prog.den n xstar + t * prog.den n x') :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hden_aff n t ⟨ht.1.le, ht.2.le⟩]
    linarith
  have htend_den : ∀ n : Fin N,
      Tendsto (fun t : ℝ ↦ (1 - t) * prog.den n xstar + t * prog.den n x')
        (𝓝[>] 0) (𝓝 (prog.den n xstar)) := fun n ↦ by
    have hc : Continuous (fun t : ℝ ↦ (1 - t) * prog.den n xstar + t * prog.den n x') := by
      continuity
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ineq : 0 ≤ (prog.baseObj x' - prog.baseObj xstar) +
      ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') / prog.den n xstar :=
    ge_of_tendsto (tendsto_const_nhds.add <| tendsto_sum_finset Finset.univ fun n _ ↦
      tendsto_const_nhds.div (htend_den n) (hden_pos hxstar n).ne')
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
        dsimp only [Pi.div_apply]; exact hstep_pos t ht)
  have hstar_zero :
      ∑ n : Fin N, prog.optimalBeta xstar n * (prog.num n xstar - α n * prog.den n xstar) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      rw [hα n, optimalAlpha_def, div_mul_cancel₀ _ (hden_pos hxstar n).ne', sub_self, mul_zero]
  have hsum_beta : ∑ n : Fin N, (prog.num n x' - α n * prog.den n x') / prog.den n xstar =
      ∑ n : Fin N, prog.optimalBeta xstar n * (prog.num n x' - α n * prog.den n x') :=
    Finset.sum_congr rfl fun n _ ↦ by rw [optimalBeta_def, one_div_mul_eq_div]
  simp only [objP6_def, hstar_zero, add_zero]; linarith

end MinSumOfRatiosProgram

/-! ### 3. Maximization Sum-of-Ratios Program (`SumOfRatiosProgram`, Section 6) -/

/-- General maximization sum-of-ratios fractional program (Section 6 `\label{Insights}`):
maximize $C(x) + \sum_{n=1}^N \frac{A_n(x)}{B_n(x)}$ over $x \in E$ subject to $x \in
\mathrm{domain}$, $g_m(x) \le 0$ ($m \in \mathrm{Fin}\ M$), and $h_\ell(x) = 0$
($\ell \in \mathrm{Fin}\ L$). -/
@[ext]
structure SumOfRatiosProgram (E : Type*) (N M L : ℕ) where
  /-- Ambient domain $S \subseteq E$ of the decision variable. -/
  domain : Set E
  /-- Additive base objective term $C : E \to \mathbb{R}$. -/
  baseObj : E → ℝ
  /-- Numerator functions $A_n : E \to \mathbb{R}$ ($n \in \mathrm{Fin}\ N$). -/
  num : Fin N → E → ℝ
  /-- Denominator functions $B_n : E \to \mathbb{R}$ ($n \in \mathrm{Fin}\ N$). -/
  den : Fin N → E → ℝ
  /-- Inequality constraint functions $g_m : E \to \mathbb{R}$ enforcing $g_m(x) \le 0$. -/
  ineq : Fin M → E → ℝ
  /-- Equality constraint functions $h_\ell : E \to \mathbb{R}$ enforcing $h_\ell(x) = 0$. -/
  eqCon : Fin L → E → ℝ

namespace SumOfRatiosProgram

variable {E : Type*} {N M L : ℕ}

/-- Dual conversion of a maximization `SumOfRatiosProgram` into a minimization
`MinSumOfRatiosProgram` by negating `baseObj` and `num`. -/
def toMinSumOfRatiosProgram (prog : SumOfRatiosProgram E N M L) :
    MinSumOfRatiosProgram E N M L where
  domain := prog.domain
  baseObj := fun x ↦ -prog.baseObj x
  num := fun n x ↦ -prog.num n x
  den := prog.den
  ineq := prog.ineq
  eqCon := prog.eqCon

/-- Feasibility of $x \in E$ for maximization Problems $\mathbb{P}_4$ and
$\mathbb{P}_6(\bm{\alpha}, \bm{\beta})$. -/
def IsFeasible (prog : SumOfRatiosProgram E N M L) (x : E) : Prop :=
  x ∈ prog.domain ∧ (∀ m : Fin M, prog.ineq m x ≤ 0) ∧ (∀ l : Fin L, prog.eqCon l x = 0)
theorem isFeasible_def (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.IsFeasible x =
      (x ∈ prog.domain ∧ (∀ m : Fin M, prog.ineq m x ≤ 0) ∧ (∀ l : Fin L, prog.eqCon l x = 0)) :=
  rfl
@[simp, grind =]
theorem isFeasible_iff (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.IsFeasible x ↔
      x ∈ prog.domain ∧ (∀ m : Fin M, prog.ineq m x ≤ 0) ∧ (∀ l : Fin L, prog.eqCon l x = 0) :=
  Iff.rfl

/-- The feasible set $\{x \in E \mid \mathrm{prog.IsFeasible}\ x\}$. -/
def feasibleSet (prog : SumOfRatiosProgram E N M L) : Set E := {x | prog.IsFeasible x}
theorem feasibleSet_def (prog : SumOfRatiosProgram E N M L) :
    prog.feasibleSet = {x | prog.IsFeasible x} := rfl

/-- Strict positivity $B_n(x) > 0$ of all denominators on `prog.feasibleSet`. -/
def DenPosOnFeasible (prog : SumOfRatiosProgram E N M L) : Prop :=
  ∀ ⦃x : E⦄, x ∈ prog.feasibleSet → ∀ n : Fin N, 0 < prog.den n x
theorem denPosOnFeasible_def (prog : SumOfRatiosProgram E N M L) :
    prog.DenPosOnFeasible = (∀ ⦃x : E⦄, x ∈ prog.feasibleSet → ∀ n : Fin N, 0 < prog.den n x) :=
  rfl
@[simp, grind =]
theorem denPosOnFeasible_iff (prog : SumOfRatiosProgram E N M L) :
    prog.DenPosOnFeasible ↔ ∀ ⦃x : E⦄, x ∈ prog.feasibleSet → ∀ n : Fin N, 0 < prog.den n x :=
  Iff.rfl

/-- Objective function $C(x) + \sum_{n=1}^N \frac{A_n(x)}{B_n(x)}$ of maximization Problem
$\mathbb{P}_4$. -/
def objP4 (prog : SumOfRatiosProgram E N M L) (x : E) : ℝ :=
  prog.baseObj x + ∑ n : Fin N, prog.num n x / prog.den n x
theorem objP4_def (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.objP4 x = prog.baseObj x + ∑ n : Fin N, prog.num n x / prog.den n x := rfl

/-- Global optimality (maximization) of $x^*$ for Problem $\mathbb{P}_4$. -/
def IsGlobalOptP4 (prog : SumOfRatiosProgram E N M L) (x : E) : Prop :=
  prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP4 x' ≤ prog.objP4 x
theorem isGlobalOptP4_def (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.IsGlobalOptP4 x =
      (prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP4 x' ≤ prog.objP4 x) := rfl
@[simp, grind =]
theorem isGlobalOptP4_iff (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.IsGlobalOptP4 x ↔
      prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP4 x' ≤ prog.objP4 x := Iff.rfl

/-- Optimal hypograph variable $\alpha_n^*(x) := \frac{A_n(x)}{B_n(x)}$. -/
def optimalAlpha (prog : SumOfRatiosProgram E N M L) (x : E) (n : Fin N) : ℝ :=
  prog.num n x / prog.den n x
theorem optimalAlpha_def (prog : SumOfRatiosProgram E N M L) (x : E) (n : Fin N) :
    prog.optimalAlpha x n = prog.num n x / prog.den n x := rfl

/-- Optimal parametric weight $\beta_n^*(x) := \frac{1}{B_n(x)}$. -/
def optimalBeta (prog : SumOfRatiosProgram E N M L) (x : E) (n : Fin N) : ℝ :=
  1 / prog.den n x
theorem optimalBeta_def (prog : SumOfRatiosProgram E N M L) (x : E) (n : Fin N) :
    prog.optimalBeta x n = 1 / prog.den n x := rfl

/-- Strict positivity $\beta_n^*(x) > 0$ on `prog.feasibleSet` under `prog.DenPosOnFeasible`. -/
theorem optimalBeta_pos (prog : SumOfRatiosProgram E N M L) (hden : prog.DenPosOnFeasible)
    {x : E} (hx : prog.IsFeasible x) (n : Fin N) : 0 < prog.optimalBeta x n :=
  one_div_pos.mpr (hden hx n)

/-- Feasibility of $(x, \bm{\alpha})$ for maximization Problem $\mathbb{P}_5$:
$x$ is feasible and $0 \le A_n(x) - \alpha_n B_n(x)$ for all $n$. -/
def IsFeasibleP5 (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) : Prop :=
  prog.IsFeasible x ∧ ∀ n : Fin N, 0 ≤ prog.num n x - α n * prog.den n x
theorem isFeasibleP5_def (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsFeasibleP5 x α =
      (prog.IsFeasible x ∧ ∀ n : Fin N, 0 ≤ prog.num n x - α n * prog.den n x) := rfl
@[simp, grind =]
theorem isFeasibleP5_iff (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsFeasibleP5 x α ↔
      prog.IsFeasible x ∧ ∀ n : Fin N, 0 ≤ prog.num n x - α n * prog.den n x := Iff.rfl

/-- Objective function $C(x) + \sum_{n=1}^N \alpha_n$ of maximization Problem $\mathbb{P}_5$. -/
def objP5 (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) : ℝ :=
  prog.baseObj x + ∑ n : Fin N, α n
theorem objP5_def (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.objP5 x α = prog.baseObj x + ∑ n : Fin N, α n := rfl

/-- Global optimality (maximization) of $(x^*, \bm{\alpha}^*)$ for Problem $\mathbb{P}_5$. -/
def IsGlobalOptP5 (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) : Prop :=
  prog.IsFeasibleP5 x α ∧
    ∀ (x' : E) (α' : Fin N → ℝ), prog.IsFeasibleP5 x' α' → prog.objP5 x' α' ≤ prog.objP5 x α
theorem isGlobalOptP5_def (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsGlobalOptP5 x α =
      (prog.IsFeasibleP5 x α ∧
        ∀ (x' : E) (α' : Fin N → ℝ),
          prog.IsFeasibleP5 x' α' → prog.objP5 x' α' ≤ prog.objP5 x α) := rfl
@[simp, grind =]
theorem isGlobalOptP5_iff (prog : SumOfRatiosProgram E N M L) (x : E) (α : Fin N → ℝ) :
    prog.IsGlobalOptP5 x α ↔
      prog.IsFeasibleP5 x α ∧
        ∀ (x' : E) (α' : Fin N → ℝ),
          prog.IsFeasibleP5 x' α' → prog.objP5 x' α' ≤ prog.objP5 x α := Iff.rfl

/-- Parametric objective
$C(x) + \sum_{n=1}^N \alpha_n + \sum_{n=1}^N \beta_n (A_n(x) - \alpha_n B_n(x))$ of maximization
Problem $\mathbb{P}_6(\bm{\alpha}, \bm{\beta})$. -/
def objP6 (prog : SumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) : ℝ :=
  prog.baseObj x + ∑ n : Fin N, α n + ∑ n : Fin N, β n * (prog.num n x - α n * prog.den n x)
theorem objP6_def (prog : SumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) :
    prog.objP6 α β x =
      prog.baseObj x + ∑ n : Fin N, α n + ∑ n : Fin N, β n * (prog.num n x - α n * prog.den n x) :=
  rfl

/-- Global optimality (maximization) of $x^{\#}$ for parametric Problem
$\mathbb{P}_6(\bm{\alpha}, \bm{\beta})$. -/
def IsGlobalOptP6 (prog : SumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) : Prop :=
  prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP6 α β x' ≤ prog.objP6 α β x
theorem isGlobalOptP6_def (prog : SumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) :
    prog.IsGlobalOptP6 α β x =
      (prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP6 α β x' ≤ prog.objP6 α β x) :=
  rfl
@[simp, grind =]
theorem isGlobalOptP6_iff (prog : SumOfRatiosProgram E N M L) (α β : Fin N → ℝ) (x : E) :
    prog.IsGlobalOptP6 α β x ↔
      prog.IsFeasible x ∧ ∀ x' : E, prog.IsFeasible x' → prog.objP6 α β x' ≤ prog.objP6 α β x :=
  Iff.rfl

/-- Sign-duality bridge between `prog` and `prog.toMinSumOfRatiosProgram` for $\mathbb{P}_4$. -/
theorem objP4_toMinSumOfRatiosProgram (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.toMinSumOfRatiosProgram.objP4 x = -prog.objP4 x := by
  simp only [MinSumOfRatiosProgram.objP4_def, objP4_def, toMinSumOfRatiosProgram, neg_div,
    Finset.sum_neg_distrib]; ring

/-- Sign-duality bridge between `prog` and `prog.toMinSumOfRatiosProgram` for $\mathbb{P}_6$. -/
theorem objP6_toMinSumOfRatiosProgram (prog : SumOfRatiosProgram E N M L)
    (α β : Fin N → ℝ) (x : E) :
    prog.toMinSumOfRatiosProgram.objP6 (-α) β x = -prog.objP6 α β x := by
  have hsum : ∑ n : Fin N, β n * (-prog.num n x - -α n * prog.den n x) =
      -∑ n : Fin N, β n * (prog.num n x - α n * prog.den n x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp only [MinSumOfRatiosProgram.objP6_def, objP6_def, toMinSumOfRatiosProgram, Pi.neg_apply,
    Finset.sum_neg_distrib, hsum]; ring

/-- Global maximization of `prog` for $\mathbb{P}_4$ is equivalent to global minimization of
`prog.toMinSumOfRatiosProgram`. -/
theorem isGlobalOptP4_iff_toMinSumOfRatiosProgram (prog : SumOfRatiosProgram E N M L) (x : E) :
    prog.IsGlobalOptP4 x ↔ prog.toMinSumOfRatiosProgram.IsGlobalMinP4 x := by
  have hfeas : ∀ y : E, prog.IsFeasible y ↔ prog.toMinSumOfRatiosProgram.IsFeasible y :=
    fun _ ↦ Iff.rfl
  simp only [isGlobalOptP4_iff, MinSumOfRatiosProgram.isGlobalMinP4_iff, ← hfeas,
    prog.objP4_toMinSumOfRatiosProgram, neg_le_neg_iff]

/-- Equivalence between maximization Problems $\mathbb{P}_4$ and $\mathbb{P}_5$ (Section 6). -/
theorem isGlobalOptP4_iff_isGlobalOptP5 (prog : SumOfRatiosProgram E N M L)
    (hden : prog.DenPosOnFeasible) (x : E) (α : Fin N → ℝ) :
    (prog.IsGlobalOptP4 x ∧ ∀ n : Fin N, α n = prog.optimalAlpha x n) ↔
      prog.IsGlobalOptP5 x α := by
  have hiff := prog.toMinSumOfRatiosProgram.isGlobalMinP4_iff_isGlobalMinP5 hden x (-α)
  have hfeas5_iff : ∀ (y : E) (γ : Fin N → ℝ),
      prog.IsFeasibleP5 y γ ↔ prog.toMinSumOfRatiosProgram.IsFeasibleP5 y (-γ) := fun y γ ↦ by
    refine and_congr Iff.rfl (forall_congr' fun n ↦ ?_)
    simp only [toMinSumOfRatiosProgram, Pi.neg_apply]; constructor <;> intro h <;> linarith
  have hobj5_eq : ∀ (y : E) (γ : Fin N → ℝ),
      prog.toMinSumOfRatiosProgram.objP5 y (-γ) = -prog.objP5 y γ := fun y γ ↦ by
    simp only [MinSumOfRatiosProgram.objP5_def, objP5_def, toMinSumOfRatiosProgram, Pi.neg_apply,
      Finset.sum_neg_distrib]; ring
  have hmin5_iff : prog.IsGlobalOptP5 x α ↔
      prog.toMinSumOfRatiosProgram.IsGlobalMinP5 x (-α) := by
    refine and_congr (hfeas5_iff x α) ⟨fun h x' γ' hγ' ↦ ?_, fun h x' α' hα' ↦ ?_⟩
    · have h1 := h x' (-γ') ((hfeas5_iff x' (-γ')).mpr (by simpa [neg_neg] using hγ'))
      have e2 := hobj5_eq x' (-γ'); simp only [neg_neg] at e2; linarith [hobj5_eq x α]
    · have h1 := h x' (-α') ((hfeas5_iff x' α').mp hα')
      linarith [hobj5_eq x α, hobj5_eq x' α']
  rw [hmin5_iff, ← hiff, prog.isGlobalOptP4_iff_toMinSumOfRatiosProgram]
  refine and_congr Iff.rfl (forall_congr' fun n ↦ ?_)
  simp only [MinSumOfRatiosProgram.optimalAlpha_def, optimalAlpha_def, toMinSumOfRatiosProgram,
    Pi.neg_apply, neg_div, neg_inj]

/-- Convexity of `prog.feasibleSet` when `prog.domain` is convex, each $g_m$ is convex on
`prog.domain`, and each $h_\ell$ is affine on `prog.domain`. -/
theorem convex_feasibleSet [AddCommGroup E] [Module ℝ E]
    (prog : SumOfRatiosProgram E N M L) (hdom : Convex ℝ prog.domain)
    (hineq : ∀ m : Fin M, ConvexOn ℝ prog.domain (prog.ineq m))
    (heq : ∀ l : Fin L,
      ConvexOn ℝ prog.domain (prog.eqCon l) ∧ ConcaveOn ℝ prog.domain (prog.eqCon l)) :
    Convex ℝ prog.feasibleSet :=
  prog.toMinSumOfRatiosProgram.convex_feasibleSet hdom hineq heq

/-- Concavity of `prog.objP6 α β` on a convex set $S$ when $C$ and every $A_n$ are concave on $S$,
every $B_n$ is convex on $S$, and $\alpha_n \ge 0$, $\beta_n \ge 0$. -/
theorem concaveOn_objP6 [AddCommGroup E] [Module ℝ E]
    (prog : SumOfRatiosProgram E N M L) {S : Set E} (hS : Convex ℝ S)
    (hC : ConcaveOn ℝ S prog.baseObj) (hnum : ∀ n : Fin N, ConcaveOn ℝ S (prog.num n))
    (hden : ∀ n : Fin N, ConvexOn ℝ S (prog.den n))
    {α β : Fin N → ℝ} (hα : ∀ n : Fin N, 0 ≤ α n) (hβ : ∀ n : Fin N, 0 ≤ β n) :
    ConcaveOn ℝ S (prog.objP6 α β) := by
  have hsum := concaveOn_sum_finset (Finset.univ : Finset (Fin N)) hS
    (f := fun n x ↦ β n * (prog.num n x - α n * prog.den n x)) fun n _ ↦ by
      have h1 : ConcaveOn ℝ S (fun x ↦ -(α n * prog.den n x)) :=
        (by simpa only [smul_eq_mul] using (hden n).smul (hα n) : ConvexOn ℝ S _).neg
      exact (((hnum n).add h1).smul (hβ n)).congr fun x _ ↦ by
        simp only [Pi.add_apply, smul_eq_mul]; ring
  exact ((hC.add (concaveOn_const (∑ n : Fin N, α n) hS)).add hsum).congr fun x _ ↦ by
    simp only [objP6_def, Pi.add_apply]

/-- Concavity of `prog.objP6 α β` when the denominators $B_n$ are affine on $S$, requiring no sign
condition on $\bm{\alpha}$. -/
theorem concaveOn_objP6_of_affine_den [AddCommGroup E] [Module ℝ E]
    (prog : SumOfRatiosProgram E N M L) {S : Set E} (hS : Convex ℝ S)
    (hC : ConcaveOn ℝ S prog.baseObj) (hnum : ∀ n : Fin N, ConcaveOn ℝ S (prog.num n))
    (hden : ∀ n : Fin N, ConvexOn ℝ S (prog.den n) ∧ ConcaveOn ℝ S (prog.den n))
    (α : Fin N → ℝ) {β : Fin N → ℝ} (hβ : ∀ n : Fin N, 0 ≤ β n) :
    ConcaveOn ℝ S (prog.objP6 α β) :=
  (prog.toMinSumOfRatiosProgram.convexOn_objP6_of_affine_den hS hC.neg
    (fun n ↦ (hnum n).neg) hden (-α) hβ).neg.congr fun x _ ↦ by
      simp only [Pi.neg_apply, prog.objP6_toMinSumOfRatiosProgram, neg_neg]

/-- Maximization parametric necessity theorem when the denominators $B_n$ are affine on
`prog.feasibleSet` (Section 6, generalizing Lemma 7 without sign restrictions on $A_n$). -/
theorem isGlobalOptP6_of_isGlobalOptP5_affine_den [AddCommGroup E] [Module ℝ E]
    (prog : SumOfRatiosProgram E N M L) (hfeas_conv : Convex ℝ prog.feasibleSet)
    (hC : ConcaveOn ℝ prog.feasibleSet prog.baseObj)
    (hnum : ∀ n : Fin N, ConcaveOn ℝ prog.feasibleSet (prog.num n))
    (hden : ∀ n : Fin N,
      ConvexOn ℝ prog.feasibleSet (prog.den n) ∧ ConcaveOn ℝ prog.feasibleSet (prog.den n))
    (hden_pos : prog.DenPosOnFeasible)
    {xstar : E} {α : Fin N → ℝ} (hopt5 : prog.IsGlobalOptP5 xstar α) :
    (∀ n : Fin N, α n = prog.optimalAlpha xstar n) ∧
      prog.IsGlobalOptP6 α (prog.optimalBeta xstar) xstar := by
  obtain ⟨hopt4, hα⟩ := (prog.isGlobalOptP4_iff_isGlobalOptP5 hden_pos xstar α).mpr hopt5
  have hmin4 := (prog.isGlobalOptP4_iff_toMinSumOfRatiosProgram xstar).mp hopt4
  have hα_min : ∀ n : Fin N,
      (-α) n = prog.toMinSumOfRatiosProgram.optimalAlpha xstar n := fun n ↦ by
    simp [MinSumOfRatiosProgram.optimalAlpha_def, optimalAlpha_def, toMinSumOfRatiosProgram, hα n,
      neg_div]
  have hmin5 := (prog.toMinSumOfRatiosProgram.isGlobalMinP4_iff_isGlobalMinP5 hden_pos
    xstar (-α)).mp ⟨hmin4, hα_min⟩
  obtain ⟨_, hmin6⟩ := prog.toMinSumOfRatiosProgram.isGlobalMinP6_of_isGlobalMinP5_affine_den
    hfeas_conv hC.neg (fun n ↦ (hnum n).neg) hden hden_pos hmin5
  refine ⟨hα, hmin6.1, fun x' hx' ↦ ?_⟩
  have hle := hmin6.2 x' hx'
  have hbeta_eq : prog.toMinSumOfRatiosProgram.optimalBeta xstar = prog.optimalBeta xstar := rfl
  rw [hbeta_eq, prog.objP6_toMinSumOfRatiosProgram, prog.objP6_toMinSumOfRatiosProgram] at hle
  linarith

/-- Maximization parametric necessity theorem when $C, A_n$ are concave, $B_n > 0$ is convex, and
$A_n \ge 0$ on `prog.feasibleSet` (Section 6). -/
theorem isGlobalOptP6_of_isGlobalOptP5 [AddCommGroup E] [Module ℝ E]
    (prog : SumOfRatiosProgram E N M L) (hfeas_conv : Convex ℝ prog.feasibleSet)
    (hC : ConcaveOn ℝ prog.feasibleSet prog.baseObj)
    (hnum : ∀ n : Fin N, ConcaveOn ℝ prog.feasibleSet (prog.num n))
    (hden : ∀ n : Fin N, ConvexOn ℝ prog.feasibleSet (prog.den n))
    (hden_pos : prog.DenPosOnFeasible)
    (hnum_nonneg : ∀ n : Fin N, ∀ ⦃x : E⦄, x ∈ prog.feasibleSet → 0 ≤ prog.num n x)
    {xstar : E} {α : Fin N → ℝ} (hopt5 : prog.IsGlobalOptP5 xstar α) :
    (∀ n : Fin N, α n = prog.optimalAlpha xstar n) ∧
      (∀ n : Fin N, 0 ≤ α n) ∧
      prog.IsGlobalOptP6 α (prog.optimalBeta xstar) xstar := by
  obtain ⟨hopt4_full, hα⟩ := (prog.isGlobalOptP4_iff_isGlobalOptP5 hden_pos xstar α).mpr hopt5
  have ⟨hxstar, hopt4⟩ := hopt4_full
  have hα_nonneg : ∀ n : Fin N, 0 ≤ α n := fun n ↦ by
    rw [hα n, optimalAlpha_def]; exact div_nonneg (hnum_nonneg n hxstar) (hden_pos hxstar n).le
  refine ⟨hα, hα_nonneg, hxstar, fun x' hx' ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • xstar + t • x'
  have hγ_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → γ t ∈ prog.feasibleSet := fun ht ↦
    hfeas_conv hxstar hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  obtain ⟨MC, hMC_ge, hMC_tend⟩ := exists_tendsto_nhdsGT_ge_comp_segment hC hxstar hx'
  choose MA hMA_ge hMA_tend using fun n ↦
    exists_tendsto_nhdsGT_ge_comp_segment (hnum n) hxstar hx'
  choose LB hLB_le hLB_tend using fun n ↦
    exists_tendsto_nhdsGT_le_comp_segment (hden n) hxstar hx'
  have hLB_nonneg : ∀ n : Fin N, 0 ≤ LB n := fun n ↦
    ge_of_tendsto (hLB_tend n) <| eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
      (hden_pos (hγ_mem ⟨ht.1.le, ht.2.le⟩) n).le
  have hMA_zero_of_LB_zero : ∀ k : Fin N, LB k = 0 → MA k = 0 ∧ prog.num k xstar = 0 := by
    intro k hLBk
    have hMAk_le : MA k ≤ 0 := by
      have htend_prod := (tendsto_const_nhds (x := prog.objP4 xstar).sub hMC_tend).mul (hLB_tend k)
      rw [hLBk, mul_zero] at htend_prod
      refine le_of_tendsto_of_tendsto (hMA_tend k) htend_prod
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
      have hmem := hγ_mem ⟨ht.1.le, ht.2.le⟩
      have hsingle := Finset.single_le_sum
        (fun n _ ↦ div_nonneg (hnum_nonneg n hmem) (hden_pos hmem n).le) (Finset.mem_univ k)
      have h4 := hopt4 (γ t) hmem; rw [objP4_def] at h4
      have h4' : prog.num k (γ t) / prog.den k (γ t) ≤ prog.objP4 xstar - prog.baseObj (γ t) :=
        by linarith
      exact (div_le_iff₀ (hden_pos hmem k)).mp h4'
    have h0 := hnum_nonneg k hxstar
    exact ⟨le_antisymm hMAk_le (h0.trans (hMA_ge k)), le_antisymm ((hMA_ge k).trans hMAk_le) h0⟩
  have hnum_zero_or_LB_eq : ∀ n : Fin N, prog.num n xstar = 0 ∨ LB n = prog.den n xstar := by
    intro n
    rcases eq_or_lt_of_le (hLB_nonneg n) with hLB0 | hLB_pos
    · exact Or.inl (hMA_zero_of_LB_zero n hLB0.symm).2
    · classical
      let P : Finset (Fin N) := Finset.univ.filter fun m ↦ 0 < LB m
      have hnP : n ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hLB_pos⟩
      have hα_sum_P : ∑ m : Fin N, α m = ∑ m ∈ P, α m := by
        rw [← Finset.sum_subset (Finset.subset_univ P)]
        intro m _ hmP
        have hm0 := le_antisymm
          (not_lt.mp fun hlt ↦ hmP (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩)) (hLB_nonneg m)
        simp [hα m, optimalAlpha_def, (hMA_zero_of_LB_zero m hm0).2]
      have hlim_P : MC + ∑ m ∈ P, MA m / LB m ≤ prog.baseObj xstar + ∑ m ∈ P, α m := by
        have htend_P := hMC_tend.add <| tendsto_sum_finset P fun m hm ↦
          (hMA_tend m).div (hLB_tend m) (Finset.mem_filter.mp hm).2.ne'
        refine le_of_tendsto htend_P <| eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
        have hmem := hγ_mem ⟨ht.1.le, ht.2.le⟩
        have hsub : ∑ m ∈ P, prog.num m (γ t) / prog.den m (γ t) ≤
            ∑ m : Fin N, prog.num m (γ t) / prog.den m (γ t) :=
          Finset.sum_le_univ_sum_of_nonneg fun m ↦
            div_nonneg (hnum_nonneg m hmem) (hden_pos hmem m).le
        have h4 := hopt4 (γ t) hmem
        have hsum_α : ∑ m : Fin N, prog.num m xstar / prog.den m xstar = ∑ m ∈ P, α m := by
          rw [← hα_sum_P]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← optimalAlpha_def, hα m]
        simp only [objP4_def] at h4; dsimp only [Pi.div_apply]; linarith
      have hge1 : ∀ m ∈ P, prog.num m xstar / LB m ≤ MA m / LB m := fun m hm ↦
        div_le_div_of_nonneg_right (hMA_ge m) (Finset.mem_filter.mp hm).2.le
      have hge2 : ∀ m ∈ P, α m ≤ prog.num m xstar / LB m := fun m hm ↦ by
        rw [hα m, optimalAlpha_def]
        exact div_le_div_of_nonneg_left (hnum_nonneg m hxstar)
          (Finset.mem_filter.mp hm).2 (hLB_le m)
      have hsum_eq : ∑ m ∈ P, α m = ∑ m ∈ P, MA m / LB m := by
        have hle := Finset.sum_le_sum fun m hm ↦ (hge2 m hm).trans (hge1 m hm); linarith
      have heq_n : α n = MA n / LB n :=
        (Finset.sum_eq_sum_iff_of_le fun m hm ↦ (hge2 m hm).trans (hge1 m hm)).mp hsum_eq n hnP
      have hmid : prog.num n xstar / LB n = prog.num n xstar / prog.den n xstar := by
        have hα_def : α n = prog.num n xstar / prog.den n xstar := hα n
        linarith [hge1 n hnP, hge2 n hnP]
      rcases eq_or_ne (prog.num n xstar) 0 with h0 | hne
      · exact Or.inl h0
      · right
        rw [div_eq_div_iff hLB_pos.ne' (hden_pos hxstar n).ne'] at hmid
        exact mul_left_cancel₀ hne hmid.symm
  let d : Fin N → ℝ := fun n ↦ prog.num n x' - α n * prog.den n x'
  have hmin4_dual := (prog.isGlobalOptP4_iff_toMinSumOfRatiosProgram xstar).mp hopt4_full
  have hα_min : ∀ n : Fin N,
      (-α) n = prog.toMinSumOfRatiosProgram.optimalAlpha xstar n := fun n ↦ by
    simp [MinSumOfRatiosProgram.optimalAlpha_def, optimalAlpha_def, toMinSumOfRatiosProgram, hα n,
      neg_div]
  have hstep_neg : ∀ t ∈ Ioo (0 : ℝ) 1,
      (prog.baseObj x' - prog.baseObj xstar) + ∑ n : Fin N, d n / prog.den n (γ t) ≤ 0 := by
    intro t ht
    have hdual := prog.toMinSumOfRatiosProgram.step_pos_of_segment hfeas_conv hC.neg
      (fun n ↦ (hnum n).neg) hden_pos hxstar hmin4_dual.2 hα_min hx'
      (fun n s hs ↦ by
        have hb_s := (hden n).2 hxstar hx' (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
        simp only [smul_eq_mul] at hb_s
        have hm := mul_le_mul_of_nonneg_left hb_s (hα_nonneg n)
        simp only [toMinSumOfRatiosProgram, Pi.neg_apply]; linarith) ht
    dsimp only [toMinSumOfRatiosProgram, Pi.neg_apply] at hdual
    have hsum_neg : ∑ n : Fin N, (-prog.num n x' - -α n * prog.den n x') / prog.den n (γ t) =
        -∑ n : Fin N, d n / prog.den n (γ t) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by simp only [d]; ring
    linarith
  classical
  let P : Finset (Fin N) := Finset.univ.filter fun m ↦ 0 < LB m
  let Z : Finset (Fin N) := Finset.univ.filter fun m ↦ ¬ 0 < LB m
  have hLB_eq_zero_of_Z : ∀ m ∈ Z, LB m = 0 := fun m hm ↦
    le_antisymm (not_lt.mp (Finset.mem_filter.mp hm).2) (hLB_nonneg m)
  have hd_nn_of_Z : ∀ m ∈ Z, 0 ≤ d m := fun m hm ↦ by
    have hαm0 : α m = 0 := by
      simp [hα m, optimalAlpha_def, (hMA_zero_of_LB_zero m (hLB_eq_zero_of_Z m hm)).2]
    simp only [d, hαm0, zero_mul, sub_zero]; exact hnum_nonneg m hx'
  have hd_zero_of_Z : ∀ k ∈ Z, d k = 0 := by
    intro k hkZ
    have hLBk : LB k = 0 := hLB_eq_zero_of_Z k hkZ
    have hdk_le : d k ≤ 0 := by
      have htend_rhs := (tendsto_const_nhds (x := -(prog.baseObj x' - prog.baseObj xstar)).sub <|
        tendsto_sum_finset P fun m hm ↦ tendsto_const_nhds (x := d m).div (hLB_tend m)
          (Finset.mem_filter.mp hm).2.ne').mul (hLB_tend k)
      rw [hLBk, mul_zero] at htend_rhs
      refine ge_of_tendsto htend_rhs <| eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hmem := hγ_mem ⟨ht.1.le, ht.2.le⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ 0 < LB m)
        (fun m ↦ d m / prog.den m (γ t))
      have hk_le_Z := Finset.single_le_sum
        (fun m hm ↦ div_nonneg (hd_nn_of_Z m hm) (hden_pos hmem m).le) hkZ
      dsimp only [Pi.div_apply]
      exact (div_le_iff₀ (hden_pos hmem k)).mp (by linarith [hstep_neg t ht])
    exact le_antisymm hdk_le (hd_nn_of_Z k hkZ)
  have hlim_P : (prog.baseObj x' - prog.baseObj xstar) + ∑ m ∈ P, d m / LB m ≤ 0 :=
    le_of_tendsto (tendsto_const_nhds.add <| tendsto_sum_finset P fun m hm ↦
      tendsto_const_nhds.div (hLB_tend m) (Finset.mem_filter.mp hm).2.ne')
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
        have hZ_zero : ∑ m ∈ Z, d m / prog.den m (γ t) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by simp [hd_zero_of_Z m hm]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ 0 < LB m)
          (fun m ↦ d m / prog.den m (γ t))
        dsimp only [Pi.div_apply]; linarith [hstep_neg t ht])
  have hdom_P : ∀ m ∈ P, prog.optimalBeta xstar m * d m ≤ d m / LB m := fun m hm ↦ by
    rw [optimalBeta_def, one_div_mul_eq_div]
    rcases hnum_zero_or_LB_eq m with h0 | hLB_eq
    · have hαm0 : α m = 0 := by simp [hα m, optimalAlpha_def, h0]
      have hdm_nn : 0 ≤ d m := by simp only [d, hαm0, zero_mul, sub_zero]; exact hnum_nonneg m hx'
      exact div_le_div_of_nonneg_left hdm_nn (Finset.mem_filter.mp hm).2 (hLB_le m)
    · rw [hLB_eq]
  have hsum_beta_P :
      ∑ n : Fin N, prog.optimalBeta xstar n * d n = ∑ m ∈ P, prog.optimalBeta xstar m * d m := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ 0 < LB m)
      (fun m ↦ prog.optimalBeta xstar m * d m)
    have hZ0 : ∑ m ∈ Z, prog.optimalBeta xstar m * d m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [hd_zero_of_Z m hm]
    linarith
  have hstar_zero :
      ∑ n : Fin N, prog.optimalBeta xstar n * (prog.num n xstar - α n * prog.den n xstar) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      rw [hα n, optimalAlpha_def, div_mul_cancel₀ _ (hden_pos hxstar n).ne', sub_self, mul_zero]
  have hsum_le_P := Finset.sum_le_sum hdom_P
  simp only [objP6_def, hstar_zero, add_zero]
  change prog.baseObj x' + ∑ n : Fin N, α n + ∑ n : Fin N, prog.optimalBeta xstar n * d n ≤
    prog.baseObj xstar + ∑ n : Fin N, α n
  linarith

end SumOfRatiosProgram

/-! ### 4. Concrete Instantiations on `FDMANetwork` (§3.2, §5.1, §6) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Realization of Problem $\mathbb{P}_1$ (Eq. 4 `\label{problem:1}`) as a concrete inhabitant of
`SumOfRatiosProgram` with $M = N + 1$ convex inequality constraints and $L = 0$ equalities. -/
def toSumOfRatiosProgram (sys : FDMANetwork N) :
    SumOfRatiosProgram ((Fin N → ℝ) × (Fin N → ℝ)) N (N + 1) 0 where
  domain := {x | (∀ n : Fin N, 0 ≤ x.1 n) ∧ (∀ n : Fin N, 0 < x.2 n)}
  baseObj := fun _ ↦ 0
  num := fun n x ↦ sys.weightedUtility n (x.1 n) (x.2 n)
  den := fun n x ↦ x.1 n + sys.circuitPower n
  ineq := Fin.cases (fun x ↦ (∑ n : Fin N, x.2 n) - sys.bTotal)
    (fun n x ↦ sys.minRate n - sys.transmissionRate n (x.1 n) (x.2 n))
  eqCon := Fin.elim0

/-- Dual minimization realization of Problem $\mathbb{P}_1$ as a concrete inhabitant of
`MinSumOfRatiosProgram` (Appendix F, Eq. A.53). -/
def toMinSumOfRatiosProgram (sys : FDMANetwork N) :
    MinSumOfRatiosProgram ((Fin N → ℝ) × (Fin N → ℝ)) N (N + 1) 0 :=
  sys.toSumOfRatiosProgram.toMinSumOfRatiosProgram

/-- Feasibility of `(p, B)` in `sys.toSumOfRatiosProgram` is equivalent to `IsFeasibleP1`. -/
theorem isFeasible_toSumOfRatiosProgram_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.toSumOfRatiosProgram.IsFeasible (p, B) ↔ sys.IsFeasibleP1 p B := by
  simp only [SumOfRatiosProgram.isFeasible_iff, toSumOfRatiosProgram, mem_ofPred,
    Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ, sub_nonpos, IsEmpty.forall_iff, and_true,
    isFeasibleP1_iff]; tauto

/-- The feasible set of `sys.toSumOfRatiosProgram` coincides with `sys.feasibleSetP1`. -/
theorem feasibleSet_toSumOfRatiosProgram_eq (sys : FDMANetwork N) :
    sys.toSumOfRatiosProgram.feasibleSet = sys.feasibleSetP1 := by
  ext ⟨p, B⟩; exact sys.isFeasible_toSumOfRatiosProgram_iff p B

/-- Under `IsWellFormed`, `sys.toSumOfRatiosProgram` has positive denominators on `feasibleSet`. -/
theorem denPosOnFeasible_toSumOfRatiosProgram (sys : FDMANetwork N) (hwf : sys.IsWellFormed) :
    sys.toSumOfRatiosProgram.DenPosOnFeasible :=
  fun _ hx n ↦ sys.add_circuitPower_pos hwf n (hx.1.1 n)

/-- The $\mathbb{P}_4$ objective of `sys.toSumOfRatiosProgram` equals `sys.weightedSumUEE p B`. -/
@[simp]
theorem objP4_toSumOfRatiosProgram_eq (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.toSumOfRatiosProgram.objP4 (p, B) = sys.weightedSumUEE p B := by
  simp only [SumOfRatiosProgram.objP4_def, toSumOfRatiosProgram, zero_add, weightedSumUEE_def,
    sys.priorityWeight_mul_userUEE]

/-- Global optimality in `sys.toSumOfRatiosProgram` is equivalent to `sys.IsGlobalOptP1 p B`. -/
theorem isGlobalOptP4_toSumOfRatiosProgram_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.toSumOfRatiosProgram.IsGlobalOptP4 (p, B) ↔ sys.IsGlobalOptP1 p B := by
  simp only [SumOfRatiosProgram.isGlobalOptP4_iff, Prod.forall,
    isFeasible_toSumOfRatiosProgram_iff, objP4_toSumOfRatiosProgram_eq, isGlobalOptP1_iff]

/-- Epigraph feasibility in `sys.toSumOfRatiosProgram` is equivalent to `sys.IsFeasibleP2 p B β`. -/
theorem isFeasibleP5_toSumOfRatiosProgram_iff (sys : FDMANetwork N) (p B β : Fin N → ℝ) :
    sys.toSumOfRatiosProgram.IsFeasibleP5 (p, B) β ↔ sys.IsFeasibleP2 p B β := by
  rw [SumOfRatiosProgram.isFeasibleP5_iff, sys.isFeasible_toSumOfRatiosProgram_iff,
    isFeasibleP2_iff]; rfl

/-- Epigraph optimality in `sys.toSumOfRatiosProgram` is equivalent to `sys.IsGlobalOptP2 p B β`. -/
theorem isGlobalOptP5_toSumOfRatiosProgram_iff (sys : FDMANetwork N) (p B β : Fin N → ℝ) :
    sys.toSumOfRatiosProgram.IsGlobalOptP5 (p, B) β ↔ sys.IsGlobalOptP2 p B β := by
  have hobj5 : ∀ p' B' β' : Fin N → ℝ,
      sys.toSumOfRatiosProgram.objP5 (p', B') β' = objP2 β' := fun _ _ _ ↦ zero_add _
  simp only [SumOfRatiosProgram.isGlobalOptP5_iff, Prod.forall,
    isFeasibleP5_toSumOfRatiosProgram_iff, hobj5, isGlobalOptP2_iff]

/-- Parametric optimality in `sys.toSumOfRatiosProgram` is equivalent to `IsGlobalOptP3`. -/
theorem isGlobalOptP6_toSumOfRatiosProgram_iff (sys : FDMANetwork N) (β ν p B : Fin N → ℝ) :
    sys.toSumOfRatiosProgram.IsGlobalOptP6 β ν (p, B) ↔ sys.IsGlobalOptP3 β ν p B := by
  have hobj6 : ∀ p' B' : Fin N → ℝ,
      sys.toSumOfRatiosProgram.objP6 β ν (p', B') = objP2 β + sys.objP3 β ν p' B' := fun _ _ ↦ by
    simp [SumOfRatiosProgram.objP6_def, toSumOfRatiosProgram, objP2_def, objP3_def,
      parametricTermP3_def]
  simp only [SumOfRatiosProgram.isGlobalOptP6_iff, Prod.forall,
    isFeasible_toSumOfRatiosProgram_iff, hobj6, add_le_add_iff_left, isGlobalOptP3_iff]

/-- Feasibility in `sys.toMinSumOfRatiosProgram` is equivalent to `sys.IsFeasibleP1 p B`. -/
theorem isFeasible_toMinSumOfRatiosProgram_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.toMinSumOfRatiosProgram.IsFeasible (p, B) ↔ sys.IsFeasibleP1 p B :=
  sys.isFeasible_toSumOfRatiosProgram_iff p B

/-- The $\mathbb{P}_4$ objective of `sys.toMinSumOfRatiosProgram` is `-sys.weightedSumUEE p B`. -/
@[simp]
theorem objP4_toMinSumOfRatiosProgram_eq (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.toMinSumOfRatiosProgram.objP4 (p, B) = -sys.weightedSumUEE p B := by
  rw [toMinSumOfRatiosProgram, SumOfRatiosProgram.objP4_toMinSumOfRatiosProgram,
    sys.objP4_toSumOfRatiosProgram_eq]

/-- Global minimization in `sys.toMinSumOfRatiosProgram` is equivalent to `IsGlobalOptP1`. -/
theorem isGlobalMinP4_toMinSumOfRatiosProgram_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.toMinSumOfRatiosProgram.IsGlobalMinP4 (p, B) ↔ sys.IsGlobalOptP1 p B := by
  rw [toMinSumOfRatiosProgram,
    ← sys.toSumOfRatiosProgram.isGlobalOptP4_iff_toMinSumOfRatiosProgram,
    sys.isGlobalOptP4_toSumOfRatiosProgram_iff]

end FDMANetwork

end Papers.arxiv_2303_04683
