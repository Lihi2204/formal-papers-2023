module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05414/README.md.
-/

public import Papers.arxiv_2312_05414.FatouCoord
public import Papers.arxiv_2312_05414.MeasureConvergence
public import PaperLib.Dynamics.Complex.FatouJulia

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 6.2: Universal Distance and Strip Bounds for Fisher Zeros

Formalization of Section 6.2, Theorem 6.1, and Theorem 1.5 of Shaosong Liu, *Fisher Zeros and its
Critical Behavior for the Ising Model on Sierpinski Gasket* (`arXiv:2312.05414`), under standard
Lean axioms.

We define the iterated preimage sets $\mathfrak{P} = \bigcup_{j \ge 0} f^{-j}(-1)$ and
$\bigcup_{n \ge 0} f^{-n}(-3)$ of the renormalization rational map
$f(x) = (x^2 - x + 4)/(x + 3)$ whose union `allZerosSet` forms the complex zeros of all
partition-function numerator polynomials $M_n(x)$, prove that $\{\Re(x) < -3\}$ lies in the
Fatou set of $f$, establish the preimage-tree decomposition into a bounded seed rectangle
$\{-3 \le \Re(x) \le 16\}$ and forward orbits under the inverse branch $h = \text{invBranchH}$,
and use the univalent Fatou coordinate $F$ from Section 6.1 to prove that `closure allZerosSet` and
`closure preimageSetP` have strictly positive distance to $[0, \infty)$ and lie inside a horizontal
strip $[-3, \infty) \times [-R, R]$.

## Main declarations

- `Papers.arxiv_2312_05414.preimageAt`, `Papers.arxiv_2312_05414.preimageSetP`,
  `Papers.arxiv_2312_05414.polePreimageAt`, `Papers.arxiv_2312_05414.allZerosSet`: iterated
  preimage sets of $-1$ and $-3$ under $f(x) = (x^2 - x + 4)/(x + 3)$.
- `Papers.arxiv_2312_05414.coe_fiberF_neg_one_eq_preimageAt`,
  `Papers.arxiv_2312_05414.coe_fiberF_neg_three_eq_polePreimageAt`,
  `Papers.arxiv_2312_05414.allZerosSet_eq_iUnion_roots_polyM`: exact coincidence between
  `fiberF`, `preimageAt`/`polePreimageAt`, and the complex roots of $M_n$.
- `Papers.arxiv_2312_05414.leftHalfPlaneNegThree_subset_fatouSet`,
  `Papers.arxiv_2312_05414.re_ge_neg_three_of_mem_allZerosSet`,
  `Papers.arxiv_2312_05414.disjoint_allZerosSet_nonnegReal`: Fatou containment of
  $\{\Re(x) < -3\}$, lower bound $\Re(z) \ge -3$, and disjointness of `allZerosSet` from
  $[0, \infty)$.
- `Papers.arxiv_2312_05414.seedSet`, `Papers.arxiv_2312_05414.exists_bound_seedSet`,
  `Papers.arxiv_2312_05414.exists_seed_iterate_invBranchH`: boundedness of the seed region
  $\{\Re(z) \le 16\}$ and representation of all zeros with $\Re(z) > 16$ as $h^{\circ k}(z_0)$
  from seeds in $\{11 < \Re(z_0) \le 16\}$.
- `Papers.arxiv_2312_05414.exists_pos_dist_closure_allZerosSet_nonnegReal`,
  `Papers.arxiv_2312_05414.exists_pos_dist_closure_iUnion_roots_polyM_nonnegReal`,
  `Papers.arxiv_2312_05414.exists_pos_dist_closure_preimageSetP_nonnegReal`,
  `Papers.arxiv_2312_05414.exists_strip_closure_allZerosSet`,
  `Papers.arxiv_2312_05414.exists_strip_closure_preimageSetP`: universal positive distance to
  $[0, \infty)$ and uniform horizontal strip containment (Theorem 6.1,
  and Theorem 1.5).

## Source correspondence

- `\label{positive distance for zeros and real line}` (Theorem 1.5):
  `allZerosSet_eq_iUnion_roots_polyM`, `exists_pos_dist_closure_allZerosSet_nonnegReal`,
  `exists_pos_dist_closure_iUnion_roots_polyM_nonnegReal`.
- `\label{positive distance}` (Theorem 6.1, items 1 and 2):
  `exists_pos_dist_closure_preimageSetP_nonnegReal`, `exists_strip_closure_preimageSetP`,
  `exists_strip_closure_allZerosSet`.
- Section 6.2 (`\label{location of Cn}` and preimage-tree lemmas):
  `leftHalfPlaneNegThree_subset_fatouSet`, `re_ge_neg_three_of_mem_allZerosSet`,
  `disjoint_allZerosSet_nonnegReal`, `exists_bound_seedSet`, `exists_seed_iterate_invBranchH`.

## Formalization Notes

None (Section 6.2 strip and forward-orbit errata and their repairs live in `JuliaSetSupport`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05414

open Complex Filter Metric Set Topology

/-! ### Iterated Preimage Sets of $-1$ and $-3$ under $f(x) = (x^2 - x + 4)/(x + 3)$ -/

/-- The $j$-th iterated preimage set $f^{-j}(-1)$ under $f(x) = (x^2 - x + 4)/(x + 3)$. -/
def preimageAt : ℕ → Set ℂ
  | 0 => {-1}
  | j + 1 => {x : ℂ | x ≠ -3 ∧ ratF x ∈ preimageAt j}

@[simp]
theorem preimageAt_zero : preimageAt 0 = {-1} := rfl

@[simp]
theorem preimageAt_succ (j : ℕ) :
    preimageAt (j + 1) = {x : ℂ | x ≠ -3 ∧ ratF x ∈ preimageAt j} := rfl

theorem mem_preimageAt_zero {x : ℂ} : x ∈ preimageAt 0 ↔ x = -1 := Iff.rfl

theorem mem_preimageAt_succ {j : ℕ} {x : ℂ} :
    x ∈ preimageAt (j + 1) ↔ x ≠ -3 ∧ ratF x ∈ preimageAt j := Iff.rfl

/-- The union $\mathfrak{P} = \bigcup_{j=0}^{\infty} f^{-j}(-1)$ of all iterated preimages of
$-1$ under $f$. -/
def preimageSetP : Set ℂ := ⋃ j : ℕ, preimageAt j

theorem preimageSetP_def : preimageSetP = ⋃ j : ℕ, preimageAt j := rfl

@[simp, grind =]
theorem mem_preimageSetP {x : ℂ} : x ∈ preimageSetP ↔ ∃ j : ℕ, x ∈ preimageAt j :=
  Set.mem_iUnion

/-- The $n$-th iterated preimage set $f^{-n}(-3)$ of the pole $-3$ under $f$. -/
def polePreimageAt : ℕ → Set ℂ
  | 0 => {-3}
  | n + 1 => {x : ℂ | x ≠ -3 ∧ ratF x ∈ polePreimageAt n}

@[simp]
theorem polePreimageAt_zero : polePreimageAt 0 = {-3} := rfl

@[simp]
theorem polePreimageAt_succ (n : ℕ) :
    polePreimageAt (n + 1) = {x : ℂ | x ≠ -3 ∧ ratF x ∈ polePreimageAt n} := rfl

theorem mem_polePreimageAt_zero {x : ℂ} : x ∈ polePreimageAt 0 ↔ x = -3 := Iff.rfl

theorem mem_polePreimageAt_succ {n : ℕ} {x : ℂ} :
    x ∈ polePreimageAt (n + 1) ↔ x ≠ -3 ∧ ratF x ∈ polePreimageAt n := Iff.rfl

/-- The set $\mathfrak{P} \cup \bigcup_{n=0}^{\infty} f^{-n}(-3)$ of all complex zeros of all
numerator polynomials $M_n(x)$ ($n \ge 0$). -/
def allZerosSet : Set ℂ := preimageSetP ∪ ⋃ n : ℕ, polePreimageAt n

theorem allZerosSet_def : allZerosSet = preimageSetP ∪ ⋃ n : ℕ, polePreimageAt n := rfl

@[simp, grind =]
theorem mem_allZerosSet {x : ℂ} :
    x ∈ allZerosSet ↔ x ∈ preimageSetP ∨ ∃ n : ℕ, x ∈ polePreimageAt n := by
  simp [allZerosSet_def]

theorem preimageSetP_subset_allZerosSet : preimageSetP ⊆ allZerosSet := Set.subset_union_left

/-! ### Left Half-Plane Fatou Containment and Disjointness from $[0, \infty)$ -/

private lemma ratF_eq_sub_four_add_sixteen_div {x : ℂ} (hx : x ≠ -3) :
    ratF x = x - 4 + 16 / (x + 3) := by
  have hx3 : x + 3 ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
  rw [ratF_apply]
  field_simp [hx3]
  ring

private lemma re_ratF_lt_sub_four_of_re_lt_neg_three {x : ℂ} (hx : x.re < -3) :
    (ratF x).re < x.re - 4 := by
  have hx3_re : (x + 3).re < 0 := by simp; linarith
  have hx3_ne : x + 3 ≠ 0 := fun h ↦ by simp [h] at hx3_re
  have hx_ne : x ≠ -3 := fun h ↦ by simp [h] at hx
  have hinv_re : (16 / (x + 3)).re < 0 := by
    rw [div_eq_mul_inv, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.inv_re]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (div_neg_of_neg_of_pos hx3_re (Complex.normSq_pos.mpr hx3_ne))
  rw [ratF_eq_sub_four_add_sixteen_div hx_ne]
  simp only [add_re, sub_re]
  norm_num
  linarith

/-- Iterates of $f$ drift to $-\infty$ in real part on $\{\Re(x) < -3\}$ (Section 6.2). -/
theorem re_iterate_ratF_le_of_re_lt_neg_three {x : ℂ} (hx : x.re < -3) (n : ℕ) :
    (ratF^[n] x).re ≤ x.re - 4 * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk_re : (ratF^[k] x).re < -3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep := re_ratF_lt_sub_four_of_re_lt_neg_three hk_re
      push_cast
      linarith

/-- Strict real-part drift $\Re(f^{\circ n}(x)) < \Re(x) - 4n$ for $n \ge 1$ on
$\{\Re(x) < -3\}$. -/
theorem re_iterate_ratF_lt_of_re_lt_neg_three {x : ℂ} (hx : x.re < -3) {n : ℕ} (hn : 1 ≤ n) :
    (ratF^[n] x).re < x.re - 4 * (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Function.iterate_succ_apply']
  have hk_re : (ratF^[k] x).re < -3 := by
    linarith [re_iterate_ratF_le_of_re_lt_neg_three hx k, Nat.cast_nonneg (α := ℝ) k]
  have hstep := re_ratF_lt_sub_four_of_re_lt_neg_three hk_re
  have hih := re_iterate_ratF_le_of_re_lt_neg_three hx k
  push_cast
  linarith

private lemma differentiableOn_iterate_ratF_leftHalfPlaneNegThree (n : ℕ) :
    DifferentiableOn ℂ (ratF^[n]) {x : ℂ | x.re < -3} := by
  have hrat : DifferentiableOn ℂ ratF {x : ℂ | x.re < -3} := by
    intro x hx
    have hx_re : x.re < -3 := hx
    have hx3 : x + 3 ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
    have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 2 - z + 4) x :=
      ((differentiableAt_id.pow 2).sub differentiableAt_id).add (differentiableAt_const 4)
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z + 3) x :=
      differentiableAt_id.add (differentiableAt_const 3)
    exact (hnum.div hden hx3).differentiableWithinAt
  induction n with
  | zero => simpa using differentiableOn_id
  | succ k ih =>
      rw [Function.iterate_succ']
      exact hrat.comp ih fun x hx ↦ by
        simp only [mem_ofPred_eq] at hx ⊢
        linarith [re_iterate_ratF_le_of_re_lt_neg_three hx k, Nat.cast_nonneg (α := ℝ) k]

private lemma exists_const_or_strictMono_subseq (k : ℕ → ℕ) :
    (∃ N : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, k (φ j) = N) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k ∘ φ) := by
  classical
  by_cases hfin : (Set.range k).Finite
  · left
    have : Finite (Set.range k) := hfin
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k))
    have hinf : {n : ℕ | k n = y.1}.Infinite :=
      (Set.infinite_coe_iff.mp hy).mono fun _ hn ↦ congrArg Subtype.val (mem_singleton_iff.mp hn)
    exact ⟨y.1, Nat.nth (fun n ↦ k n = y.1), Nat.nth_strictMono hinf,
      fun j ↦ Nat.nth_mem_of_infinite hinf j⟩
  · right
    have hinf : (Set.range k).Infinite := Set.not_finite.mp hfin
    have hchoose : ∀ M : ℕ, ∃ j > M, k M < k j := fun M ↦ by
      obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hinf.exists_gt (Finset.sup (Finset.range (M + 1)) k)
      refine ⟨j, ?_, (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans_lt
        hy⟩
      by_contra hle
      exact hy.not_ge
        (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))
    choose next hnext_gt hnext_k using hchoose
    let φ : ℕ → ℕ := fun j ↦ next^[j] 0
    refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ ?_, strictMono_nat_of_lt_succ fun j ↦ ?_⟩
    · simpa [φ, Function.iterate_succ_apply'] using hnext_gt (φ j)
    · simpa [φ, Function.iterate_succ_apply'] using hnext_k (φ j)

/-- The open left half-plane $\mathbb{H}_{-3} = \{x \in \mathbb{C} \mid \Re(x) < -3\}$ lies in
the Fatou set of $f$ (Section 6.2, Lemma 6.4). -/
theorem leftHalfPlaneNegThree_subset_fatouSet :
    {x : ℂ | x.re < -3} ⊆ Dynamics.fatouSet ratF := by
  let U : Set ℂ := {x : ℂ | x.re < -3}
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hUconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · have h1 : a * x.re < a * (-3) := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * y.re ≤ b * (-3) := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have hUc : IsConnected U := hUconv.isConnected ⟨-4, by simp [U]; norm_num⟩
  intro z₀ hz₀
  refine ⟨U, hUo, hUc, hz₀, fun g hg ↦ ?_⟩
  choose k hk using hg
  rcases exists_const_or_strictMono_subseq k with ⟨N, φ, hφ, hconst⟩ | ⟨φ, hφ, hkφ⟩
  · refine ⟨φ, hφ, Or.inl ⟨ratF^[N], differentiableOn_iterate_ratF_leftHalfPlaneNegThree N, ?_⟩⟩
    have hconst_unif : TendstoUniformlyOn (fun _ : ℕ ↦ ratF^[N]) (ratF^[N]) atTop U :=
      fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu
    refine hconst_unif.tendstoLocallyUniformlyOn.congr fun j z _ ↦ ?_
    have hgk : ratF^[k (φ j)] = g (φ j) := hk (φ j)
    rw [← hgk, hconst j]
  · refine ⟨φ, hφ, Or.inr fun K hKU _ M ↦ ?_⟩
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp hkφ.tendsto_atTop
      (eventually_ge_atTop ((M - 3) / 4))] with j hj z hz
    have hj_val : (M - 3) / 4 ≤ (k (φ j) : ℝ) := hj
    have hj' : M - 3 ≤ 4 * (k (φ j) : ℝ) := by linarith
    have hgk : ratF^[k (φ j)] = g (φ j) := hk (φ j)
    have hre : (ratF^[k (φ j)] z).re ≤ z.re - 4 * (k (φ j) : ℝ) :=
      re_iterate_ratF_le_of_re_lt_neg_three (hKU hz) (k (φ j))
    have hz_lt : z.re < -3 := hKU hz
    have hnorm_ge : M ≤ ‖ratF^[k (φ j)] z‖ := by
      have hneg_le : -(ratF^[k (φ j)] z).re ≤ ‖ratF^[k (φ j)] z‖ := by
        simpa using Complex.re_le_norm (-(ratF^[k (φ j)] z))
      linarith
    change M ≤ ‖g (φ j) z‖
    rw [← hgk]
    exact hnorm_ge

/-- Every point $z \in \mathfrak{P} \cup \bigcup_{n \ge 0} f^{-n}(-3)$ satisfies $\Re(z) \ge -3$. -/
theorem re_ge_neg_three_of_mem_allZerosSet {z : ℂ} (hz : z ∈ allZerosSet) : -3 ≤ z.re := by
  by_contra hlt
  push Not at hlt
  have hpre : ∀ j : ℕ, ∀ w ∈ preimageAt j, ¬w.re < -3 := by
    intro j
    induction j with
    | zero =>
        intro w hw hw_lt
        rw [mem_preimageAt_zero] at hw
        simp [hw] at hw_lt
    | succ m ih =>
        intro w hw hw_lt
        rw [mem_preimageAt_succ] at hw
        exact ih (ratF w) hw.2 (by linarith [re_ratF_lt_sub_four_of_re_lt_neg_three hw_lt])
  have hpole : ∀ n : ℕ, ∀ w ∈ polePreimageAt n, ¬w.re < -3 := by
    intro n
    induction n with
    | zero =>
        intro w hw hw_lt
        rw [mem_polePreimageAt_zero] at hw
        simp [hw] at hw_lt
    | succ m ih =>
        intro w hw hw_lt
        rw [mem_polePreimageAt_succ] at hw
        exact ih (ratF w) hw.2 (by linarith [re_ratF_lt_sub_four_of_re_lt_neg_three hw_lt])
  rcases mem_allZerosSet.mp hz with hP | ⟨n, hn⟩
  · obtain ⟨j, hj⟩ := mem_preimageSetP.mp hP
    exact hpre j z hj hlt
  · exact hpole n z hn hlt

private lemma ratF_ofReal_ge_one {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : ℝ, 1 ≤ u ∧ ratF (t : ℂ) = (u : ℂ) := by
  refine ⟨(t ^ 2 - t + 4) / (t + 3), ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (t - 1)]
  · rw [ratF_apply]
    push_cast
    rfl

/-- No nonnegative real number lies in `allZerosSet`. -/
theorem notMem_allZerosSet_of_nonneg_real {t : ℝ} (ht : 0 ≤ t) : (t : ℂ) ∉ allZerosSet := by
  have hpre : ∀ j : ℕ, ∀ s : ℝ, 0 ≤ s → (s : ℂ) ∉ preimageAt j := by
    intro j
    induction j with
    | zero =>
        intro s hs hmem
        rw [mem_preimageAt_zero] at hmem
        have := congr_arg Complex.re hmem
        simp at this
        linarith
    | succ m ih =>
        intro s hs hmem
        rw [mem_preimageAt_succ] at hmem
        obtain ⟨u, hu1, hrat⟩ := ratF_ofReal_ge_one hs
        rw [hrat] at hmem
        exact ih u (by linarith) hmem.2
  have hpole : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → (s : ℂ) ∉ polePreimageAt n := by
    intro n
    induction n with
    | zero =>
        intro s hs hmem
        rw [mem_polePreimageAt_zero] at hmem
        have := congr_arg Complex.re hmem
        simp at this
        linarith
    | succ m ih =>
        intro s hs hmem
        rw [mem_polePreimageAt_succ] at hmem
        obtain ⟨u, hu1, hrat⟩ := ratF_ofReal_ge_one hs
        rw [hrat] at hmem
        exact ih u (by linarith) hmem.2
  intro hmem
  rcases mem_allZerosSet.mp hmem with hP | ⟨n, hn⟩
  · obtain ⟨j, hj⟩ := mem_preimageSetP.mp hP
    exact hpre j t ht hj
  · exact hpole n t ht hn

/-- The zero set `allZerosSet` is disjoint from $[0, \infty) \subset \mathbb{C}$. -/
theorem disjoint_allZerosSet_nonnegReal :
    Disjoint allZerosSet {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  rw [Set.disjoint_left]
  intro z hz ⟨him, hre⟩
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl him
  rw [hzeq] at hz
  exact notMem_allZerosSet_of_nonneg_real hre hz

/-! ### Preimage Tree Decomposition via the Inverse Branch $h$ -/

private lemma notMem_seg_of_mem_rightHalfPlaneTen {y : ℂ} (hy : y ∈ rightHalfPlaneTen) :
    y ∉ closedSegmentNegFifteenOne := by
  rw [mem_closedSegmentNegFifteenOne]
  intro ⟨_, _, hle⟩
  linarith [mem_rightHalfPlaneTen.mp hy]

/-- For $y \in \mathbb{H}_0$, the conjugate preimage $y + 1 - h(y)$ lies inside the unit disk
centered at $-3$. -/
theorem norm_sub_invBranchH_add_four_lt_one {y : ℂ} (hy : y ∈ rightHalfPlaneTen) :
    ‖y + 1 - invBranchH y + 3‖ < 1 := by
  have hy_not : y ∉ closedSegmentNegFifteenOne := notMem_seg_of_mem_rightHalfPlaneTen hy
  have hy10 : 10 < y.re := mem_rightHalfPlaneTen.mp hy
  have hy7 : y + 7 ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  set s := principalSqrt (quadDiscrA y)
  have hs_re : 15 / 17 < s.re := re_principalSqrt_quadDiscrA_gt hy
  have hs1 : s + 1 ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h
    simp at this
    linarith
  have hsq : s ^ 2 = quadDiscrA y :=
    principalSqrt_sq (quadDiscrA_mem_slitPlane hy_not)
  have hdiff : (y + 7) ^ 2 * (s ^ 2 - 1) = -64 := by
    rw [hsq, quadDiscrA_def]
    field_simp [hy7]
    ring
  have hsub_eq : y + 1 - invBranchH y + 3 = 32 / ((y + 7) * (s + 1)) := by
    rw [invBranchH_def, eq_div_iff (mul_ne_zero hy7 hs1)]
    linear_combination -(1 / 2 : ℂ) * hdiff
  rw [hsub_eq, norm_div, norm_mul, show (32 : ℂ) = ((32 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hy7_norm : 17 < ‖y + 7‖ := by
    have hre : 17 < (y + 7).re := by simp; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hs1_norm : 32 / 17 < ‖s + 1‖ := by
    have hre : 32 / 17 < (s + 1).re := by simp; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hdenom : 32 < ‖y + 7‖ * ‖s + 1‖ := by nlinarith
  rw [div_lt_one (by linarith)]
  exact hdenom

/-- For $y \in \mathbb{H}_0$, the two solutions $x \ne -3$ to $f(x) = y$ are $x = h(y)$ and
$x = y + 1 - h(y)$. -/
theorem eq_invBranchH_or_eq_sub_invBranchH_of_ratF_eq {y x : ℂ}
    (hy : y ∈ rightHalfPlaneTen) (hx : x ≠ -3) (hfx : ratF x = y) :
    x = invBranchH y ∨ x = y + 1 - invBranchH y := by
  have hy_not : y ∉ closedSegmentNegFifteenOne := notMem_seg_of_mem_rightHalfPlaneTen hy
  have hx3 : x + 3 ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
  have hh3 : invBranchH y + 3 ≠ 0 := fun h ↦
    invBranchH_ne_neg_three hy_not (eq_neg_of_add_eq_zero_left h)
  have hx_poly : x ^ 2 - x + 4 = y * (x + 3) := by
    rw [ratF_apply, div_eq_iff hx3] at hfx
    exact hfx
  have hh_poly : invBranchH y ^ 2 - invBranchH y + 4 = y * (invBranchH y + 3) := by
    have hrat := ratF_invBranchH hy_not
    rw [ratF_apply, div_eq_iff hh3] at hrat
    exact hrat
  have hfac : (x - invBranchH y) * (x - (y + 1 - invBranchH y)) = 0 := by
    linear_combination hx_poly - hh_poly
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (eq_of_sub_eq_zero h1)
  · exact Or.inr (eq_of_sub_eq_zero h2)

/-- Any preimage $x \ne -3$ of a point with $\Re(f(x)) \le 11$ satisfies $\Re(x) \le 16$. -/
theorem re_le_sixteen_of_ratF_re_le_eleven {x : ℂ} (hx : x ≠ -3) (hfx : (ratF x).re ≤ 11) :
    x.re ≤ 16 := by
  by_contra hgt
  push Not at hgt
  have hx3_norm : 19 < ‖x + 3‖ := by
    have hre : 19 < (x + 3).re := by simp; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hdiv_norm : ‖16 / (x + 3)‖ < 1 := by
    rw [norm_div, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), div_lt_one (by linarith)]
    linarith
  have hdiv_re : -1 < (16 / (x + 3)).re := by
    have habs : |(16 / (x + 3)).re| < 1 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hdiv_norm
    exact (abs_lt.mp habs).1
  rw [ratF_eq_sub_four_add_sixteen_div hx] at hfx
  simp only [add_re, sub_re] at hfx
  norm_num at hfx
  linarith

/-- The bounded seed subset of `allZerosSet` in the half-plane $\{\Re(z) \le 16\}$. -/
def seedSet : Set ℂ := allZerosSet ∩ {z : ℂ | z.re ≤ 16}

theorem seedSet_def : seedSet = allZerosSet ∩ {z : ℂ | z.re ≤ 16} := rfl

@[simp, grind =]
theorem mem_seedSet {z : ℂ} : z ∈ seedSet ↔ z ∈ allZerosSet ∧ z.re ≤ 16 := Iff.rfl

private lemma ratF_step_of_abs_im_gt_twenty_five {w : ℂ} (hw : w ∈ allZerosSet)
    (_hre_hi : w.re ≤ 16) (him_gt : 25 < |w.im|) :
    ratF w ∈ allZerosSet ∧ (ratF w).re < w.re - 3 ∧ |w.im| - 1 ≤ |(ratF w).im| := by
  have hw_ne_neg1 : w ≠ -1 := fun h ↦ by simp [h] at him_gt; norm_num at him_gt
  have hw_ne_neg3 : w ≠ -3 := fun h ↦ by simp [h] at him_gt; norm_num at him_gt
  have hw_all : ratF w ∈ allZerosSet := by
    rcases mem_allZerosSet.mp hw with hP | ⟨n, hn⟩
    · obtain ⟨j, hj⟩ := mem_preimageSetP.mp hP
      cases j with
      | zero => exact False.elim (hw_ne_neg1 hj)
      | succ m => exact preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨m, hj.2⟩)
    · cases n with
      | zero => exact False.elim (hw_ne_neg3 hn)
      | succ m => exact mem_allZerosSet.mpr (Or.inr ⟨m, hn.2⟩)
  have hw3_norm : 25 < ‖w + 3‖ := by
    have him : 25 < |(w + 3).im| := by simp only [add_im, im_ofNat, add_zero]; exact him_gt
    exact lt_of_lt_of_le him (Complex.abs_im_le_norm _)
  have hdiv_norm : ‖16 / (w + 3)‖ < 1 := by
    rw [norm_div, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), div_lt_one (by linarith)]
    linarith
  have hdiv_re : (16 / (w + 3)).re < 1 :=
    (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hdiv_norm)).2
  have hdiv_im : |(16 / (w + 3)).im| < 1 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hdiv_norm
  refine ⟨hw_all, ?_, ?_⟩
  · rw [ratF_eq_sub_four_add_sixteen_div hw_ne_neg3]
    simp only [add_re, sub_re]; norm_num; linarith
  · rw [ratF_eq_sub_four_add_sixteen_div hw_ne_neg3]
    simp only [add_im, sub_im]; norm_num
    have htri := abs_sub_abs_le_abs_sub w.im (-(16 / (w + 3)).im)
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith

/-- The seed set `seedSet` is contained in the compact rectangle $[-3, 16] \times [-32, 32]$. -/
theorem exists_bound_seedSet :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ seedSet, -3 ≤ z.re ∧ z.re ≤ 16 ∧ |z.im| ≤ R₀ := by
  refine ⟨32, by norm_num, fun z hz_seed ↦ ?_⟩
  obtain ⟨hz_all, hz_re⟩ := hz_seed
  refine ⟨re_ge_neg_three_of_mem_allZerosSet hz_all, hz_re, ?_⟩
  by_contra him_gt
  push Not at him_gt
  have hiter : ∀ k : ℕ, k ≤ 7 →
      ratF^[k] z ∈ allZerosSet ∧ (ratF^[k] z).re ≤ 16 - 3 * (k : ℝ) ∧
        32 - (k : ℝ) < |(ratF^[k] z).im| := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨by simpa using hz_all, by simpa using hz_re, by simpa using him_gt⟩
    | succ m ih =>
        intro hm7
        obtain ⟨hm_all, hm_re, hm_im⟩ := ih (by omega)
        have hm_re16 : (ratF^[m] z).re ≤ 16 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hm_im25 : 25 < |(ratF^[m] z).im| := by
          have : (m : ℝ) ≤ 6 := by exact_mod_cast (by omega : m ≤ 6)
          linarith
        obtain ⟨h1, h2, h3⟩ := ratF_step_of_abs_im_gt_twenty_five hm_all hm_re16 hm_im25
        rw [Function.iterate_succ_apply']
        refine ⟨h1, ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
  obtain ⟨h7_all, h7_re, _⟩ := hiter 7 le_rfl
  have hge := re_ge_neg_three_of_mem_allZerosSet h7_all
  have h7_cast : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7_cast] at h7_re
  linarith

/-- Every point $z \in \text{allZerosSet}$ with $\Re(z) > 16$ is of the form $h^{\circ k}(z_0)$
for some $k \ge 1$ and some seed $z_0 \in \text{allZerosSet}$ with $11 < \Re(z_0) \le 16$. -/
theorem exists_seed_iterate_invBranchH {z : ℂ} (hz : z ∈ allZerosSet) (hre : 16 < z.re) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ z₀ ∈ allZerosSet ∩ {w : ℂ | 11 < w.re ∧ w.re ≤ 16},
      z = invBranchH^[k] z₀ := by
  have hdepth : ∀ d : ℕ, ∀ w ∈ preimageAt d ∪ polePreimageAt d, 16 < w.re →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ z₀ ∈ allZerosSet ∩ {u : ℂ | 11 < u.re ∧ u.re ≤ 16},
        w = invBranchH^[k] z₀ := by
    intro d
    induction d with
    | zero =>
        intro w hw hw_re
        rcases hw with h1 | h3
        · rw [mem_preimageAt_zero] at h1; simp [h1] at hw_re; linarith
        · rw [mem_polePreimageAt_zero] at h3; simp [h3] at hw_re; linarith
    | succ m ih =>
        intro w hw hw_re
        have hw_step : w ≠ -3 ∧ ratF w ∈ preimageAt m ∪ polePreimageAt m := by
          rcases hw with h1 | h3
          · exact ⟨h1.1, Or.inl h1.2⟩
          · exact ⟨h3.1, Or.inr h3.2⟩
        have hy_all : ratF w ∈ allZerosSet := by
          rcases hw_step.2 with h1 | h3
          · exact preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨m, h1⟩)
          · exact mem_allZerosSet.mpr (Or.inr ⟨m, h3⟩)
        have hy_gt11 : 11 < (ratF w).re := by
          by_contra hy_le
          push Not at hy_le
          linarith [re_le_sixteen_of_ratF_re_le_eleven hw_step.1 hy_le]
        have hy_ten : ratF w ∈ rightHalfPlaneTen := by
          rw [mem_rightHalfPlaneTen]; linarith
        have hw_eq_h : w = invBranchH (ratF w) := by
          rcases eq_invBranchH_or_eq_sub_invBranchH_of_ratF_eq hy_ten hw_step.1 rfl with h1 | h2
          · exact h1
          · exfalso
            have hnorm := norm_sub_invBranchH_add_four_lt_one hy_ten
            have hre_sub : (ratF w + 1 - invBranchH (ratF w) + 3).re < 1 :=
              lt_of_le_of_lt (Complex.re_le_norm _) hnorm
            rw [← h2] at hre_sub
            simp at hre_sub
            linarith
        rcases le_or_gt (ratF w).re 16 with hy_le16 | hy_gt16
        · exact ⟨1, le_rfl, ratF w, ⟨hy_all, hy_gt11, hy_le16⟩, by simpa using hw_eq_h⟩
        · obtain ⟨k, hk1, z₀, hz₀, hy_iter⟩ := ih (ratF w) hw_step.2 hy_gt16
          refine ⟨k + 1, by omega, z₀, hz₀, ?_⟩
          rw [Function.iterate_succ_apply', ← hy_iter]
          exact hw_eq_h
  rcases mem_allZerosSet.mp hz with hP | ⟨n, hn⟩
  · obtain ⟨j, hj⟩ := mem_preimageSetP.mp hP
    exact hdepth j z (Or.inl hj) hre
  · exact hdepth n z (Or.inr hn) hre

/-! ### Universal Distance to $[0, \infty)$ and Strip Containment -/

private lemma ratF_ball_one_half_mapsTo :
    MapsTo ratF (Metric.ball 1 (1 / 2)) (Metric.ball 1 (1 / 2)) := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
  have hw3_ge : 7 / 2 < ‖w + 3‖ := by
    have htri : ‖(4 : ℂ)‖ - ‖-(w - 1)‖ ≤ ‖(4 : ℂ) - (-(w - 1))‖ := norm_sub_norm_le _ _
    have h4 : (4 : ℂ) - (-(w - 1)) = w + 3 := by ring
    rw [norm_neg, h4, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)] at htri
    linarith
  have hw3_ne : w + 3 ≠ 0 := fun h ↦ by simp [h] at hw3_ge; linarith
  have hsub1 : ratF w - 1 = (w - 1) ^ 2 / (w + 3) := by
    rw [ratF_apply, div_sub_one hw3_ne]
    congr 1
    ring
  rw [hsub1, norm_div, norm_pow]
  have hsq : ‖w - 1‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (w - 1)]
  calc ‖w - 1‖ ^ 2 / ‖w + 3‖
      ≤ ‖w - 1‖ ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (by linarith)
    _ < 1 / 2 := by linarith

/-- The open disk $B(1, 1/2)$ is disjoint from `allZerosSet`. -/
theorem disjoint_ball_one_half_allZerosSet :
    Disjoint (Metric.ball (1 : ℂ) (1 / 2)) allZerosSet := by
  have hiter : ∀ k : ℕ, ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2),
      ratF^[k] w ∈ Metric.ball (1 : ℂ) (1 / 2) := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ m ih =>
        intro w hw
        rw [Function.iterate_succ_apply']
        exact ratF_ball_one_half_mapsTo (ih w hw)
  rw [Set.disjoint_left]
  intro w hw hz
  rcases mem_allZerosSet.mp hz with hP | ⟨n, hn⟩
  · obtain ⟨j, hj⟩ := mem_preimageSetP.mp hP
    have hhit : ∀ m : ℕ, ∀ u : ℂ, u ∈ preimageAt m → ratF^[m] u = -1 := by
      intro m
      induction m with
      | zero => intro u hu; exact hu
      | succ r ih => intro u hu; rw [Function.iterate_succ_apply]; exact ih _ hu.2
    have hball := hiter j w hw
    rw [hhit j w hj, Metric.mem_ball, dist_eq_norm,
      show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonpos (by norm_num)] at hball
    linarith
  · have hhit : ∀ m : ℕ, ∀ u : ℂ, u ∈ polePreimageAt m → ratF^[m] u = -3 := by
      intro m
      induction m with
      | zero => intro u hu; exact hu
      | succ r ih => intro u hu; rw [Function.iterate_succ_apply]; exact ih _ hu.2
    have hball := hiter n w hw
    rw [hhit n w hn, Metric.mem_ball, dist_eq_norm,
      show (-3 : ℂ) - 1 = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonpos (by norm_num)] at hball
    linarith

private lemma ratF_iterate_twentyOne_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht17 : t ≤ 17) :
    ratF^[21] (t : ℂ) ∈ Metric.ball (1 : ℂ) (1 / 2) := by
  have hstep1 : ∃ u₁ : ℝ, 1 ≤ u₁ ∧ u₁ ≤ 17 ∧ ratF (t : ℂ) = (u₁ : ℂ) := by
    refine ⟨(t ^ 2 - t + 4) / (t + 3), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (t - 1)]
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [ratF_apply]; push_cast; rfl
  obtain ⟨u₁, hu₁_lo, hu₁_hi, hu₁_eq⟩ := hstep1
  have hiter : ∀ k : ℕ, ∃ u : ℝ, 1 ≤ u ∧ u - 1 ≤ (4 / 5 : ℝ) ^ k * 16 ∧
      ratF^[k] (u₁ : ℂ) = (u : ℂ) := by
    intro k
    induction k with
    | zero => refine ⟨u₁, hu₁_lo, by norm_num; linarith, rfl⟩
    | succ m ih =>
        obtain ⟨u, hu_lo, hu_bound, hu_eq⟩ := ih
        have hu_hi : u ≤ 17 := by
          have : (4 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        refine ⟨(u ^ 2 - u + 4) / (u + 3), ?_, ?_, ?_⟩
        · rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (u - 1)]
        · have hsub : (u ^ 2 - u + 4) / (u + 3) - 1 = (u - 1) ^ 2 / (u + 3) := by
            field_simp [show u + 3 ≠ 0 by linarith]; ring
          rw [hsub, show (4 / 5 : ℝ) ^ (m + 1) = (4 / 5) * (4 / 5) ^ m by ring]
          have hfrac : (u - 1) / (u + 3) ≤ 4 / 5 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          calc (u - 1) ^ 2 / (u + 3) = ((u - 1) / (u + 3)) * (u - 1) := by ring
            _ ≤ (4 / 5) * ((4 / 5 : ℝ) ^ m * 16) :=
                mul_le_mul hfrac hu_bound (by linarith) (by norm_num)
            _ = (4 / 5) * (4 / 5 : ℝ) ^ m * 16 := by ring
        · rw [Function.iterate_succ_apply', hu_eq, ratF_apply]
          push_cast
          rfl
  obtain ⟨u₂₀, hu₂₀_lo, hu₂₀_bound, hu₂₀_eq⟩ := hiter 20
  have h21 : ratF^[21] (t : ℂ) = (u₂₀ : ℂ) := by
    rw [show (21 : ℕ) = 20 + 1 by norm_num, Function.iterate_succ_apply, hu₁_eq, hu₂₀_eq]
  rw [h21, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hpow : (4 / 5 : ℝ) ^ 20 * 16 < 1 / 2 := by norm_num
  linarith

private lemma continuousAt_iterate_ratF_of_nonneg_real {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ContinuousAt (ratF^[k]) (t : ℂ) := by
  induction k with
  | zero => exact continuousAt_id
  | succ m ih =>
      rw [Function.iterate_succ']
      have hreal : ∀ j : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ratF^[j] (t : ℂ) = (u : ℂ) := by
        intro j
        induction j with
        | zero => exact ⟨t, ht, rfl⟩
        | succ l ihl =>
            obtain ⟨u, hu, heq⟩ := ihl
            obtain ⟨u', hu', heq'⟩ := ratF_ofReal_ge_one hu
            exact ⟨u', by linarith, by rw [Function.iterate_succ_apply', heq, heq']⟩
      obtain ⟨u, hu, heq⟩ := hreal m
      have hne3 : ratF^[m] (t : ℂ) + 3 ≠ 0 := by
        rw [heq]; exact_mod_cast (by linarith : u + 3 ≠ 0)
      have hrat_at : ContinuousAt ratF (ratF^[m] (t : ℂ)) :=
        ((continuousAt_id.pow 2).sub continuousAt_id |>.add continuousAt_const).div
          (continuousAt_id.add continuousAt_const) hne3
      exact hrat_at.comp ih

private lemma finite_preimage_step {S : Set ℂ} (hS : S.Finite) :
    {x : ℂ | x ≠ -3 ∧ ratF x ∈ S}.Finite := by
  have hsub : {x : ℂ | x ≠ -3 ∧ ratF x ∈ S} ⊆
      ⋃ y ∈ S, {x : ℂ | x ^ 2 - (y + 1) * x + (4 - 3 * y) = 0} := by
    intro x ⟨hx3, hrat⟩
    refine mem_iUnion₂.mpr ⟨ratF x, hrat, ?_⟩
    simp only [mem_ofPred_eq]
    have hx3' : x + 3 ≠ 0 := fun h ↦ hx3 (eq_neg_of_add_eq_zero_left h)
    have hpoly : x ^ 2 - x + 4 = ratF x * (x + 3) := by
      rw [ratF_apply, div_mul_cancel₀ _ hx3']
    linear_combination hpoly
  refine (hS.biUnion fun y _ ↦ ?_).subset hsub
  let P : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C (y + 1) * Polynomial.X + Polynomial.C (4 - 3 * y)
  have hmonic : P.Monic := by
    dsimp [P]
    rw [sub_eq_add_neg, add_assoc]
    refine (Polynomial.monic_X_pow 2).add_of_left ?_
    have hdeg1 : (-(Polynomial.C (y + 1) * Polynomial.X)).degree ≤ 1 := by
      rw [Polynomial.degree_neg]
      exact le_trans (Polynomial.degree_C_mul_X_le _) (by norm_num)
    have hdeg2 : (Polynomial.C (4 - 3 * y)).degree ≤ 0 := Polynomial.degree_C_le
    have hdeg_sum :
        (-(Polynomial.C (y + 1) * Polynomial.X) + Polynomial.C (4 - 3 * y)).degree ≤ 1 :=
      le_trans (Polynomial.degree_add_le _ _) (max_le hdeg1 (le_trans hdeg2 (by norm_num)))
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hdeg_sum (by norm_num)
  refine P.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero,
    Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact hx

private lemma finite_preimageAt (j : ℕ) : (preimageAt j).Finite := by
  induction j with
  | zero => exact Set.finite_singleton (-1)
  | succ m ih => exact finite_preimage_step ih

private lemma finite_polePreimageAt (n : ℕ) : (polePreimageAt n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton (-3)
  | succ m ih => exact finite_preimage_step ih

private lemma iterate_twentyOne_mem_allZerosSet_of_shift {z : ℂ}
    (hz : z ∈ (⋃ m : ℕ, preimageAt (m + 21)) ∪ ⋃ m : ℕ, polePreimageAt (m + 21)) :
    ratF^[21] z ∈ allZerosSet := by
  have hshift_pre : ∀ k m : ℕ, ∀ w ∈ preimageAt (m + k), ratF^[k] w ∈ preimageAt m := by
    intro k
    induction k with
    | zero => intro m w hw; simpa using hw
    | succ r ih =>
        intro m w hw
        rw [show m + (r + 1) = (m + 1) + r by omega] at hw
        have h1 := ih (m + 1) w hw
        rw [Function.iterate_succ_apply']
        exact h1.2
  have hshift_pole : ∀ k m : ℕ, ∀ w ∈ polePreimageAt (m + k), ratF^[k] w ∈ polePreimageAt m := by
    intro k
    induction k with
    | zero => intro m w hw; simpa using hw
    | succ r ih =>
        intro m w hw
        rw [show m + (r + 1) = (m + 1) + r by omega] at hw
        have h1 := ih (m + 1) w hw
        rw [Function.iterate_succ_apply']
        exact h1.2
  rcases hz with h1 | h2
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h1
    exact preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨m, hshift_pre 21 m z hm⟩)
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h2
    exact mem_allZerosSet.mpr (Or.inr ⟨m, hshift_pole 21 m z hm⟩)

private lemma notMem_closure_allZerosSet_of_Icc_zero_seventeen {t : ℝ}
    (ht0 : 0 ≤ t) (ht17 : t ≤ 17) : (t : ℂ) ∉ closure allZerosSet := by
  let F_fin : Set ℂ := ⋃ j ∈ Finset.range 21, preimageAt j ∪ polePreimageAt j
  let T_tail : Set ℂ := (⋃ m : ℕ, preimageAt (m + 21)) ∪ ⋃ m : ℕ, polePreimageAt (m + 21)
  have hF_fin : F_fin.Finite :=
    (Finset.finite_toSet _).biUnion fun j _ ↦ (finite_preimageAt j).union (finite_polePreimageAt j)
  have hall_sub : allZerosSet ⊆ F_fin ∪ T_tail := by
    intro z hz
    rcases mem_allZerosSet.mp hz with hP | ⟨n, hn⟩
    · obtain ⟨j, hj⟩ := mem_preimageSetP.mp hP
      by_cases hj21 : j < 21
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj21, Or.inl hj⟩)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 21 ≤ j)
        rw [add_comm] at hj
        exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨m, hj⟩))
    · by_cases hn21 : n < 21
      · exact Or.inl (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn21, Or.inr hn⟩)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 21 ≤ n)
        rw [add_comm] at hn
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, hn⟩))
  intro ht_cl
  have hcl_sub : closure allZerosSet ⊆ F_fin ∪ closure T_tail := by
    rw [← hF_fin.isClosed.closure_eq, ← closure_union]
    exact closure_mono hall_sub
  rcases hcl_sub ht_cl with htF | htT
  · have ht_all : (t : ℂ) ∈ allZerosSet := by
      obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp htF
      rcases hj with h1 | h2
      · exact preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨j, h1⟩)
      · exact mem_allZerosSet.mpr (Or.inr ⟨j, h2⟩)
    exact notMem_allZerosSet_of_nonneg_real ht0 ht_all
  · have hnhds : (ratF^[21]) ⁻¹' Metric.ball (1 : ℂ) (1 / 2) ∈ nhds (t : ℂ) :=
      (continuousAt_iterate_ratF_of_nonneg_real ht0 21).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (ratF_iterate_twentyOne_mem_ball ht0 ht17))
    obtain ⟨w, hw_pre, hw_T⟩ := mem_closure_iff_nhds.mp htT _ hnhds
    exact Set.disjoint_left.mp disjoint_ball_one_half_allZerosSet hw_pre
      (iterate_twentyOne_mem_allZerosSet_of_shift hw_T)

private lemma exists_pos_dist_seedSet :
    ∃ Q_seed : ℝ, 0 < Q_seed ∧ ∀ z ∈ seedSet, ∀ t : ℝ, 0 ≤ t → Q_seed ≤ dist z (t : ℂ) := by
  obtain ⟨R₀, _, hseed_bound⟩ := exists_bound_seedSet
  let K_seed : Set ℂ := closure seedSet
  have hK_seed_comp : IsCompact K_seed := by
    refine (isCompact_closedBall (0 : ℂ) (16 + R₀)).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    obtain ⟨hlo, hhi, him⟩ := hseed_bound z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 16 + R₀ := by
          have : |z.re| ≤ 16 := abs_le.mpr ⟨by linarith, hhi⟩
          linarith
  have hprod_comp : IsCompact (K_seed ×ˢ Set.Icc (0 : ℝ) 17) :=
    hK_seed_comp.prod isCompact_Icc
  have hprod_ne : (K_seed ×ˢ Set.Icc (0 : ℝ) 17).Nonempty :=
    ⟨(-1, 0), subset_closure ⟨preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨0, rfl⟩),
      by norm_num⟩, by norm_num, by norm_num⟩
  have hcont_dist : Continuous (fun p : ℂ × ℝ ↦ dist p.1 (p.2 : ℂ)) :=
    continuous_fst.dist (Complex.continuous_ofReal.comp continuous_snd)
  obtain ⟨⟨z_min, t_min⟩, ⟨hz_min, ht_min⟩, hmin⟩ :=
    hprod_comp.exists_isMinOn hprod_ne hcont_dist.continuousOn
  have hne_min : z_min ≠ (t_min : ℂ) := fun heq ↦
    notMem_closure_allZerosSet_of_Icc_zero_seventeen ht_min.1 ht_min.2
      (closure_mono Set.inter_subset_left (heq ▸ hz_min))
  have hQ1_pos : 0 < dist z_min (t_min : ℂ) := dist_pos.mpr hne_min
  refine ⟨min (dist z_min (t_min : ℂ)) 1, lt_min hQ1_pos zero_lt_one, fun z hz t ht ↦ ?_⟩
  rcases le_or_gt t 17 with ht17 | ht17
  · have hmin_at := hmin (Set.mk_mem_prod (subset_closure hz) ⟨ht, ht17⟩)
    exact le_trans (min_le_left _ _) hmin_at
  · refine le_trans (min_le_right _ _) ?_
    have hz16 : z.re ≤ 16 := hz.2
    rw [dist_comm, dist_eq_norm]
    have hre : 1 ≤ ((t : ℂ) - z).re := by simp; linarith
    exact le_trans hre (Complex.re_le_norm _)

private lemma abs_arg_le_two_mul_abs_im_div_re {z : ℂ} (hz : 0 < z.re) :
    |z.arg| ≤ 2 * |z.im| / z.re := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have harg_eq : z.arg = Real.arcsin (z.im / ‖z‖) :=
    (Complex.arg_eq_nhds_of_re_pos hz).self_of_nhds
  have habs_arcsin : |Real.arcsin (z.im / ‖z‖)| = Real.arcsin |z.im / ‖z‖| := by
    rcases le_total 0 z.im with him_nonneg | him_neg
    · have hdiv_nonneg : 0 ≤ z.im / ‖z‖ := div_nonneg him_nonneg hnorm_pos.le
      rw [abs_of_nonneg (Real.arcsin_nonneg.mpr hdiv_nonneg), abs_of_nonneg hdiv_nonneg]
    · have hdiv_nonpos : z.im / ‖z‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg him_neg hnorm_pos.le
      have hneg_nonneg : 0 ≤ -(z.im / ‖z‖) := neg_nonneg.mpr hdiv_nonpos
      calc |Real.arcsin (z.im / ‖z‖)|
          = |Real.arcsin (-(-(z.im / ‖z‖)))| := by ring_nf
        _ = |-Real.arcsin (-(z.im / ‖z‖))| := by rw [Real.arcsin_neg]
        _ = |Real.arcsin (-(z.im / ‖z‖))| := abs_neg _
        _ = Real.arcsin (-(z.im / ‖z‖)) := abs_of_nonneg (Real.arcsin_nonneg.mpr hneg_nonneg)
        _ = Real.arcsin |z.im / ‖z‖| := by rw [abs_of_nonpos hdiv_nonpos]
  rw [harg_eq, habs_arcsin]
  have habs_le_one : |z.im / ‖z‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_le_one hnorm_pos]
    exact Complex.abs_im_le_norm z
  have hnonneg : 0 ≤ Real.arcsin |z.im / ‖z‖| := Real.arcsin_nonneg.mpr (abs_nonneg _)
  have hle_pi2 : Real.arcsin |z.im / ‖z‖| ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin := Real.mul_le_sin hnonneg hle_pi2
  rw [Real.sin_arcsin (by linarith [abs_nonneg (z.im / ‖z‖)]) habs_le_one] at hsin
  have hpi_arcsin : 2 * Real.arcsin |z.im / ‖z‖| ≤ Real.pi * |z.im / ‖z‖| := by
    have hmul := mul_le_mul_of_nonneg_left hsin Real.pi_pos.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 2 * Real.arcsin |z.im / ‖z‖|
        = Real.pi * (2 / Real.pi * Real.arcsin |z.im / ‖z‖|) := by field_simp [hpi_ne]
      _ ≤ Real.pi * |z.im / ‖z‖| := hmul
  have h1 : Real.arcsin |z.im / ‖z‖| ≤ 2 * |z.im / ‖z‖| := by
    nlinarith [Real.pi_lt_four, abs_nonneg (z.im / ‖z‖)]
  have h2 : |z.im / ‖z‖| ≤ |z.im| / z.re := by
    rw [abs_div, abs_of_pos hnorm_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hz (Complex.re_le_norm z)
  have h3 : 2 * |z.im / ‖z‖| ≤ 2 * |z.im| / z.re := by
    calc 2 * |z.im / ‖z‖| ≤ 2 * (|z.im| / z.re) := by gcongr
      _ = 2 * |z.im| / z.re := by ring
  linarith

private lemma iterate_ratF_iterate_invBranchH_eq {w : ℂ} (hw : w ∈ rightHalfPlaneTen) (m : ℕ) :
    ratF^[m] (invBranchH^[m] w) = w := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        ratF_invBranchH (notMem_seg_of_mem_rightHalfPlaneTen
          (iterate_invBranchH_mem_rightHalfPlaneTen hw k)), ih]

private lemma iterate_ratF_ofReal_im_eq_zero {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (ratF^[m] (t : ℂ)).im = 0 := by
  have hreal : ∀ k : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ratF^[k] (t : ℂ) = (u : ℂ) := by
    intro k
    induction k with
    | zero => exact ⟨t, ht, rfl⟩
    | succ l ih =>
        obtain ⟨u, hu, heq⟩ := ih
        obtain ⟨u', hu', heq'⟩ := ratF_ofReal_ge_one hu
        exact ⟨u', by linarith, by rw [Function.iterate_succ_apply', heq, heq']⟩
  obtain ⟨u, _, heq⟩ := hreal m
  rw [heq, ofReal_im]

private lemma exists_fatou_im_bounds_on_seedBox {R₀ Q_seed C : ℝ}
    (hQ_seed : 0 < Q_seed) (hC : 0 < C)
    (hF_bound : ∀ x ∈ rightHalfPlaneTen,
      ‖fatouCoordF x - x - 4 * Complex.log x‖ ≤ C * Real.log x.re / x.re) :
    let K₀ : Set ℂ := Metric.closedBall (0 : ℂ) (16 + R₀) ∩
      {w : ℂ | 11 ≤ w.re ∧ w.re ≤ 16} ∩ {w : ℂ | Q_seed ≤ |w.im|}
    IsCompact K₀ ∧ (∃ Q' : ℝ, 0 < Q' ∧ ∀ w ∈ K₀, Q' ≤ |(fatouCoordF w).im|) ∧
      (∃ M_im : ℝ, 0 < M_im ∧ ∀ w ∈ K₀, |(fatouCoordF w).im| ≤ M_im) := by
  intro K₀
  have hK₀_closed : IsClosed K₀ := by
    refine (isClosed_closedBall.inter ?_).inter ?_
    · exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)
    · exact isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : ℂ) (16 + R₀)).of_isClosed_subset hK₀_closed
      (Set.inter_subset_left.trans Set.inter_subset_left)
  have hK₀_sub : K₀ ⊆ rightHalfPlaneTen := by
    intro w hw
    rw [mem_rightHalfPlaneTen]
    linarith [hw.1.2.1]
  have hcont_im : ContinuousOn (fun w : ℂ ↦ |(fatouCoordF w).im|) K₀ :=
    (continuous_abs.comp Complex.continuous_im).comp_continuousOn
      (differentiableOn_fatouCoordF.continuousOn.mono hK₀_sub)
  refine ⟨hK₀_comp, ?_, ?_⟩
  · by_cases hne : K₀.Nonempty
    · obtain ⟨w_min, hw_min, hmin⟩ := hK₀_comp.exists_isMinOn hne hcont_im
      have hpos : 0 < |(fatouCoordF w_min).im| := by
        by_contra hle
        push Not at hle
        have him0 : (fatouCoordF w_min).im = 0 := abs_nonpos_iff.mp hle
        set s : ℝ := (fatouCoordF w_min).re
        have hF_w : fatouCoordF w_min = (s : ℂ) := Complex.ext rfl him0
        let m : ℕ := Nat.ceil ((|(fatouCoordF 11).re| + |s|) / 4) + 1
        have hm_ge : (fatouCoordF 11).re ≤ s + 4 * (m : ℝ) := by
          have h1 : (|(fatouCoordF 11).re| + |s|) / 4 ≤
              (Nat.ceil ((|(fatouCoordF 11).re| + |s|) / 4) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ((|(fatouCoordF 11).re| + |s|) / 4) : ℝ) + 1 = (m : ℝ) := by simp [m]
          linarith [le_abs_self (fatouCoordF 11).re, neg_abs_le s]
        let T : ℝ := max 11 (s + 4 * (m : ℝ) + C + 1)
        have h11_T : 11 ≤ T := le_max_left _ _
        have hT_ge : s + 4 * (m : ℝ) ≤ (fatouCoordF (T : ℂ)).re := by
          have hT_ten : (T : ℂ) ∈ rightHalfPlaneTen := by
            rw [mem_rightHalfPlaneTen, ofReal_re]; linarith
          have hb := hF_bound (T : ℂ) hT_ten
          have hre_diff : |(fatouCoordF (T : ℂ) - (T : ℂ) - 4 * Complex.log (T : ℂ)).re| ≤
              C * Real.log T / T :=
            le_trans (Complex.abs_re_le_norm _) (by simpa using hb)
          have hlog_T : (4 * Complex.log (T : ℂ)).re = 4 * Real.log T := by
            rw [← Complex.ofReal_log (by linarith : 0 ≤ T)]
            simp
          simp only [sub_re, ofReal_re, hlog_T] at hre_diff
          have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
          have hlog_le : Real.log T ≤ T := by
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]
          have hdiv_le : C * Real.log T / T ≤ C := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have hlo := (abs_le.mp hre_diff).1
          have hT_bound : s + 4 * (m : ℝ) + C + 1 ≤ T := le_max_right _ _
          linarith
        have hcont_re : ContinuousOn (fun t : ℝ ↦ (fatouCoordF (t : ℂ)).re) (Set.Icc 11 T) := by
          refine Complex.continuous_re.comp_continuousOn
            (differentiableOn_fatouCoordF.continuousOn.comp Complex.continuous_ofReal.continuousOn
              fun t ht ↦ ?_)
          rw [mem_rightHalfPlaneTen, ofReal_re]; linarith [ht.1]
        obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc h11_T hcont_re ⟨hm_ge, hT_ge⟩
        have ht_ten : (t : ℂ) ∈ rightHalfPlaneTen := by
          rw [mem_rightHalfPlaneTen, ofReal_re]; linarith [ht_icc.1]
        have hFt_eq : fatouCoordF (t : ℂ) = fatouCoordF (invBranchH^[m] w_min) := by
          rw [fatouCoordF_iterate_invBranchH (hK₀_sub hw_min) m, hF_w]
          apply Complex.ext
          · simp [ht_eq]
          · simp [fatouCoordF_im_eq_zero ht_ten rfl]
        have htw_eq : (t : ℂ) = invBranchH^[m] w_min :=
          injOn_fatouCoordF ht_ten
            (iterate_invBranchH_mem_rightHalfPlaneTen (hK₀_sub hw_min) m) hFt_eq
        have hw_real := congr_arg (fun z : ℂ ↦ (ratF^[m] z).im) htw_eq
        rw [iterate_ratF_ofReal_im_eq_zero (by linarith [ht_icc.1]) m,
          iterate_ratF_iterate_invBranchH_eq (hK₀_sub hw_min) m] at hw_real
        have hw_im : Q_seed ≤ |w_min.im| := hw_min.2
        rw [← hw_real, abs_zero] at hw_im
        linarith
      exact ⟨|(fatouCoordF w_min).im|, hpos, fun w hw ↦ hmin hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun w hw ↦ by simp [hne] at hw⟩
  · by_cases hne : K₀.Nonempty
    · obtain ⟨w_max, hw_max, hmax⟩ := hK₀_comp.exists_isMaxOn hne hcont_im
      refine ⟨|(fatouCoordF w_max).im| + 1, by linarith [abs_nonneg (fatouCoordF w_max).im],
        fun w hw ↦ le_trans (hmax hw) (by linarith)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun w hw ↦ by simp [hne] at hw⟩

private lemma mem_seedBox_of_mem_allZerosSet {R₀ Q_seed : ℝ}
    (hseed_bound : ∀ z ∈ seedSet, -3 ≤ z.re ∧ z.re ≤ 16 ∧ |z.im| ≤ R₀)
    (hseed_dist : ∀ z ∈ seedSet, ∀ t : ℝ, 0 ≤ t → Q_seed ≤ dist z (t : ℂ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ allZerosSet ∩ {w : ℂ | 11 < w.re ∧ w.re ≤ 16}) :
    z₀ ∈ Metric.closedBall (0 : ℂ) (16 + R₀) ∩
      {w : ℂ | 11 ≤ w.re ∧ w.re ≤ 16} ∩ {w : ℂ | Q_seed ≤ |w.im|} := by
  obtain ⟨hz₀_all, hz₀_lo, hz₀_hi⟩ := hz₀
  have hz₀_seed : z₀ ∈ seedSet := ⟨hz₀_all, hz₀_hi⟩
  obtain ⟨_, _, hz₀_im⟩ := hseed_bound z₀ hz₀_seed
  refine ⟨⟨?_, hz₀_lo.le, hz₀_hi⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hre_abs : |z₀.re| ≤ 16 := abs_le.mpr ⟨by linarith, hz₀_hi⟩
    calc ‖z₀‖ ≤ |z₀.re| + |z₀.im| := Complex.norm_le_abs_re_add_abs_im z₀
      _ ≤ 16 + R₀ := by linarith
  · have hd := hseed_dist z₀ hz₀_seed z₀.re (by linarith)
    rw [dist_eq_norm] at hd
    have hsub : z₀ - (z₀.re : ℂ) = (z₀.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hd
    exact hd

private lemma differentiableOn_iterate_invBranchH_rightHalfPlaneTen (k : ℕ) :
    DifferentiableOn ℂ (invBranchH^[k]) rightHalfPlaneTen := by
  induction k with
  | zero => simpa using differentiableOn_id
  | succ m ih =>
      rw [Function.iterate_succ']
      exact differentiableOn_invBranchH.comp ih fun x hx ↦
        notMem_seg_of_mem_rightHalfPlaneTen (iterate_invBranchH_mem_rightHalfPlaneTen hx m)

/-- **Theorem 1.5**: the closure of the set
of all complex zeros of $\{M_n(x)\}_{n=0}^{\infty}$ has a strictly positive distance to
$[0, \infty)$. -/
theorem exists_pos_dist_closure_allZerosSet_nonnegReal :
    ∃ Q : ℝ, 0 < Q ∧ ∀ z ∈ closure allZerosSet, ∀ t : ℝ, 0 ≤ t → Q < dist z (t : ℂ) := by
  obtain ⟨R₀, _, hseed_bound⟩ := exists_bound_seedSet
  obtain ⟨Q_seed, hQ_seed, hseed_dist⟩ := exists_pos_dist_seedSet
  obtain ⟨C, hC, hF_bound⟩ := norm_fatouCoordF_sub_bound
  let K₀ : Set ℂ := Metric.closedBall (0 : ℂ) (16 + R₀) ∩
    {w : ℂ | 11 ≤ w.re ∧ w.re ≤ 16} ∩ {w : ℂ | Q_seed ≤ |w.im|}
  obtain ⟨hK₀_comp, ⟨Q', hQ', hK₀_im_lo⟩, _⟩ :=
    exists_fatou_im_bounds_on_seedBox hQ_seed hC hF_bound
  have hK₀_sub : K₀ ⊆ rightHalfPlaneTen := fun w hw ↦ by
    rw [mem_rightHalfPlaneTen]; linarith [hw.1.2.1]
  let R_large : ℝ := max 64 ((8 * C / Q') ^ 2 + 1)
  have hR_large_ge64 : 64 ≤ R_large := le_max_left _ _
  have hfar_tail : ∀ {z : ℂ}, z ∈ allZerosSet → R_large ≤ z.re → Q' / 4 < |z.im| := by
    intro z hz hz_re
    obtain ⟨k, _, z₀, hz₀, rfl⟩ := exists_seed_iterate_invBranchH hz (by linarith)
    have hz₀_K₀ : z₀ ∈ K₀ := mem_seedBox_of_mem_allZerosSet hseed_bound hseed_dist hz₀
    have hz_ten : invBranchH^[k] z₀ ∈ rightHalfPlaneTen :=
      iterate_invBranchH_mem_rightHalfPlaneTen (hK₀_sub hz₀_K₀) k
    have hFim_eq : (fatouCoordF (invBranchH^[k] z₀)).im = (fatouCoordF z₀).im := by
      rw [fatouCoordF_iterate_invBranchH (hK₀_sub hz₀_K₀) k]; simp
    have hFim_ge : Q' ≤ |(fatouCoordF (invBranchH^[k] z₀)).im| := by
      rw [hFim_eq]; exact hK₀_im_lo z₀ hz₀_K₀
    by_contra him_le
    push Not at him_le
    set w := invBranchH^[k] z₀
    have hw_pos : 0 < w.re := by linarith
    have hb := hF_bound w hz_ten
    have him_diff : |(fatouCoordF w).im - w.im - 4 * (Complex.log w).im| ≤
        C * Real.log w.re / w.re := by
      have h1 := Complex.abs_im_le_norm (fatouCoordF w - w - 4 * Complex.log w)
      simp only [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at h1
      exact le_trans h1 hb
    have hlog_im : |(Complex.log w).im| ≤ 2 * |w.im| / w.re := by
      rw [Complex.log_im]; exact abs_arg_le_two_mul_abs_im_div_re hw_pos
    have h4log_le : 4 * |(Complex.log w).im| ≤ Q' / 4 := by
      have hw64 : 64 ≤ w.re := by linarith
      have h8 : 8 * |w.im| / w.re ≤ 8 * (Q' / 4) / 64 :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hw64
      have hmul : 4 * |(Complex.log w).im| ≤ 8 * |w.im| / w.re := by
        calc 4 * |(Complex.log w).im| ≤ 4 * (2 * |w.im| / w.re) := by gcongr
          _ = 8 * |w.im| / w.re := by ring
      linarith
    have hC_le : C * Real.log w.re / w.re ≤ Q' / 4 := by
      have hsq_ge : (8 * C / Q') ^ 2 < w.re := by
        linarith [le_max_right 64 ((8 * C / Q') ^ 2 + 1)]
      have hsqrt_pos : 0 < Real.sqrt w.re := Real.sqrt_pos.mpr hw_pos
      have hsqrt_gt : 8 * C / Q' < Real.sqrt w.re := by
        nlinarith [Real.mul_self_sqrt hw_pos.le, show 0 < 8 * C / Q' by positivity]
      have hlog_sqrt : Real.log w.re ≤ 2 * Real.sqrt w.re := by
        have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
        have h2 : Real.log w.re = 2 * Real.log (Real.sqrt w.re) := by
          conv_lhs => rw [← Real.sq_sqrt hw_pos.le, Real.log_pow]
          norm_num
        linarith
      rw [div_le_iff₀ hw_pos]
      have hmul1 : C * Real.log w.re ≤ 2 * C * Real.sqrt w.re := by nlinarith
      have hmul2 : 2 * C * Real.sqrt w.re ≤ (Q' / 4) * (Real.sqrt w.re * Real.sqrt w.re) := by
        have hstep : 2 * C ≤ (Q' / 4) * Real.sqrt w.re := by
          have hq : 8 * C < Real.sqrt w.re * Q' := (div_lt_iff₀ hQ').mp hsqrt_gt
          linarith
        nlinarith
      rw [Real.mul_self_sqrt hw_pos.le] at hmul2
      linarith
    have htri : |(fatouCoordF w).im| ≤
        |(fatouCoordF w).im - w.im - 4 * (Complex.log w).im| + |w.im| +
          4 * |(Complex.log w).im| := by
      have h1 := abs_add_le ((fatouCoordF w).im - w.im - 4 * (Complex.log w).im) w.im
      have h2 := abs_add_le (((fatouCoordF w).im - w.im - 4 * (Complex.log w).im) + w.im)
        (4 * (Complex.log w).im)
      have hring : ((fatouCoordF w).im - w.im - 4 * (Complex.log w).im) + w.im +
          4 * (Complex.log w).im = (fatouCoordF w).im := by ring
      rw [hring, abs_mul, show |(4 : ℝ)| = 4 by norm_num] at h2
      linarith
    linarith
  let N_k : ℕ := Nat.ceil R_large
  let K_mid : Set ℂ := ⋃ k ∈ Finset.Icc 1 N_k, invBranchH^[k] '' K₀
  have hK_mid_comp : IsCompact K_mid :=
    (Finset.finite_toSet _).isCompact_biUnion fun k _ ↦
      hK₀_comp.image_of_continuousOn
        ((differentiableOn_iterate_invBranchH_rightHalfPlaneTen k).continuousOn.mono hK₀_sub)
  have hK_mid_disj : ∀ z ∈ K_mid, ∀ t : ℝ, 0 ≤ t → z ≠ (t : ℂ) := by
    intro z hz t ht heq
    obtain ⟨k, _, w, hw_K₀, rfl⟩ := mem_iUnion₂.mp hz
    have hw_real := congr_arg (fun u : ℂ ↦ (ratF^[k] u).im) heq
    rw [iterate_ratF_iterate_invBranchH_eq (hK₀_sub hw_K₀) k,
      iterate_ratF_ofReal_im_eq_zero ht k] at hw_real
    have hw_im : Q_seed ≤ |w.im| := hw_K₀.2
    rw [hw_real, abs_zero] at hw_im
    linarith
  obtain ⟨R_mid, hR_mid_ball⟩ := hK_mid_comp.isBounded.subset_closedBall (0 : ℂ)
  let R_mid' : ℝ := max R_mid 1
  have hmid_dist :
      ∃ Q_mid : ℝ, 0 < Q_mid ∧ ∀ z ∈ K_mid, ∀ t : ℝ, 0 ≤ t → Q_mid ≤ dist z (t : ℂ) := by
    by_cases hne : K_mid.Nonempty
    · have hprod_comp : IsCompact (K_mid ×ˢ Set.Icc (0 : ℝ) (R_mid' + 1)) :=
        hK_mid_comp.prod isCompact_Icc
      have hprod_ne : (K_mid ×ˢ Set.Icc (0 : ℝ) (R_mid' + 1)).Nonempty :=
        ⟨(hne.some, 0), hne.some_mem, by norm_num, by linarith [le_max_right R_mid 1]⟩
      have hcont_dist : Continuous (fun p : ℂ × ℝ ↦ dist p.1 (p.2 : ℂ)) :=
        continuous_fst.dist (Complex.continuous_ofReal.comp continuous_snd)
      obtain ⟨⟨z_min, t_min⟩, ⟨hz_min, ht_min⟩, hmin⟩ :=
        hprod_comp.exists_isMinOn hprod_ne hcont_dist.continuousOn
      have hQ_pos : 0 < dist z_min (t_min : ℂ) :=
        dist_pos.mpr (hK_mid_disj z_min hz_min t_min ht_min.1)
      refine ⟨min (dist z_min (t_min : ℂ)) 1, lt_min hQ_pos zero_lt_one, fun z hz t ht ↦ ?_⟩
      rcases le_or_gt t (R_mid' + 1) with ht_le | ht_gt
      · have hmin_at := hmin (Set.mk_mem_prod hz ⟨ht, ht_le⟩)
        exact le_trans (min_le_left _ _) hmin_at
      · refine le_trans (min_le_right _ _) ?_
        have hz_norm : ‖z‖ ≤ R_mid := by
          simpa [mem_closedBall, dist_zero_right] using hR_mid_ball hz
        have hz_re : z.re ≤ R_mid' :=
          le_trans (Complex.re_le_norm z) (le_trans hz_norm (le_max_left _ _))
        rw [dist_comm, dist_eq_norm]
        have hre : 1 ≤ ((t : ℂ) - z).re := by simp; linarith
        exact le_trans hre (Complex.re_le_norm _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hne] at hz⟩
  obtain ⟨Q_mid, hQ_mid, hmid_bound⟩ := hmid_dist
  let Q₀ : ℝ := min (min Q_seed (Q' / 4)) Q_mid
  have hQ₀ : 0 < Q₀ := lt_min (lt_min hQ_seed (by linarith)) hQ_mid
  have hQ₀_all : ∀ z ∈ allZerosSet, ∀ t : ℝ, 0 ≤ t → Q₀ ≤ dist z (t : ℂ) := by
    intro z hz t ht
    rcases le_or_gt z.re 16 with hz_le16 | hz_gt16
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
        (hseed_dist z ⟨hz, hz_le16⟩ t ht)
    · rcases le_or_gt R_large z.re with hz_far | hz_mid
      · refine le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
        have him_gt : Q' / 4 < |z.im| := hfar_tail hz hz_far
        rw [dist_eq_norm]
        have him_le : |z.im| ≤ ‖z - (t : ℂ)‖ := by
          have : (z - (t : ℂ)).im = z.im := by simp
          rw [← this]; exact Complex.abs_im_le_norm _
        linarith
      · obtain ⟨k, hk1, z₀, hz₀, rfl⟩ := exists_seed_iterate_invBranchH hz hz_gt16
        have hz₀_K₀ : z₀ ∈ K₀ := mem_seedBox_of_mem_allZerosSet hseed_bound hseed_dist hz₀
        have hk_le : k ≤ N_k := by
          have hdrift : 11 + 3 * (k : ℝ) < (invBranchH^[k] z₀).re := by
            linarith [re_iterate_invBranchH_gt (hK₀_sub hz₀_K₀) hk1, hz₀.2.1]
          have hk_lt_R : (k : ℝ) ≤ R_large := by linarith
          exact_mod_cast le_trans hk_lt_R (Nat.le_ceil R_large)
        have hz_K_mid : invBranchH^[k] z₀ ∈ K_mid :=
          mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, z₀, hz₀_K₀, rfl⟩
        exact le_trans (min_le_right _ _) (hmid_bound _ hz_K_mid t ht)
  refine ⟨Q₀ / 2, half_pos hQ₀, fun z hz t ht ↦ ?_⟩
  have hcont : Continuous (fun w : ℂ ↦ dist w (t : ℂ)) := continuous_id.dist continuous_const
  have hle : Q₀ ≤ dist z (t : ℂ) :=
    isClosed_le continuous_const hcont |>.closure_subset_iff.mpr
      (fun w hw ↦ hQ₀_all w hw t ht) hz
  linarith

/-- **Theorem 6.1, item 1**: there exists $Q > 0$ such that
$\mathrm{dist}(\overline{\mathfrak{P}}, [0, \infty)) > Q$. -/
theorem exists_pos_dist_closure_preimageSetP_nonnegReal :
    ∃ Q : ℝ, 0 < Q ∧ ∀ z ∈ closure preimageSetP, ∀ t : ℝ, 0 ≤ t → Q < dist z (t : ℂ) := by
  obtain ⟨Q, hQ, hbound⟩ := exists_pos_dist_closure_allZerosSet_nonnegReal
  exact ⟨Q, hQ, fun z hz t ht ↦ hbound z (closure_mono preimageSetP_subset_allZerosSet hz) t ht⟩

/-- **Theorem 6.1, item 2 (for all zeros)**: there exists $R > 0$
such that the closure of `allZerosSet` lies in the strip $[-3, \infty) \times [-R, R]$. -/
theorem exists_strip_closure_allZerosSet :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closure allZerosSet, -3 ≤ z.re ∧ |z.im| ≤ R := by
  obtain ⟨R₀, hR₀, hseed_bound⟩ := exists_bound_seedSet
  obtain ⟨Q_seed, hQ_seed, hseed_dist⟩ := exists_pos_dist_seedSet
  obtain ⟨C, hC, hF_bound⟩ := norm_fatouCoordF_sub_bound
  let K₀ : Set ℂ := Metric.closedBall (0 : ℂ) (16 + R₀) ∩
    {w : ℂ | 11 ≤ w.re ∧ w.re ≤ 16} ∩ {w : ℂ | Q_seed ≤ |w.im|}
  obtain ⟨_, _, ⟨M_im, hM_im, hK₀_im_hi⟩⟩ :=
    exists_fatou_im_bounds_on_seedBox hQ_seed hC hF_bound
  have hK₀_sub : K₀ ⊆ rightHalfPlaneTen := fun w hw ↦ by
    rw [mem_rightHalfPlaneTen]; linarith [hw.1.2.1]
  let R : ℝ := max R₀ (M_im + 16 + C)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀ (le_max_left _ _)
  have hstrip_all : ∀ z ∈ allZerosSet, -3 ≤ z.re ∧ |z.im| ≤ R := by
    intro z hz
    refine ⟨re_ge_neg_three_of_mem_allZerosSet hz, ?_⟩
    rcases le_or_gt z.re 16 with hz_le16 | hz_gt16
    · exact le_trans (hseed_bound z ⟨hz, hz_le16⟩).2.2 (le_max_left _ _)
    · obtain ⟨k, _, z₀, hz₀, rfl⟩ := exists_seed_iterate_invBranchH hz hz_gt16
      have hz₀_K₀ : z₀ ∈ K₀ := mem_seedBox_of_mem_allZerosSet hseed_bound hseed_dist hz₀
      set w := invBranchH^[k] z₀
      have hw_ten : w ∈ rightHalfPlaneTen :=
        iterate_invBranchH_mem_rightHalfPlaneTen (hK₀_sub hz₀_K₀) k
      have hw_re16 : 16 < w.re := hz_gt16
      have hFim_eq : |(fatouCoordF w).im| ≤ M_im := by
        have heq : (fatouCoordF w).im = (fatouCoordF z₀).im := by
          dsimp [w]; rw [fatouCoordF_iterate_invBranchH (hK₀_sub hz₀_K₀) k]; simp
        rw [heq]; exact hK₀_im_hi z₀ hz₀_K₀
      have hb := hF_bound w hw_ten
      have him_diff : |(fatouCoordF w).im - w.im - 4 * (Complex.log w).im| ≤
          C * Real.log w.re / w.re := by
        have h1 := Complex.abs_im_le_norm (fatouCoordF w - w - 4 * Complex.log w)
        simp only [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at h1
        exact le_trans h1 hb
      have hlog_im : |(Complex.log w).im| ≤ 4 := by
        rw [Complex.log_im]; have hpi : Real.pi < 4 := Real.pi_lt_four
        linarith [Complex.abs_arg_le_pi w]
      have hlog_div : C * Real.log w.re / w.re ≤ C := by
        have hlog_le : Real.log w.re ≤ w.re := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < w.re)]
        have hlog_pos : 0 < Real.log w.re := Real.log_pos (by linarith)
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have htri : |w.im| ≤
          |(fatouCoordF w).im - w.im - 4 * (Complex.log w).im| + |(fatouCoordF w).im| +
            4 * |(Complex.log w).im| := by
        have heq : w.im =
            (fatouCoordF w).im - ((fatouCoordF w).im - w.im - 4 * (Complex.log w).im) -
              4 * (Complex.log w).im := by ring
        have h1 := abs_sub (fatouCoordF w).im ((fatouCoordF w).im - w.im - 4 * (Complex.log w).im)
        have h2 :=
          abs_sub ((fatouCoordF w).im - ((fatouCoordF w).im - w.im - 4 * (Complex.log w).im))
            (4 * (Complex.log w).im)
        rw [← heq, abs_mul, show |(4 : ℝ)| = 4 by norm_num] at h2
        linarith
      exact le_trans (by linarith) (le_max_right _ _)
  have hclosed : IsClosed {z : ℂ | -3 ≤ z.re ∧ |z.im| ≤ R} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  exact ⟨R, hR_pos, fun z hz ↦ hclosed.closure_subset_iff.mpr hstrip_all hz⟩

/-- **Theorem 6.1, item 2**: there exists $R > 0$ such that
$\overline{\mathfrak{P}} \subseteq [-3, \infty) \times [-R, R]$. -/
theorem exists_strip_closure_preimageSetP :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closure preimageSetP, -3 ≤ z.re ∧ |z.im| ≤ R := by
  obtain ⟨R, hR, hbound⟩ := exists_strip_closure_allZerosSet
  exact ⟨R, hR, fun z hz ↦ hbound z (closure_mono preimageSetP_subset_allZerosSet hz)⟩

private lemma mem_preimageAt_iff {j : ℕ} {x : ℂ} :
    x ∈ preimageAt j ↔ (∀ k < j, ratF^[k] x ≠ -3) ∧ ratF^[j] x = -1 := by
  induction j generalizing x with
  | zero => simp
  | succ m ih =>
      rw [mem_preimageAt_succ, ih]
      constructor
      · rintro ⟨hx3, hm_avoid, hm_eq⟩
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · cases k with
          | zero => simpa using hx3
          | succ r => rw [Function.iterate_succ_apply]; exact hm_avoid r (by omega)
        · rw [Function.iterate_succ_apply]; exact hm_eq
      · rintro ⟨havoid, heq⟩
        refine ⟨by simpa using havoid 0 (Nat.succ_pos m), fun k hk ↦ ?_, ?_⟩
        · rw [← Function.iterate_succ_apply ratF k x]
          exact havoid (k + 1) (Nat.succ_lt_succ hk)
        · rwa [← Function.iterate_succ_apply ratF m x]

private lemma mem_polePreimageAt_iff {n : ℕ} {x : ℂ} :
    x ∈ polePreimageAt n ↔ (∀ k < n, ratF^[k] x ≠ -3) ∧ ratF^[n] x = -3 := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
      rw [mem_polePreimageAt_succ, ih]
      constructor
      · rintro ⟨hx3, hm_avoid, hm_eq⟩
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · cases k with
          | zero => simpa using hx3
          | succ r => rw [Function.iterate_succ_apply]; exact hm_avoid r (by omega)
        · rw [Function.iterate_succ_apply]; exact hm_eq
      · rintro ⟨havoid, heq⟩
        refine ⟨by simpa using havoid 0 (Nat.succ_pos m), fun k hk ↦ ?_, ?_⟩
        · rw [← Function.iterate_succ_apply ratF k x]
          exact havoid (k + 1) (Nat.succ_lt_succ hk)
        · rwa [← Function.iterate_succ_apply ratF m x]

/-- Exact set coincidence `(fiberF j (-1) : Set ℂ) = preimageAt j`. -/
theorem coe_fiberF_neg_one_eq_preimageAt (j : ℕ) :
    (fiberF j (-1) : Set ℂ) = preimageAt j := by
  ext x
  rw [Finset.mem_coe, mem_fiberF_neg_one, mem_preimageAt_iff]

/-- Exact set coincidence `(fiberF n (-3) : Set ℂ) = polePreimageAt n`. -/
theorem coe_fiberF_neg_three_eq_polePreimageAt (n : ℕ) :
    (fiberF n (-3) : Set ℂ) = polePreimageAt n := by
  ext x
  rw [Finset.mem_coe, mem_fiberF_neg_three, mem_polePreimageAt_iff]

/-- `allZerosSet` is the exact union of complex roots of all $\{M_n(x)\}_{n=0}^{\infty}$
(Section 6.2 & Theorem 1.5). -/
theorem allZerosSet_eq_iUnion_roots_polyM :
    allZerosSet = ⋃ n : ℕ, {x : ℂ | Polynomial.aeval x (polyM n) = 0} := by
  ext x
  rw [mem_allZerosSet, mem_preimageSetP, Set.mem_iUnion]
  constructor
  · rintro (⟨j, hj⟩ | ⟨n, hn⟩)
    · refine ⟨j + 1, ?_⟩
      change Polynomial.aeval x (polyM (j + 1)) = 0
      rw [aeval_polyM_eq_prod, mul_eq_zero]
      right
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self j)) ?_
      have hprod0 : (∏ ω ∈ fiberF j (-1), (x - ω)) = 0 := by
        refine Finset.prod_eq_zero ?_ (sub_self x)
        rw [← Finset.mem_coe, coe_fiberF_neg_one_eq_preimageAt]
        exact hj
      rw [hprod0]
      exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ 3 (by decide)))
    · refine ⟨n, ?_⟩
      change Polynomial.aeval x (polyM n) = 0
      rw [aeval_polyM_eq_prod, mul_eq_zero]
      left
      refine Finset.prod_eq_zero ?_ (sub_self x)
      rw [← Finset.mem_coe, coe_fiberF_neg_three_eq_polePreimageAt]
      exact hn
  · rintro ⟨n, hn⟩
    change Polynomial.aeval x (polyM n) = 0 at hn
    rw [aeval_polyM_eq_prod, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff] at hn
    rcases hn with ⟨ω, hω, hsub⟩ | ⟨j, _, hpow⟩
    · right
      refine ⟨n, ?_⟩
      rw [sub_eq_zero.mp hsub, ← coe_fiberF_neg_three_eq_polePreimageAt, Finset.mem_coe]
      exact hω
    · left
      rw [pow_eq_zero_iff (Nat.ne_of_gt (Nat.one_le_pow _ 3 (by decide))),
        Finset.prod_eq_zero_iff] at hpow
      obtain ⟨ω, hω, hsub⟩ := hpow
      refine ⟨j, ?_⟩
      rw [sub_eq_zero.mp hsub, ← coe_fiberF_neg_one_eq_preimageAt, Finset.mem_coe]
      exact hω

/-- **Theorem 1.5 (literal polynomial-roots statement)**: the closure of the set of all complex
zeros
of $\{M_n(x)\}_{n=0}^{\infty}$ has a strictly positive distance to $[0, \infty)$. -/
theorem exists_pos_dist_closure_iUnion_roots_polyM_nonnegReal :
    ∃ Q : ℝ, 0 < Q ∧
      ∀ z ∈ closure (⋃ n : ℕ, {x : ℂ | Polynomial.aeval x (polyM n) = 0}),
        ∀ t : ℝ, 0 ≤ t → Q < dist z (t : ℂ) := by
  rw [← allZerosSet_eq_iUnion_roots_polyM]
  exact exists_pos_dist_closure_allZerosSet_nonnegReal

end Papers.arxiv_2312_05414

end
