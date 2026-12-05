module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_15818.ClassGC
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Sequence Space $c_0$, Its $\ell_1$ Dual Pairing, and $\ell_\infty$-Bidual Lifting

This module develops the functional-analytic sequence-space infrastructure for Subsection 1.3
(`main.tex` lines 227–228) of Das and Paul (`arXiv:2311.15818v2`): the Banach space `c0Subspace`
inside `ℓ_∞(ℕ)`, the canonical pairing `c0DualPairing` of `ℓ₁(ℕ)` with `c0Subspace`,
finite-support approximations and coordinate evaluations, Hahn–Banach lifting of sequences in
`ℓ_∞(ℕ)` annihilating `f ∈ ℓ₁(ℕ)` to elements of the bidual `(ker f)**`, and the canonical linear
isometry equivalence bridging `c0Subspace` and `c0DualPairing` to the canonical carrier
`C₀(ℕ, ℝ)` (`ZeroAtInftyContinuousMap ℕ ℝ`) and `ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ`.

## Main declarations

* `c0Subspace`, `mem_c0Subspace_iff`, `isClosed_c0Subspace`, `finSupC0`, `c0Basis`, `seqLInf`,
  `c0CoordEval`.
* `c0DualPairing`, `c0DualPairing_apply`, `c0DualPairing_c0Basis`,
  `mem_ker_c0DualPairing_finSupC0_iff`, `tendsto_c0DualPairing_sub_prefix`,
  `completeSpace_ker_c0DualPairing`.
* `lInfToBidualC0`, `lInfToBidualC0_apply`, `bidualLiftKer_exists`, `tsum_bidual_coord_eq_zero`,
  `hasClassGC_of_oneComplemented`.
* Canonical `C₀(ℕ, ℝ)` bridge: `c0EquivC0Subspace`, `dualEquiv_eq_c0DualPairing`,
  `kerDualEquivIso`, `completeSpace_ker_dualEquiv`, `lpLinearIsometryEquiv`,
  `hasClassGC_lp_iff_of_linearIsometryEquiv`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Subsection 1.3:
  - Lines 227–228: sequence-space, canonical `C₀(ℕ, ℝ)` dual identification, and dual-lifting
    setup for `ker(f) ⊆ c₀`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

section C0Infrastructure

/-- The classical Banach space $c_0 \subseteq \ell_\infty(\mathbb{N})$ of real sequences
converging to `0`. -/
@[expose] def c0Subspace : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) where
  carrier := {x : lp (fun _ : ℕ ↦ ℝ) ⊤ | Tendsto (x : ℕ → ℝ) atTop (nhds 0)}
  zero_mem' :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0)).congr fun n ↦
      (congrFun (lp.coeFn_zero (fun _ : ℕ ↦ ℝ) ⊤) n).symm
  add_mem' {a b} ha hb := by
    have h : Tendsto (fun n : ℕ ↦ (a : ℕ → ℝ) n + (b : ℕ → ℝ) n) atTop (nhds (0 + 0)) :=
      ha.add hb
    rw [add_zero] at h
    exact h.congr fun n ↦ (congrFun (lp.coeFn_add a b) n).symm
  smul_mem' c {x} hx := by
    have h : Tendsto (fun n : ℕ ↦ c • (x : ℕ → ℝ) n) atTop (nhds (c • 0)) := hx.const_smul c
    rw [smul_zero] at h
    exact h.congr fun n ↦ (congrFun (lp.coeFn_smul c x) n).symm

/-- Membership in `c0Subspace` is convergence of coordinates to `0`. -/
@[simp, grind =]
theorem mem_c0Subspace_iff {x : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    x ∈ c0Subspace ↔ Tendsto (x : ℕ → ℝ) atTop (nhds 0) := Iff.rfl

/-- Addition in `c0Subspace` acts coordinatewise. -/
@[simp]
theorem c0Subspace_coe_add (x y : c0Subspace) (n : ℕ) :
    ((x + y).1 : ℕ → ℝ) n = (x.1 : ℕ → ℝ) n + (y.1 : ℕ → ℝ) n :=
  congrFun (lp.coeFn_add x.1 y.1) n

/-- Scalar multiplication in `c0Subspace` acts coordinatewise. -/
@[simp]
theorem c0Subspace_coe_smul (c : ℝ) (x : c0Subspace) (n : ℕ) :
    ((c • x).1 : ℕ → ℝ) n = c * (x.1 : ℕ → ℝ) n :=
  congrFun (lp.coeFn_smul c x.1) n

/-- Subtraction in `c0Subspace` acts coordinatewise. -/
@[simp]
theorem c0Subspace_coe_sub (x y : c0Subspace) (n : ℕ) :
    ((x - y).1 : ℕ → ℝ) n = (x.1 : ℕ → ℝ) n - (y.1 : ℕ → ℝ) n :=
  congrFun (lp.coeFn_sub x.1 y.1) n

/-- Every coordinate of `x : c0Subspace` is bounded by `‖x‖`. -/
theorem abs_c0Subspace_apply_le_norm (x : c0Subspace) (n : ℕ) :
    |(x.1 : ℕ → ℝ) n| ≤ ‖x‖ :=
  lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero x.1 n

/-- Truncating `v : ℕ → ℝ` to indices `< N` as an element of `c0Subspace`. -/
noncomputable def finSupC0 (v : ℕ → ℝ) (N : ℕ) : c0Subspace :=
  ⟨⟨fun n ↦ if n < N then v n else 0, by
      refine memℓp_infty ⟨∑ n ∈ Finset.range N, |v n|, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs with hn
      · rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun k ↦ |v k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hn)
      · rw [Real.norm_eq_abs, abs_zero]
        exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩,
    tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
      simp [not_lt.mpr hn]⟩

/-- Coordinate evaluation of `finSupC0 v N`. -/
@[simp, grind =]
theorem finSupC0_apply (v : ℕ → ℝ) (N m : ℕ) :
    ((finSupC0 v N).1 : ℕ → ℝ) m = if m < N then v m else 0 := by
  simp [finSupC0]

/-- The `n`-th standard unit vector in `c0Subspace`. -/
noncomputable def c0Basis (n : ℕ) : c0Subspace :=
  finSupC0 (Pi.single n 1) (n + 1)

/-- Coordinate evaluation of `c0Basis n`. -/
@[simp, grind =]
theorem c0Basis_apply (n m : ℕ) :
    ((c0Basis n).1 : ℕ → ℝ) m = if m = n then 1 else 0 := by
  rw [c0Basis, finSupC0_apply]
  by_cases hm : m = n
  · subst hm; simp
  · simp [hm]

/-- Embedding a bounded real sequence `w : ℕ → ℝ` into `ℓ_∞(ℕ)`. -/
noncomputable def seqLInf (w : ℕ → ℝ) (M : ℝ) (hM : ∀ n, |w n| ≤ M) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨w, memℓp_infty ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩⟩

/-- Coordinate evaluation of `seqLInf w M hM`. -/
@[simp, grind =]
theorem seqLInf_apply (w : ℕ → ℝ) (M : ℝ) (hM : ∀ n, |w n| ≤ M) (n : ℕ) :
    (seqLInf w M hM : ℕ → ℝ) n = w n := by
  simp [seqLInf]

/-- The `n`-th continuous coordinate evaluation functional on `c0Subspace`. -/
noncomputable def c0CoordEval (n : ℕ) : StrongDual ℝ c0Subspace :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x.1 : ℕ → ℝ) n
      map_add' := fun x y ↦ c0Subspace_coe_add x y n
      map_smul' := fun c x ↦ c0Subspace_coe_smul c x n }
    1
    fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_c0Subspace_apply_le_norm x n

/-- Evaluation of `c0CoordEval n` at `x : c0Subspace`. -/
@[simp, grind =]
theorem c0CoordEval_apply (n : ℕ) (x : c0Subspace) :
    c0CoordEval n x = (x.1 : ℕ → ℝ) n := by
  simp [c0CoordEval]

/-- Operator norm bound `‖c0CoordEval n‖ ≤ 1`. -/
theorem norm_c0CoordEval_le_one (n : ℕ) : ‖c0CoordEval n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every `f ∈ ℓ₁(ℕ)` has summable absolute values. -/
theorem summable_abs_of_mem_l1 (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ |f n|) := by
  have hf := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at hf
  simpa [Real.norm_eq_abs] using hf

/-- The `ℓ₁`-norm of `f` equals `∑' n : ℕ, |f n|`. -/
theorem tsum_abs_eq_norm_l1 (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    (∑' n : ℕ, |f n|) = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

/-- Coordinatewise product of `f ∈ ℓ₁(ℕ)` and `x ∈ c0Subspace` is summable. -/
theorem summable_mul_c0 (f : lp (fun _ : ℕ ↦ ℝ) 1) (x : c0Subspace) :
    Summable (fun n : ℕ ↦ f n * (x.1 : ℕ → ℝ) n) :=
  Summable.of_norm_bounded ((summable_abs_of_mem_l1 f).mul_right ‖x‖) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_c0Subspace_apply_le_norm x n) (abs_nonneg _)

/-- Tail sums `∑' k, g (k + N)` of a summable real series converge to `0`. -/
theorem tendsto_tsum_tail_zero {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, g (k + N)) atTop (nhds 0) := by
  have h_eq (N : ℕ) : (∑' k : ℕ, g (k + N)) = (∑' i : ℕ, g i) - ∑ i ∈ Finset.range N, g i := by
    have hs := hg.sum_add_tsum_nat_add N
    linarith
  simp_rw [h_eq]
  have hlim : Tendsto (fun N : ℕ ↦ (∑' i : ℕ, g i) - ∑ i ∈ Finset.range N, g i) atTop
      (nhds ((∑' i : ℕ, g i) - ∑' i : ℕ, g i)) :=
    tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat
  simpa [sub_self] using hlim

/-- Identifying `f ∈ ℓ₁(ℕ)` as a continuous linear functional `x ↦ ∑' n, f n * x n` on
`c0Subspace`. -/
noncomputable def c0DualPairing (f : lp (fun _ : ℕ ↦ ℝ) 1) : StrongDual ℝ c0Subspace :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n : ℕ, f n * (x.1 : ℕ → ℝ) n
      map_add' := fun x y ↦ by
        simp_rw [c0Subspace_coe_add, mul_add]
        exact (summable_mul_c0 f x).tsum_add (summable_mul_c0 f y)
      map_smul' := fun c x ↦ by
        simp_rw [c0Subspace_coe_smul, ← mul_assoc, mul_comm (f _) c, mul_assoc]
        exact tsum_mul_left }
    ‖f‖
    fun x ↦ by
      have hterm := summable_mul_c0 f x
      have hdom := (summable_abs_of_mem_l1 f).mul_right ‖x‖
      calc |∑' n : ℕ, f n * (x.1 : ℕ → ℝ) n|
          = ‖∑' n : ℕ, f n * (x.1 : ℕ → ℝ) n‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' n : ℕ, ‖f n * (x.1 : ℕ → ℝ) n‖ := norm_tsum_le_tsum_norm hterm.norm
        _ = ∑' n : ℕ, |f n * (x.1 : ℕ → ℝ) n| := tsum_congr fun _ ↦ Real.norm_eq_abs _
        _ ≤ ∑' n : ℕ, |f n| * ‖x‖ := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) hterm.abs hdom
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_c0Subspace_apply_le_norm x n) (abs_nonneg _)
        _ = (∑' n : ℕ, |f n|) * ‖x‖ := tsum_mul_right
        _ = ‖f‖ * ‖x‖ := by rw [tsum_abs_eq_norm_l1]

/-- Evaluation of `c0DualPairing f` at `x : c0Subspace`. -/
@[simp, grind =]
theorem c0DualPairing_apply (f : lp (fun _ : ℕ ↦ ℝ) 1) (x : c0Subspace) :
    c0DualPairing f x = ∑' n : ℕ, f n * (x.1 : ℕ → ℝ) n := by
  simp [c0DualPairing]

/-- Evaluating `c0DualPairing f` at the `n`-th basis vector gives `f n`. -/
theorem c0DualPairing_c0Basis (f : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    c0DualPairing f (c0Basis n) = f n := by
  rw [c0DualPairing_apply, tsum_eq_single n]
  · simp
  · intro m hm; simp [hm]

/-- Membership in `ker (c0DualPairing f)` is vanishing of `∑' n, f n * x n`. -/
theorem mem_ker_c0DualPairing_iff {f : lp (fun _ : ℕ ↦ ℝ) 1} {x : c0Subspace} :
    x ∈ LinearMap.ker (c0DualPairing f).toLinearMap ↔
      (∑' n : ℕ, f n * (x.1 : ℕ → ℝ) n) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, c0DualPairing_apply]

/-- Evaluating `c0DualPairing f` on `finSupC0 v N` reduces to a finite sum over `range N`. -/
theorem c0DualPairing_finSupC0 (f : lp (fun _ : ℕ ↦ ℝ) 1) (v : ℕ → ℝ) (N : ℕ) :
    c0DualPairing f (finSupC0 v N) = ∑ n ∈ Finset.range N, f n * v n := by
  rw [c0DualPairing_apply, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [finSupC0_apply, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hn)).elim]
  · intro n hn
    rw [finSupC0_apply, ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_range.not.mp hn) h).elim,
      mul_zero]

/-- Characterization of `finSupC0 v N ∈ ker (c0DualPairing f)`. -/
theorem mem_ker_c0DualPairing_finSupC0_iff (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (v : ℕ → ℝ) (N : ℕ) :
    finSupC0 v N ∈ LinearMap.ker (c0DualPairing f).toLinearMap ↔
      ∑ n ∈ Finset.range N, f n * v n = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, c0DualPairing_finSupC0]

/-- Finite partial sums `∑ n < N, f n • c0CoordEval n` converge to `c0DualPairing f` in norm. -/
theorem tendsto_c0DualPairing_sub_prefix (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    Tendsto (fun N : ℕ ↦ c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n)
      atTop (nhds 0) := by
  have hnorm_le (N : ℕ) :
      ‖c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n‖ ≤
        ∑' k : ℕ, |f (k + N)| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ ↦ abs_nonneg _) fun x ↦ ?_
    have hsplit := (summable_mul_c0 f x).sum_add_tsum_nat_add N
    have hdiff : (c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n) x =
        ∑' k : ℕ, f (k + N) * (x.1 : ℕ → ℝ) (k + N) := by
      rw [sub_apply, c0DualPairing_apply, sum_apply]
      simp_rw [smul_apply, smul_eq_mul, c0CoordEval_apply]
      linarith
    rw [hdiff, Real.norm_eq_abs]
    have htail_sum : Summable (fun k : ℕ ↦ f (k + N) * (x.1 : ℕ → ℝ) (k + N)) :=
      (summable_mul_c0 f x).comp_injective (add_left_injective N)
    have hdom : Summable (fun k : ℕ ↦ |f (k + N)| * ‖x‖) :=
      ((summable_abs_of_mem_l1 f).comp_injective (add_left_injective N)).mul_right ‖x‖
    calc |∑' k : ℕ, f (k + N) * (x.1 : ℕ → ℝ) (k + N)|
        = ‖∑' k : ℕ, f (k + N) * (x.1 : ℕ → ℝ) (k + N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + N) * (x.1 : ℕ → ℝ) (k + N)‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ = ∑' k : ℕ, |f (k + N) * (x.1 : ℕ → ℝ) (k + N)| :=
          tsum_congr fun _ ↦ Real.norm_eq_abs _
      _ ≤ ∑' k : ℕ, |f (k + N)| * ‖x‖ := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_sum.abs hdom
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_c0Subspace_apply_le_norm x (k + N)) (abs_nonneg _)
      _ = (∑' k : ℕ, |f (k + N)|) * ‖x‖ := tsum_mul_right
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
  exact tendsto_tsum_tail_zero (summable_abs_of_mem_l1 f)

end C0Infrastructure

section BidualLifting

/-- Finite partial sums of `|g (c0Basis n)|` are bounded by `‖g‖` for any
`g : StrongDual ℝ c0Subspace`. -/
theorem sum_abs_eval_basis_c0_le (g : StrongDual ℝ c0Subspace) (s : Finset ℕ) :
    ∑ n ∈ s, |g (c0Basis n)| ≤ ‖g‖ := by
  let u : c0Subspace :=
    finSupC0 (fun n ↦ if n ∈ s then (if 0 ≤ g (c0Basis n) then 1 else -1) else 0)
      (s.sup id + 1)
  have hu_norm : ‖u‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖((u.1 : ℕ → ℝ) n)‖ ≤ 1
    dsimp only [u]
    rw [finSupC0_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hu_eval : g u = ∑ n ∈ s, |g (c0Basis n)| := by
    have hu_eq : u =
        ∑ n ∈ s, (if 0 ≤ g (c0Basis n) then (1 : ℝ) else -1) • c0Basis n := by
      ext m
      change (u.1 : ℕ → ℝ) m =
        (((∑ n ∈ s, (if 0 ≤ g (c0Basis n) then (1 : ℝ) else -1) • c0Basis n).1 : ℕ → ℝ) m)
      rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
      simp_rw [Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        c0Basis_apply]
      dsimp only [u]
      rw [finSupC0_apply]
      by_cases hms : m ∈ s
      · have hm_lt : m < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hms)
        rw [ite_eq_left_iff.mpr fun h ↦ (h hm_lt).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hms).elim, Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [Ne.symm hbm]
        · intro hm_not; exact (hm_not hms).elim
      · have hsum0 : ∑ x ∈ s, (if 0 ≤ g (c0Basis x) then (1 : ℝ) else -1) *
            (if m = x then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hmx : m ≠ x := fun h ↦ hms (h ▸ hx)
          simp [hmx]
        rw [hsum0, ite_eq_right_iff.mpr fun h ↦ (hms h).elim, ite_self]
    rw [hu_eq, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    split_ifs with hgn
    · rw [abs_of_nonneg hgn]; ring
    · push Not at hgn; rw [abs_of_neg hgn]; ring
  calc ∑ n ∈ s, |g (c0Basis n)|
      = g u := hu_eval.symm
    _ ≤ ‖g u‖ := Real.le_norm_self _
    _ ≤ ‖g‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
    _ = ‖g‖ := mul_one _

/-- For every `g : StrongDual ℝ c0Subspace`, `n ↦ |g (c0Basis n)|` is summable. -/
theorem summable_eval_basis_c0 (g : StrongDual ℝ c0Subspace) :
    Summable (fun n : ℕ ↦ |g (c0Basis n)|) :=
  summable_of_sum_le (c := ‖g‖) (fun _ ↦ abs_nonneg _) (sum_abs_eval_basis_c0_le g)

private lemma summable_mul_bidual_c0 (w : lp (fun _ : ℕ ↦ ℝ) ⊤) (g : StrongDual ℝ c0Subspace) :
    Summable (fun n : ℕ ↦ w n * g (c0Basis n)) :=
  Summable.of_norm_bounded ((summable_eval_basis_c0 g).mul_left ‖w‖) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero w n) (abs_nonneg _)

/-- Every `g ∈ (c₀)*` acts on `u ∈ c₀` via the absolutely convergent series
`∑' n, u n * g (c0Basis n)`. -/
theorem eval_c0_eq_tsum (g : StrongDual ℝ c0Subspace) (u : c0Subspace) :
    g u = ∑' n : ℕ, (u.1 : ℕ → ℝ) n * g (c0Basis n) := by
  have hsum_g := summable_eval_basis_c0 g
  have hdom := hsum_g.mul_left ‖u‖
  have hterm : Summable (fun n : ℕ ↦ (u.1 : ℕ → ℝ) n * g (c0Basis n)) :=
    Summable.of_norm_bounded hdom fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_c0Subspace_apply_le_norm u n) (abs_nonneg _)
  have hpart (K : ℕ) :
      g (finSupC0 (u.1 : ℕ → ℝ) K) = ∑ n ∈ Finset.range K, (u.1 : ℕ → ℝ) n * g (c0Basis n) := by
    have hu_eq : finSupC0 (u.1 : ℕ → ℝ) K =
        ∑ n ∈ Finset.range K, ((u.1 : ℕ → ℝ) n) • c0Basis n := by
      ext m
      change ((finSupC0 (u.1 : ℕ → ℝ) K).1 : ℕ → ℝ) m =
        (((∑ n ∈ Finset.range K, ((u.1 : ℕ → ℝ) n) • c0Basis n).1 : ℕ → ℝ) m)
      rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply, finSupC0_apply]
      simp_rw [Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        c0Basis_apply]
      by_cases hm : m < K
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [Ne.symm hbm]
        · intro hm_not; exact (hm_not (Finset.mem_range.mpr hm)).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, Finset.sum_eq_zero]
        intro b hb
        have hmb : m ≠ b := by
          have hb_lt := Finset.mem_range.mp hb
          omega
        simp [hmb]
    rw [hu_eq, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have ht_trunc : Tendsto (fun K : ℕ ↦ g (finSupC0 (u.1 : ℕ → ℝ) K)) atTop (nhds (g u)) := by
    refine (g.continuous.tendsto u).comp (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (mem_c0Subspace_iff.mp u.2) (ε / 2) (half_pos hε)
    refine ⟨K₀, fun K hK ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle_half : ‖finSupC0 (u.1 : ℕ → ℝ) K - u‖ ≤ ε / 2 := by
      refine lp.norm_le_of_forall_le (half_pos hε).le fun n ↦ ?_
      change ‖((finSupC0 (u.1 : ℕ → ℝ) K - u).1 : ℕ → ℝ) n‖ ≤ ε / 2
      rw [c0Subspace_coe_sub, finSupC0_apply]
      split_ifs with hn
      · simp [(half_pos hε).le]
      · push Not at hn
        have hdist := hK₀ n (hK.trans hn)
        rw [Real.dist_eq, sub_zero] at hdist
        simpa [Real.norm_eq_abs] using hdist.le
    linarith
  have ht_sum : Tendsto (fun K : ℕ ↦ g (finSupC0 (u.1 : ℕ → ℝ) K)) atTop
      (nhds (∑' n : ℕ, (u.1 : ℕ → ℝ) n * g (c0Basis n))) := by
    simp_rw [hpart]
    exact hterm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht_trunc ht_sum

/-- Canonical embedding of `w ∈ ℓ_∞(ℕ)` into `(c₀)**`. -/
noncomputable def lInfToBidualC0 (w : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    StrongDual ℝ (StrongDual ℝ c0Subspace) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∑' n : ℕ, w n * g (c0Basis n)
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [add_apply, mul_add]
        exact (summable_mul_bidual_c0 w g₁).tsum_add (summable_mul_bidual_c0 w g₂)
      map_smul' := fun c g ↦ by
        simp_rw [smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (w _) c, mul_assoc]
        exact tsum_mul_left }
    ‖w‖
    fun g ↦ by
      have hsum_g := summable_eval_basis_c0 g
      have hdom := hsum_g.mul_left ‖w‖
      have hterm := summable_mul_bidual_c0 w g
      rw [Real.norm_eq_abs]
      calc |∑' n : ℕ, w n * g (c0Basis n)|
          = ‖∑' n : ℕ, w n * g (c0Basis n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' n : ℕ, ‖w n * g (c0Basis n)‖ := norm_tsum_le_tsum_norm hterm.norm
        _ = ∑' n : ℕ, |w n * g (c0Basis n)| := tsum_congr fun _ ↦ Real.norm_eq_abs _
        _ ≤ ∑' n : ℕ, ‖w‖ * |g (c0Basis n)| := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) hterm.abs hdom
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero w n) (abs_nonneg _)
        _ = ‖w‖ * ∑' n : ℕ, |g (c0Basis n)| := tsum_mul_left
        _ ≤ ‖w‖ * ‖g‖ := mul_le_mul_of_nonneg_left
            (hsum_g.tsum_le_of_sum_le (sum_abs_eval_basis_c0_le g)) (norm_nonneg _)

/-- Evaluation of `lInfToBidualC0 w` at `g : StrongDual ℝ c0Subspace`. -/
@[simp, grind =]
theorem lInfToBidualC0_apply (w : lp (fun _ : ℕ ↦ ℝ) ⊤) (g : StrongDual ℝ c0Subspace) :
    lInfToBidualC0 w g = ∑' n : ℕ, w n * g (c0Basis n) := by
  simp [lInfToBidualC0]

/-- Any `w ∈ ℓ_∞(ℕ)` satisfying `∑' n, f n * w n = 0` lifts to an element `zH` in the bidual
of `H = ker(c0DualPairing f)` whose distance to any `u ∈ H` is bounded by `sup_n |w n - u n|`. -/
theorem bidualLiftKer_exists (f : lp (fun _ : ℕ ↦ ℝ) 1) (w : lp (fun _ : ℕ ↦ ℝ) ⊤)
    (hw : (∑' n : ℕ, f n * w n) = 0) :
    ∃ zH : StrongDual ℝ (StrongDual ℝ (LinearMap.ker (c0DualPairing f).toLinearMap)),
      ∀ (u : LinearMap.ker (c0DualPairing f).toLinearMap) (r : ℝ), 0 ≤ r →
        (∀ n : ℕ, |w n - (u.1.1 : ℕ → ℝ) n| ≤ r) →
        zH ∈ Metric.closedBall (NormedSpace.inclusionInDoubleDual ℝ _ u) r := by
  let H := LinearMap.ker (c0DualPairing f).toLinearMap
  let z_c0 : StrongDual ℝ (StrongDual ℝ c0Subspace) := lInfToBidualC0 w
  have hz_c0_ann : z_c0 (c0DualPairing f) = 0 := by
    rw [lInfToBidualC0_apply]
    simp_rw [c0DualPairing_c0Basis, mul_comm (w _) (f _)]
    exact hw
  have hex_H (g : StrongDual ℝ H) :
      ∃ g₀ : StrongDual ℝ c0Subspace, (∀ y : H, g₀ y = g y) ∧ ‖g₀‖ = ‖g‖ :=
    exists_extension_norm_eq H g
  choose extH hextH_agree hextH_norm using hex_H
  have hz_c0_ker (g₀ : StrongDual ℝ c0Subspace) (hg₀ : ∀ y : H, g₀ y = 0) : z_c0 g₀ = 0 := by
    by_cases hf0 : c0DualPairing f = 0
    · have hg₀_eq : g₀ = 0 := by
        ext u
        have hu_mem : u ∈ H := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hf0, zero_apply]
        exact hg₀ ⟨u, hu_mem⟩
      rw [hg₀_eq, map_zero]
    · have hex_u₀ : ∃ u₀ : c0Subspace, c0DualPairing f u₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hf0 (ContinuousLinearMap.ext hall)
      obtain ⟨u₀, hu₀⟩ := hex_u₀
      let c : ℝ := g₀ u₀ / c0DualPairing f u₀
      have hg₀_eq : g₀ = c • c0DualPairing f := by
        ext u
        let y_c0 : c0Subspace := u - ((c0DualPairing f u / c0DualPairing f u₀) • u₀)
        have hy_ker : y_c0 ∈ H := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
          dsimp only [y_c0]
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀, sub_self]
        have hy0 := hg₀ ⟨y_c0, hy_ker⟩
        dsimp only [y_c0] at hy0
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hy0
        rw [smul_apply, smul_eq_mul, hy0]
        dsimp only [c]; ring
      rw [hg₀_eq, map_smul, hz_c0_ann, smul_zero]
  let zH_lin : StrongDual ℝ H →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ z_c0 (extH g)
      map_add' := fun g₁ g₂ ↦ by
        have hdiff : z_c0 (extH (g₁ + g₂) - (extH g₁ + extH g₂)) = 0 :=
          hz_c0_ker _ fun y ↦ by simp [hextH_agree]
        rw [map_sub, map_add, sub_eq_zero] at hdiff
        exact hdiff
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply]
        have hdiff : z_c0 (extH (c • g) - c • extH g) = 0 :=
          hz_c0_ker _ fun y ↦ by simp [hextH_agree]
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hdiff
        exact hdiff }
  let zH : StrongDual ℝ (StrongDual ℝ H) :=
    zH_lin.mkContinuous ‖z_c0‖ fun g ↦ by
      simp only [zH_lin, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |z_c0 (extH g)| = ‖z_c0 (extH g)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z_c0‖ * ‖extH g‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖z_c0‖ * ‖g‖ := by rw [hextH_norm]
  refine ⟨zH, fun u r hr_nonneg hbound ↦ ?_⟩
  rw [Metric.mem_closedBall]
  refine (dist_eq_norm zH _).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hr_nonneg fun g ↦ ?_
  have heval : (zH - NormedSpace.inclusionInDoubleDual ℝ H u) g =
      (z_c0 - NormedSpace.inclusionInDoubleDual ℝ c0Subspace u.1) (extH g) := by
    rw [sub_apply, sub_apply]
    have h1 : zH g = z_c0 (extH g) := rfl
    have h2 : NormedSpace.inclusionInDoubleDual ℝ H u g = g u := rfl
    have h3 : NormedSpace.inclusionInDoubleDual ℝ c0Subspace u.1 (extH g) = extH g u.1 := rfl
    rw [h1, h2, h3, hextH_agree g u]
  rw [heval]
  have hsum_g := summable_eval_basis_c0 (extH g)
  have hterm_u : Summable (fun n : ℕ ↦ (u.1.1 : ℕ → ℝ) n * extH g (c0Basis n)) :=
    Summable.of_norm_bounded (hsum_g.mul_left ‖u.1‖) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_c0Subspace_apply_le_norm u.1 n) (abs_nonneg _)
  have hterm_w : Summable (fun n : ℕ ↦ w n * extH g (c0Basis n)) :=
    summable_mul_bidual_c0 w (extH g)
  have hdiff_c0 : (z_c0 - NormedSpace.inclusionInDoubleDual ℝ c0Subspace u.1) (extH g) =
      ∑' n : ℕ, (w n - (u.1.1 : ℕ → ℝ) n) * extH g (c0Basis n) := by
    rw [sub_apply]
    have hz_eq : z_c0 (extH g) = ∑' n : ℕ, w n * extH g (c0Basis n) :=
      lInfToBidualC0_apply w (extH g)
    have hj_eq : NormedSpace.inclusionInDoubleDual ℝ c0Subspace u.1 (extH g) = extH g u.1 := rfl
    rw [hz_eq, hj_eq, eval_c0_eq_tsum (extH g) u.1, ← hterm_w.tsum_sub hterm_u]
    refine tsum_congr fun n ↦ by ring
  rw [hdiff_c0, Real.norm_eq_abs]
  have hdom := hsum_g.mul_left r
  have hterm_diff : Summable (fun n : ℕ ↦ (w n - (u.1.1 : ℕ → ℝ) n) * extH g (c0Basis n)) :=
    Summable.of_norm_bounded hdom fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound n) (abs_nonneg _)
  calc |∑' n : ℕ, (w n - (u.1.1 : ℕ → ℝ) n) * extH g (c0Basis n)|
      = ‖∑' n : ℕ, (w n - (u.1.1 : ℕ → ℝ) n) * extH g (c0Basis n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖(w n - (u.1.1 : ℕ → ℝ) n) * extH g (c0Basis n)‖ :=
        norm_tsum_le_tsum_norm hterm_diff.norm
    _ = ∑' n : ℕ, |(w n - (u.1.1 : ℕ → ℝ) n) * extH g (c0Basis n)| :=
        tsum_congr fun _ ↦ Real.norm_eq_abs _
    _ ≤ ∑' n : ℕ, r * |extH g (c0Basis n)| := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hterm_diff.abs hdom
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound n) (abs_nonneg _)
    _ = r * ∑' n : ℕ, |extH g (c0Basis n)| := tsum_mul_left
    _ ≤ r * ‖extH g‖ := mul_le_mul_of_nonneg_left
        (hsum_g.tsum_le_of_sum_le (sum_abs_eval_basis_c0_le (extH g))) hr_nonneg
    _ = r * ‖g‖ := by rw [hextH_norm]

/-- For any `z ∈ (ker(c0DualPairing f))**`, the coordinate sequence
`n ↦ z ((c0CoordEval n).comp subtypeL)` pairs against `f` to an absolutely summable series with
sum `0`. -/
theorem tsum_bidual_coord_eq_zero (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (z : StrongDual ℝ (StrongDual ℝ (LinearMap.ker (c0DualPairing f).toLinearMap))) :
    Summable (fun n : ℕ ↦ f n * z ((c0CoordEval n).comp
      (LinearMap.ker (c0DualPairing f).toLinearMap).subtypeL)) ∧
    (∑' n : ℕ, f n * z ((c0CoordEval n).comp
      (LinearMap.ker (c0DualPairing f).toLinearMap).subtypeL)) = 0 := by
  let H := LinearMap.ker (c0DualPairing f).toLinearMap
  let e_coord : ℕ → StrongDual ℝ H := fun n ↦ (c0CoordEval n).comp H.subtypeL
  have hsub_norm : ‖H.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have he_norm (n : ℕ) : ‖e_coord n‖ ≤ 1 := by
    calc ‖(c0CoordEval n).comp H.subtypeL‖ ≤ ‖c0CoordEval n‖ * ‖H.subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_c0CoordEval_le_one n) hsub_norm (norm_nonneg _) zero_le_one
      _ = 1 := mul_one _
  have hw_bdd (n : ℕ) : |z (e_coord n)| ≤ ‖z‖ := by
    calc |z (e_coord n)| = ‖z (e_coord n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z‖ * ‖e_coord n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (he_norm n) (norm_nonneg z)
      _ = ‖z‖ := mul_one _
  have hsum_fw : Summable (fun n : ℕ ↦ f n * z (e_coord n)) :=
    Summable.of_norm_bounded ((summable_abs_of_mem_l1 f).mul_right ‖z‖) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hw_bdd n) (abs_nonneg _)
  refine ⟨hsum_fw, ?_⟩
  have hcomp_zero : (c0DualPairing f).comp H.subtypeL = 0 := by
    ext y
    exact y.2
  have hnorm_dual (N : ℕ) :
      ‖∑ n ∈ Finset.range N, f n • e_coord n‖ ≤
        ‖c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n‖ := by
    have heq : -(∑ n ∈ Finset.range N, f n • e_coord n) =
        (c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n).comp H.subtypeL := by
      ext y
      simp [hcomp_zero, e_coord]
    rw [← norm_neg, heq]
    calc ‖(c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n).comp H.subtypeL‖
        ≤ ‖c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n‖ * ‖H.subtypeL‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n‖ * 1 :=
          mul_le_mul_of_nonneg_left hsub_norm (norm_nonneg _)
      _ = ‖c0DualPairing f - ∑ n ∈ Finset.range N, f n • c0CoordEval n‖ := mul_one _
  have ht_dual : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n • e_coord n) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_dual
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_c0DualPairing_sub_prefix f)))
  have ht_z : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n * z (e_coord n)) atTop (nhds 0) := by
    have hcomp := (z.continuous.tendsto 0).comp ht_dual
    rw [map_zero] at hcomp
    refine hcomp.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  exact tendsto_nhds_unique hsum_fw.hasSum.tendsto_sum_nat ht_z

/-- The sequence space `c0Subspace` is closed in `ℓ_∞(ℕ)`. -/
theorem isClosed_c0Subspace : IsClosed (c0Subspace : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm ?_ subset_closure
  intro u hu
  change Tendsto (u : ℕ → ℝ) atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (mem_c0Subspace_iff.mp hv_mem) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 : |(u : ℕ → ℝ) n - (v : ℕ → ℝ) n| < ε / 2 := by
    have hle : |(u : ℕ → ℝ) n - (v : ℕ → ℝ) n| ≤ ‖u - v‖ := by
      rw [← Pi.sub_apply, ← lp.coeFn_sub]
      exact lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (u - v) n
    exact hle.trans_lt (by rwa [dist_eq_norm] at hv_dist)
  have h2 : |(v : ℕ → ℝ) n| < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero] at h
  calc |(u : ℕ → ℝ) n|
      = |((u : ℕ → ℝ) n - (v : ℕ → ℝ) n) + (v : ℕ → ℝ) n| := by ring_nf
    _ ≤ |(u : ℕ → ℝ) n - (v : ℕ → ℝ) n| + |(v : ℕ → ℝ) n| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- `ker(c0DualPairing f)` is a complete normed space. -/
theorem completeSpace_ker_c0DualPairing (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    CompleteSpace (LinearMap.ker (c0DualPairing f).toLinearMap) := by
  have : CompleteSpace c0Subspace := isClosed_c0Subspace.completeSpace_coe
  exact (ContinuousLinearMap.isClosed_ker (c0DualPairing f)).completeSpace_coe

/-- If `X` is `1`-complemented in `Y` and `Y` belongs to class `(GC)`, then `X` belongs to
class `(GC)` (`main.tex` line 227). -/
theorem hasClassGC_of_oneComplemented {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (hι : ∀ x : X, ‖ι x‖ = ‖x‖) (hP : ‖P‖ ≤ 1) (hPι : ∀ x : X, P (ι x) = x)
    (hY : HasClassGC Y) : HasClassGC X := by
  refine hasClassGC_def.mpr fun n _ a ↦
    (hasTupleDoubleDualBallIntersection_def a).mpr fun r hr ⟨z, hz⟩ ↦ ?_
  rw [Set.mem_iInter] at hz
  have hι_norm : ‖ι‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, hι]
  let w_lin : StrongDual ℝ Y →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ z (g.comp ι)
      map_add' := fun g₁ g₂ ↦ by
        have h : (g₁ + g₂).comp ι = g₁.comp ι + g₂.comp ι := by ext x; simp
        rw [h, map_add]
      map_smul' := fun c g ↦ by
        have h : (c • g).comp ι = c • g.comp ι := by ext x; simp
        rw [h, map_smul, RingHom.id_apply] }
  let w : StrongDual ℝ (StrongDual ℝ Y) :=
    w_lin.mkContinuous ‖z‖ fun g ↦ by
      change ‖z (g.comp ι)‖ ≤ ‖z‖ * ‖g‖
      calc ‖z (g.comp ι)‖ ≤ ‖z‖ * ‖g.comp ι‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖z‖ * (‖g‖ * ‖ι‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg z)
        _ ≤ ‖z‖ * (‖g‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hι_norm (norm_nonneg g)) (norm_nonneg z)
        _ = ‖z‖ * ‖g‖ := by ring
  have hw_ball : (⋂ i, Metric.closedBall
      (NormedSpace.inclusionInDoubleDual ℝ Y (ι (a i))) (r i)).Nonempty := by
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (hr i).le fun g ↦ ?_
    have hdiff : (w - NormedSpace.inclusionInDoubleDual ℝ Y (ι (a i))) g =
        (z - NormedSpace.inclusionInDoubleDual ℝ X (a i)) (g.comp ι) := by
      rw [sub_apply, sub_apply, NormedSpace.dual_def, NormedSpace.dual_def]
      rfl
    have hzi : ‖z - NormedSpace.inclusionInDoubleDual ℝ X (a i)‖ ≤ r i :=
      (dist_eq_norm z _).symm.trans_le (Metric.mem_closedBall.mp (hz i))
    rw [hdiff]
    calc ‖(z - NormedSpace.inclusionInDoubleDual ℝ X (a i)) (g.comp ι)‖
        ≤ ‖z - NormedSpace.inclusionInDoubleDual ℝ X (a i)‖ * ‖g.comp ι‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ r i * (‖g‖ * 1) := mul_le_mul hzi
          ((ContinuousLinearMap.opNorm_comp_le g ι).trans
            (mul_le_mul_of_nonneg_left hι_norm (norm_nonneg g)))
          (norm_nonneg _) (hr i).le
      _ = r i * ‖g‖ := by ring
  obtain ⟨y, hy⟩ := hasClassGC_def.mp hY n (fun i ↦ ι (a i)) r hr hw_ball
  rw [Set.mem_iInter] at hy
  refine ⟨P y, Set.mem_iInter.mpr fun i ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hyi : ‖y - ι (a i)‖ ≤ r i :=
    (dist_eq_norm y _).symm.trans_le (Metric.mem_closedBall.mp (hy i))
  calc ‖P y - a i‖ = ‖P (y - ι (a i))‖ := by conv_lhs => rw [← hPι (a i), ← map_sub]
    _ ≤ ‖P‖ * ‖y - ι (a i)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * r i := mul_le_mul hP hyi (norm_nonneg _) zero_le_one
    _ = r i := one_mul _

end BidualLifting

section CanonicalC0Bridge

/-- Canonical linear isometry equivalence identifying `C₀(ℕ, ℝ)` with `c0Subspace ⊆ ℓ_∞(ℕ)`. -/
noncomputable def c0EquivC0Subspace : ZeroAtInftyContinuousMap ℕ ℝ ≃ₗᵢ[ℝ] c0Subspace where
  toFun x := ⟨ZeroAtInftyContinuousMap.toLpInfty ℝ x, by
    rw [mem_c0Subspace_iff]
    have h := x.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    exact h.congr fun n ↦ (ZeroAtInftyContinuousMap.toLpInfty_apply (𝕜 := ℝ) x n).symm⟩
  map_add' x y := by
    ext n
    change (ZeroAtInftyContinuousMap.toLpInfty ℝ (x + y) : ℕ → ℝ) n =
      ((ZeroAtInftyContinuousMap.toLpInfty ℝ x + ZeroAtInftyContinuousMap.toLpInfty ℝ y) :
        ℕ → ℝ) n
    simp [ZeroAtInftyContinuousMap.toLpInfty_apply]
  map_smul' c x := by
    ext n
    change (ZeroAtInftyContinuousMap.toLpInfty ℝ (c • x) : ℕ → ℝ) n =
      ((c • ZeroAtInftyContinuousMap.toLpInfty ℝ x) : ℕ → ℝ) n
    simp [ZeroAtInftyContinuousMap.toLpInfty_apply]
  invFun y := ZeroAtInftyContinuousMap.mkOfDiscrete (y.1 : ℕ → ℝ) (by
    rw [Nat.cofinite_eq_atTop]
    exact mem_c0Subspace_iff.mp y.2)
  left_inv x := by
    ext n
    simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, ZeroAtInftyContinuousMap.toLpInfty_apply]
  right_inv y := by
    ext n
    change (ZeroAtInftyContinuousMap.toLpInfty ℝ _ : ℕ → ℝ) n = (y.1 : ℕ → ℝ) n
    simp [ZeroAtInftyContinuousMap.toLpInfty_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  norm_map' x := by
    change ‖ZeroAtInftyContinuousMap.toLpInfty ℝ x‖ = ‖x‖
    exact (ZeroAtInftyContinuousMap.toLpInfty ℝ).norm_map x

/-- Coordinate evaluation of `c0EquivC0Subspace x`. -/
@[simp, grind =]
theorem c0EquivC0Subspace_apply (x : ZeroAtInftyContinuousMap ℕ ℝ) (n : ℕ) :
    ((c0EquivC0Subspace x).1 : ℕ → ℝ) n = x n := by
  change (ZeroAtInftyContinuousMap.toLpInfty ℝ x : ℕ → ℝ) n = x n
  exact ZeroAtInftyContinuousMap.toLpInfty_apply x n

/-- Coordinate evaluation of `c0EquivC0Subspace.symm y`. -/
@[simp, grind =]
theorem c0EquivC0Subspace_symm_apply (y : c0Subspace) (n : ℕ) :
    c0EquivC0Subspace.symm y n = (y.1 : ℕ → ℝ) n := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (y.1 : ℕ → ℝ) _ n = (y.1 : ℕ → ℝ) n
  simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Under `c0EquivC0Subspace`, the canonical pairing `ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f`
agrees with `c0DualPairing f`. -/
theorem dualEquiv_eq_c0DualPairing (f : lp (fun _ : ℕ ↦ ℝ) 1) (x : ZeroAtInftyContinuousMap ℕ ℝ) :
    ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f x = c0DualPairing f (c0EquivC0Subspace x) := by
  rw [ZeroAtInftyContinuousMap.dualEquiv_apply, c0DualPairing_apply]
  refine tsum_congr fun n ↦ ?_
  rw [c0EquivC0Subspace_apply]

/-- Canonical linear isometry equivalence between the hyperplane
`ker(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f)` in `C₀(ℕ, ℝ)` and
`ker(c0DualPairing f)` in `c0Subspace`. -/
noncomputable def kerDualEquivIso (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap ≃ₗᵢ[ℝ]
      LinearMap.ker (c0DualPairing f).toLinearMap where
  toFun x := ⟨c0EquivC0Subspace x.1, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← dualEquiv_eq_c0DualPairing]
    exact x.2⟩
  map_add' x y := Subtype.ext (c0EquivC0Subspace.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (c0EquivC0Subspace.map_smul c x.1)
  invFun y := ⟨c0EquivC0Subspace.symm y.1, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dualEquiv_eq_c0DualPairing,
      c0EquivC0Subspace.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (c0EquivC0Subspace.symm_apply_apply x.1)
  right_inv y := Subtype.ext (c0EquivC0Subspace.apply_symm_apply y.1)
  norm_map' x := by
    change ‖c0EquivC0Subspace x.1‖ = ‖x.1‖
    exact c0EquivC0Subspace.norm_map x.1

/-- Evaluation of `kerDualEquivIso f` on elements of the kernel. -/
@[simp, grind =]
theorem kerDualEquivIso_apply (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (x : LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) :
    (kerDualEquivIso f x).1 = c0EquivC0Subspace x.1 := by
  rfl

/-- `ker(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f)` is a complete normed space. -/
theorem completeSpace_ker_dualEquiv (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    CompleteSpace (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) :=
  (ContinuousLinearMap.isClosed_ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f)).completeSpace_coe

/-- A linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` induces a linear isometry equivalence
`Lp E p μ ≃ₗᵢ[ℝ] Lp F p μ` for any `1 ≤ p` via `ContinuousLinearMap.compLpL`. -/
noncomputable def lpLinearIsometryEquiv {Ω E F : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    MeasureTheory.Lp E p μ ≃ₗᵢ[ℝ] MeasureTheory.Lp F p μ := by
  let eCLM : E →L[ℝ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSymmCLM : F →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heCLM_norm : ‖eCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [eCLM]
  have heSymmCLM_norm : ‖eSymmCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [eSymmCLM]
  refine
    { toLinearEquiv :=
        { toFun := eCLM.compLpL p μ
          map_add' := fun f g ↦ (eCLM.compLpL p μ).map_add f g
          map_smul' := fun c f ↦ (eCLM.compLpL p μ).map_smul c f
          invFun := eSymmCLM.compLpL p μ
          left_inv := fun f ↦ by
            apply MeasureTheory.Lp.ext
            filter_upwards
              [eSymmCLM.coeFn_compLpL (eCLM.compLpL p μ f),
               eCLM.coeFn_compLpL f] with ω h1 h2
            rw [h1, h2]
            exact e.symm_apply_apply (f ω)
          right_inv := fun g ↦ by
            apply MeasureTheory.Lp.ext
            filter_upwards
              [eCLM.coeFn_compLpL (eSymmCLM.compLpL p μ g),
               eSymmCLM.coeFn_compLpL g] with ω h1 h2
            rw [h1, h2]
            exact e.apply_symm_apply (g ω) }
      norm_map' := fun f ↦ ?_ }
  refine le_antisymm ?_ ?_
  · calc ‖eCLM.compLpL p μ f‖ ≤ ‖eCLM.compLpL p μ‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖eCLM‖ * ‖f‖ := mul_le_mul_of_nonneg_right eCLM.norm_compLpL_le (norm_nonneg _)
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right heCLM_norm (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  · have hback : eSymmCLM.compLpL p μ (eCLM.compLpL p μ f) = f := by
      apply MeasureTheory.Lp.ext
      filter_upwards
        [eSymmCLM.coeFn_compLpL (eCLM.compLpL p μ f),
         eCLM.coeFn_compLpL f] with ω h1 h2
      rw [h1, h2]
      exact e.symm_apply_apply (f ω)
    calc ‖f‖ = ‖eSymmCLM.compLpL p μ (eCLM.compLpL p μ f)‖ := by rw [hback]
      _ ≤ ‖eSymmCLM.compLpL p μ‖ * ‖eCLM.compLpL p μ f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖eSymmCLM‖ * ‖eCLM.compLpL p μ f‖ :=
          mul_le_mul_of_nonneg_right eSymmCLM.norm_compLpL_le (norm_nonneg _)
      _ ≤ 1 * ‖eCLM.compLpL p μ f‖ := mul_le_mul_of_nonneg_right heSymmCLM_norm (norm_nonneg _)
      _ = ‖eCLM.compLpL p μ f‖ := one_mul _

/-- Class `(GC)` for `Lp` Bochner spaces is preserved under linear isometric equivalences of the
target Banach space. -/
theorem hasClassGC_lp_iff_of_linearIsometryEquiv {Ω E F : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    HasClassGC (MeasureTheory.Lp E p μ) ↔ HasClassGC (MeasureTheory.Lp F p μ) :=
  LinearIsometryEquiv.hasClassGC_iff (lpLinearIsometryEquiv μ p e)

end CanonicalC0Bridge

end Papers.arxiv_2311_15818
