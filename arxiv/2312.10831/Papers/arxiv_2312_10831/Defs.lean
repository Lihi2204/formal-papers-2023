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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Core Analytic and Lattice Definitions for Prelimit Wright–Fisher Stein Approximation

Foundational analytic and lattice-difference definitions and APIs for the prelimit generator
comparison approach to the steady-state Dirichlet approximation of the finite-population
Wright–Fisher Markov chain with parent-independent mutation (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`).

## Main declarations

- **$\ell_1$-norm and multi-index order**: `vecL1Norm`, `multiIdxOrder`,
  `exists_decompose_of_multiIdxOrder_succ`.
- **Iterated partial derivatives** (`\label{eq:Da}`): `partDeriv`, `multiPartDeriv`, with linearity,
  smoothness (`contDiff_partDeriv`, `contDiff_multiPartDeriv`), commutativity (`partDeriv_comm`,
  `multiPartDeriv_add_of_contDiff`, `partDeriv_multiPartDeriv_of_contDiff`), and box mean-value
  bounds (`abs_update_sub_le`, `abs_sub_le_of_partDeriv_le`).
- **Scaled lattice $\delta \mathbb{Z}^d$, floor map, and forward differences**: `gridFloor`,
  `gridPoint`, `scaledGrid`, `stepFwdDiff`, `multiFwdDiff`, with `multiFwdDiff_congr_stencil`
  and `abs_multiFwdDiff_le_two_pow_mul`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 1
  (eq. (1.4)); Section 2.1 ($\Delta^{\bm{a}}$); Appendix A ($k(\bm{x})$, lattice points).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2312_10831

/-! ### ℓ₁-norm and multi-index order -/

/-- The $\ell_1$-norm $\|x\|_1 = \sum_{i} |x_i|$ on $\mathbb{R}^d$. -/
def vecL1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, |x i|
theorem vecL1Norm_def {d : ℕ} (x : Fin d → ℝ) : vecL1Norm x = ∑ i, |x i| := by rfl
@[simp, grind =] theorem vecL1Norm_zero {d : ℕ} : vecL1Norm (0 : Fin d → ℝ) = 0 := by
  simp [vecL1Norm]
theorem vecL1Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp] theorem vecL1Norm_neg {d : ℕ} (x : Fin d → ℝ) : vecL1Norm (-x) = vecL1Norm x := by
  simp [vecL1Norm]
theorem vecL1Norm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecL1Norm (x + y) ≤ vecL1Norm x + vecL1Norm y := by
  simp only [vecL1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
theorem vecL1Norm_sub_comm {d : ℕ} (x y : Fin d → ℝ) : vecL1Norm (x - y) = vecL1Norm (y - x) := by
  simp [vecL1Norm, abs_sub_comm]
theorem abs_apply_le_vecL1Norm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : |x i| ≤ vecL1Norm x :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
theorem vecL1Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecL1Norm (c • x) = |c| * vecL1Norm x := by simp [vecL1Norm, abs_mul, Finset.mul_sum]
@[simp] theorem vecL1Norm_single {d : ℕ} (i : Fin d) (c : ℝ) : vecL1Norm (Pi.single i c) = |c| := by
  classical
  simp only [vecL1Norm, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp
theorem vecL1Norm_sub_le {d : ℕ} (x y z : Fin d → ℝ) :
    vecL1Norm (x - z) ≤ vecL1Norm (x - y) + vecL1Norm (y - z) := by
  simpa [sub_add_sub_cancel] using vecL1Norm_add_le (x - y) (y - z)

/-- The order $|\bm{a}|_1 = \sum_i a_i$ of a multi-index $\bm{a} \in \mathbb{N}^d$. -/
def multiIdxOrder {d : ℕ} (a : Fin d → ℕ) : ℕ := ∑ i, a i
theorem multiIdxOrder_def {d : ℕ} (a : Fin d → ℕ) : multiIdxOrder a = ∑ i, a i := by rfl
@[simp, grind =] theorem multiIdxOrder_zero {d : ℕ} : multiIdxOrder (0 : Fin d → ℕ) = 0 := by
  simp [multiIdxOrder]
@[simp] theorem multiIdxOrder_add {d : ℕ} (a b : Fin d → ℕ) :
    multiIdxOrder (a + b) = multiIdxOrder a + multiIdxOrder b := by
  simp [multiIdxOrder, Finset.sum_add_distrib]
@[simp] theorem multiIdxOrder_single {d : ℕ} (i : Fin d) (m : ℕ) :
    multiIdxOrder (Pi.single i m) = m := by
  classical
  simp [multiIdxOrder]
theorem apply_le_multiIdxOrder {d : ℕ} (a : Fin d → ℕ) (i : Fin d) : a i ≤ multiIdxOrder a :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
theorem multiIdxOrder_eq_zero_iff {d : ℕ} {a : Fin d → ℕ} : multiIdxOrder a = 0 ↔ a = 0 := by
  simp [multiIdxOrder, funext_iff]

/-- Decompose a multi-index of order `n + 1` as `a' + e_i` with `multiIdxOrder a' = n`. -/
theorem exists_decompose_of_multiIdxOrder_succ {d n : ℕ} {a : Fin d → ℕ}
    (ha : multiIdxOrder a = n + 1) :
    ∃ (i : Fin d) (a' : Fin d → ℕ), a = a' + Pi.single i 1 ∧ multiIdxOrder a' = n := by
  classical
  have hpos : 0 < ∑ i, a i := by rw [← multiIdxOrder_def, ha]; exact Nat.succ_pos n
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ i, a i = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
    omega
  have ha_eq : a = Function.update a i (a i - 1) + Pi.single i 1 := by
    ext j; by_cases hji : j = i
    · subst hji; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
    · simp [hji]
  have hord := congrArg multiIdxOrder ha_eq
  rw [ha, multiIdxOrder_add, multiIdxOrder_single] at hord
  exact ⟨i, Function.update a i (a i - 1), ha_eq, by omega⟩

/-! ### Partial derivatives and multi-index partial derivatives -/

/-- The first-order partial derivative $\partial_i f(x)$ of a function
$f : \mathbb{R}^d \to \mathbb{R}$. -/
def partDeriv {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update x i t)) (x i)
theorem partDeriv_def {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partDeriv i f x = deriv (fun t ↦ f (Function.update x i t)) (x i) := by rfl
@[simp] theorem partDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    partDeriv i (fun _ ↦ c) x = 0 := by simp [partDeriv]

/-- Derivative of the single-coordinate update curve `t ↦ Function.update x i t`. -/
theorem hasDerivAt_update {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) t₀ := by
  classical
  have hfn : (fun t : ℝ ↦ Function.update x i t) =
      fun t : ℝ ↦ x + (t - x i) • Pi.single i (1 : ℝ) := by
    ext t j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [hfn]
  simpa using (((hasDerivAt_id t₀).sub_const (x i)).smul_const (Pi.single i (1 : ℝ))).const_add x

/-- For a function differentiable at `x`, `partDeriv i f x` equals the Fréchet derivative at `x`
applied to the `i`-th standard basis vector. -/
theorem partDeriv_eq_fderiv {d : ℕ} {i : Fin d} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) : partDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

theorem partDeriv_fun_add {d : ℕ} {i : Fin d} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv i (fun y ↦ f y + g y) x = partDeriv i f x + partDeriv i g x := by
  classical exact deriv_fun_add (hf.comp_update i) (hg.comp_update i)
theorem partDeriv_add {d : ℕ} {i : Fin d} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv i (f + g) x = partDeriv i f x + partDeriv i g x := partDeriv_fun_add hf hg
theorem partDeriv_fun_sub {d : ℕ} {i : Fin d} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv i (fun y ↦ f y - g y) x = partDeriv i f x - partDeriv i g x := by
  classical exact deriv_fun_sub (hf.comp_update i) (hg.comp_update i)
theorem partDeriv_sub {d : ℕ} {i : Fin d} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partDeriv i (f - g) x = partDeriv i f x - partDeriv i g x := partDeriv_fun_sub hf hg
theorem partDeriv_const_mul {d : ℕ} (i : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partDeriv i (fun y ↦ c * f y) x = c * partDeriv i f x := deriv_const_mul_field c
theorem partDeriv_sub_const {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    partDeriv i (fun y ↦ f y - c) x = partDeriv i f x := deriv_sub_const c

private lemma partDeriv_comp_add_const {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ)
    (v x : Fin d → ℝ) :
    partDeriv i (fun y ↦ f (y + v)) x = partDeriv i f (x + v) := by
  classical
  have hupd : ∀ t : ℝ, Function.update x i t + v = Function.update (x + v) i (t + v i) := by
    intro t; ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  simp_rw [partDeriv_def, hupd, Pi.add_apply]
  exact deriv_comp_add_const (fun t ↦ f (Function.update (x + v) i t)) (v i) (x i)

private lemma contDiff_succ_ne_zero (n : WithTop ℕ∞) : n + 1 ≠ 0 := by
  cases n with
  | top => simp
  | coe n =>
    cases n with
    | top => simp
    | coe k =>
      intro h
      have h' : (k + 1 : ℕ) = 0 := by exact_mod_cast h
      omega

/-- A `C^{n+1}` function has `C^n` partial derivatives. -/
theorem contDiff_partDeriv {d : ℕ} {n : WithTop ℕ∞} {i : Fin d} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (partDeriv i f) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (contDiff_succ_ne_zero n)
  rw [show partDeriv i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) from
    funext fun x ↦ partDeriv_eq_fderiv (hdiff x)]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem contDiff_partDeriv_of_le {d : ℕ} {m n : WithTop ℕ∞} {i : Fin d} {f : (Fin d → ℝ) → ℝ}
    (hmn : m + 1 ≤ n) (hf : ContDiff ℝ n f) : ContDiff ℝ m (partDeriv i f) :=
  contDiff_partDeriv (hf.of_le hmn)

/-- Symmetry of mixed second partial derivatives for `C^2` functions. -/
theorem partDeriv_comm {d : ℕ} {i j : Fin d} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    partDeriv i (partDeriv j f) x = partDeriv j (partDeriv i f) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h_eq (k : Fin d) : partDeriv k f = fun y ↦ fderiv ℝ f y (Pi.single k 1) :=
    funext fun y ↦ partDeriv_eq_fderiv (hf1 y)
  have hd (k : Fin d) : HasFDerivAt (fun y ↦ fderiv ℝ f y (Pi.single k 1))
      ((fderiv ℝ (fderiv ℝ f) x).flip (Pi.single k 1)) x :=
    hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (Pi.single k 1)
  have h1 : partDeriv i (partDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    rw [h_eq j, partDeriv_eq_fderiv (hd j).differentiableAt, (hd j).fderiv]; rfl
  have h2 : partDeriv j (partDeriv i f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
    rw [h_eq i, partDeriv_eq_fderiv (hd i).differentiableAt, (hd i).fderiv]; rfl
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)

/-- Iterating a single-coordinate partial derivative agrees with the one-dimensional
iterated derivative along that coordinate slice. -/
theorem iterate_partDeriv_eq_iteratedDeriv {d : ℕ} (i : Fin d) (m : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (partDeriv i)^[m] f x = iteratedDeriv m (fun t ↦ f (Function.update x i t)) (x i) := by
  induction m generalizing x with
  | zero => simp [Function.update_eq_self]
  | succ m ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, partDeriv_def]
    congr 1; ext t; rw [ih (Function.update x i t), Function.update_self]
    congr 2; ext s; rw [Function.update_idem]

/-- The multi-index partial derivative
$D^{\bm{a}} f(\bm{x}) = \partial_{d-1}^{a_{d-1}} \cdots \partial_0^{a_0} f(\bm{x})$. -/
def multiPartDeriv {d : ℕ} (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Fin.foldl d (fun g i ↦ (partDeriv i)^[a i] g) f x

theorem multiPartDeriv_def {d : ℕ} (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiPartDeriv a f x = Fin.foldl d (fun g i ↦ (partDeriv i)^[a i] g) f x := by rfl

/-! #### General `Fin.foldl` operator helpers -/

private def foldOp {α : Type*} : (n : ℕ) → (Fin n → α → α) → (Fin n → ℕ) → α → α :=
  fun n op a f ↦ Fin.foldl n (fun g i ↦ (op i)^[a i] g) f

private lemma foldOp_zero_idx {α : Type*} (n : ℕ) (op : Fin n → α → α) (f : α) :
    foldOp n op 0 f = f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (fun i ↦ op i.succ) f

private lemma foldOp_single {α : Type*} (n : ℕ) (op : Fin n → α → α) (i : Fin n) (m : ℕ)
    (f : α) : foldOp n op (Pi.single i m) f = (op i)^[m] f := by
  classical
  induction n generalizing f with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [foldOp, Fin.foldl_succ, Pi.single_eq_same]
      have htail : (fun k : Fin n ↦
          (Pi.single (M := fun _ ↦ ℕ) (0 : Fin (n + 1)) m) k.succ) = 0 := by ext k; simp
      exact (congrArg (fun a' ↦ Fin.foldl n _ ((op 0)^[m] f)) htail).trans (foldOp_zero_idx n _ _)
    · rw [foldOp, Fin.foldl_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm,
        Function.iterate_zero_apply]
      have htail : (fun k : Fin n ↦
          (Pi.single (M := fun _ ↦ ℕ) j.succ m) k.succ) = Pi.single j m := by
        ext k; simp [Pi.single_apply, Fin.succ_inj]
      change foldOp n (fun k ↦ op k.succ)
        (fun k ↦ (Pi.single (M := fun _ ↦ ℕ) j.succ m) k.succ) f = _
      rw [htail, ih (fun k ↦ op k.succ) j f]

private lemma foldOp_fixed {α : Type*} (n : ℕ) (op : Fin n → α → α) (a : Fin n → ℕ)
    {z : α} (hz : ∀ i, op i z = z) : foldOp n op a z = z := by
  have hiter : ∀ (o : α → α), o z = z → ∀ m, o^[m] z = z := fun o ho m ↦ by
    induction m with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', ihm, ho]
  induction n with
  | zero => rfl
  | succ n ih =>
    change foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] z) = z
    rw [hiter (op 0) (hz 0) (a 0)]
    exact ih (fun i ↦ op i.succ) (fun i ↦ a i.succ) (fun i ↦ hz i.succ)

private lemma foldOp_eq_of_pos {α : Type*} (n : ℕ) (op : Fin n → α → α) (a : Fin n → ℕ)
    {f z : α} (hz : ∀ i, op i z = z) (hfz : ∀ i, op i f = z) (ha : 0 < ∑ i, a i) :
    foldOp n op a f = z := by
  induction n with
  | zero => simp at ha
  | succ n ih =>
    change foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] f) = z
    rw [Fin.sum_univ_succ] at ha
    by_cases ha0 : 0 < a 0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
      rw [hm, Function.iterate_succ_apply, hfz 0]
      have hiter : ∀ k, (op 0)^[k] z = z := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, hz 0]
      rw [hiter m]
      exact foldOp_fixed n (fun i ↦ op i.succ) (fun i ↦ a i.succ) (fun i ↦ hz i.succ)
    · have ha0' : a 0 = 0 := Nat.eq_zero_of_not_pos ha0
      rw [ha0', Function.iterate_zero_apply]
      rw [ha0', zero_add] at ha
      exact ih (fun i ↦ op i.succ) (fun i ↦ a i.succ) (fun i ↦ hz i.succ) (fun i ↦ hfz i.succ) ha

private lemma foldOp_map {α : Type*} (n : ℕ) (op : Fin n → α → α) (a : Fin n → ℕ)
    (T : α → α) (hcomm : ∀ i g, op i (T g) = T (op i g)) (f : α) :
    foldOp n op a (T f) = T (foldOp n op a f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hiter : ∀ m g, (op 0)^[m] (T g) = T ((op 0)^[m] g) := fun m g ↦ by
      induction m generalizing g with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, hcomm 0 g, ihm (op 0 g),
          Function.iterate_succ_apply]
    change foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] (T f)) =
      T (foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] f))
    rw [hiter (a 0) f]
    exact ih (fun i ↦ op i.succ) (fun i ↦ a i.succ) (fun i g ↦ hcomm i.succ g) ((op 0)^[a 0] f)

private lemma foldOp_add_uncond {α : Type*} (n : ℕ) (op : Fin n → α → α) (a b : Fin n → ℕ)
    (hcomm : ∀ i j g, op i (op j g) = op j (op i g)) (f : α) :
    foldOp n op (a + b) f = foldOp n op a (foldOp n op b f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change foldOp n (fun i ↦ op i.succ) ((fun i ↦ a i.succ) + (fun i ↦ b i.succ))
      ((op 0)^[a 0 + b 0] f) =
      foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0]
        (foldOp n (fun i ↦ op i.succ) (fun i ↦ b i.succ) ((op 0)^[b 0] f)))
    rw [Function.iterate_add_apply, ih (fun i ↦ op i.succ) (fun i ↦ a i.succ)
      (fun i ↦ b i.succ) (fun i j g ↦ hcomm i.succ j.succ g)]
    congr 1
    refine foldOp_map n (fun i ↦ op i.succ) (fun i ↦ b i.succ) ((op 0)^[a 0])
      (fun i g ↦ ?_) ((op 0)^[b 0] f)
    induction a 0 generalizing g with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← hcomm 0 i.succ ((op 0)^[m] g), ihm g]

private lemma foldOp_linear {α : Type*} (n : ℕ) (op : Fin n → (α → ℝ) → (α → ℝ))
    (a : Fin n → ℕ) (hadd : ∀ i f g, op i (fun x ↦ f x + g x) = fun x ↦ op i f x + op i g x)
    (f g : α → ℝ) :
    foldOp n op a (fun x ↦ f x + g x) = fun x ↦ foldOp n op a f x + foldOp n op a g x := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hiter : ∀ m (f₁ f₂ : α → ℝ), (op 0)^[m] (fun x ↦ f₁ x + f₂ x) =
        fun x ↦ (op 0)^[m] f₁ x + (op 0)^[m] f₂ x := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm => intro f₁ f₂; rw [Function.iterate_succ_apply, hadd 0 f₁ f₂, ihm,
          Function.iterate_succ_apply, Function.iterate_succ_apply]
    change foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ)
      ((op 0)^[a 0] (fun x ↦ f x + g x)) = _
    rw [hiter (a 0) f g]
    exact ih (fun i ↦ op i.succ) (fun i ↦ a i.succ) (fun i ↦ hadd i.succ) _ _

private lemma contDiff_iterate_op {d : ℕ} (op : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hreg : ∀ (k : WithTop ℕ∞) g, ContDiff ℝ (k + 1) g → ContDiff ℝ k (op g))
    (m : ℕ) (k : WithTop ℕ∞) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (k + m) f) :
    ContDiff ℝ k (op^[m] f) := by
  induction m generalizing k f with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hf1 : ContDiff ℝ ((k + m) + 1) f := by
      rwa [show (k + m) + 1 = k + (m + 1 : ℕ) by rw [Nat.cast_add, Nat.cast_one, add_assoc]]
    exact ih k (hreg (k + m) f hf1)

private lemma contDiff_foldOp {d n : ℕ} (op : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hreg : ∀ i (k : WithTop ℕ∞) g, ContDiff ℝ (k + 1) g → ContDiff ℝ k (op i g))
    (a : Fin n → ℕ) (k : WithTop ℕ∞) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + ∑ i, a i) f) : ContDiff ℝ k (foldOp n op a f) := by
  induction n generalizing k f with
  | zero => dsimp [foldOp]; simpa using hf
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hf
    have hf' : ContDiff ℝ ((k + ∑ i : Fin n, a i.succ) + a 0) f := by
      rwa [show (k + ∑ i : Fin n, a i.succ) + a 0 =
          k + ((a 0 + ∑ i : Fin n, a i.succ : ℕ) : WithTop ℕ∞) by
        rw [Nat.cast_add, add_assoc, add_comm (a 0 : WithTop ℕ∞)]]
    exact ih (fun i ↦ op i.succ) (fun i ↦ hreg i.succ) (fun i ↦ a i.succ) k
      (contDiff_iterate_op (op 0) (hreg 0) (a 0) (k + ∑ i : Fin n, a i.succ) hf')

private lemma comm_foldOp_of_contDiff {d n : ℕ}
    (T : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (op : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hop : ∀ i (k : WithTop ℕ∞) g, ContDiff ℝ (k + 1) g → ContDiff ℝ k (op i g))
    (hcomm : ∀ i g, ContDiff ℝ 2 g → T (op i g) = op i (T g))
    (a : Fin n → ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (∑ i, a i + 1 : ℕ) f) :
    T (foldOp n op a f) = foldOp n op a (T f) := by
  have hiter : ∀ (o : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)),
      (∀ (k : WithTop ℕ∞) g, ContDiff ℝ (k + 1) g → ContDiff ℝ k (o g)) →
      (∀ g, ContDiff ℝ 2 g → T (o g) = o (T g)) →
      ∀ m {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ (m + 1 : ℕ) g → T (o^[m] g) = o^[m] (T g) := by
    intro o ho hc m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro g hg
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h2 : ContDiff ℝ (2 + m : WithTop ℕ∞) g := by
        rwa [show (2 : WithTop ℕ∞) + m = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring]
      rw [hc (o^[m] g) (contDiff_iterate_op o ho m 2 h2),
        ihm (hg.of_le (by exact_mod_cast Nat.le_succ _))]
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change T (foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] f)) =
      foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] (T f))
    have hsum : ∑ i, a i + 1 = (∑ i : Fin n, a i.succ + 1) + a 0 := by
      rw [Fin.sum_univ_succ]; ring
    have hf0 : ContDiff ℝ ((∑ i : Fin n, a i.succ + 1 : ℕ) + a 0) f := by
      rwa [← Nat.cast_add, ← hsum]
    have hg0 : ContDiff ℝ (∑ i : Fin n, a i.succ + 1 : ℕ) ((op 0)^[a 0] f) :=
      contDiff_iterate_op (op 0) (hop 0) (a 0) _ hf0
    have hle : a 0 + 1 ≤ ∑ i, a i + 1 :=
      Nat.succ_le_succ (by rw [Fin.sum_univ_succ]; exact Nat.le_add_right _ _)
    rw [ih (fun i ↦ op i.succ) (fun i ↦ hop i.succ) (fun i ↦ hcomm i.succ) (fun i ↦ a i.succ) hg0,
      hiter (op 0) (hop 0) (hcomm 0) (a 0) (hf.of_le (by exact_mod_cast hle))]

private lemma op_foldOp_of_contDiff {d n : ℕ}
    (op : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hop : ∀ i (k : WithTop ℕ∞) g, ContDiff ℝ (k + 1) g → ContDiff ℝ k (op i g))
    (hcomm : ∀ i j g, ContDiff ℝ 2 g → op i (op j g) = op j (op i g))
    (j : Fin n) (a : Fin n → ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (∑ i, a i + 1 : ℕ) f) :
    op j (foldOp n op a f) = foldOp n op (a + Pi.single j 1) f := by
  classical
  induction n generalizing f with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have hsum : ∑ i, a i + 1 = (∑ i : Fin n, a i.succ + 1) + a 0 := by
      rw [Fin.sum_univ_succ]; ring
    have hf0 : ContDiff ℝ ((∑ i : Fin n, a i.succ + 1 : ℕ) + a 0) f := by
      rwa [← Nat.cast_add, ← hsum]
    have hf_tail : ContDiff ℝ (∑ i : Fin n, a i.succ + 1 : ℕ) ((op 0)^[a 0] f) :=
      contDiff_iterate_op (op 0) (hop 0) (a 0) _ hf0
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · change op 0 (foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] f)) =
        foldOp n (fun i ↦ op i.succ)
          (fun i ↦ (a + Pi.single (M := fun _ ↦ ℕ) (0 : Fin (n + 1)) 1) i.succ)
          ((op 0)^[a 0 + 1] f)
      have htail : (fun i : Fin n ↦
          (a + Pi.single (M := fun _ ↦ ℕ) (0 : Fin (n + 1)) 1) i.succ) =
          fun i ↦ a i.succ := by ext i; simp
      rw [htail, Function.iterate_succ_apply']
      exact comm_foldOp_of_contDiff (op 0) (fun i ↦ op i.succ) (fun i ↦ hop i.succ)
        (fun i g hg ↦ hcomm 0 i.succ g hg) (fun i ↦ a i.succ) hf_tail
    · change op k.succ (foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] f)) =
        foldOp n (fun i ↦ op i.succ)
          (fun i ↦ (a + Pi.single (M := fun _ ↦ ℕ) k.succ 1) i.succ) ((op 0)^[a 0] f)
      have htail : (fun i : Fin n ↦
          (a + Pi.single (M := fun _ ↦ ℕ) k.succ 1) i.succ) =
          (fun i ↦ a i.succ) + Pi.single k 1 := by
        ext i; simp [Pi.single_apply, Fin.succ_inj]
      rw [htail]
      exact ih (fun i ↦ op i.succ) (fun i ↦ hop i.succ)
        (fun i₁ i₂ g hg ↦ hcomm i₁.succ i₂.succ g hg) k (fun i ↦ a i.succ) hf_tail

/-! #### API for `multiPartDeriv` -/

@[simp, grind =]
theorem multiPartDeriv_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiPartDeriv 0 f x = f x := by
  change foldOp d partDeriv 0 f x = f x; rw [foldOp_zero_idx]

@[simp]
theorem multiPartDeriv_zero_fun {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℝ) :
    multiPartDeriv a (fun _ ↦ (0 : ℝ)) x = 0 := by
  change foldOp d partDeriv a (fun _ ↦ (0 : ℝ)) x = 0
  rw [foldOp_fixed d partDeriv a (fun i ↦ funext fun y ↦ partDeriv_const i 0 y)]

theorem multiPartDeriv_const_of_pos {d : ℕ} {a : Fin d → ℕ} (ha : 0 < multiIdxOrder a)
    (c : ℝ) (x : Fin d → ℝ) : multiPartDeriv a (fun _ ↦ c) x = 0 := by
  change foldOp d partDeriv a (fun _ ↦ c) x = 0
  rw [foldOp_eq_of_pos d partDeriv a (fun i ↦ funext fun y ↦ partDeriv_const i 0 y)
    (fun i ↦ funext fun y ↦ partDeriv_const i c y) ha]

theorem multiPartDeriv_single {d : ℕ} (i : Fin d) (m : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : multiPartDeriv (Pi.single i m) f x = (partDeriv i)^[m] f x := by
  change foldOp d partDeriv (Pi.single i m) f x = (partDeriv i)^[m] f x; rw [foldOp_single]

/-- Multi-index partial derivatives reduce smoothness order by $|\bm{a}|_1$. -/
theorem contDiff_multiPartDeriv {d : ℕ} {n : WithTop ℕ∞} {a : Fin d → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (n + multiIdxOrder a) f) :
    ContDiff ℝ n (multiPartDeriv a f) :=
  contDiff_foldOp partDeriv (fun _ _ _ hg ↦ contDiff_partDeriv hg) a n hf

theorem contDiff_multiPartDeriv_of_le {d : ℕ} {m n : WithTop ℕ∞} {a : Fin d → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hmn : m + multiIdxOrder a ≤ n) (hf : ContDiff ℝ n f) :
    ContDiff ℝ m (multiPartDeriv a f) :=
  contDiff_multiPartDeriv (hf.of_le hmn)

/-- Taking an extra partial derivative $\partial_i$ of $D^{\bm{a}} f$ yields
$D^{\bm{a} + \bm{e}_i} f$ when $f$ is $C^{|\bm{a}|_1 + 1}$. -/
theorem partDeriv_multiPartDeriv_of_contDiff {d : ℕ} {i : Fin d} {a : Fin d → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (multiIdxOrder a + 1) f) :
    partDeriv i (multiPartDeriv a f) = multiPartDeriv (a + Pi.single i 1) f :=
  op_foldOp_of_contDiff partDeriv (fun _ _ _ hg ↦ contDiff_partDeriv hg)
    (fun _ _ _ hg ↦ funext fun y ↦ partDeriv_comm hg y) i a hf

/-- Composition law $D^{\bm{a}+\bm{b}} f = D^{\bm{a}}(D^{\bm{b}} f)$ for
$C^{|\bm{a}+\bm{b}|_1}$ functions. -/
theorem multiPartDeriv_add_of_contDiff {d : ℕ} {a b : Fin d → ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (multiIdxOrder (a + b)) f) :
    multiPartDeriv (a + b) f = multiPartDeriv a (multiPartDeriv b f) := by
  suffices h : ∀ (n : ℕ) (a : Fin d → ℕ), multiIdxOrder a = n →
      ∀ (b : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ), ContDiff ℝ (multiIdxOrder (a + b)) f →
      multiPartDeriv (a + b) f = multiPartDeriv a (multiPartDeriv b f) from
    h (multiIdxOrder a) a rfl b f hf
  intro n
  induction n with
  | zero => intro a ha b f _; obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha; ext x; simp
  | succ n ih =>
    intro a ha b f hf
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    have hfa'b : ContDiff ℝ (multiIdxOrder (a' + b) + 1 : ℕ) f := by
      have hord : multiIdxOrder (a + b) = multiIdxOrder (a' + b) + 1 := by
        rw [ha_eq, add_right_comm, multiIdxOrder_add, multiIdxOrder_single]
      exact hord ▸ hf
    have hb_cd : ContDiff ℝ (multiIdxOrder a' + 1 : ℕ) (multiPartDeriv b f) := by
      refine contDiff_multiPartDeriv_of_le ?_ hf
      rw [multiIdxOrder_add, ha, ha'_ord]; exact_mod_cast le_rfl
    rw [ha_eq, add_right_comm, ← partDeriv_multiPartDeriv_of_contDiff hfa'b,
      ← partDeriv_multiPartDeriv_of_contDiff hb_cd,
      ih a' ha'_ord b f (hfa'b.of_le (by exact_mod_cast Nat.le_succ _))]

theorem multiPartDeriv_fun_add {d : ℕ} {a : Fin d → ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (multiIdxOrder a) f) (hg : ContDiff ℝ (multiIdxOrder a) g) (x : Fin d → ℝ) :
    multiPartDeriv a (fun y ↦ f y + g y) x = multiPartDeriv a f x + multiPartDeriv a g x := by
  suffices h : ∀ (n : ℕ) (a : Fin d → ℕ), multiIdxOrder a = n →
      ∀ (f g : (Fin d → ℝ) → ℝ), ContDiff ℝ (multiIdxOrder a) f → ContDiff ℝ (multiIdxOrder a) g →
      multiPartDeriv a (fun y ↦ f y + g y) =
        fun y ↦ multiPartDeriv a f y + multiPartDeriv a g y from
    congrFun (h (multiIdxOrder a) a rfl f g hf hg) x
  intro n
  induction n with
  | zero => intro a ha f g _ _; obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha; ext y; simp
  | succ n ih =>
    intro a ha f g hf hg
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    have hfa'1 : ContDiff ℝ (multiIdxOrder a' + 1 : ℕ) f := by rwa [ha'_ord, ← ha]
    have hga'1 : ContDiff ℝ (multiIdxOrder a' + 1 : ℕ) g := by rwa [ha'_ord, ← ha]
    have hfa' : ContDiff ℝ (multiIdxOrder a') f := hfa'1.of_le (by exact_mod_cast Nat.le_succ _)
    have hga' : ContDiff ℝ (multiIdxOrder a') g := hga'1.of_le (by exact_mod_cast Nat.le_succ _)
    rw [ha_eq, ← partDeriv_multiPartDeriv_of_contDiff (hfa'1.add hga'1),
      ← partDeriv_multiPartDeriv_of_contDiff hfa'1, ← partDeriv_multiPartDeriv_of_contDiff hga'1,
      ih a' ha'_ord f g hfa' hga']
    ext y
    have hdf : DifferentiableAt ℝ (multiPartDeriv a' f) y :=
      (contDiff_multiPartDeriv_of_le (m := 1)
        (by rw [ha'_ord]; exact_mod_cast (by omega : 1 + n ≤ n + 1)) hfa'1).differentiable
        one_ne_zero y
    have hdg : DifferentiableAt ℝ (multiPartDeriv a' g) y :=
      (contDiff_multiPartDeriv_of_le (m := 1)
        (by rw [ha'_ord]; exact_mod_cast (by omega : 1 + n ≤ n + 1)) hga'1).differentiable
        one_ne_zero y
    exact partDeriv_fun_add hdf hdg

theorem multiPartDeriv_const_mul {d : ℕ} (a : Fin d → ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : multiPartDeriv a (fun y ↦ c * f y) x = c * multiPartDeriv a f x :=
  congrFun (foldOp_map d partDeriv a (fun g y ↦ c * g y)
    (fun i g ↦ funext fun y ↦ partDeriv_const_mul i c g y) f) x

theorem multiPartDeriv_fun_sub {d : ℕ} {a : Fin d → ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (multiIdxOrder a) f) (hg : ContDiff ℝ (multiIdxOrder a) g) (x : Fin d → ℝ) :
    multiPartDeriv a (fun y ↦ f y - g y) x = multiPartDeriv a f x - multiPartDeriv a g x := by
  have hneg : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y := by ext y; ring
  rw [hneg, multiPartDeriv_fun_add hf (contDiff_const.mul hg), multiPartDeriv_const_mul]; ring

theorem multiPartDeriv_sub_const {d : ℕ} {a : Fin d → ℕ} (ha : 0 < multiIdxOrder a)
    (f : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    multiPartDeriv a (fun y ↦ f y - c) x = multiPartDeriv a f x := by
  suffices h : ∀ (n : ℕ) (op : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)),
      (∀ i g, op i (fun y ↦ g y - c) = op i g) → ∀ (a : Fin n → ℕ), 0 < ∑ i, a i →
        foldOp n op a (fun y ↦ f y - c) = foldOp n op a f from
    congrFun (h d partDeriv (fun i g ↦ funext fun y ↦ partDeriv_sub_const i g c y) a ha) x
  intro n
  induction n with
  | zero => intro _ _ a ha; simp at ha
  | succ n ih =>
    intro op hsub a ha
    change foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] (fun y ↦ f y - c)) =
      foldOp n (fun i ↦ op i.succ) (fun i ↦ a i.succ) ((op 0)^[a 0] f)
    rw [Fin.sum_univ_succ] at ha
    by_cases ha0 : 0 < a 0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
      rw [hm, Function.iterate_succ_apply, Function.iterate_succ_apply, hsub 0 f]
    · have ha0' : a 0 = 0 := Nat.eq_zero_of_not_pos ha0
      rw [ha0', Function.iterate_zero_apply, Function.iterate_zero_apply]
      rw [ha0', zero_add] at ha
      exact ih (fun i ↦ op i.succ) (fun i ↦ hsub i.succ) (fun i ↦ a i.succ) ha

/-- Translation equivariance of multi-index partial derivatives. -/
theorem multiPartDeriv_comp_add_const {d : ℕ} (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (v x : Fin d → ℝ) :
    multiPartDeriv a (fun y ↦ f (y + v)) x = multiPartDeriv a f (x + v) :=
  congrFun (foldOp_map d partDeriv a (fun g y ↦ g (y + v))
    (fun i g ↦ funext fun y ↦ partDeriv_comp_add_const i g v y) f) x

/-! ### Scaled lattice, floor map, and forward differences -/

/-- The coordinatewise floor map $k_j(\bm{x}) = \lfloor x_j / \delta \rfloor$. -/
def gridFloor {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) : Fin d → ℤ := fun j ↦ ⌊x j / δ⌋
theorem gridFloor_def {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) : gridFloor δ x = fun j ↦ ⌊x j / δ⌋ := by rfl
@[simp, grind =] theorem gridFloor_apply {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    gridFloor δ x j = ⌊x j / δ⌋ := by rfl
@[simp] theorem gridFloor_zero {d : ℕ} (δ : ℝ) : gridFloor δ (0 : Fin d → ℝ) = 0 := by ext j; simp
theorem mul_gridFloor_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin d → ℝ) (j : Fin d) :
    δ * (gridFloor δ x j : ℝ) ≤ x j := by
  rw [gridFloor_apply, mul_comm, ← le_div_iff₀ hδ]; exact Int.floor_le (x j / δ)
theorem lt_mul_gridFloor_add_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin d → ℝ) (j : Fin d) :
    x j < δ * ((gridFloor δ x j : ℝ) + 1) := by
  rw [gridFloor_apply, mul_comm, ← div_lt_iff₀ hδ]; exact Int.lt_floor_add_one (x j / δ)
theorem sub_mul_gridFloor_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin d → ℝ) (j : Fin d) :
    0 ≤ x j - δ * (gridFloor δ x j : ℝ) := sub_nonneg.mpr (mul_gridFloor_le hδ x j)
theorem sub_mul_gridFloor_lt {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin d → ℝ) (j : Fin d) :
    x j - δ * (gridFloor δ x j : ℝ) < δ := by have h := lt_mul_gridFloor_add_one hδ x j; linarith

/-- Embedding of an integer lattice vector $\bm{k} \in \mathbb{Z}^d$ into $\delta \mathbb{Z}^d$. -/
def gridPoint {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) : Fin d → ℝ := fun j ↦ δ * (k j : ℝ)
theorem gridPoint_def {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) :
    gridPoint δ k = fun j ↦ δ * (k j : ℝ) := by rfl
@[simp, grind =] theorem gridPoint_apply {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) (j : Fin d) :
    gridPoint δ k j = δ * (k j : ℝ) := by rfl
@[simp] theorem gridPoint_zero {d : ℕ} (δ : ℝ) : gridPoint δ (0 : Fin d → ℤ) = 0 := by ext j; simp
theorem gridPoint_add {d : ℕ} (δ : ℝ) (k l : Fin d → ℤ) :
    gridPoint δ (k + l) = gridPoint δ k + gridPoint δ l := by ext j; simp [mul_add]
theorem gridPoint_sub {d : ℕ} (δ : ℝ) (k l : Fin d → ℤ) :
    gridPoint δ (k - l) = gridPoint δ k - gridPoint δ l := by ext j; simp [mul_sub]
@[simp] theorem gridFloor_gridPoint {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : Fin d → ℤ) :
    gridFloor δ (gridPoint δ k) = k := by
  ext j; simp [gridFloor_apply, gridPoint_apply, hδ.ne']

/-- The scaled integer lattice $\delta \mathbb{Z}^d \subset \mathbb{R}^d$. -/
def scaledGrid (d : ℕ) (δ : ℝ) : Set (Fin d → ℝ) := Set.range (gridPoint (d := d) δ)
theorem scaledGrid_def (d : ℕ) (δ : ℝ) :
    scaledGrid d δ = Set.range (gridPoint (d := d) δ) := by rfl
@[simp, grind =] theorem mem_scaledGrid_iff {d : ℕ} {δ : ℝ} {x : Fin d → ℝ} :
    x ∈ scaledGrid d δ ↔ ∃ k : Fin d → ℤ, gridPoint δ k = x := by rfl
theorem zero_mem_scaledGrid (d : ℕ) (δ : ℝ) : (0 : Fin d → ℝ) ∈ scaledGrid d δ :=
  ⟨0, gridPoint_zero δ⟩
theorem gridPoint_mem_scaledGrid {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) :
    gridPoint δ k ∈ scaledGrid d δ := ⟨k, rfl⟩
theorem add_mem_scaledGrid {d : ℕ} {δ : ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ scaledGrid d δ) (hy : y ∈ scaledGrid d δ) : x + y ∈ scaledGrid d δ := by
  obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy; exact ⟨k + l, gridPoint_add δ k l⟩
theorem sub_mem_scaledGrid {d : ℕ} {δ : ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ scaledGrid d δ) (hy : y ∈ scaledGrid d δ) : x - y ∈ scaledGrid d δ := by
  obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy; exact ⟨k - l, gridPoint_sub δ k l⟩

/-- The first-order forward difference operator
$\Delta_i f(\bm{x}) = f(\bm{x} + \delta \bm{e}_i) - f(\bm{x})$ with step size $\delta$. -/
def stepFwdDiff {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  f (x + δ • Pi.single i 1) - f x
theorem stepFwdDiff_def {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    stepFwdDiff δ i f x = f (x + δ • Pi.single i 1) - f x := by rfl
@[simp] theorem stepFwdDiff_const {d : ℕ} (δ : ℝ) (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    stepFwdDiff δ i (fun _ ↦ c) x = 0 := by simp [stepFwdDiff]
theorem stepFwdDiff_fun_add {d : ℕ} (δ : ℝ) (i : Fin d) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    stepFwdDiff δ i (fun y ↦ f y + g y) x = stepFwdDiff δ i f x + stepFwdDiff δ i g x := by
  simp only [stepFwdDiff]; ring
theorem stepFwdDiff_fun_sub {d : ℕ} (δ : ℝ) (i : Fin d) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    stepFwdDiff δ i (fun y ↦ f y - g y) x = stepFwdDiff δ i f x - stepFwdDiff δ i g x := by
  simp only [stepFwdDiff]; ring
theorem stepFwdDiff_const_mul {d : ℕ} (δ : ℝ) (i : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : stepFwdDiff δ i (fun y ↦ c * f y) x = c * stepFwdDiff δ i f x := by
  simp only [stepFwdDiff]; ring
theorem stepFwdDiff_comm {d : ℕ} (δ : ℝ) (i j : Fin d) (f : (Fin d → ℝ) → ℝ) :
    stepFwdDiff δ i (stepFwdDiff δ j f) = stepFwdDiff δ j (stepFwdDiff δ i f) := by
  ext x; simp only [stepFwdDiff, add_right_comm]; ring

/-- The multi-index forward difference operator
$\Delta^{\bm{a}} f(\bm{x}) = \Delta_{d-1}^{a_{d-1}} \cdots \Delta_0^{a_0} f(\bm{x})$
with step size $\delta$. -/
def multiFwdDiff {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Fin.foldl d (fun g i ↦ (stepFwdDiff δ i)^[a i] g) f x
theorem multiFwdDiff_def {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiFwdDiff δ a f x = Fin.foldl d (fun g i ↦ (stepFwdDiff δ i)^[a i] g) f x := by rfl
@[simp, grind =] theorem multiFwdDiff_zero {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiFwdDiff δ 0 f x = f x := by
  change foldOp d (stepFwdDiff δ) 0 f x = f x; rw [foldOp_zero_idx]
theorem multiFwdDiff_single {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : multiFwdDiff δ (Pi.single i m) f x = (stepFwdDiff δ i)^[m] f x := by
  change foldOp d (stepFwdDiff δ) (Pi.single i m) f x = (stepFwdDiff δ i)^[m] f x
  rw [foldOp_single]
theorem multiFwdDiff_add {d : ℕ} (δ : ℝ) (a b : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    multiFwdDiff δ (a + b) f = multiFwdDiff δ a (multiFwdDiff δ b f) :=
  foldOp_add_uncond d (stepFwdDiff δ) a b (fun i j g ↦ stepFwdDiff_comm δ i j g) f
theorem multiFwdDiff_stepFwdDiff {d : ℕ} (δ : ℝ) (i : Fin d) (a : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    stepFwdDiff δ i (multiFwdDiff δ a f) = multiFwdDiff δ (a + Pi.single i 1) f := by
  rw [add_comm, multiFwdDiff_add]; ext x; rw [multiFwdDiff_single, Function.iterate_one]
theorem multiFwdDiff_fun_add {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    multiFwdDiff δ a (fun y ↦ f y + g y) x = multiFwdDiff δ a f x + multiFwdDiff δ a g x :=
  congrFun (foldOp_linear d (stepFwdDiff δ) a
    (fun i φ₁ φ₂ ↦ funext fun y ↦ stepFwdDiff_fun_add δ i φ₁ φ₂ y) f g) x
theorem multiFwdDiff_const_mul {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : multiFwdDiff δ a (fun y ↦ c * f y) x = c * multiFwdDiff δ a f x :=
  congrFun (foldOp_map d (stepFwdDiff δ) a (fun g y ↦ c * g y)
    (fun i g ↦ funext fun y ↦ stepFwdDiff_const_mul δ i c g y) f) x
theorem multiFwdDiff_fun_sub {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    multiFwdDiff δ a (fun y ↦ f y - g y) x = multiFwdDiff δ a f x - multiFwdDiff δ a g x := by
  have hneg : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y := by ext y; ring
  rw [hneg, multiFwdDiff_fun_add, multiFwdDiff_const_mul]; ring
theorem multiFwdDiff_const_of_pos {d : ℕ} (δ : ℝ) {a : Fin d → ℕ} (ha : 0 < multiIdxOrder a)
    (c : ℝ) (x : Fin d → ℝ) : multiFwdDiff δ a (fun _ ↦ c) x = 0 := by
  change foldOp d (stepFwdDiff δ) a (fun _ ↦ c) x = 0
  rw [foldOp_eq_of_pos d (stepFwdDiff δ) a (fun i ↦ funext fun y ↦ stepFwdDiff_const δ i 0 y)
    (fun i ↦ funext fun y ↦ stepFwdDiff_const δ i c y) ha]

private lemma add_step_add_grid {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) (i : Fin d) (b : Fin d → ℕ) :
    (x + δ • Pi.single i 1) + (fun j ↦ δ * (b j : ℝ)) =
      x + (fun j ↦ δ * ((b + Pi.single (M := fun _ ↦ ℕ) i 1) j : ℝ)) := by
  classical
  ext j; by_cases hji : j = i
  · subst hji; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one, Nat.cast_add, Nat.cast_one]; ring
  · simp [hji]

/-- A multi-index forward difference depends only on values at the stencil
$\{ \bm{x} + \delta \bm{b} : 0 \le \bm{b} \le \bm{a} \}$. -/
theorem multiFwdDiff_congr_stencil {d : ℕ} {δ : ℝ} {a : Fin d → ℕ}
    {f₁ f₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (h : ∀ b : Fin d → ℕ, (∀ i, b i ≤ a i) →
      f₁ (x + fun i ↦ δ * (b i : ℝ)) = f₂ (x + fun i ↦ δ * (b i : ℝ))) :
    multiFwdDiff δ a f₁ x = multiFwdDiff δ a f₂ x := by
  suffices hs : ∀ (n : ℕ) (a : Fin d → ℕ), multiIdxOrder a = n → ∀ (x : Fin d → ℝ),
      (∀ b : Fin d → ℕ, (∀ i, b i ≤ a i) →
        f₁ (x + fun i ↦ δ * (b i : ℝ)) = f₂ (x + fun i ↦ δ * (b i : ℝ))) →
      multiFwdDiff δ a f₁ x = multiFwdDiff δ a f₂ x from
    hs (multiIdxOrder a) a rfl x h
  intro n
  induction n with
  | zero =>
    intro a ha x h; obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha
    have h0 := h 0 (fun _ ↦ le_rfl)
    simpa [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl] using h0
  | succ n ih =>
    intro a ha x h
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    conv_lhs => rw [ha_eq, ← multiFwdDiff_stepFwdDiff, stepFwdDiff_def]
    conv_rhs => rw [ha_eq, ← multiFwdDiff_stepFwdDiff, stepFwdDiff_def]
    rw [ih a' ha'_ord (x + δ • Pi.single i 1) fun b hb ↦ by
        rw [add_step_add_grid]
        exact h (b + Pi.single i 1) fun j ↦ ha_eq ▸ Nat.add_le_add (hb j) le_rfl,
      ih a' ha'_ord x fun b hb ↦ h b fun j ↦ ha_eq ▸ (hb j).trans (Nat.le_add_right _ _)]

/-- Triangle-inequality bound for `multiFwdDiff` over its $2^{|\bm{a}|_1}$-weight stencil. -/
theorem abs_multiFwdDiff_le_two_pow_mul {d : ℕ} {δ : ℝ} {a : Fin d → ℕ}
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {M : ℝ}
    (h : ∀ b : Fin d → ℕ, (∀ i, b i ≤ a i) → |f (x + fun i ↦ δ * (b i : ℝ))| ≤ M) :
    |multiFwdDiff δ a f x| ≤ 2 ^ multiIdxOrder a * M := by
  suffices hs : ∀ (n : ℕ) (a : Fin d → ℕ), multiIdxOrder a = n → ∀ (x : Fin d → ℝ),
      (∀ b : Fin d → ℕ, (∀ i, b i ≤ a i) → |f (x + fun i ↦ δ * (b i : ℝ))| ≤ M) →
      |multiFwdDiff δ a f x| ≤ 2 ^ multiIdxOrder a * M from
    hs (multiIdxOrder a) a rfl x h
  intro n
  induction n with
  | zero =>
    intro a ha x h; obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha
    have h0 := h 0 (fun _ ↦ le_rfl)
    simpa [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl] using h0
  | succ n ih =>
    intro a ha x h
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    rw [ha_eq, ← multiFwdDiff_stepFwdDiff, stepFwdDiff_def]
    have h1 := ih a' ha'_ord (x + δ • Pi.single i 1) fun b hb ↦ by
      rw [add_step_add_grid]
      exact h (b + Pi.single i 1) fun j ↦ ha_eq ▸ Nat.add_le_add (hb j) le_rfl
    have h2 := ih a' ha'_ord x fun b hb ↦
      h b fun j ↦ ha_eq ▸ (hb j).trans (Nat.le_add_right _ _)
    rw [multiIdxOrder_add, multiIdxOrder_single, pow_succ]
    calc |multiFwdDiff δ a' f (x + δ • Pi.single i 1) - multiFwdDiff δ a' f x|
        ≤ |multiFwdDiff δ a' f (x + δ • Pi.single i 1)| + |multiFwdDiff δ a' f x| := abs_sub _ _
      _ ≤ 2 ^ multiIdxOrder a' * M + 2 ^ multiIdxOrder a' * M := add_le_add h1 h2
      _ = 2 ^ multiIdxOrder a' * 2 * M := by ring

@[simp]
theorem multiFwdDiff_zero_fun {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (x : Fin d → ℝ) :
    multiFwdDiff δ a (fun _ ↦ (0 : ℝ)) x = 0 :=
  congrFun (foldOp_fixed d (stepFwdDiff δ) a
    (fun i ↦ funext fun y ↦ stepFwdDiff_const δ i 0 y)) x

/-! ### Hybrid telescoping and box mean-value bounds -/

/-- Coordinate-by-coordinate telescoping triangle inequality along a hybrid path. -/
theorem abs_hybrid_telescope {α : Type*} {d : ℕ} (f : α → ℝ) (hybrid : ℕ → α)
    (stepBound : Fin d → ℝ)
    (hstep : ∀ (m : ℕ) (hm : m < d), |f (hybrid (m + 1)) - f (hybrid m)| ≤ stepBound ⟨m, hm⟩) :
    |f (hybrid d) - f (hybrid 0)| ≤ ∑ j : Fin d, stepBound j := by
  have htel : ∀ n : ℕ, n ≤ d →
      |f (hybrid n) - f (hybrid 0)| ≤ ∑ j : Fin d, if j.1 < n then stepBound j else 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      let i : Fin d := ⟨n, hn⟩
      have hsplit : (∑ j : Fin d, if j.1 < n + 1 then stepBound j else 0) =
          (∑ j : Fin d, if j.1 < n then stepBound j else 0) + stepBound i := by
        have hi : stepBound i = ∑ j : Fin d, if j = i then stepBound j else 0 := by simp
        rw [hi, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [i]
        · have hj_ne : j.1 ≠ n := fun h' ↦ hji (Fin.ext h')
          have hlt : j.1 < n + 1 ↔ j.1 < n := Nat.lt_succ_iff_lt_or_eq.trans (by simp [hj_ne])
          simp [hji, hlt]
      calc |f (hybrid (n + 1)) - f (hybrid 0)|
          ≤ |f (hybrid (n + 1)) - f (hybrid n)| + |f (hybrid n) - f (hybrid 0)| := abs_sub_le _ _ _
        _ ≤ stepBound i + ∑ j : Fin d, if j.1 < n then stepBound j else 0 :=
            add_le_add (hstep n hn) (ih (Nat.le_of_lt hn))
        _ = ∑ j : Fin d, if j.1 < n + 1 then stepBound j else 0 := by rw [hsplit, add_comm]
  exact (htel d le_rfl).trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp [j.2])

/-- One-coordinate mean-value bound on a convex interval. -/
theorem abs_update_sub_le {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (w : Fin d → ℝ) (i : Fin d) {M : ℝ} (s : Set ℝ) (hs : Convex ℝ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hbound : ∀ t ∈ s, |partDeriv i F (Function.update w i t)| ≤ M) :
    |F (Function.update w i b) - F (Function.update w i a)| ≤ M * |b - a| := by
  let γ : ℝ → ℝ := fun t ↦ F (Function.update w i t)
  have hγ_diff : ∀ t ∈ s, DifferentiableAt ℝ γ t := fun t _ ↦
    ((hF (Function.update w i t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_update w i t)).differentiableAt
  have hγ_bound : ∀ t ∈ s, ‖deriv γ t‖ ≤ M := fun t ht ↦ by
    have hderiv : deriv γ t = partDeriv i F (Function.update w i t) := by
      rw [partDeriv_def, Function.update_self]; congr 2; ext s'; rw [Function.update_idem]
    rw [Real.norm_eq_abs, hderiv]; exact hbound t ht
  simpa [γ, Real.norm_eq_abs] using hs.norm_image_sub_le_of_norm_deriv_le hγ_diff hγ_bound ha hb

/-- Coordinate-box mean-value inequality $|f(\bm{x}) - f(\bm{y})| \le M \|\bm{x} - \bm{y}\|_1$
for a differentiable function with partial derivatives bounded by $M$ on
$[\bm{x} \wedge \bm{y}, \bm{x} \vee \bm{y}]$. -/
theorem abs_sub_le_of_partDeriv_le {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) {M : ℝ} (x y : Fin d → ℝ)
    (hbound : ∀ (i : Fin d) (z : Fin d → ℝ), x ⊓ y ≤ z → z ≤ x ⊔ y → |partDeriv i f z| ≤ M) :
    |f x - f y| ≤ M * vecL1Norm (x - y) := by
  let hybrid : ℕ → Fin d → ℝ := fun k j ↦ if j.1 < k then x j else y j
  have h0 : hybrid 0 = y := by ext j; simp [hybrid]
  have hd : hybrid d = x := by ext j; simp [hybrid, j.2]
  have htel := abs_hybrid_telescope f hybrid (fun i ↦ M * |x i - y i|) fun k hk ↦ by
    let i : Fin d := ⟨k, hk⟩
    let w : Fin d → ℝ := hybrid k
    have hhyb_succ : hybrid (k + 1) = Function.update w i (x i) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hybrid, w, i]
      · have hj_ne : j.1 ≠ k := fun h' ↦ hji (Fin.ext h')
        have hlt : j.1 < k + 1 ↔ j.1 < k := Nat.lt_succ_iff_lt_or_eq.trans (by simp [hj_ne])
        simp [hybrid, w, hji, hlt]
    have hhyb_cur : hybrid k = Function.update w i (y i) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [w, hybrid, i]
      · simp [w, hji]
    rw [hhyb_succ, hhyb_cur]
    refine abs_update_sub_le hf w i (Set.uIcc (y i) (x i)) (convex_uIcc _ _)
      Set.left_mem_uIcc Set.right_mem_uIcc fun t ht ↦ hbound i _ (fun j ↦ ?_) (fun j ↦ ?_)
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self, Pi.inf_apply]; exact ht.1.trans_eq' (min_comm _ _)
      · rw [Function.update_of_ne hji, Pi.inf_apply]; dsimp [w, hybrid]; split_ifs <;> simp
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self, Pi.sup_apply]; exact ht.2.trans_eq (max_comm _ _)
      · rw [Function.update_of_ne hji, Pi.sup_apply]; dsimp [w, hybrid]; split_ifs <;> simp
  rw [hd, h0] at htel
  exact htel.trans_eq (by rw [← Finset.mul_sum, vecL1Norm_def]; rfl)

end Papers.arxiv_2312_10831
