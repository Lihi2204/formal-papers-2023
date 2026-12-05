module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Papers.arxiv_2307_09949.Models

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sparse Lazy Hypercube Expander Witness for the Allowable Class $\mathcal{A}_{c,\alpha}$

This module constructs an explicit sparse symmetric doubly stochastic expander family in the
allowable interconnection class $\mathcal{A}_{\log 2, 1}$ from `arXiv:2307.09949` in Lean under
standard Lean axioms. Whereas the all-$(1/k)$ matrix `uniformMatrix k` is dense, the main
motivation of `arXiv:2307.09949` is to interconnect cut locations along a directed cycle using
genuinely sparse expanding graphs whose spectral gap decays at most polylogarithmically in $k$.

For $k = 2^d$ ($d \ge 1$), the $\frac{1}{2}$-lazy simple random walk on the $d$-dimensional Boolean
hypercube $\{0, 1\}^d$ has row support of size $d + 1 = \log_2 k + 1$ (so its edge density
$(d + 1) / 2^d$ tends to $0$ exponentially as $d \to \infty$), is symmetric, doubly stochastic, and
irreducible, and diagonalizes explicitly in the Walsh–Hadamard basis (`BooleanFunction.walshChar`)
with eigenvalues $1 - |S| / d$ ($S \subseteq \{0, \dots, d - 1\}$). Consequently its exact absolute
spectral gap is $\lambda(A_{2^d}) = 1 / d = (\log 2) (\log(2^d))^{-1} = \Delta_{2^d}(\log 2, 1)$,
placing it in `classA (Real.log 2) 1 (2 ^ d)` for every $d \ge 1$.

## Main declarations

* **Lazy hypercube walk matrices**: `lazyCubeBoolMatrix`, `lazyHypercubeMatrix`.
* **Symmetry, doubly stochasticity, and irreducibility**: `isSymm_lazyCubeBoolMatrix`,
  `lazyCubeBoolMatrix_mem_doublyStochastic`, `isIrreducible_lazyCubeBoolMatrix`,
  `isSymm_lazyHypercubeMatrix`, `lazyHypercubeMatrix_mem_doublyStochastic`,
  `isIrreducible_lazyHypercubeMatrix`.
* **Sparsity and vanishing edge density**: `card_row_support_lazyCubeBoolMatrix_eq`,
  `card_row_support_lazyHypercubeMatrix_eq`, `card_row_support_lazyHypercubeMatrix_le`,
  `tendsto_lazyHypercubeMatrix_degree_density`, `tendsto_row_support_density_lazyHypercubeMatrix`.
* **Walsh–Hadamard spectral analysis**: `lazyCubeBoolMatrix_mulVec_walshChar`,
  `mem_spectrum_lazyCubeBoolMatrix_iff`, `mem_spectrum_lazyHypercubeMatrix_iff`,
  `spectralGap_lazyCubeBoolMatrix`, `spectralGap_lazyHypercubeMatrix`.
* **Allowable expander class witness**: `deltaGap_log_two_one_two_pow`,
  `lazyHypercubeMatrix_mem_classA`, `lazyHypercubeMatrix_mem_classA_of_le`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Definition 4: `deltaGap_log_two_one_two_pow`,
  `lazyHypercubeMatrix_mem_classA`, `lazyHypercubeMatrix_mem_classA_of_le`.
* Theorems 5 and 6: sparse interconnection witness in
  $\mathcal{A}_{c,\alpha}$ (`c = \log 2`, `\alpha = 1`) with row degree $d + 1 \ll 2^d$, realized
  by `lazyHypercubeMatrix`, `card_row_support_lazyHypercubeMatrix_le`,
  `tendsto_lazyHypercubeMatrix_degree_density`, and `spectralGap_lazyHypercubeMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Finset Filter

namespace Papers.arxiv_2307_09949

/-! ### 1. Lazy Random Walk on the Boolean Hypercube -/

/-- Transition matrix of the $\frac{1}{2}$-lazy simple random walk on the Boolean hypercube
$\{0, 1\}^d$ (`Fin d → Bool`), equal to the $1 \times 1$ identity matrix when $d = 0$. -/
noncomputable def lazyCubeBoolMatrix (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  if d = 0 then 1
  else Matrix.of fun x y ↦
    (1 / 2 : ℝ) * (if x = y then 1 else 0) +
      (1 / (2 * (d : ℝ))) * ∑ r : Fin d, if y = Function.update x r (!x r) then 1 else 0
lemma lazyCubeBoolMatrix_def (d : ℕ) :
    lazyCubeBoolMatrix d =
      if d = 0 then 1
      else Matrix.of fun x y ↦
        (1 / 2 : ℝ) * (if x = y then 1 else 0) +
          (1 / (2 * (d : ℝ))) * ∑ r : Fin d, if y = Function.update x r (!x r) then 1 else 0 :=
  rfl

/-- At dimension $d = 0$, `lazyCubeBoolMatrix 0` is the identity matrix. -/
@[simp, grind =] lemma lazyCubeBoolMatrix_zero : lazyCubeBoolMatrix 0 = 1 := rfl

/-- Entry formula for `lazyCubeBoolMatrix d` when $d \ge 1$. -/
lemma lazyCubeBoolMatrix_apply_of_one_le {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → Bool) :
    lazyCubeBoolMatrix d x y =
      (1 / 2 : ℝ) * (if x = y then 1 else 0) +
        (1 / (2 * (d : ℝ))) * ∑ r : Fin d, if y = Function.update x r (!x r) then 1 else 0 := by
  have hd0 : d ≠ 0 := by omega
  simp [lazyCubeBoolMatrix_def, hd0]

/-- Transition matrix of the $\frac{1}{2}$-lazy random walk on the $d$-dimensional hypercube,
indexed on `Fin (2 ^ d)` via `BooleanFunction.boolCubeEquivFin d`. -/
noncomputable def lazyHypercubeMatrix (d : ℕ) : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℝ :=
  (lazyCubeBoolMatrix d).reindex
    (BooleanFunction.boolCubeEquivFin d) (BooleanFunction.boolCubeEquivFin d)
lemma lazyHypercubeMatrix_def (d : ℕ) :
    lazyHypercubeMatrix d =
      (lazyCubeBoolMatrix d).reindex
        (BooleanFunction.boolCubeEquivFin d) (BooleanFunction.boolCubeEquivFin d) := rfl

/-- Entries of `lazyHypercubeMatrix d` unfold via `(BooleanFunction.boolCubeEquivFin d).symm`. -/
@[simp, grind =] lemma lazyHypercubeMatrix_apply (d : ℕ) (i j : Fin (2 ^ d)) :
    lazyHypercubeMatrix d i j =
      lazyCubeBoolMatrix d
        ((BooleanFunction.boolCubeEquivFin d).symm i)
        ((BooleanFunction.boolCubeEquivFin d).symm j) := rfl

/-! ### 2. Symmetry, Doubly Stochasticity, and Irreducibility -/

private lemma eq_update_not_iff {d : ℕ} (x y : Fin d → Bool) (r : Fin d) :
    y = Function.update x r (!x r) ↔ x = Function.update y r (!y r) := by
  constructor <;> rintro rfl <;> ext q
  · by_cases hq : q = r; · { subst hq; simp }; · simp [hq]
  · by_cases hq : q = r; · { subst hq; simp }; · simp [hq]

private lemma update_not_ne_self {d : ℕ} (x : Fin d → Bool) (r : Fin d) :
    Function.update x r (!x r) ≠ x := by
  intro h; have hr := congrFun h r; rw [Function.update_self] at hr
  cases x r <;> simp at hr

private lemma injective_update_not {d : ℕ} (x : Fin d → Bool) :
    Function.Injective fun r : Fin d ↦ Function.update x r (!x r) := by
  intro r₁ r₂ h; by_contra hne
  have hr₁ : Function.update x r₁ (!x r₁) r₁ = Function.update x r₂ (!x r₂) r₁ := congrFun h r₁
  rw [Function.update_self, Function.update_of_ne hne] at hr₁
  cases x r₁ <;> simp at hr₁

/-- `lazyCubeBoolMatrix d` is symmetric for every $d$. -/
theorem isSymm_lazyCubeBoolMatrix (d : ℕ) : (lazyCubeBoolMatrix d).IsSymm := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Matrix.isSymm_one
  · refine Matrix.IsSymm.ext fun x y ↦ ?_
    rw [lazyCubeBoolMatrix_apply_of_one_le hd, lazyCubeBoolMatrix_apply_of_one_le hd]
    congr 1
    · simp only [eq_comm]
    · congr 1; exact sum_congr rfl fun r _ ↦ by simp only [eq_update_not_iff x y r]

/-- `lazyCubeBoolMatrix d` is doubly stochastic for every $d$. -/
theorem lazyCubeBoolMatrix_mem_doublyStochastic (d : ℕ) :
    lazyCubeBoolMatrix d ∈ doublyStochastic ℝ (Fin d → Bool) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [lazyCubeBoolMatrix_zero]; exact Submonoid.one_mem _
  · have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnonneg : ∀ x y : Fin d → Bool, 0 ≤ lazyCubeBoolMatrix d x y := fun x y ↦ by
      rw [lazyCubeBoolMatrix_apply_of_one_le hd]
      exact add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
        (mul_nonneg (by positivity) (sum_nonneg fun r _ ↦ by split_ifs <;> norm_num))
    have hrow : ∀ x : Fin d → Bool, ∑ y : Fin d → Bool, lazyCubeBoolMatrix d x y = 1 := fun x ↦ by
      simp_rw [lazyCubeBoolMatrix_apply_of_one_le hd, sum_add_distrib, ← mul_sum]
      rw [Finset.sum_comm]
      have h1 : (∑ y : Fin d → Bool, if x = y then (1 : ℝ) else 0) = 1 := by simp
      have h2 : (∑ r : Fin d, ∑ y : Fin d → Bool,
          if y = Function.update x r (!x r) then (1 : ℝ) else 0) = (d : ℝ) := by simp
      rw [h1, h2]; field_simp [hdR]; ring
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨hnonneg, hrow, fun y ↦ ?_⟩
    simpa only [(isSymm_lazyCubeBoolMatrix d).apply _ y] using hrow y

private lemma lazyCubeBoolMatrix_diag_pos (d : ℕ) (x : Fin d → Bool) :
    0 < lazyCubeBoolMatrix d x x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [lazyCubeBoolMatrix_apply_of_one_le hd]
    have hsum : 0 ≤ (1 / (2 * (d : ℝ))) *
        ∑ r : Fin d, if x = Function.update x r (!x r) then (1 : ℝ) else 0 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    have hdiag : (1 / 2 : ℝ) * (if x = x then 1 else 0) = 1 / 2 := by simp
    linarith

private lemma lazyCubeBoolMatrix_step_pos {d : ℕ} (hd : 1 ≤ d) (x : Fin d → Bool) (r : Fin d) :
    0 < lazyCubeBoolMatrix d x (Function.update x r (!x r)) := by
  rw [lazyCubeBoolMatrix_apply_of_one_le hd]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (if x = Function.update x r (!x r) then 1 else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have hsum : (1 : ℝ) ≤ ∑ q : Fin d,
      if Function.update x r (!x r) = Function.update x q (!x q) then (1 : ℝ) else 0 := by
    simpa using single_le_sum
      (f := fun q : Fin d ↦
        if Function.update x r (!x r) = Function.update x q (!x q) then (1 : ℝ) else 0)
      (fun q _ ↦ by split_ifs <;> norm_num) (mem_univ r)
  have hd_pos : 0 < 1 / (2 * (d : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hsum hd_pos.le]

/-- `lazyCubeBoolMatrix d` is irreducible for every $d$ (strongly connected via coordinate bit
flips together with positive self-loop weights). -/
theorem isIrreducible_lazyCubeBoolMatrix (d : ℕ) : (lazyCubeBoolMatrix d).IsIrreducible := by
  refine ⟨fun _ _ ↦ nonneg_of_mem_doublyStochastic (lazyCubeBoolMatrix_mem_doublyStochastic d),
    ?_⟩
  let : Quiver (Fin d → Bool) := (lazyCubeBoolMatrix d).toQuiver
  have hreach : ∀ (m : ℕ) (x y : Fin d → Bool),
      (univ.filter fun r : Fin d ↦ x r ≠ y r).card = m → Nonempty (Quiver.Path x y) := by
    intro m; induction m with
    | zero =>
      intro x y hm
      have hxy : x = y := by
        ext r; by_contra hne
        have hmem : r ∈ univ.filter (fun q : Fin d ↦ x q ≠ y q) := mem_filter.mpr ⟨mem_univ r, hne⟩
        exact absurd (Finset.card_eq_zero.mp hm ▸ hmem) (notMem_empty r)
      subst hxy; exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro x y hm
      have hpos : 0 < (univ.filter fun q : Fin d ↦ x q ≠ y q).card := by omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
      have hxr : x r ≠ y r := (mem_filter.mp hr).2
      have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Fin.elim0 r)
      set x' : Fin d → Bool := Function.update x r (!x r)
      have hx'r : x' r = y r := by
        simp only [x', Function.update_self]; cases hx : x r <;> cases hy : y r <;> simp_all
      have hfilter : (univ.filter fun q : Fin d ↦ x' q ≠ y q) =
          (univ.filter fun q : Fin d ↦ x q ≠ y q).erase r := by
        ext q; simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hqr : q = r; · { subst hqr; simp [hx'r] }; · simp [x', hqr]
      have hcard' : (univ.filter fun q : Fin d ↦ x' q ≠ y q).card = k := by
        rw [hfilter, card_erase_of_mem hr, hm]; rfl
      obtain ⟨p⟩ := ih x' y hcard'
      exact ⟨(Quiver.Hom.toPath (PLift.up (lazyCubeBoolMatrix_step_pos hd x r))).comp p⟩
  intro x y
  obtain ⟨p⟩ := hreach _ x y rfl
  refine ⟨(Quiver.Path.nil.cons (PLift.up (lazyCubeBoolMatrix_diag_pos d x))).comp p, ?_⟩
  simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil]; omega

/-- `lazyHypercubeMatrix d` is symmetric for every $d$. -/
theorem isSymm_lazyHypercubeMatrix (d : ℕ) : (lazyHypercubeMatrix d).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ (isSymm_lazyCubeBoolMatrix d).apply _ _

/-- `lazyHypercubeMatrix d` is doubly stochastic for every $d$. -/
theorem lazyHypercubeMatrix_mem_doublyStochastic (d : ℕ) :
    lazyHypercubeMatrix d ∈ doublyStochastic ℝ (Fin (2 ^ d)) := by
  have hB := lazyCubeBoolMatrix_mem_doublyStochastic d
  rw [mem_doublyStochastic_iff_sum] at hB ⊢
  rcases hB with ⟨hnonneg, hrow, hcol⟩
  refine ⟨fun i j ↦ hnonneg _ _, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [lazyHypercubeMatrix_apply] using
      (Equiv.sum_comp (BooleanFunction.boolCubeEquivFin d).symm
        (fun y ↦ lazyCubeBoolMatrix d ((BooleanFunction.boolCubeEquivFin d).symm i) y)).trans
        (hrow _)
  · simpa [lazyHypercubeMatrix_apply] using
      (Equiv.sum_comp (BooleanFunction.boolCubeEquivFin d).symm
        (fun x ↦ lazyCubeBoolMatrix d x ((BooleanFunction.boolCubeEquivFin d).symm j))).trans
        (hcol _)

/-- `lazyHypercubeMatrix d` is irreducible for every $d$. -/
theorem isIrreducible_lazyHypercubeMatrix (d : ℕ) : (lazyHypercubeMatrix d).IsIrreducible :=
  IsIrreducible.reindex (BooleanFunction.boolCubeEquivFin d) (isIrreducible_lazyCubeBoolMatrix d)

/-! ### 3. Genuine Sparsity and Asymptotically Vanishing Edge Density -/

private lemma lazyCubeBoolMatrix_ne_zero_iff {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → Bool) :
    lazyCubeBoolMatrix d x y ≠ 0 ↔ y = x ∨ ∃ r : Fin d, y = Function.update x r (!x r) := by
  constructor
  · intro hne; by_contra! hall; rcases hall with ⟨hyx, hstep⟩; apply hne
    rw [lazyCubeBoolMatrix_apply_of_one_le hd]
    have h1 : (if x = y then (1 : ℝ) else 0) = 0 := by simp [hyx.symm]
    have h2 : (∑ r : Fin d, if y = Function.update x r (!x r) then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun r _ ↦ by simp [hstep r]
    simp [h1, h2]
  · rintro (rfl | ⟨r, rfl⟩)
    · exact (lazyCubeBoolMatrix_diag_pos d y).ne'
    · exact (lazyCubeBoolMatrix_step_pos hd x r).ne'

/-- Each row of `lazyCubeBoolMatrix d` has exactly $d + 1$ nonzero entries (the self-loop and the
$d$ single-bit flips). -/
theorem card_row_support_lazyCubeBoolMatrix_eq (d : ℕ) (x : Fin d → Bool) :
    (univ.filter fun y : Fin d → Bool ↦ lazyCubeBoolMatrix d x y ≠ 0).card = d + 1 := by
  revert x; rcases Nat.eq_zero_or_pos d with rfl | hd <;> intro x
  · have hsub : ∀ y : Fin 0 → Bool, y = x := fun y ↦ Subsingleton.elim y x
    have hfilter : (univ.filter fun y : Fin 0 → Bool ↦ lazyCubeBoolMatrix 0 x y ≠ 0) = univ := by
      ext y; simp [hsub y]
    rw [hfilter, card_univ]; simp
  · classical
    have hset : (univ.filter fun y : Fin d → Bool ↦ lazyCubeBoolMatrix d x y ≠ 0) =
        insert x (univ.image fun r : Fin d ↦ Function.update x r (!x r)) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, lazyCubeBoolMatrix_ne_zero_iff hd, mem_insert,
        mem_image]
      exact or_congr_right ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩
    have hx_not_mem : x ∉ univ.image (fun r : Fin d ↦ Function.update x r (!x r)) := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      exact fun r ↦ update_not_ne_self x r
    rw [hset, card_insert_of_notMem hx_not_mem,
      card_image_of_injective _ (injective_update_not x), card_univ, Fintype.card_fin]

/-- Each row of `lazyHypercubeMatrix d` has exactly $d + 1$ nonzero entries. -/
theorem card_row_support_lazyHypercubeMatrix_eq (d : ℕ) (i : Fin (2 ^ d)) :
    (univ.filter fun j : Fin (2 ^ d) ↦ lazyHypercubeMatrix d i j ≠ 0).card = d + 1 := by
  have hbij : (univ.filter fun j : Fin (2 ^ d) ↦ lazyHypercubeMatrix d i j ≠ 0).card =
      (univ.filter fun y : Fin d → Bool ↦
        lazyCubeBoolMatrix d ((BooleanFunction.boolCubeEquivFin d).symm i) y ≠ 0).card := by
    refine Finset.card_bij (fun j _ ↦ (BooleanFunction.boolCubeEquivFin d).symm j)
      (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ (BooleanFunction.boolCubeEquivFin d).symm.injective h)
      (fun y hy ↦ ⟨BooleanFunction.boolCubeEquivFin d y,
        mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hy).2⟩,
        (BooleanFunction.boolCubeEquivFin d).symm_apply_apply y⟩)
  rw [hbij, card_row_support_lazyCubeBoolMatrix_eq]

/-- Row-support sparsity bound for `lazyHypercubeMatrix d`: every row has at most $d + 1$ nonzero
entries out of $2^d$ columns. -/
theorem card_row_support_lazyHypercubeMatrix_le (d : ℕ) (i : Fin (2 ^ d)) :
    (univ.filter fun j : Fin (2 ^ d) ↦ lazyHypercubeMatrix d i j ≠ 0).card ≤ d + 1 :=
  (card_row_support_lazyHypercubeMatrix_eq d i).le

/-- Exponential decay to $0$ of the relative degree $(d + 1) / 2^d$ as $d \to \infty$. -/
theorem tendsto_lazyHypercubeMatrix_degree_density :
    Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := 2) one_lt_two
  have hadd := h1.add h0; rw [add_zero] at hadd
  exact hadd.congr fun d ↦ by push_cast; ring

/-- For any choice of row indices `i d : Fin (2 ^ d)`, the fraction of nonzero entries in row
`i d` of `lazyHypercubeMatrix d` tends to $0$ as $d \to \infty$. -/
theorem tendsto_row_support_density_lazyHypercubeMatrix (i : ∀ d : ℕ, Fin (2 ^ d)) :
    Tendsto (fun d : ℕ ↦
      ((univ.filter fun j : Fin (2 ^ d) ↦ lazyHypercubeMatrix d (i d) j ≠ 0).card : ℝ) /
        ((2 ^ d : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [card_row_support_lazyHypercubeMatrix_eq] using
    tendsto_lazyHypercubeMatrix_degree_density

/-! ### 4. Walsh–Hadamard Characters and Exact Spectral Gap -/

/-- Each Walsh–Hadamard character `BooleanFunction.walshChar S` is a real eigenvector of
`lazyCubeBoolMatrix d` with eigenvalue $1 - |S| / d$ when $d \ge 1$. -/
theorem lazyCubeBoolMatrix_mulVec_walshChar {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d)) :
    lazyCubeBoolMatrix d *ᵥ BooleanFunction.walshChar S =
      (1 - (S.card : ℝ) / (d : ℝ)) • BooleanFunction.walshChar S := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    lazyCubeBoolMatrix_apply_of_one_le hd, add_mul, sum_add_distrib]
  have hdiag : (∑ y : Fin d → Bool,
      (1 / 2 : ℝ) * (if x = y then 1 else 0) * BooleanFunction.walshChar S y) =
      (1 / 2 : ℝ) * BooleanFunction.walshChar S x := by
    simp_rw [mul_assoc, ← mul_sum]; simp
  have hstep : (∑ y : Fin d → Bool,
      ((1 / (2 * (d : ℝ))) * ∑ r : Fin d, if y = Function.update x r (!x r) then 1 else 0) *
        BooleanFunction.walshChar S y) =
      (1 / (2 * (d : ℝ))) * (((d : ℝ) - 2 * (S.card : ℝ)) * BooleanFunction.walshChar S x) := by
    simp_rw [mul_assoc, ← mul_sum, sum_mul]; rw [Finset.sum_comm]; congr 1
    have hinner : (∑ r : Fin d, ∑ y : Fin d → Bool,
        (if y = Function.update x r (!x r) then (1 : ℝ) else 0) * BooleanFunction.walshChar S y) =
        ∑ r : Fin d, BooleanFunction.walshChar S (BooleanFunction.flipCoord r x) :=
      sum_congr rfl fun r _ ↦ by simp [BooleanFunction.flipCoord_def]
    rw [hinner]; simp_rw [BooleanFunction.walshChar_flipCoord]
    have hsign : ∀ r : Fin d,
        (if r ∈ S then -BooleanFunction.walshChar S x else BooleanFunction.walshChar S x) =
          (1 - if r ∈ S then (2 : ℝ) else 0) * BooleanFunction.walshChar S x := fun r ↦ by
      split_ifs <;> ring
    simp_rw [hsign, ← sum_mul, sum_sub_distrib]; congr 1
    have hcardS : (∑ r : Fin d, if r ∈ S then (2 : ℝ) else 0) = 2 * (S.card : ℝ) := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hcardS]
  rw [hdiag, hstep]; field_simp [hdR]; ring

private lemma exists_sum_walshChar_mul_ne_zero {d : ℕ} {z : (Fin d → Bool) → ℂ} (hz : z ≠ 0) :
    ∃ S : Finset (Fin d),
      (∑ x : Fin d → Bool, (BooleanFunction.walshChar S x : ℂ) * z x) ≠ 0 := by
  by_contra! hall
  apply hz; ext x
  have hre := BooleanFunction.fourier_inversion (fun y : Fin d → Bool ↦ (z y).re) x
  have him := BooleanFunction.fourier_inversion (fun y : Fin d → Bool ↦ (z y).im) x
  have hcoeff_re : ∀ S : Finset (Fin d),
      BooleanFunction.fourierCoeff (fun y : Fin d → Bool ↦ (z y).re) S = 0 := fun S ↦ by
    have h0 := congrArg Complex.re (hall S)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h0
    simp only [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def]
    simp_rw [mul_comm _ (BooleanFunction.walshChar S _)]
    have huniv : (@Finset.univ (Fin d → Bool) BooleanFunction.instFintypeBoolCube) =
        (@Finset.univ (Fin d → Bool) Pi.instFintype) := by
      ext y; simp [@Finset.mem_univ _ Pi.instFintype]
    rw [huniv, h0, zero_div]
  have hcoeff_im : ∀ S : Finset (Fin d),
      BooleanFunction.fourierCoeff (fun y : Fin d → Bool ↦ (z y).im) S = 0 := fun S ↦ by
    have h0 := congrArg Complex.im (hall S)
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at h0
    simp only [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def]
    simp_rw [mul_comm _ (BooleanFunction.walshChar S _)]
    have huniv : (@Finset.univ (Fin d → Bool) BooleanFunction.instFintypeBoolCube) =
        (@Finset.univ (Fin d → Bool) Pi.instFintype) := by
      ext y; simp [@Finset.mem_univ _ Pi.instFintype]
    rw [huniv, h0, zero_div]
  apply Complex.ext
  · simpa [hcoeff_re] using hre
  · simpa [hcoeff_im] using him

/-- Complete characterization of the complex spectrum of `lazyCubeBoolMatrix d` for $d \ge 1$: its
eigenvalues are precisely $1 - |S| / d$ as $S$ ranges over subsets of `Fin d`. -/
theorem mem_spectrum_lazyCubeBoolMatrix_iff {d : ℕ} (hd : 1 ≤ d) (μ : ℂ) :
    μ ∈ spectrum ℂ ((lazyCubeBoolMatrix d).map Complex.ofReal) ↔
      ∃ S : Finset (Fin d), μ = ((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
  set M : Matrix (Fin d → Bool) (Fin d → Bool) ℂ := (lazyCubeBoolMatrix d).map Complex.ofReal
  have hMeig : ∀ S : Finset (Fin d),
      M *ᵥ (fun x ↦ (BooleanFunction.walshChar S x : ℂ)) =
        ((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ) •
          (fun x ↦ (BooleanFunction.walshChar S x : ℂ)) := fun S ↦ by
    ext x
    have hR := congrFun (lazyCubeBoolMatrix_mulVec_walshChar hd S) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hR ⊢
    calc (∑ y : Fin d → Bool, M x y * (BooleanFunction.walshChar S y : ℂ))
        = (((∑ y : Fin d → Bool,
              lazyCubeBoolMatrix d x y * BooleanFunction.walshChar S y : ℝ) : ℂ)) := by
            push_cast [M]; rfl
      _ = ((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ) * (BooleanFunction.walshChar S x : ℂ) := by
            rw [hR]; push_cast; rfl
  constructor
  · intro hμ
    obtain ⟨z, hz_ne, hz_eq⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    obtain ⟨S, hS⟩ := exists_sum_walshChar_mul_ne_zero hz_ne
    refine ⟨S, ?_⟩
    let w : (Fin d → Bool) → ℂ := fun x ↦ (BooleanFunction.walshChar S x : ℂ)
    set c : ℂ := ∑ x : Fin d → Bool, w x * z x
    have h1 : (∑ x : Fin d → Bool, w x * (M *ᵥ z) x) = μ * c := by
      rw [hz_eq]; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, c]
      exact sum_congr rfl fun x _ ↦ by ring
    have h2 : (∑ x : Fin d → Bool, w x * (M *ᵥ z) x) =
        ((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ) * c := by
      calc (∑ x : Fin d → Bool, w x * (M *ᵥ z) x)
          = ∑ y : Fin d → Bool, (M *ᵥ w) y * z y := by
              simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]; rw [Finset.sum_comm]
              refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
              have hsymm : M x y = M y x := by simp [M, (isSymm_lazyCubeBoolMatrix d).apply x y]
              rw [hsymm]; ring
        _ = ((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ) * c := by
              rw [hMeig S]; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, c]; rfl
    exact mul_right_cancel₀ hS (h1.symm.trans h2)
  · rintro ⟨S, rfl⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun x ↦ (BooleanFunction.walshChar S x : ℂ), fun hzero ↦ ?_, hMeig S⟩
    have h0 := congrFun hzero (fun _ ↦ false)
    simp [BooleanFunction.walshChar_def, CommunicationComplexity.boolSign_false] at h0

/-- Complete characterization of the complex spectrum of `lazyHypercubeMatrix d` for $d \ge 1$. -/
theorem mem_spectrum_lazyHypercubeMatrix_iff {d : ℕ} (hd : 1 ≤ d) (μ : ℂ) :
    μ ∈ spectrum ℂ ((lazyHypercubeMatrix d).map Complex.ofReal) ↔
      ∃ S : Finset (Fin d), μ = ((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
  rw [lazyHypercubeMatrix_def, spectrum_reindex_complex, mem_spectrum_lazyCubeBoolMatrix_iff hd]

/-- For $d \ge 1$, the exact absolute spectral gap of `lazyCubeBoolMatrix d` is $1 / d$. -/
theorem spectralGap_lazyCubeBoolMatrix {d : ℕ} (hd : 1 ≤ d) :
    spectralGap (lazyCubeBoolMatrix d) = 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine le_antisymm ?_ ?_
  · let r₀ : Fin d := ⟨0, by omega⟩
    let μ₀ : ℂ := ((1 - 1 / (d : ℝ) : ℝ) : ℂ)
    have hμ₀ : μ₀ ∈ spectrum ℂ ((lazyCubeBoolMatrix d).map Complex.ofReal) :=
      (mem_spectrum_lazyCubeBoolMatrix_iff hd μ₀).mpr ⟨{r₀}, by simp [μ₀]⟩
    have hne₀ : μ₀ ≠ 1 := fun h ↦ by
      have hC : ((1 - 1 / (d : ℝ) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa [μ₀] using h
      have hR : 1 - 1 / (d : ℝ) = 1 := Complex.ofReal_injective hC
      exact (one_div_pos.mpr hd_pos).ne' (by linarith)
    have hnorm₀ : ‖μ₀‖ = 1 - 1 / (d : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      linarith [div_le_one_of_le₀ hd_ge_one hd_pos.le]
    linarith [one_sub_norm_ge_spectralGap_of_mem_spectrum hμ₀ hne₀]
  · refine le_spectralGap_of_isIrreducible
      (lazyCubeBoolMatrix_mem_doublyStochastic d)
      (isIrreducible_lazyCubeBoolMatrix d)
      (div_le_one_of_le₀ hd_ge_one hd_pos.le) fun μ hμ hne ↦ ?_
    obtain ⟨S, rfl⟩ := (mem_spectrum_lazyCubeBoolMatrix_iff hd μ).mp hμ
    have hScard_pos : 1 ≤ S.card := by
      by_contra! h0; have hS0 : S.card = 0 := by omega
      exact hne (by simp [hS0])
    have hScard_le : S.card ≤ d := by simpa using S.card_le_univ
    have hScard_ge_one : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard_pos
    have hScard_le_d : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hScard_le
    have hdiv_le_one : (S.card : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hScard_le_d hd_pos.le
    have hdiv_ge : 1 / (d : ℝ) ≤ (S.card : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right hScard_ge_one hd_pos.le
    have hnorm : ‖((1 - (S.card : ℝ) / (d : ℝ) : ℝ) : ℂ)‖ = 1 - (S.card : ℝ) / (d : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

/-- For $d \ge 1$, the exact absolute spectral gap of `lazyHypercubeMatrix d` is $1 / d$. -/
@[simp, grind =] theorem spectralGap_lazyHypercubeMatrix {d : ℕ} (hd : 1 ≤ d) :
    spectralGap (lazyHypercubeMatrix d) = 1 / (d : ℝ) := by
  rw [lazyHypercubeMatrix_def, spectralGap_reindex, spectralGap_lazyCubeBoolMatrix hd]

/-! ### 5. Allowable Expander Class Membership -/

/-- At $c = \log 2$, $\alpha = 1$, and $k = 2^d$ ($d \ge 1$), the spectral gap threshold
$\Delta_{2^d}(\log 2, 1) = (\log 2)(\log(2^d))^{-1}$ equals $1 / d$. -/
theorem deltaGap_log_two_one_two_pow {d : ℕ} (hd : 1 ≤ d) :
    deltaGap (Real.log 2) 1 (2 ^ d) = 1 / (d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [deltaGap_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.rpow_neg_one]
  field_simp [hdR, hlog2]

/-- For every $d \ge 1$, the sparse $(d + 1)$-regular $\frac{1}{2}$-lazy hypercube matrix
`lazyHypercubeMatrix d` belongs to the allowable expander class
`classA (Real.log 2) 1 (2 ^ d)`. -/
theorem lazyHypercubeMatrix_mem_classA {d : ℕ} (hd : 1 ≤ d) :
    lazyHypercubeMatrix d ∈ classA (Real.log 2) 1 (2 ^ d) :=
  ⟨lazyHypercubeMatrix_mem_doublyStochastic d, isSymm_lazyHypercubeMatrix d,
    by rw [deltaGap_log_two_one_two_pow hd, spectralGap_lazyHypercubeMatrix hd]⟩

/-- More generally, for any $c \le \log 2$ and $d \ge 1$, `lazyHypercubeMatrix d` belongs to
`classA c 1 (2 ^ d)`. -/
theorem lazyHypercubeMatrix_mem_classA_of_le {c : ℝ} {d : ℕ} (hc : c ≤ Real.log 2) (hd : 1 ≤ d) :
    lazyHypercubeMatrix d ∈ classA c 1 (2 ^ d) := by
  refine ⟨lazyHypercubeMatrix_mem_doublyStochastic d, isSymm_lazyHypercubeMatrix d, ?_⟩
  have hpos : 0 ≤ (Real.log ((2 ^ d : ℕ) : ℝ)) ^ (-(1 : ℝ)) := by
    have h2d : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos hd)
    have hgt : 1 < 2 ^ d := by omega
    exact (Real.rpow_pos_of_pos (Real.log_pos (Nat.one_lt_cast.mpr hgt)) _).le
  exact (mul_le_mul_of_nonneg_right hc hpos).trans_eq
    ((deltaGap_log_two_one_two_pow hd).trans (spectralGap_lazyHypercubeMatrix hd).symm)

end Papers.arxiv_2307_09949
