module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg N. German, "An analogue of Mahler's transference theorem for multiplicative Diophantine
approximation", arXiv:2301.01646 (2023-01-04), https://arxiv.org/abs/2301.01646. Original paper
copyright (c) 2023 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2301_01646.DysonTransference

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Multiplicative Analogue of Mahler's Transference Theorem

This module formalizes Section 3 of Oleg N. German's *An analogue of Mahler's transference theorem
for multiplicative Diophantine approximation* (`arXiv:2301.01646v1`), establishing the
multiplicative analogue of Mahler's transference theorem for coordinate parallelepipeds
$\mathcal{P}(\lambda, \mu)$ and the Diophantine lattices $\Lambda(\Theta)$ and
$\Lambda^\ast(\Theta)$.

## Main declarations

* `multBox`, `multBox_def`, `mem_multBox`, `smul_multBox`, `multBox_mono`: the coordinate
  parallelepiped $\mathcal{P}(\lambda, \mu)$ in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`.
* `pseudocompoundLeft`, `pseudocompoundRight`, `pseudocompoundLeft_pos`,
  `pseudocompoundRight_pos`, `pseudocompound_multBox`: the pseudocompound weights
  $\lambda^\ast, \mu^\ast$ and the identity $\mathcal{P}(\lambda, \mu)^\ast =
  \mathcal{P}(\lambda^\ast, \mu^\ast)$.
* `lambdaHat`, `lambdaHat_of_one_le`, `one_le_lambdaHat`, `vecPi_lambdaHat`,
  `vecPiPrime_lambdaHat`: the redistributed tuple $\hat{\lambda}$ preserving $\Pi(\hat{\lambda}) =
  \Pi(\lambda)$ with $\hat{\lambda}_j \ge 1$.
* `mult_mahler_transference`, `mult_mahler_transference_of_one_le`,
  `mult_mahler_transference_of_one_le_prod`,
  `mult_mahler_transference_of_pseudocompoundLeft_lt_one`: the repaired
  multiplicative Mahler transference theorem with constant $c_1 = (\sqrt{n + 1})^{1/n}$ (requiring
  the dual point $w$ to satisfy `(∃ i, w (Sum.inr i) ≠ 0) ∨ (∃ j, w (Sum.inl j) ≠ 0 ∧ 1 ≤ lam j)`),
  together with its volume-$\ge 1$ Minkowski corollary and its unrestricted `w ≠ 0` corollaries when
  `∀ j, 1 ≤ lam j` or `∀ j, lam* j < 1`.
* `mult_mahler_unconditional_counterexample`, `mult_mahler_transference_witness`,
  `mult_mahler_transference_volume_witness`: counterexample to the unprojected dual-point claim on
  $m = 2, n = 2$, positive non-vacuity witness in the strict redistribution regime
  ($\hat{\lambda} \neq \lambda$), and $3 \times 1$ witness in the $w(\mathrm{inl}\,j) \neq 0 \land
  1 \le \lambda_j$ regime.

## Source correspondence

Corresponds to Section 3 of `arXiv:2301.01646v1` (`main.tex` lines 367–531):
Eq. (12) (`multBox`), Eq. (13) (`pseudocompoundLeft`, `pseudocompoundRight`,
`pseudocompound_multBox`), Eq. (14) (`lambdaHat`), Eqs. (18)–(20) (`main.tex` lines 456–514;
truncation, projection, zero-extension, constant monotonicity), and Theorem 2 (Eqs. (15)–(17),
`main.tex` lines 401–420: `mult_mahler_transference`, `mult_mahler_transference_of_one_le`,
`mult_mahler_transference_of_one_le_prod`,
`mult_mahler_transference_of_pseudocompoundLeft_lt_one`).

## Formalization Notes

* Typographic slip (`main.tex` line 393): $\lambda_{j_1} \cdots \lambda_{j_k}$ has subscript $j_k$
  instead of $j_p$ (confirmed by $\varkappa = (\lambda_1 \cdots \lambda_p)^{-1/(m-p)}$ on line 455
  and $\Pi(\hat{\lambda}) = \Pi(\lambda)$ on line 411).
* Unprojected dual-point gap (`main.tex` lines 416, 500–502): when $\min_j \lambda_j < 1$, a nonzero
  $w \in \mathcal{P}(\lambda^\ast, \mu^\ast) \cap \Lambda^\ast(\Theta)$ supported on coordinates
  with $\lambda_j < 1$ can project to $0$ in $\Lambda^\ast_\downarrow$, invalidating the unprojected
  claim (`mult_mahler_unconditional_counterexample`). Requiring either a nonzero `Fin n` block or
  some nonzero `Fin m` coordinate with $1 \le \lambda_j$ (which forces $1 \le \Pi_j \lambda_j
  \Pi_i \mu_i$ and yields a nonzero point in $1 \cdot \mathcal{P}(\hat{\lambda}, \mu) \cap
  \Lambda(\Theta)$ via Minkowski's convex body theorem) repairs Theorem 2. See
  `README.md#formalization-notes`.
-/

open Set
open scoped BigOperators Pointwise Matrix

public section

namespace Papers.arxiv_2301_01646

/-! ### 1. Coordinate Parallelepipeds and Pseudocompound Weights -/

/-- The coordinate parallelepiped
$\mathcal{P}(\lambda, \mu) = \{z \in \mathbb{R}^{m+n} \mid |z_j| \le \lambda_j,\ |z_{m+i}| \le
\mu_i\}$. -/
noncomputable def multBox {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  EuclideanSpace.coordBox (Sum.elim lam mu)

/-- Definitional unfolding of `multBox`. -/
theorem multBox_def {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    multBox lam mu = EuclideanSpace.coordBox (Sum.elim lam mu) :=
  (rfl)

/-- Membership criterion for `multBox lam mu`. -/
@[simp, grind =]
theorem mem_multBox {m n : ℕ} {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    z ∈ multBox lam mu ↔
      (∀ j : Fin m, |z (Sum.inl j)| ≤ lam j) ∧ (∀ i : Fin n, |z (Sum.inr i)| ≤ mu i) := by
  rw [multBox_def, EuclideanSpace.mem_coordBox, Sum.forall]; simp

/-- Positive scalar dilation of `multBox lam mu`. -/
theorem smul_multBox {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    c • multBox lam mu = multBox (fun j ↦ c * lam j) (fun i ↦ c * mu i) := by
  rw [multBox_def, multBox_def, EuclideanSpace.smul_coordBox _ hc]
  congr 1; ext (j | i) <;> simp

/-- Coordinatewise monotonicity of `multBox`. -/
theorem multBox_mono {m n : ℕ} {lam₁ lam₂ : Fin m → ℝ} {mu₁ mu₂ : Fin n → ℝ}
    (hlam : ∀ j, lam₁ j ≤ lam₂ j) (hmu : ∀ i, mu₁ i ≤ mu₂ i) :
    multBox lam₁ mu₁ ⊆ multBox lam₂ mu₂ := fun _ hz ↦ by
  rw [mem_multBox] at hz ⊢
  exact ⟨fun j ↦ (hz.1 j).trans (hlam j), fun i ↦ (hz.2 i).trans (hmu i)⟩

/-- The left block $\lambda^\ast_j = \lambda_j^{-1} \prod_k \lambda_k \prod_k \mu_k$ of the
pseudocompound weights. -/
noncomputable def pseudocompoundLeft {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    Fin m → ℝ :=
  fun j ↦ (lam j)⁻¹ * (∏ k : Fin m, lam k) * (∏ k : Fin n, mu k)

/-- The right block $\mu^\ast_i = \mu_i^{-1} \prod_k \lambda_k \prod_k \mu_k$ of the
pseudocompound weights. -/
noncomputable def pseudocompoundRight {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ (mu i)⁻¹ * (∏ k : Fin m, lam k) * (∏ k : Fin n, mu k)

/-- Definitional unfolding of `pseudocompoundLeft`. -/
theorem pseudocompoundLeft_def {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    pseudocompoundLeft lam mu =
      fun j ↦ (lam j)⁻¹ * (∏ k : Fin m, lam k) * (∏ k : Fin n, mu k) :=
  (rfl)

/-- Coordinate evaluation of `pseudocompoundLeft`. -/
@[simp, grind =]
theorem pseudocompoundLeft_apply {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) (j : Fin m) :
    pseudocompoundLeft lam mu j = (lam j)⁻¹ * (∏ k : Fin m, lam k) * (∏ k : Fin n, mu k) :=
  (rfl)

/-- Definitional unfolding of `pseudocompoundRight`. -/
theorem pseudocompoundRight_def {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    pseudocompoundRight lam mu =
      fun i ↦ (mu i)⁻¹ * (∏ k : Fin m, lam k) * (∏ k : Fin n, mu k) :=
  (rfl)

/-- Coordinate evaluation of `pseudocompoundRight`. -/
@[simp, grind =]
theorem pseudocompoundRight_apply {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) (i : Fin n) :
    pseudocompoundRight lam mu i = (mu i)⁻¹ * (∏ k : Fin m, lam k) * (∏ k : Fin n, mu k) :=
  (rfl)

/-- Positivity of `pseudocompoundLeft` when `lam` and `mu` are strictly positive. -/
theorem pseudocompoundLeft_pos {m n : ℕ} {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i) (j : Fin m) :
    0 < pseudocompoundLeft lam mu j :=
  mul_pos (mul_pos (inv_pos.2 (hlam j)) (Finset.prod_pos fun k _ ↦ hlam k))
    (Finset.prod_pos fun k _ ↦ hmu k)

/-- Positivity of `pseudocompoundRight` when `lam` and `mu` are strictly positive. -/
theorem pseudocompoundRight_pos {m n : ℕ} {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i) (i : Fin n) :
    0 < pseudocompoundRight lam mu i :=
  mul_pos (mul_pos (inv_pos.2 (hmu i)) (Finset.prod_pos fun k _ ↦ hlam k))
    (Finset.prod_pos fun k _ ↦ hmu k)

/-- The pseudocompound of `Sum.elim lam mu` is the coordinate box
`multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu)`. -/
theorem pseudocompound_multBox {m n : ℕ} (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    EuclideanSpace.pseudocompound (Sum.elim lam mu) =
      multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) := by
  rw [EuclideanSpace.pseudocompound_def, multBox_def]
  congr 1; ext (j | i) <;>
    simp [EuclideanSpace.pseudocompoundWeights_apply, Fintype.prod_sum_type, mul_assoc]

/-! ### 2. The Redistributed Tuple `lambdaHat` -/

private noncomputable def prefixLtOneSet {m : ℕ} (lam : Fin m → ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 m).filter fun r ↦
    (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < r), lam (Tuple.sort lam k)) < 1

/-- The redistributed tuple $\hat{\lambda}$: leaves `lam` unchanged when `∀ j, 1 ≤ lam j`, and
otherwise replaces the maximal prefix of sorted entries with product `< 1` by `1` while scaling
the remaining entries by the `(m - p)`-th root of that prefix product. -/
noncomputable def lambdaHat {m : ℕ} (lam : Fin m → ℝ) : Fin m → ℝ := by
  classical
  exact if ∀ j, 1 ≤ lam j then lam
  else if hS : (prefixLtOneSet lam).Nonempty then
    let σ : Fin m ≃ Fin m := Tuple.sort lam
    let p := (prefixLtOneSet lam).max' hS
    let P := ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), lam (σ k)
    fun j ↦ if (σ.symm j).val < p then 1 else lam j * P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ))
  else lam

/-- When every entry of `lam` is at least `1`, `lambdaHat lam = lam`. -/
theorem lambdaHat_of_one_le {m : ℕ} {lam : Fin m → ℝ} (h : ∀ j, 1 ≤ lam j) :
    lambdaHat lam = lam := by
  classical
  simp [lambdaHat, h]

private lemma prefixLtOneSet_nonempty {m : ℕ} {lam : Fin m → ℝ}
    (hnot : ¬ ∀ j, 1 ≤ lam j) : (prefixLtOneSet lam).Nonempty := by
  classical
  push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot; have hm : 0 < m := Fin.pos j₀
  refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hm⟩, ?_⟩⟩
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.val < 1) = {⟨0, hm⟩} := by
    ext k; simp [Fin.ext_iff]
  rw [hfilt, Finset.prod_singleton]
  have h0 : (⟨0, hm⟩ : Fin m) ≤ (Tuple.sort lam).symm j₀ := Nat.zero_le _
  exact (by simpa using Tuple.monotone_sort lam h0 : lam (Tuple.sort lam ⟨0, hm⟩) ≤ lam j₀).trans_lt
    hj₀

private lemma one_le_prod_of_one_le_vecPi {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam j) (hpi : 1 ≤ vecPi lam) : 1 ≤ ∏ j : Fin m, lam j := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hpow := pow_le_pow_left₀ zero_le_one hpi m
    rw [one_pow, vecPi_pow_natCast (Nat.pos_of_ne_zero hm)] at hpow
    simpa [abs_of_pos (hlam _)] using hpow

private lemma prefix_max_props {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam j) (hpi : 1 ≤ vecPi lam) (hnot : ¬ ∀ j, 1 ≤ lam j) :
    let hS := prefixLtOneSet_nonempty hnot
    let σ : Fin m ≃ Fin m := Tuple.sort lam
    let p := (prefixLtOneSet lam).max' hS
    let P := ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), lam (σ k)
    1 ≤ p ∧ p < m ∧ 0 < P ∧ P < 1 ∧ ∀ i : Fin m, p ≤ i.val → 1 ≤ lam (σ i) * P := by
  classical
  intro hS σ p P
  have hp_mem : p ∈ prefixLtOneSet lam := Finset.max'_mem _ hS
  rw [prefixLtOneSet, Finset.mem_filter, Finset.mem_Icc] at hp_mem
  have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hlam (σ k)
  have hprod_ge : 1 ≤ ∏ k : Fin m, lam (σ k) := by
    rw [Fintype.prod_equiv σ (fun k ↦ lam (σ k)) lam fun _ ↦ rfl]
    exact one_le_prod_of_one_le_vecPi hlam hpi
  have hpm : p < m := lt_of_le_of_ne hp_mem.1.2 fun hpeq ↦ by
    have hall : Finset.univ.filter (fun k : Fin m ↦ k.val < p) = Finset.univ := by
      ext k; simp [hpeq]
    have hPeq : P = ∏ k : Fin m, lam (σ k) := by simp [P, hall]
    linarith [hp_mem.2]
  have hnext : 1 ≤ lam (σ ⟨p, hpm⟩) * P := by
    have hnot_mem : p + 1 ∉ prefixLtOneSet lam := fun hmem ↦ by
      have := Finset.le_max' (prefixLtOneSet lam) (p + 1) hmem; omega
    rw [prefixLtOneSet, Finset.mem_filter, Finset.mem_Icc] at hnot_mem
    have hge : 1 ≤ ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p + 1), lam (σ k) := by
      by_contra hlt; push Not at hlt; exact hnot_mem ⟨⟨by omega, by omega⟩, hlt⟩
    have hsplit : Finset.univ.filter (fun k : Fin m ↦ k.val < p + 1) =
        insert ⟨p, hpm⟩ (Finset.univ.filter (fun k : Fin m ↦ k.val < p)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rwa [hsplit, Finset.prod_insert (by simp)] at hge
  refine ⟨hp_mem.1.1, hpm, hP_pos, hp_mem.2, fun i hi ↦ ?_⟩
  have hle : (⟨p, hpm⟩ : Fin m) ≤ i := hi
  exact hnext.trans (mul_le_mul_of_nonneg_right (Tuple.monotone_sort lam hle) hP_pos.le)

/-- Under `0 < lam` and `1 ≤ vecPi lam`, every entry of `lambdaHat lam` is at least `1`. -/
theorem one_le_lambdaHat {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam j) (hpi : 1 ≤ vecPi lam) (j : Fin m) :
    1 ≤ lambdaHat lam j := by
  classical
  by_cases hall : ∀ k, 1 ≤ lam k
  · rw [lambdaHat_of_one_le hall]; exact hall j
  · have hS := prefixLtOneSet_nonempty hall
    set σ : Fin m ≃ Fin m := Tuple.sort lam
    set p := (prefixLtOneSet lam).max' hS
    set P := ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), lam (σ k)
    obtain ⟨_, hpm, hP_pos, hP_lt, hge⟩ := prefix_max_props hlam hpi hall
    have hval : lambdaHat lam j =
        if (σ.symm j).val < p then 1 else lam j * P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ)) := by
      simp [lambdaHat, hall, hS, σ, p, P]
    rw [hval]; split_ifs with hlt
    · exact le_rfl
    · have h1 : 1 ≤ lam j * P := by simpa [σ] using hge (σ.symm j) (Nat.le_of_not_lt hlt)
      have hmp : (1 : ℝ) ≤ ((m - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - p)
      have hP_le : P ≤ P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ)) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hP_pos hP_lt.le
          (div_le_one_of_le₀ hmp (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_left hP_le (hlam j).le)

private lemma prod_lambdaHat {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam j) (hpi : 1 ≤ vecPi lam) :
    ∏ j : Fin m, lambdaHat lam j = ∏ j : Fin m, lam j := by
  classical
  by_cases hall : ∀ k, 1 ≤ lam k
  · rw [lambdaHat_of_one_le hall]
  · have hS := prefixLtOneSet_nonempty hall
    set σ : Fin m ≃ Fin m := Tuple.sort lam
    set p := (prefixLtOneSet lam).max' hS
    set P := ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), lam (σ k)
    obtain ⟨_, hpm, hP_pos, _, _⟩ := prefix_max_props hlam hpi hall
    have hmp_ne : ((m - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← Fintype.prod_equiv σ (fun k ↦ lambdaHat lam (σ k)) (lambdaHat lam) fun _ ↦ rfl,
      ← Fintype.prod_equiv σ (fun k ↦ lam (σ k)) lam fun _ ↦ rfl,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m ↦ k.val < p)
        (fun k ↦ lambdaHat lam (σ k)),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m ↦ k.val < p)
        (fun k ↦ lam (σ k))]
    have hA_hat : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p),
        lambdaHat lam (σ k) = 1 := Finset.prod_eq_one fun k hk ↦ by
      have hlt : k.val < p := (Finset.mem_filter.1 hk).2
      simp [lambdaHat, hall, hS, σ, p, hlt]
    have hB_card : (Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < p)).card = m - p := by
      simpa using Finset.card_bij (s := Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < p))
        (t := (Finset.univ : Finset (Fin (m - p))))
        (fun k hk ↦ ⟨k.val - p, by have := (Finset.mem_filter.1 hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
          have h1 := (Finset.mem_filter.1 hk₁).2; have h2 := (Finset.mem_filter.1 hk₂).2
          have := congrArg Fin.val heq; simp at this; omega))
        (fun r _ ↦ ⟨⟨p + r.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
          Fin.ext (by simp)⟩)
    have hB_congr : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < p), lambdaHat lam (σ k) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < p),
          (lam (σ k) * P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ))) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hnotlt : ¬ k.val < p := (Finset.mem_filter.1 hk).2
        simp [lambdaHat, hall, hS, σ, p, P, hnotlt]
    rw [hA_hat, one_mul, hB_congr, Finset.prod_mul_distrib, Finset.prod_const, hB_card,
      ← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, one_div_mul_cancel hmp_ne, Real.rpow_one,
      mul_comm]

/-- `lambdaHat` preserves the geometric mean `vecPi`. -/
theorem vecPi_lambdaHat {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam j) (hpi : 1 ≤ vecPi lam) :
    vecPi (lambdaHat lam) = vecPi lam := by
  rw [vecPi_eq_prod_rpow, vecPi_eq_prod_rpow]; congr 1
  simp only [abs_of_pos (zero_lt_one.trans_le (one_le_lambdaHat hlam hpi _)),
    abs_of_pos (hlam _)]
  exact prod_lambdaHat hlam hpi

/-- `lambdaHat` satisfies `vecPiPrime (lambdaHat lam) = vecPi lam`. -/
theorem vecPiPrime_lambdaHat {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam j) (hpi : 1 ≤ vecPi lam) :
    vecPiPrime (lambdaHat lam) = vecPi lam := by
  have hge : ∀ j, 1 ≤ |lambdaHat lam j| := fun j ↦ by
    have hj := one_le_lambdaHat hlam hpi j
    rwa [abs_of_nonneg (zero_le_one.trans hj)]
  rw [vecPiPrime_eq_vecPi_of_one_le hge, vecPi_lambdaHat hlam hpi]

/-! ### 3. Column Permutation Covariance, Truncation, Projection, and Constant Monotonicity -/

private noncomputable def permLeftVec {m n : ℕ} (σ : Fin m ≃ Fin m)
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin n)) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun k ↦ z (Sum.inl (σ k))) (fun i ↦ z (Sum.inr i)))

private lemma permLeftVec_mem_primalLattice {n m : ℕ} (σ : Fin m ≃ Fin m)
    (Θ : Matrix (Fin n) (Fin m) ℝ) {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    permLeftVec σ z ∈ primalLattice (Matrix.of fun i k ↦ Θ i (σ k)) ↔ z ∈ primalLattice Θ := by
  rw [mem_primalLattice_iff, mem_primalLattice_iff]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    refine ⟨x ∘ σ.symm, y, fun j ↦ by simpa [permLeftVec] using hx (σ.symm j), fun i ↦ ?_⟩
    have hi := hy i
    simp only [permLeftVec, PiLp.toLp_apply, Sum.elim_inr, Matrix.of_apply] at hi
    rw [hi]; congr 1
    exact Fintype.sum_equiv σ (fun k ↦ Θ i (σ k) * (x k : ℝ))
      (fun j ↦ Θ i j * (x (σ.symm j) : ℝ)) fun k ↦ by simp
  · rintro ⟨x, y, hx, hy⟩
    refine ⟨x ∘ σ, y, fun k ↦ by simpa [permLeftVec] using hx (σ k), fun i ↦ ?_⟩
    simp only [permLeftVec, PiLp.toLp_apply, Sum.elim_inr, Matrix.of_apply, Function.comp_apply]
    rw [hy i]; congr 1
    exact (Fintype.sum_equiv σ (fun k ↦ Θ i (σ k) * (x (σ k) : ℝ))
      (fun j ↦ Θ i j * (x j : ℝ)) fun _ ↦ rfl).symm

private lemma permLeftVec_mem_dualLattice {n m : ℕ} (σ : Fin m ≃ Fin m)
    (Θ : Matrix (Fin n) (Fin m) ℝ) {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    permLeftVec σ z ∈ dualLattice (Matrix.of fun i k ↦ Θ i (σ k)) ↔ z ∈ dualLattice Θ := by
  rw [mem_dualLattice_iff, mem_dualLattice_iff]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    exact ⟨x ∘ σ.symm, y,
      fun j ↦ by simpa [permLeftVec, Matrix.transpose_apply] using hx (σ.symm j),
      fun i ↦ by simpa [permLeftVec] using hy i⟩
  · rintro ⟨x, y, hx, hy⟩
    exact ⟨x ∘ σ, y,
      fun k ↦ by simpa [permLeftVec, Matrix.transpose_apply] using hx (σ k),
      fun i ↦ by simpa [permLeftVec] using hy i⟩

private lemma permLeftVec_mem_multBox {m n : ℕ} (σ : Fin m ≃ Fin m)
    (lam : Fin m → ℝ) (mu : Fin n → ℝ) {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    permLeftVec σ z ∈ multBox (lam ∘ σ) mu ↔ z ∈ multBox lam mu := by
  rw [mem_multBox, mem_multBox]
  simp only [permLeftVec, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  exact and_congr ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩ Iff.rfl

private lemma pseudocompoundLeft_comp {m n : ℕ} (σ : Fin m ≃ Fin m)
    (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    pseudocompoundLeft (lam ∘ σ) mu = pseudocompoundLeft lam mu ∘ σ := by
  ext k
  have hprod : ∏ j : Fin m, lam (σ j) = ∏ j : Fin m, lam j :=
    Fintype.prod_equiv σ (fun j ↦ lam (σ j)) lam fun _ ↦ rfl
  simp only [pseudocompoundLeft_apply, Function.comp_apply, hprod]

private lemma pseudocompoundRight_comp {m n : ℕ} (σ : Fin m ≃ Fin m)
    (lam : Fin m → ℝ) (mu : Fin n → ℝ) :
    pseudocompoundRight (lam ∘ σ) mu = pseudocompoundRight lam mu := by
  ext i
  have hprod : ∏ j : Fin m, lam (σ j) = ∏ j : Fin m, lam j :=
    Fintype.prod_equiv σ (fun j ↦ lam (σ j)) lam fun _ ↦ rfl
  simp only [pseudocompoundRight_apply, Function.comp_apply, hprod]

private def tailIdx {m p : ℕ} (hp : p ≤ m) (k : Fin (m - p)) : Fin m := ⟨p + k.val, by omega⟩

private def truncMatrix {n m p : ℕ} (hp : p ≤ m) (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (m - p)) ℝ := Matrix.of fun i k ↦ Θ i (tailIdx hp k)

private noncomputable def projTailVec {m n p : ℕ} (hp : p ≤ m)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun k ↦ w (Sum.inl (tailIdx hp k))) (fun i ↦ w (Sum.inr i)))

private noncomputable def zeroExtVec {m n p : ℕ} (hp : p ≤ m)
    (z : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n)) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim
    (fun j ↦ if hj : j.val < p then 0 else z (Sum.inl ⟨j.val - p, by omega⟩))
    (fun i ↦ z (Sum.inr i)))

private lemma projTailVec_mem_dualLattice {n m p : ℕ} (hp : p ≤ m)
    {Θ : Matrix (Fin n) (Fin m) ℝ} {w : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hw : w ∈ dualLattice Θ) : projTailVec hp w ∈ dualLattice (truncMatrix hp Θ) := by
  rw [mem_dualLattice_iff] at hw ⊢; obtain ⟨x, y, hx, hy⟩ := hw
  exact ⟨fun k ↦ x (tailIdx hp k), y,
    fun k ↦ by simpa [projTailVec, truncMatrix, Matrix.transpose_apply] using hx (tailIdx hp k),
    fun i ↦ by simpa [projTailVec] using hy i⟩

private lemma projTailVec_mem_multBox {m n p : ℕ} (hp : p ≤ m)
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hw : w ∈ multBox lam mu) : projTailVec hp w ∈ multBox (fun k ↦ lam (tailIdx hp k)) mu := by
  rw [mem_multBox] at hw ⊢
  exact ⟨fun k ↦ by simpa [projTailVec] using hw.1 (tailIdx hp k),
    fun i ↦ by simpa [projTailVec] using hw.2 i⟩

private lemma zeroExtVec_mem_primalLattice {n m p : ℕ} (hp : p ≤ m)
    {Θ : Matrix (Fin n) (Fin m) ℝ} {z : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n)}
    (hz : z ∈ primalLattice (truncMatrix hp Θ)) : zeroExtVec hp z ∈ primalLattice Θ := by
  rw [mem_primalLattice_iff] at hz ⊢; obtain ⟨x, y, hx, hy⟩ := hz
  let x' : Fin m → ℤ := fun j ↦ if hj : j.val < p then 0 else x ⟨j.val - p, by omega⟩
  refine ⟨x', y, fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [zeroExtVec, PiLp.toLp_apply, Sum.elim_inl, x']
    split_ifs with hj <;> [simp; simpa using hx ⟨j.val - p, by omega⟩]
  · simp only [zeroExtVec, PiLp.toLp_apply, Sum.elim_inr]
    rw [hy i]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val < p)
      (fun j ↦ Θ i j * (x' j : ℝ))]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < p), Θ i j * (x' j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [x', (Finset.mem_filter.1 hj).2]
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ tailIdx hp k)
      (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [tailIdx]⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; simp [tailIdx] at this; omega))
      (fun j hj ↦ by
        have hnotlt : ¬ j.val < p := (Finset.mem_filter.1 hj).2
        exact ⟨⟨j.val - p, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [tailIdx]; omega)⟩)
      (fun k _ ↦ by
        have hnotlt : ¬ (tailIdx hp k).val < p := by simp [tailIdx]
        have hidx : (⟨(tailIdx hp k).val - p, by omega⟩ : Fin (m - p)) = k := by
          ext; simp [tailIdx]
        simp [truncMatrix, x', hnotlt, hidx])

private lemma zeroExtVec_ne_zero {m n p : ℕ} (hp : p ≤ m)
    {z : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n)} (hz : z ≠ 0) :
    zeroExtVec hp z ≠ 0 := fun h0 ↦ hz <| by
  ext (k | i)
  · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ v (Sum.inl (tailIdx hp k))) h0
    have hnotlt : ¬ (tailIdx hp k).val < p := by simp [tailIdx]
    have hidx : (⟨(tailIdx hp k).val - p, by omega⟩ : Fin (m - p)) = k := by ext; simp [tailIdx]
    simpa [zeroExtVec, hnotlt, hidx] using hk
  · simpa [zeroExtVec] using
      congrArg (fun v : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ v (Sum.inr i)) h0

private lemma zeroExtVec_mem_smul_multBox {m n p : ℕ} (hp : p ≤ m)
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} {c : ℝ} (hc : 0 < c) (hlam : ∀ j, 0 ≤ lam j)
    {z : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n)}
    (hz : z ∈ c • multBox (fun k ↦ lam (tailIdx hp k)) mu) :
    zeroExtVec hp z ∈ c • multBox lam mu := by
  rw [smul_multBox _ _ hc, mem_multBox] at hz ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ by simpa [zeroExtVec] using hz.2 i⟩
  simp only [zeroExtVec, PiLp.toLp_apply, Sum.elim_inl]
  split_ifs with hj
  · simpa using mul_nonneg hc.le (hlam j)
  · have hjeq : tailIdx hp ⟨j.val - p, by omega⟩ = j := by ext; simp [tailIdx]; omega
    simpa [hjeq] using hz.1 ⟨j.val - p, by omega⟩

private lemma trunc_box_subset_pseudocompound {m n p : ℕ} (hp : p < m)
    {u : Fin m → ℝ} {mu : Fin n → ℝ} (hu : ∀ j, 0 < u j) (hmu : ∀ i, 0 < mu i)
    (hP_lt : (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), u k) < 1) :
    let P := ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), u k
    let uHatDown : Fin (m - p) → ℝ :=
      fun k ↦ u (tailIdx hp.le k) * P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ))
    multBox (fun k ↦ pseudocompoundLeft u mu (tailIdx hp.le k)) (pseudocompoundRight u mu) ⊆
      EuclideanSpace.pseudocompound (Sum.elim uHatDown mu) := by
  intro P uHatDown; rw [pseudocompound_multBox]
  have hmp_ne : ((m - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hu k
  have hprod_tail : ∏ k : Fin (m - p), u (tailIdx hp.le k) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < p), u k :=
    Finset.prod_bij (fun k _ ↦ tailIdx hp.le k)
      (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [tailIdx]⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; simp [tailIdx] at this; omega))
      (fun j hj ↦ by
        have hnotlt : ¬ j.val < p := (Finset.mem_filter.1 hj).2
        exact ⟨⟨j.val - p, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [tailIdx]; omega)⟩)
      (fun _ _ ↦ rfl)
  have hprod_uHat : ∏ k : Fin (m - p), uHatDown k = ∏ j : Fin m, u j := by
    rw [show ∏ k : Fin (m - p), uHatDown k =
        (∏ k : Fin (m - p), u (tailIdx hp.le k)) *
        (∏ _ : Fin (m - p), P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ))) from Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hP_pos.le, one_div_mul_cancel hmp_ne, Real.rpow_one, hprod_tail, mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m ↦ k.val < p) u
  have hfactor_pos : 0 < P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ)) := Real.rpow_pos_of_pos hP_pos _
  have hinv : 1 ≤ (P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ)))⁻¹ :=
    (one_le_inv₀ hfactor_pos).2 (Real.rpow_le_one hP_pos.le hP_lt.le (by positivity))
  refine multBox_mono (fun k ↦ ?_) (fun i ↦ by
    rw [pseudocompoundRight_apply, pseudocompoundRight_apply, hprod_uHat])
  rw [pseudocompoundLeft_apply, pseudocompoundLeft_apply, hprod_uHat]
  simp only [uHatDown, mul_inv_rev]
  have hbase : 0 < (u (tailIdx hp.le k))⁻¹ * (∏ j : Fin m, u j) * (∏ i : Fin n, mu i) :=
    mul_pos (mul_pos (inv_pos.2 (hu _)) (Finset.prod_pos fun j _ ↦ hu j))
      (Finset.prod_pos fun i _ ↦ hmu i)
  calc
    (u (tailIdx hp.le k))⁻¹ * (∏ j : Fin m, u j) * (∏ i : Fin n, mu i)
        ≤ (P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ)))⁻¹ *
          ((u (tailIdx hp.le k))⁻¹ * (∏ j : Fin m, u j) * (∏ i : Fin n, mu i)) :=
      le_mul_of_one_le_left hbase.le hinv
    _ = (P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ)))⁻¹ * (u (tailIdx hp.le k))⁻¹ *
          (∏ j : Fin m, u j) * (∏ i : Fin n, mu i) := by ring

private lemma mahlerConst_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.sqrt b ^ ((1 : ℝ) / (b - 1)) ≤ Real.sqrt a ^ ((1 : ℝ) / (a - 1)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hslope : Real.log b / (b - 1) ≤ Real.log a / (a - 1) := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · simpa [Real.log_one] using (strictConcaveOn_log_Ioi.secant_strict_mono
        (Set.mem_Ioi.2 (zero_lt_one : (0 : ℝ) < 1)) (Set.mem_Ioi.2 ha0) (Set.mem_Ioi.2 hb0)
        ha.ne' (ha.trans hlt).ne' hlt).le
  have hhalf : Real.log (Real.sqrt b) / (b - 1) ≤ Real.log (Real.sqrt a) / (a - 1) := by
    rw [Real.log_sqrt hb0.le, Real.log_sqrt ha0.le, div_right_comm (Real.log b),
      div_right_comm (Real.log a)]
    linarith
  rw [Real.rpow_def_of_pos (Real.sqrt_pos.2 hb0), Real.rpow_def_of_pos (Real.sqrt_pos.2 ha0),
    Real.exp_le_exp]
  simpa [div_eq_mul_inv] using hhalf

private lemma mahlerConst_card_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Real.sqrt (Fintype.card (Fin k ⊕ Fin n)) ^
      ((1 : ℝ) / ((Fintype.card (Fin k ⊕ Fin n) : ℝ) - 1)) ≤
        Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle : (n : ℝ) + 1 ≤ (Fintype.card (Fin k ⊕ Fin n) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  simpa [add_sub_cancel_right] using mahlerConst_antitone hn1 hle

/-! ### 4. Repaired Multiplicative Mahler Transference Theorem -/

private lemma volume_coordBox {ι : Type*} [Fintype ι] {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) :
    MeasureTheory.volume (EuclideanSpace.coordBox η) =
      ENNReal.ofReal (2 ^ Fintype.card ι * ∏ i, η i) := by
  have himg : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i ↦ Set.Icc (-η i) (η i)) = EuclideanSpace.coordBox η := by
    ext x
    simp [EuclideanSpace.mem_coordBox, abs_le, Pi.le_def, forall_and]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  rw [← himg, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (hη i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Corollary when every weight satisfies `1 ≤ lam j`: since no coordinate truncation occurs,
any nonzero `w ∈ multBox lam* mu* ∩ dualLattice Θ` directly yields a nonzero primal lattice
vector in `c₁ • multBox (lambdaHat lam) mu ∩ primalLattice Θ`. -/
theorem mult_mahler_transference_of_one_le {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i) (hone : ∀ j, 1 ≤ lam j)
    (hw : ∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
      dualLattice Θ, w ≠ 0) :
    ∃ z ∈ (Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))) •
      multBox (lambdaHat lam) mu ∩ primalLattice Θ, z ≠ 0 := by
  obtain ⟨w, ⟨hw_box, hw_lat⟩, hw0⟩ := hw
  set c₁ : ℝ := Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _
  have hcard : 2 ≤ Fintype.card (Fin m ⊕ Fin n) := by simp; omega
  obtain ⟨z, hz_lat, hz0, hz_box⟩ := ZLattice.mahler_pseudocompound_transference hcard
    (primalLattice Θ) (covolume_primalLattice Θ) (fun k ↦ Sum.casesOn k hlam hmu)
    ⟨w, by rwa [dual_primalLattice_eq], hw0, by rwa [pseudocompound_multBox]⟩
  have hc_pos : 0 < Real.sqrt (Fintype.card (Fin m ⊕ Fin n)) ^
      ((1 : ℝ) / ((Fintype.card (Fin m ⊕ Fin n) : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card _))) _
  have hc_le := mahlerConst_card_le hm hn
  refine ⟨z, ⟨?_, hz_lat⟩, hz0⟩
  rw [lambdaHat_of_one_le hone, smul_multBox _ _ hc₁_pos]
  rw [← multBox_def, smul_multBox _ _ hc_pos] at hz_box
  exact multBox_mono (fun j ↦ mul_le_mul_of_nonneg_right hc_le (hlam j).le)
    (fun i ↦ mul_le_mul_of_nonneg_right hc_le (hmu i).le) hz_box

/-- Corollary when the box volume weight satisfies `1 ≤ (∏ j, lam j) * (∏ i, mu i)`:
by Minkowski's convex body theorem, `multBox (lambdaHat lam) mu ∩ primalLattice Θ` (and hence
`c₁ • multBox (lambdaHat lam) mu ∩ primalLattice Θ`) already contains a nonzero vector. -/
theorem mult_mahler_transference_of_one_le_prod {n m : ℕ} (hm : 0 < m)
    (Θ : Matrix (Fin n) (Fin m) ℝ) {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i) (hpi : 1 ≤ vecPi lam)
    (hprod : 1 ≤ (∏ j : Fin m, lam j) * (∏ i : Fin n, mu i)) :
    ∃ z ∈ multBox (lambdaHat lam) mu ∩ primalLattice Θ, z ≠ 0 := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
  have : Module.Finite ℤ (primalLattice Θ) := ZLattice.module_finite ℝ (primalLattice Θ)
  have : Module.Free ℤ (primalLattice Θ) := ZLattice.module_free ℝ (primalLattice Θ)
  let b := Module.Free.chooseBasis ℤ (primalLattice Θ)
  have : Countable (primalLattice Θ).toAddSubgroup :=
    Countable.of_equiv _ (b.repr.toEquiv.trans Finsupp.equivFunOnFinite).symm
  have : DiscreteTopology (primalLattice Θ).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (primalLattice Θ))
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund : MeasureTheory.IsAddFundamentalDomain (primalLattice Θ).toAddSubgroup F
      MeasureTheory.volume :=
    ZLattice.isAddFundamentalDomain b MeasureTheory.volume
  have hvolF : MeasureTheory.volume F = 1 := by
    have hreal : MeasureTheory.volume.real F = 1 := by
      rw [← ZLattice.covolume_eq_measure_fundamentalDomain (primalLattice Θ) MeasureTheory.volume
        hfund, covolume_primalLattice]
    have hne_top : MeasureTheory.volume F ≠ ⊤ := fun htop ↦ by
      simp [MeasureTheory.measureReal_def, htop] at hreal
    rw [← ENNReal.ofReal_toReal hne_top, ← MeasureTheory.measureReal_def, hreal, ENNReal.ofReal_one]
  have hlam_hat_nonneg : ∀ j, 0 ≤ lambdaHat lam j := fun j ↦
    zero_le_one.trans (one_le_lambdaHat hlam hpi j)
  have hprod_hat : 1 ≤ (∏ j : Fin m, lambdaHat lam j) * (∏ i : Fin n, mu i) := by
    rwa [prod_lambdaHat hlam hpi]
  have hvol_box : MeasureTheory.volume F *
      2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) ≤
      MeasureTheory.volume (multBox (lambdaHat lam) mu) := by
    rw [hvolF, one_mul, finrank_euclideanSpace, multBox_def,
      volume_coordBox (fun k ↦ Sum.casesOn k hlam_hat_nonneg fun i ↦ (hmu i).le),
      Fintype.prod_sum_type]
    have hpow : (2 : ENNReal) ^ Fintype.card (Fin m ⊕ Fin n) =
        ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (Fin m ⊕ Fin n)) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hpow]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hprod_hat)
  obtain ⟨⟨z, hz_lat⟩, hz0, hz_box⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      hfund
      (fun x hx ↦ EuclideanSpace.neg_mem_coordBox hx)
      (EuclideanSpace.convex_coordBox _)
      (EuclideanSpace.isCompact_coordBox _)
      hvol_box
  exact ⟨z, ⟨hz_box, hz_lat⟩, fun h ↦ hz0 (Subtype.ext h)⟩

/-- **Multiplicative Analogue of Mahler's Transference Theorem**: if `0 < m`, `0 < n`,
`lam > 0`, `mu > 0`, `1 ≤ vecPi lam`, and
`multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩ dualLattice Θ`
contains a vector `w` with either a nonzero `Fin n` coordinate (`∃ i, w (Sum.inr i) ≠ 0`) or a
nonzero `Fin m` coordinate where `1 ≤ lam j` (`∃ j, w (Sum.inl j) ≠ 0 ∧ 1 ≤ lam j`), then
`c₁ • multBox (lambdaHat lam) mu ∩ primalLattice Θ` contains a nonzero vector `z ≠ 0`,
where `c₁ = Real.sqrt (n + 1) ^ ((1 : ℝ) / n)`. -/
theorem mult_mahler_transference {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i) (hpi : 1 ≤ vecPi lam)
    (hw : ∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
      dualLattice Θ, (∃ i : Fin n, w (Sum.inr i) ≠ 0) ∨
        (∃ j : Fin m, w (Sum.inl j) ≠ 0 ∧ 1 ≤ lam j)) :
    (∀ j, 1 ≤ lambdaHat lam j) ∧
      vecPiPrime (lambdaHat lam) = vecPi (lambdaHat lam) ∧
      vecPi (lambdaHat lam) = vecPi lam ∧
      ∃ z ∈ (Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))) •
        multBox (lambdaHat lam) mu ∩ primalLattice Θ, z ≠ 0 := by
  classical
  have h1 : ∀ j, 1 ≤ lambdaHat lam j := one_le_lambdaHat hlam hpi
  have h2 : vecPi (lambdaHat lam) = vecPi lam := vecPi_lambdaHat hlam hpi
  refine ⟨h1, by rw [vecPiPrime_lambdaHat hlam hpi, h2], h2, ?_⟩
  obtain ⟨w, ⟨hw_box, hw_lat⟩, hw_cond⟩ := hw
  set c₁ : ℝ := Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _
  by_cases hi_ex : ∃ i : Fin n, w (Sum.inr i) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hi_ex
    by_cases hall : ∀ j, 1 ≤ lam j
    · exact mult_mahler_transference_of_one_le hm hn Θ hlam hmu hall
        ⟨w, ⟨hw_box, hw_lat⟩, fun h0 ↦ hi₀ (by simp [h0])⟩
    · have hS := prefixLtOneSet_nonempty hall
      set σ : Fin m ≃ Fin m := Tuple.sort lam
      set p := (prefixLtOneSet lam).max' hS
      set u : Fin m → ℝ := lam ∘ σ
      set P : ℝ := ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < p), u k
      obtain ⟨_, hpm, hP_pos, hP_lt, _⟩ := prefix_max_props hlam hpi hall
      have hu_pos : ∀ k, 0 < u k := fun k ↦ hlam (σ k)
      set Θ' : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i k ↦ Θ i (σ k)
      set w' : EuclideanSpace ℝ (Fin m ⊕ Fin n) := permLeftVec σ w
      have hw'_lat : w' ∈ dualLattice Θ' := (permLeftVec_mem_dualLattice σ Θ).2 hw_lat
      have hw'_box : w' ∈ multBox (pseudocompoundLeft u mu) (pseudocompoundRight u mu) := by
        rw [pseudocompoundLeft_comp, pseudocompoundRight_comp]
        exact (permLeftVec_mem_multBox σ _ _).2 hw_box
      set wDown : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n) := projTailVec hpm.le w'
      have hwDown_ne : wDown ≠ 0 := fun h0 ↦ hi₀ <| by
        simpa [wDown, projTailVec, w', permLeftVec] using
          congrArg (fun v : EuclideanSpace ℝ (Fin (m - p) ⊕ Fin n) ↦ v (Sum.inr i₀)) h0
      let uHatDown : Fin (m - p) → ℝ :=
        fun k ↦ u (tailIdx hpm.le k) * P ^ ((1 : ℝ) / ((m - p : ℕ) : ℝ))
      have hcard_down : 2 ≤ Fintype.card (Fin (m - p) ⊕ Fin n) := by simp; omega
      obtain ⟨zDown, hzDown_lat, hzDown_ne, hzDown_box⟩ :=
        ZLattice.mahler_pseudocompound_transference hcard_down
          (primalLattice (truncMatrix hpm.le Θ')) (covolume_primalLattice _)
          (fun k ↦ Sum.casesOn k (fun _ ↦ mul_pos (hu_pos _) (Real.rpow_pos_of_pos hP_pos _)) hmu)
          ⟨wDown, by rw [dual_primalLattice_eq]; exact projTailVec_mem_dualLattice hpm.le hw'_lat,
            hwDown_ne, trunc_box_subset_pseudocompound hpm hu_pos hmu hP_lt
              (projTailVec_mem_multBox hpm.le hw'_box)⟩
      set c₂ : ℝ := Real.sqrt (Fintype.card (Fin (m - p) ⊕ Fin n)) ^
        ((1 : ℝ) / ((Fintype.card (Fin (m - p) ⊕ Fin n) : ℝ) - 1))
      have hc₂_pos : 0 < c₂ :=
        Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card _))) _
      have hc₂_le : c₂ ≤ c₁ := mahlerConst_card_le (by omega) hn
      have hfun : (fun k ↦ lambdaHat lam (σ (tailIdx hpm.le k))) = uHatDown := funext fun k ↦ by
        have hnotlt : ¬ (tailIdx hpm.le k).val < p := by simp [tailIdx, p]
        simp [lambdaHat, hall, hS, σ, p, P, uHatDown, u, hnotlt]
      set z' : EuclideanSpace ℝ (Fin m ⊕ Fin n) := zeroExtVec hpm.le zDown
      have hz'_box_c₂ : z' ∈ c₂ • multBox (lambdaHat lam ∘ σ) mu :=
        zeroExtVec_mem_smul_multBox hpm.le hc₂_pos (fun k ↦ zero_le_one.trans (h1 (σ k)))
          (by
            change zDown ∈ c₂ • multBox (fun k ↦ lambdaHat lam (σ (tailIdx hpm.le k))) mu
            rwa [hfun, multBox_def])
      have hz'_box_c₁ : z' ∈ c₁ • multBox (lambdaHat lam ∘ σ) mu := by
        rw [smul_multBox _ _ hc₁_pos]; rw [smul_multBox _ _ hc₂_pos] at hz'_box_c₂
        exact multBox_mono
          (fun k ↦ mul_le_mul_of_nonneg_right hc₂_le (zero_le_one.trans (h1 (σ k))))
          (fun i ↦ mul_le_mul_of_nonneg_right hc₂_le (hmu i).le) hz'_box_c₂
      set z : EuclideanSpace ℝ (Fin m ⊕ Fin n) := permLeftVec σ.symm z'
      have hperm_z : permLeftVec σ z = z' := by ext (k | i) <;> simp [z, permLeftVec]
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rw [smul_multBox _ _ hc₁_pos] at hz'_box_c₁ ⊢
        have hrew : (fun k ↦ c₁ * (lambdaHat lam ∘ σ) k) = (fun j ↦ c₁ * lambdaHat lam j) ∘ σ :=
          rfl
        rw [hrew] at hz'_box_c₁; rwa [← permLeftVec_mem_multBox σ _ _, hperm_z]
      · rw [SetLike.mem_coe, ← permLeftVec_mem_primalLattice σ Θ, hperm_z]
        exact zeroExtVec_mem_primalLattice hpm.le hzDown_lat
      · intro h0
        have hz'0 : z' = 0 := by rw [← hperm_z]; ext (k | i) <;> simp [permLeftVec, h0]
        exact zeroExtVec_ne_zero hpm.le hzDown_ne hz'0
  · obtain ⟨j₀, hj₀, hlam_j₀⟩ := hw_cond.resolve_left hi_ex
    push Not at hi_ex
    rw [SetLike.mem_coe, mem_dualLattice_iff] at hw_lat
    rw [mem_multBox] at hw_box
    obtain ⟨x, y, hwx, hwy⟩ := hw_lat
    have hy0 : ∀ i, y i = 0 := fun i ↦ Int.cast_eq_zero.1 (by rw [← hwy i, hi_ex i])
    have hwx_j₀ : w (Sum.inl j₀) = (x j₀ : ℝ) := by
      have hj := hwx j₀
      simpa [hy0] using hj
    have hx0 : x j₀ ≠ 0 := fun h0 ↦ hj₀ (by simp [hwx_j₀, h0])
    have h1_le_w : (1 : ℝ) ≤ |w (Sum.inl j₀)| := by
      rw [hwx_j₀]
      exact_mod_cast Int.one_le_abs hx0
    have h1_le_star : (1 : ℝ) ≤ pseudocompoundLeft lam mu j₀ := h1_le_w.trans (hw_box.1 j₀)
    have hprod_ge : 1 ≤ (∏ j : Fin m, lam j) * (∏ i : Fin n, mu i) := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_star (hlam j₀).le
      rw [mul_one, pseudocompoundLeft_apply, mul_assoc] at hmul
      rw [mul_inv_cancel_left₀ (hlam j₀).ne'] at hmul
      exact hlam_j₀.trans hmul
    obtain ⟨z, ⟨hz_box, hz_lat⟩, hz0⟩ :=
      mult_mahler_transference_of_one_le_prod hm Θ hlam hmu hpi hprod_ge
    have hc₁_ge1 : 1 ≤ c₁ := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      exact Real.one_le_rpow (Real.one_le_sqrt.2 (by linarith)) (one_div_nonneg.2 hn_pos.le)
    refine ⟨z, ⟨?_, hz_lat⟩, hz0⟩
    rw [smul_multBox _ _ hc₁_pos]
    exact multBox_mono (fun j ↦ le_mul_of_one_le_left (zero_le_one.trans (h1 j)) hc₁_ge1)
      (fun i ↦ le_mul_of_one_le_left (hmu i).le hc₁_ge1) hz_box

/-- Corollary when every dual left weight satisfies `pseudocompoundLeft lam mu j < 1`:
any nonzero `w ∈ multBox lam* mu* ∩ dualLattice Θ` automatically has a nonzero `Fin n`
component, so `c₁ • multBox (lambdaHat lam) mu ∩ primalLattice Θ` contains a nonzero
vector. -/
theorem mult_mahler_transference_of_pseudocompoundLeft_lt_one {n m : ℕ}
    (hm : 0 < m) (hn : 0 < n) (Θ : Matrix (Fin n) (Fin m) ℝ)
    {lam : Fin m → ℝ} {mu : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i) (hpi : 1 ≤ vecPi lam)
    (hlam_star : ∀ j, pseudocompoundLeft lam mu j < 1)
    (hw : ∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
      dualLattice Θ, w ≠ 0) :
    ∃ z ∈ (Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))) •
      multBox (lambdaHat lam) mu ∩ primalLattice Θ, z ≠ 0 := by
  obtain ⟨w, ⟨hw_box, hw_lat⟩, hw0⟩ := hw
  have hright : ∃ i : Fin n, w (Sum.inr i) ≠ 0 := by
    by_contra hzero; push Not at hzero
    rw [SetLike.mem_coe, mem_dualLattice_iff] at hw_lat
    rw [mem_multBox] at hw_box
    obtain ⟨x, y, hwx, hwy⟩ := hw_lat
    have hy0 : ∀ i, y i = 0 := fun i ↦ Int.cast_eq_zero.1 (by rw [← hwy i, hzero i])
    have hx0 : ∀ j, x j = 0 := fun j ↦ by
      have hj := hwx j
      simp only [hy0, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at hj
      have hlt : |(x j : ℝ)| < 1 := by
        calc |(x j : ℝ)| = |w (Sum.inl j)| := by rw [hj]
          _ ≤ pseudocompoundLeft lam mu j := hw_box.1 j
          _ < 1 := hlam_star j
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    apply hw0; ext (j | i)
    · simp [hwx j, hx0, hy0]
    · exact hzero i
  exact (mult_mahler_transference hm hn Θ hlam hmu hpi
    ⟨w, ⟨hw_box, hw_lat⟩, Or.inl hright⟩).2.2.2

/-! ### 5. Counterexample to the Unprojected Claim and Positive Non-Vacuity Witness -/

/-- Explicit evaluation of `lambdaHat` on a 2-tuple `![a, b]` with `0 < a < 1` and `1 ≤ a * b`. -/
private lemma lambdaHat_fin2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hab : 1 ≤ a * b) :
    lambdaHat ![a, b] = ![1, a * b] := by
  classical
  have hle : a ≤ b := by nlinarith
  have hsort : Tuple.sort ![a, b] = Equiv.refl (Fin 2) := by
    rw [Tuple.sort_eq_refl_iff_monotone]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [hle] at hij ⊢
  have hset : prefixLtOneSet ![a, b] = {1} := by
    ext r
    rw [prefixLtOneSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hlt⟩
      interval_cases r
      · rfl
      · have hall : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2) = Finset.univ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact k.isLt
        rw [hall, Fin.prod_univ_two, hsort] at hlt
        simp at hlt; linarith
    · rintro rfl
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 1) = {0} := by
        ext k; fin_cases k <;> simp
      rw [hfilt, Finset.prod_singleton, hsort]
      simpa using ha1
  have hnot : ¬ ∀ j : Fin 2, 1 ≤ (![a, b] : Fin 2 → ℝ) j := fun h ↦ by
    have := h 0; simp at this; linarith
  have hS : (prefixLtOneSet ![a, b]).Nonempty := ⟨1, by simp [hset]⟩
  have hmax : (prefixLtOneSet ![a, b]).max' hS = 1 := by simp [hset]
  have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 1) = {0} := by
    ext k; fin_cases k <;> simp
  ext j
  simp only [lambdaHat, hnot, ↓reduceIte, hS, ↓reduceDIte, hmax, hsort, Equiv.refl_symm,
    Equiv.coe_refl, id_eq, hfilt, Finset.prod_singleton]
  fin_cases j <;> simp [mul_comm]

/-- Counterexample to the unprojected multiplicative Mahler transference implication and its
projected-dual step on $m = 2, n = 2$ with $\Theta = \frac{1}{2} I_2$, $\lambda = (1/100, 100)$,
and $\mu = (1/10, 1/10)$: $\lambda > 0$, $\mu > 0$, $\Pi(\lambda) \ge 1$, and
$\mathcal{P}(\lambda^\ast, \mu^\ast) \cap \Lambda^\ast(\Theta)$ contains $(1, 0, 0, 0) \neq 0$,
yet both the projected dual intersection $\mathcal{P}(\lambda^\ast_\downarrow, \mu^\ast) \cap
\Lambda^\ast_\downarrow$ and the primal intersection
$c_1 \mathcal{P}(\hat{\lambda}, \mu) \cap \Lambda(\Theta)$ equal $\{0\}$. -/
theorem mult_mahler_unconditional_counterexample :
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let lam : Fin 2 → ℝ := ![1 / 100, 100]
    let mu : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let Θ_down : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ Θ i 1
    3 ≤ 2 + 2 ∧
      (∀ j, 0 < lam j) ∧
      (∀ i, 0 < mu i) ∧
      1 ≤ vecPi lam ∧
      (∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
        dualLattice Θ, w ≠ 0) ∧
      (multBox (fun _ : Fin 1 ↦ pseudocompoundLeft lam mu 1) (pseudocompoundRight lam mu) ∩
        (dualLattice Θ_down : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))) = {0}) ∧
      ((Real.sqrt ((2 : ℝ) + 1) ^ ((1 : ℝ) / (2 : ℝ))) • multBox (lambdaHat lam) mu ∩
        (primalLattice Θ : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) = {0}) := by
  intro Θ lam mu Θ_down
  have hlam : ∀ j, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hmu : ∀ i, 0 < mu i := fun i ↦ by fin_cases i <;> norm_num [mu]
  have hmu_val : ∀ i : Fin 2, mu i = 1 / 10 := fun i ↦ by fin_cases i <;> rfl
  have hmu_star : ∀ i : Fin 2, pseudocompoundRight lam mu i = 1 / 10 := fun i ↦ by
    fin_cases i <;> simp [pseudocompoundRight_apply, Fin.prod_univ_two, lam, mu]
  have hlam_star1 : pseudocompoundLeft lam mu 1 = 1 / 10000 := by
    simp [pseudocompoundLeft_apply, Fin.prod_univ_two, lam, mu]; norm_num
  have hhat : lambdaHat lam = ![1, 1] := by
    have h := lambdaHat_fin2 (a := (1 / 100 : ℝ)) (b := 100) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [show (1 / 100 : ℝ) * 100 = 1 by norm_num] at h
  have hhat_val : ∀ j : Fin 2, lambdaHat lam j = 1 := fun j ↦ by rw [hhat]; fin_cases j <;> rfl
  have hpi : 1 ≤ vecPi lam := by rw [vecPi_eq_prod_rpow, Fin.prod_univ_two]; norm_num [lam]
  have hw_ex : ∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
      dualLattice Θ, w ≠ 0 := by
    let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim ![1, 0] ![0, 0])
    refine ⟨w, ⟨?_, ?_⟩, fun h0 ↦ by
      simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ v (Sum.inl 0)) h0⟩
    · rw [mem_multBox]
      refine ⟨fun j ↦ ?_, fun i ↦ by rw [hmu_star i]; fin_cases i <;> simp [w]⟩
      fin_cases j
      · simp [w, pseudocompoundLeft_apply, Fin.prod_univ_two, lam, mu]; norm_num
      · simp [w, pseudocompoundLeft_apply, Fin.prod_univ_two, lam, mu]
    · rw [SetLike.mem_coe, mem_dualLattice_iff]
      exact ⟨![1, 0], ![0, 0], fun j ↦ by fin_cases j <;> simp [w],
        fun i ↦ by fin_cases i <;> simp [w]⟩
  have hproj_eq :
      multBox (fun _ : Fin 1 ↦ pseudocompoundLeft lam mu 1) (pseudocompoundRight lam mu) ∩
        (dualLattice Θ_down : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))) = {0} := by
    ext v; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv_box, hv_lat⟩
      rw [mem_multBox] at hv_box; rw [mem_dualLattice_iff] at hv_lat
      obtain ⟨x, y, hvx, hvy⟩ := hv_lat
      have hy0 : ∀ i : Fin 2, y i = 0 := fun i ↦ by
        have hi := hv_box.2 i; rw [hvy i, hmu_star i] at hi
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast (by linarith : |(y i : ℝ)| < 1))
      have hx0 : ∀ k : Fin 1, x k = 0 := fun k ↦ by
        fin_cases k; have hk := hv_box.1 0; have hvx0 := hvx 0
        simp only [hy0, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at hvx0
        rw [hvx0, hlam_star1] at hk
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast (by linarith : |(x 0 : ℝ)| < 1))
      ext (k | i)
      · simp [hvx k, hx0, hy0]
      · simp [hvy i, hy0]
    · rintro rfl
      refine ⟨EuclideanSpace.zero_mem_coordBox fun k ↦ Sum.casesOn k
        (fun _ ↦ (pseudocompoundLeft_pos hlam hmu 1).le)
        (fun i ↦ (pseudocompoundRight_pos hlam hmu i).le), Submodule.zero_mem _⟩
  have hprimal_eq :
      (Real.sqrt ((2 : ℝ) + 1) ^ ((1 : ℝ) / (2 : ℝ))) • multBox (lambdaHat lam) mu ∩
        (primalLattice Θ : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) = {0} := by
    set c₁ : ℝ := Real.sqrt ((2 : ℝ) + 1) ^ ((1 : ℝ) / (2 : ℝ))
    have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by norm_num)) _
    have hc₁_lt2 : c₁ < 2 := by
      have h1 : c₁ ^ 4 = 3 := by
        dsimp [c₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [sq_nonneg c₁, sq_nonneg (c₁ ^ 2 - 4)]
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_box, hz_lat⟩
      rw [smul_multBox _ _ hc₁_pos, mem_multBox] at hz_box; rw [mem_primalLattice_iff] at hz_lat
      obtain ⟨x, y, hzx, hzy⟩ := hz_lat
      have hx_le1 : ∀ j : Fin 2, |x j| ≤ 1 := fun j ↦ by
        have hj := hz_box.1 j; rw [hzx j, hhat_val j, mul_one] at hj
        have hint : |x j| < 2 := by exact_mod_cast (by linarith : |(x j : ℝ)| < 2)
        omega
      have hx0 : ∀ j : Fin 2, x j = 0 := fun j ↦ by
        have hi := hz_box.2 j; rw [hzy j, hmu_val j] at hi
        have hsum : ∑ k : Fin 2, Θ j k * (x k : ℝ) = (1 / 2 : ℝ) * (x j : ℝ) := by
          fin_cases j <;> simp [Θ, Matrix.one_apply]
        rw [hsum] at hi
        have h2 : |2 * (y j : ℝ) - (x j : ℝ)| < 1 := by
          have hmul : |2 * ((y j : ℝ) - (1 / 2 : ℝ) * (x j : ℝ))| < 1 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          rwa [show 2 * ((y j : ℝ) - (1 / 2 : ℝ) * (x j : ℝ)) = 2 * (y j : ℝ) - (x j : ℝ) by ring]
            at hmul
        have hint : 2 * y j - x j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
        have hxj := abs_le.1 (hx_le1 j); omega
      have hy0 : ∀ i : Fin 2, y i = 0 := fun i ↦ by
        have hi := hz_box.2 i; have hzyi := hzy i
        simp only [hx0, Int.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hzyi
        rw [hzyi, hmu_val i] at hi
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast (by linarith : |(y i : ℝ)| < 1))
      ext (j | i)
      · simp [hzx j, hx0]
      · simp [hzy i, hx0, hy0]
    · rintro rfl
      refine ⟨by
        rw [smul_multBox _ _ hc₁_pos, multBox_def]
        exact EuclideanSpace.zero_mem_coordBox fun k ↦ Sum.casesOn k
          (fun j ↦ by simp [hhat_val j, hc₁_pos.le])
          (fun i ↦ mul_nonneg hc₁_pos.le (hmu i).le), Submodule.zero_mem _⟩
  exact ⟨by decide, hlam, hmu, hpi, hw_ex, hproj_eq, hprimal_eq⟩

/-- Positive non-vacuity witness for `mult_mahler_transference` on $m = 2, n = 1$ with
$\Theta = (\sqrt{2}, 0)$, $\lambda = (1/2, 4)$, $\mu = (1)$: redistribution strictly changes
$\lambda$ to $\hat{\lambda} = (1, 2) \neq \lambda$, the dual intersection contains a vector with
nonzero `Fin 1` block, and `mult_mahler_transference` produces a nonzero primal lattice point in
$c_1 \mathcal{P}(\hat{\lambda}, \mu) \cap \Lambda(\Theta)$. -/
theorem mult_mahler_transference_witness :
    let lam : Fin 2 → ℝ := ![1 / 2, 4]
    let mu : Fin 1 → ℝ := ![1]
    (∃ j : Fin 2, lam j < 1) ∧
      lambdaHat lam ≠ lam ∧
      (∀ j, 0 < lam j) ∧
      (∀ i, 0 < mu i) ∧
      1 ≤ vecPi lam ∧
      (∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
        dualLattice (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ),
        ∃ i : Fin 1, w (Sum.inr i) ≠ 0) ∧
      (∃ z ∈ (Real.sqrt ((1 : ℝ) + 1) ^ ((1 : ℝ) / (1 : ℝ))) •
        multBox (lambdaHat lam) mu ∩
        primalLattice (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ), z ≠ 0) := by
  intro lam mu
  have hhat : lambdaHat lam = ![1, 2] := by
    have h := lambdaHat_fin2 (a := (1 / 2 : ℝ)) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 / 2 : ℝ) * 4 = 2 by norm_num] at h
  have hlt : ∃ j : Fin 2, lam j < 1 := ⟨0, by norm_num [lam]⟩
  have hne : lambdaHat lam ≠ lam := fun heq ↦ by
    have h0 := congrFun heq 0; rw [hhat] at h0; norm_num [lam] at h0
  have hlam : ∀ j, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hmu : ∀ i, 0 < mu i := fun i ↦ by fin_cases i; norm_num [mu]
  have hpi : 1 ≤ vecPi lam := by
    rw [vecPi_eq_prod_rpow, Fin.prod_univ_two]
    exact Real.one_le_rpow (by norm_num [lam]) (by positivity)
  have hw : ∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
      dualLattice (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ),
      ∃ i : Fin 1, w (Sum.inr i) ≠ 0 := by
    let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim ![Real.sqrt 2, 0] ![1])
    have hlam_star0 : pseudocompoundLeft lam mu 0 = 4 := by
      simp [pseudocompoundLeft_apply, Fin.prod_univ_two, lam, mu]
    have hlam_star1 : pseudocompoundLeft lam mu 1 = 1 / 2 := by
      simp [pseudocompoundLeft_apply, Fin.prod_univ_two, lam, mu]; norm_num
    have hmu_star0 : pseudocompoundRight lam mu 0 = 2 := by
      simp [pseudocompoundRight_apply, Fin.prod_univ_two, lam, mu]; norm_num
    refine ⟨w, ⟨?_, ?_⟩, ⟨0, by simp [w]⟩⟩
    · rw [mem_multBox]
      refine ⟨fun j ↦ ?_, fun i ↦ by
        fin_cases i; change |(1 : ℝ)| ≤ pseudocompoundRight lam mu 0; rw [hmu_star0]; norm_num⟩
      fin_cases j
      · change |Real.sqrt 2| ≤ pseudocompoundLeft lam mu 0
        rw [hlam_star0, abs_of_nonneg (Real.sqrt_nonneg 2), Real.sqrt_le_left (by norm_num)]
        norm_num
      · change |(0 : ℝ)| ≤ pseudocompoundLeft lam mu 1
        rw [hlam_star1, abs_zero]; norm_num
    · rw [SetLike.mem_coe, mem_dualLattice_iff]
      exact ⟨![0, 0], ![1], fun j ↦ by fin_cases j <;> simp [w, Matrix.transpose_apply],
        fun i ↦ by fin_cases i; simp [w]⟩
  have hres := mult_mahler_transference (by decide : 0 < 2) (by decide : 0 < 1)
    (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ) hlam hmu hpi
    (let ⟨w, hw_mem, hw_r⟩ := hw; ⟨w, hw_mem, Or.inl hw_r⟩)
  exact ⟨hlt, hne, hlam, hmu, hpi, hw, by simpa only [Nat.cast_one] using hres.2.2.2⟩

/-- Positive non-vacuity witness for the volume-$\ge 1$ branch of `mult_mahler_transference` on
$m = 3, n = 1$ with $\Theta = (0, 0, 1/2)$, $\lambda = (1/10, 1, 10)$, $\mu = (1)$: the dual
lattice vector $w = (0, 1, 0; 0) \in \mathcal{P}(\lambda^\ast, \mu^\ast) \cap \Lambda^\ast(\Theta)$
has vanishing `Fin 1` block yet satisfies $w(\mathrm{inl}\,1) \neq 0$ and $1 \le \lambda_1$, so
both `mult_mahler_transference_of_one_le_prod` and `mult_mahler_transference` produce a nonzero
primal lattice point. -/
theorem mult_mahler_transference_volume_witness :
    let Θ : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1 / 2]
    let lam : Fin 3 → ℝ := ![1 / 10, 1, 10]
    let mu : Fin 1 → ℝ := ![1]
    (∀ j, 0 < lam j) ∧
      (∀ i, 0 < mu i) ∧
      1 ≤ vecPi lam ∧
      (∃ w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
        dualLattice Θ, (∀ i : Fin 1, w (Sum.inr i) = 0) ∧
          ∃ j : Fin 3, w (Sum.inl j) ≠ 0 ∧ 1 ≤ lam j) ∧
      (∃ z ∈ multBox (lambdaHat lam) mu ∩ primalLattice Θ, z ≠ 0) ∧
      (∃ z ∈ (Real.sqrt ((1 : ℝ) + 1) ^ ((1 : ℝ) / (1 : ℝ))) •
        multBox (lambdaHat lam) mu ∩ primalLattice Θ, z ≠ 0) := by
  intro Θ lam mu
  have hlam : ∀ j, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hmu : ∀ i, 0 < mu i := fun i ↦ by fin_cases i; norm_num [mu]
  have hprod_lam : (∏ j : Fin 3, lam j) = 1 := by
    simp [Fin.prod_univ_three, lam]
  have hpi : 1 ≤ vecPi lam := by
    rw [vecPi_eq_prod_rpow]
    have hprod_abs : (∏ j : Fin 3, |lam j|) = 1 := by
      simp [Fin.prod_univ_three, lam]
    rw [hprod_abs, Real.one_rpow]
  have hprod : 1 ≤ (∏ j : Fin 3, lam j) * (∏ i : Fin 1, mu i) := by
    simp [hprod_lam, mu]
  let w : EuclideanSpace ℝ (Fin 3 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![0, 1, 0] ![0])
  have hw_mem : w ∈ multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∩
      dualLattice Θ := by
    refine ⟨?_, ?_⟩
    · rw [mem_multBox]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j <;>
          · simp only [w, pseudocompoundLeft_apply, hprod_lam, mu, lam]
            norm_num
      · fin_cases i; simp [w, pseudocompoundRight_apply, hprod_lam, mu]
    · rw [SetLike.mem_coe, mem_dualLattice_iff]
      exact ⟨![0, 1, 0], ![0], fun j ↦ by fin_cases j <;> simp [w, Matrix.transpose_apply],
        fun i ↦ by fin_cases i; simp [w]⟩
  have hw_prop : (∀ i : Fin 1, w (Sum.inr i) = 0) ∧
      ∃ j : Fin 3, w (Sum.inl j) ≠ 0 ∧ 1 ≤ lam j :=
    ⟨fun i ↦ by fin_cases i; simp [w], ⟨1, by simp [w], by norm_num [lam]⟩⟩
  have hres1 := mult_mahler_transference_of_one_le_prod (by decide : 0 < 3) Θ hlam hmu hpi hprod
  have hres2 := mult_mahler_transference (by decide : 0 < 3) (by decide : 0 < 1) Θ hlam hmu hpi
    ⟨w, hw_mem, Or.inr hw_prop.2⟩
  exact ⟨hlam, hmu, hpi, ⟨w, hw_mem, hw_prop⟩, hres1,
    by simpa only [Nat.cast_one] using hres2.2.2.2⟩

end Papers.arxiv_2301_01646
