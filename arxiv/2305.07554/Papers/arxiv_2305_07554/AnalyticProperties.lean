module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keenan J. A. Down, Pedro A. M. Mediano, "A
   Logarithmic Decomposition for Information", arXiv:2305.07554 (v1),
   https://arxiv.org/abs/2305.07554v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2305_07554.InteriorLoss

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic Limit, Alternating Derivatives, Intrinsic Sign, and Magnitude Monotonicity of $\Lint$

Formalizes the analytic properties of the interior loss $\Lint$ from Section III of *A Logarithmic
Decomposition for Information* (`arXiv:2305.07554v1`): permutation invariance of $\Lint$, the
finite-difference recursion $\Lint(p_1, \dots, p_m, a, x) = \Lint(p_1, \dots, p_m, x + a) -
\Lint(p_1, \dots, p_m, x) - \Lint(p_1, \dots, p_m, a)$, the derivative sequence $E_n(x)$, the
asymptotic limit $\lim_{x \to \infty} \Lint(p_1, \dots, p_{n-1}, x) = -\Lint(p_1, \dots, p_{n-1})$
for $n \ge 3$, the alternating sign of $\Lint$ and all of its $x$-derivatives, and strict decrease
of interior loss magnitude $|\Lint(p_1, \dots, p_{n-1}, \tau)| < |\Lint(p_1, \dots, p_{n-1})|$ for
$n \ge 3$.

## Main declarations

- `Papers.arxiv_2305_07554.tupleInteriorLoss_equiv`,
  `Papers.arxiv_2305_07554.tupleInteriorLoss_cons_eq_snoc`:
  permutation invariance of `tupleInteriorLoss` and equivalence between prepending and appending a
  variable argument $x$.
- `Papers.arxiv_2305_07554.shiftedPotential`,
  `Papers.arxiv_2305_07554.tupleInteriorLoss_snoc_snoc`:
  shifted potential $\Phi_m(x; p)$ and the finite-difference recursion for $\Lint$.
- `Papers.arxiv_2305_07554.interiorDerivSeq`,
  `Papers.arxiv_2305_07554.hasDerivAt_tupleInteriorLoss_snoc`,
  `Papers.arxiv_2305_07554.interiorDerivSeq_snoc`:
  the derivative sequence $E_{m+1}(x) = (-1)^{m+1} \frac{\partial \Lint}{\partial x}(p_1, \dots,
  p_m, x)$ and its recurrence $E_{m+2}(x) = E_{m+1}(x) - E_{m+1}(x + a)$.
- `Papers.arxiv_2305_07554.tendsto_tupleInteriorLoss_snoc_atTop`,
  `Papers.arxiv_2305_07554.tendsto_abs_tupleInteriorLoss_snoc_atTop`:
  asymptotic limits $\lim_{x \to \infty} \Lint(p_1, \dots, p_{n-1}, x) =
  -\Lint(p_1, \dots, p_{n-1})$ and $\lim_{x \to \infty} |\Lint(p_1, \dots, p_{n-1}, x)| =
  |\Lint(p_1, \dots, p_{n-1})|$ for $n \ge 3$.
- `Papers.arxiv_2305_07554.alternating_sign_tupleInteriorLoss`,
  `Papers.arxiv_2305_07554.alternating_iteratedDeriv_tupleInteriorLoss_snoc`,
  `Papers.arxiv_2305_07554.alternating_iteratedDeriv_tupleInteriorLoss_cons`:
  intrinsic alternating sign $(-1)^n \Lint(p_1, \dots, p_n) > 0$ ($m = 0$) and alternating signs of
  higher partial derivatives $(-1)^{n+m-1} \frac{\partial^m \Lint}{\partial x^m}(x, p_2, \dots,
  p_n) > 0$ ($m \ge 1$), unified as $(-1)^{n+(m-1)} \frac{\partial^m \Lint}{\partial x^m} > 0$ for
  all $m \ge 0$.
- `Papers.arxiv_2305_07554.abs_tupleInteriorLoss_snoc_lt`,
  `Papers.arxiv_2305_07554.abs_tupleInteriorLoss_snoc_le`:
  strict magnitude decrease $|\Lint(p_1, \dots, p_{n-1}, \tau)| < |\Lint(p_1, \dots, p_{n-1})|$ for
  $n \ge 3$, $p_1, \dots, p_{n-1} > 0$, and $\tau \ge 0$ (and $\le$ for all $p_i, \tau \ge 0$).

## Source correspondence

In `main.tex` (`arXiv:2305.07554v1`):
- Lemma 10 (`\label{LintAtInfinity}`, lines 382–390, proof lines 913–932, eqs. 14, 28–29):
  `tendsto_tupleInteriorLoss_snoc_atTop`, `tendsto_abs_tupleInteriorLoss_snoc_atTop`.
- Theorem 11 (`\label{AlternatingDerivatives}`, lines 394–405, proof lines 934–1029, eqs. 15,
  30–37): `interiorDerivSeq`, `hasDerivAt_tupleInteriorLoss_snoc`, `interiorDerivSeq_one`,
  `interiorDerivSeq_snoc`, `alternating_sign_tupleInteriorLoss`,
  `alternating_sign_tupleInteriorLoss_nonneg`,
  `alternating_iteratedDeriv_tupleInteriorLoss_snoc`,
  `alternating_iteratedDeriv_tupleInteriorLoss_cons`,
  `alternating_iteratedDeriv_tupleInteriorLoss_unified`.
- Corollary 12 (`\label{InteriorMagnitude}`, lines 406–412, proof lines 1031–1035, eq. 16):
  `abs_tupleInteriorLoss_snoc_lt`, `abs_tupleInteriorLoss_snoc_le`.

## Formalization notes

- In Lemma 10, the proof invokes eq. (23) and Lemma 8 on the
  $(n-1)$ fixed arguments $p_1, \dots, p_{n-1}$, which requires $n - 1 \ge 2$, i.e., $n \ge 3$
  (the condition stated explicitly in Corollary 12 right below). For $n = 2$ and $p_1 > 0$,
  $\Lint(p_1) = 0$ whereas
  $\Lint(p_1, x) = (p_1 + x)\log(p_1 + x) - p_1 \log p_1 - x \log x \to +\infty$ as
  $x \to \infty$ (see `tendsto_tupleInteriorLoss_two_atTop`).
- In Theorem 11, the proof establishes on line 1018 that
  $(-1)^{m-1} \frac{\partial^{m-1} E_n}{\partial x^{m-1}} > 0$ for all $m \ge 1$, where
  $E_n = (-1)^n \frac{\partial \Lint}{\partial x}$, which gives
  $(-1)^{n+m-1} \frac{\partial^m \Lint}{\partial x^m} > 0$ for $m \ge 1$; for $m = 0$, since
  $\lim_{x \to 0^+} \Lint = 0$ and $(-1)^n \frac{\partial \Lint}{\partial x} = E_n > 0$, the
  function $(-1)^n \Lint$ has the same positive sign $(-1)^n$ as its first derivative rather than
  the opposite sign. Thus the sign factor is $(-1)^n$ for $m = 0$ and $(-1)^{n+m-1}$ for $m \ge 1$
  (unified as $(-1)^{n+(m-1)}$ under natural subtraction; see
  `counterexample_alternatingDerivatives_sign_m1_n2` at $n = 2, m = 1$).
- In Corollary 12, strict inequality
  $|\Lint(p_1, \dots, p_{n-1}, \tau)| < |\Lint(p_1, \dots, p_{n-1})|$ holds whenever the $n - 1$
  fixed arguments satisfy $p_1, \dots, p_{n-1} \in \mathbb{R}^+$ and $\tau \in \mathbb{R}^+ \cup
  \{0\}$; if any $p_i = 0$, both sides equal $0$ by Lemma 9 (see
  `counterexample_interiorMagnitude_strict_at_zero_arg` and `## Formalization Notes` in
  `Papers/arxiv_2305_07554/README.md`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_07554

open scoped BigOperators Topology
open Filter Set

/-! ### Permutation Invariance and Finite-Difference Recursion for $\Lint$ -/

section PermutationAndFiniteDifference

variable {ι₁ ι₂ : Type*}

/-- Invariance of `totalLoss` under an injective reindexing embedding. -/
theorem totalLoss_map (p : ι₂ → ℝ) (e : ι₁ ↪ ι₂) (S : Finset ι₁) :
    totalLoss p (S.map e) = totalLoss (p ∘ e) S := by
  simp [totalLoss_def]

/-- Invariance of `interiorLoss` under an injective reindexing embedding. -/
theorem interiorLoss_map (p : ι₂ → ℝ) (e : ι₁ ↪ ι₂) (T : Finset ι₁) :
    interiorLoss p (T.map e) = interiorLoss (p ∘ e) T := by
  classical
  rw [interiorLoss_def, interiorLoss_def]
  refine (Finset.sum_bij (fun S _ ↦ S.map e) ?_ ?_ ?_ ?_).symm
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact Finset.map_subset_map.mpr hS
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_inj.mp hEq
  · intro U hU
    rw [Finset.mem_powerset] at hU
    refine ⟨T.filter fun x ↦ e x ∈ U, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y
    simp only [Finset.mem_map, Finset.mem_filter]
    refine ⟨by rintro ⟨x, ⟨_, hxU⟩, rfl⟩; exact hxU, fun hyU ↦ ?_⟩
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp (hU hyU)
    exact ⟨x, ⟨hxT, hyU⟩, rfl⟩
  · intro S _
    rw [Finset.card_map, Finset.card_map, totalLoss_map]

/-- Invariance of `interiorLoss` on `Finset.univ` under an equivalence of index types. -/
theorem interiorLoss_equiv [Fintype ι₁] [Fintype ι₂] (p : ι₂ → ℝ) (e : ι₁ ≃ ι₂) :
    interiorLoss (p ∘ e) Finset.univ = interiorLoss p Finset.univ := by
  have huniv : (Finset.univ : Finset ι₁).map e.toEmbedding = Finset.univ := by
    ext x
    simp
  have hcomp : p ∘ e = p ∘ e.toEmbedding := rfl
  rw [hcomp, ← interiorLoss_map p e.toEmbedding Finset.univ, huniv]

/-- Invariance of `tupleInteriorLoss` under any permutation of coordinates. -/
theorem tupleInteriorLoss_equiv {n : ℕ} (p : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    tupleInteriorLoss n (p ∘ e) = tupleInteriorLoss n p :=
  interiorLoss_equiv p e

/-- Prepending $x$ to $p$ has the same interior loss as appending $x$ to $p$:
$\Lint(x, p_1, \dots, p_m) = \Lint(p_1, \dots, p_m, x)$. -/
theorem tupleInteriorLoss_cons_eq_snoc (m : ℕ) (p : Fin m → ℝ) (x : ℝ) :
    tupleInteriorLoss (m + 1) (Fin.cons x p) = tupleInteriorLoss (m + 1) (Fin.snoc p x) := by
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := Fin.cases (Fin.last m) Fin.castSucc
      invFun := fun i ↦ if hi : i = Fin.last m then 0 else (i.castPred hi).succ
      left_inv := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.castSucc_ne_last j]
      right_inv := fun i ↦ by
        by_cases hi : i = Fin.last m
        · subst hi
          simp
        · simp [hi] }
  have hcomp : (Fin.snoc p x : Fin (m + 1) → ℝ) ∘ e = Fin.cons x p := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [e]
    · intro j
      simp [e]
  rw [← hcomp, tupleInteriorLoss_equiv]

/-- The shifted potential $\Phi_m(x; p) = \sum_{D \subseteq \mathrm{Fin}\,m} (-1)^{m - |D|}
\left(x + \sum_{i \in D} p_i\right)\log\left(x + \sum_{i \in D} p_i\right)$. -/
def shiftedPotential (m : ℕ) (p : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset,
    (-1 : ℝ) ^ (m - D.card) * ((x + ∑ i ∈ D, p i) * Real.log (x + ∑ i ∈ D, p i))

/-- Definitional unfolding of `shiftedPotential`. -/
lemma shiftedPotential_def (m : ℕ) (p : Fin m → ℝ) (x : ℝ) :
    shiftedPotential m p x =
      ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℝ) ^ (m - D.card) * ((x + ∑ i ∈ D, p i) * Real.log (x + ∑ i ∈ D, p i)) := rfl

private lemma fin_univ_succ_eq_insert_last (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
    true_and, true_iff]
  by_cases hi : i = Fin.last m
  · exact Or.inl hi
  · exact Or.inr (Fin.eq_castSucc_of_ne_last hi)

private lemma fin_last_notMem_map_castSucc (m : ℕ) (D : Finset (Fin m)) :
    Fin.last m ∉ D.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro j _ h
  exact Fin.castSucc_ne_last j h

private lemma powerset_map_sum {m : ℕ} (g : Finset (Fin (m + 1)) → ℝ) :
    ∑ S ∈ ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb).powerset, g S =
      ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset, g (D.map Fin.castSuccEmb) := by
  refine (Finset.sum_bij (fun D _ ↦ D.map Fin.castSuccEmb) ?_ ?_ ?_ ?_).symm
  · intro D hD
    rw [Finset.mem_powerset] at hD ⊢
    exact Finset.map_subset_map.mpr hD
  · intro D₁ _ D₂ _ hEq
    exact Finset.map_inj.mp hEq
  · intro U hU
    rw [Finset.mem_powerset] at hU
    refine ⟨Finset.univ.filter fun j ↦ j.castSucc ∈ U, Finset.mem_powerset.mpr
      (Finset.subset_univ _), ?_⟩
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    refine ⟨by rintro ⟨j, hjU, rfl⟩; exact hjU, fun hyU ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hU hyU)
    exact ⟨j, hyU, rfl⟩
  · intro D _
    rfl

private lemma sum_powerset_fin_succ {m : ℕ} (f : Finset (Fin (m + 1)) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset, f S =
      (∑ D ∈ (Finset.univ : Finset (Fin m)).powerset, f (D.map Fin.castSuccEmb)) +
        ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset,
          f (insert (Fin.last m) (D.map Fin.castSuccEmb)) := by
  have hnot : Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb :=
    fin_last_notMem_map_castSucc m Finset.univ
  rw [fin_univ_succ_eq_insert_last m, Finset.powerset_insert, Finset.sum_union]
  · rw [powerset_map_sum, Finset.sum_image]
    · rw [powerset_map_sum (fun S ↦ f (insert (Fin.last m) S))]
    · intro A hA B hB hEq
      rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
      have ha : Fin.last m ∉ A := fun h ↦ hnot (hA h)
      have hb : Fin.last m ∉ B := fun h ↦ hnot (hB h)
      rw [← Finset.erase_insert ha, hEq, Finset.erase_insert hb]
  · rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powerset] at hS₁
    rw [Finset.mem_image] at hS₂
    rcases hS₂ with ⟨E, _, rfl⟩
    exact hnot (hS₁ (Finset.mem_insert_self _ _))

private lemma sum_map_castSucc_snoc {m : ℕ} (p : Fin m → ℝ) (x : ℝ) (D : Finset (Fin m)) :
    ∑ i ∈ D.map Fin.castSuccEmb, (Fin.snoc p x : Fin (m + 1) → ℝ) i = ∑ i ∈ D, p i := by
  rw [Finset.sum_map]
  simp

private lemma sum_insert_last_map_castSucc_snoc {m : ℕ} (p : Fin m → ℝ) (x : ℝ)
    (D : Finset (Fin m)) :
    ∑ i ∈ insert (Fin.last m) (D.map Fin.castSuccEmb), (Fin.snoc p x : Fin (m + 1) → ℝ) i =
      x + ∑ i ∈ D, p i := by
  rw [Finset.sum_insert (fin_last_notMem_map_castSucc m D), Fin.snoc_last,
    sum_map_castSucc_snoc]

/-- For $m \ge 1$, the interior loss $\Lint(p_1, \dots, p_m, x)$ equals the potential difference
$\Phi_m(x; p) - \Phi_m(0; p)$. -/
theorem tupleInteriorLoss_snoc_eq_shiftedPotential_sub {m : ℕ} (hm : 1 ≤ m)
    (p : Fin m → ℝ) (x : ℝ) :
    tupleInteriorLoss (m + 1) (Fin.snoc p x) =
      shiftedPotential m p x - shiftedPotential m p 0 := by
  rw [tupleInteriorLoss_def,
    interiorLoss_eq_sum_alternating_sum_mul_log (by simp; omega) (Fin.snoc p x)]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [sum_powerset_fin_succ, sub_eq_neg_add, shiftedPotential_def, shiftedPotential_def,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [Finset.mem_powerset] at hD
    have hcard : D.card ≤ m := (Finset.card_le_card hD).trans (by simp)
    rw [Finset.card_map, sum_map_castSucc_snoc, zero_add]
    have hexp : m + 1 - D.card = (m - D.card) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSucc m D), Finset.card_map,
      Nat.add_sub_add_right, sum_insert_last_map_castSucc_snoc]

/-- Shift recursion for the potential $\Phi$:
$\Phi_{m+1}(x; (p_1, \dots, p_m, a)) = \Phi_m(x + a; p) - \Phi_m(x; p)$. -/
theorem shiftedPotential_snoc (m : ℕ) (p : Fin m → ℝ) (a x : ℝ) :
    shiftedPotential (m + 1) (Fin.snoc p a) x =
      shiftedPotential m p (x + a) - shiftedPotential m p x := by
  rw [shiftedPotential_def, sum_powerset_fin_succ, sub_eq_neg_add,
    shiftedPotential_def, shiftedPotential_def, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [Finset.mem_powerset] at hD
    have hcard : D.card ≤ m := (Finset.card_le_card hD).trans (by simp)
    rw [Finset.card_map, sum_map_castSucc_snoc]
    have hexp : m + 1 - D.card = (m - D.card) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSucc m D), Finset.card_map,
      Nat.add_sub_add_right, sum_insert_last_map_castSucc_snoc, add_assoc]

/-- For $m = 1$, $\Phi_1(x; p) = (x + p_0)\log(x + p_0) - x \log x$. -/
theorem shiftedPotential_one (p : Fin 1 → ℝ) (x : ℝ) :
    shiftedPotential 1 p x = (x + p 0) * Real.log (x + p 0) - x * Real.log x := by
  rw [shiftedPotential_def]
  have huniv : (Finset.univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [Finset.card_empty, Nat.sub_zero, pow_one, Finset.sum_empty, add_zero,
    Finset.card_singleton, Nat.sub_self, pow_zero, Finset.sum_singleton]
  ring

/-- For $m = 1$, $\Lint(p_0, x) = (x + p_0)\log(x + p_0) - x \log x - p_0 \log p_0$. -/
theorem tupleInteriorLoss_two_snoc (p : Fin 1 → ℝ) (x : ℝ) :
    tupleInteriorLoss 2 (Fin.snoc p x) =
      (x + p 0) * Real.log (x + p 0) - x * Real.log x - p 0 * Real.log (p 0) := by
  rw [tupleInteriorLoss_snoc_eq_shiftedPotential_sub le_rfl, shiftedPotential_one,
    shiftedPotential_one]
  simp

/-- **Master finite-difference recursion for interior loss**: for any $m \ge 1$,
$p : \mathrm{Fin}\,m \to \mathbb{R}$, and $a, x \in \mathbb{R}$,
$\Lint(p_1, \dots, p_m, a, x) = \Lint(p_1, \dots, p_m, x + a) - \Lint(p_1, \dots, p_m, x) -
\Lint(p_1, \dots, p_m, a)$. -/
theorem tupleInteriorLoss_snoc_snoc {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) (a x : ℝ) :
    tupleInteriorLoss (m + 2) (Fin.snoc (Fin.snoc p a) x) =
      tupleInteriorLoss (m + 1) (Fin.snoc p (x + a)) -
        tupleInteriorLoss (m + 1) (Fin.snoc p x) -
        tupleInteriorLoss (m + 1) (Fin.snoc p a) := by
  rw [tupleInteriorLoss_snoc_eq_shiftedPotential_sub (by omega) (Fin.snoc p a) x,
    shiftedPotential_snoc, shiftedPotential_snoc, zero_add,
    tupleInteriorLoss_snoc_eq_shiftedPotential_sub hm p (x + a),
    tupleInteriorLoss_snoc_eq_shiftedPotential_sub hm p x,
    tupleInteriorLoss_snoc_eq_shiftedPotential_sub hm p a]
  ring

end PermutationAndFiniteDifference

/-! ### Derivative Sequence $E_n(x)$, Theorem 11 (Alternating Derivatives), and Intrinsic Sign -/

section AlternatingDerivatives

/-- The sign-normalized first partial derivative sequence
$E_{m+1}(x; p) = \sum_{D \subseteq \mathrm{Fin}\,m} (-1)^{|D| + 1}
\log\left(x + \sum_{i \in D} p_i\right) = (-1)^{m+1} \frac{\partial \Lint}{\partial x}(p_1, \dots,
p_m, x)$. -/
def interiorDerivSeq (m : ℕ) (p : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset,
    (-1 : ℝ) ^ (D.card + 1) * Real.log (x + ∑ i ∈ D, p i)

/-- Definitional unfolding of `interiorDerivSeq`. -/
lemma interiorDerivSeq_def (m : ℕ) (p : Fin m → ℝ) (x : ℝ) :
    interiorDerivSeq m p x =
      ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℝ) ^ (D.card + 1) * Real.log (x + ∑ i ∈ D, p i) := rfl

/-- At $m = 1$ ($n = 2$), $E_2(x; p) = \log(x + p_0) - \log x$. -/
theorem interiorDerivSeq_one (p : Fin 1 → ℝ) (x : ℝ) :
    interiorDerivSeq 1 p x = Real.log (x + p 0) - Real.log x := by
  rw [interiorDerivSeq_def]
  have huniv : (Finset.univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [Finset.card_empty, zero_add, pow_one, Finset.sum_empty, add_zero,
    Finset.card_singleton, Finset.sum_singleton]
  ring

/-- Recurrence $E_{m+2}(x; (p_1, \dots, p_m, a)) = E_{m+1}(x; p) - E_{m+1}(x + a; p)$. -/
theorem interiorDerivSeq_snoc (m : ℕ) (p : Fin m → ℝ) (a x : ℝ) :
    interiorDerivSeq (m + 1) (Fin.snoc p a) x =
      interiorDerivSeq m p x - interiorDerivSeq m p (x + a) := by
  rw [interiorDerivSeq_def, sum_powerset_fin_succ, interiorDerivSeq_def, interiorDerivSeq_def,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.card_map, sum_map_castSucc_snoc]
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSucc m D), Finset.card_map,
      sum_insert_last_map_castSucc_snoc, ← add_assoc,
      pow_succ (-1 : ℝ) (D.card + 1)]
    ring

private lemma hasDerivAt_comp_add_const {f : ℝ → ℝ} {f' x c : ℝ} (hf : HasDerivAt f f' (x + c)) :
    HasDerivAt (fun t ↦ f (t + c)) f' x := by
  have h1 : HasDerivAt (fun t ↦ t + c) (1 + 0) x :=
    (hasDerivAt_id' x).add (hasDerivAt_const x c)
  simpa only [Function.comp_def, add_zero, mul_one] using hf.comp x h1

/-- First derivative of $x \mapsto \Lint(p_1, \dots, p_m, x)$ at $x > 0$ when $p_i \ge 0$:
$\frac{\partial \Lint}{\partial x}(p_1, \dots, p_m, x) = (-1)^{m+1} E_{m+1}(x; p)$. -/
theorem hasDerivAt_tupleInteriorLoss_snoc {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p t))
      ((-1 : ℝ) ^ (m + 1) * interiorDerivSeq m p x) x := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    have hpos : 0 < x + p 0 := add_pos_of_pos_of_nonneg hx (hp 0)
    have hd1 : HasDerivAt (fun t ↦ (t + p 0) * Real.log (t + p 0))
        (Real.log (x + p 0) + 1) x :=
      hasDerivAt_comp_add_const (Real.hasDerivAt_mul_log hpos.ne')
    have hd2 : HasDerivAt (fun t ↦ t * Real.log t) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hx.ne'
    have hd := (hd1.sub hd2).sub_const (p 0 * Real.log (p 0))
    have hfun : (fun t ↦ tupleInteriorLoss 2 (Fin.snoc p t)) =
        fun t ↦ (t + p 0) * Real.log (t + p 0) - t * Real.log t - p 0 * Real.log (p 0) :=
      funext (tupleInteriorLoss_two_snoc p)
    rw [hfun, interiorDerivSeq_one]
    convert hd using 1
    ring
  | succ m hm ih =>
    let p₀ : Fin m → ℝ := fun i ↦ p i.castSucc
    let a : ℝ := p (Fin.last m)
    have hp_eq : p = Fin.snoc p₀ a := (Fin.snoc_init_self p).symm
    have hp₀ : ∀ i, 0 ≤ p₀ i := fun i ↦ hp i.castSucc
    have ha : 0 ≤ a := hp (Fin.last m)
    have hxa : 0 < x + a := add_pos_of_pos_of_nonneg hx ha
    have hd_shift : HasDerivAt (fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p₀ (t + a)))
        ((-1 : ℝ) ^ (m + 1) * interiorDerivSeq m p₀ (x + a)) x :=
      hasDerivAt_comp_add_const (ih hp₀ hxa)
    have hd_id : HasDerivAt (fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p₀ t))
        ((-1 : ℝ) ^ (m + 1) * interiorDerivSeq m p₀ x) x :=
      ih hp₀ hx
    have hd := (hd_shift.sub hd_id).sub_const (tupleInteriorLoss (m + 1) (Fin.snoc p₀ a))
    have hfun : (fun t ↦ tupleInteriorLoss (m + 2) (Fin.snoc p t)) =
        fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p₀ (t + a)) -
          tupleInteriorLoss (m + 1) (Fin.snoc p₀ t) -
          tupleInteriorLoss (m + 1) (Fin.snoc p₀ a) := by
      ext t
      rw [hp_eq, tupleInteriorLoss_snoc_snoc hm p₀ a t]
    rw [hfun, hp_eq, interiorDerivSeq_snoc]
    convert hd using 1
    rw [pow_succ]
    ring

private lemma hasDerivAt_inv_pow_add_const (c : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x + c) :
    HasDerivAt (fun t : ℝ ↦ ((t + c) ^ (j + 1))⁻¹)
      (-((j + 1 : ℕ) : ℝ) * ((x + c) ^ (j + 2))⁻¹) x := by
  have hpow₀ : HasDerivAt (fun t : ℝ ↦ t ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (x + c) ^ j) (x + c) := by
    simpa using hasDerivAt_pow (j + 1) (x + c)
  have hpow : HasDerivAt (fun t : ℝ ↦ (t + c) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (x + c) ^ j) x :=
    hasDerivAt_comp_add_const hpow₀
  have hne : (x + c) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hx.ne'
  convert hpow.inv hne using 1
  have h2 : ((x + c) ^ (j + 1)) ^ 2 = (x + c) ^ j * (x + c) ^ (j + 2) := by ring
  have hx_ne : x + c ≠ 0 := hx.ne'
  have hj_ne : (x + c) ^ j ≠ 0 := pow_ne_zero j hx_ne
  have hj2_ne : (x + c) ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx_ne
  rw [neg_div, h2]
  field_simp

private lemma iteratedDeriv_interiorDerivSeq_one_succ (p : Fin 1 → ℝ) (hp : 0 ≤ p 0) (j : ℕ) :
    EqOn (iteratedDeriv (j + 1) (interiorDerivSeq 1 p))
      (fun x : ℝ ↦ (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
        (((x + p 0) ^ (j + 1))⁻¹ - (x ^ (j + 1))⁻¹))
      (Ioi 0) := by
  induction j with
  | zero =>
    intro x hx
    rw [mem_Ioi] at hx
    have hpos : 0 < x + p 0 := add_pos_of_pos_of_nonneg hx hp
    rw [iteratedDeriv_one]
    have hd1 : HasDerivAt (fun t ↦ Real.log (t + p 0)) (x + p 0)⁻¹ x :=
      hasDerivAt_comp_add_const (Real.hasDerivAt_log hpos.ne')
    have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have hfun : interiorDerivSeq 1 p = (fun t ↦ Real.log (t + p 0)) - Real.log :=
      funext (interiorDerivSeq_one p)
    rw [hfun, (hd1.sub hd2).deriv]
    simp
  | succ j ih =>
    intro x hx
    rw [mem_Ioi] at hx
    have hpos : 0 < x + p 0 := add_pos_of_pos_of_nonneg hx hp
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (j + 1) (interiorDerivSeq 1 p) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
          (((t + p 0) ^ (j + 1))⁻¹ - (t ^ (j + 1))⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) ih
    rw [hev.deriv_eq]
    have hd1 := hasDerivAt_inv_pow_add_const (p 0) j hpos
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ (j + 1))⁻¹)
        (-((j + 1 : ℕ) : ℝ) * (x ^ (j + 2))⁻¹) x := by
      simpa using hasDerivAt_inv_pow_add_const 0 j (by simpa using hx)
    have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
          (((t + p 0) ^ (j + 1))⁻¹ - (t ^ (j + 1))⁻¹))
        ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
          (-((j + 1 : ℕ) : ℝ) * ((x + p 0) ^ (j + 2))⁻¹ -
            -((j + 1 : ℕ) : ℝ) * (x ^ (j + 2))⁻¹)) x :=
      (hd1.sub hd2).const_mul ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ))
    rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma differentiableAt_iteratedDeriv_interiorDerivSeq {m : ℕ} (hm : 1 ≤ m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (iteratedDeriv r (interiorDerivSeq m p)) x ∧
      HasDerivAt (iteratedDeriv r (interiorDerivSeq m p))
        (iteratedDeriv (r + 1) (interiorDerivSeq m p) x) x := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv r (interiorDerivSeq m p)) x := by
    induction m, hm using Nat.le_induction generalizing r x with
    | base =>
      rcases r with _ | j
      · rw [iteratedDeriv_zero]
        have hpos : 0 < x + p 0 := add_pos_of_pos_of_nonneg hx (hp 0)
        have hd1 : HasDerivAt (fun t ↦ Real.log (t + p 0)) (x + p 0)⁻¹ x :=
          hasDerivAt_comp_add_const (Real.hasDerivAt_log hpos.ne')
        have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
        have hfun : interiorDerivSeq 1 p = (fun t ↦ Real.log (t + p 0)) - Real.log :=
          funext (interiorDerivSeq_one p)
        rw [hfun]
        exact (hd1.sub hd2).differentiableAt
      · have hev : iteratedDeriv (j + 1) (interiorDerivSeq 1 p) =ᶠ[𝓝 x]
            fun t : ℝ ↦ (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
              (((t + p 0) ^ (j + 1))⁻¹ - (t ^ (j + 1))⁻¹) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
            (iteratedDeriv_interiorDerivSeq_one_succ p (hp 0) j)
        have hpos : 0 < x + p 0 := add_pos_of_pos_of_nonneg hx (hp 0)
        have hd1 := hasDerivAt_inv_pow_add_const (p 0) j hpos
        have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ (j + 1))⁻¹)
            (-((j + 1 : ℕ) : ℝ) * (x ^ (j + 2))⁻¹) x := by
          simpa using hasDerivAt_inv_pow_add_const 0 j (by simpa using hx)
        have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
              (((t + p 0) ^ (j + 1))⁻¹ - (t ^ (j + 1))⁻¹))
            ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
              (-((j + 1 : ℕ) : ℝ) * ((x + p 0) ^ (j + 2))⁻¹ -
                -((j + 1 : ℕ) : ℝ) * (x ^ (j + 2))⁻¹)) x :=
          (hd1.sub hd2).const_mul ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ))
        exact (hd.congr_of_eventuallyEq hev).differentiableAt
    | succ m hm ih =>
      let p₀ : Fin m → ℝ := fun i ↦ p i.castSucc
      let a : ℝ := p (Fin.last m)
      have hp_eq : p = Fin.snoc p₀ a := (Fin.snoc_init_self p).symm
      have hp₀ : ∀ i, 0 ≤ p₀ i := fun i ↦ hp i.castSucc
      have ha : 0 ≤ a := hp (Fin.last m)
      have hfun : interiorDerivSeq (m + 1) p =
          fun t ↦ interiorDerivSeq m p₀ t - interiorDerivSeq m p₀ (t + a) := by
        ext t
        rw [hp_eq, interiorDerivSeq_snoc]
      have hit_sub : ∀ s : ℕ, EqOn (iteratedDeriv s (interiorDerivSeq (m + 1) p))
          (fun t ↦ iteratedDeriv s (interiorDerivSeq m p₀) t -
            iteratedDeriv s (interiorDerivSeq m p₀) (t + a)) (Ioi 0) := by
        intro s
        induction s with
        | zero =>
          intro t _
          simp [hfun]
        | succ s ihs =>
          intro t ht
          rw [mem_Ioi] at ht
          rw [iteratedDeriv_succ]
          have hev : iteratedDeriv s (interiorDerivSeq (m + 1) p) =ᶠ[𝓝 t]
              fun u ↦ iteratedDeriv s (interiorDerivSeq m p₀) u -
                iteratedDeriv s (interiorDerivSeq m p₀) (u + a) :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) ihs
          rw [hev.deriv_eq]
          have hd1 : HasDerivAt (iteratedDeriv s (interiorDerivSeq m p₀))
              (iteratedDeriv (s + 1) (interiorDerivSeq m p₀) t) t := by
            rw [iteratedDeriv_succ]
            exact (ih hp₀ s ht).hasDerivAt
          have hd2 : HasDerivAt (fun u ↦ iteratedDeriv s (interiorDerivSeq m p₀) (u + a))
              (iteratedDeriv (s + 1) (interiorDerivSeq m p₀) (t + a)) t := by
            rw [iteratedDeriv_succ]
            exact hasDerivAt_comp_add_const ((ih hp₀ s (add_pos_of_pos_of_nonneg ht ha)).hasDerivAt)
          exact (hd1.sub hd2).deriv
      have hev : iteratedDeriv r (interiorDerivSeq (m + 1) p) =ᶠ[𝓝 x]
          fun u ↦ iteratedDeriv r (interiorDerivSeq m p₀) u -
            iteratedDeriv r (interiorDerivSeq m p₀) (u + a) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (hit_sub r)
      have hd1 := (ih hp₀ r hx).hasDerivAt
      have hd2 : HasDerivAt (fun u ↦ iteratedDeriv r (interiorDerivSeq m p₀) (u + a))
          (deriv (iteratedDeriv r (interiorDerivSeq m p₀)) (x + a)) x :=
        hasDerivAt_comp_add_const ((ih hp₀ r (add_pos_of_pos_of_nonneg hx ha)).hasDerivAt)
      exact ((hd1.sub hd2).congr_of_eventuallyEq hev).differentiableAt
  refine ⟨hdiff, ?_⟩
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private lemma iteratedDeriv_interiorDerivSeq_snoc {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) {a : ℝ} (ha : 0 ≤ a) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv r (interiorDerivSeq (m + 1) (Fin.snoc p a)) x =
      iteratedDeriv r (interiorDerivSeq m p) x -
        iteratedDeriv r (interiorDerivSeq m p) (x + a) := by
  have hall : ∀ s : ℕ, EqOn (iteratedDeriv s (interiorDerivSeq (m + 1) (Fin.snoc p a)))
      (fun t ↦ iteratedDeriv s (interiorDerivSeq m p) t -
        iteratedDeriv s (interiorDerivSeq m p) (t + a)) (Ioi 0) := by
    intro s
    induction s with
    | zero =>
      intro t _
      simp [interiorDerivSeq_snoc]
    | succ s ihs =>
      intro t ht
      rw [mem_Ioi] at ht
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv s (interiorDerivSeq (m + 1) (Fin.snoc p a)) =ᶠ[𝓝 t]
          fun u ↦ iteratedDeriv s (interiorDerivSeq m p) u -
            iteratedDeriv s (interiorDerivSeq m p) (u + a) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) ihs
      rw [hev.deriv_eq]
      have hd1 := (differentiableAt_iteratedDeriv_interiorDerivSeq hm hp s ht).2
      have hd2 : HasDerivAt (fun u ↦ iteratedDeriv s (interiorDerivSeq m p) (u + a))
          (iteratedDeriv (s + 1) (interiorDerivSeq m p) (t + a)) t :=
        hasDerivAt_comp_add_const
          ((differentiableAt_iteratedDeriv_interiorDerivSeq hm hp s
            (add_pos_of_pos_of_nonneg ht ha)).2)
      exact (hd1.sub hd2).deriv
  exact hall r hx

/-- For all $m \ge 1$, $k \ge 0$, $p : \mathrm{Fin}\,m \to \mathbb{R}$ with $p_i > 0$, and $x > 0$,
$(-1)^k \frac{\partial^k E_{m+1}}{\partial x^k}(x; p) > 0$. -/
theorem alternating_iteratedDeriv_interiorDerivSeq_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∀ {p : Fin m → ℝ} (_ : ∀ i, 0 < p i) {x : ℝ} (_ : 0 < x),
      0 < (-1 : ℝ) ^ k * iteratedDeriv k (interiorDerivSeq m p) x := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    intro p hp x hx
    have hp0 : 0 < p 0 := hp 0
    rcases k with _ | j
    · simp only [pow_zero, iteratedDeriv_zero, interiorDerivSeq_one, one_mul, sub_pos]
      exact Real.log_lt_log hx (by linarith)
    · rw [iteratedDeriv_interiorDerivSeq_one_succ p hp0.le j hx]
      have hsign : (-1 : ℝ) ^ (j + 1) *
          ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
            (((x + p 0) ^ (j + 1))⁻¹ - (x ^ (j + 1))⁻¹)) =
          (Nat.factorial j : ℝ) * ((x ^ (j + 1))⁻¹ - ((x + p 0) ^ (j + 1))⁻¹) := by
        rw [pow_succ (-1 : ℝ) j]
        have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc (-1 : ℝ) ^ j * -1 *
              ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
                (((x + p 0) ^ (j + 1))⁻¹ - (x ^ (j + 1))⁻¹))
            = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (Nat.factorial j : ℝ) *
                ((x ^ (j + 1))⁻¹ - ((x + p 0) ^ (j + 1))⁻¹) := by ring
          _ = (Nat.factorial j : ℝ) * ((x ^ (j + 1))⁻¹ - ((x + p 0) ^ (j + 1))⁻¹) := by
              rw [hsq, one_mul]
      rw [hsign]
      refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (sub_pos.mpr ?_)
      exact (inv_lt_inv₀ (pow_pos (by linarith) (j + 1)) (pow_pos hx (j + 1))).mpr
        (pow_lt_pow_left₀ (by linarith) hx.le (Nat.succ_ne_zero j))
  | succ m hm ih =>
    intro p hp x hx
    let p₀ : Fin m → ℝ := fun i ↦ p i.castSucc
    let a : ℝ := p (Fin.last m)
    have hp_eq : p = Fin.snoc p₀ a := (Fin.snoc_init_self p).symm
    have hp₀ : ∀ i, 0 < p₀ i := fun i ↦ hp i.castSucc
    have ha : 0 < a := hp (Fin.last m)
    rw [hp_eq,
      iteratedDeriv_interiorDerivSeq_snoc hm (fun i ↦ (hp₀ i).le) ha.le k hx, mul_sub]
    let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k * iteratedDeriv k (interiorDerivSeq m p₀) t
    change 0 < g x - g (x + a)
    rw [sub_pos]
    have hg_deriv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt g ((-1 : ℝ) ^ k * iteratedDeriv (k + 1) (interiorDerivSeq m p₀) t) t := by
      intro t ht
      exact ((differentiableAt_iteratedDeriv_interiorDerivSeq hm
        (fun i ↦ (hp₀ i).le) k ht).2).const_mul ((-1 : ℝ) ^ k)
    have hg_neg : ∀ t ∈ Ioi (0 : ℝ),
        (-1 : ℝ) ^ k * iteratedDeriv (k + 1) (interiorDerivSeq m p₀) t < 0 := by
      intro t ht
      have hpos := ih (k + 1) hp₀ ht
      rw [pow_succ] at hpos
      linarith
    have hanti : StrictAntiOn g (Ioi 0) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (by rwa [interior_Ioi] at ht)).hasDerivWithinAt)
        (fun t ht ↦ hg_neg t (by rwa [interior_Ioi] at ht))
    exact hanti hx (add_pos hx ha) (lt_add_of_pos_right x ha)

/-- For $m \ge 1$ and $k \ge 0$, on $(0, \infty)$ the $(k+1)$-th derivative of
$x \mapsto \Lint(p_1, \dots, p_m, x)$ equals
$(-1)^{m+1} \frac{\partial^k E_{m+1}}{\partial x^k}(x; p)$. -/
theorem iteratedDeriv_succ_tupleInteriorLoss_snoc {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) (fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p t)) x =
      (-1 : ℝ) ^ (m + 1) * iteratedDeriv k (interiorDerivSeq m p) x := by
  have hall : ∀ r : ℕ, EqOn
      (iteratedDeriv (r + 1) (fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p t)))
      (fun t ↦ (-1 : ℝ) ^ (m + 1) * iteratedDeriv r (interiorDerivSeq m p) t) (Ioi 0) := by
    intro r
    induction r with
    | zero =>
      intro t ht
      rw [iteratedDeriv_one, iteratedDeriv_zero]
      exact (hasDerivAt_tupleInteriorLoss_snoc hm hp ht).deriv
    | succ r ihr =>
      intro t ht
      rw [mem_Ioi] at ht
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv (r + 1) (fun u ↦ tupleInteriorLoss (m + 1) (Fin.snoc p u)) =ᶠ[𝓝 t]
          fun u ↦ (-1 : ℝ) ^ (m + 1) * iteratedDeriv r (interiorDerivSeq m p) u :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) ihr
      rw [hev.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ]
  exact hall k hx

/-- **Higher alternating partial derivatives of interior loss ($m_{\mathrm{deriv}} \ge 1$)**:
for $n = m + 1 \ge 2$, $k \ge 1$, $p_1, \dots, p_m > 0$, and $x > 0$,
$(-1)^{(m + 1) + k - 1} \frac{\partial^k \Lint}{\partial x^k}(p_1, \dots, p_m, x) > 0$. -/
theorem alternating_iteratedDeriv_tupleInteriorLoss_snoc {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk : 1 ≤ k) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ (m + k) *
      iteratedDeriv k (fun t ↦ tupleInteriorLoss (m + 1) (Fin.snoc p t)) x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_succ_tupleInteriorLoss_snoc hm (fun i ↦ (hp i).le) j hx]
  have hpos := alternating_iteratedDeriv_interiorDerivSeq_pos hm j hp hx
  have hpow : (-1 : ℝ) ^ (m + (j + 1)) * ((-1 : ℝ) ^ (m + 1) *
      iteratedDeriv j (interiorDerivSeq m p) x) =
      (-1 : ℝ) ^ j * iteratedDeriv j (interiorDerivSeq m p) x := by
    have hexp : m + (j + 1) + (m + 1) = 2 * (m + 1) + j := by omega
    rw [← mul_assoc, ← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  linarith

/-- For $m \ge 1$ and $p_1, \dots, p_m > 0$, the function
$t \mapsto (-1)^{m+1} \Lint(p_1, \dots, p_m, t)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_signed_tupleInteriorLoss_snoc {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) :
    StrictMonoOn (fun t ↦ (-1 : ℝ) ^ (m + 1) * tupleInteriorLoss (m + 1) (Fin.snoc p t))
      (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (f' := fun t ↦ (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * interiorDerivSeq m p t)) ?_ ?_ ?_
  · exact (continuous_const.mul (continuous_tupleInteriorLoss_snoc m p)).continuousOn
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    exact ((hasDerivAt_tupleInteriorLoss_snoc hm (fun i ↦ (hp i).le) ht).const_mul
      ((-1 : ℝ) ^ (m + 1))).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hpos := alternating_iteratedDeriv_interiorDerivSeq_pos hm 0 hp ht
    rw [pow_zero, iteratedDeriv_zero, one_mul] at hpos
    have hsq : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * interiorDerivSeq m p t) =
        interiorDerivSeq m p t := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith

/-- **Intrinsic alternating sign of logarithmic atoms ($m = 0$ case of Theorem 11)**:
for any $n \ge 2$ and strictly positive weights $p_1, \dots, p_n > 0$,
$(-1)^n \Lint(p_1, \dots, p_n) > 0$. -/
theorem alternating_sign_tupleInteriorLoss {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) :
    0 < (-1 : ℝ) ^ n * tupleInteriorLoss n p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let p₀ : Fin m → ℝ := fun i ↦ p i.castSucc
  let x : ℝ := p (Fin.last m)
  have hp_eq : p = Fin.snoc p₀ x := (Fin.snoc_init_self p).symm
  have hp₀ : ∀ i, 0 < p₀ i := fun i ↦ hp i.castSucc
  have hx : 0 < x := hp (Fin.last m)
  rw [hp_eq]
  have hmono := strictMonoOn_signed_tupleInteriorLoss_snoc hm hp₀
  have h0 : (-1 : ℝ) ^ (m + 1) * tupleInteriorLoss (m + 1) (Fin.snoc p₀ 0) = 0 := by
    simp
  rw [← h0]
  exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hx) hx

/-- **Nonnegative alternating sign of logarithmic atoms**: for any $n \ge 2$ and nonnegative
weights $p_1, \dots, p_n \ge 0$, $(-1)^n \Lint(p_1, \dots, p_n) \ge 0$. -/
theorem alternating_sign_tupleInteriorLoss_nonneg {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    0 ≤ (-1 : ℝ) ^ n * tupleInteriorLoss n p := by
  by_cases hzero : ∃ i, p i = 0
  · rw [tupleInteriorLoss_eq_zero_of_exists_eq_zero hzero, mul_zero]
  · push Not at hzero
    exact (alternating_sign_tupleInteriorLoss hn
      (fun i ↦ lt_of_le_of_ne (hp i) (Ne.symm (hzero i)))).le

/-- **Alternating partial derivatives of $\Lint(x, p_2, \dots, p_n)$ ($m \ge 1$)**:
for $n = r + 1 \ge 2$, $m \ge 1$, $p_2, \dots, p_n > 0$, and $x > 0$,
$(-1)^{n + m - 1} \frac{\partial^m \Lint}{\partial x^m}(x, p_2, \dots, p_n) > 0$. -/
theorem alternating_iteratedDeriv_tupleInteriorLoss_cons {r : ℕ} (hr : 1 ≤ r)
    {m : ℕ} (hm : 1 ≤ m) {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ ((r + 1) + m - 1) *
      iteratedDeriv m (fun t ↦ tupleInteriorLoss (r + 1) (Fin.cons t p)) x := by
  have hfun : (fun t ↦ tupleInteriorLoss (r + 1) (Fin.cons t p)) =
      fun t ↦ tupleInteriorLoss (r + 1) (Fin.snoc p t) :=
    funext (tupleInteriorLoss_cons_eq_snoc r p)
  rw [hfun, show (r + 1) + m - 1 = r + m by omega]
  exact alternating_iteratedDeriv_tupleInteriorLoss_snoc hr hm hp hx

/-- **Unified alternating derivatives theorem for all $m \ge 0$**: for $n = r + 1 \ge 2$,
$m \ge 0$, $p_2, \dots, p_n > 0$, and $x > 0$, using natural subtraction $m - 1$,
$(-1)^{n + (m - 1)} \frac{\partial^m \Lint}{\partial x^m}(x, p_2, \dots, p_n) > 0$. -/
theorem alternating_iteratedDeriv_tupleInteriorLoss_unified {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ ((r + 1) + (m - 1)) *
      iteratedDeriv m (fun t ↦ tupleInteriorLoss (r + 1) (Fin.cons t p)) x := by
  rcases m with _ | k
  · simp only [Nat.zero_sub, add_zero, iteratedDeriv_zero]
    rw [tupleInteriorLoss_cons_eq_snoc]
    refine alternating_sign_tupleInteriorLoss (by omega) ?_
    intro i
    by_cases hi : i = Fin.last r
    · subst hi
      simpa using hx
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simpa using hp j
  · rw [Nat.add_sub_cancel, show (r + 1) + k = (r + 1) + (k + 1) - 1 by omega]
    exact alternating_iteratedDeriv_tupleInteriorLoss_cons hr (Nat.le_add_left 1 k) hp hx

/-- **Counterexample to the unshifted exponent $(-1)^{m+n}$ at $m = 1, n = 2$**:
at $n = 2$ ($r = 1$), $m = 1$, $p_2 = 1 > 0$, and $x = 1 > 0$,
$\frac{\partial \Lint}{\partial x}(1, 1) = \log 2 > 0$, so
$(-1)^{1 + 2} \frac{\partial \Lint}{\partial x}(1, 1) = -\log 2 < 0$. -/
theorem counterexample_alternatingDerivatives_sign_m1_n2 :
    (-1 : ℝ) ^ (1 + 2) *
      iteratedDeriv 1 (fun t ↦ tupleInteriorLoss 2 (Fin.cons t (fun _ : Fin 1 ↦ (1 : ℝ)))) 1 <
      0 := by
  have hfun : (fun t ↦ tupleInteriorLoss 2 (Fin.cons t (fun _ : Fin 1 ↦ (1 : ℝ)))) =
      fun t ↦ tupleInteriorLoss 2 (Fin.snoc (fun _ : Fin 1 ↦ (1 : ℝ)) t) :=
    funext (tupleInteriorLoss_cons_eq_snoc 1 (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hd := hasDerivAt_tupleInteriorLoss_snoc le_rfl
    (p := fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ by norm_num) (by norm_num : (0 : ℝ) < 1)
  rw [hfun, iteratedDeriv_one, hd.deriv, interiorDerivSeq_one]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  exact hlog2

end AlternatingDerivatives

/-! ### Lemma 10 (Asymptotic Limit at $\infty$) and Corollary 12 (Magnitude Decrease) -/

section LimitAtInfinityAndMagnitude

/-- **Interior magnitude strictly decreases upon adding a nonnegative argument (Corollary 12)**:
for $n = m + 2 \ge 3$ ($m \ge 1$), strictly positive arguments $p_1, \dots, p_{n-1} > 0$, and
$\tau \ge 0$,
$|\Lint(p_1, \dots, p_{n-1}, \tau)| < |\Lint(p_1, \dots, p_{n-1})|$. -/
theorem abs_tupleInteriorLoss_snoc_lt {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp : ∀ i, 0 < p i) {τ : ℝ} (hτ : 0 ≤ τ) :
    |tupleInteriorLoss (m + 2) (Fin.snoc p τ)| < |tupleInteriorLoss (m + 1) p| := by
  let p₀ : Fin m → ℝ := fun i ↦ p i.castSucc
  let a : ℝ := p (Fin.last m)
  have hp_eq : p = Fin.snoc p₀ a := (Fin.snoc_init_self p).symm
  have hp₀ : ∀ i, 0 < p₀ i := fun i ↦ hp i.castSucc
  have ha : 0 < a := hp (Fin.last m)
  have hsign_rhs : |tupleInteriorLoss (m + 1) p| =
      (-1 : ℝ) ^ (m + 1) * tupleInteriorLoss (m + 1) p := by
    have hpos := alternating_sign_tupleInteriorLoss (by omega) hp
    have h1 : |(-1 : ℝ) ^ (m + 1) * tupleInteriorLoss (m + 1) p| =
        (-1 : ℝ) ^ (m + 1) * tupleInteriorLoss (m + 1) p := abs_of_pos hpos
    rwa [abs_mul, abs_neg_one_pow, one_mul] at h1
  have hsign_lhs : |tupleInteriorLoss (m + 2) (Fin.snoc p τ)| =
      (-1 : ℝ) ^ (m + 2) * tupleInteriorLoss (m + 2) (Fin.snoc p τ) := by
    have hnn : 0 ≤ (-1 : ℝ) ^ (m + 2) * tupleInteriorLoss (m + 2) (Fin.snoc p τ) := by
      refine alternating_sign_tupleInteriorLoss_nonneg (by omega) ?_
      intro i
      by_cases hi : i = Fin.last (m + 1)
      · subst hi
        simpa using hτ
      · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        simpa using (hp j).le
    have h1 : |(-1 : ℝ) ^ (m + 2) * tupleInteriorLoss (m + 2) (Fin.snoc p τ)| =
        (-1 : ℝ) ^ (m + 2) * tupleInteriorLoss (m + 2) (Fin.snoc p τ) := abs_of_nonneg hnn
    rwa [abs_mul, abs_neg_one_pow, one_mul] at h1
  rw [hsign_lhs, hsign_rhs, hp_eq, tupleInteriorLoss_snoc_snoc hm p₀ a τ]
  have hmono := strictMonoOn_signed_tupleInteriorLoss_snoc hm hp₀
  have hlt := hmono hτ (add_nonneg hτ ha.le) (lt_add_of_pos_right τ ha)
  dsimp at hlt
  rw [pow_succ (-1 : ℝ) (m + 1)]
  linarith

/-- **Non-strict interior magnitude decrease for all nonnegative weights**:
for $n = m + 2 \ge 3$ ($m \ge 1$) and $p_1, \dots, p_{n-1}, \tau \ge 0$,
$|\Lint(p_1, \dots, p_{n-1}, \tau)| \le |\Lint(p_1, \dots, p_{n-1})|$. -/
theorem abs_tupleInteriorLoss_snoc_le {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) {τ : ℝ} (hτ : 0 ≤ τ) :
    |tupleInteriorLoss (m + 2) (Fin.snoc p τ)| ≤ |tupleInteriorLoss (m + 1) p| := by
  by_cases hzero : ∃ i, p i = 0
  · rcases hzero with ⟨i, hi⟩
    have hlhs : tupleInteriorLoss (m + 2) (Fin.snoc p τ) = 0 :=
      tupleInteriorLoss_eq_zero_of_exists_eq_zero ⟨i.castSucc, by simp [hi]⟩
    have hrhs : tupleInteriorLoss (m + 1) p = 0 :=
      tupleInteriorLoss_eq_zero_of_exists_eq_zero ⟨i, hi⟩
    simp [hlhs, hrhs]
  · push Not at hzero
    exact (abs_tupleInteriorLoss_snoc_lt hm
      (fun i ↦ lt_of_le_of_ne (hp i) (Ne.symm (hzero i))) hτ).le

/-- **Boundary counterexample for Corollary 12 when a fixed argument is $0$**:
for $n = 3$ ($m = 1$) with $p = (0, 1)$ and $\tau = 1$, both sides of Corollary 12 vanish, so
strict inequality fails when $p_1 = 0$. -/
theorem counterexample_interiorMagnitude_strict_at_zero_arg :
    |tupleInteriorLoss 3 (Fin.snoc (![0, 1] : Fin 2 → ℝ) 1)| =
      |tupleInteriorLoss 2 (![0, 1] : Fin 2 → ℝ)| := by
  have h1 : tupleInteriorLoss 3 (Fin.snoc (![0, 1] : Fin 2 → ℝ) 1) = 0 :=
    tupleInteriorLoss_eq_zero_of_exists_eq_zero ⟨0, rfl⟩
  have h2 : tupleInteriorLoss 2 (![0, 1] : Fin 2 → ℝ) = 0 :=
    tupleInteriorLoss_eq_zero_of_exists_eq_zero ⟨0, rfl⟩
  rw [h1, h2]

private lemma tendsto_tupleInteriorLoss_two_shift_sub_atTop (p : Fin 1 → ℝ) (hp : 0 ≤ p 0)
    (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ ↦
      tupleInteriorLoss 2 (Fin.snoc p (x + a)) - tupleInteriorLoss 2 (Fin.snoc p x))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ ↦ a * (Real.log (1 + p 0 * x⁻¹))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 + p 0 * x⁻¹) atTop (𝓝 (1 + p 0 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at hinv
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
    rw [Real.log_one] at hlog
    simpa using tendsto_const_nhds.mul hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · have h0 : ∀ t, tupleInteriorLoss 2 (Fin.snoc p t) = 0 := fun t ↦
        tupleInteriorLoss_eq_zero_of_exists_eq_zero ⟨0, by simp [← hp0]⟩
      simp [h0]
    · have hmono := strictMonoOn_signed_tupleInteriorLoss_snoc le_rfl (p := p)
        (fun i ↦ by fin_cases i; exact hp_pos)
      have hle := hmono.monotoneOn hx.le (add_nonneg hx.le ha) (le_add_of_nonneg_right ha)
      dsimp at hle
      linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · let f : ℝ → ℝ := fun t ↦ tupleInteriorLoss 2 (Fin.snoc p t)
      have hderiv : ∀ t ∈ Icc x (x + a),
          HasDerivAt f (Real.log (t + p 0) - Real.log t) t := fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
        have hp_all : ∀ i : Fin 1, 0 ≤ p i := fun i ↦ by fin_cases i; exact hp
        simpa [f, interiorDerivSeq_one] using
          hasDerivAt_tupleInteriorLoss_snoc le_rfl hp_all ht_pos
      obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope f
        (fun t ↦ Real.log (t + p 0) - Real.log t) (lt_add_of_pos_right x ha_pos)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
      have hc_pos : 0 < c := lt_trans hx hc.1
      have hslope : f (x + a) - f x = a * (Real.log (c + p 0) - Real.log c) := by
        rw [add_sub_cancel_left] at hEq
        linarith [(div_eq_iff ha_pos.ne').mp hEq.symm]
      have hlog_c : Real.log (c + p 0) - Real.log c = Real.log (1 + p 0 * c⁻¹) := by
        rw [← Real.log_div (add_pos_of_pos_of_nonneg hc_pos hp).ne' hc_pos.ne']
        congr 1
        field_simp [hc_pos.ne']
      have hlog_le : Real.log (1 + p 0 * c⁻¹) ≤ Real.log (1 + p 0 * x⁻¹) := by
        refine Real.log_le_log (by positivity) ?_
        linarith [mul_le_mul_of_nonneg_left (inv_anti₀ hx hc.1.le) hp]
      change f (x + a) - f x ≤ a * Real.log (1 + p 0 * x⁻¹)
      rw [hslope, hlog_c]
      exact mul_le_mul_of_nonneg_left hlog_le ha

/-- **Asymptotic limit of interior loss at $\infty$**: for $n = m + 2 \ge 3$ ($m \ge 1$) and
nonnegative arguments $p_1, \dots, p_{n-1} \ge 0$,
$\lim_{x \to \infty} \Lint(p_1, \dots, p_{n-1}, x) = -\Lint(p_1, \dots, p_{n-1})$. -/
theorem tendsto_tupleInteriorLoss_snoc_atTop {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    Tendsto (fun x : ℝ ↦ tupleInteriorLoss (m + 2) (Fin.snoc p x))
      atTop (𝓝 (-tupleInteriorLoss (m + 1) p)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    let p₀ : Fin 1 → ℝ := fun i ↦ p i.castSucc
    let a : ℝ := p (Fin.last 1)
    have hp_eq : p = Fin.snoc p₀ a := (Fin.snoc_init_self p).symm
    have hfun : (fun x : ℝ ↦ tupleInteriorLoss 3 (Fin.snoc p x)) =
        fun x : ℝ ↦ (tupleInteriorLoss 2 (Fin.snoc p₀ (x + a)) -
          tupleInteriorLoss 2 (Fin.snoc p₀ x)) -
          tupleInteriorLoss 2 p := by
      ext x
      rw [hp_eq, tupleInteriorLoss_snoc_snoc le_rfl p₀ a x]
    rw [hfun, show -tupleInteriorLoss 2 p = 0 - tupleInteriorLoss 2 p by ring]
    exact (tendsto_tupleInteriorLoss_two_shift_sub_atTop p₀ (hp 0) a (hp 1)).sub
      tendsto_const_nhds
  | succ m hm ih =>
    let p₀ : Fin (m + 1) → ℝ := fun i ↦ p i.castSucc
    let a : ℝ := p (Fin.last (m + 1))
    have hp_eq : p = Fin.snoc p₀ a := (Fin.snoc_init_self p).symm
    have hp₀ : ∀ i, 0 ≤ p₀ i := fun i ↦ hp i.castSucc
    have hlim := ih hp₀
    have hlim_shift : Tendsto (fun x : ℝ ↦ tupleInteriorLoss (m + 2) (Fin.snoc p₀ (x + a)))
        atTop (𝓝 (-tupleInteriorLoss (m + 1) p₀)) :=
      hlim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hdiff : Tendsto (fun x : ℝ ↦
        tupleInteriorLoss (m + 2) (Fin.snoc p₀ (x + a)) -
          tupleInteriorLoss (m + 2) (Fin.snoc p₀ x))
        atTop (𝓝 0) := by
      simpa using hlim_shift.sub hlim
    have hfun : (fun x : ℝ ↦ tupleInteriorLoss (m + 3) (Fin.snoc p x)) =
        fun x : ℝ ↦ (tupleInteriorLoss (m + 2) (Fin.snoc p₀ (x + a)) -
          tupleInteriorLoss (m + 2) (Fin.snoc p₀ x)) -
          tupleInteriorLoss (m + 2) p := by
      ext x
      rw [hp_eq, tupleInteriorLoss_snoc_snoc (by omega) p₀ a x]
    rw [hfun, show -tupleInteriorLoss (m + 2) p = 0 - tupleInteriorLoss (m + 2) p by ring]
    exact hdiff.sub tendsto_const_nhds

/-- **Asymptotic magnitude limit of interior loss at $\infty$ (Lemma 10)**:
for $n = m + 2 \ge 3$ ($m \ge 1$) and nonnegative arguments $p_1, \dots, p_{n-1} \ge 0$,
$\lim_{x \to \infty} |\Lint(p_1, \dots, p_{n-1}, x)| = |\Lint(p_1, \dots, p_{n-1})|$. -/
theorem tendsto_abs_tupleInteriorLoss_snoc_atTop {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    Tendsto (fun x : ℝ ↦ |tupleInteriorLoss (m + 2) (Fin.snoc p x)|)
      atTop (𝓝 |tupleInteriorLoss (m + 1) p|) := by
  simpa only [abs_neg] using (tendsto_tupleInteriorLoss_snoc_atTop hm hp).abs

/-- **Divergence of $\Lint(p_1, x)$ as $x \to \infty$ for $n = 2$**:
for $n = 2$ and $p_1 > 0$, $\Lint(p_1) = 0$ whereas $\lim_{x \to \infty} \Lint(p_1, x) = +\infty$,
confirming that Lemma 10 requires $n \ge 3$. -/
theorem tendsto_tupleInteriorLoss_two_atTop {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    Tendsto (fun x : ℝ ↦ tupleInteriorLoss 2 (Fin.snoc p x)) atTop atTop := by
  have hlower : Tendsto (fun x : ℝ ↦ p 0 * Real.log x - p 0 * Real.log (p 0)) atTop atTop :=
    (Real.tendsto_log_atTop.const_mul_atTop hp).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [tupleInteriorLoss_two_snoc]
  have hlog : Real.log x ≤ Real.log (x + p 0) :=
    Real.log_le_log hx (by linarith)
  have hmul : (x + p 0) * Real.log x ≤ (x + p 0) * Real.log (x + p 0) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  linarith

end LimitAtInfinityAndMagnitude

end Papers.arxiv_2305_07554
