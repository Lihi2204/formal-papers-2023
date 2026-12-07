module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2302_09013.QueryModel

/-!
# Concentration Bounds, U-Statistics, and `SampleAlg` Combinators

Reusable finite-PMF probabilistic concentration tools, order-2 U-statistic variance bounds, and
sequential / majority-vote combinators for `SampleAlg` supporting the uniformity and mean testing
algorithms in Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids with Subcube
Conditioning"* (`arXiv:2302.09013v2`), Sections 2, 5, and Appendix A:

- **Finite i.i.d. expectation identities**: `expectPMF_iidPMF_prod`,
  `expectPMF_iidPMF_eq_resample`, `expectPMF_iidPMF_single`, and `expectPMF_iidPMF_pair_ne`.
- **Symmetric order-2 U-statistics**: `uStat`, `expectPMF_uStat`, and Hoeffding's variance bound
  `variance_uStat_le`.
- **Finite-PMF tail inequalities**: Markov (`probEvent_le_expectPMF_div_of_nonneg`), Chebyshev
  (`probEvent_chebyshev_le`), and upper/lower multiplicative Chernoff bounds
  (`probEvent_iidPMF_count_ge_two_mul_le`, `probEvent_iidPMF_count_le_half_mul_le`).
- **`SampleAlg` control combinators**: `SampleAlg.bindBool`, `SampleAlg.andThen`,
  `SampleAlg.allFin`, `SampleAlg.seqRuns`, and majority amplification `SampleAlg.majorityVote`.

## Main declarations

- `Papers.arxiv_2302_09013.expectPMF_iidPMF_prod`,
  `Papers.arxiv_2302_09013.expectPMF_iidPMF_eq_resample`,
  `Papers.arxiv_2302_09013.expectPMF_iidPMF_single`,
  `Papers.arxiv_2302_09013.expectPMF_iidPMF_pair_ne`
- `Papers.arxiv_2302_09013.uStat`, `Papers.arxiv_2302_09013.expectPMF_uStat`,
  `Papers.arxiv_2302_09013.variance_uStat_le`
- `Papers.arxiv_2302_09013.probEvent_le_expectPMF_div_of_nonneg`,
  `Papers.arxiv_2302_09013.probEvent_chebyshev_le`,
  `Papers.arxiv_2302_09013.probEvent_iidPMF_count_ge_two_mul_le`,
  `Papers.arxiv_2302_09013.probEvent_iidPMF_count_le_half_mul_le`
- `Papers.arxiv_2302_09013.majorityBool`, `Papers.arxiv_2302_09013.SampleAlg.bindBool`,
  `Papers.arxiv_2302_09013.SampleAlg.andThen`, `Papers.arxiv_2302_09013.SampleAlg.allFin`,
  `Papers.arxiv_2302_09013.SampleAlg.seqRuns`,
  `Papers.arxiv_2302_09013.SampleAlg.majorityVote`

## Source correspondence

- Section 5 (`main.tex:1395-1464`): batch U-statistics, Chernoff bounds for `\textsc{CoarseTest}`,
  and majority amplification combinators for `\textsc{ProjectedTestMean}`.
- Section 2 (`main.tex:442-482`) and Appendix A (`main.tex:1578-1624`): generic Markov,
  Chebyshev, and majority-amplification inequalities used across the main tester and subroutines.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Finite i.i.d. product expectations -/

section IIDExpectations

private def finCons {N : ℕ} {α : Type*} (x : α) (ys : Fin N → α) : Fin (N + 1) → α :=
  @Fin.cons N (fun _ ↦ α) x ys

lemma expectPMF_iidPMF_prod {α : Type*} [Fintype α] (N : ℕ) (p : PMF α)
    (g : Fin N → α → ℝ) :
    expectPMF (iidPMF N p) (fun xs ↦ ∏ r : Fin N, g r (xs r)) =
      ∏ r : Fin N, expectPMF p (g r) := by
  induction N with
  | zero =>
    rw [iidPMF_zero, expectPMF_def, Fin.prod_univ_zero, Fintype.sum_eq_single Fin.elim0]
    · simp [PMF.toProbDist_apply]
    · intro x hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
  | succ N ih =>
    rw [iidPMF_succ, expectPMF_bind, Fin.prod_univ_succ]
    simp_rw [expectPMF_map]
    have hstep (x : α) :
        expectPMF (iidPMF N p) (fun ys : Fin N → α ↦ ∏ r : Fin (N + 1), g r (finCons x ys r)) =
          g 0 x * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y) := by
      have hfn :
          (fun ys : Fin N → α ↦ ∏ r : Fin (N + 1), g r (finCons x ys r)) =
            fun ys : Fin N → α ↦ g 0 x * ∏ r : Fin N, g r.succ (ys r) := by
        ext ys
        rw [Fin.prod_univ_succ]
        simp only [finCons, Fin.cons_zero, Fin.cons_succ]
      rw [hfn, expectPMF_const_mul, ih (fun r ↦ g r.succ)]
    have hstep' (x : α) :
        expectPMF (iidPMF N p)
          (fun ys : Fin N → α ↦ ∏ r : Fin (N + 1), g r ((@Fin.cons N (fun _ ↦ α) x ys) r)) =
          g 0 x * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y) := hstep x
    have hstep'' :
        (fun x ↦ expectPMF (iidPMF N p) (fun ys ↦ ∏ r : Fin (N + 1), g r (Fin.cons x ys r))) =
          (fun x ↦ g 0 x * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y)) := by
      ext x; exact hstep' x
    simp_rw [hstep'']
    rw [expectPMF_def]
    calc ∑ x : α, p.toProbDist x * (g 0 x * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y))
        = ∑ x : α, (p.toProbDist x * g 0 x) * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y) := by
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x : α, p.toProbDist x * g 0 x) * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y) :=
          (Finset.sum_mul _ _ _).symm
      _ = expectPMF p (g 0) * ∏ r : Fin N, expectPMF p (fun y ↦ g r.succ y) := by
          rw [← expectPMF_def]

lemma expectPMF_iidPMF_eq_resample {α : Type*} [Fintype α] :
    ∀ {N : ℕ} (p : PMF α) (w : Fin N) (φ : (Fin N → α) → ℝ),
      expectPMF (iidPMF N p) φ =
        expectPMF (iidPMF N p) (fun xs ↦ expectPMF p (fun y ↦ φ (Function.update xs w y)))
  | 0, _, w, _ => w.elim0
  | N + 1, p, w, φ => by
    refine Fin.cases ?_ ?_ w
    · rw [iidPMF_succ, expectPMF_bind, expectPMF_bind]
      simp_rw [expectPMF_map]
      have hlhs :
          expectPMF p (fun x ↦ expectPMF (iidPMF N p) (fun zs ↦ φ (finCons x zs))) =
            expectPMF (iidPMF N p) (fun zs ↦ expectPMF p (fun x ↦ φ (finCons x zs))) := by
        simp only [expectPMF_def, Finset.mul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun zs _ ↦
          Finset.sum_congr rfl fun x _ ↦ by ring)
      have hrhs :
          expectPMF p (fun x ↦ expectPMF (iidPMF N p) (fun zs ↦
              expectPMF p (fun y ↦ φ (Function.update (finCons x zs) 0 y)))) =
            expectPMF (iidPMF N p) (fun zs ↦ expectPMF p (fun y ↦ φ (finCons y zs))) := by
        have hupd (x : α) (zs : Fin N → α) (y : α) :
            Function.update (finCons x zs) (0 : Fin (N + 1)) y = finCons y zs := by
          ext r
          refine Fin.cases rfl (fun j ↦ ?_) r
          simp [finCons]
        have hinner (x : α) (zs : Fin N → α) :
            expectPMF p (fun y ↦ φ (Function.update (finCons x zs) (0 : Fin (N + 1)) y)) =
              expectPMF p (fun y ↦ φ (finCons y zs)) := by
          refine congrArg (expectPMF p) (funext fun y ↦ ?_)
          rw [hupd]
        simp_rw [hinner, expectPMF_const]
      change expectPMF p (fun x ↦ expectPMF (iidPMF N p) (fun zs ↦ φ (finCons x zs))) =
        expectPMF p (fun x ↦ expectPMF (iidPMF N p) (fun zs ↦
          expectPMF p (fun y ↦ φ (Function.update (finCons x zs) 0 y))))
      rw [hlhs, hrhs]
    · intro w'
      rw [iidPMF_succ, expectPMF_bind, expectPMF_bind]
      simp_rw [expectPMF_map]
      refine congrArg (expectPMF p) (funext fun x ↦ ?_)
      have hupd (zs : Fin N → α) (y : α) :
          Function.update (finCons x zs) w'.succ y =
            finCons x (Function.update zs w' y) := by
        ext r
        refine Fin.cases (by simp [finCons, Function.update_of_ne (Fin.succ_ne_zero w').symm])
          (fun j ↦ ?_) r
        by_cases hj : j = w'
        · subst hj; simp [finCons]
        · simp [finCons, Function.update_of_ne (Fin.succ_inj.ne.mpr hj),
            Function.update_of_ne hj]
      have hinner (zs : Fin N → α) :
          expectPMF p (fun y ↦ φ (Function.update (finCons x zs) w'.succ y)) =
            expectPMF p (fun y ↦ φ (finCons x (Function.update zs w' y))) := by
        refine congrArg (expectPMF p) (funext fun y ↦ ?_)
        rw [hupd]
      change expectPMF (iidPMF N p) (fun zs ↦ φ (finCons x zs)) =
        expectPMF (iidPMF N p) (fun zs ↦
          expectPMF p (fun y ↦ φ (Function.update (finCons x zs) w'.succ y)))
      simp_rw [hinner]
      exact expectPMF_iidPMF_eq_resample p w' (fun zs ↦ φ (finCons x zs))

lemma expectPMF_iidPMF_single {α : Type*} [Fintype α] {N : ℕ} (p : PMF α)
    (u : Fin N) (f : α → ℝ) :
    expectPMF (iidPMF N p) (fun xs ↦ f (xs u)) = expectPMF p f := by
  rw [expectPMF_iidPMF_eq_resample p u]
  simp

lemma expectPMF_iidPMF_pair_ne {α : Type*} [Fintype α] {N : ℕ} (p : PMF α)
    {u v : Fin N} (huv : u ≠ v) (K : α → α → ℝ) :
    expectPMF (iidPMF N p) (fun xs ↦ K (xs u) (xs v)) =
      expectPMF p (fun x ↦ expectPMF p (K x)) := by
  rw [expectPMF_iidPMF_eq_resample p v]
  have h1 (xs : Fin N → α) :
      expectPMF p (fun y ↦ K (Function.update xs v y u) (Function.update xs v y v)) =
        expectPMF p (fun y ↦ K (xs u) y) := by simp [huv]
  simp_rw [h1]
  rw [expectPMF_iidPMF_eq_resample p u]
  simp

private lemma expectPMF_iidPMF_mul_eq_zero {α : Type*} [Fintype α] {N : ℕ}
    (p : PMF α) (w : Fin N) (f : (Fin N → α) → ℝ) (g : (Fin N → α) → α → ℝ)
    (hf : ∀ xs y, f (Function.update xs w y) = f xs)
    (hg : ∀ xs y, g (Function.update xs w y) = g xs)
    (hzero : ∀ xs, expectPMF p (g xs) = 0) :
    expectPMF (iidPMF N p) (fun xs ↦ f xs * g xs (xs w)) = 0 := by
  rw [expectPMF_iidPMF_eq_resample p w]
  have h0 (xs : Fin N → α) :
      expectPMF p (fun y ↦ f (Function.update xs w y) *
        g (Function.update xs w y) (Function.update xs w y w)) = 0 := by
    have hpt : (fun y ↦ f (Function.update xs w y) *
        g (Function.update xs w y) (Function.update xs w y w)) = fun y ↦ f xs * g xs y := by
      ext y; rw [hf xs y, hg xs y, Function.update_self]
    rw [hpt, expectPMF_const_mul, hzero xs, mul_zero]
  simp_rw [h0, expectPMF_const]

end IIDExpectations

/-! ### 2. Symmetric order-2 U-statistics and Hoeffding variance bound -/

section UStatistics

/-- Symmetric order-2 U-statistic `uStat K xs` on `N` samples. -/
noncomputable def uStat {α : Type*} {N : ℕ} (K : α → α → ℝ) (xs : Fin N → α) : ℝ :=
  (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ a < b), K (xs a) (xs b)

lemma uStat_def {α : Type*} {N : ℕ} (K : α → α → ℝ) (xs : Fin N → α) :
    uStat K xs = (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
      ∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ a < b), K (xs a) (xs b) := by rfl

private lemma sum_offDiag_eq_sum_filter {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ q ∈ (univ : Finset (Fin N)).offDiag, f q.1 q.2 =
      ∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ a ≠ b), f a b := by
  rw [Finset.sum_sigma' (s := (univ : Finset (Fin N)))
    (t := fun a ↦ univ.filter (fun b ↦ a ≠ b))]
  refine Finset.sum_bij (fun q _ ↦ ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hq; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq; simp [hq]
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
  · intro ⟨a, b⟩ hq; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hq; exact ⟨(a, b), by simp [hq], rfl⟩
  · intro _ _; rfl

private lemma two_mul_sum_lt_eq_sum_offDiag {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    2 * ∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ a < b), f a b =
      ∑ q ∈ (univ : Finset (Fin N)).offDiag, f q.1 q.2 := by
  have h1 : (∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ a < b), f a b) =
      ∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ b < a), f a b := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hp ⊢; exact hp
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
    · intro ⟨a, b⟩ hq; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hq; exact ⟨⟨b, a⟩, by simp [hq], rfl⟩
    · intro ⟨a, b⟩ _; exact hf a b
  have hadd : 2 * ∑ a : Fin N, ∑ b ∈ univ.filter (fun b ↦ a < b), f a b =
      ∑ a : Fin N, (∑ b ∈ univ.filter (fun b ↦ a < b), f a b +
        ∑ b ∈ univ.filter (fun b ↦ b < a), f a b) := by
    rw [Finset.sum_add_distrib, ← h1]; ring
  rw [hadd, sum_offDiag_eq_sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hne : (univ : Finset (Fin N)).filter (fun b ↦ a ≠ b) =
      (univ.filter (fun b ↦ a < b)) ∪ (univ.filter (fun b ↦ b < a)) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (univ.filter (fun b : Fin N ↦ a < b))
      (univ.filter (fun b : Fin N ↦ b < a)) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hne, Finset.sum_union hdisj]

/-- Expectation of `uStat K` under `iidPMF N p` for `2 ≤ N`. -/
lemma expectPMF_uStat {α : Type*} [Fintype α] {N : ℕ} (hN : 2 ≤ N) (p : PMF α)
    (K : α → α → ℝ) (hK : ∀ x y, K x y = K y x) :
    expectPMF (iidPMF N p) (uStat K) = expectPMF p (fun x ↦ expectPMF p (K x)) := by
  have hrew : uStat (N := N) K = fun xs ↦
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ q ∈ (univ : Finset (Fin N)).offDiag, K (xs q.1) (xs q.2) := by
    ext xs
    rw [uStat_def, ← two_mul_sum_lt_eq_sum_offDiag (fun a b ↦ K (xs a) (xs b)) (fun _ _ ↦ hK _ _)]
    ring
  rw [hrew, expectPMF_const_mul]
  have hsum : expectPMF (iidPMF N p)
      (fun xs ↦ ∑ q ∈ (univ : Finset (Fin N)).offDiag, K (xs q.1) (xs q.2)) =
      ∑ q ∈ (univ : Finset (Fin N)).offDiag, expectPMF (iidPMF N p)
        (fun xs ↦ K (xs q.1) (xs q.2)) := by
    simp_rw [expectPMF_def, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum]
  have hterm : ∀ q ∈ (univ : Finset (Fin N)).offDiag,
      expectPMF (iidPMF N p) (fun xs ↦ K (xs q.1) (xs q.2)) =
        expectPMF p (fun x ↦ expectPMF p (K x)) :=
    fun q hq ↦ expectPMF_iidPMF_pair_ne p (Finset.mem_offDiag.mp hq).2.2 K
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hcard : ((N * N - N : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self N), Nat.cast_mul]; ring
  rw [hcard]; field_simp [hN0, hN1]

/-- Hoeffding variance bound for a symmetric order-2 U-statistic `uStat K` under `iidPMF N p`. -/
lemma variance_uStat_le {α : Type*} [Fintype α] {N : ℕ} (hN : 2 ≤ N)
    (p : PMF α) (K : α → α → ℝ) (hK : ∀ x y, K x y = K y x) :
    expectPMF (iidPMF N p)
        (fun xs ↦ (uStat K xs - expectPMF p (fun x ↦ expectPMF p (K x))) ^ 2) ≤
      (4 / (N : ℝ)) * expectPMF p (fun x ↦ (expectPMF p (K x) -
          expectPMF p (fun x ↦ expectPMF p (K x))) ^ 2) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          expectPMF p (fun x ↦ expectPMF p (fun y ↦
            (K x y - expectPMF p (K x) - expectPMF p (K y) +
              expectPMF p (fun x ↦ expectPMF p (K x))) ^ 2)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, (Nat.sub_add_cancel hN).symm⟩
  let μ := expectPMF p (fun x ↦ expectPMF p (K x))
  let K₁ : α → ℝ := fun x ↦ expectPMF p (K x)
  let h₁ : α → ℝ := fun x ↦ K₁ x - μ
  let h₂ : α → α → ℝ := fun x y ↦ K x y - K₁ x - K₁ y + μ
  have hh₁_zero : expectPMF p h₁ = 0 := by
    change expectPMF p (fun x ↦ K₁ x - μ) = 0; rw [expectPMF_sub, expectPMF_const, sub_self]
  have hh₂_sym : ∀ x y, h₂ x y = h₂ y x := fun x y ↦ by dsimp [h₂]; rw [hK x y]; ring
  have hh₂_zero (x : α) : expectPMF p (h₂ x) = 0 := by
    have hpt : h₂ x = fun y ↦ (K x y - K₁ x) - (K₁ y - μ) := by ext y; dsimp [h₂]; ring
    rw [hpt, expectPMF_sub, expectPMF_sub, expectPMF_const, expectPMF_sub, expectPMF_const]
    change K₁ x - K₁ x - (μ - μ) = 0; ring
  have hN0 : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hN1 : ((M + 2 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
  have hcard_off : ((univ : Finset (Fin (M + 2))).offDiag.card : ℝ) =
      ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
  have hdec (xs : Fin (M + 2) → α) :
      uStat K xs - μ = (2 / ((M + 2 : ℕ) : ℝ)) * ∑ a : Fin (M + 2), h₁ (xs a) +
        (1 / (((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1))) *
          ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, h₂ (xs q.1) (xs q.2) := by
    have hs1 : ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K₁ (xs q.1) =
        (((M + 2 : ℕ) : ℝ) - 1) * ∑ a : Fin (M + 2), K₁ (xs a) := by
      rw [sum_offDiag_eq_sum_filter (fun a _ ↦ K₁ (xs a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have heq : univ.filter (fun b : Fin (M + 2) ↦ a ≠ b) = univ.erase a := by
        ext b; simp [ne_comm]
      rw [heq, Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Fintype.card_fin]
      have hsub : ((M + 2 - 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]
    have hs2 : ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K₁ (xs q.2) =
        ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K₁ (xs q.1) :=
      Finset.sum_bij (fun q _ ↦ (q.2, q.1))
        (fun q hq ↦ by
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq ↦ ⟨(q.2, q.1), by
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum_h₂ : ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, h₂ (xs q.1) (xs q.2) =
        ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K (xs q.1) (xs q.2) -
          2 * (((M + 2 : ℕ) : ℝ) - 1) * ∑ a : Fin (M + 2), K₁ (xs a) +
          ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) * μ := by
      have hsub : ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, h₂ (xs q.1) (xs q.2) =
          ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K (xs q.1) (xs q.2) -
          (∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K₁ (xs q.1) +
           ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K₁ (xs q.2)) +
          ∑ _q ∈ (univ : Finset (Fin (M + 2))).offDiag, μ := by
        calc _ = ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag,
                (K (xs q.1) (xs q.2) - (K₁ (xs q.1) + K₁ (xs q.2)) + μ) :=
              Finset.sum_congr rfl fun q _ ↦ by dsimp [h₂]; ring
          _ = ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K (xs q.1) (xs q.2) -
                ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, (K₁ (xs q.1) + K₁ (xs q.2)) +
                ∑ _q ∈ (univ : Finset (Fin (M + 2))).offDiag, μ := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [Finset.sum_add_distrib]
      rw [hsub, hs2, hs1, Finset.sum_const, nsmul_eq_mul, hcard_off]; ring
    have hsum_h₁ : ∑ a : Fin (M + 2), h₁ (xs a) =
        ∑ a : Fin (M + 2), K₁ (xs a) - ((M + 2 : ℕ) : ℝ) * μ := by
      simp_rw [h₁, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hu_rew : uStat K xs = (1 / (((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1))) *
        ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, K (xs q.1) (xs q.2) := by
      rw [uStat_def, ← two_mul_sum_lt_eq_sum_offDiag (fun a b ↦ K (xs a) (xs b)) (fun _ _ ↦ hK _ _)]
      ring
    rw [hu_rew, hsum_h₂, hsum_h₁]; field_simp [hN0, hN1]; ring
  let A : (Fin (M + 2) → α) → ℝ := fun xs ↦ ∑ a : Fin (M + 2), h₁ (xs a)
  let B : (Fin (M + 2) → α) → ℝ := fun xs ↦
    ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag, h₂ (xs q.1) (xs q.2)
  have hsq_exp : expectPMF (iidPMF (M + 2) p) (fun xs ↦ (uStat K xs - μ) ^ 2) =
      (4 / (((M + 2 : ℕ) : ℝ) ^ 2)) * expectPMF (iidPMF (M + 2) p) (fun xs ↦ (A xs) ^ 2) +
      (4 / (((M + 2 : ℕ) : ℝ) ^ 2 * (((M + 2 : ℕ) : ℝ) - 1))) *
        expectPMF (iidPMF (M + 2) p) (fun xs ↦ A xs * B xs) +
      (1 / ((((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1)) ^ 2)) *
        expectPMF (iidPMF (M + 2) p) (fun xs ↦ (B xs) ^ 2) := by
    have hpt : (fun xs ↦ (uStat K xs - μ) ^ 2) = fun xs ↦
        (4 / (((M + 2 : ℕ) : ℝ) ^ 2)) * (A xs) ^ 2 +
        (4 / (((M + 2 : ℕ) : ℝ) ^ 2 * (((M + 2 : ℕ) : ℝ) - 1))) * (A xs * B xs) +
        (1 / ((((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1)) ^ 2)) * (B xs) ^ 2 := by
      ext xs; rw [hdec xs]
      change (2 / ((M + 2 : ℕ) : ℝ) * A xs +
        1 / (((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1)) * B xs) ^ 2 = _
      field_simp [hN0, hN1]; ring
    rw [hpt, expectPMF_add, expectPMF_add, expectPMF_const_mul, expectPMF_const_mul,
      expectPMF_const_mul]
  have hA_sq : expectPMF (iidPMF (M + 2) p) (fun xs ↦ (A xs) ^ 2) =
      ((M + 2 : ℕ) : ℝ) * expectPMF p (fun x ↦ (h₁ x) ^ 2) := by
    have hexp (xs : Fin (M + 2) → α) : (A xs) ^ 2 =
        ∑ a : Fin (M + 2), ∑ b : Fin (M + 2), h₁ (xs a) * h₁ (xs b) := by
      dsimp [A]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [expectPMF_def]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (a : Fin (M + 2)) : ∑ xs : Fin (M + 2) → α, ∑ b : Fin (M + 2),
        (iidPMF (M + 2) p).toProbDist xs * (h₁ (xs a) * h₁ (xs b)) =
        expectPMF p (fun x ↦ (h₁ x) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · simp_rw [← expectPMF_def]
        have heq : (fun xs : Fin (M + 2) → α ↦ h₁ (xs a) * h₁ (xs a)) =
            fun xs ↦ (h₁ (xs a)) ^ 2 := by ext xs; ring
        rw [heq]; exact expectPMF_iidPMF_single p a (fun x ↦ (h₁ x) ^ 2)
      · intro b _ hba; rw [← expectPMF_def]
        exact expectPMF_iidPMF_mul_eq_zero p b (fun xs ↦ h₁ (xs a)) (fun _ ↦ h₁)
          (fun _ _ ↦ by rw [Function.update_of_ne hba.symm]) (fun _ _ ↦ rfl) (fun _ ↦ hh₁_zero)
      · intro ha; exact absurd (mem_univ a) ha
    calc _ = ∑ _a : Fin (M + 2), expectPMF p (fun x ↦ (h₁ x) ^ 2) :=
          Finset.sum_congr rfl fun a _ ↦ hrow a
      _ = ((M + 2 : ℕ) : ℝ) * expectPMF p (fun x ↦ (h₁ x) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAB_zero : expectPMF (iidPMF (M + 2) p) (fun xs ↦ A xs * B xs) = 0 := by
    have hexp (xs : Fin (M + 2) → α) : A xs * B xs =
        ∑ a : Fin (M + 2), ∑ q ∈ (univ : Finset (Fin (M + 2))).offDiag,
          h₁ (xs a) * h₂ (xs q.1) (xs q.2) := by
      dsimp [A, B]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp, expectPMF_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    rw [← expectPMF_def]
    by_cases ha1 : a = q.1
    · rw [ha1]
      exact expectPMF_iidPMF_mul_eq_zero p q.2 (fun xs ↦ h₁ (xs q.1)) (fun xs ↦ h₂ (xs q.1))
        (fun _ _ ↦ by simp [hqne]) (fun _ _ ↦ by ext; simp [hqne]) (fun xs ↦ hh₂_zero (xs q.1))
    · by_cases ha2 : a = q.2
      · rw [ha2]
        have hrew : (fun xs : Fin (M + 2) → α ↦ h₁ (xs q.2) * h₂ (xs q.1) (xs q.2)) =
            fun xs ↦ h₁ (xs q.2) * h₂ (xs q.2) (xs q.1) := by ext xs; rw [hh₂_sym]
        rw [hrew]
        exact expectPMF_iidPMF_mul_eq_zero p q.1 (fun xs ↦ h₁ (xs q.2)) (fun xs ↦ h₂ (xs q.2))
          (fun _ _ ↦ by simp [hqne.symm]) (fun _ _ ↦ by ext; simp [hqne.symm])
          (fun xs ↦ hh₂_zero (xs q.2))
      · have hrew : (fun xs : Fin (M + 2) → α ↦ h₁ (xs a) * h₂ (xs q.1) (xs q.2)) =
            fun xs ↦ h₂ (xs q.1) (xs q.2) * h₁ (xs a) := by ext xs; ring
        rw [hrew]
        exact expectPMF_iidPMF_mul_eq_zero p a (fun xs ↦ h₂ (xs q.1) (xs q.2)) (fun _ ↦ h₁)
          (fun _ _ ↦ by simp [Ne.symm ha1, Ne.symm ha2]) (fun _ _ ↦ rfl) (fun _ ↦ hh₁_zero)
  have hB_sq : expectPMF (iidPMF (M + 2) p) (fun xs ↦ (B xs) ^ 2) =
      2 * ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) *
        expectPMF p (fun x ↦ expectPMF p (fun y ↦ (h₂ x y) ^ 2)) := by
    have hexp (xs : Fin (M + 2) → α) : (B xs) ^ 2 =
        ∑ q₁ ∈ (univ : Finset (Fin (M + 2))).offDiag,
          ∑ q₂ ∈ (univ : Finset (Fin (M + 2))).offDiag,
            h₂ (xs q₁.1) (xs q₁.2) * h₂ (xs q₂.1) (xs q₂.2) := by
      dsimp [B]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.mul_sum _ _ _
    rw [expectPMF_def]
    simp_rw [hexp, Finset.mul_sum]
    have hswap : ∑ xs : Fin (M + 2) → α, ∑ q₁ ∈ (univ : Finset (Fin (M + 2))).offDiag,
          ∑ q₂ ∈ (univ : Finset (Fin (M + 2))).offDiag,
            (iidPMF (M + 2) p).toProbDist xs * (h₂ (xs q₁.1) (xs q₁.2) * h₂ (xs q₂.1) (xs q₂.2)) =
        ∑ q₁ ∈ (univ : Finset (Fin (M + 2))).offDiag,
          ∑ q₂ ∈ (univ : Finset (Fin (M + 2))).offDiag,
            expectPMF (iidPMF (M + 2) p)
              (fun xs ↦ h₂ (xs q₁.1) (xs q₁.2) * h₂ (xs q₂.1) (xs q₂.2)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ ↦ (expectPMF_def _ _).symm
    rw [hswap]
    have hrow : ∀ q₁ ∈ (univ : Finset (Fin (M + 2))).offDiag,
        ∑ q₂ ∈ (univ : Finset (Fin (M + 2))).offDiag,
          expectPMF (iidPMF (M + 2) p) (fun xs ↦ h₂ (xs q₁.1) (xs q₁.2) * h₂ (xs q₂.1) (xs q₂.2)) =
        2 * expectPMF p (fun x ↦ expectPMF p (fun y ↦ (h₂ x y) ^ 2)) := by
      intro q₁ hq₁
      have hq₁ne : q₁.1 ≠ q₁.2 := (Finset.mem_offDiag.mp hq₁).2.2
      let S₂ : Finset (Fin (M + 2) × Fin (M + 2)) := {q₁, (q₁.2, q₁.1)}
      have hS₂sub : S₂ ⊆ (univ : Finset (Fin (M + 2))).offDiag := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hq₁
        · rw [Finset.mem_singleton.mp hq']; simp [hq₁ne.symm]
      have hsplit : ∑ q₂ ∈ (univ : Finset (Fin (M + 2))).offDiag,
          expectPMF (iidPMF (M + 2) p) (fun xs ↦ h₂ (xs q₁.1) (xs q₁.2) * h₂ (xs q₂.1) (xs q₂.2)) =
          expectPMF (iidPMF (M + 2) p) (fun xs ↦ (h₂ (xs q₁.1) (xs q₁.2)) ^ 2) +
          expectPMF (iidPMF (M + 2) p) (fun xs ↦ (h₂ (xs q₁.1) (xs q₁.2)) ^ 2) := by
        rw [← Finset.sum_subset hS₂sub]
        · have hneq : q₁ ≠ (q₁.2, q₁.1) := fun heq ↦ hq₁ne (congrArg Prod.fst heq)
          rw [Finset.sum_pair hneq]; congr 1
          · exact congrArg (expectPMF _) (funext fun xs ↦ (sq _).symm)
          · exact congrArg (expectPMF _) (funext fun xs ↦ by rw [hh₂_sym (xs q₁.2) (xs q₁.1), sq])
        · intro q₂ hq₂ hnotS₂
          have hq₂ne : q₂.1 ≠ q₂.2 := (Finset.mem_offDiag.mp hq₂).2.2
          have hzero_pair (u v c d : Fin (M + 2)) (huv : u ≠ v) (hvc : v ≠ c) (hvd : v ≠ d) :
              expectPMF (iidPMF (M + 2) p) (fun xs ↦ h₂ (xs u) (xs v) * h₂ (xs c) (xs d)) = 0 := by
            have hrew : (fun xs : Fin (M + 2) → α ↦ h₂ (xs u) (xs v) * h₂ (xs c) (xs d)) =
                fun xs ↦ h₂ (xs c) (xs d) * h₂ (xs u) (xs v) := by ext xs; ring
            rw [hrew]
            exact expectPMF_iidPMF_mul_eq_zero p v (fun xs ↦ h₂ (xs c) (xs d)) (fun xs ↦ h₂ (xs u))
              (fun _ _ ↦ by simp [hvc.symm, hvd.symm]) (fun _ _ ↦ by ext; simp [huv])
              (fun xs ↦ hh₂_zero (xs u))
          by_cases h2disj : q₁.2 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2
          · exact hzero_pair q₁.1 q₁.2 q₂.1 q₂.2 hq₁ne h2disj.1 h2disj.2
          · by_cases h1disj : q₁.1 ≠ q₂.1 ∧ q₁.1 ≠ q₂.2
            · have hrew : (fun xs : Fin (M + 2) → α ↦
                  h₂ (xs q₁.1) (xs q₁.2) * h₂ (xs q₂.1) (xs q₂.2)) =
                  fun xs ↦ h₂ (xs q₁.2) (xs q₁.1) * h₂ (xs q₂.1) (xs q₂.2) := by
                ext xs; rw [hh₂_sym]
              rw [hrew]
              exact hzero_pair q₁.2 q₁.1 q₂.1 q₂.2 hq₁ne.symm h1disj.1 h1disj.2
            · exfalso
              have h2mem : q₁.2 = q₂.1 ∨ q₁.2 = q₂.2 := by
                by_contra hcon; exact h2disj ⟨fun h ↦ hcon (.inl h), fun h ↦ hcon (.inr h)⟩
              have h1mem : q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 := by
                by_contra hcon; exact h1disj ⟨fun h ↦ hcon (.inl h), fun h ↦ hcon (.inr h)⟩
              rcases h1mem with h1 | h1 <;> rcases h2mem with h2 | h2
              · exact hq₁ne (h1.trans h2.symm)
              · exact hnotS₂ (Finset.mem_insert.mpr (.inl (Prod.ext h1.symm h2.symm)))
              · exact hnotS₂ (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
                  (Prod.ext h2.symm h1.symm))))
              · exact hq₁ne (h1.trans h2.symm)
      rw [hsplit, expectPMF_iidPMF_pair_ne p hq₁ne (fun x y ↦ (h₂ x y) ^ 2)]; ring
    calc _ = ∑ _q₁ ∈ (univ : Finset (Fin (M + 2))).offDiag,
          2 * expectPMF p (fun x ↦ expectPMF p (fun y ↦ (h₂ x y) ^ 2)) := Finset.sum_congr rfl hrow
      _ = 2 * ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) *
            expectPMF p (fun x ↦ expectPMF p (fun y ↦ (h₂ x y) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_off]; ring
  rw [hsq_exp, hA_sq, hAB_zero, hB_sq]
  change (4 / ((M + 2 : ℕ) : ℝ) ^ 2) * (((M + 2 : ℕ) : ℝ) * expectPMF p (fun x ↦ h₁ x ^ 2)) +
      (4 / (((M + 2 : ℕ) : ℝ) ^ 2 * (((M + 2 : ℕ) : ℝ) - 1))) * 0 +
      (1 / ((((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1)) ^ 2)) *
        (2 * ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) *
          expectPMF p (fun x ↦ expectPMF p (fun y ↦ h₂ x y ^ 2))) ≤
      (4 / ((M + 2 : ℕ) : ℝ)) * expectPMF p (fun x ↦ h₁ x ^ 2) +
        (2 / (((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1))) *
          expectPMF p (fun x ↦ expectPMF p (fun y ↦ h₂ x y ^ 2))
  refine le_of_eq ?_
  field_simp [hN0, hN1]
  ring

end UStatistics

/-! ### 3. Markov, Chebyshev, and multiplicative Chernoff bounds -/

section ConcentrationBounds

/-- Markov inequality on a finite `PMF`. -/
lemma probEvent_le_expectPMF_div_of_nonneg {α : Type*} [Fintype α]
    (p : PMF α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a)
    (E : Finset α) (hE : ∀ x ∈ E, a ≤ f x) :
    probEvent p E ≤ expectPMF p f / a := by
  classical
  rw [le_div_iff₀ ha, probEvent_eq_expectPMF, ← mul_comm a, ← expectPMF_const_mul]
  refine expectPMF_mono p fun x ↦ ?_
  by_cases hx : x ∈ E
  · simp [hx, hE x hx]
  · simp [hx, hf x]

/-- Chebyshev's inequality on a finite `PMF`. -/
lemma probEvent_chebyshev_le {α : Type*} [Fintype α]
    (p : PMF α) (f : α → ℝ) (μ : ℝ) {t : ℝ} (ht : 0 < t)
    (E : Finset α) (hE : ∀ x ∈ E, t ≤ |f x - μ|) :
    probEvent p E ≤ expectPMF p (fun x ↦ (f x - μ) ^ 2) / t ^ 2 := by
  refine probEvent_le_expectPMF_div_of_nonneg p (fun x ↦ sq_nonneg _) (sq_pos_of_pos ht) E ?_
  intro x hx; have h1 := hE x hx; nlinarith [abs_nonneg (f x - μ), sq_abs (f x - μ)]

private lemma expectPMF_iidPMF_exp_sum_indicator {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) (ind : α → Bool) (t : ℝ) :
    expectPMF (iidPMF N p)
        (fun xs ↦ Real.exp (t * ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0)) =
      (1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp t - 1)) ^ N := by
  have hrew :
      (fun xs : Fin N → α ↦ Real.exp (t * ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0)) =
        fun xs ↦ ∏ r : Fin N, Real.exp (t * if ind (xs r) then (1 : ℝ) else 0) := by
    ext xs; rw [Finset.mul_sum, Real.exp_sum]
  rw [hrew, expectPMF_iidPMF_prod (N := N) p
    (fun _ x ↦ Real.exp (t * if ind x then (1 : ℝ) else 0))]
  have h1 : ∀ _r : Fin N,
      expectPMF p (fun x ↦ Real.exp (t * if ind x then (1 : ℝ) else 0)) =
        1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp t - 1) := fun _ ↦ by
    have hpt : (fun x : α ↦ Real.exp (t * if ind x then (1 : ℝ) else 0)) =
        fun x ↦ 1 + (Real.exp t - 1) * (if ind x then (1 : ℝ) else 0) := by
      ext x; cases ind x <;> simp
    rw [hpt, expectPMF_add, expectPMF_const, expectPMF_const_mul]; ring
  rw [Finset.prod_congr rfl fun r _ ↦ h1 r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Multiplicative Chernoff upper tail on `iidPMF N p`. -/
lemma probEvent_iidPMF_count_ge_two_mul_le {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) (ind : α → Bool) {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hq : expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) ≤ μ₀) :
    probEvent (iidPMF N p)
      (univ.filter fun xs : Fin N → α ↦
        2 * (N : ℝ) * μ₀ ≤ ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0) ≤
      Real.exp (-(N : ℝ) * μ₀ / 5) := by
  let S : (Fin N → α) → ℝ := fun xs ↦ ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0
  let E := univ.filter fun xs : Fin N → α ↦ 2 * (N : ℝ) * μ₀ ≤ S xs
  have hexp_bound : Real.exp (3 / 5 : ℝ) ≤ 125 / 64 := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hprod : Real.exp (1 / 5 : ℝ) * Real.exp (-1 / 5 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by nlinarith [Real.exp_pos (1 / 5 : ℝ)]
    have h3 : Real.exp (3 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [Real.exp_pos (1 / 5 : ℝ), sq_nonneg (Real.exp (1 / 5 : ℝ))]
  have hmarkov := probEvent_le_expectPMF_div_of_nonneg (iidPMF N p)
    (f := fun xs ↦ Real.exp ((3 / 5 : ℝ) * S xs)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos ((3 / 5 : ℝ) * (2 * (N : ℝ) * μ₀))) E
    (fun xs hxs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hxs).2 (by norm_num)))
  refine hmarkov.trans ?_
  rw [expectPMF_iidPMF_exp_sum_indicator]
  have hexp_ge : 0 ≤ Real.exp (3 / 5 : ℝ) - 1 := by
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 / 5 by norm_num)]
  have hq0 : 0 ≤ expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) :=
    expectPMF_nonneg p fun x ↦ by cases ind x <;> norm_num
  have hpow :
      (1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp (3 / 5 : ℝ) - 1)) ^ N ≤
        Real.exp ((N : ℝ) * (μ₀ * (Real.exp (3 / 5 : ℝ) - 1))) := by
    calc _ ≤ (Real.exp (μ₀ * (Real.exp (3 / 5 : ℝ) - 1))) ^ N :=
          pow_le_pow_left₀ (by nlinarith)
            (le_trans (by nlinarith) (Real.add_one_le_exp (μ₀ * (Real.exp (3 / 5 : ℝ) - 1)))) N
      _ = _ := (Real.exp_nat_mul _ N).symm
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hNμ : 0 ≤ (N : ℝ) * μ₀ := mul_nonneg (Nat.cast_nonneg N) hμ₀
  nlinarith

/-- Multiplicative Chernoff lower tail on `iidPMF N p`. -/
lemma probEvent_iidPMF_count_le_half_mul_le {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) (ind : α → Bool) {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hq : μ₀ ≤ expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0)) :
    probEvent (iidPMF N p)
      (univ.filter fun xs : Fin N → α ↦
        (∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0) ≤ (N : ℝ) * μ₀ / 2) ≤
      Real.exp (-(N : ℝ) * μ₀ / 12) := by
  let S : (Fin N → α) → ℝ := fun xs ↦ ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0
  let E := univ.filter fun xs : Fin N → α ↦ S xs ≤ (N : ℝ) * μ₀ / 2
  have hexp_bound : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  have hmarkov := probEvent_le_expectPMF_div_of_nonneg (iidPMF N p)
    (f := fun xs ↦ Real.exp ((-1 / 2 : ℝ) * S xs)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos ((-1 / 2 : ℝ) * ((N : ℝ) * μ₀ / 2))) E
    (fun xs hxs ↦ Real.exp_le_exp.mpr (by linarith [(Finset.mem_filter.mp hxs).2]))
  refine hmarkov.trans ?_
  rw [expectPMF_iidPMF_exp_sum_indicator]
  have hq1 : expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) ≤ 1 :=
    expectPMF_le_of_le p fun x ↦ by cases ind x <;> norm_num
  have hneg : Real.exp (-1 / 2 : ℝ) - 1 ≤ 0 := by linarith
  have hpow :
      (1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp (-1 / 2 : ℝ) - 1)) ^ N ≤
        Real.exp ((N : ℝ) * (μ₀ * (Real.exp (-1 / 2 : ℝ) - 1))) := by
    calc _ ≤ (Real.exp (μ₀ * (Real.exp (-1 / 2 : ℝ) - 1))) ^ N :=
          pow_le_pow_left₀ (by nlinarith [Real.exp_pos (-1 / 2 : ℝ)])
            (le_trans (by nlinarith) (Real.add_one_le_exp (μ₀ * (Real.exp (-1 / 2 : ℝ) - 1)))) N
      _ = _ := (Real.exp_nat_mul _ N).symm
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hNμ : 0 ≤ (N : ℝ) * μ₀ := mul_nonneg (Nat.cast_nonneg N) hμ₀
  nlinarith

end ConcentrationBounds

/-! ### 4. Majority amplification and `SampleAlg` control combinators -/

section SampleAlgCombinators

/-- Majority aggregator on `2 * r + 1` Boolean outcomes. -/
def majorityBool (r : ℕ) (bs : Fin (2 * r + 1) → Bool) : Bool :=
  decide (r + 1 ≤ (univ.filter (fun t : Fin (2 * r + 1) ↦ bs t = true)).card)

private lemma majorityBool_fail_le_exp (r : ℕ) (q : PMF Bool) (target : Bool)
    (hq : 2 / 3 ≤ q.toProbDist target) :
    probEvent (iidPMF (2 * r + 1) q)
      (univ.filter fun bs : Fin (2 * r + 1) → Bool ↦
        r + 1 ≤ (univ.filter (fun t ↦ bs t ≠ target)).card) ≤
      Real.exp (-(2 * r + 1 : ℝ) / 18) := by
  let K := 2 * r + 1
  let failInd : Bool → Bool := fun b ↦ decide (b ≠ target)
  let S : (Fin K → Bool) → ℝ := fun bs ↦ ∑ t : Fin K, if failInd (bs t) then (1 : ℝ) else 0
  let E := univ.filter fun bs : Fin K → Bool ↦
    r + 1 ≤ (univ.filter (fun t ↦ bs t ≠ target)).card
  let τ : ℝ := 2 * Real.log (4 / 3 : ℝ)
  have hτ_pos : 0 < τ := mul_pos two_pos (Real.log_pos (by norm_num))
  have hexp_half : Real.exp (τ / 2) = 4 / 3 := by
    have h1 : τ / 2 = Real.log (4 / 3 : ℝ) := by dsimp [τ]; ring
    rw [h1, Real.exp_log (by norm_num)]
  have hexp_τ : Real.exp τ = 16 / 9 := by
    have h1 : τ = τ / 2 + τ / 2 := by ring
    rw [h1, Real.exp_add, hexp_half]; norm_num
  have hE_bound : ∀ bs ∈ E, (K : ℝ) / 2 ≤ S bs := by
    intro bs hbs
    have hcard : ((r + 1 : ℕ) : ℝ) ≤ ((univ.filter (fun t : Fin K ↦ bs t ≠ target)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.mem_filter.mp hbs).2
    have hS_eq : S bs = ((univ.filter (fun t : Fin K ↦ bs t ≠ target)).card : ℝ) := by
      dsimp [S, failInd]; simp [Finset.sum_ite]
    rw [hS_eq]; have hK : (K : ℝ) = 2 * (r : ℝ) + 1 := by dsimp [K]; push_cast; ring
    push_cast at hcard; linarith
  have hmarkov := probEvent_le_expectPMF_div_of_nonneg (iidPMF K q)
    (f := fun bs ↦ Real.exp (τ * S bs)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos (τ * ((K : ℝ) / 2))) E
    (fun bs hbs ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE_bound bs hbs) hτ_pos.le))
  refine hmarkov.trans ?_
  rw [expectPMF_iidPMF_exp_sum_indicator]
  have hpf_le : expectPMF q (fun b ↦ if failInd b then (1 : ℝ) else 0) ≤ 1 / 3 := by
    have hpt : (fun b ↦ if failInd b then (1 : ℝ) else 0) =
        fun b ↦ if b = target then (0 : ℝ) else 1 := by ext b; cases b <;> cases target <;> rfl
    have hsum := q.isProbDist_toProbDist.sum_eq_one; rw [Fintype.sum_bool] at hsum
    rw [hpt, expectPMF_def, Fintype.sum_bool]
    cases target
    · simp only [↓reduceIte, mul_zero, Bool.true_eq_false, mul_one, add_zero] at hq ⊢; linarith
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, zero_add] at hq ⊢; linarith
  have hpf_nonneg : 0 ≤ expectPMF q (fun b ↦ if failInd b then (1 : ℝ) else 0) :=
    expectPMF_nonneg q fun b ↦ by cases failInd b <;> norm_num
  have hdenom : Real.exp (τ * ((K : ℝ) / 2)) = (4 / 3 : ℝ) ^ K := by
    have h1 : τ * ((K : ℝ) / 2) = (K : ℝ) * (τ / 2) := by ring
    rw [h1, Real.exp_nat_mul, hexp_half]
  rw [hdenom]
  have hquot :
      (1 + expectPMF q (fun b ↦ if failInd b then (1 : ℝ) else 0) * (Real.exp τ - 1)) ^ K /
          (4 / 3 : ℝ) ^ K ≤ (17 / 18 : ℝ) ^ K := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (div_nonneg (by rw [hexp_τ]; linarith) (by norm_num)) ?_ K
    rw [hexp_τ]; linarith
  refine hquot.trans ?_
  calc (17 / 18 : ℝ) ^ K ≤ (Real.exp (-1 / 18 : ℝ)) ^ K :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 18 : ℝ)]) K
    _ = Real.exp (-(2 * r + 1 : ℝ) / 18) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [K]; push_cast; ring

lemma majorityBool_iidPMF_true_ge (r : ℕ) (q : PMF Bool) (hq : 2 / 3 ≤ q.toProbDist true) :
    1 - Real.exp (-(2 * r + 1 : ℝ) / 18) ≤
      ((iidPMF (2 * r + 1) q).map (majorityBool r)).toProbDist true := by
  have hsum := ((iidPMF (2 * r + 1) q).map (majorityBool r)).isProbDist_toProbDist.sum_eq_one
  rw [Fintype.sum_bool] at hsum
  suffices ((iidPMF (2 * r + 1) q).map (majorityBool r)).toProbDist false ≤
      Real.exp (-(2 * r + 1 : ℝ) / 18) by linarith
  rw [toProbDist_map, ← probEvent_def]
  refine (le_of_eq (congrArg (probEvent _) ?_)).trans (majorityBool_fail_le_exp r q true hq)
  ext bs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, majorityBool, decide_eq_false_iff_not,
    not_le]
  have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r + 1))))
    (fun t ↦ bs t = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hneg : univ.filter (fun t : Fin (2 * r + 1) ↦ ¬bs t = true) =
      univ.filter (fun t : Fin (2 * r + 1) ↦ bs t ≠ true) := rfl
  rw [hneg] at hpart; omega

lemma majorityBool_iidPMF_false_ge (r : ℕ) (q : PMF Bool) (hq : 2 / 3 ≤ q.toProbDist false) :
    1 - Real.exp (-(2 * r + 1 : ℝ) / 18) ≤
      ((iidPMF (2 * r + 1) q).map (majorityBool r)).toProbDist false := by
  rw [toProbDist_map, ← probEvent_def]
  have hsum : probEvent (iidPMF (2 * r + 1) q)
        (univ.filter fun bs : Fin (2 * r + 1) → Bool ↦ majorityBool r bs = false) +
      probEvent (iidPMF (2 * r + 1) q)
        (univ.filter fun bs : Fin (2 * r + 1) → Bool ↦ majorityBool r bs = true) = 1 := by
    have h1 := ((iidPMF (2 * r + 1) q).map (majorityBool r)).isProbDist_toProbDist.sum_eq_one
    rw [Fintype.sum_bool, toProbDist_map, toProbDist_map, ← probEvent_def, ← probEvent_def] at h1
    linarith
  suffices probEvent (iidPMF (2 * r + 1) q)
      (univ.filter fun bs : Fin (2 * r + 1) → Bool ↦ majorityBool r bs = true) ≤
      Real.exp (-(2 * r + 1 : ℝ) / 18) by linarith
  refine (le_of_eq (congrArg (probEvent _) ?_)).trans (majorityBool_fail_le_exp r q false hq)
  ext bs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, majorityBool, decide_eq_true_eq,
    Bool.not_eq_false]

/-- Sequencing `SampleAlg α` with a Boolean continuation. -/
def SampleAlg.bindBool {α : Type*} : SampleAlg α → (Bool → SampleAlg α) → SampleAlg α
  | .ret b, cont => cont b
  | .sample next, cont => .sample fun x ↦ bindBool (next x) cont
  | .coin μ next, cont => .coin μ fun i ↦ bindBool (next i) cont

lemma SampleAlg.sampleCost_bindBool_le {α : Type*} [Fintype α]
    (A : SampleAlg α) (cont : Bool → SampleAlg α) :
    (A.bindBool cont).sampleCost ≤
      A.sampleCost + max (cont true).sampleCost (cont false).sampleCost := by
  induction A with
  | ret b => cases b <;> simp [bindBool]
  | sample next ih =>
    simp only [bindBool, sampleCost_sample, Nat.add_assoc]
    exact Nat.add_le_add_left (Finset.sup_le fun x _ ↦ (ih x).trans
      (Nat.add_le_add_right (Finset.le_sup (f := fun y ↦ (next y).sampleCost) (mem_univ x)) _)) 1
  | coin μ next ih =>
    simp only [bindBool, sampleCost_coin]
    exact Finset.sup_le fun i _ ↦ (ih i).trans
      (Nat.add_le_add_right (Finset.le_sup (f := fun j ↦ (next j).sampleCost) (mem_univ i)) _)

lemma SampleAlg.eval_bindBool {α : Type*}
    (A : SampleAlg α) (cont : Bool → SampleAlg α) (p : PMF α) :
    (A.bindBool cont).eval p = (A.eval p).bind (fun b ↦ (cont b).eval p) := by
  induction A with
  | ret b => simp [bindBool]
  | sample next ih => simp [bindBool, ih, PMF.bind_bind]
  | coin μ next ih => simp [bindBool, ih, PMF.bind_bind]

/-- Short-circuit sequential conjunction of two sample-access algorithms. -/
def SampleAlg.andThen {α : Type*} (A B : SampleAlg α) : SampleAlg α :=
  A.bindBool (fun b ↦ if b then B else .ret false)

lemma SampleAlg.sampleCost_andThen_le {α : Type*} [Fintype α] (A B : SampleAlg α) :
    (A.andThen B).sampleCost ≤ A.sampleCost + B.sampleCost := by
  simpa [andThen] using A.sampleCost_bindBool_le (fun b ↦ if b then B else .ret false)

lemma SampleAlg.acceptProb_andThen {α : Type*} (A B : SampleAlg α) (p : PMF α) :
    (A.andThen B).acceptProb p = A.acceptProb p * B.acceptProb p := by
  have hev := A.eval_bindBool (fun b ↦ if b then B else .ret false) p
  have h := expectPMF_bind (A.eval p) (fun b ↦ (if b then B else SampleAlg.ret false).eval p)
    (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
  have hind (ν : PMF Bool) :
      expectPMF ν (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) = ν.toProbDist true := by
    rw [expectPMF_def, Fintype.sum_bool]; simp
  rw [SampleAlg.acceptProb_def, SampleAlg.andThen, hev, ← hind, h, expectPMF_def, Fintype.sum_bool]
  simp [hind, SampleAlg.acceptProb_def, PMF.toProbDist_apply]

lemma SampleAlg.rejectProb_andThen_le {α : Type*} (A B : SampleAlg α) (p : PMF α) :
    (A.andThen B).rejectProb p ≤ A.rejectProb p + B.rejectProb p := by
  have hAB := (A.andThen B).acceptProb_add_rejectProb p
  have hA := A.acceptProb_add_rejectProb p; have hB := B.acceptProb_add_rejectProb p
  have hmul := A.acceptProb_andThen B p
  have hAr0 := A.rejectProb_nonneg p; have hBr0 := B.rejectProb_nonneg p; nlinarith

lemma SampleAlg.le_rejectProb_andThen_left {α : Type*} (A B : SampleAlg α) (p : PMF α) :
    A.rejectProb p ≤ (A.andThen B).rejectProb p := by
  have hAB := (A.andThen B).acceptProb_add_rejectProb p
  have hA := A.acceptProb_add_rejectProb p; have hmul := A.acceptProb_andThen B p
  have hA0 := A.acceptProb_nonneg p
  have hB1 : B.acceptProb p ≤ 1 := by
    linarith [B.acceptProb_add_rejectProb p, B.rejectProb_nonneg p]
  nlinarith

lemma SampleAlg.le_rejectProb_andThen_right {α : Type*} (A B : SampleAlg α) (p : PMF α) :
    B.rejectProb p ≤ (A.andThen B).rejectProb p := by
  have hAB := (A.andThen B).acceptProb_add_rejectProb p
  have hB := B.acceptProb_add_rejectProb p; have hmul := A.acceptProb_andThen B p
  have hB0 := B.acceptProb_nonneg p
  have hA1 : A.acceptProb p ≤ 1 := by
    linarith [A.acceptProb_add_rejectProb p, A.rejectProb_nonneg p]
  nlinarith

/-- Short-circuit loop running `f 0, ..., f (k - 1)` and accepting iff all iterations accept. -/
def SampleAlg.allFin {α : Type*} : (k : ℕ) → (Fin k → SampleAlg α) → SampleAlg α
  | 0, _ => .ret true
  | k + 1, f => (f 0).andThen (allFin k (fun i ↦ f i.succ))

lemma SampleAlg.sampleCost_allFin_le {α : Type*} [Fintype α] :
    ∀ (k : ℕ) (f : Fin k → SampleAlg α),
      (SampleAlg.allFin k f).sampleCost ≤ ∑ i : Fin k, (f i).sampleCost
  | 0, _ => by simp [allFin]
  | k + 1, f => by
    rw [Fin.sum_univ_succ]
    exact ((f 0).sampleCost_andThen_le _).trans
      (Nat.add_le_add_left (sampleCost_allFin_le k (fun i ↦ f i.succ)) _)

lemma SampleAlg.rejectProb_allFin_le {α : Type*} (p : PMF α) :
    ∀ (k : ℕ) (f : Fin k → SampleAlg α),
      (SampleAlg.allFin k f).rejectProb p ≤ ∑ i : Fin k, (f i).rejectProb p
  | 0, _ => by simp [allFin, SampleAlg.rejectProb_def, PMF.toProbDist_apply]
  | k + 1, f => by
    rw [Fin.sum_univ_succ]
    exact ((f 0).rejectProb_andThen_le _ p).trans
      (add_le_add (le_refl _) (rejectProb_allFin_le p k (fun i ↦ f i.succ)))

lemma SampleAlg.le_rejectProb_allFin {α : Type*} (p : PMF α) :
    ∀ {k : ℕ} (f : Fin k → SampleAlg α) (i : Fin k),
      (f i).rejectProb p ≤ (SampleAlg.allFin k f).rejectProb p
  | _ + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact (f 0).le_rejectProb_andThen_left _ p
    · intro j; exact (le_rejectProb_allFin p (fun t ↦ f t.succ) j).trans
        ((f 0).le_rejectProb_andThen_right _ p)

/-- Executing `K` independent sequential runs of `A : SampleAlg α`. -/
def SampleAlg.seqRuns {α : Type*} (A : SampleAlg α) :
    (K : ℕ) → ((Fin K → Bool) → Bool) → SampleAlg α
  | 0, decide => .ret (decide Fin.elim0)
  | K + 1, decide => A.bindBool fun b ↦ seqRuns A K (fun bs ↦ decide (Fin.cons b bs))

lemma SampleAlg.sampleCost_seqRuns_le {α : Type*} [Fintype α] (A : SampleAlg α) :
    ∀ (K : ℕ) (decide : (Fin K → Bool) → Bool),
      (SampleAlg.seqRuns A K decide).sampleCost ≤ K * A.sampleCost
  | 0, _ => by simp [seqRuns]
  | K + 1, decide => by
    rw [seqRuns, Nat.succ_mul, Nat.add_comm (K * A.sampleCost)]
    exact (A.sampleCost_bindBool_le _).trans
      (Nat.add_le_add_left (max_le (sampleCost_seqRuns_le A K _) (sampleCost_seqRuns_le A K _)) _)

lemma SampleAlg.eval_seqRuns {α : Type*} (A : SampleAlg α) (p : PMF α) :
    ∀ (K : ℕ) (decide : (Fin K → Bool) → Bool),
      (SampleAlg.seqRuns A K decide).eval p = (iidPMF K (A.eval p)).map decide
  | 0, decide => by simp [seqRuns, iidPMF_zero, PMF.pure_map]
  | K + 1, decide => by
    simp only [seqRuns, eval_bindBool, iidPMF_succ, eval_seqRuns A p K, PMF.map_bind]
    refine congrArg ((A.eval p).bind ·) (funext fun b ↦ ?_)
    simp [PMF.map_comp, Function.comp_def]

/-- Odd-run majority vote amplification of `A : SampleAlg α`. -/
def SampleAlg.majorityVote {α : Type*} (r : ℕ) (A : SampleAlg α) : SampleAlg α :=
  SampleAlg.seqRuns A (2 * r + 1) (majorityBool r)

lemma SampleAlg.sampleCost_majorityVote_le {α : Type*} [Fintype α] (r : ℕ) (A : SampleAlg α) :
    (A.majorityVote r).sampleCost ≤ (2 * r + 1) * A.sampleCost :=
  SampleAlg.sampleCost_seqRuns_le A (2 * r + 1) (majorityBool r)

theorem SampleAlg.acceptProb_majorityVote_ge {α : Type*} (r : ℕ) (A : SampleAlg α) (p : PMF α)
    (hacc : 2 / 3 ≤ A.acceptProb p) :
    1 - Real.exp (-(2 * r + 1 : ℝ) / 18) ≤ (A.majorityVote r).acceptProb p := by
  rw [SampleAlg.acceptProb_def] at hacc ⊢; rw [SampleAlg.majorityVote, SampleAlg.eval_seqRuns]
  exact majorityBool_iidPMF_true_ge r (A.eval p) hacc

theorem SampleAlg.rejectProb_majorityVote_ge {α : Type*} (r : ℕ) (A : SampleAlg α) (p : PMF α)
    (hrej : 2 / 3 ≤ A.rejectProb p) :
    1 - Real.exp (-(2 * r + 1 : ℝ) / 18) ≤ (A.majorityVote r).rejectProb p := by
  rw [SampleAlg.rejectProb_def] at hrej ⊢; rw [SampleAlg.majorityVote, SampleAlg.eval_seqRuns]
  exact majorityBool_iidPMF_false_ge r (A.eval p) hrej

end SampleAlgCombinators

end Papers.arxiv_2302_09013
