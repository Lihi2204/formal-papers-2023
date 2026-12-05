module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Some density results
   involving the average order of a finite group", arXiv:2303.04886,
   https://arxiv.org/abs/2303.04886, DOI: https://doi.org/10.1080/00927872.2023.2189962.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04886.Defs

import PaperLib.Analysis.SpecificLimits.SubsumDensity
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Preliminary Analysis, Prime-Reciprocal, and Topological Lemmas (`arXiv:2303.04886`)

Formalizes Lemma 2.1 (density of finite subsums of a divergent positive null sequence) and
Lemma 2.3(i)–(iv) (coprime multiplicativity of average order, divergence of $\sum 1 / p_n$,
limit comparison for positive series, and preservation of closure equalities under continuous
maps) of Mihai-Silviu Lazorec, *Some density results involving the average order of a finite
group* (`arXiv:2303.04886`).

## Main declarations

* `Papers.arxiv_2303_04886.lemma_2_1`, `Papers.arxiv_2303_04886.lemma_2_1_tail`:
  Lemma 2.1 (density of finite subsums of positive divergent null sequences in $[0, \infty)$,
  including tail-restricted nonempty subsets $I \subset \mathbb{N}_{\ge N}$).
* `Papers.arxiv_2303_04886.lemma_2_3_i`: Lemma 2.3(i), $o(G_1 \times G_2) = o(G_1) o(G_2)$
  when $\gcd(|G_1|, |G_2|) = 1$.
* `Papers.arxiv_2303_04886.lemma_2_3_ii`: Lemma 2.3(ii), divergence of $\sum_{n=1}^\infty 1/p_n$.
* `Papers.arxiv_2303_04886.lemma_2_3_iii`: Lemma 2.3(iii), limit comparison test for positive
  sequences.
* `Papers.arxiv_2303_04886.lemma_2_3_iv`, `Papers.arxiv_2303_04886.lemma_2_3_iv_continuousOn`:
  Lemma 2.3(iv), preservation of equal closures under continuous (and `ContinuousOn`) maps.

## Source correspondence

* Lemma 2.1 (`main.tex:99-101`):
  `lemma_2_1`, `lemma_2_1_tail`.
* Lemma 2.3 (`main.tex:117-124`):
  `lemma_2_3_i`, `lemma_2_3_ii`, `lemma_2_3_iii`, `lemma_2_3_iv`, `lemma_2_3_iv_continuousOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04886

open Filter Topology

/-! ### Lemma 2.1: Density of Finite Subsums -/

section Lemma21

/-- Tail-restricted positive-index form of Lemma 2.1: for a sequence $(x_n)_{n \ge 1}$ of
positive real numbers with $\lim_{n \to \infty} x_n = 0$ and $\sum_{n=1}^\infty x_n = \infty$,
for any $N \ge 1$ the set of finite nonempty subsums with indices $n \ge N$ has closure
$[0, \infty)$. -/
theorem lemma_2_1_tail {x : ℕ → ℝ} (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hx_div : ¬ Summable (fun n : ℕ ↦ if 1 ≤ n then x n else 0)) {N : ℕ} (hN : 1 ≤ N) :
    closure { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, x n = s } =
      Set.Ici (0 : ℝ) := by
  let y : ℕ → ℝ := fun n ↦ if 1 ≤ n then x n else 0
  have hy_nonneg : ∀ n, 0 ≤ y n := fun n ↦ by
    dsimp [y]
    split_ifs with h
    · exact (hx_pos n h).le
    · exact le_rfl
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    refine hx_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [y, hn]
  have hcl := Real.closure_finset_sum_ge_eq_Ici hy_nonneg hy_lim hx_div N
  have heq :
      { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, y n = s } =
        { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, x n = s } := by
    ext s
    refine exists_congr fun I ↦ and_congr_right fun _ ↦ and_congr_right fun hNI ↦ ?_
    have hsum : ∑ n ∈ I, y n = ∑ n ∈ I, x n := Finset.sum_congr rfl fun n hn ↦ by
      simp [y, le_trans hN (hNI n hn)]
    rw [hsum]
  rwa [heq] at hcl

/-- Lemma 2.1 (`main.tex:99-101`): if $(x_n)_{n \ge 1}$ is a sequence of positive real numbers
with $\lim_{n \to \infty} x_n = 0$ and $\sum_{n=1}^\infty x_n = \infty$, then the set of finite
subsums $\sum_{n \in I} x_n$ ($I \subset \mathbb{N}^*$ finite) has closure $[0, \infty)$ (and
is dense in $[0, \infty)$). -/
theorem lemma_2_1 {x : ℕ → ℝ} (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hx_div : ¬ Summable (fun n : ℕ ↦ if 1 ≤ n then x n else 0)) :
    closure { s : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧ ∑ n ∈ I, x n = s } =
      Set.Ici (0 : ℝ) := by
  let S₁ : Set ℝ :=
    { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, 1 ≤ n) ∧ ∑ n ∈ I, x n = s }
  let S : Set ℝ := { s : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧ ∑ n ∈ I, x n = s }
  have hsub₁ : S₁ ⊆ S := by
    rintro s ⟨I, _, hI1, rfl⟩
    exact ⟨I, hI1, rfl⟩
  have hsub₂ : S ⊆ Set.Ici (0 : ℝ) := by
    rintro s ⟨I, hI1, rfl⟩
    exact Finset.sum_nonneg fun n hn ↦ (hx_pos n (hI1 n hn)).le
  have hcl := lemma_2_1_tail hx_pos hx_lim hx_div le_rfl
  exact Set.Subset.antisymm (closure_minimal hsub₂ isClosed_Ici) (hcl ▸ closure_mono hsub₁)

end Lemma21

/-! ### Lemma 2.3: Multiplicativity, Prime Reciprocals, Limit Comparison, and Closure Transfer -/

section Lemma23

/-- Lemma 2.3(i) (`main.tex:118`): for finite groups $G_1, G_2$ with $\gcd(|G_1|, |G_2|) = 1$,
$o(G_1 \times G_2) = o(G_1) \cdot o(G_2)$. -/
theorem lemma_2_3_i {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    Monoid.averageOrder (G₁ × G₂) = Monoid.averageOrder G₁ * Monoid.averageOrder G₂ :=
  Monoid.averageOrder_prod_of_coprime hcop

/-- Lemma 2.3(ii) (`main.tex:119`): the series $\sum_{n=1}^\infty 1 / p_n$ diverges. -/
theorem lemma_2_3_ii :
    ¬ Summable (fun n : ℕ ↦ if 1 ≤ n then (1 : ℝ) / (nthPrime n : ℝ) else 0) := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum
    refine h1.congr fun k ↦ ?_
    simp [nthPrime_def]
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun k ↦ ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩
      invFun := fun p ↦ Nat.count Nat.Prime p.1
      left_inv := fun k ↦ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
      right_inv := fun p ↦ Subtype.ext (Nat.nth_count p.2) }
  have hprimes : Summable (fun p : Nat.Primes ↦ (1 : ℝ) / (p : ℝ)) :=
    (e.summable_iff (f := fun p : Nat.Primes ↦ (1 : ℝ) / (p : ℝ))).mp hshift
  exact Nat.Primes.not_summable_one_div hprimes

/-- Lemma 2.3(iii) (`main.tex:120-122`): limit comparison test for positive sequences
$(x_n)_{n\ge 1}$ and $(y_n)_{n\ge 1}$: if $\lim_{n\to\infty} x_n / y_n = L \in (0, \infty)$, then
$\sum_{n=1}^\infty x_n$ converges if and only if $\sum_{n=1}^\infty y_n$ converges. -/
theorem lemma_2_3_iii {x y : ℕ → ℝ} (hx : ∀ n, 1 ≤ n → 0 < x n) (hy : ∀ n, 1 ≤ n → 0 < y n)
    {L : ℝ} (hL : 0 < L) (htend : Tendsto (fun n ↦ x n / y n) atTop (𝓝 L)) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then x n else 0) ↔
      Summable (fun n : ℕ ↦ if 1 ≤ n then y n else 0) := by
  have hev_lo : ∀ᶠ n in atTop, L / 2 < x n / y n :=
    htend.eventually (lt_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ n in atTop, x n / y n < 2 * L :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := (eventually_ge_atTop 1 |>.and (hev_lo.and hev_hi)).exists_forall_of_atTop
  let N := max N₀ 1
  have hN : ∀ n, N ≤ n → 1 ≤ n ∧ L / 2 < x n / y n ∧ x n / y n < 2 * L := fun n hn ↦
    hN₀ n (le_trans (le_max_left N₀ 1) hn)
  constructor
  · intro hx_sum
    have hx_tail : Summable (fun k : ℕ ↦ x (k + N)) := by
      have h := (summable_nat_add_iff N).mpr hx_sum
      refine h.congr fun k ↦ ?_
      have hk1 : 1 ≤ k + N := le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)
      simp [hk1]
    have hscaled : Summable (fun k : ℕ ↦ (L / 2) * y (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by
        have hk1 : 1 ≤ k + N := le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)
        exact mul_nonneg (by positivity) (hy _ hk1).le) (fun k ↦ ?_) hx_tail
      obtain ⟨hk1, hlo, _⟩ := hN (k + N) (Nat.le_add_left N k)
      exact (lt_div_iff₀ (hy _ hk1)).mp hlo |>.le
    have hy_tail : Summable (fun k : ℕ ↦ if 1 ≤ k + N then y (k + N) else 0) := by
      have hmul := hscaled.mul_left (2 / L)
      refine hmul.congr fun k ↦ ?_
      have hk1 : 1 ≤ k + N := le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)
      have hL0 : L ≠ 0 := hL.ne'
      simp only [hk1, ↓reduceIte]
      field_simp [hL0]
    exact (summable_nat_add_iff N).mp hy_tail
  · intro hy_sum
    have hy_tail : Summable (fun k : ℕ ↦ y (k + N)) := by
      have h := (summable_nat_add_iff N).mpr hy_sum
      refine h.congr fun k ↦ ?_
      have hk1 : 1 ≤ k + N := le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)
      simp [hk1]
    have hx_tail : Summable (fun k : ℕ ↦ if 1 ≤ k + N then x (k + N) else 0) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by
        split_ifs with hk
        · exact (hx _ hk).le
        · exact le_rfl) (fun k ↦ ?_) (hy_tail.mul_left (2 * L))
      obtain ⟨hk1, _, hhi⟩ := hN (k + N) (Nat.le_add_left N k)
      simp only [hk1, ↓reduceIte]
      exact (div_lt_iff₀ (hy _ hk1)).mp hhi |>.le
    exact (summable_nat_add_iff N).mp hx_tail

/-- Lemma 2.3(iv) (`main.tex:123`): for topological spaces $X, Y$, a continuous map $f : X \to Y$,
and $A, B \subseteq X$, if $\overline{A} = \overline{B}$ then
$\overline{f(A)} = \overline{f(B)}$. -/
theorem lemma_2_3_iv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {A B : Set X} (h : closure A = closure B) :
    closure (f '' A) = closure (f '' B) := by
  have hEq : ∀ S : Set X, closure (f '' S) = closure (f '' closure S) := fun S ↦ by
    refine Set.Subset.antisymm (closure_mono (Set.image_mono subset_closure)) ?_
    exact closure_minimal (image_closure_subset_closure_image hf) isClosed_closure
  rw [hEq A, hEq B, h]

/-- `ContinuousOn` variant of Lemma 2.3(iv) on a closed subspace $I \subseteq X$ (such as
$f(x) = 1/x$ on $I = [1, \infty)$). -/
theorem lemma_2_3_iv_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Set X} {f : X → Y} (hf : ContinuousOn f I) {A B : Set X} (hAI : A ⊆ I) (hBI : B ⊆ I)
    (hI : IsClosed I) (h : closure A = closure B) :
    closure (f '' A) = closure (f '' B) := by
  let g : I → Y := I.domRestrict f
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  let A₀ : Set I := (↑) ⁻¹' A
  let B₀ : Set I := (↑) ⁻¹' B
  have hcl : closure A₀ = closure B₀ := by
    ext ⟨x, hx⟩
    have hiff : ∀ S : Set X, S ⊆ I →
        ((⟨x, hx⟩ : I) ∈ closure ((↑) ⁻¹' S : Set I) ↔ x ∈ closure S) := fun S hSI ↦ by
      rw [hI.isClosedEmbedding_subtypeVal.closure_eq_preimage_closure_image]
      simp only [Set.mem_preimage]
      have himg : ((↑) : I → X) '' (((↑) : I → X) ⁻¹' S) = S := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hSI hy, hy⟩⟩
      rw [himg]
    rw [hiff A hAI, hiff B hBI, h]
  have himg_eq : ∀ S : Set X, S ⊆ I → f '' S = g '' ((↑) ⁻¹' S : Set I) := fun S hSI ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hSI hx, hx, rfl⟩
    · rintro ⟨x, _, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg_eq A hAI, himg_eq B hBI]
  exact lemma_2_3_iv hg hcl

end Lemma23

end Papers.arxiv_2303_04886
