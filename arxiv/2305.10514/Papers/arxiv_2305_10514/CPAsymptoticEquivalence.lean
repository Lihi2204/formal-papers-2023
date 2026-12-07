module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge R. Bolaños-Servín, "Asymptotic
   equivalence of a subclass of WCLT non degenerate GKSL generator", arXiv:2305.10514 (v2),
   https://arxiv.org/abs/2305.10514v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10514.CPToeplitzCirculant

/-!
# Asymptotic Equivalence of CP Toeplitz and CP Circulant Operators

This module formalizes the remaining results of Section 4 of Bolaños-Servín (`arXiv:2305.10514v2`):
- **Lemma 14(1)–(3)** (`\label{suma-HS}` and Equation (12) / `\label{cp-lim}`): Exact
  Hilbert–Schmidt norm formulas for the cyclic-diagonal block differences
  $(T_{-j}^{(n)} \oplus T_{n-j}^{(n)}) - C^{(n)}$, their sum over $j = 1, \dots, n - 1$, and
  normalized vanishing $\frac{1}{n^2}\sum_{j=1}^{n-1} |\cdot|^2 \to 0$ for
  $t \in \ell^1(\mathbb{Z})$.
- **Theorem 15**: Asymptotic equivalence $\Phi^{(n)} \sim \tilde{\Phi}^{(n)}$
  between a sequence of CP Toeplitz operators with symbol $t \in \ell^1(\mathbb{Z})$ and the
  associated CP circulant operators constructed from Gray's circulant coefficients.

## Source correspondence
- Section 4 (Lemma 14 / `\label{suma-HS}`, Equation (12) / `\label{cp-lim}`, Equation (13),
  Equation (14) / `\label{norm-CP}`, and Theorem 15 / `\label{AE-CP}`).

## Formalization Notes
- None (the notation typo $a_{n-k}, a_{-(n-k)}$ for $t_{n-k}, t_{-(n-k)}$ in the final sum of
  Lemma 14(1) is normalized directly in `hsNorm_cpToeplitzCyclicBlock_sub_sq`).
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder

section BlockDifferenceAndAsymptoticEquivalence

private lemma fin_sum_split_at (n m : ℕ) (hm : m ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      (∑ a : Fin m, f ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hm⟩) +
        ∑ b : Fin (n - m), f ⟨m + (b : ℕ), by omega⟩ := by
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m) f]
  congr 1
  · refine (Finset.sum_bij
      (fun (a : Fin m) _ ↦ (⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hm⟩ : Fin n))
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this))
      (fun i hi ↦ ⟨⟨(i : ℕ), (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  · refine (Finset.sum_bij
      (fun (b : Fin (n - m)) _ ↦ (⟨m + (b : ℕ), by omega⟩ : Fin n))
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun i hi ↦ ⟨⟨(i : ℕ) - m, by have := (Finset.mem_filter.mp hi).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp only; omega)⟩)
      (fun _ _ ↦ rfl)).symm

private lemma quadrant_diag_sum (t : ℤ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    (∑ a : Fin m, ∑ b : Fin m,
      if (a : ℕ) < (b : ℕ) then
        (t ((n : ℤ) - ((b : ℕ) - (a : ℕ) : ℕ))) ^ 2
      else if (b : ℕ) < (a : ℕ) then
        (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2
      else 0) =
      ∑ k ∈ Finset.Ico (n - m) n,
        ((k : ℝ) - ((n - m : ℕ) : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2) := by
  have hupper :
      (∑ a : Fin m, ∑ b : Fin m,
        if (a : ℕ) < (b : ℕ) then (t ((n : ℤ) - ((b : ℕ) - (a : ℕ) : ℕ))) ^ 2 else 0) =
        ∑ k ∈ Finset.Ico (n - m) n, ((k : ℝ) - ((n - m : ℕ) : ℝ)) * t (k : ℤ) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    let P := Finset.univ.filter (fun p : Fin m × Fin m ↦ (p.1 : ℕ) < (p.2 : ℕ))
    have hf :
        (∑ p : Fin m × Fin m,
          if (p.1 : ℕ) < (p.2 : ℕ) then
            (t ((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))) ^ 2 else 0) =
          ∑ p ∈ P, (t ((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]
    rw [hf]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := P) (t := Finset.Ico (n - m) n)
      (g := fun p : Fin m × Fin m ↦ n - ((p.2 : ℕ) - (p.1 : ℕ)))
      (f := fun p : Fin m × Fin m ↦ (t ((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))) ^ 2)
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; omega)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hval : ∀ p ∈ P.filter (fun p ↦ n - ((p.2 : ℕ) - (p.1 : ℕ)) = k),
        (t ((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))) ^ 2 = t (k : ℤ) ^ 2 := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hidx : (n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ) = (k : ℤ) := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : P.filter (fun p : Fin m × Fin m ↦ n - ((p.2 : ℕ) - (p.1 : ℕ)) = k) =
        Finset.image (fun a : Fin (k - (n - m)) ↦
          (⟨(a : ℕ), by omega⟩, ⟨(a : ℕ) + (n - k), by omega⟩)) Finset.univ := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt, heq⟩
        refine ⟨⟨(p.1 : ℕ), by omega⟩, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
      · rintro ⟨a, rfl⟩
        dsimp only; omega
    rw [hcard, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg (fun p : Fin m × Fin m ↦ (p.1 : ℕ)) h
      dsimp only at this; exact this)), Finset.card_fin, Nat.cast_sub hk.1]
  have hlower :
      (∑ a : Fin m, ∑ b : Fin m,
        if ¬(a : ℕ) < (b : ℕ) then
          if (b : ℕ) < (a : ℕ) then
            (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2 else 0
        else 0) =
        ∑ k ∈ Finset.Ico (n - m) n, ((k : ℝ) - ((n - m : ℕ) : ℝ)) * t (-(k : ℤ)) ^ 2 := by
    have hsimp :
        (∑ a : Fin m, ∑ b : Fin m,
          if ¬(a : ℕ) < (b : ℕ) then
            if (b : ℕ) < (a : ℕ) then
              (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2 else 0
          else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if (b : ℕ) < (a : ℕ) then
            (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h1 : (a : ℕ) < (b : ℕ)
      · have h2 : ¬((b : ℕ) < (a : ℕ)) := by omega
        simp [h1, h2]
      · simp [h1]
    rw [hsimp, Finset.sum_comm, ← Fintype.sum_prod_type']
    let P := Finset.univ.filter (fun p : Fin m × Fin m ↦ (p.1 : ℕ) < (p.2 : ℕ))
    have hf :
        (∑ p : Fin m × Fin m,
          if (p.1 : ℕ) < (p.2 : ℕ) then
            (t (-((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))) ^ 2 else 0) =
          ∑ p ∈ P, (t (-((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))) ^ 2 := by
      rw [Finset.sum_filter]
    rw [hf]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := P) (t := Finset.Ico (n - m) n)
      (g := fun p : Fin m × Fin m ↦ n - ((p.2 : ℕ) - (p.1 : ℕ)))
      (f := fun p : Fin m × Fin m ↦ (t (-((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))) ^ 2)
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; omega)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hval : ∀ p ∈ P.filter (fun p ↦ n - ((p.2 : ℕ) - (p.1 : ℕ)) = k),
        (t (-((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))) ^ 2 = t (-(k : ℤ)) ^ 2 := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hidx : -((n : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)) = -(k : ℤ) := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : P.filter (fun p : Fin m × Fin m ↦ n - ((p.2 : ℕ) - (p.1 : ℕ)) = k) =
        Finset.image (fun a : Fin (k - (n - m)) ↦
          (⟨(a : ℕ), by omega⟩, ⟨(a : ℕ) + (n - k), by omega⟩)) Finset.univ := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt, heq⟩
        refine ⟨⟨(p.1 : ℕ), by omega⟩, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
      · rintro ⟨a, rfl⟩
        dsimp only; omega
    rw [hcard, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg (fun p : Fin m × Fin m ↦ (p.1 : ℕ)) h
      dsimp only at this; exact this)), Finset.card_fin, Nat.cast_sub hk.1]
  have hsplit :
      (∑ a : Fin m, ∑ b : Fin m,
        if (a : ℕ) < (b : ℕ) then (t ((n : ℤ) - ((b : ℕ) - (a : ℕ) : ℕ))) ^ 2
        else if (b : ℕ) < (a : ℕ) then
          (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2
        else 0) =
      (∑ a : Fin m, ∑ b : Fin m,
        if (a : ℕ) < (b : ℕ) then (t ((n : ℤ) - ((b : ℕ) - (a : ℕ) : ℕ))) ^ 2 else 0) +
      (∑ a : Fin m, ∑ b : Fin m,
        if ¬(a : ℕ) < (b : ℕ) then
          if (b : ℕ) < (a : ℕ) then
            (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2 else 0
        else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, hupper, hlower, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- For $1 \le j \le n - 1$, the squared Hilbert–Schmidt norm of the $j$-th cyclic-diagonal block
difference $(T_{-j}^{(n)} \oplus T_{n-j}^{(n)}) - C^{(n)}$ satisfies
$$|(T_{-j}^{(n)} \oplus T_{n-j}^{(n)}) - C^{(n)}|^2 =
2\sum_{l=0}^{j-1}\sum_{k=1}^{n-j} (t_{-n+k+l} + t_{k+l})^2 +
\sum_{k=j}^{n-1} (k - j)(t_k^2 + t_{-k}^2) +
\sum_{k=1}^{j-1} (j - k)(t_{n-k}^2 + t_{-(n-k)}^2).$$ -/
theorem hsNorm_cpToeplitzCyclicBlock_sub_sq (t : ℤ → ℝ) (n : ℕ) [NeZero n] (j : Fin n)
    (hj0 : (j : ℕ) ≠ 0) :
    hsNorm (cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2 =
      2 * (∑ l ∈ Finset.range (j : ℕ), ∑ k ∈ Finset.Icc 1 (n - (j : ℕ)),
            (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) +
        (∑ k ∈ Finset.Ico (j : ℕ) n,
          ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) +
        ∑ k ∈ Finset.Ico 1 (j : ℕ),
          ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hj_le : (j : ℕ) ≤ n := le_of_lt j.2
  have hnj_le : n - (j : ℕ) ≤ n := Nat.sub_le n _
  rw [hsNorm_sq]
  -- Split the `Fin n × Fin n` sum into four blocks at `n - j`:
  have hsplit_rows :
      (∑ a : Fin n, ∑ b : Fin n,
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) a b)) =
      (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (n - (j : ℕ)),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) +
      (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (j : ℕ),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) +
      (∑ a : Fin (j : ℕ), ∑ b : Fin (n - (j : ℕ)),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) +
      (∑ a : Fin (j : ℕ), ∑ b : Fin (j : ℕ),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) := by
    rw [fin_sum_split_at n (n - (j : ℕ)) hnj_le]
    have hs1 :
        (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin n,
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(a : ℕ), by omega⟩ b)) =
        (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (n - (j : ℕ)),
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) +
        (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (j : ℕ),
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) := by
      simp_rw [fin_sum_split_at n (n - (j : ℕ)) hnj_le]
      rw [Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine (Finset.sum_bij
        (fun (b : Fin (j : ℕ)) _ ↦ (⟨(b : ℕ), by omega⟩ : Fin (n - (n - (j : ℕ)))))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this))
        (fun b _ ↦ ⟨⟨(b : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun b _ ↦ by congr 1)).symm
    have hs2 :
        (∑ a : Fin (n - (n - (j : ℕ))), ∑ b : Fin n,
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ b)) =
        (∑ a : Fin (j : ℕ), ∑ b : Fin (n - (j : ℕ)),
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) +
        (∑ a : Fin (j : ℕ), ∑ b : Fin (j : ℕ),
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) := by
      have heq_dim : n - (n - (j : ℕ)) = (j : ℕ) := by omega
      let e : Fin (j : ℕ) ≃ Fin (n - (n - (j : ℕ))) := finCongr heq_dim.symm
      rw [← Fintype.sum_equiv e
        (fun a : Fin (j : ℕ) ↦ ∑ b : Fin n,
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ b))
        (fun a : Fin (n - (n - (j : ℕ))) ↦ ∑ b : Fin n,
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ b))
        (fun _ ↦ rfl)]
      simp_rw [fin_sum_split_at n (n - (j : ℕ)) hnj_le]
      rw [Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine (Finset.sum_bij
        (fun (b : Fin (j : ℕ)) _ ↦ (⟨(b : ℕ), by omega⟩ : Fin (n - (n - (j : ℕ)))))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this))
        (fun b _ ↦ ⟨⟨(b : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun b _ ↦ by congr 1)).symm
    rw [hs1, hs2]; ring
  rw [hsplit_rows]
  let e : Fin ((n - (j : ℕ)) + (j : ℕ)) ≃ Fin n := finCongr (by omega)
  let M := (leadingPrincipalSubmatrix n (n - (j : ℕ)) hnj_le (toeplitzOfReal n t)).finBlockDiag
    (leadingPrincipalSubmatrix n (j : ℕ) hj_le (toeplitzOfReal n t))
  have hblock : ∀ r c : Fin n,
      cpToeplitzCyclicBlock t n j r c = M (e.symm r) (e.symm c) := by
    intro r c
    simp only [cpToeplitzCyclicBlock_def, hj0, Matrix.reindex_apply, M]
    congr 1
  have h_castAdd : ∀ (a : Fin (n - (j : ℕ))) (ha : (a : ℕ) < n),
      e.symm ⟨(a : ℕ), ha⟩ = Fin.castAdd (j : ℕ) a := by
    intro a ha; ext; rfl
  have h_natAdd : ∀ (a : Fin (j : ℕ)) (ha : (n - (j : ℕ)) + (a : ℕ) < n),
      e.symm ⟨(n - (j : ℕ)) + (a : ℕ), ha⟩ = Fin.natAdd (n - (j : ℕ)) a := by
    intro a ha; ext; rfl
  -- Evaluate Quadrant 1 (`(n - j) × (n - j)`):
  have hQ1 :
      (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (n - (j : ℕ)),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) =
      ∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2) := by
    have heq :
        (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (n - (j : ℕ)),
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) =
        ∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (n - (j : ℕ)),
          if (a : ℕ) < (b : ℕ) then (t ((n : ℤ) - ((b : ℕ) - (a : ℕ) : ℕ))) ^ 2
          else if (b : ℕ) < (a : ℕ) then
            (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.sub_apply, grayCirculantMatrix_apply, hblock,
        h_castAdd a (by omega), h_castAdd b (by omega)]
      simp only [M, Matrix.finBlockDiag_castAdd_castAdd,
        leadingPrincipalSubmatrix_apply, toeplitzOfReal_def, Matrix.toeplitz_apply]
      by_cases hlt : (a : ℕ) < (b : ℕ)
      · have hmod : (n - (a : ℕ) + (b : ℕ)) % n = (b : ℕ) - (a : ℕ) := by
          have h1 : n - (a : ℕ) + (b : ℕ) = n + ((b : ℕ) - (a : ℕ)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hne0 : (b : ℕ) - (a : ℕ) ≠ 0 := by omega
        simp only [hlt, ↓reduceIte, grayCirculantCoeff_def, hmod, hne0]
        have hidx : (a : ℤ) - (b : ℤ) = -(((b : ℕ) - (a : ℕ) : ℕ) : ℤ) := by omega
        rw [hidx, ← Complex.ofReal_add, ← Complex.ofReal_sub, sub_add_cancel_left,
          Complex.ofReal_neg, Complex.normSq_neg, Complex.normSq_ofReal, sq]
      · by_cases hgt : (b : ℕ) < (a : ℕ)
        · have hmod : (n - (a : ℕ) + (b : ℕ)) % n = n - (a : ℕ) + (b : ℕ) :=
            Nat.mod_eq_of_lt (by omega)
          have hne0 : n - (a : ℕ) + (b : ℕ) ≠ 0 := by omega
          simp only [hlt, hgt, ↓reduceIte, grayCirculantCoeff_def, hmod, hne0]
          have hidx1 : (a : ℤ) - (b : ℤ) = (n : ℤ) - (((n - (a : ℕ) + (b : ℕ) : ℕ) : ℤ)) := by
            omega
          have hidx2 : -(((n - (a : ℕ) + (b : ℕ) : ℕ) : ℤ)) =
              -((n : ℤ) - (((a : ℕ) - (b : ℕ) : ℕ) : ℤ)) := by omega
          rw [hidx1, ← Complex.ofReal_add, ← Complex.ofReal_sub, sub_add_cancel_right,
            Complex.ofReal_neg, Complex.normSq_neg, hidx2, Complex.normSq_ofReal, sq]
        · have hab : a = b := Fin.ext (by omega)
          subst hab
          have hmod : (n - (a : ℕ) + (a : ℕ)) % n = 0 := by
            have : n - (a : ℕ) + (a : ℕ) = n := by omega
            rw [this, Nat.mod_self]
          simp [grayCirculantCoeff_def, hmod]
    rw [heq, quadrant_diag_sum t n (n - (j : ℕ)) hnj_le]
    have hnnj : n - (n - (j : ℕ)) = (j : ℕ) := by omega
    rw [hnnj]
  -- Evaluate Quadrant 4 (`j × j`):
  have hQ4 :
      (∑ a : Fin (j : ℕ), ∑ b : Fin (j : ℕ),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) =
      ∑ k ∈ Finset.Ico 1 (j : ℕ),
        ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2) := by
    have heq :
        (∑ a : Fin (j : ℕ), ∑ b : Fin (j : ℕ),
          Complex.normSq
            ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
              ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) =
        ∑ a : Fin (j : ℕ), ∑ b : Fin (j : ℕ),
          if (a : ℕ) < (b : ℕ) then (t ((n : ℤ) - ((b : ℕ) - (a : ℕ) : ℕ))) ^ 2
          else if (b : ℕ) < (a : ℕ) then
            (t (-((n : ℤ) - ((a : ℕ) - (b : ℕ) : ℕ)))) ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.sub_apply, grayCirculantMatrix_apply, hblock,
        h_natAdd a (by omega), h_natAdd b (by omega)]
      simp only [M, Matrix.finBlockDiag_natAdd_natAdd,
        leadingPrincipalSubmatrix_apply, toeplitzOfReal_def, Matrix.toeplitz_apply]
      by_cases hlt : (a : ℕ) < (b : ℕ)
      · have hmod : (n - ((n - (j : ℕ)) + (a : ℕ)) + ((n - (j : ℕ)) + (b : ℕ))) % n =
            (b : ℕ) - (a : ℕ) := by
          have h1 : n - ((n - (j : ℕ)) + (a : ℕ)) + ((n - (j : ℕ)) + (b : ℕ)) =
              n + ((b : ℕ) - (a : ℕ)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hne0 : (b : ℕ) - (a : ℕ) ≠ 0 := by omega
        simp only [hlt, ↓reduceIte, grayCirculantCoeff_def, hmod, hne0]
        have hidx : (a : ℤ) - (b : ℤ) = -(((b : ℕ) - (a : ℕ) : ℕ) : ℤ) := by omega
        rw [hidx, ← Complex.ofReal_add, ← Complex.ofReal_sub, sub_add_cancel_left,
          Complex.ofReal_neg, Complex.normSq_neg, Complex.normSq_ofReal, sq]
      · by_cases hgt : (b : ℕ) < (a : ℕ)
        · have hmod : (n - ((n - (j : ℕ)) + (a : ℕ)) + ((n - (j : ℕ)) + (b : ℕ))) % n =
              n - (a : ℕ) + (b : ℕ) := by
            have h1 : n - ((n - (j : ℕ)) + (a : ℕ)) + ((n - (j : ℕ)) + (b : ℕ)) =
                n - (a : ℕ) + (b : ℕ) := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have hne0 : n - (a : ℕ) + (b : ℕ) ≠ 0 := by omega
          simp only [hlt, hgt, ↓reduceIte, grayCirculantCoeff_def, hmod, hne0]
          have hidx1 : (a : ℤ) - (b : ℤ) = (n : ℤ) - (((n - (a : ℕ) + (b : ℕ) : ℕ) : ℤ)) := by
            omega
          have hidx2 : -(((n - (a : ℕ) + (b : ℕ) : ℕ) : ℤ)) =
              -((n : ℤ) - (((a : ℕ) - (b : ℕ) : ℕ) : ℤ)) := by omega
          rw [hidx1, ← Complex.ofReal_add, ← Complex.ofReal_sub, sub_add_cancel_right,
            Complex.ofReal_neg, Complex.normSq_neg, hidx2, Complex.normSq_ofReal, sq]
        · have hab : a = b := Fin.ext (by omega)
          subst hab
          have hmod : (n - ((n - (j : ℕ)) + (a : ℕ)) + ((n - (j : ℕ)) + (a : ℕ))) % n = 0 := by
            have : n - ((n - (j : ℕ)) + (a : ℕ)) + ((n - (j : ℕ)) + (a : ℕ)) = n := by omega
            rw [this, Nat.mod_self]
          simp [grayCirculantCoeff_def, hmod]
    rw [heq, quadrant_diag_sum t n (j : ℕ) hj_le]
    have hsplit_first :
        (∑ m ∈ Finset.Ico (n - (j : ℕ)) n,
          ((m : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ)) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2)) =
        ∑ m ∈ Finset.Ico (n - (j : ℕ) + 1) n,
          ((m : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ)) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2) := by
      rw [← Finset.sum_Ico_consecutive _ (by omega : n - (j : ℕ) ≤ n - (j : ℕ) + 1)
          (by omega : n - (j : ℕ) + 1 ≤ n),
        Finset.sum_Ico_succ_top (le_refl _)]
      simp
    rw [hsplit_first]
    refine Finset.sum_bij (fun m _ ↦ n - m)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨n - k,
        by rw [Finset.mem_Ico] at hk ⊢; omega, by rw [Finset.mem_Ico] at hk; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Ico] at hm
    have hcoeff : ((m : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ)) = ((j : ℝ) - ((n - m : ℕ) : ℝ)) := by
      have : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hm.2.le
      have : ((n - (j : ℕ) : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hj_le
      linarith
    have hidx : ((n : ℤ) - ((n - m : ℕ) : ℤ)) = (m : ℤ) := by omega
    rw [hcoeff, hidx]
  -- Evaluate Quadrant 3 (`j × (n - j)`):
  have hQ3 :
      (∑ a : Fin (j : ℕ), ∑ b : Fin (n - (j : ℕ)),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(n - (j : ℕ)) + (a : ℕ), by omega⟩ ⟨(b : ℕ), by omega⟩)) =
      ∑ l ∈ Finset.range (j : ℕ), ∑ k ∈ Finset.Icc 1 (n - (j : ℕ)),
        (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2 := by
    refine Finset.sum_bij (fun (a : Fin (j : ℕ)) _ ↦ (a : ℕ))
      (fun a _ ↦ Finset.mem_range.mpr a.2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun l hl ↦ ⟨⟨l, Finset.mem_range.mp hl⟩, Finset.mem_univ _, rfl⟩)
      (fun l _ ↦ ?_)
    refine Finset.sum_bij (fun (b : Fin (n - (j : ℕ))) _ ↦ n - (j : ℕ) - (b : ℕ))
      (fun b _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨n - (j : ℕ) - k, by rw [Finset.mem_Icc] at hk; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Icc] at hk; dsimp only; omega⟩)
      (fun b _ ↦ ?_)
    rw [Matrix.sub_apply, grayCirculantMatrix_apply, hblock,
      h_natAdd l (by omega), h_castAdd b (by omega)]
    simp only [M, Matrix.finBlockDiag_natAdd_castAdd, zero_sub, Complex.normSq_neg]
    have hmod : (n - ((n - (j : ℕ)) + (l : ℕ)) + (b : ℕ)) % n =
        n - ((n - (j : ℕ) - (b : ℕ)) + (l : ℕ)) := by
      have h1 : n - ((n - (j : ℕ)) + (l : ℕ)) + (b : ℕ) =
          n - ((n - (j : ℕ) - (b : ℕ)) + (l : ℕ)) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hne0 : n - ((n - (j : ℕ) - (b : ℕ)) + (l : ℕ)) ≠ 0 := by omega
    simp only [grayCirculantCoeff_def, hmod, hne0, ↓reduceIte]
    have hidx1 : -(((n - ((n - (j : ℕ) - (b : ℕ)) + (l : ℕ)) : ℕ) : ℤ)) =
        -(n : ℤ) + (((n - (j : ℕ) - (b : ℕ) : ℕ) : ℤ)) + (l : ℤ) := by omega
    have hidx2 : (n : ℤ) - (((n - ((n - (j : ℕ) - (b : ℕ)) + (l : ℕ)) : ℕ) : ℤ)) =
        (((n - (j : ℕ) - (b : ℕ) : ℕ) : ℤ)) + (l : ℤ) := by omega
    rw [hidx1, hidx2, ← Complex.ofReal_add, Complex.normSq_ofReal, sq]
  -- Evaluate Quadrant 2 (`(n - j) × j`) and show it equals Quadrant 3:
  have hQ2 :
      (∑ a : Fin (n - (j : ℕ)), ∑ b : Fin (j : ℕ),
        Complex.normSq
          ((cpToeplitzCyclicBlock t n j - grayCirculantMatrix (fun m ↦ (t m : ℂ)) n)
            ⟨(a : ℕ), by omega⟩ ⟨(n - (j : ℕ)) + (b : ℕ), by omega⟩)) =
      ∑ l ∈ Finset.range (j : ℕ), ∑ k ∈ Finset.Icc 1 (n - (j : ℕ)),
        (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_bij (fun (l : Fin (j : ℕ)) _ ↦ (j : ℕ) - 1 - (l : ℕ))
      (fun l _ ↦ Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun r hr ↦ ⟨⟨(j : ℕ) - 1 - r, by rw [Finset.mem_range] at hr; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_range] at hr; dsimp only; omega⟩)
      (fun l _ ↦ ?_)
    refine Finset.sum_bij (fun (a : Fin (n - (j : ℕ))) _ ↦ (a : ℕ) + 1)
      (fun a _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Icc] at hk; dsimp only; omega⟩)
      (fun a _ ↦ ?_)
    rw [Matrix.sub_apply, grayCirculantMatrix_apply, hblock,
      h_castAdd a (by omega), h_natAdd l (by omega)]
    simp only [M, Matrix.finBlockDiag_castAdd_natAdd, zero_sub, Complex.normSq_neg]
    have hmod : (n - (a : ℕ) + ((n - (j : ℕ)) + (l : ℕ))) % n =
        (n - (j : ℕ)) + (l : ℕ) - (a : ℕ) := by
      have h1 : n - (a : ℕ) + ((n - (j : ℕ)) + (l : ℕ)) =
          n + ((n - (j : ℕ)) + (l : ℕ) - (a : ℕ)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hne0 : (n - (j : ℕ)) + (l : ℕ) - (a : ℕ) ≠ 0 := by omega
    simp only [grayCirculantCoeff_def, hmod, hne0, ↓reduceIte]
    have hidx1 : -((((n - (j : ℕ)) + (l : ℕ) - (a : ℕ) : ℕ) : ℤ)) =
        -(n : ℤ) + (((a : ℕ) + 1 : ℕ) : ℤ) + (((j : ℕ) - 1 - (l : ℕ) : ℕ) : ℤ) := by omega
    have hidx2 : (n : ℤ) - ((((n - (j : ℕ)) + (l : ℕ) - (a : ℕ) : ℕ) : ℤ)) =
        (((a : ℕ) + 1 : ℕ) : ℤ) + (((j : ℕ) - 1 - (l : ℕ) : ℕ) : ℤ) := by omega
    rw [hidx1, hidx2, ← Complex.ofReal_add, Complex.normSq_ofReal, sq]
  rw [hQ1, hQ2, hQ3, hQ4]
  ring

/-- Exact closed form for the total squared Hilbert–Schmidt norm of the cyclic-diagonal block
differences over $j = 1, \dots, n - 1$:
$$\sum_{j=1}^{n-1} |(T_{-j}^{(n)} \oplus T_{n-j}^{(n)}) - C^{(n)}|^2 =
2\sum_{j=1}^{n-1} j(n - j)(t_{-j} + t_{n-j})^2 + \sum_{j=2}^{n-1} j(j - 1)(t_j^2 + t_{-j}^2).$$ -/
theorem sum_hsNorm_cpToeplitzCyclicBlock_sub_sq (t : ℤ → ℝ) (n : ℕ) [NeZero n] :
    (∑ j ∈ (Finset.Ico 1 n).attach,
      hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
        grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2) =
      2 * (∑ j ∈ Finset.Ico 1 n,
            (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2) +
        ∑ j ∈ Finset.Ico 2 n, (j : ℝ) * ((j : ℝ) - 1) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hrewrite :
      (∑ j ∈ (Finset.Ico 1 n).attach,
        hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
          grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2) =
      2 * (∑ j ∈ Finset.Ico 1 n, ∑ l ∈ Finset.range j, ∑ k ∈ Finset.Icc 1 (n - j),
            (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) +
      (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico j n,
        ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) +
      (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico 1 j,
        ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2)) := by
    have hterm : ∀ j ∈ (Finset.Ico 1 n).attach,
        hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
          grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2 =
        2 * (∑ l ∈ Finset.range j.1, ∑ k ∈ Finset.Icc 1 (n - j.1),
              (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) +
          (∑ k ∈ Finset.Ico j.1 n, ((k : ℝ) - (j.1 : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) +
          ∑ k ∈ Finset.Ico 1 j.1,
            ((j.1 : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2) := by
      intro ⟨j, hj⟩ _
      have hj' := Finset.mem_Ico.mp hj
      exact hsNorm_cpToeplitzCyclicBlock_sub_sq t n ⟨j, hj'.2⟩ (by dsimp only; omega)
    have hsum_attach := Finset.sum_attach (Finset.Ico 1 n)
      (fun j ↦ 2 * (∑ l ∈ Finset.range j, ∑ k ∈ Finset.Icc 1 (n - j),
        (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) +
        (∑ k ∈ Finset.Ico j n, ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) +
        ∑ k ∈ Finset.Ico 1 j,
          ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2))
    rw [Finset.sum_congr rfl hterm, hsum_attach]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hrewrite]
  -- Part A: triple sum over `j, l, k` reduces to `∑_{j=1}^{n-1} j(n-j) f(n-j)`:
  have hpartA :
      (∑ j ∈ Finset.Ico 1 n, ∑ l ∈ Finset.range j, ∑ k ∈ Finset.Icc 1 (n - j),
        (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) =
      ∑ j ∈ Finset.Ico 1 n,
        (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2 := by
    let P := Finset.univ.filter (fun p : Fin n × Fin n × Fin n ↦
      1 ≤ (p.1 : ℕ) ∧ (p.2.1 : ℕ) < (p.1 : ℕ) ∧
        1 ≤ (p.2.2 : ℕ) ∧ (p.2.2 : ℕ) ≤ n - (p.1 : ℕ))
    have hT_eq :
        (∑ j ∈ Finset.Ico 1 n, ∑ l ∈ Finset.range j, ∑ k ∈ Finset.Icc 1 (n - j),
          (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) =
        ∑ p ∈ P, (t (-(n : ℤ) + ((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ)) +
          t (((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ))) ^ 2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hJ :
          (∑ j ∈ Finset.Ico 1 n, ∑ l ∈ Finset.range j, ∑ k ∈ Finset.Icc 1 (n - j),
            (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) =
          ∑ j : Fin n, if 1 ≤ (j : ℕ) then
            ∑ l ∈ Finset.range (j : ℕ), ∑ k ∈ Finset.Icc 1 (n - (j : ℕ)),
              (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_Ico]; exact ⟨hj, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          (fun _ _ ↦ rfl) |>.symm
      rw [hJ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj1 : 1 ≤ (j : ℕ)
      · simp only [hj1, ↓reduceIte, true_and]
        have hL :
            (∑ l ∈ Finset.range (j : ℕ), ∑ k ∈ Finset.Icc 1 (n - (j : ℕ)),
              (t (-(n : ℤ) + (k : ℤ) + (l : ℤ)) + t ((k : ℤ) + (l : ℤ))) ^ 2) =
            ∑ l : Fin n, if (l : ℕ) < (j : ℕ) then
              ∑ k ∈ Finset.Icc 1 (n - (j : ℕ)),
                (t (-(n : ℤ) + (k : ℤ) + ((l : ℕ) : ℤ)) +
                  t ((k : ℤ) + ((l : ℕ) : ℤ))) ^ 2 else 0 := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun (l : Fin n) _ ↦ (l : ℕ))
            (fun l hl ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              exact Finset.mem_range.mpr hl)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, Nat.lt_trans (Finset.mem_range.mp hm) j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hL]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlj : (l : ℕ) < (j : ℕ)
        · simp only [hlj, ↓reduceIte, true_and]
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
            (fun k hk ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Finset.mem_Icc.mpr hk)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_Icc] at hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        · simp [hlj]
      · simp [hj1]
    rw [hT_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := P) (t := Finset.Ico 1 n)
      (g := fun p : Fin n × Fin n × Fin n ↦ (p.2.2 : ℕ) + (p.2.1 : ℕ))
      (f := fun p : Fin n × Fin n × Fin n ↦
        (t (-(n : ℤ) + ((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ)) +
          t (((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ))) ^ 2)
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; omega)
    rw [← hfib]
    have hfiber_eval :
        (∑ m ∈ Finset.Ico 1 n,
          ∑ p ∈ P.filter (fun p : Fin n × Fin n × Fin n ↦ (p.2.2 : ℕ) + (p.2.1 : ℕ) = m),
            (t (-(n : ℤ) + ((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ)) +
              t (((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ))) ^ 2) =
        ∑ m ∈ Finset.Ico 1 n,
          (m : ℝ) * ((n : ℝ) - (m : ℝ)) *
            (t (-(n : ℤ) + (m : ℤ)) + t (m : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hval :
          ∀ p ∈ P.filter (fun p : Fin n × Fin n × Fin n ↦ (p.2.2 : ℕ) + (p.2.1 : ℕ) = m),
            (t (-(n : ℤ) + ((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ)) +
              t (((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ))) ^ 2 =
            (t (-(n : ℤ) + (m : ℤ)) + t (m : ℤ)) ^ 2 := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hidx : ((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ) = (m : ℤ) := by omega
        have hidx1 : -(n : ℤ) + ((p.2.2 : ℕ) : ℤ) + ((p.2.1 : ℕ) : ℤ) = -(n : ℤ) + (m : ℤ) := by
          omega
        rw [hidx1, hidx]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard :
          P.filter (fun p : Fin n × Fin n × Fin n ↦ (p.2.2 : ℕ) + (p.2.1 : ℕ) = m) =
            Finset.image (fun q : Fin m × Fin (n - m) ↦
              ((⟨(m - ((q.1 : ℕ) + 1)) + 1 + (q.2 : ℕ), by omega⟩ : Fin n),
                (⟨m - ((q.1 : ℕ) + 1), by omega⟩ : Fin n),
                (⟨(q.1 : ℕ) + 1, by omega⟩ : Fin n))) Finset.univ := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hj1, hlj, hk1, hkj⟩, hsum⟩
          refine ⟨(⟨(p.2.2 : ℕ) - 1, by omega⟩, ⟨(p.1 : ℕ) - ((p.2.1 : ℕ) + 1), by omega⟩), ?_⟩
          ext <;> dsimp only <;> omega
        · rintro ⟨q, rfl⟩
          dsimp only; omega
      rw [hcard, Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ by
        have hk : (q₁.1 : ℕ) + 1 = (q₂.1 : ℕ) + 1 :=
          congrArg (fun p : Fin n × Fin n × Fin n ↦ (p.2.2 : ℕ)) h
        have hj : (m - ((q₁.1 : ℕ) + 1)) + 1 + (q₁.2 : ℕ) =
            (m - ((q₂.1 : ℕ) + 1)) + 1 + (q₂.2 : ℕ) :=
          congrArg (fun p : Fin n × Fin n × Fin n ↦ (p.1 : ℕ)) h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_sub hm.2.le]
    rw [hfiber_eval]
    refine Finset.sum_bij (fun m _ ↦ n - m)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
      (fun j hj ↦ ⟨n - j,
        by rw [Finset.mem_Ico] at hj ⊢; omega, by rw [Finset.mem_Ico] at hj; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Ico] at hm
    have hcast_nm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm.2.le
    have hidx1 : -(n : ℤ) + (m : ℤ) = -(((n - m : ℕ) : ℤ)) := by omega
    have hidx2 : (m : ℤ) = (n : ℤ) - (((n - m : ℕ) : ℤ)) := by omega
    rw [hcast_nm, hidx1, hidx2]
    ring
  -- Part B: `∑_{j=1}^{n-1} ∑_{k=j}^{n-1} (k - j) g(k) = ∑_{k=2}^{n-1} k(k - 1)/2 * g(k)`
  have hpartB :
      (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico j n,
        ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) =
      ∑ k ∈ Finset.Ico 2 n,
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2) := by
    let Q := Finset.univ.filter (fun p : Fin n × Fin n ↦
      1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ (p.2 : ℕ))
    have hQ_eq :
        (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico j n,
          ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) =
        ∑ p ∈ Q, (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) *
          (t ((p.2 : ℕ) : ℤ) ^ 2 + t (-((p.2 : ℕ) : ℤ)) ^ 2) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hJ :
          (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico j n,
            ((k : ℝ) - (j : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2)) =
          ∑ j : Fin n, if 1 ≤ (j : ℕ) then
            ∑ k ∈ Finset.Ico (j : ℕ) n,
              ((k : ℝ) - ((j : ℕ) : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2) else 0 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_Ico]; exact ⟨hj, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hJ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj1 : 1 ≤ (j : ℕ)
      · simp only [hj1, ↓reduceIte, true_and]
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [Finset.mem_Ico]; exact ⟨hk, k.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      · simp [hj1]
    rw [hQ_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Q) (t := Finset.Ico 1 n)
      (g := fun p : Fin n × Fin n ↦ (p.2 : ℕ))
      (f := fun p : Fin n × Fin n ↦
        (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) *
          (t ((p.2 : ℕ) : ℤ) ^ 2 + t (-((p.2 : ℕ) : ℤ)) ^ 2))
      (fun p hp ↦ by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; exact ⟨le_trans hp.1 hp.2, p.2.2⟩)
    rw [← hfib]
    have hfib_eval :
        (∑ k ∈ Finset.Ico 1 n,
          ∑ p ∈ Q.filter (fun p : Fin n × Fin n ↦ (p.2 : ℕ) = k),
            (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) *
              (t ((p.2 : ℕ) : ℤ) ^ 2 + t (-((p.2 : ℕ) : ℤ)) ^ 2)) =
        ∑ k ∈ Finset.Ico 1 n,
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk1 : 1 ≤ k := hk.1
      have hk2 : k < n := hk.2
      have hbij :
          (∑ p ∈ Q.filter (fun p : Fin n × Fin n ↦ (p.2 : ℕ) = k),
            (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) *
              (t ((p.2 : ℕ) : ℤ) ^ 2 + t (-((p.2 : ℕ) : ℤ)) ^ 2)) =
          (∑ r ∈ Finset.range k, (r : ℝ)) * (t (k : ℤ) ^ 2 + t (-(k : ℤ)) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun p _ ↦ k - (p.1 : ℕ))
          (fun p hp ↦ by
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Finset.mem_range]; omega)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          (fun r hr ↦ by
            rw [Finset.mem_range] at hr
            refine ⟨(⟨k - r, by omega⟩, ⟨k, hk2⟩), ?_, ?_⟩
            · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨by omega, by omega⟩, trivial⟩
            · change k - (k - r) = r; omega)
          (fun p hp ↦ by
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases hp with ⟨⟨hj1, hjk⟩, rfl⟩
            have hcast : ((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ) =
                (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) := (Nat.cast_sub hjk).symm
            rw [hcast])
      rw [hbij]
      congr 1
      have htri : 2 * ∑ r ∈ Finset.range k, (r : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hnat := Finset.sum_range_id_mul_two k
        have hreal : ((∑ r ∈ Finset.range k, r) * 2 : ℕ) = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hk1,
          Nat.cast_one] at hreal
        linarith
      linarith
    rw [hfib_eval]
    by_cases hn2 : 2 ≤ n
    · rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hn2,
        Finset.sum_Ico_succ_top (le_refl _)]
      simp
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
  -- Part C: `∑_{j=1}^{n-1} ∑_{k=1}^{j-1} (j - k) g(n - k) = ∑_{r=2}^{n-1} r(r - 1)/2 * g(r)`
  have hpartC :
      (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico 1 j,
        ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2)) =
      ∑ r ∈ Finset.Ico 2 n,
        ((r : ℝ) * ((r : ℝ) - 1) / 2) * (t (r : ℤ) ^ 2 + t (-(r : ℤ)) ^ 2) := by
    let R := Finset.univ.filter (fun p : Fin n × Fin n ↦
      1 ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < (p.1 : ℕ))
    have hR_eq :
        (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico 1 j,
          ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2)) =
        ∑ p ∈ R, (((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) *
          (t ((n : ℤ) - ((p.2 : ℕ) : ℤ)) ^ 2 + t (-((n : ℤ) - ((p.2 : ℕ) : ℤ))) ^ 2) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hJ :
          (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico 1 j,
            ((j : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2)) =
          ∑ j : Fin n, if 1 ≤ (j : ℕ) then
            ∑ k ∈ Finset.Ico 1 (j : ℕ),
              (((j : ℕ) : ℝ) - (k : ℝ)) * (t ((n : ℤ) - (k : ℤ)) ^ 2 + t (-((n : ℤ) - (k : ℤ))) ^ 2)
          else 0 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_Ico]; exact ⟨hj, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hJ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj1 : 1 ≤ (j : ℕ)
      · simp only [hj1, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [Finset.mem_Ico]; exact hk)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, Nat.lt_trans (Finset.mem_Ico.mp hm).2 j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      · simp only [hj1, ↓reduceIte]
        refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        have hfalse : ¬(1 ≤ (x : ℕ) ∧ x < j) := fun h ↦ hj1 (le_trans h.1 (Nat.le_of_lt h.2))
        simp [hfalse]
    rw [hR_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := R) (t := Finset.Ico 1 n)
      (g := fun p : Fin n × Fin n ↦ n - (p.2 : ℕ))
      (f := fun p : Fin n × Fin n ↦
        (((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) *
          (t ((n : ℤ) - ((p.2 : ℕ) : ℤ)) ^ 2 + t (-((n : ℤ) - ((p.2 : ℕ) : ℤ))) ^ 2))
      (fun p hp ↦ by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; omega)
    rw [← hfib]
    have hfib_eval :
        (∑ r ∈ Finset.Ico 1 n,
          ∑ p ∈ R.filter (fun p : Fin n × Fin n ↦ n - (p.2 : ℕ) = r),
            (((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) *
              (t ((n : ℤ) - ((p.2 : ℕ) : ℤ)) ^ 2 + t (-((n : ℤ) - ((p.2 : ℕ) : ℤ))) ^ 2)) =
        ∑ r ∈ Finset.Ico 1 n,
          ((r : ℝ) * ((r : ℝ) - 1) / 2) * (t (r : ℤ) ^ 2 + t (-(r : ℤ)) ^ 2) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hr1 : 1 ≤ r := hr.1
      have hr2 : r < n := hr.2
      have hbij :
          (∑ p ∈ R.filter (fun p : Fin n × Fin n ↦ n - (p.2 : ℕ) = r),
            (((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) *
              (t ((n : ℤ) - ((p.2 : ℕ) : ℤ)) ^ 2 + t (-((n : ℤ) - ((p.2 : ℕ) : ℤ))) ^ 2)) =
          (∑ d ∈ Finset.Ico 1 r, (d : ℝ)) * (t (r : ℤ) ^ 2 + t (-(r : ℤ)) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun p _ ↦ (p.1 : ℕ) - (p.2 : ℕ))
          (fun p hp ↦ by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Finset.mem_Ico]; omega)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          (fun d hd ↦ by
            rw [Finset.mem_Ico] at hd
            refine ⟨(⟨(n - r) + d, by omega⟩, ⟨n - r, by omega⟩), ?_, ?_⟩
            · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · change ((n - r) + d) - (n - r) = d; omega)
          (fun p hp ↦ by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases hp with ⟨⟨hk1, hkj⟩, hr_eq⟩
            have hcast : ((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) =
                (((p.1 : ℕ) - (p.2 : ℕ) : ℕ) : ℝ) := (Nat.cast_sub hkj.le).symm
            have hidx : (n : ℤ) - ((p.2 : ℕ) : ℤ) = (r : ℤ) := by omega
            rw [hcast, hidx])
      rw [hbij]
      congr 1
      have hico_range : ∑ d ∈ Finset.Ico 1 r, (d : ℝ) = ∑ d ∈ Finset.range r, (d : ℝ) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) hr1,
          Finset.sum_Ico_succ_top (le_refl _)]
        simp
      have htri : 2 * ∑ d ∈ Finset.range r, (d : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        have hnat := Finset.sum_range_id_mul_two r
        have hreal : ((∑ d ∈ Finset.range r, d) * 2 : ℕ) = ((r * (r - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hr1,
          Nat.cast_one] at hreal
        linarith
      linarith
    rw [hfib_eval]
    by_cases hn2 : 2 ≤ n
    · rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hn2,
        Finset.sum_Ico_succ_top (le_refl _)]
      simp
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
  rw [hpartA, hpartB, hpartC, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For $t \in \ell^1(\mathbb{Z})$, the normalized sum of squared Hilbert–Schmidt block differences
vanishes as $n \to \infty$:
$$\lim_{n \to \infty} \frac{1}{n^2} \sum_{j=1}^{n-1}
  \left| (T_{-j}^{(n)} \oplus T_{n-j}^{(n)}) - C^{(n)} \right|^2 = 0.$$ -/
theorem tendsto_sum_hsNorm_cpToeplitzCyclicBlock_sub_sq {t : ℤ → ℝ}
    (ht : Summable (fun m : ℤ ↦ |t m|)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if hn : n = 0 then 0
        else
          have : NeZero n := ⟨hn⟩
          (1 / ((n : ℝ) ^ 2)) *
            ∑ j ∈ (Finset.Ico 1 n).attach,
              hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
                grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2)
      Filter.atTop (nhds 0) := by
  have hpos : Summable (fun m : ℕ ↦ |t (m : ℤ)|) :=
    ht.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
  have hneg : Summable (fun m : ℕ ↦ |t (-(m : ℤ))|) :=
    ht.comp_injective (fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h))
  have hsq_pos : Summable (fun m : ℕ ↦ t (m : ℤ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun m ↦ by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right
          (hpos.le_tsum m fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
      (hpos.mul_left _)
  have hsq_neg : Summable (fun m : ℕ ↦ t (-(m : ℤ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun m ↦ by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right
          (hneg.le_tsum m fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
      (hneg.mul_left _)
  have hkron :
      Filter.Tendsto
        (fun n : ℕ ↦
          5 * ((1 / (n : ℝ)) *
            ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2)))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_mul_sum_mul_of_summable
      (fun m ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (hsq_pos.add hsq_neg)).const_mul 5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkron
    (fun n ↦ ?_) (fun n ↦ ?_)
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [sum_hsNorm_cpToeplitzCyclicBlock_sub_sq]
      have h1 :
          2 * (∑ j ∈ Finset.Ico 1 n,
                (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2) ≤
            4 * (n : ℝ) *
              ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2) := by
        have hterm :
            ∀ j ∈ Finset.Ico 1 n,
              (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2 ≤
                2 * (n : ℝ) * ((j : ℝ) * t (-(j : ℤ)) ^ 2) +
                  2 * (n : ℝ) * (((n : ℝ) - (j : ℝ)) * t ((n : ℤ) - (j : ℤ)) ^ 2) := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hnj0 : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
            have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj.2.le
            linarith
          have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj.2.le
          have hnjn : (n : ℝ) - (j : ℝ) ≤ (n : ℝ) := by linarith
          have hsq_le :
              (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2 ≤
                2 * t (-(j : ℤ)) ^ 2 + 2 * t ((n : ℤ) - (j : ℤ)) ^ 2 := by
            nlinarith [sq_nonneg (t (-(j : ℤ)) - t ((n : ℤ) - (j : ℤ)))]
          have ha : (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (2 * t (-(j : ℤ)) ^ 2) ≤
              2 * (n : ℝ) * ((j : ℝ) * t (-(j : ℤ)) ^ 2) := by
            have : (j : ℝ) * ((n : ℝ) - (j : ℝ)) ≤ (n : ℝ) * (j : ℝ) := by nlinarith
            nlinarith [sq_nonneg (t (-(j : ℤ)))]
          have hb : (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (2 * t ((n : ℤ) - (j : ℤ)) ^ 2) ≤
              2 * (n : ℝ) * (((n : ℝ) - (j : ℝ)) * t ((n : ℤ) - (j : ℤ)) ^ 2) := by
            have : (j : ℝ) * ((n : ℝ) - (j : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - (j : ℝ)) := by nlinarith
            nlinarith [sq_nonneg (t ((n : ℤ) - (j : ℤ)))]
          calc (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2
              ≤ (j : ℝ) * ((n : ℝ) - (j : ℝ)) *
                  (2 * t (-(j : ℤ)) ^ 2 + 2 * t ((n : ℤ) - (j : ℤ)) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hj0 hnj0)
            _ = (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (2 * t (-(j : ℤ)) ^ 2) +
                  (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (2 * t ((n : ℤ) - (j : ℤ)) ^ 2) := by ring
            _ ≤ 2 * (n : ℝ) * ((j : ℝ) * t (-(j : ℤ)) ^ 2) +
                  2 * (n : ℝ) * (((n : ℝ) - (j : ℝ)) * t ((n : ℤ) - (j : ℤ)) ^ 2) :=
                add_le_add ha hb
        have hsum_rev :
            (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ)) * t ((n : ℤ) - (j : ℤ)) ^ 2) =
              ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * t (m : ℤ) ^ 2 := by
          refine Finset.sum_bij (fun j _ ↦ n - j)
            (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
            (fun m hm ↦ ⟨n - m,
              by rw [Finset.mem_Ico] at hm ⊢; omega,
              by rw [Finset.mem_Ico] at hm; omega⟩)
            (fun j hj ↦ ?_)
          rw [Finset.mem_Ico] at hj
          have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
          have hidx : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
          rw [hcast, hidx]
        calc 2 * (∑ j ∈ Finset.Ico 1 n,
              (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2)
            ≤ 2 * ∑ j ∈ Finset.Ico 1 n,
                (2 * (n : ℝ) * ((j : ℝ) * t (-(j : ℤ)) ^ 2) +
                  2 * (n : ℝ) * (((n : ℝ) - (j : ℝ)) * t ((n : ℤ) - (j : ℤ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_two
          _ = 4 * (n : ℝ) *
                ((∑ j ∈ Finset.Ico 1 n, (j : ℝ) * t (-(j : ℤ)) ^ 2) +
                  ∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ)) * t ((n : ℤ) - (j : ℤ)) ^ 2) := by
              rw [Finset.sum_add_distrib]
              simp_rw [← Finset.mul_sum]
              ring
          _ = 4 * (n : ℝ) *
                ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2) := by
              rw [hsum_rev, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 :
          (∑ j ∈ Finset.Ico 2 n, (j : ℝ) * ((j : ℝ) - 1) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2)) ≤
            (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2) := by
        calc (∑ j ∈ Finset.Ico 2 n, (j : ℝ) * ((j : ℝ) - 1) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2))
            ≤ ∑ j ∈ Finset.Ico 2 n, (n : ℝ) * ((j : ℝ) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have hjn : (j : ℝ) - 1 ≤ (n : ℝ) := by
                have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj.2.le
                linarith
              have hmul : (j : ℝ) * ((j : ℝ) - 1) ≤ (n : ℝ) * (j : ℝ) := by nlinarith
              calc (j : ℝ) * ((j : ℝ) - 1) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2)
                  ≤ (n : ℝ) * (j : ℝ) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2) :=
                    mul_le_mul_of_nonneg_right hmul (add_nonneg (sq_nonneg _) (sq_nonneg _))
                _ = (n : ℝ) * ((j : ℝ) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2)) := by ring
          _ = (n : ℝ) *
                ∑ j ∈ Finset.Ico 2 n, (j : ℝ) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2) := by
              rw [← Finset.mul_sum]
          _ ≤ (n : ℝ) *
                ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hnpos.le
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico (by omega) le_rfl) fun _ _ _ ↦ by positivity
      calc (1 / ((n : ℝ) ^ 2)) *
            (2 * (∑ j ∈ Finset.Ico 1 n,
                  (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))) ^ 2) +
              ∑ j ∈ Finset.Ico 2 n, (j : ℝ) * ((j : ℝ) - 1) * (t (j : ℤ) ^ 2 + t (-(j : ℤ)) ^ 2))
          ≤ (1 / ((n : ℝ) ^ 2)) *
              (4 * (n : ℝ) *
                  (∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2)) +
                (n : ℝ) *
                  ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = 5 * ((1 / (n : ℝ)) *
              ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (t (m : ℤ) ^ 2 + t (-(m : ℤ)) ^ 2)) := by
            field_simp [hnpos.ne']
            ring

/-- If $t = \{t_m\}_{m \in \mathbb{Z}} \in \ell^1(\mathbb{Z})$, then the sequence of Toeplitz
superoperators $\{\Phi^{(n)}\}_{n \ge 1}$ is asymptotically equivalent to the sequence of
circulant superoperators $\{\tilde{\Phi}^{(n)}\}_{n \ge 1}$ constructed from Gray's circulant
coefficients: $\Phi^{(n)} \sim \tilde{\Phi}^{(n)}$ (with both sequences completely positive
whenever $t_m \ge 0$ for all $m \in \mathbb{Z}$, by `isCompletelyPositive_cpToeplitzOp`
and `isCompletelyPositive_cpCirculantOp`). -/
theorem asymptoticallyEquivalent_cpToeplitzOp_cpCirculantOp {t : ℤ → ℝ}
    (ht : Summable (fun m : ℤ ↦ |t m|)) :
    AsymptoticallyEquivalent (d := fun n ↦ n ^ 2)
      (fun n ↦ stdSuperopMatrixFin n (cpToeplitzOp n t))
      (fun n ↦ stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) := by
  let tC : ℤ → ℂ := fun m ↦ (t m : ℂ)
  have htC : Summable (fun m : ℤ ↦ ‖tC m‖) := by
    simpa [tC, Complex.norm_real] using ht
  refine AsymptoticallyEquivalent.of_le_bound (M := ∑' m : ℤ, ‖tC m‖) ?_ ?_
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    rw [cpToeplitzOp_l2OpNorm, cpCirculantOp_l2OpNorm, circulantOfReal_grayCirculantCoeffReal]
    exact ⟨l2OpNorm_toeplitz_le_tsum htC n, l2OpNorm_grayCirculantMatrix_le_tsum htC n⟩
  · have hsq_tendsto :
        Filter.Tendsto
          (fun n : ℕ ↦
            normHsNorm (n ^ 2)
              (stdSuperopMatrixFin n (cpToeplitzOp n t) -
                stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) ^ 2)
          Filter.atTop (nhds 0) := by
      have hterm1 :
          Filter.Tendsto
            (fun n : ℕ ↦
              (1 / (n : ℝ)) * normHsNorm n (Matrix.toeplitz n tC - grayCirculantMatrix tC n) ^ 2)
            Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
          simpa [one_div, Function.comp_def] using
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h1 :
            Filter.Tendsto
              (fun n : ℕ ↦ normHsNorm n (Matrix.toeplitz n tC - grayCirculantMatrix tC n) ^ 2)
              Filter.atTop (nhds 0) := by
          simpa using (tendsto_normHsNorm_toeplitz_sub_grayCirculantMatrix htC).pow 2
        simpa using h0.mul h1
      have h_eq :
          ∀ᶠ n : ℕ in Filter.atTop,
            normHsNorm (n ^ 2)
              (stdSuperopMatrixFin n (cpToeplitzOp n t) -
                stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) ^ 2 =
            (1 / (n : ℝ)) * normHsNorm n (Matrix.toeplitz n tC - grayCirculantMatrix tC n) ^ 2 +
              (if hn : n = 0 then 0
               else
                 have : NeZero n := ⟨hn⟩
                 (1 / ((n : ℝ) ^ 2)) *
                   ∑ j ∈ (Finset.Ico 1 n).attach,
                     hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
                       grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : n ≠ 0 := by omega
        have : NeZero n := ⟨hn0⟩
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hsub :
            stdSuperopMatrixFin n (cpToeplitzOp n t) -
              stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n)) =
            stdSuperopMatrixFin n
              (cpToeplitzOp n t - cpCirculantOp n (grayCirculantCoeffReal t n)) := by
          ext; simp [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply]
        simp only [hn0, ↓reduceDIte]
        rw [normHsNorm_sq, Nat.cast_pow, hsub, stdSuperopMatrixFin_def, hsNorm_reindex,
          ← hsNorm_reindex (cyclicCoordEquiv n).symm (cyclicCoordEquiv n).symm,
          ← cyclicSuperopMatrix_eq_reindex, cyclicSuperopMatrix_cpToeplitzOp_sub_cpCirculantOp,
          hsNorm_reindex, hsNorm_blockDiagonal'_sq,
          Fintype.sum_eq_add_sum_compl (⟨0, by omega⟩ : Fin n)]
        have h0block :
            hsNorm (cpToeplitzCyclicBlock t n ⟨0, by omega⟩ -
              grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2 =
              (n : ℝ) * normHsNorm n (Matrix.toeplitz n tC - grayCirculantMatrix tC n) ^ 2 := by
          have h0eq : cpToeplitzCyclicBlock t n ⟨0, by omega⟩ = Matrix.toeplitz n tC := by
            simp [cpToeplitzCyclicBlock_def, toeplitzOfReal_def, tC]
          rw [h0eq, normHsNorm_sq]
          change hsNorm (Matrix.toeplitz n tC - grayCirculantMatrix tC n) ^ 2 = _
          field_simp [hnpos.ne']
        have hcompl :
            (∑ j ∈ ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n))ᶜ,
              hsNorm (cpToeplitzCyclicBlock t n j -
                grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2) =
            ∑ j ∈ (Finset.Ico 1 n).attach,
              hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
                grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2 := by
          refine Finset.sum_bij
            (fun (j : Fin n) hj ↦
              (⟨(j : ℕ), by
                simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff] at hj
                rw [Finset.mem_Ico]; exact ⟨by omega, j.2⟩⟩ : {x // x ∈ Finset.Ico 1 n}))
            (fun _ _ ↦ Finset.mem_attach _ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
            (fun ⟨m, hm⟩ _ ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
              by
                simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff]
                rw [Finset.mem_Ico] at hm; omega,
              Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [h0block, hcompl]
        field_simp [hnpos.ne']
      have hsum_tendsto :
          Filter.Tendsto
            (fun n : ℕ ↦
              (1 / (n : ℝ)) * normHsNorm n (Matrix.toeplitz n tC - grayCirculantMatrix tC n) ^ 2 +
                (if hn : n = 0 then 0
                 else
                   have : NeZero n := ⟨hn⟩
                   (1 / ((n : ℝ) ^ 2)) *
                     ∑ j ∈ (Finset.Ico 1 n).attach,
                       hsNorm (cpToeplitzCyclicBlock t n ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ -
                         grayCirculantMatrix (fun m ↦ (t m : ℂ)) n) ^ 2))
            Filter.atTop (nhds 0) := by
        simpa using hterm1.add (tendsto_sum_hsNorm_cpToeplitzCyclicBlock_sub_sq ht)
      exact hsum_tendsto.congr' (h_eq.mono fun _ h ↦ h.symm)
    have hsqrt := hsq_tendsto.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (normHsNorm_nonneg _ _)

end BlockDifferenceAndAsymptoticEquivalence

end Papers.arxiv_2305_10514
end
