module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Infinite Primes From Integer
   Partitions", arXiv:2311.03322 (v3), https://arxiv.org/abs/2311.03322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03322.Bijection

import TauCeti.Combinatorics.Young.Diagram

/-!
# Monotonicity of $\mathcal{F}^{-1}$ and Width Bound via $p_w$

This module formalizes Lemma 1 (monotonicity and strict monotonicity of $\mathcal{F}^{-1}$) and
the $p_{\mathrm{width}(\mathcal{F}(n))} \le n$ width characterization from Section 3 of Anton
Shakov's *Infinite Primes From Integer Partitions* (`arXiv:2311.03322v3`), deriving them from
`Papers.arxiv_2311_03322.infinite_primes` and re-exporting `Papers.arxiv_2311_03322.PartitionBound`
and `Papers.arxiv_2311_03322.Bijection`.

## Main declarations

- `Papers.arxiv_2311_03322.ferrersInv_mono`, `Papers.arxiv_2311_03322.ferrersInv_strictMono`:
  Lemma 1, monotonicity and strict monotonicity of $\mathcal{F}^{-1}$ with respect to Ferrers
  diagram containment.
- `Papers.arxiv_2311_03322.nthPrime_width_le`: $\mathcal{F}(p_w)$ is the least Ferrers diagram
  of width $\ge w$, so $p_{\mathrm{width}(\mathcal{F}(n))} \le n$ for every $n > 1$.

## Source correspondence

- `main.tex`, Section 3 (Lemma 1): `ferrersInv_mono`, `ferrersInv_strictMono`.
- `main.tex`, Section 3 (Theorem 1 proof): `nthPrime_width_le` (and re-exported Theorem 1,
  Lemma 2, and `infinite_primes` from `Papers.arxiv_2311_03322.PartitionBound`).
-/

public section

namespace Papers.arxiv_2311_03322

/-! ### Monotonicity of $\mathcal{F}^{-1}$ on Ferrers Diagrams (Lemma 1) -/

private theorem list_prod_le_of_prefix :
    ∀ {L₁ L₂ : List ℕ} (hlen : L₁.length ≤ L₂.length),
      (∀ x ∈ L₂, 1 ≤ x) →
      (∀ (i : ℕ) (hi : i < L₁.length), L₁[i] ≤ L₂[i]'(hi.trans_le hlen)) →
      L₁.prod ≤ L₂.prod
  | [], [], _, _, _ => le_rfl
  | [], b :: ys, _, hpos, _ => by
      have hb : 1 ≤ b := hpos b List.mem_cons_self
      have hys : 1 ≤ ys.prod :=
        list_prod_le_of_prefix (L₁ := []) (Nat.zero_le _)
          (fun y hy ↦ hpos y (List.mem_cons_of_mem b hy))
          fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
      simpa using Nat.mul_le_mul hb hys
  | a :: xs, b :: ys, hlen, hpos, hle => by
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have hlen' : xs.length ≤ ys.length := Nat.succ_le_succ_iff.mp hlen
      have hpos' : ∀ y ∈ ys, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem b hy)
      have hle' : ∀ (i : ℕ) (hi : i < xs.length), xs[i] ≤ ys[i]'(hi.trans_le hlen') := by
        intro i hi
        exact hle (i + 1) (Nat.succ_lt_succ hi)
      simpa using Nat.mul_le_mul hab (list_prod_le_of_prefix hlen' hpos' hle')

/-- Lemma 1: if $f \subseteq g$ as Ferrers diagrams, then
$\mathcal{F}^{-1}(f) \le \mathcal{F}^{-1}(g)$. -/
theorem ferrersInv_mono : Monotone ferrersInv := by
  intro f g hfg
  obtain ⟨hlen, hrow⟩ := le_iff_rowLens.mp hfg
  change (ferrersInv f : ℕ) ≤ (ferrersInv g : ℕ)
  rw [coe_ferrersInv, coe_ferrersInv]
  refine list_prod_le_of_prefix (by simpa using hlen) ?_ ?_
  · intro p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact (Nat.nth_mem_of_infinite infinite_primes (k - 1)).one_lt.le
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hfk : 0 < f.rowLens[i] := f.pos_of_mem_rowLens _ (List.getElem_mem hi)
    have hle_i : f.rowLens[i] ≤ g.rowLens[i]'(hi.trans_le hlen) := hrow i hi
    rcases eq_or_lt_of_le hle_i with heq | hlt
    · simp [heq]
    · have hsub : f.rowLens[i] - 1 < g.rowLens[i]'(hi.trans_le hlen) - 1 := by omega
      exact (Nat.nth_strictMono infinite_primes hsub).le

/-- Strict version of Lemma 1: if $f \subset g$ properly, then
$\mathcal{F}^{-1}(f) < \mathcal{F}^{-1}(g)$. -/
theorem ferrersInv_strictMono : StrictMono ferrersInv := by
  intro f g hlt
  refine lt_of_le_of_ne (ferrersInv_mono hlt.le) fun heq ↦ hlt.ne ?_
  have h := congrArg ferrers heq
  simpa using h

/-- $\mathcal{F}(p_w)$ is the least Ferrers diagram of width $\ge w$, so
$p_{\mathrm{width}(\mathcal{F}(n))} \le n$ for every $n > 1$. -/
theorem nthPrime_width_le (n : ℕ+) (hn : n ≠ 1) :
    nthPrime ⟨width (ferrers n), Nat.pos_of_ne_zero fun hw ↦ hn <| by
      apply ferrers_injective
      rw [ferrers_one]
      exact (width_eq_zero_iff _).mp hw⟩ ≤ (n : ℕ) := by
  have hwpos : 0 < width (ferrers n) := Nat.pos_of_ne_zero fun hw ↦ hn <| by
    apply ferrers_injective
    rw [ferrers_one]
    exact (width_eq_zero_iff _).mp hw
  let w : ℕ+ := ⟨width (ferrers n), hwpos⟩
  have hrect : rectangle 1 w ≤ ferrers n := by
    rw [YoungDiagram.le_iff_forall_rowLen_le]
    intro r
    rw [rowLen_rectangle]
    split_ifs with hr
    · have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      subst hr0
      dsimp only [w]
      rw [← width_def]
      exact le_rfl
    · exact Nat.zero_le _
  have hmono : ferrersInv (rectangle 1 w) ≤ ferrersInv (ferrers n) := ferrersInv_mono hrect
  have hleft : ferrersInv (ferrers (⟨nthPrime w, pos_nthPrime w⟩ : ℕ+)) =
      (⟨nthPrime w, pos_nthPrime w⟩ : ℕ+) :=
    ferrersInv_ferrers _
  rw [← ferrers_nthPrime w, hleft, ferrersInv_ferrers] at hmono
  exact hmono

end Papers.arxiv_2311_03322
