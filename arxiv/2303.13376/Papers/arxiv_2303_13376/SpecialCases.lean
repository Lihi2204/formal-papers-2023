module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yudhisthira Jamudulia, "Congruence
   properties on the parity of the numbers of $(a,b,m)$-copartitions of $n$", arXiv:2303.13376,
   https://arxiv.org/abs/2303.13376. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13376.Basic
public import Papers.arxiv_2303_13376.Dissection
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PaperLib.Combinatorics.Enumerative.Partition

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Cases of Copartition Counts ($m = 1$)

Formalization of the introductory partition generating-series reciprocity and the special-case
evaluations of $cp_{1,1,1}(n)$, $cp_{0,1,1}(n)$, and $cp_{0,0,1}(n)$ from Section 1 of
Yudhisthira Jamudulia, *"Congruence properties on the parity of the numbers of
$(a,b,m)$-copartitions of $n$"* (`arXiv:2303.13376v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13376.partitionSeries_mul_fSeries_one`,
  `Papers.arxiv_2303_13376.fSeries_one_mul_partitionSeries`:
  reciprocity $(\sum_{n \ge 0} p(n) q^n) \cdot (q; q)_\infty = 1$ in `R⟦X⟧`.
* `Papers.arxiv_2303_13376.durfeeHookEquiv`: explicit equivalence between pairs $(\gamma, \sigma)$
  of positive multisets with $|\sigma| = s$ and $\sum \gamma + |\gamma| s + \sum \sigma = k + s$
  ($1 \le s$) and `Nat.Partition k`.
* `Papers.arxiv_2303_13376.cp_one_one_one`: $cp_{1,1,1}(n) = \sum_{k=0}^{n} p(k)$.
* `Papers.arxiv_2303_13376.cp_zero_one_one`, `Papers.arxiv_2303_13376.cp_zero_one_one_divisors`:
  $cp_{0,1,1}(n) = \sum_{k=0}^{n-1} p(k) \, d(n - k)$.
* `Papers.arxiv_2303_13376.cp_zero_zero_one_add_partition`,
  `Papers.arxiv_2303_13376.cp_zero_zero_one`,
  `Papers.arxiv_2303_13376.cp_zero_zero_one_divisors`:
  $cp_{0,0,1}(n) + p(n) = 2 \, cp_{0,1,1}(n)$ and
  $cp_{0,0,1}(n) = -p(n) + 2 \sum_{k=0}^{n-1} p(k) \, d(n - k)$ ($1 \le n$).
* `Papers.arxiv_2303_13376.cp_1_1_1_4`, `Papers.arxiv_2303_13376.cp_0_1_1_4`,
  `Papers.arxiv_2303_13376.cp_0_0_1_4`: exact evaluations at $n = 4$ ($12$, $12$, and $19$).

## Source correspondence

Source file: `main.tex` (`arXiv:2303.13376v1`):
* Lines `60-67` ($\sum_{n=0}^{\infty} p(n) q^n = 1 / (q; q)_\infty$):
  `partitionSeries_mul_fSeries_one`, `fSeries_one_mul_partitionSeries`.
* Lines `98-102` ($\cite[\text{Theorem 4.5}]{b1}$): `cp_one_one_one`.
* Lines `104-109` ($\cite[\text{Theorem 4.10}]{b1}$): `cp_zero_one_one`, `cp_zero_one_one_divisors`.
* Lines `111-116` ($\cite[\text{Theorem 4.16}]{b1}$, $n \ge 1$):
  `cp_zero_zero_one_add_partition`, `cp_zero_zero_one`, `cp_zero_zero_one_divisors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13376

open scoped Finset

/-! ### Partition Generating Series Reciprocity -/

/-- Over any commutative ring `R`, `Nat.Partition.partitionSeries R` and `fSeries R 1` satisfy
$(\sum_{n=0}^{\infty} p(n) X^n) \cdot (X; X)_\infty = 1$. -/
theorem partitionSeries_mul_fSeries_one (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R * fSeries R 1 one_ne_zero = 1 := by
  rw [fSeries_one R]; exact Nat.Partition.partitionSeries_mul_pentagonalSeries R

/-- Commuted reciprocity $(X; X)_\infty \cdot (\sum_{n=0}^{\infty} p(n) X^n) = 1$ in `R⟦X⟧`. -/
theorem fSeries_one_mul_partitionSeries (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero * Nat.Partition.partitionSeries R = 1 := by
  rw [fSeries_one R]; exact Nat.Partition.pentagonalSeries_mul_partitionSeries R

/-! ### Partition Conjugation and the Durfee-Hook Equivalence -/

private lemma rowLen_zero_ofPartition_eq_iff {m s : ℕ} (hs : 1 ≤ s) (p : Nat.Partition m) :
    (YoungDiagram.ofPartition p).rowLen 0 = s ↔ (∀ x ∈ p.parts, x ≤ s) ∧ s ∈ p.parts := by
  set D := YoungDiagram.ofPartition p
  have hmem : ∀ x, x ∈ p.parts ↔ x ∈ D.rowLens := fun x ↦ by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
  have hlen_of : 0 < D.rowLen 0 → 0 < D.rowLens.length := fun h0 ↦ by
    rw [D.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
    exact YoungDiagram.mem_iff_lt_rowLen.mpr h0
  refine ⟨fun heq ↦ ⟨fun x hx ↦ ?_, ?_⟩, fun ⟨hle, hsm⟩ ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.mp ((hmem x).mp hx)
    rw [YoungDiagram.get_rowLens]; exact (D.rowLen_anti 0 i (Nat.zero_le i)).trans heq.le
  · have hl := hlen_of (by omega)
    exact (hmem s).mpr (heq ▸ D.get_rowLens (h := hl) ▸ List.getElem_mem hl)
  · obtain ⟨i, _, hget⟩ := List.mem_iff_getElem.mp ((hmem s).mp hsm)
    have hs_le : s ≤ D.rowLen 0 := by
      rw [← hget, YoungDiagram.get_rowLens]; exact D.rowLen_anti 0 i (Nat.zero_le i)
    have hl := hlen_of (by omega)
    exact le_antisymm (hle _ ((hmem _).mpr (D.get_rowLens (h := hl) ▸ List.getElem_mem hl))) hs_le

private lemma conjugate_parts_eq_of_parts_eq {m n : ℕ} {p : Nat.Partition m} {q : Nat.Partition n}
    (h : p.parts = q.parts) : p.conjugate.parts = q.conjugate.parts := by
  have hm : m = n := by rw [← p.parts_sum, ← q.parts_sum, h]
  subst hm; rw [Nat.Partition.ext h]

private def consPartition {s : ℕ} (hs : 1 ≤ s) (M : Multiset ℕ) (hM : ∀ x ∈ M, 1 ≤ x) :
    Nat.Partition (s + M.sum) :=
  ⟨s ::ₘ M, fun hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ hs) (hM _), Multiset.sum_cons s M⟩

private def boundedPosMultisetEquiv {s : ℕ} (hs : 1 ≤ s) :
    { M : Multiset ℕ // ∀ x ∈ M, 1 ≤ x ∧ x ≤ s } ≃
      { σ : Multiset ℕ // σ.card = s ∧ ∀ y ∈ σ, 1 ≤ y } where
  toFun M :=
    let p := consPartition hs M.1 fun x hx ↦ (M.2 x hx).1
    ⟨p.conjugate.parts, by
      rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.colLen_transpose, rowLen_zero_ofPartition_eq_iff hs]
      exact ⟨fun x hx ↦ (Multiset.mem_cons.mp hx).elim le_of_eq fun h ↦ (M.2 x h).2,
        Multiset.mem_cons_self s M.1⟩,
     fun _ hy ↦ p.conjugate.parts_pos hy⟩
  invFun σ :=
    let q : Nat.Partition σ.1.sum := ⟨σ.1, fun hy ↦ σ.2.2 _ hy, rfl⟩
    have hrow : (YoungDiagram.ofPartition q.conjugate).rowLen 0 = s := by
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
        YoungDiagram.colLen_zero_ofPartition]; exact σ.2.1
    have hle := ((rowLen_zero_ofPartition_eq_iff hs q.conjugate).mp hrow).1
    ⟨q.conjugate.parts.erase s, fun x hx ↦
      ⟨q.conjugate.parts_pos (Multiset.mem_of_mem_erase hx), hle x (Multiset.mem_of_mem_erase hx)⟩⟩
  left_inv M := by
    apply Subtype.ext; dsimp only
    let p := consPartition hs M.1 fun x hx ↦ (M.2 x hx).1
    let q : Nat.Partition p.conjugate.parts.sum := ⟨p.conjugate.parts, p.conjugate.parts_pos, rfl⟩
    change q.conjugate.parts.erase s = M.1
    rw [conjugate_parts_eq_of_parts_eq (p := q) (q := p.conjugate) rfl, p.conjugate_conjugate]
    exact Multiset.erase_cons_head s M.1
  right_inv σ := by
    apply Subtype.ext; dsimp only
    let q : Nat.Partition σ.1.sum := ⟨σ.1, fun hy ↦ σ.2.2 _ hy, rfl⟩
    have hrow : (YoungDiagram.ofPartition q.conjugate).rowLen 0 = s := by
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
        YoungDiagram.colLen_zero_ofPartition]; exact σ.2.1
    have hs_mem := ((rowLen_zero_ofPartition_eq_iff hs q.conjugate).mp hrow).2
    let p := consPartition hs (q.conjugate.parts.erase s) fun _ h ↦
      q.conjugate.parts_pos (Multiset.mem_of_mem_erase h)
    change p.conjugate.parts = σ.1
    rw [conjugate_parts_eq_of_parts_eq (p := p) (q := q.conjugate) (Multiset.cons_erase hs_mem),
      q.conjugate_conjugate]

private lemma sum_boundedPosMultisetEquiv {s : ℕ} (hs : 1 ≤ s)
    (M : { M : Multiset ℕ // ∀ x ∈ M, 1 ≤ x ∧ x ≤ s }) :
    (boundedPosMultisetEquiv hs M).1.sum = s + M.1.sum := Nat.Partition.parts_sum _

private lemma sum_map_add_const (s : ℕ) (γ : Multiset ℕ) :
    (γ.map (· + s)).sum = γ.sum + γ.card * s := by
  induction γ using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring

private lemma sum_map_sub_add_card_mul {s : ℕ} {M : Multiset ℕ} (h : ∀ x ∈ M, s ≤ x) :
    (M.map (· - s)).sum + M.card * s = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h; have := ih h.2
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, add_mul, one_mul]; omega

private lemma map_add_map_sub {s : ℕ} {M : Multiset ℕ} (h : ∀ x ∈ M, s ≤ x) :
    (M.map (· - s)).map (· + s) = M := by
  rw [Multiset.map_map]; refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id M)
  have := h x hx; dsimp only [Function.comp_apply, id_eq]; omega

private lemma map_sub_map_add (s : ℕ) (γ : Multiset ℕ) : (γ.map (· + s)).map (· - s) = γ := by
  rw [Multiset.map_map]; refine (Multiset.map_congr rfl fun _ _ ↦ ?_).trans (Multiset.map_id γ)
  dsimp only [Function.comp_apply, id_eq]; omega

private lemma filter_gt_add_filter_le (s : ℕ) (M : Multiset ℕ) :
    M.filter (s < ·) + M.filter (· ≤ s) = M := by
  rw [Multiset.filter_congr (p := (· ≤ s)) (q := fun x ↦ ¬ s < x) fun _ _ ↦ not_lt.symm]
  exact Multiset.filter_add_not (s < ·) M

/-- Explicit Durfee-hook equivalence for $1 \le s$ between pairs $(\gamma, \sigma)$ of positive
multisets with $|\sigma| = s$ and $\sum \gamma + |\gamma| s + \sum \sigma = k + s$, and integer
partitions of $k$. -/
def durfeeHookEquiv {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    { p : Multiset ℕ × Multiset ℕ //
      (∀ x ∈ p.1, 1 ≤ x) ∧ p.2.card = s ∧ (∀ y ∈ p.2, 1 ≤ y) ∧
        p.1.sum + p.1.card * s + p.2.sum = k + s } ≃ Nat.Partition k where
  toFun := fun ⟨⟨γ, σ⟩, hγ, hσc, hσp, hsum⟩ ↦
    { parts := γ.map (· + s) + ((boundedPosMultisetEquiv hs).symm ⟨σ, hσc, hσp⟩).1
      parts_pos := fun {z} hz ↦ (Multiset.mem_add.mp hz).elim
        (fun hz1 ↦ by obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz1; have := hγ x hx; omega)
        fun hz2 ↦ (((boundedPosMultisetEquiv hs).symm ⟨σ, hσc, hσp⟩).2 z hz2).1
      parts_sum := by
        rw [Multiset.sum_add, sum_map_add_const]
        have hM := sum_boundedPosMultisetEquiv hs ((boundedPosMultisetEquiv hs).symm ⟨σ, hσc, hσp⟩)
        rw [Equiv.apply_symm_apply] at hM; dsimp only at hM hsum; omega }
  invFun μ :=
    let lo : { M : Multiset ℕ // ∀ x ∈ M, 1 ≤ x ∧ x ≤ s } :=
      ⟨μ.parts.filter (· ≤ s), fun _ hx ↦
        ⟨μ.parts_pos (Multiset.mem_filter.mp hx).1, (Multiset.mem_filter.mp hx).2⟩⟩
    ⟨((μ.parts.filter (s < ·)).map (· - s), (boundedPosMultisetEquiv hs lo).1),
     fun _ hx ↦ by
       obtain ⟨_, hy, rfl⟩ := Multiset.mem_map.mp hx; have := (Multiset.mem_filter.mp hy).2; omega,
     (boundedPosMultisetEquiv hs lo).2.1, (boundedPosMultisetEquiv hs lo).2.2,
     by
       have hσ := sum_boundedPosMultisetEquiv hs lo
       have hhi := sum_map_sub_add_card_mul (s := s) (M := μ.parts.filter (s < ·))
         fun _ hy ↦ (Multiset.mem_filter.mp hy).2.le
       have hsplit : (μ.parts.filter (s < ·)).sum + (μ.parts.filter (· ≤ s)).sum = k := by
         rw [← Multiset.sum_add, filter_gt_add_filter_le, μ.parts_sum]
       dsimp only [lo] at hσ ⊢; rw [Multiset.card_map]; omega⟩
  left_inv := fun ⟨⟨γ, σ⟩, hγ, hσc, hσp, _⟩ ↦ by
    apply Subtype.ext; apply Prod.ext <;> dsimp only
    · set M := (boundedPosMultisetEquiv hs).symm ⟨σ, hσc, hσp⟩
      have h1 : (γ.map (· + s)).filter (s < ·) = γ.map (· + s) :=
        Multiset.filter_eq_self.mpr fun _ hz ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz; have := hγ x hx; omega
      have h2 : M.1.filter (s < ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun z hz ↦ by have := (M.2 z hz).2; omega
      rw [Multiset.filter_add, h1, h2, add_zero, map_sub_map_add]
    · set M := (boundedPosMultisetEquiv hs).symm ⟨σ, hσc, hσp⟩
      have h1 : (γ.map (· + s)).filter (· ≤ s) = 0 :=
        Multiset.filter_eq_nil.mpr fun _ hz ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz; have := hγ x hx; omega
      have h2 : M.1.filter (· ≤ s) = M.1 := Multiset.filter_eq_self.mpr fun z hz ↦ (M.2 z hz).2
      refine (congrArg (fun x ↦ (boundedPosMultisetEquiv hs x).1) ?_).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply (boundedPosMultisetEquiv hs) ⟨σ, hσc, hσp⟩))
      apply Subtype.ext; dsimp only; rw [Multiset.filter_add, h1, h2, zero_add]
  right_inv μ := by
    ext1; dsimp only
    rw [map_add_map_sub (fun _ hy ↦ (Multiset.mem_filter.mp hy).2.le),
      Equiv.symm_apply_apply, filter_gt_add_filter_le]

/-! ### Constructor Helper and Evaluation of $cp_{1,1,1}(n)$ -/

private abbrev DurfeeHookDom (s k : ℕ) : Type :=
  { p : Multiset ℕ × Multiset ℕ //
    (∀ x ∈ p.1, 1 ≤ x) ∧ p.2.card = s ∧ (∀ y ∈ p.2, 1 ≤ y) ∧
      p.1.sum + p.1.card * s + p.2.sum = k + s }

private def mkCopartitionOne {a b n : ℕ} (γ σ : Multiset ℕ)
    (hγ : ∀ x ∈ γ, a ≤ x) (hσ : ∀ y ∈ σ, b ≤ y)
    (hσ0 : a = 0 → 0 < σ.card) (hγ0 : b = 0 → 0 < γ.card)
    (hsum : γ.sum + γ.card * σ.card + σ.sum = n) : Copartition a b 1 n where
  γ := γ
  ρ := if γ.card = 0 ∨ σ.card = 0 then 0 else Multiset.replicate σ.card (1 * γ.card)
  σ := σ
  γ_parts x hx := ⟨hγ x hx, by omega⟩
  σ_parts y hy := ⟨hσ y hy, by omega⟩
  ρ_eq := rfl
  nonempty_σ_of_zero := hσ0
  nonempty_γ_of_zero := hγ0
  sum_eq := by
    have hρ : (if γ.card = 0 ∨ σ.card = 0 then (0 : Multiset ℕ)
        else Multiset.replicate σ.card (1 * γ.card)).sum = γ.card * σ.card := by
      split_ifs with h0
      · rcases h0 with h0 | h0 <;> simp [h0]
      · simp [Nat.mul_comm]
    omega

private lemma mkCopartitionOne_eq {a b n : ℕ} {c : Copartition a b 1 n} {γ σ : Multiset ℕ}
    {hγ : ∀ x ∈ γ, a ≤ x} {hσ : ∀ y ∈ σ, b ≤ y} {hσ0 : a = 0 → 0 < σ.card}
    {hγ0 : b = 0 → 0 < γ.card} {hsum : γ.sum + γ.card * σ.card + σ.sum = n}
    (hγ_eq : γ = c.γ) (hσ_eq : σ = c.σ) :
    mkCopartitionOne γ σ hγ hσ hσ0 hγ0 hsum = c := by
  refine Copartition.ext hγ_eq ?_ hσ_eq
  dsimp only [mkCopartitionOne]; rw [hγ_eq, hσ_eq, ← c.ρ_eq]

private lemma copartition_one_sum_eq {a b n : ℕ} (c : Copartition a b 1 n) :
    c.γ.sum + c.γ.card * c.σ.card + c.σ.sum = n := by
  have hρ := c.ρ_sum_eq; have htot := c.sum_eq; rw [one_mul] at hρ; omega

private def copartitionOneOneOneFiberEquiv {n s : ℕ} (hs_le : s ≤ n) :
    { c : Copartition 1 1 1 n // c.σ.card = s } ≃ Nat.Partition (n - s) :=
  if hs0 : s = 0 then
    { toFun := fun ⟨c, hσ⟩ ↦
        { parts := c.γ, parts_pos := fun hx ↦ (c.γ_parts _ hx).1
          parts_sum := by
            have hσ0 : c.σ = 0 := Multiset.card_eq_zero.mp (hσ.trans hs0)
            have htot := copartition_one_sum_eq c; rw [hσ, hs0, hσ0] at htot
            simp only [mul_zero, Multiset.sum_zero, add_zero] at htot; omega }
      invFun := fun p ↦
        ⟨mkCopartitionOne p.parts 0 (fun _ hx ↦ p.parts_pos hx) (by simp)
          (by simp) (by simp) (by have := p.parts_sum; simp; omega), hs0.symm⟩
      left_inv := fun ⟨_, hσ⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact mkCopartitionOne_eq rfl (Multiset.card_eq_zero.mp (hσ.trans hs0)).symm
      right_inv := fun _ ↦ Nat.Partition.ext rfl }
  else
    ({ toFun := fun ⟨c, hσ⟩ ↦
         ⟨(c.γ, c.σ), fun x hx ↦ (c.γ_parts x hx).1, hσ, fun y hy ↦ (c.σ_parts y hy).1, by
           dsimp only; have htot := copartition_one_sum_eq c; rw [hσ] at htot; omega⟩
       invFun := fun ⟨⟨γ, σ⟩, hγ, hσc, hσp, hsum⟩ ↦
         ⟨mkCopartitionOne γ σ hγ hσp (by simp) (by simp)
           (by dsimp only at hσc hsum; rw [hσc]; omega), hσc⟩
       left_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; dsimp only; exact mkCopartitionOne_eq rfl rfl
       right_inv := fun ⟨⟨_, _⟩, _, _, _, _⟩ ↦ rfl } :
        { c : Copartition 1 1 1 n // c.σ.card = s } ≃ DurfeeHookDom s (n - s)).trans
      (durfeeHookEquiv (Nat.pos_of_ne_zero hs0) (n - s))

/-- The number $cp_{1,1,1}(n)$ of $(1, 1, 1)$-copartitions of $n$ equals the partial sum
$\sum_{k=0}^{n} p(k)$ of the partition numbers. -/
theorem cp_one_one_one (n : ℕ) :
    cp 1 1 1 n = ∑ k ∈ Finset.range (n + 1), Fintype.card (Nat.Partition k) := by
  rw [cp_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun c : Copartition 1 1 1 n ↦ c.σ.card)
      (t := Finset.range (n + 1)) fun c _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (c.σ_card_le Nat.one_pos))]
  have hsum : ∑ s ∈ Finset.range (n + 1), #{ c : Copartition 1 1 1 n | c.σ.card = s } =
      ∑ s ∈ Finset.range (n + 1), Fintype.card (Nat.Partition (n - s)) :=
    Finset.sum_congr rfl fun _ hs ↦ (Fintype.card_subtype _).symm.trans (Fintype.card_congr
      (copartitionOneOneOneFiberEquiv (Nat.le_of_lt_succ (Finset.mem_range.mp hs))))
  rw [hsum, ← Finset.sum_range_reflect (fun k ↦ Fintype.card (Nat.Partition k)) (n + 1)]
  simp only [Nat.add_sub_cancel]

/-! ### Evaluation of $cp_{0,1,1}(n)$ -/

private lemma replicate_count_zero_add_filter_pos (γ : Multiset ℕ) :
    Multiset.replicate (γ.count 0) 0 + γ.filter (1 ≤ ·) = γ := by
  ext a; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h0 : (0 : ℕ) ≠ a := ha.symm; have h1 : 1 ≤ a := Nat.pos_of_ne_zero ha; simp [h0, h1]

private lemma count_zero_replicate_add {z : ℕ} {M : Multiset ℕ} (hM : ∀ x ∈ M, 1 ≤ x) :
    (Multiset.replicate z 0 + M).count 0 = z := by
  have h0 : M.count 0 = 0 := Multiset.count_eq_zero.mpr fun h0 ↦ by have := hM 0 h0; omega
  rw [Multiset.count_add, Multiset.count_replicate_self, h0, add_zero]

private lemma filter_pos_replicate_zero_add {z : ℕ} {M : Multiset ℕ} (hM : ∀ x ∈ M, 1 ≤ x) :
    (Multiset.replicate z 0 + M).filter (1 ≤ ·) = M := by
  have h1 : (Multiset.replicate z 0).filter (1 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; omega
  rw [Multiset.filter_add, h1, Multiset.filter_eq_self.mpr hM, zero_add]

private lemma zero_one_one_weight_le {n : ℕ} (c : Copartition 0 1 1 n) :
    1 ≤ (c.γ.count 0 + 1) * c.σ.card ∧ (c.γ.count 0 + 1) * c.σ.card ≤ n := by
  have hcard_le : ∀ {s : Multiset ℕ}, (∀ y ∈ s, 1 ≤ y) → s.card ≤ s.sum := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
      have := ih hs.2; simp only [Multiset.card_cons, Multiset.sum_cons]; omega
  have hσle : c.σ.card ≤ c.σ.sum := hcard_le fun y hy ↦ (c.σ_parts y hy).1
  have hmul := Nat.mul_le_mul_right c.σ.card (Multiset.count_le_card 0 c.γ)
  have htot := copartition_one_sum_eq c
  have hexp : (c.γ.count 0 + 1) * c.σ.card = c.γ.count 0 * c.σ.card + c.σ.card := by ring
  exact ⟨Nat.mul_pos (Nat.succ_pos _) (c.nonempty_σ_of_zero rfl), by omega⟩

private def copartitionZeroOneOneFiberEquiv {n k s : ℕ} (hk : k < n)
    (hs : s ∈ (n - k).divisors) :
    { c : Copartition 0 1 1 n //
      n - (c.γ.count 0 + 1) * c.σ.card = k ∧ c.σ.card = s } ≃ Nat.Partition k :=
  have hs_pos : 1 ≤ s := Nat.pos_of_mem_divisors hs
  have hdvd : s ∣ n - k := Nat.dvd_of_mem_divisors hs
  let z := (n - k) / s - 1
  have hz_mul : (z + 1) * s = n - k := by
    have hq_pos : 1 ≤ (n - k) / s := by
      rcases Nat.eq_zero_or_pos ((n - k) / s) with h0 | hp
      · have hmul := Nat.div_mul_cancel hdvd; rw [h0, zero_mul] at hmul; omega
      · exact hp
    rw [show z + 1 = (n - k) / s from Nat.sub_add_cancel hq_pos, Nat.div_mul_cancel hdvd]
  have hz_of : ∀ (c : Copartition 0 1 1 n),
      n - (c.γ.count 0 + 1) * c.σ.card = k → c.σ.card = s → c.γ.count 0 = z := by
    intro c hk_eq hs_eq; have hw := (zero_one_one_weight_le c).2; rw [hs_eq] at hw hk_eq
    have := Nat.eq_of_mul_eq_mul_right hs_pos (show (c.γ.count 0 + 1) * s = (z + 1) * s by omega)
    omega
  ({ toFun := fun ⟨c, hk_eq, hs_eq⟩ ↦
       ⟨(c.γ.filter (1 ≤ ·), c.σ),
        fun _ hx ↦ (Multiset.mem_filter.mp hx).2, hs_eq, fun y hy ↦ (c.σ_parts y hy).1,
        by
          dsimp only; have hγsplit := replicate_count_zero_add_filter_pos c.γ
          have hγsum : c.γ.sum = (c.γ.filter (1 ≤ ·)).sum := by conv_lhs => rw [← hγsplit]; simp
          have hγcard : c.γ.card = z + (c.γ.filter (1 ≤ ·)).card := by
            conv_lhs => rw [← hγsplit]
            simp [hz_of c hk_eq hs_eq]
          have htot := copartition_one_sum_eq c; rw [hγsum, hγcard, hs_eq, add_mul] at htot
          have hzs : z * s + s = n - k := by rw [← hz_mul]; ring
          omega⟩
     invFun := fun ⟨⟨γPos, σ⟩, hγ, hσc, hσp, hsum⟩ ↦
       ⟨mkCopartitionOne (Multiset.replicate z 0 + γPos) σ
          (by simp) hσp (fun _ ↦ by dsimp only at hσc; omega) (by simp)
          (by
            dsimp only at hσc hsum; have hzs : z * s + s = n - k := by rw [← hz_mul]; ring
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add,
              Multiset.card_add, Multiset.card_replicate, hσc, add_mul]; omega),
        by
          dsimp only at hγ hσc
          change n - ((Multiset.replicate z 0 + γPos).count 0 + 1) * σ.card = k
          rw [count_zero_replicate_add hγ, hσc, hz_mul]; omega,
        hσc⟩
     left_inv := fun ⟨c, hk_eq, hs_eq⟩ ↦ by
       apply Subtype.ext; dsimp only
       exact mkCopartitionOne_eq
         (by rw [← hz_of c hk_eq hs_eq]; exact replicate_count_zero_add_filter_pos c.γ) rfl
     right_inv := fun ⟨⟨_, _⟩, hγ, _, _, _⟩ ↦
       Subtype.ext (Prod.ext (filter_pos_replicate_zero_add hγ) rfl) } :
      { c : Copartition 0 1 1 n //
        n - (c.γ.count 0 + 1) * c.σ.card = k ∧ c.σ.card = s } ≃ DurfeeHookDom s k).trans
    (durfeeHookEquiv hs_pos k)

/-- Divisor-cardinality form of $cp_{0,1,1}(n)$:
$cp_{0,1,1}(n) = \sum_{k=0}^{n-1} p(k) \, \#\mathrm{divisors}(n - k)$. -/
theorem cp_zero_one_one_divisors (n : ℕ) :
    cp 0 1 1 n =
      ∑ k ∈ Finset.range n, Fintype.card (Nat.Partition k) * (n - k).divisors.card := by
  rw [cp_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise
      (f := fun c : Copartition 0 1 1 n ↦ n - (c.γ.count 0 + 1) * c.σ.card)
      (t := Finset.range n) fun c _ ↦ by
      dsimp only; exact Finset.mem_range.mpr (by have := zero_one_one_weight_le c; omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Copartition 0 1 1 n ↦ c.σ.card)
    (t := (n - k).divisors) fun c hc ↦ by
      dsimp only; have hc' := (Finset.mem_filter.mp hc).2; have hw := zero_one_one_weight_le c
      have hnk : n - k = (c.γ.count 0 + 1) * c.σ.card := by omega
      exact Nat.mem_divisors.mpr ⟨by rw [hnk]; exact dvd_mul_left _ _, by omega⟩]
  have hinner : ∑ s ∈ (n - k).divisors,
      #{ c ∈ ({ c : Copartition 0 1 1 n |
        n - (c.γ.count 0 + 1) * c.σ.card = k } : Finset _) | c.σ.card = s } =
      ∑ _s ∈ (n - k).divisors, Fintype.card (Nat.Partition k) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.filter_filter, ← Fintype.card_subtype]
    exact Fintype.card_congr (copartitionZeroOneOneFiberEquiv (Finset.mem_range.mp hk) hs)
  rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The number $cp_{0,1,1}(n)$ of $(0, 1, 1)$-copartitions of $n$ equals the convolution
$\sum_{k=0}^{n-1} p(k) \, \sigma_0(n - k)$ of the partition function with $\sigma_0$. -/
theorem cp_zero_one_one (n : ℕ) :
    cp 0 1 1 n =
      ∑ k ∈ Finset.range n,
        Fintype.card (Nat.Partition k) * ArithmeticFunction.sigma 0 (n - k) := by
  rw [cp_zero_one_one_divisors]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ArithmeticFunction.sigma_zero_apply]

/-! ### Evaluation of $cp_{0,0,1}(n)$ -/

private def copartitionZeroZeroOneMemZeroEquiv (n : ℕ) :
    { c : Copartition 0 0 1 n // 0 ∈ c.γ } ≃ Copartition 0 1 1 n where
  toFun := fun ⟨c, h0⟩ ↦
    mkCopartitionOne (c.γ.erase 0) (c.σ.map (· + 1)) (by simp)
      (fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy; omega)
      (fun _ ↦ by rw [Multiset.card_map]; exact c.nonempty_σ_of_zero rfl) (by simp)
      (by
        have hγs := Multiset.sum_erase h0
        have hγc : (c.γ.erase 0).card + 1 = c.γ.card := Multiset.card_erase_add_one h0
        have hσs : (c.σ.map (· + 1)).sum = c.σ.sum + c.σ.card := by rw [sum_map_add_const, mul_one]
        have htot := copartition_one_sum_eq c
        rw [← hγc, add_mul, one_mul] at htot; rw [Multiset.card_map, hσs]; omega)
  invFun c' :=
    ⟨mkCopartitionOne (0 ::ₘ c'.γ) (c'.σ.map (· - 1)) (by simp) (by simp)
      (fun _ ↦ by rw [Multiset.card_map]; exact c'.nonempty_σ_of_zero rfl) (fun _ ↦ by simp)
      (by
        have hσs : (c'.σ.map (· - 1)).sum + c'.σ.card = c'.σ.sum := by
          simpa [mul_one] using sum_map_sub_add_card_mul (s := 1) fun y hy ↦ (c'.σ_parts y hy).1
        have htot := copartition_one_sum_eq c'
        simp only [Multiset.sum_cons, zero_add, Multiset.card_cons, Multiset.card_map,
          add_mul, one_mul]; omega),
     Multiset.mem_cons_self 0 c'.γ⟩
  left_inv := fun ⟨c, h0⟩ ↦ by
    apply Subtype.ext; dsimp only
    exact mkCopartitionOne_eq (Multiset.cons_erase h0) (map_sub_map_add 1 c.σ)
  right_inv c' :=
    mkCopartitionOne_eq (Multiset.erase_cons_head 0 c'.γ)
      (map_add_map_sub (s := 1) fun y hy ↦ (c'.σ_parts y hy).1)

private def copartitionZeroZeroOneNotMemZeroEquiv (n : ℕ) :
    { c : Copartition 0 0 1 n // 0 ∉ c.γ } ≃
      { c' : Copartition 0 1 1 n // 0 < c'.γ.card } where
  toFun := fun ⟨c, hnot0⟩ ↦
    ⟨mkCopartitionOne c.σ c.γ (by simp)
      (fun y hy ↦ Nat.pos_of_ne_zero fun hy0 ↦ hnot0 (hy0 ▸ hy))
      (fun _ ↦ c.nonempty_γ_of_zero rfl) (by simp)
      (by have := copartition_one_sum_eq c; rw [Nat.mul_comm]; omega), c.nonempty_σ_of_zero rfl⟩
  invFun := fun ⟨c', hpos⟩ ↦
    ⟨mkCopartitionOne c'.σ c'.γ (by simp) (by simp)
      (fun _ ↦ hpos) (fun _ ↦ c'.nonempty_σ_of_zero rfl)
      (by have := copartition_one_sum_eq c'; rw [Nat.mul_comm]; omega),
     fun h0 ↦ by have := (c'.σ_parts 0 h0).1; omega⟩
  left_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; dsimp only; exact mkCopartitionOne_eq rfl rfl
  right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; dsimp only; exact mkCopartitionOne_eq rfl rfl

private def copartitionZeroOneOneEmptyGroundEquiv {n : ℕ} (hn : 1 ≤ n) :
    { c' : Copartition 0 1 1 n // ¬ 0 < c'.γ.card } ≃ Nat.Partition n where
  toFun := fun ⟨c', _⟩ ↦
    { parts := c'.σ, parts_pos := fun hy ↦ (c'.σ_parts _ hy).1
      parts_sum := by
        have hγ0 : c'.γ = 0 := Multiset.card_eq_zero.mp (by omega)
        have htot := copartition_one_sum_eq c'; rw [hγ0] at htot
        simp only [Multiset.sum_zero, Multiset.card_zero, zero_mul, zero_add] at htot; exact htot }
  invFun p :=
    ⟨mkCopartitionOne 0 p.parts (by simp) (fun _ hy ↦ p.parts_pos hy)
      (fun _ ↦ by
        rcases Nat.eq_zero_or_pos p.parts.card with h0 | hpos
        · have hps := p.parts_sum; rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hps; omega
        · exact hpos)
      (by simp) (by simp [p.parts_sum]), fun h ↦ nomatch h⟩
  left_inv := fun ⟨_, _⟩ ↦ by
    apply Subtype.ext; dsimp only
    exact mkCopartitionOne_eq (Multiset.card_eq_zero.mp (by omega)).symm rfl
  right_inv _ := Nat.Partition.ext rfl

/-- Exact $\mathbb{N}$ relation $cp_{0,0,1}(n) + p(n) = 2 \, cp_{0,1,1}(n)$ for $1 \le n$. -/
theorem cp_zero_zero_one_add_partition {n : ℕ} (hn : 1 ≤ n) :
    cp 0 0 1 n + Fintype.card (Nat.Partition n) = 2 * cp 0 1 1 n := by
  classical
  have h001 : cp 0 0 1 n =
      cp 0 1 1 n + Fintype.card { c' : Copartition 0 1 1 n // 0 < c'.γ.card } := by
    rw [cp_eq_fintype_card 0 0 1 n, cp_eq_fintype_card 0 1 1 n,
      ← Fintype.card_congr (Equiv.sumCompl (fun c : Copartition 0 0 1 n ↦ 0 ∈ c.γ)),
      Fintype.card_sum, Fintype.card_congr (copartitionZeroZeroOneMemZeroEquiv n),
      Fintype.card_congr (copartitionZeroZeroOneNotMemZeroEquiv n)]
  have h011 : cp 0 1 1 n =
      Fintype.card { c' : Copartition 0 1 1 n // 0 < c'.γ.card } +
        Fintype.card (Nat.Partition n) := by
    rw [cp_eq_fintype_card 0 1 1 n,
      ← Fintype.card_congr (Equiv.sumCompl (fun c' : Copartition 0 1 1 n ↦ 0 < c'.γ.card)),
      Fintype.card_sum, Fintype.card_congr (copartitionZeroOneOneEmptyGroundEquiv hn)]
  omega

/-- For $1 \le n$, the number $cp_{0,0,1}(n)$ of $(0, 0, 1)$-copartitions of $n$ satisfies
$cp_{0,0,1}(n) = -p(n) + 2 \sum_{k=0}^{n-1} p(k) \, \sigma_0(n - k)$ in $\mathbb{Z}$. -/
theorem cp_zero_zero_one {n : ℕ} (hn : 1 ≤ n) :
    (cp 0 0 1 n : ℤ) =
      -(Fintype.card (Nat.Partition n) : ℤ) +
        2 * ∑ k ∈ Finset.range n,
          (Fintype.card (Nat.Partition k) : ℤ) * (ArithmeticFunction.sigma 0 (n - k) : ℤ) := by
  have hrel : (cp 0 0 1 n : ℤ) + (Fintype.card (Nat.Partition n) : ℤ) = 2 * (cp 0 1 1 n : ℤ) := by
    exact_mod_cast cp_zero_zero_one_add_partition hn
  rw [cp_zero_one_one n, Nat.cast_sum] at hrel
  simp only [Nat.cast_mul] at hrel; linarith

/-- Divisor-cardinality form of $cp_{0,0,1}(n)$ in $\mathbb{Z}$ for $1 \le n$:
$cp_{0,0,1}(n) = -p(n) + 2 \sum_{k=0}^{n-1} p(k) \, \#\mathrm{divisors}(n - k)$. -/
theorem cp_zero_zero_one_divisors {n : ℕ} (hn : 1 ≤ n) :
    (cp 0 0 1 n : ℤ) =
      -(Fintype.card (Nat.Partition n) : ℤ) +
        2 * ∑ k ∈ Finset.range n,
          (Fintype.card (Nat.Partition k) : ℤ) * ((n - k).divisors.card : ℤ) := by
  rw [cp_zero_zero_one hn]; congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ArithmeticFunction.sigma_zero_apply]

/-! ### Concrete Non-Vacuity Evaluations -/

/-- Exact evaluation $cp_{1,1,1}(4) = 12$. -/
theorem cp_1_1_1_4 : cp 1 1 1 4 = 12 := by rw [cp_eq_copartitionCount 1 1 1 4 Nat.one_pos]; decide

/-- Exact evaluation $cp_{0,1,1}(4) = 12$. -/
theorem cp_0_1_1_4 : cp 0 1 1 4 = 12 := by rw [cp_eq_copartitionCount 0 1 1 4 Nat.one_pos]; decide

/-- Exact evaluation $cp_{0,0,1}(4) = 19$. -/
theorem cp_0_0_1_4 : cp 0 0 1 4 = 19 := by rw [cp_eq_copartitionCount 0 0 1 4 Nat.one_pos]; decide

end Papers.arxiv_2303_13376
