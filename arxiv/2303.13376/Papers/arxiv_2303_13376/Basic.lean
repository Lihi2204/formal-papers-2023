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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Copartitions, Partition Triples, and Exact Counting

This module formalizes $(a, b, m)$-copartitions of $n$, their correspondence with constrained
triples of integer partitions, finiteness and part-graded counting functions $cp_{a,b,m}(n)$ and
$cp_{a,b,m}(w, s, n)$, a computable dynamic-programming evaluator, and small exact evaluations.

## Main declarations

* `Papers.arxiv_2303_13376.Copartition`: $(a, b, m)$-copartitions $(\gamma, \rho, \sigma)$ of $n$,
  with `ρ_sum_eq`, `γ_card_le`, `σ_card_le`, `mem_γ_le`, and `mem_σ_le`.
* `Papers.arxiv_2303_13376.copartitionEquivPartitionTriple`: equivalence with constrained
  triples of `Nat.Partition`s when $1 \le a$, $1 \le b$, and $1 \le m$.
* `Papers.arxiv_2303_13376.fintypeCopartition`,
  `Papers.arxiv_2303_13376.instFintypeCopartition`: finiteness of `Copartition a b m n` ($0 < m$).
* `Papers.arxiv_2303_13376.cp`, `Papers.arxiv_2303_13376.cpByParts`, `cp_def`,
  `cpByParts_def`, `cp_eq_fintype_card`, `cp_eq_sum_cpByParts`: total and part-graded counts.
* `Papers.arxiv_2303_13376.restrictedPartCount`, `fintypeRestrictedPartCount`,
  `Papers.arxiv_2303_13376.cpByParts_eq_sum_mul`: convolution decomposition of
  $cp_{a,b,m}(w, s, n)$.
* `Papers.arxiv_2303_13376.partCountZero`, `restrictedPartCount_eq_partCountZero`,
  `Papers.arxiv_2303_13376.copartitionCount`, `cp_eq_copartitionCount`: computable evaluator.
* `Papers.arxiv_2303_13376.example_1_1_cp_1_3_4_12`,
  `Papers.arxiv_2303_13376.example_1_1_equiv`, and small exact evaluations (`cp_3_1_4_2`,
  `cp_3_1_4_4`, `cp_3_1_4_5`, `cp_3_1_4_10`, `cp_5_1_6_1`, `cp_5_1_6_2`, `cp_5_1_6_9`,
  `cp_5_1_6_15`).

## Source correspondence

Source file: `main.tex` (`arXiv:2303.13376v1`):

* Lines `74-76` (Definition 1.1, $(a, b, m)$-copartitions): `Copartition`,
  `copartitionEquivPartitionTriple`, `cp`.
* Lines `77-82` (Example 1.1, enumeration of $(1, 3, 4)$-copartitions of $12$):
  `example_1_1_cp_1_3_4_12`, `example_1_1_equiv`.
* Theorem 1.2, Eq. (1.1) (lines `88-95`, part-graded count $cp_{a,b,m}(w, s, n)$): `cpByParts`,
  `cp_eq_sum_cpByParts`, `cpByParts_eq_sum_mul`.

## Formalization notes

In `main.tex` (line 75), the definition of an $(a, b, m)$-copartition
$(\gamma, \rho, \sigma)$ contains a typographical repetition stating that each part of $\gamma$
(rather than $\sigma$) is at least $b$ and congruent to $b \pmod m$; the intended condition on
$\sigma$ is confirmed by the subsequent example (lines 77–82) and generating function (line 90).
-/

@[expose] public section

namespace Papers.arxiv_2303_13376

/-- An $(a, b, m)$-copartition of $n$ is a triple of multisets $(\gamma, \rho, \sigma)$ summing to
$n$ such that parts of $\gamma$ are at least $a$ and $\equiv a \pmod m$, parts of $\sigma$ are at
least $b$ and $\equiv b \pmod m$, $\rho$ has $|\sigma|$ parts equal to $m|\gamma|$ (or is empty
when $\gamma$ or $\sigma$ is empty), and parts of size $0$ in $\gamma$ (if $a = 0$) or $\sigma$
(if $b = 0$) require the opposite multiset to be nonempty. -/
@[ext]
structure Copartition (a b m n : ℕ) where
  /-- The ground multiset $\gamma$. -/
  γ : Multiset ℕ
  /-- The middle multiset $\rho$. -/
  ρ : Multiset ℕ
  /-- The sky multiset $\sigma$. -/
  σ : Multiset ℕ
  /-- Each part of $\gamma$ is at least $a$ and congruent to $a \pmod m$. -/
  γ_parts : ∀ x ∈ γ, a ≤ x ∧ x % m = a % m
  /-- Each part of $\sigma$ is at least $b$ and congruent to $b \pmod m$. -/
  σ_parts : ∀ y ∈ σ, b ≤ y ∧ y % m = b % m
  /-- $\rho$ is empty if $\gamma$ or $\sigma$ is empty, and otherwise consists of $|\sigma|$ parts
  each equal to $m|\gamma|$. -/
  ρ_eq : ρ = if γ.card = 0 ∨ σ.card = 0 then 0 else Multiset.replicate σ.card (m * γ.card)
  /-- When $a = 0$, $\sigma$ must be nonempty so $0$ is permitted as a part of $\gamma$. -/
  nonempty_σ_of_zero : a = 0 → 0 < σ.card
  /-- When $b = 0$, $\gamma$ must be nonempty so $0$ is permitted as a part of $\sigma$. -/
  nonempty_γ_of_zero : b = 0 → 0 < γ.card
  /-- The sum of all parts across $\gamma$, $\rho$, and $\sigma$ equals $n$. -/
  sum_eq : γ.sum + ρ.sum + σ.sum = n
deriving DecidableEq

namespace Copartition

private lemma card_le_sum_of_one_le {s : Multiset ℕ} (h : ∀ x ∈ s, 1 ≤ x) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have := ih h.2; omega

/-- The sum of the middle multiset $\rho$ equals $m |\gamma| |\sigma|$. -/
@[simp]
theorem ρ_sum_eq {a b m n : ℕ} (c : Copartition a b m n) :
    c.ρ.sum = m * c.γ.card * c.σ.card := by
  rw [c.ρ_eq]; split_ifs with h
  · rcases h with h | h <;> simp [h]
  · simp [Nat.mul_comm]

/-- When $0 < m$, the number of parts of $\gamma$ is at most $n$. -/
theorem γ_card_le {a b m n : ℕ} (hm : 0 < m) (c : Copartition a b m n) : c.γ.card ≤ n := by
  have hsum := c.sum_eq
  by_cases ha : a = 0
  · have := Nat.le_mul_of_pos_right c.γ.card (Nat.mul_pos hm (c.nonempty_σ_of_zero ha))
    have heq : c.γ.card * (m * c.σ.card) = c.ρ.sum := by rw [c.ρ_sum_eq]; ring
    omega
  · have := card_le_sum_of_one_le fun x hx => by have := (c.γ_parts x hx).1; omega
    omega

/-- When $0 < m$, the number of parts of $\sigma$ is at most $n$. -/
theorem σ_card_le {a b m n : ℕ} (hm : 0 < m) (c : Copartition a b m n) : c.σ.card ≤ n := by
  have hsum := c.sum_eq
  by_cases hb : b = 0
  · have := Nat.le_mul_of_pos_left c.σ.card (Nat.mul_pos hm (c.nonempty_γ_of_zero hb))
    have hρ := c.ρ_sum_eq; omega
  · have := card_le_sum_of_one_le fun y hy => by have := (c.σ_parts y hy).1; omega
    omega

/-- Every part of $\gamma$ is at most $n$. -/
theorem mem_γ_le {a b m n : ℕ} (c : Copartition a b m n) {x : ℕ} (hx : x ∈ c.γ) : x ≤ n := by
  have := Multiset.le_sum_of_mem hx; have := c.sum_eq; omega

/-- Every part of $\sigma$ is at most $n$. -/
theorem mem_σ_le {a b m n : ℕ} (c : Copartition a b m n) {y : ℕ} (hy : y ∈ c.σ) : y ≤ n := by
  have := Multiset.le_sum_of_mem hy; have := c.sum_eq; omega

end Copartition

/-- Explicit equivalence between $(a, b, m)$-copartitions of $n$ (for $1 \le a$, $1 \le b$,
$1 \le m$) and constrained triples of `Nat.Partition`s summing to $n$. -/
def copartitionEquivPartitionTriple (a b m n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    Copartition a b m n ≃
      { t : (n₁ : ℕ) × (n₂ : ℕ) × (n₃ : ℕ) ×
          Nat.Partition n₁ × Nat.Partition n₂ × Nat.Partition n₃ //
        t.1 + t.2.1 + t.2.2.1 = n ∧
        (∀ x ∈ t.2.2.2.1.parts, a ≤ x ∧ x % m = a % m) ∧
        (∀ y ∈ t.2.2.2.2.2.parts, b ≤ y ∧ y % m = b % m) ∧
        t.2.2.2.2.1.parts =
          if t.2.2.2.1.parts.card = 0 ∨ t.2.2.2.2.2.parts.card = 0 then 0
          else Multiset.replicate t.2.2.2.2.2.parts.card (m * t.2.2.2.1.parts.card) } where
  toFun c :=
    ⟨⟨c.γ.sum, c.ρ.sum, c.σ.sum,
      ⟨c.γ, fun hx => lt_of_lt_of_le ha (c.γ_parts _ hx).1, rfl⟩,
      ⟨c.ρ, fun {z} hz => by
        rw [c.ρ_eq] at hz; split_ifs at hz with h0
        · simp at hz
        · rw [Multiset.eq_of_mem_replicate hz]; push Not at h0
          exact Nat.mul_pos hm (Nat.pos_of_ne_zero h0.1), rfl⟩,
      ⟨c.σ, fun hy => lt_of_lt_of_le hb (c.σ_parts _ hy).1, rfl⟩⟩,
      c.sum_eq, c.γ_parts, c.σ_parts, c.ρ_eq⟩
  invFun t :=
    { γ := t.1.2.2.2.1.parts, ρ := t.1.2.2.2.2.1.parts, σ := t.1.2.2.2.2.2.parts
      γ_parts := t.2.2.1, σ_parts := t.2.2.2.1, ρ_eq := t.2.2.2.2
      nonempty_σ_of_zero := fun _ => by omega, nonempty_γ_of_zero := fun _ => by omega
      sum_eq := by
        rw [t.1.2.2.2.1.parts_sum, t.1.2.2.2.2.1.parts_sum, t.1.2.2.2.2.2.parts_sum]
        exact t.2.1 }
  left_inv _ := Copartition.ext rfl rfl rfl
  right_inv := by
    rintro ⟨⟨_, _, _, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩, _, _, _, _⟩; rfl

/-- Finiteness of `Copartition a b m n` when $0 < m$. -/
@[instance_reducible]
noncomputable def fintypeCopartition (a b m n : ℕ) (hm : 0 < m) :
    Fintype (Copartition a b m n) :=
  Fintype.ofInjective
    (fun c : Copartition a b m n =>
      ((⟨⟨c.γ.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (c.γ_card_le hm))⟩,
         ⟨⟨c.γ, rfl⟩, Finset.mem_sym_iff.mpr fun _ hx =>
           Finset.mem_range.mpr (Nat.lt_succ_of_le (c.mem_γ_le hx))⟩⟩,
        ⟨⟨c.σ.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (c.σ_card_le hm))⟩,
         ⟨⟨c.σ, rfl⟩, Finset.mem_sym_iff.mpr fun _ hy =>
           Finset.mem_range.mpr (Nat.lt_succ_of_le (c.mem_σ_le hy))⟩⟩) :
        ((w : Finset.range (n + 1)) × ↥((Finset.range (n + 1)).sym w.1)) ×
        ((s : Finset.range (n + 1)) × ↥((Finset.range (n + 1)).sym s.1))))
    (fun c₁ c₂ h => by
      have hγ : c₁.γ = c₂.γ := congrArg (fun z => z.1.2.1.1) h
      have hσ : c₁.σ = c₂.σ := congrArg (fun z => z.2.2.1.1) h
      exact Copartition.ext hγ (by rw [c₁.ρ_eq, c₂.ρ_eq, hγ, hσ]) hσ)

/-- Canonical `Fintype` instance on `Copartition a b m n` when $m \ne 0$. -/
noncomputable instance instFintypeCopartition (a b m n : ℕ) [NeZero m] :
    Fintype (Copartition a b m n) :=
  fintypeCopartition a b m n (Nat.pos_of_ne_zero (NeZero.ne m))

/-- The number $cp_{a,b,m}(n)$ of $(a, b, m)$-copartitions of $n$. -/
noncomputable def cp (a b m n : ℕ) : ℕ := Nat.card (Copartition a b m n)

/-- The number $cp_{a,b,m}(w, s, n)$ of $(a, b, m)$-copartitions of $n$ having $w$ ground parts
and $s$ sky parts. -/
noncomputable def cpByParts (a b m w s n : ℕ) : ℕ :=
  Nat.card { c : Copartition a b m n // c.γ.card = w ∧ c.σ.card = s }

/-- Definitional unfolding of `cp`. -/
theorem cp_def (a b m n : ℕ) : cp a b m n = Nat.card (Copartition a b m n) := rfl

/-- Definitional unfolding of `cpByParts`. -/
theorem cpByParts_def (a b m w s n : ℕ) :
    cpByParts a b m w s n = Nat.card { c : Copartition a b m n // c.γ.card = w ∧ c.σ.card = s } :=
  rfl

/-- `cp a b m n` agrees with `Fintype.card (Copartition a b m n)` when $m \ne 0$. -/
theorem cp_eq_fintype_card (a b m n : ℕ) [NeZero m] :
    cp a b m n = Fintype.card (Copartition a b m n) :=
  Nat.card_eq_fintype_card

/-- Decomposition of $cp_{a,b,m}(n)$ by the number of ground parts $w$ and sky parts $s$. -/
theorem cp_eq_sum_cpByParts (a b m n : ℕ) (hm : 0 < m) :
    cp a b m n = ∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), cpByParts a b m w s n := by
  have : Fintype (Copartition a b m n) := fintypeCopartition a b m n hm
  have e : Copartition a b m n ≃
      (w : Finset.range (n + 1)) × (s : Finset.range (n + 1)) ×
        { c : Copartition a b m n // c.γ.card = w.1 ∧ c.σ.card = s.1 } :=
    { toFun := fun c =>
        ⟨⟨c.γ.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (c.γ_card_le hm))⟩,
         ⟨c.σ.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (c.σ_card_le hm))⟩, ⟨c, rfl, rfl⟩⟩
      invFun := fun x => x.2.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨w, _⟩, ⟨s, _⟩, ⟨c, h1, h2⟩⟩
        have hw' : c.γ.card = w := h1; have hs' : c.σ.card = s := h2; subst hw' hs'; rfl }
  rw [cp_def, Nat.card_congr e]
  simp only [Nat.card_sigma, ← cpByParts_def, Finset.univ_eq_attach]
  rw [Finset.sum_attach (Finset.range (n + 1)) (fun w =>
    ∑ s ∈ (Finset.range (n + 1)).attach, cpByParts a b m w s.1 n)]
  exact Finset.sum_congr rfl fun w _ =>
    Finset.sum_attach (Finset.range (n + 1)) (fun s => cpByParts a b m w s n)

/-- Number of multisets of $w$ natural numbers summing to $n$ whose elements are at least $a$
and congruent to $a \pmod m$. -/
noncomputable def restrictedPartCount (a m w n : ℕ) : ℕ :=
  Nat.card { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = n }

/-- Definitional unfolding of `restrictedPartCount`. -/
theorem restrictedPartCount_def (a m w n : ℕ) :
    restrictedPartCount a m w n =
      Nat.card { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = n } :=
  rfl

@[instance_reducible]
private noncomputable def fintypePartMultiset (a m w k : ℕ) :
    Fintype { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = k } :=
  Fintype.ofInjective
    (fun γ =>
      (⟨⟨γ.1, γ.2.1⟩, Finset.mem_sym_iff.mpr fun _ hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (γ.2.2.2 ▸ Multiset.le_sum_of_mem hx))⟩ :
        ↥((Finset.range (k + 1)).sym w)))
    (fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))

/-- Finiteness of the subtype of restricted multisets counted by `restrictedPartCount` when
$1 \le a$ or $w = 0$. -/
@[instance_reducible]
noncomputable def fintypeRestrictedPartCount (a m w n : ℕ) (haw : 1 ≤ a ∨ w = 0) :
    Fintype { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = n } :=
  if hw : w = 0 then
    if hn : n = 0 then
      @Fintype.ofSubsingleton _ ⟨0, hw.symm, by simp, hn.symm⟩
        ⟨fun x y => Subtype.ext (by
          rw [Multiset.card_eq_zero.mp (x.2.1.trans hw),
              Multiset.card_eq_zero.mp (y.2.1.trans hw)])⟩
    else
      @Fintype.ofIsEmpty _ ⟨fun x => hn (by
        rw [← x.2.2.2, Multiset.card_eq_zero.mp (x.2.1.trans hw), Multiset.sum_zero])⟩
  else
    let ha : 1 ≤ a := haw.resolve_right hw
    Fintype.ofInjective
      (fun x => (⟨x.1, fun hx => lt_of_lt_of_le ha (x.2.2.1 _ hx).1, x.2.2.2⟩ : Nat.Partition n))
      (fun _ _ h => Subtype.ext (congrArg Nat.Partition.parts h))

/-- Convolution decomposition of $cp_{a,b,m}(w, s, n)$ into restricted multiset counts for
$\gamma$ and $\sigma$. -/
theorem cpByParts_eq_sum_mul (a b m w s n : ℕ) (hm : 0 < m) :
    cpByParts a b m w s n =
      if (a = 0 ∧ s = 0) ∨ (b = 0 ∧ w = 0) ∨ n < m * w * s then 0
      else ∑ k ∈ Finset.range (n - m * w * s + 1),
        restrictedPartCount a m w k * restrictedPartCount b m s (n - m * w * s - k) := by
  have : Fintype (Copartition a b m n) := fintypeCopartition a b m n hm
  split_ifs with hbad
  · have hemp : IsEmpty { c : Copartition a b m n // c.γ.card = w ∧ c.σ.card = s } := by
      refine ⟨fun ⟨c, hγ, hσ⟩ => ?_⟩
      rcases hbad with ⟨ha, hs⟩ | ⟨hb, hw⟩ | hlt
      · have := c.nonempty_σ_of_zero ha; omega
      · have := c.nonempty_γ_of_zero hb; omega
      · have hρ : c.ρ.sum = m * w * s := by rw [c.ρ_sum_eq, hγ, hσ]
        have hsum := c.sum_eq; omega
    rw [cpByParts_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr hemp]
  · push Not at hbad; obtain ⟨has, hbw, hle⟩ := hbad
    have : ∀ k, Fintype
        { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = k } :=
      fintypePartMultiset a m w
    have : ∀ k, Fintype
        { σ : Multiset ℕ // σ.card = s ∧ (∀ y ∈ σ, b ≤ y ∧ y % m = b % m) ∧ σ.sum = k } :=
      fintypePartMultiset b m s
    have e : { c : Copartition a b m n // c.γ.card = w ∧ c.σ.card = s } ≃
        (k : Finset.range (n - m * w * s + 1)) ×
          ({ γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = k.1 } ×
           { σ : Multiset ℕ // σ.card = s ∧ (∀ y ∈ σ, b ≤ y ∧ y % m = b % m) ∧
             σ.sum = n - m * w * s - k.1 }) :=
      { toFun := fun ⟨c, hγ, hσ⟩ =>
          have hρ : c.ρ.sum = m * w * s := by rw [c.ρ_sum_eq, hγ, hσ]
          have hsum := c.sum_eq
          ⟨⟨c.γ.sum, Finset.mem_range.mpr (by omega)⟩,
           ⟨⟨c.γ, hγ, c.γ_parts, rfl⟩, ⟨c.σ, hσ, c.σ_parts, by dsimp only; omega⟩⟩⟩
        invFun := fun ⟨⟨k, hk⟩, ⟨γ, hγc, hγp, hγs⟩, ⟨σ, hσc, hσp, hσs⟩⟩ =>
          ⟨{ γ := γ, σ := σ, γ_parts := hγp, σ_parts := hσp, ρ_eq := rfl
             ρ := if γ.card = 0 ∨ σ.card = 0 then 0 else Multiset.replicate σ.card (m * γ.card)
             nonempty_σ_of_zero := fun ha0 => by have := has ha0; omega
             nonempty_γ_of_zero := fun hb0 => by have := hbw hb0; omega
             sum_eq := by
               have hρs : (if γ.card = 0 ∨ σ.card = 0 then (0 : Multiset ℕ)
                   else Multiset.replicate σ.card (m * γ.card)).sum = m * w * s := by
                 rw [hγc, hσc]; split_ifs with h0
                 · rcases h0 with h0 | h0 <;> simp [h0]
                 · simp [Nat.mul_comm]
               have hk' : k < n - m * w * s + 1 := Finset.mem_range.mp hk
               rw [hρs, hγs, hσs]; dsimp only; omega }, hγc, hσc⟩
        left_inv := fun ⟨c, _, _⟩ => Subtype.ext (Copartition.ext rfl c.ρ_eq.symm rfl)
        right_inv := by
          rintro ⟨⟨k, _⟩, ⟨γ, _, _, hγs⟩, ⟨_, _, _, _⟩⟩
          have hk' : γ.sum = k := hγs; subst hk'; rfl }
    rw [cpByParts_def, Nat.card_congr e, Nat.card_sigma]
    simp only [Nat.card_prod, ← restrictedPartCount_def, Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.range (n - m * w * s + 1)) (fun k =>
      restrictedPartCount a m w k * restrictedPartCount b m s (n - m * w * s - k))

/-- Fuel-indexed auxiliary recurrence for `partCountZero`. -/
def partCountZeroAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, 0, 0 => 1
  | _ + 1, 0, _ + 1 => 0
  | _ + 1, _ + 1, 0 => 1
  | fuel + 1, w + 1, N + 1 =>
    partCountZeroAux fuel w (N + 1) +
      if w + 1 ≤ N + 1 then partCountZeroAux fuel (w + 1) (N - w) else 0

private lemma partCountZeroAux_eq_of_le :
    ∀ fuel w N : ℕ, w + N ≤ fuel → partCountZeroAux fuel w N = partCountZeroAux (w + N) w N
  | 0, w, N, h => by
    have hw : w = 0 := by omega
    have hN : N = 0 := by omega
    subst hw hN; rfl
  | _ + 1, 0, 0, _ | _ + 1, 0, _ + 1, _ | _ + 1, _ + 1, 0, _ => rfl
  | fuel + 1, w + 1, N + 1, h => by
    have hsum : (w + 1) + (N + 1) = (w + N + 1) + 1 := by omega
    rw [hsum]; simp only [partCountZeroAux]
    rw [partCountZeroAux_eq_of_le fuel w (N + 1) (by omega),
      partCountZeroAux_eq_of_le (w + N + 1) w (N + 1) (by omega)]
    split_ifs with hle
    · rw [partCountZeroAux_eq_of_le fuel (w + 1) (N - w) (by omega),
        partCountZeroAux_eq_of_le (w + N + 1) (w + 1) (N - w) (by omega)]
    · rfl

/-- Number of multisets of $w$ natural numbers (allowing $0$) summing to $N$. -/
def partCountZero (w N : ℕ) : ℕ := partCountZeroAux (w + N) w N

/-- Base value `partCountZero 0 0 = 1`. -/
@[simp] theorem partCountZero_zero_zero : partCountZero 0 0 = 1 := rfl
/-- Base value `partCountZero 0 (N + 1) = 0`. -/
@[simp] theorem partCountZero_zero_succ (N : ℕ) : partCountZero 0 (N + 1) = 0 := rfl
/-- Base value `partCountZero (w + 1) 0 = 1`. -/
@[simp] theorem partCountZero_succ_zero (w : ℕ) : partCountZero (w + 1) 0 = 1 := rfl

/-- Pascal-type recurrence for `partCountZero (w + 1) (N + 1)`. -/
@[simp]
theorem partCountZero_succ_succ (w N : ℕ) :
    partCountZero (w + 1) (N + 1) =
      partCountZero w (N + 1) + if w + 1 ≤ N + 1 then partCountZero (w + 1) (N - w) else 0 := by
  have hsum : (w + 1) + (N + 1) = (w + N + 1) + 1 := by omega
  unfold partCountZero; rw [hsum]; simp only [partCountZeroAux]
  rw [partCountZeroAux_eq_of_le (w + N + 1) w (N + 1) (by omega)]
  split_ifs with hle
  · rw [partCountZeroAux_eq_of_le (w + N + 1) (w + 1) (N - w) (by omega)]
  · rfl

private lemma sum_map_pred {μ : Multiset ℕ} (h0 : 0 ∉ μ) :
    (μ.map (· - 1)).sum + μ.card = μ.sum := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    simp only [Multiset.mem_cons, not_or] at h0
    have ha : a ≠ 0 := Ne.symm h0.1; have ih' := ih h0.2
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega

private lemma sum_map_succ (μ : Multiset ℕ) : (μ.map (· + 1)).sum = μ.sum + μ.card := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; omega

@[instance_reducible]
private noncomputable def fintypeZeroPart (w N : ℕ) :
    Fintype { μ : Multiset ℕ // μ.card = w ∧ μ.sum = N } :=
  Fintype.ofInjective
    (fun μ =>
      (⟨⟨μ.1, μ.2.1⟩, Finset.mem_sym_iff.mpr fun _ hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (μ.2.2 ▸ Multiset.le_sum_of_mem hx))⟩ :
        ↥((Finset.range (N + 1)).sym w)))
    (fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))

private lemma natCard_zeroPart_eq :
    ∀ s w N : ℕ, w + N = s →
      Nat.card { μ : Multiset ℕ // μ.card = w ∧ μ.sum = N } = partCountZero w N := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro w N hs
    have : Fintype { μ : Multiset ℕ // μ.card = w ∧ μ.sum = N } := fintypeZeroPart w N
    cases w with
    | zero =>
      cases N with
      | zero =>
        rw [Nat.card_eq_fintype_card, partCountZero_zero_zero, Fintype.card_eq_one_iff]
        exact ⟨⟨0, rfl, rfl⟩, fun y => Subtype.ext (Multiset.card_eq_zero.mp y.2.1)⟩
      | succ N =>
        have hemp : IsEmpty { μ : Multiset ℕ // μ.card = 0 ∧ μ.sum = N + 1 } := ⟨fun x => by
          have h0 : x.1 = 0 := Multiset.card_eq_zero.mp x.2.1
          have hsum := x.2.2; rw [h0, Multiset.sum_zero] at hsum; omega⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr hemp, partCountZero_zero_succ]
    | succ w =>
      cases N with
      | zero =>
        rw [Nat.card_eq_fintype_card, partCountZero_succ_zero, Fintype.card_eq_one_iff]
        refine ⟨⟨Multiset.replicate (w + 1) 0, by simp, by simp⟩, fun y => Subtype.ext ?_⟩
        have hrep : y.1 = Multiset.replicate y.1.card 0 :=
          Multiset.eq_replicate_card.mpr fun z hz => by
            have := Multiset.le_sum_of_mem hz; rw [y.2.2] at this; omega
        exact hrep.trans (by rw [y.2.1])
      | succ N =>
        rw [partCountZero_succ_succ]
        have : Fintype { μ : Multiset ℕ // μ.card = w ∧ μ.sum = N + 1 } :=
          fintypeZeroPart w (N + 1)
        by_cases hle : w + 1 ≤ N + 1
        · simp only [hle, ↓reduceIte]
          have : Fintype { μ : Multiset ℕ // μ.card = w + 1 ∧ μ.sum = N - w } :=
            fintypeZeroPart (w + 1) (N - w)
          have e : { μ : Multiset ℕ // μ.card = w + 1 ∧ μ.sum = N + 1 } ≃
              { μ : Multiset ℕ // μ.card = w ∧ μ.sum = N + 1 } ⊕
              { μ : Multiset ℕ // μ.card = w + 1 ∧ μ.sum = N - w } :=
            { toFun := fun ⟨μ, hcard, hsum⟩ =>
                if h0 : 0 ∈ μ then
                  Sum.inl ⟨μ.erase 0, by rw [Multiset.card_erase_of_mem h0, hcard]; simp,
                    by have he := Multiset.sum_erase h0; simp only [zero_add] at he; omega⟩
                else
                  Sum.inr ⟨μ.map (· - 1), by simp [hcard],
                    by have hmp := sum_map_pred h0; omega⟩
              invFun := fun
                | Sum.inl ⟨μ', hcard', hsum'⟩ => ⟨0 ::ₘ μ', by simp [hcard'], by simp [hsum']⟩
                | Sum.inr ⟨μ', hcard', hsum'⟩ =>
                  ⟨μ'.map (· + 1), by simp [hcard'], by have hms := sum_map_succ μ'; omega⟩
              left_inv := fun ⟨μ, _, _⟩ => by
                by_cases h0 : 0 ∈ μ
                · simp only [h0, ↓reduceDIte]; exact Subtype.ext (Multiset.cons_erase h0)
                · simp only [h0, ↓reduceDIte]; refine Subtype.ext ?_; dsimp only
                  rw [Multiset.map_map]
                  refine (Multiset.map_congr rfl fun x hx => ?_).trans (Multiset.map_id μ)
                  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
                  dsimp only [Function.comp_apply, id_eq]; omega
              right_inv := fun x => by
                rcases x with ⟨μ', _, _⟩ | ⟨μ', _, _⟩
                · simp only [Multiset.mem_cons_self, ↓reduceDIte]
                  exact congrArg Sum.inl (Subtype.ext (Multiset.erase_cons_head 0 μ'))
                · have hnot : (0 : ℕ) ∉ μ'.map (· + 1) := by simp
                  simp only [hnot, ↓reduceDIte]; refine congrArg Sum.inr (Subtype.ext ?_)
                  dsimp only; rw [Multiset.map_map]
                  refine (Multiset.map_congr rfl fun y _ => ?_).trans (Multiset.map_id μ')
                  dsimp only [Function.comp_apply, id_eq]; omega }
          rw [Nat.card_congr e, Nat.card_sum,
            ih (w + (N + 1)) (by omega) w (N + 1) rfl,
            ih ((w + 1) + (N - w)) (by omega) (w + 1) (N - w) rfl]
        · simp only [hle, ↓reduceIte, add_zero]
          have hmem : ∀ μ : Multiset ℕ, μ.card = w + 1 → μ.sum = N + 1 → 0 ∈ μ := by
            intro μ hc hs'; by_contra hnot; have := sum_map_pred hnot; omega
          have e : { μ : Multiset ℕ // μ.card = w + 1 ∧ μ.sum = N + 1 } ≃
              { μ : Multiset ℕ // μ.card = w ∧ μ.sum = N + 1 } :=
            { toFun := fun ⟨μ, hcard, hsum⟩ =>
                ⟨μ.erase 0, by rw [Multiset.card_erase_of_mem (hmem μ hcard hsum), hcard]; simp,
                  by have he := Multiset.sum_erase (hmem μ hcard hsum)
                     simp only [zero_add] at he; omega⟩
              invFun := fun ⟨μ', hcard', hsum'⟩ => ⟨0 ::ₘ μ', by simp [hcard'], by simp [hsum']⟩
              left_inv := fun ⟨μ, hcard, hsum⟩ =>
                Subtype.ext (Multiset.cons_erase (hmem μ hcard hsum))
              right_inv := fun ⟨μ', _, _⟩ => Subtype.ext (Multiset.erase_cons_head 0 μ') }
          rw [Nat.card_congr e, ih (w + (N + 1)) (by omega) w (N + 1) rfl]

private lemma sum_map_add_mul (a m : ℕ) (μ : Multiset ℕ) :
    (μ.map (fun q => a + m * q)).sum = a * μ.card + m * μ.sum := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons q μ ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring

private lemma map_add_mul_sub_div {a m : ℕ} (hm : 0 < m) {γ : Multiset ℕ}
    (hparts : ∀ x ∈ γ, a ≤ x ∧ x % m = a % m) :
    (γ.map (fun x => (x - a) / m)).map (fun q => a + m * q) = γ := by
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl fun x hx => ?_).trans (Multiset.map_id γ)
  dsimp only [Function.comp_apply, id_eq]
  obtain ⟨hax, hxmod⟩ := hparts x hx
  have hxdiv := Nat.div_add_mod x m; have hadiv := Nat.div_add_mod a m
  have hdivle : a / m ≤ x / m := Nat.div_le_div_right hax
  have hmulsub := Nat.mul_sub_left_distrib m (x / m) (a / m)
  have hsub : x - a = m * (x / m - a / m) := by omega
  rw [hsub, Nat.mul_div_right _ hm]; omega

/-- Closed-form reduction of `restrictedPartCount` to `partCountZero` when $0 < m$. -/
theorem restrictedPartCount_eq_partCountZero (a m w k : ℕ) (hm : 0 < m) :
    restrictedPartCount a m w k =
      if a * w ≤ k ∧ (k - a * w) % m = 0 then partCountZero w ((k - a * w) / m) else 0 := by
  have : Fintype
      { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = k } :=
    fintypePartMultiset a m w k
  split_ifs with hcond
  · obtain ⟨hle, hmod⟩ := hcond
    have : Fintype { μ : Multiset ℕ // μ.card = w ∧ μ.sum = (k - a * w) / m } :=
      fintypeZeroPart w ((k - a * w) / m)
    have hdiv : m * ((k - a * w) / m) = k - a * w :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have e : { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = k } ≃
        { μ : Multiset ℕ // μ.card = w ∧ μ.sum = (k - a * w) / m } :=
      { toFun := fun ⟨γ, hcard, hparts, hsum⟩ =>
          ⟨γ.map (fun x => (x - a) / m), by simp [hcard], by
            have hsum' := congrArg Multiset.sum (map_add_mul_sub_div hm hparts)
            rw [sum_map_add_mul, Multiset.card_map, hcard, hsum] at hsum'
            have hsubeq : m * (γ.map (fun x => (x - a) / m)).sum = k - a * w := by omega
            rw [← hsubeq, Nat.mul_div_right _ hm]⟩
        invFun := fun ⟨μ, hcard, hsum⟩ =>
          ⟨μ.map (fun q => a + m * q), by simp [hcard], by
            intro x hx; rw [Multiset.mem_map] at hx; obtain ⟨q, _, rfl⟩ := hx
            exact ⟨Nat.le_add_right a (m * q), Nat.add_mul_mod_self_left a m q⟩,
           by rw [sum_map_add_mul, hcard, hsum, hdiv]; omega⟩
        left_inv := fun ⟨_, _, hparts, _⟩ => Subtype.ext (map_add_mul_sub_div hm hparts)
        right_inv := fun ⟨μ, _, _⟩ => by
          refine Subtype.ext ?_; dsimp only; rw [Multiset.map_map]
          refine (Multiset.map_congr rfl fun q _ => ?_).trans (Multiset.map_id μ)
          dsimp only [Function.comp_apply, id_eq]
          rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ hm] }
    rw [restrictedPartCount_def, Nat.card_congr e, natCard_zeroPart_eq _ _ _ rfl]
  · have hemp : IsEmpty
        { γ : Multiset ℕ // γ.card = w ∧ (∀ x ∈ γ, a ≤ x ∧ x % m = a % m) ∧ γ.sum = k } := by
      refine ⟨fun ⟨γ, hcard, hparts, hsum⟩ => hcond ?_⟩
      have hsum' := congrArg Multiset.sum (map_add_mul_sub_div hm hparts)
      rw [sum_map_add_mul, Multiset.card_map, hcard, hsum] at hsum'
      refine ⟨by omega, ?_⟩
      have hsubeq : k - a * w = m * (γ.map (fun x => (x - a) / m)).sum := by omega
      rw [hsubeq, Nat.mul_mod_right]
    rw [restrictedPartCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr hemp]

/-- Computable dynamic-programming formula for $cp_{a,b,m}(n)$. -/
def copartitionCount (a b m n : ℕ) : ℕ :=
  ∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
    if (a = 0 ∧ s = 0) ∨ (b = 0 ∧ w = 0) ∨ n < m * w * s then 0
    else ∑ k ∈ Finset.range (n - m * w * s + 1),
      (if a * w ≤ k ∧ (k - a * w) % m = 0 then partCountZero w ((k - a * w) / m) else 0) *
      (if b * s ≤ n - m * w * s - k ∧ (n - m * w * s - k - b * s) % m = 0
       then partCountZero s ((n - m * w * s - k - b * s) / m) else 0)

/-- Equality between $cp_{a,b,m}(n)$ and the computable evaluator `copartitionCount a b m n`
when $0 < m$. -/
theorem cp_eq_copartitionCount (a b m n : ℕ) (hm : 0 < m) :
    cp a b m n = copartitionCount a b m n := by
  rw [cp_eq_sum_cpByParts a b m n hm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s _ => ?_
  rw [cpByParts_eq_sum_mul a b m w s n hm]
  split_ifs with hbad
  · rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [restrictedPartCount_eq_partCountZero a m w k hm,
      restrictedPartCount_eq_partCountZero b m s (n - m * w * s - k) hm]

/-- There are $7$ $(1, 3, 4)$-copartitions of $12$. -/
theorem example_1_1_cp_1_3_4_12 : cp 1 3 4 12 = 7 := by
  rw [cp_eq_copartitionCount 1 3 4 12 (by omega)]; decide

/-- The $7$ explicit $(1, 3, 4)$-copartitions of $12$: $(\{9, 1^3\}, \emptyset, \emptyset)$,
$(\{5^2, 1^2\}, \emptyset, \emptyset)$, $(\{5, 1^7\}, \emptyset, \emptyset)$,
$(\{1^{12}\}, \emptyset, \emptyset)$, $(\{5\}, \{4\}, \{3\})$, $(\{1\}, \{4\}, \{7\})$, and
$(\emptyset, \emptyset, \{3^4\})$. -/
def example_1_1_witness : Fin 7 → Copartition 1 3 4 12
  | 0 => ⟨{9, 1, 1, 1}, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | 1 => ⟨{5, 5, 1, 1}, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | 2 => ⟨5 ::ₘ Multiset.replicate 7 1, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | 3 => ⟨Multiset.replicate 12 1, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | 4 => ⟨{5}, {4}, {3}, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | 5 => ⟨{1}, {4}, {7}, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | 6 => ⟨0, 0, Multiset.replicate 4 3, by simp, by simp, by simp, by simp, by simp, by simp⟩

private def example_1_1_sig (c : Copartition 1 3 4 12) : ℕ × ℕ × ℕ × ℕ :=
  (c.γ.card, c.σ.card, c.γ.count 9, c.γ.count 5)

/-- Injectivity of the $7$-element enumeration `example_1_1_witness`. -/
theorem example_1_1_witness_injective : Function.Injective example_1_1_witness := by
  intro i j h
  have hc : example_1_1_sig (example_1_1_witness i) =
      example_1_1_sig (example_1_1_witness j) := congrArg example_1_1_sig h
  fin_cases i <;> fin_cases j <;> simp [example_1_1_sig, example_1_1_witness] at hc ⊢

/-- Explicit bijection between `Copartition 1 3 4 12` and `Fin 7` exhibiting the $7$
$(1, 3, 4)$-copartitions of $12$. -/
noncomputable def example_1_1_equiv : Copartition 1 3 4 12 ≃ Fin 7 :=
  (Equiv.ofBijective example_1_1_witness
    ((Fintype.bijective_iff_injective_and_card example_1_1_witness).mpr
      ⟨example_1_1_witness_injective, by
        rw [Fintype.card_fin, ← cp_eq_fintype_card, example_1_1_cp_1_3_4_12]⟩)).symm

/-- Inverse evaluation of `example_1_1_equiv` at index `i : Fin 7`. -/
@[simp]
theorem example_1_1_equiv_symm_apply (i : Fin 7) :
    example_1_1_equiv.symm i = example_1_1_witness i := rfl

private lemma cp_of_count {a b m n k : ℕ} (hm : 0 < m) (h : copartitionCount a b m n = k) :
    cp a b m n = k :=
  (cp_eq_copartitionCount a b m n hm).trans h

/-- Exact value $cp_{3,1,4}(2) = 1$. -/
theorem cp_3_1_4_2 : cp 3 1 4 2 = 1 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{3,1,4}(4) = 1$. -/
theorem cp_3_1_4_4 : cp 3 1 4 4 = 1 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{3,1,4}(5) = 2$. -/
theorem cp_3_1_4_5 : cp 3 1 4 5 = 2 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{3,1,4}(10) = 5$. -/
theorem cp_3_1_4_10 : cp 3 1 4 10 = 5 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{5,1,6}(1) = 1$. -/
theorem cp_5_1_6_1 : cp 5 1 6 1 = 1 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{5,1,6}(2) = 1$. -/
theorem cp_5_1_6_2 : cp 5 1 6 2 = 1 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{5,1,6}(9) = 2$. -/
theorem cp_5_1_6_9 : cp 5 1 6 9 = 2 := cp_of_count (by omega) (by decide)
/-- Exact value $cp_{5,1,6}(15) = 5$. -/
theorem cp_5_1_6_15 : cp 5 1 6 15 = 5 := cp_of_count (by omega) (by decide)

end Papers.arxiv_2303_13376
