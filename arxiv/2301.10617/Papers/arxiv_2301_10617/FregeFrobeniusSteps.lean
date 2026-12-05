module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v1, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.FregeTranslation

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1b): Frobenius-Power and Modular-Counting Step Identities

This module contains the bounded-degree `InNSIdeal` lemmas for Frobenius sums of Boolean
polynomials and inductive modular-counting step multiplexing split out from `FregeTranslation.lean`
for Theorem `\label{2.2}` (`[BIKPRS, Thm. 6.7(1)]`) in Jan Krajíček, *"Extended Nullstellensatz
proof systems"* (`arXiv:2301.10617v1`).

## Main declarations

- `Papers.arxiv_2301_10617.inNSIdeal_frob_of_bool_sum`: Frobenius-power annihilation
  $S^p - S \in \mathrm{InNSIdeal}$ for sums $S = \sum_i u_i - c$ of Boolean polynomials.
- `Papers.arxiv_2301_10617.inNSIdeal_mod_axiom_step`: bounded-degree multiplexer identities for
  $C = 1 - (S + u - i)^{p-1}$ in terms of $A = 1 - (S - i)^{p-1}$ and
  $B = 1 - (S + 1 - i)^{p-1}$ modulo $S^p - S$ and $u^2 - u$.

## Source correspondence

- `main.tex` (Section 5, Theorem `\label{2.2}`, lines 831–850):
  bounded-degree Nullstellensatz ideal steps used to translate $\mathrm{MOD}_{p, i}$ gates and
  inductive $\mathrm{MOD}_p$-axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section FrobeniusAndModSteps

/-- Auxiliary Frobenius-power membership: for any polynomial $S$ built as a sum of Boolean
polynomials $u_i$ (with $u_i^2 - u_i \in I$) minus a constant $c \in \mathbb{F}_p$,
$S^p - S \in I$. -/
lemma inNSIdeal_frob_of_bool_sum {p h d_u : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    (u : List (MvPolynomial (σ ⊕ τ) (ZMod p)))
    (hu_deg : ∀ f ∈ u, f.totalDegree ≤ d_u)
    (hu_bool : ∀ f ∈ u, InNSIdeal F levels (2 * d_u) (f ^ 2 - f))
    (c : ZMod p) :
    InNSIdeal F levels (p * max 1 d_u)
      (((u.sum - MvPolynomial.C c) ^ p) - (u.sum - MvPolynomial.C c)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let D := max 1 d_u
  have hsingle : ∀ f ∈ u, InNSIdeal F levels (p * D) (f ^ p - f) := by
    intro f hf
    have hf_deg : f.totalDegree ≤ D := (hu_deg f hf).trans (le_max_right _ _)
    have hid : f ^ p - f = (∑ k ∈ Finset.range (p - 1), f ^ k) * (f ^ 2 - f) := by
      have htele : ∀ n : ℕ, (∑ k ∈ Finset.range n, f ^ k) * (f ^ 2 - f) = f ^ (n + 1) - f := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          have hpow : f ^ n * (f ^ 2 - f) = f ^ (n + 2) - f ^ (n + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (a := f) (n + 1),
              pow_succ (a := f) n]; ring
          rw [hpow]; ring
      rw [htele (p - 1), show p - 1 + 1 = p by omega]
    rw [hid]
    have hq_deg : (∑ k ∈ Finset.range (p - 1), f ^ k).totalDegree ≤ (p - 2) * D := by
      refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
      have hk_lt : k ≤ p - 2 := by have := Finset.mem_range.mp hk; omega
      calc (f ^ k).totalDegree
          ≤ k * f.totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ (p - 2) * D := Nat.mul_le_mul hk_lt hf_deg
    refine (InNSIdeal.mul_left _ ((hu_bool f hf).mono (by omega : 2 * d_u ≤ 2 * D))).mono ?_
    have hmul : (p - 2) * D + 2 * D = p * D := by
      calc (p - 2) * D + 2 * D = ((p - 2) + 2) * D := by ring
        _ = p * D := by rw [Nat.sub_add_cancel hp2]
    omega
  have hsum_frob : InNSIdeal F levels (p * D) (u.sum ^ p - u.sum) := by
    induction u with
    | nil => simp [zero_pow hp.ne_zero, InNSIdeal.zero]
    | cons f fs ih =>
      simp only [List.sum_cons]
      have hadd_p : (f + fs.sum) ^ p - (f + fs.sum) = (f ^ p - f) + (fs.sum ^ p - fs.sum) := by
        rw [add_pow_char]; ring
      rw [hadd_p]
      simpa [max_self] using InNSIdeal.add
        (hsingle f List.mem_cons_self)
        (ih (fun g hg ↦ hu_deg g (List.mem_cons_of_mem _ hg))
          (fun g hg ↦ hu_bool g (List.mem_cons_of_mem _ hg))
          (fun g hg ↦ hsingle g (List.mem_cons_of_mem _ hg)))
  have hsub_p : ((u.sum - MvPolynomial.C c) ^ p) - (u.sum - MvPolynomial.C c) =
      u.sum ^ p - u.sum := by
    rw [sub_pow_char, ← MvPolynomial.C_pow, ZMod.pow_card c]
    ring
  rw [hsub_p]
  exact hsum_frob

private lemma inNSIdeal_bool_mux_laws {p h D : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    (A B C u : MvPolynomial (σ ⊕ τ) (ZMod p))
    (hp2 : 2 ≤ p) (h1D : 1 ≤ D)
    (huD : u.totalDegree ≤ D)
    (hA_deg : A.totalDegree ≤ (p - 1) * D)
    (hB_deg : B.totalDegree ≤ (p - 1) * D)
    (hC_deg : C.totalDegree ≤ (p - 1) * D)
    (hu_boolD : InNSIdeal F levels (2 * D) (u ^ 2 - u))
    (hA_bool : InNSIdeal F levels (2 * p * D) (A ^ 2 - A))
    (hB_bool : InNSIdeal F levels (2 * p * D) (B ^ 2 - B))
    (hDiff : InNSIdeal F levels (2 * p * D) (C - (u * B + (1 - u) * A))) :
    InNSIdeal F levels (4 * p * D) (A ^ 2 - A) ∧
    InNSIdeal F levels (4 * p * D) (B ^ 2 - B) ∧
    InNSIdeal F levels (6 * p * D)
      (1 - (1 - C + ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u)) -
        (1 - C) * ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u))) *
        (1 - ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u)) + C -
        (1 - ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u))) * C)) ∧
    InNSIdeal F levels (4 * p * D) (C * (1 - u) * (1 - A)) ∧
    InNSIdeal F levels (4 * p * D) (C * u * (1 - B)) ∧
    InNSIdeal F levels (4 * p * D) (A * (1 - u) * (1 - C)) ∧
    InNSIdeal F levels (4 * p * D) (B * u * (1 - C)) := by
  have hpD : (p - 1) * D + D = p * D := by
    calc (p - 1) * D + D = (p - 1 + 1) * D := by ring
      _ = p * D := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h2pD : 2 * (p - 1) * D + 2 * D = 2 * p * D := by
    calc 2 * (p - 1) * D + 2 * D = 2 * ((p - 1) * D + D) := by ring
      _ = 2 * p * D := by rw [hpD]; ring
  have h1u : (1 - u).totalDegree ≤ D :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) huD)
  have h1A : (1 - A).totalDegree ≤ (p - 1) * D :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hA_deg)
  have h1B : (1 - B).totalDegree ≤ (p - 1) * D :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hB_deg)
  have h1C : (1 - C).totalDegree ≤ (p - 1) * D :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hC_deg)
  have hAu : (A * (1 - u)).totalDegree ≤ p * D :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hBu : (B * u).totalDegree ≤ p * D :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hAB : (A * B).totalDegree ≤ 2 * (p - 1) * D :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have : (p - 1) * D + (p - 1) * D = 2 * (p - 1) * D := by ring
      omega)
  have hpD_le : (p - 1) * D ≤ p * D := Nat.mul_le_mul_right D (Nat.sub_le p 1)
  have h2pD_eq : p * D + p * D = 2 * p * D := by ring
  have h4pD_eq : 2 * p * D + 2 * p * D = 4 * p * D := by ring
  have h6pD_eq : 2 * p * D + 4 * p * D = 6 * p * D := by ring
  have h2p1D_le : 2 * (p - 1) * D ≤ 2 * p * D := by
    calc 2 * (p - 1) * D = (p - 1) * D + (p - 1) * D := by ring
      _ ≤ p * D + p * D := Nat.add_le_add hpD_le hpD_le
      _ = 2 * p * D := h2pD_eq
  let RHS := (A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u)
  have hRHS_diff : RHS - C = (A * B) * (u ^ 2 - u) - (C - (u * B + (1 - u) * A)) := by
    dsimp only [RHS]; ring
  have hRHS_in : InNSIdeal F levels (2 * p * D) (RHS - C) := by
    rw [hRHS_diff]
    have h1 : InNSIdeal F levels (2 * p * D) ((A * B) * (u ^ 2 - u)) :=
      (InNSIdeal.mul_left (A * B) hu_boolD).mono (by omega)
    simpa [max_self] using InNSIdeal.sub h1 hDiff
  refine ⟨hA_bool.mono (by omega), hB_bool.mono (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · have hC_bool : InNSIdeal F levels (3 * p * D) (C ^ 2 - C) := by
      have hidC : C ^ 2 - C = (C - (u * B + (1 - u) * A)) * (C + u * B + (1 - u) * A - 1) +
          ((B - A) ^ 2 * (u ^ 2 - u) + u * (B ^ 2 - B) + (1 - u) * (A ^ 2 - A)) := by ring
      rw [hidC]
      have hdeg1 : (C + u * B + (1 - u) * A - 1).totalDegree ≤ p * D := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [mul_comm]; exact hAu))
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by omega) (by rw [mul_comm]; exact hBu))
      have hDiff_deg : (C - (u * B + (1 - u) * A)).totalDegree ≤ p * D :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega)
          ((MvPolynomial.totalDegree_add _ _).trans
            (max_le (by rw [mul_comm]; exact hBu) (by rw [mul_comm]; exact hAu))))
      have h3pD_eq : 2 * p * D + p * D = 3 * p * D := by ring
      have h1 : InNSIdeal F levels (3 * p * D)
          ((C - (u * B + (1 - u) * A)) * (C + u * B + (1 - u) * A - 1)) :=
        (InNSIdeal.mul_right (C + u * B + (1 - u) * A - 1) hDiff).mono (by omega)
      have hB2_deg : (B ^ 2 - B).totalDegree ≤ 2 * (p - 1) * D :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_pow _ _).trans (by
            have : 2 * B.totalDegree ≤ 2 * ((p - 1) * D) := Nat.mul_le_mul_left 2 hB_deg
            have : 2 * ((p - 1) * D) = 2 * (p - 1) * D := by ring
            omega)) (by omega))
      have hA2_deg : (A ^ 2 - A).totalDegree ≤ 2 * (p - 1) * D :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_pow _ _).trans (by
            have : 2 * A.totalDegree ≤ 2 * ((p - 1) * D) := Nat.mul_le_mul_left 2 hA_deg
            have : 2 * ((p - 1) * D) = 2 * (p - 1) * D := by ring
            omega)) (by omega))
      have h2 : InNSIdeal F levels (3 * p * D) ((B - A) ^ 2 * (u ^ 2 - u)) := by
        refine (InNSIdeal.mul_left ((B - A) ^ 2) hu_boolD).mono ?_
        have hBA2 : ((B - A) ^ 2).totalDegree ≤ 2 * (p - 1) * D :=
          (MvPolynomial.totalDegree_pow _ _).trans (by
            have hsub := (MvPolynomial.totalDegree_sub _ _).trans (max_le hB_deg hA_deg)
            have : 2 * ((B - A).totalDegree) ≤ 2 * ((p - 1) * D) := Nat.mul_le_mul_left 2 hsub
            have : 2 * ((p - 1) * D) = 2 * (p - 1) * D := by ring
            omega)
        omega
      have h3 : InNSIdeal F levels (3 * p * D) (u * (B ^ 2 - B)) :=
        (InNSIdeal.mul_left u hB_bool).mono (by omega)
      have h4 : InNSIdeal F levels (3 * p * D) ((1 - u) * (A ^ 2 - A)) :=
        (InNSIdeal.mul_left (1 - u) hA_bool).mono (by omega)
      simpa [max_self] using InNSIdeal.add h1 (InNSIdeal.add (InNSIdeal.add h2 h3) h4)
    have hRHS_deg : RHS.totalDegree ≤ 2 * p * D := by
      dsimp only [RHS]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hid : 1 - (1 - C + RHS - (1 - C) * RHS) * (1 - RHS + C - (1 - RHS) * C) =
        - (RHS - C) * ((1 + (C ^ 2 - C)) * (2 * C - 1) + C * (C - 1) * (RHS - C)) -
        (C ^ 2 - C) * (C ^ 2 - C + 2) := by ring
    change InNSIdeal F levels (6 * p * D)
      (1 - (1 - C + RHS - (1 - C) * RHS) * (1 - RHS + C - (1 - RHS) * C))
    rw [hid]
    have hX_deg : (C ^ 2 - C).totalDegree ≤ 2 * (p - 1) * D :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_pow _ _).trans (by
          have : 2 * C.totalDegree ≤ 2 * ((p - 1) * D) := Nat.mul_le_mul_left 2 hC_deg
          have : 2 * ((p - 1) * D) = 2 * (p - 1) * D := by ring
          omega)) (by omega))
    have h2_deg : ((2 : MvPolynomial (σ ⊕ τ) (ZMod p))).totalDegree ≤ 0 := by
      rw [show (2 : MvPolynomial (σ ⊕ τ) (ZMod p)) = 1 + 1 by norm_num]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    have hq1 : ((1 + (C ^ 2 - C)) * (2 * C - 1) + C * (C - 1) * (RHS - C)).totalDegree ≤
        4 * p * D := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1X : (1 + (C ^ 2 - C)).totalDegree ≤ 2 * (p - 1) * D :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) hX_deg)
        have h2C : (2 * C - 1).totalDegree ≤ (p - 1) * D := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          omega
        have : 2 * (p - 1) * D + (p - 1) * D ≤ 4 * p * D := by omega
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hCC : (C * (C - 1)).totalDegree ≤ 2 * (p - 1) * D :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            have hsub : (C - 1).totalDegree ≤ (p - 1) * D :=
              (MvPolynomial.totalDegree_sub _ _).trans (max_le hC_deg (by simp))
            have : (p - 1) * D + (p - 1) * D = 2 * (p - 1) * D := by ring
            omega)
        have hRC : (RHS - C).totalDegree ≤ 2 * p * D :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le hRHS_deg (by omega))
        omega
    have h3pD : 3 * p * D = p * D + 2 * p * D := by ring
    have h6pD : 6 * p * D = 3 * p * D + 3 * p * D := by ring
    have hq2 : (C ^ 2 - C + 2).totalDegree ≤ 3 * p * D :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    have ht1 : InNSIdeal F levels (6 * p * D)
        (- (RHS - C) * ((1 + (C ^ 2 - C)) * (2 * C - 1) + C * (C - 1) * (RHS - C))) := by
      rw [neg_mul]
      exact ((InNSIdeal.mul_right _ hRHS_in).mono (by omega)).neg
    have ht2 : InNSIdeal F levels (6 * p * D) ((C ^ 2 - C) * (C ^ 2 - C + 2)) :=
      (InNSIdeal.mul_right _ hC_bool).mono (by omega)
    simpa [max_self] using InNSIdeal.sub ht1 ht2
  · have hid : C * (1 - u) * (1 - A) =
        (C - (u * B + (1 - u) * A)) * ((1 - u) * (1 - A)) +
        (- (B * (1 - A))) * (u ^ 2 - u) - (1 - u) ^ 2 * (A ^ 2 - A) := by ring
    rw [hid]
    have ht1 : InNSIdeal F levels (4 * p * D)
        ((C - (u * B + (1 - u) * A)) * ((1 - u) * (1 - A))) := by
      refine (InNSIdeal.mul_right ((1 - u) * (1 - A)) hDiff).mono ?_
      have : ((1 - u) * (1 - A)).totalDegree ≤ p * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      omega
    have ht2 : InNSIdeal F levels (4 * p * D) ((- (B * (1 - A))) * (u ^ 2 - u)) := by
      refine (InNSIdeal.mul_left (- (B * (1 - A))) hu_boolD).mono ?_
      rw [MvPolynomial.totalDegree_neg]
      have : (B * (1 - A)).totalDegree ≤ 2 * (p - 1) * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have : (p - 1) * D + (p - 1) * D = 2 * (p - 1) * D := by ring
          omega)
      omega
    have ht3 : InNSIdeal F levels (4 * p * D) ((1 - u) ^ 2 * (A ^ 2 - A)) := by
      refine (InNSIdeal.mul_left ((1 - u) ^ 2) hA_bool).mono ?_
      have : ((1 - u) ^ 2).totalDegree ≤ 2 * D :=
        (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
    simpa [max_self] using InNSIdeal.sub (InNSIdeal.add ht1 ht2) ht3
  · have hid : C * u * (1 - B) =
        (C - (u * B + (1 - u) * A)) * (u * (1 - B)) +
        (- (A * (1 - B))) * (u ^ 2 - u) - u ^ 2 * (B ^ 2 - B) := by ring
    rw [hid]
    have ht1 : InNSIdeal F levels (4 * p * D)
        ((C - (u * B + (1 - u) * A)) * (u * (1 - B))) := by
      refine (InNSIdeal.mul_right (u * (1 - B)) hDiff).mono ?_
      have : (u * (1 - B)).totalDegree ≤ p * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      omega
    have ht2 : InNSIdeal F levels (4 * p * D) ((- (A * (1 - B))) * (u ^ 2 - u)) := by
      refine (InNSIdeal.mul_left (- (A * (1 - B))) hu_boolD).mono ?_
      rw [MvPolynomial.totalDegree_neg]
      have : (A * (1 - B)).totalDegree ≤ 2 * (p - 1) * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have : (p - 1) * D + (p - 1) * D = 2 * (p - 1) * D := by ring
          omega)
      omega
    have ht3 : InNSIdeal F levels (4 * p * D) (u ^ 2 * (B ^ 2 - B)) := by
      refine (InNSIdeal.mul_left (u ^ 2) hB_bool).mono ?_
      have : (u ^ 2).totalDegree ≤ 2 * D :=
        (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
    simpa [max_self] using InNSIdeal.sub (InNSIdeal.add ht1 ht2) ht3
  · have hid : A * (1 - u) * (1 - C) =
        (- (C - (u * B + (1 - u) * A))) * ((1 - u) * A) +
        (- ((1 - B) * A)) * (u ^ 2 - u) - (1 - u) ^ 2 * (A ^ 2 - A) := by ring
    rw [hid]
    have ht1 : InNSIdeal F levels (4 * p * D)
        ((- (C - (u * B + (1 - u) * A))) * ((1 - u) * A)) := by
      refine (InNSIdeal.mul_right ((1 - u) * A) hDiff.neg).mono ?_
      have : ((1 - u) * A).totalDegree ≤ p * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      omega
    have ht2 : InNSIdeal F levels (4 * p * D) ((- ((1 - B) * A)) * (u ^ 2 - u)) := by
      refine (InNSIdeal.mul_left (- ((1 - B) * A)) hu_boolD).mono ?_
      rw [MvPolynomial.totalDegree_neg]
      have : ((1 - B) * A).totalDegree ≤ 2 * (p - 1) * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have : (p - 1) * D + (p - 1) * D = 2 * (p - 1) * D := by ring
          omega)
      omega
    have ht3 : InNSIdeal F levels (4 * p * D) ((1 - u) ^ 2 * (A ^ 2 - A)) := by
      refine (InNSIdeal.mul_left ((1 - u) ^ 2) hA_bool).mono ?_
      have : ((1 - u) ^ 2).totalDegree ≤ 2 * D :=
        (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
    simpa [max_self] using InNSIdeal.sub (InNSIdeal.add ht1 ht2) ht3
  · have hid : B * u * (1 - C) =
        (- (C - (u * B + (1 - u) * A))) * (u * B) +
        (- ((1 - A) * B)) * (u ^ 2 - u) - u ^ 2 * (B ^ 2 - B) := by ring
    rw [hid]
    have ht1 : InNSIdeal F levels (4 * p * D)
        ((- (C - (u * B + (1 - u) * A))) * (u * B)) := by
      refine (InNSIdeal.mul_right (u * B) hDiff.neg).mono ?_
      have : (u * B).totalDegree ≤ p * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      omega
    have ht2 : InNSIdeal F levels (4 * p * D) ((- ((1 - A) * B)) * (u ^ 2 - u)) := by
      refine (InNSIdeal.mul_left (- ((1 - A) * B)) hu_boolD).mono ?_
      rw [MvPolynomial.totalDegree_neg]
      have : ((1 - A) * B).totalDegree ≤ 2 * (p - 1) * D :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have : (p - 1) * D + (p - 1) * D = 2 * (p - 1) * D := by ring
          omega)
      omega
    have ht3 : InNSIdeal F levels (4 * p * D) (u ^ 2 * (B ^ 2 - B)) := by
      refine (InNSIdeal.mul_left (u ^ 2) hB_bool).mono ?_
      have : (u ^ 2).totalDegree ≤ 2 * D :=
        (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
    simpa [max_self] using InNSIdeal.sub (InNSIdeal.add ht1 ht2) ht3

/-- Helper for `IsModPAxiom` step case: given $S, u$ with $S^p - S \in I$ and $u^2 - u \in I$,
both $A = 1 - (S - c)^{p-1}$ and $B = 1 - (S + 1 - c)^{p-1}$ are Boolean modulo $I$, and
$C = 1 - (S + u - c)^{p-1}$ agrees with $(A \wedge \neg u) \vee (B \wedge u)$ modulo $I$. -/
lemma inNSIdeal_mod_axiom_step {p h d_S d_u : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ τ h))}
    (S u : MvPolynomial (σ ⊕ τ) (ZMod p)) (i : ZMod p)
    (hS_deg : S.totalDegree ≤ d_S) (hu_deg : u.totalDegree ≤ d_u)
    (hS_frob : InNSIdeal F levels (p * max 1 d_S) (S ^ p - S))
    (hu_bool : InNSIdeal F levels (2 * d_u) (u ^ 2 - u)) :
    let D := max 1 (max d_S d_u)
    let C := 1 - (S + u - MvPolynomial.C i) ^ (p - 1)
    let A := 1 - (S - MvPolynomial.C i) ^ (p - 1)
    let B := 1 - (S + 1 - MvPolynomial.C i) ^ (p - 1)
    InNSIdeal F levels (4 * p * D) (A ^ 2 - A) ∧
    InNSIdeal F levels (4 * p * D) (B ^ 2 - B) ∧
    InNSIdeal F levels (6 * p * D)
      (1 - (1 - C + ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u)) -
        (1 - C) * ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u))) *
        (1 - ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u)) + C -
        (1 - ((A * (1 - u)) + (B * u) - (A * (1 - u)) * (B * u))) * C)) ∧
    InNSIdeal F levels (4 * p * D) (C * (1 - u) * (1 - A)) ∧
    InNSIdeal F levels (4 * p * D) (C * u * (1 - B)) ∧
    InNSIdeal F levels (4 * p * D) (A * (1 - u) * (1 - C)) ∧
    InNSIdeal F levels (4 * p * D) (B * u * (1 - C)) := by
  intro D C A B
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have h1D : 1 ≤ D := le_max_left _ _
  have hSD : S.totalDegree ≤ D := hS_deg.trans ((le_max_left _ _).trans (le_max_right _ _))
  have huD : u.totalDegree ≤ D := hu_deg.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmax_S : max 1 d_S ≤ D := max_le h1D ((le_max_left d_S d_u).trans (le_max_right 1 _))
  have hA_deg : A.totalDegree ≤ (p - 1) * D := by
    dsimp only [A]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hSD (by simp))))
  have hB_deg : B.totalDegree ≤ (p - 1) * D := by
    dsimp only [B]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le hSD (by simp))) (by simp))))
  have hC_deg : C.totalDegree ≤ (p - 1) * D := by
    dsimp only [C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le hSD huD)) (by simp))))
  have hA_bool : InNSIdeal F levels (2 * p * D) (A ^ 2 - A) := by
    have hid : A ^ 2 - A = (S - MvPolynomial.C i) ^ (p - 2) * (S ^ p - S) := by
      have hexp : 2 * (p - 1) = p + (p - 2) := by omega
      have hsub : (S - MvPolynomial.C i) ^ p - (S - MvPolynomial.C i) = S ^ p - S := by
        rw [sub_pow_char, ← MvPolynomial.C_pow, ZMod.pow_card i]; ring
      dsimp only [A]
      calc (1 - (S - MvPolynomial.C i) ^ (p - 1)) ^ 2 - (1 - (S - MvPolynomial.C i) ^ (p - 1))
          = (S - MvPolynomial.C i) ^ (2 * (p - 1)) - (S - MvPolynomial.C i) ^ (p - 1) := by
              rw [two_mul, pow_add]; ring
        _ = (S - MvPolynomial.C i) ^ (p - 2) *
              ((S - MvPolynomial.C i) ^ p - (S - MvPolynomial.C i)) := by
              rw [hexp, pow_add, show p - 1 = (p - 2) + 1 by omega, pow_succ]; ring
        _ = (S - MvPolynomial.C i) ^ (p - 2) * (S ^ p - S) := by rw [hsub]
    rw [hid]
    have hq : ((S - MvPolynomial.C i) ^ (p - 2)).totalDegree ≤ (p - 2) * D :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le hSD (by simp))))
    refine (InNSIdeal.mul_left _ (hS_frob.mono (Nat.mul_le_mul_left p hmax_S))).mono ?_
    have hp2_le : (p - 2) * D ≤ p * D := Nat.mul_le_mul_right D (Nat.sub_le p 2)
    have h2pD : p * D + p * D = 2 * p * D := by ring
    omega
  have hB_bool : InNSIdeal F levels (2 * p * D) (B ^ 2 - B) := by
    have hid : B ^ 2 - B = (S + 1 - MvPolynomial.C i) ^ (p - 2) * (S ^ p - S) := by
      have hexp : 2 * (p - 1) = p + (p - 2) := by omega
      have hsub : (S + 1 - MvPolynomial.C i) ^ p - (S + 1 - MvPolynomial.C i) = S ^ p - S := by
        rw [sub_pow_char, add_pow_char, one_pow, ← MvPolynomial.C_pow, ZMod.pow_card i]; ring
      dsimp only [B]
      calc (1 - (S + 1 - MvPolynomial.C i) ^ (p - 1)) ^ 2 -
              (1 - (S + 1 - MvPolynomial.C i) ^ (p - 1))
          = (S + 1 - MvPolynomial.C i) ^ (2 * (p - 1)) -
              (S + 1 - MvPolynomial.C i) ^ (p - 1) := by
              rw [two_mul, pow_add]; ring
        _ = (S + 1 - MvPolynomial.C i) ^ (p - 2) *
              ((S + 1 - MvPolynomial.C i) ^ p - (S + 1 - MvPolynomial.C i)) := by
              rw [hexp, pow_add, show p - 1 = (p - 2) + 1 by omega, pow_succ]; ring
        _ = (S + 1 - MvPolynomial.C i) ^ (p - 2) * (S ^ p - S) := by rw [hsub]
    rw [hid]
    have hq : ((S + 1 - MvPolynomial.C i) ^ (p - 2)).totalDegree ≤ (p - 2) * D :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le hSD (by simp))) (by simp))))
    refine (InNSIdeal.mul_left _ (hS_frob.mono (Nat.mul_le_mul_left p hmax_S))).mono ?_
    have hp2_le : (p - 2) * D ≤ p * D := Nat.mul_le_mul_right D (Nat.sub_le p 2)
    have h2pD : p * D + p * D = 2 * p * D := by ring
    omega
  obtain ⟨Q_step, hQ_deg, hQ_eq⟩ := mod_step_poly_id S u i (p - 1)
  have hC_step : C - (u * B + (1 - u) * A) = (-Q_step) * (u ^ 2 - u) := by
    dsimp only [C, A, B]
    have h1 : (1 - (S + u - MvPolynomial.C i) ^ (p - 1)) -
        (u * (1 - (S + 1 - MvPolynomial.C i) ^ (p - 1)) +
          (1 - u) * (1 - (S - MvPolynomial.C i) ^ (p - 1))) =
        - ((S + u - MvPolynomial.C i) ^ (p - 1) -
          (u * (S + 1 - MvPolynomial.C i) ^ (p - 1) +
            (1 - u) * (S - MvPolynomial.C i) ^ (p - 1))) := by ring
    rw [h1, hQ_eq]; ring
  have hQ_bound : (-Q_step).totalDegree ≤ (p - 1) * (D + 1) := by
    rw [MvPolynomial.totalDegree_neg]
    exact hQ_deg.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (max_le hSD huD)))
  have hu_boolD : InNSIdeal F levels (2 * D) (u ^ 2 - u) :=
    hu_bool.mono (by omega : 2 * d_u ≤ 2 * D)
  have hDiff : InNSIdeal F levels (2 * p * D) (C - (u * B + (1 - u) * A)) := by
    rw [hC_step]
    refine (InNSIdeal.mul_left _ hu_boolD).mono ?_
    have h1 : (p - 1) * (D + 1) + 2 * D = (p + 1) * D + (p - 1) := by
      have : p - 1 + 2 = p + 1 := by omega
      calc (p - 1) * (D + 1) + 2 * D = ((p - 1) + 2) * D + (p - 1) := by ring
        _ = (p + 1) * D + (p - 1) := by rw [this]
    nlinarith
  exact inNSIdeal_bool_mux_laws A B C u hp2 h1D huD hA_deg hB_deg hC_deg
    hu_boolD hA_bool hB_bool hDiff

end FrobeniusAndModSteps

end Papers.arxiv_2301_10617
