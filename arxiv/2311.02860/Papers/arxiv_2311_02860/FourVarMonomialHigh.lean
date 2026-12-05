module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_02860.FourVarMonomialLow

import Mathlib.Algebra.Field.ULift

/-!
# Four-Variable Quadratic Monomial Ideals (Cases 5–9) and Disproof of Conjecture 1

Unconditional resolution of Cases 5–9 of Conjecture 4 (Section 3, lines 297–312) and unconditional
disproof of Conjecture 1 (Section 1, lines 66–68) of Ralf Fröberg, *Hilbert coefficients of
quadratic algebras* (`arXiv:2311.02860v1`), under standard Lean axioms.

## Main declarations

* Case 5 (`(16, 12, 6, 1, 0)`): `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_star_pow_iff`,
  `hilbertSeriesTail_four_star`, `idealHilbertCoeff_four_star`,
  `idealHilbertCoeff_four_star_three_ne_zero`.
* Case 6 (`(16, 12, 5, 1, 0)`): `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_path_pow_iff`,
  `hilbertSeriesTail_four_path`, `idealHilbertCoeff_four_path`,
  `idealHilbertCoeff_four_path_three_ne_zero`.
* Case 7 (`(16, 12, 1, -2, 0)`):
  `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_cycle_pow_iff`,
  `hilbertSeriesTail_four_cycle`, `idealHilbertCoeff_four_cycle`,
  `idealHilbertCoeff_four_cycle_three_lt_zero`, `idealHilbertCoeff_four_cycle_three_ne_two`.
* Case 8 (`(16, 12, 3, 0, 0)`):
  `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_four_edges_pow_iff`,
  `hilbertSeriesTail_four_four_edges`, `idealHilbertCoeff_four_four_edges`.
* Case 9 (`(16, 12, 1, -1, 0)`):
  `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_five_edges_pow_iff`,
  `hilbertSeriesTail_four_five_edges`, `idealHilbertCoeff_four_five_edges`,
  `idealHilbertCoeff_four_five_edges_three_lt_zero`,
  `idealHilbertCoeff_four_five_edges_three_ne_one`.
* Conjecture 1 refutation: `Papers.«arxiv-2311.02860».not_quadraticHilbertCoeffNonnegFor_four`,
  `Papers.«arxiv-2311.02860».not_quadraticHilbertCoeffNonnegConjecture`.

## Source correspondence

* `arXiv:2311.02860v1`, Section 3, Conjecture 4, items 5–9 (lines 297–312) and Section 1,
  Conjecture 1 (lines 66–68).
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Shared arithmetic and counting helpers -/

private lemma two_mul_choose_add_one_two_high :
    ∀ s : ℕ, 2 * (Nat.choose (s + 1) 2 : ℤ) = (s : ℤ) * ((s : ℤ) + 1)
  | 0 => rfl
  | s + 1 => by
    rw [Nat.choose_succ_succ (s + 1) 1, Nat.choose_one_right, Nat.cast_add, mul_add]
    have ih := two_mul_choose_add_one_two_high s; push_cast at ih ⊢; linarith

private lemma two_mul_choose_two_high : ∀ s : ℕ, 2 * Nat.choose s 2 = s * (s - 1)
  | 0 => rfl
  | s + 1 => by
    rw [Nat.choose_succ_succ s 1, Nat.choose_one_right, mul_add, two_mul_choose_two_high s]
    rcases s with _ | s' <;> [simp; (simp only [add_tsub_cancel_right]; ring)]

private lemma sum_range_two_mul_add_one_high :
    ∀ s : ℕ, (∑ j ∈ Finset.range s, (2 * j + 1)) = s ^ 2
  | 0 => rfl
  | s + 1 => by rw [Finset.sum_range_succ, sum_range_two_mul_add_one_high s]; ring

private lemma sum_range_two_mul_add_two_high :
    ∀ s : ℕ, (∑ j ∈ Finset.range s, (2 * j + 2)) = 2 * Nat.choose (s + 1) 2
  | 0 => rfl
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul_add_two_high s,
      show Nat.choose (s + 1 + 1) 2 = Nat.choose (s + 1) 1 + Nat.choose (s + 1) 2 from
        Nat.choose_succ_succ (s + 1) 1, Nat.choose_one_right]
    omega

private lemma single_add_single_le_fin4_iff {i j : Fin 4} (hij : i ≠ j) {α : Fin 4 →₀ ℕ} :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ α ↔ 1 ≤ α i ∧ 1 ≤ α j := by
  rw [Finsupp.le_def]
  refine ⟨fun h ↦ ⟨by simpa [hij.symm] using h i, by simpa [hij] using h j⟩, fun ⟨hi, hj⟩ m ↦ ?_⟩
  by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hij, hij.symm, hi, hj]

private lemma add_three_half_lt_iff {s a b c d : ℕ} (hsum : a + b + c + d = 2 * s) :
    a + b / 2 + c / 2 + d / 2 < s ↔
      (a = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0) ∨
        (a = 0 ∧ b % 2 = 1 ∧ d % 2 = 1 ∧ c % 2 = 0) ∨
        (a = 0 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ b % 2 = 0) ∨
        (a = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1) := by
  rw [show a + b / 2 + c / 2 + d / 2 < s ↔ a < b % 2 + c % 2 + d % 2 by omega]
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> simp [hb, hc, hd] <;> omega

private lemma half_add_mid_add_half_lt_iff {s x y z : ℕ} (hsum : x + y + z = 2 * s) :
    x / 2 + y + z / 2 < s ↔ y = 0 ∧ x % 2 = 1 ∧ z % 2 = 1 :=
  ⟨fun _ ↦ ⟨by omega, by omega, by omega⟩, by rintro ⟨rfl, _, _⟩; omega⟩

private lemma sum_two_add_two_half_lt_iff {s x y z w : ℕ} (hsum : x + y + z + w = 2 * s) :
    x + y + z / 2 + w / 2 < s ↔ x = 0 ∧ y = 0 ∧ z % 2 = 1 ∧ w % 2 = 1 :=
  ⟨fun _ ↦ ⟨by omega, by omega, by omega, by omega⟩, by rintro ⟨rfl, rfl, _, _⟩; omega⟩

private lemma card_perm_eq_fin4 (d : ℕ) (σ : Equiv.Perm (Fin 4)) (i0 i1 i2 i3 : Fin 4)
    (hi : σ 0 = i0 ∧ σ 1 = i1 ∧ σ 2 = i2 ∧ σ 3 = i3) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    [DecidablePred fun α : Fin 4 →₀ ℕ ↦ P (α 0) (α 1) (α 2) (α 3)]
    [DecidablePred fun α : Fin 4 →₀ ℕ ↦ P (α i0) (α i1) (α i2) (α i3)] :
    ((Finset.univ : Finset (Fin 4)).finsuppAntidiag d |>.filter
      fun α : Fin 4 →₀ ℕ ↦ P (α i0) (α i1) (α i2) (α i3)).card =
    ((Finset.univ : Finset (Fin 4)).finsuppAntidiag d |>.filter
      fun α : Fin 4 →₀ ℕ ↦ P (α 0) (α 1) (α 2) (α 3)).card := by
  rcases hi with ⟨rfl, rfl, rfl, rfl⟩
  refine Finset.card_bij (fun α _ ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ α (σ i)))
    (fun α hα ↦ ?_) (fun α₁ _ α₂ _ heq ↦ ?_) (fun β hβ ↦ ?_)
  · rcases Finset.mem_filter.mp hα with ⟨hanti, hP⟩
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    exact ⟨⟨by simp [(Finset.mem_finsuppAntidiag.mp hanti).1, Equiv.sum_comp σ fun i ↦ α i],
      Finset.subset_univ _⟩, hP⟩
  · have h : ∀ j : Fin 4, α₁ (σ j) = α₂ (σ j) := fun j ↦ congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
    ext i; simpa using h (σ.symm i)
  · rcases Finset.mem_filter.mp hβ with ⟨hanti, hP⟩
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ β (σ.symm i)), ?_, by ext i; simp⟩
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    exact ⟨⟨by simp [(Finset.mem_finsuppAntidiag.mp hanti).1, Equiv.sum_comp σ.symm fun i ↦ β i],
      Finset.subset_univ _⟩, by simpa using hP⟩

private lemma card_zero_zero_odd_odd_fin4 (s : ℕ) :
    ((Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s) |>.filter
      fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 = 0 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1).card = s := by
  classical
  conv_rhs => rw [← Finset.card_range s]
  refine (Finset.card_bij (fun j _ ↦ mkFin4 0 0 (2 * j + 1) (2 * (s - 1 - j) + 1))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rw [Finset.mem_range] at hj; rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    exact ⟨by omega, trivial, trivial, by omega, by omega⟩
  · have : 2 * j₁ + 1 = 2 * j₂ + 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    omega
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h0, h1, h2, h3⟩
    have := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨α 2 / 2, Finset.mem_range.mpr (by omega), ?_⟩
    conv_rhs => rw [← mkFin4_eta α]
    congr 1 <;> omega

private lemma card_sigma_odd_fin4 (s off : ℕ) (hoff : off = 1 ∨ off = 2) :
    ((Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s) |>.filter fun α : Fin 4 →₀ ℕ ↦
      α 0 = 0 ∧ 2 - off ≤ α 2 ∧ (α 1 + α 2) % 2 = 1 ∧ α 3 % 2 = 1).card =
      ∑ k ∈ Finset.range s, (2 * k + off) := by
  classical
  rw [← show ((Finset.range s).sigma fun k ↦ Finset.range (2 * k + off)).card =
      ∑ k ∈ Finset.range s, (2 * k + off) by simp [Finset.card_sigma]]
  refine (Finset.card_bij
    (fun p _ ↦ mkFin4 0 p.2 (2 * p.1 + 1 - p.2) (2 * (s - 1 - p.1) + 1))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rcases Finset.mem_sigma.mp hp with ⟨hk, hx⟩; rw [Finset.mem_range] at hk hx
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    exact ⟨by omega, trivial, by omega, by omega, by omega⟩
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hk₁, hx₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hk₂, hx₂⟩
    rw [Finset.mem_range] at hk₁ hx₁ hk₂ hx₂
    have he1 : p₁.2 = p₂.2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have he2 : 2 * p₁.1 + 1 - p₁.2 = 2 * p₂.1 + 1 - p₂.2 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    exact Sigma.ext (by omega) (heq_of_eq he1)
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h0, h2, h12, h3⟩
    have := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨⟨(α 1 + α 2) / 2, α 1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only
      exact ⟨by omega, by omega⟩
    · dsimp only; conv_rhs => rw [← mkFin4_eta α]
      congr 1 <;> omega

private lemma mem_monomialUpperSet_four_pairs_iff_of {k : Type*} [Field k]
    {E : Set (Fin 4 × Fin 4)} (hE : ∀ e ∈ E, e.1 ≠ e.2) {P : Prop} {α : Fin 4 →₀ ℕ}
    (hfwd : (2 ≤ α 0 → P) ∧ (2 ≤ α 1 → P) ∧ (2 ≤ α 2 → P) ∧ (2 ≤ α 3 → P))
    (hefwd : ∀ e ∈ E, 1 ≤ α e.1 → 1 ≤ α e.2 → P)
    (hbwd : P → α 0 < 2 → α 1 < 2 → α 2 < 2 → α 3 < 2 → ∃ e ∈ E, 1 ≤ α e.1 ∧ 1 ≤ α e.2) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 ((fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' E)) ↔ P := by
  rw [mem_monomialUpperSet_squarefreeQuad_pairs_iff]
  refine ⟨?_, fun hP ↦ ?_⟩
  · rintro (⟨i, hi⟩ | ⟨e, he, hle⟩)
    · fin_cases i
      exacts [hfwd.1 hi, hfwd.2.1 hi, hfwd.2.2.1 hi, hfwd.2.2.2 hi]
    · have := (single_add_single_le_fin4_iff (hE e he)).mp hle; exact hefwd e he this.1 this.2
  · by_cases h0 : 2 ≤ α 0; · exact Or.inl ⟨0, h0⟩
    by_cases h1 : 2 ≤ α 1; · exact Or.inl ⟨1, h1⟩
    by_cases h2 : 2 ≤ α 2; · exact Or.inl ⟨2, h2⟩
    by_cases h3 : 2 ≤ α 3; · exact Or.inl ⟨3, h3⟩
    obtain ⟨e, he, ha1, ha2⟩ := hbwd hP (by omega) (by omega) (by omega) (by omega)
    exact Or.inr ⟨e, he, (single_add_single_le_fin4_iff (hE e he)).mpr ⟨ha1, ha2⟩⟩

private lemma isQuad_four_of_mul_X {k : Type*} [Field k] {M : Set (MvPolynomial (Fin 4) k)}
    (hM : ∀ p ∈ M, ∃ i j : Fin 4, p = X i * X j) :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 4 M) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    obtain ⟨i, j, rfl⟩ := hM _ hp; simpa using (isHomogeneous_X k i).mul (isHomogeneous_X k j)

private lemma div2_add_le {a b c : ℕ} (h : a + b ≤ c) : a / 2 + b / 2 ≤ c / 2 := by omega
private lemma div2_sub2_add_one {a : ℕ} (ha : 2 ≤ a) : (a - 2) / 2 + 1 = a / 2 := by omega
private lemma div2_sub2_add {x y : ℕ} (hx : 2 ≤ x) : (x - 2 + y) / 2 + 1 = (x + y) / 2 := by omega
private lemma div2_add_sub2 {x y : ℕ} (hy : 2 ≤ y) : (x + (y - 2)) / 2 + 1 = (x + y) / 2 := by omega
private lemma div2_sub1_sub1 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (x - 1 + (y - 1)) / 2 + 1 = (x + y) / 2 := by omega
private lemma div2_sub1_of_odd {a : ℕ} (ha : a % 2 = 1) : (a - 1) / 2 = a / 2 := by omega

private lemma div2_sum4_peel {t a b c d ga gb gc gd : ℕ}
    (h : t + 1 ≤ (a + b + c + d) / 2) (ha : ga ≤ a) (hb : gb ≤ b) (hc : gc ≤ c) (hd : gd ≤ d)
    (h2 : ga + gb + gc + gd = 2) :
    t ≤ (a - ga + (b - gb) + (c - gc) + (d - gd)) / 2 := by omega

private lemma mem_monomialUpperSet_pow_fin4_of_step {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 4) k)} (hI : IsMonomialIdeal I)
    (Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (hQ0 : ∀ a b c d, Q 0 a b c d)
    (hQ1 : ∀ α : Fin 4 →₀ ℕ, α ∈ monomialUpperSet I ↔ Q 1 (α 0) (α 1) (α 2) (α 3))
    (hadd : ∀ {s a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℕ},
      Q s a0 a1 a2 a3 → Q 1 b0 b1 b2 b3 →
      a0 + b0 ≤ c0 → a1 + b1 ≤ c1 → a2 + b2 ≤ c2 → a3 + b3 ≤ c3 → Q (s + 1) c0 c1 c2 c3)
    (hsub : ∀ {t a b c d : ℕ}, Q (t + 1) a b c d →
      ∃ ga gb gc gd, ga ≤ a ∧ gb ≤ b ∧ gc ≤ c ∧ gd ≤ d ∧
        Q 1 ga gb gc gd ∧ Q t (a - ga) (b - gb) (c - gc) (d - gd)) :
    ∀ (s : ℕ) (α : Fin 4 →₀ ℕ), α ∈ monomialUpperSet (I ^ s) ↔ Q s (α 0) (α 1) (α 2) (α 3) :=
  mem_monomialUpperSet_pow_iff_of_step hI (fun t β ↦ Q t (β 0) (β 1) (β 2) (β 3))
    (fun _ ↦ hQ0 _ _ _ _) hQ1
    (fun {_ _ _ _} h1 h2 hle ↦ hadd h1 h2 (hle 0) (hle 1) (hle 2) (hle 3))
    (fun {_ _} h ↦ by
      obtain ⟨ga, gb, gc, gd, ha, hb, hc, hd, h1, ht⟩ := hsub h
      refine ⟨mkFin4 ga gb gc gd, mkFin4_le_iff.mpr ⟨ha, hb, hc, hd⟩, ?_, ?_⟩
      · simpa only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three] using h1
      · simpa only [Finsupp.tsub_apply, mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three] using ht)

private lemma finrank_quotient_four_pow_of_tail {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 4) k)} (hQ : IsQuadraticIdeal I)
    [IsArtinianRing (MvPolynomial (Fin 4) k ⧸ I)] {s c : ℕ} (hs : 1 ≤ s)
    (htail : (hilbertSeriesTail k 4 I s).eval 1 = (c : ℤ)) :
    Module.finrank k (MvPolynomial (Fin 4) k ⧸ I ^ s) = Nat.choose (2 * s + 3) 4 + c := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail hQ.isHomogeneous
    hQ.le_idealOfVars_sq hs
  rw [htail, show 2 * s - 1 + 4 = 2 * s + 3 by omega] at hcast
  exact_mod_cast hcast

private abbrev CycleStep (t a b c d : ℕ) : Prop :=
  ∃ ga gb gc gd, ga ≤ a ∧ gb ≤ b ∧ gc ≤ c ∧ gd ≤ d ∧
    (1 ≤ (ga + gb + gc + gd) / 2 ∧
      1 ≤ ga + gb / 2 + gc + gd / 2 ∧ 1 ≤ ga / 2 + gb + gc / 2 + gd) ∧
    t ≤ (a - ga + (b - gb) + (c - gc) + (d - gd)) / 2 ∧
    t ≤ (a - ga) + (b - gb) / 2 + (c - gc) + (d - gd) / 2 ∧
    t ≤ (a - ga) / 2 + (b - gb) + (c - gc) / 2 + (d - gd)

private lemma cycle_step_even_b_pos {t a b c d : ℕ}
    (ha2 : ¬ 2 ≤ a) (hc2 : ¬ 2 ≤ c) (hb : b % 2 = 0) (hd : d % 2 = 0) (hb2 : 2 ≤ b)
    (hdeg : t + 1 ≤ (a + b + c + d) / 2)
    (h1 : t + 1 ≤ a + b / 2 + c + d / 2) (h2 : t + 1 ≤ a / 2 + b + c / 2 + d) :
    CycleStep t a b c d := by
  obtain ⟨b', rfl⟩ := Nat.dvd_of_mod_eq_zero hb; obtain ⟨d', rfl⟩ := Nat.dvd_of_mod_eq_zero hd
  have hbdiv : 2 * b' / 2 = b' := Nat.mul_div_right b' (by decide)
  have hddiv : 2 * d' / 2 = d' := Nat.mul_div_right d' (by decide)
  have had : a / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hcd : c / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [hbdiv, hddiv] at h1; rw [had, hcd] at h2
  have hdeg' : 2 * (t + 1) ≤ a + 2 * b' + c + 2 * d' := by clear h1 h2; omega
  have hb1d : (2 * b' - 1) / 2 = b' - 1 := by clear h1 h2 hdeg hdeg'; omega
  have hb2d : (2 * b' - 2) / 2 = b' - 1 := by clear h1 h2 hdeg hdeg'; omega
  by_cases ha1 : 1 ≤ a
  · have ha1d : (a - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 1, 0, 0, ha1, by omega, Nat.zero_le _, Nat.zero_le _, by decide,
      div2_sum4_peel hdeg ha1 (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl,
      by simp only [tsub_zero, hb1d, hddiv]; clear h2 hdeg ha1d hb2d; omega,
      by simp only [tsub_zero, ha1d, hcd]; clear h1 hdeg hdeg'; omega⟩
  by_cases hc1 : 1 ≤ c
  · have hc1d : (c - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨0, 1, 1, 0, Nat.zero_le _, by omega, hc1, Nat.zero_le _, by decide,
      div2_sum4_peel hdeg (Nat.zero_le _) (by omega) hc1 (Nat.zero_le _) rfl,
      by simp only [tsub_zero, hb1d, hddiv]; clear h2 hdeg hc1d hb2d; omega,
      by simp only [tsub_zero, had, hc1d]; clear h1 hdeg hdeg'; omega⟩
  exact ⟨0, 2, 0, 0, Nat.zero_le _, hb2, Nat.zero_le _, Nat.zero_le _, by decide,
    div2_sum4_peel hdeg (Nat.zero_le _) hb2 (Nat.zero_le _) (Nat.zero_le _) rfl,
    by simp only [tsub_zero, hb2d, hddiv]; clear h2 hdeg hb1d; omega,
    by simp only [tsub_zero, had, hcd]; clear h1 hdeg; omega⟩

private lemma cycle_step_even_bd {t a b c d : ℕ}
    (hb : b % 2 = 0) (hd : d % 2 = 0) (hdeg : t + 1 ≤ (a + b + c + d) / 2)
    (h1 : t + 1 ≤ a + b / 2 + c + d / 2) (h2 : t + 1 ≤ a / 2 + b + c / 2 + d) :
    CycleStep t a b c d := by
  have z := Nat.zero_le
  by_cases ha2 : 2 ≤ a
  · have hadiv := div2_sub2_add_one ha2
    have hdeg' : 2 * (t + 1) ≤ a + 2 * (b / 2) + c + 2 * (d / 2) := by clear h1 h2; omega
    exact ⟨2, 0, 0, 0, ha2, z _, z _, z _, by decide,
      div2_sum4_peel hdeg ha2 (z _) (z _) (z _) rfl,
      by simp only [tsub_zero]; clear h2 hdeg hadiv; omega, by simp only [tsub_zero]; linarith⟩
  by_cases hc2 : 2 ≤ c
  · have hcdiv := div2_sub2_add_one hc2
    have hdeg' : 2 * (t + 1) ≤ a + 2 * (b / 2) + c + 2 * (d / 2) := by clear h1 h2; omega
    exact ⟨0, 0, 2, 0, z _, z _, hc2, z _, by decide,
      div2_sum4_peel hdeg (z _) (z _) hc2 (z _) rfl,
      by simp only [tsub_zero]; clear h2 hdeg hcdiv; omega, by simp only [tsub_zero]; linarith⟩
  by_cases hb2 : 2 ≤ b
  · exact cycle_step_even_b_pos ha2 hc2 hb hd hb2 hdeg h1 h2
  have hbz : b = 0 := by clear hdeg h1 h2; omega
  have hd2 : 2 ≤ d := by clear hdeg h1; omega
  obtain ⟨ga, gd, gc, gb, l0, l3, l2, l1, g1, r0, r1, r2⟩ :=
    cycle_step_even_b_pos ha2 hc2 hd hb hd2
      (by rwa [show a + d + c + b = a + b + c + d by ac_rfl]) (by linarith) (by linarith)
  exact ⟨ga, gb, gc, gd, l0, l1, l2, l3, ⟨by omega, by omega, by omega⟩,
    by rwa [show a - ga + (b - gb) + (c - gc) + (d - gd) =
      a - ga + (d - gd) + (c - gc) + (b - gb) by ac_rfl], by linarith, by linarith⟩

/-! ### 2. Case 5: Star graph `I_{4, {X 0 * X 1, X 0 * X 2, X 0 * X 3}}` -/

section Case5Star

private lemma four_star_mul_X {k : Type*} [Field k] :
    ∀ p ∈ ({X 0 * X 1, X 0 * X 2, X 0 * X 3} : Set (MvPolynomial (Fin 4) k)),
      ∃ i j : Fin 4, p = X i * X j := by
  rintro _ (rfl | rfl | rfl); exacts [⟨0, 1, rfl⟩, ⟨0, 2, rfl⟩, ⟨0, 3, rfl⟩]

private lemma mem_monomialUpperSet_four_star_one_iff (k : Type*) [Field k] (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) ↔
      1 ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ 1 ≤ α 0 + α 1 / 2 + α 2 / 2 + α 3 / 2 := by
  have himg : ({X 0 * X 1, X 0 * X 2, X 0 * X 3} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (0, 2), (0, 3)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine mem_monomialUpperSet_four_pairs_iff_of (by rintro _ (rfl | rfl | rfl) <;> decide)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> exact ⟨by omega, by omega⟩)
    (by rintro _ (rfl | rfl | rfl) h1 h2 <;> dsimp only at h1 h2 <;> exact ⟨by omega, by omega⟩) ?_
  rintro ⟨hdeg, hinv⟩ h0 h1 h2 h3
  rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3] at hinv
  have ha1 : 1 ≤ α 0 := by clear hdeg; omega
  by_cases hb : 1 ≤ α 1; · exact ⟨(0, 1), by simp, ha1, hb⟩
  by_cases hc : 1 ≤ α 2; · exact ⟨(0, 2), by simp, ha1, hc⟩
  exact ⟨(0, 3), by simp, ha1, by dsimp only; clear hinv; omega⟩

/-- Exponent upper-set characterization for `I_{4, {X 0 * X 1, X 0 * X 2, X 0 * X 3}} ^ s`. -/
theorem mem_monomialUpperSet_four_star_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ s ≤ α 0 + α 1 / 2 + α 2 / 2 + α 3 / 2 := by
  refine mem_monomialUpperSet_pow_fin4_of_step
    (isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_star_mul_X (k := k)))
    (fun t a b c d ↦ t ≤ (a + b + c + d) / 2 ∧ t ≤ a + b / 2 + c / 2 + d / 2)
    (fun _ _ _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩) (mem_monomialUpperSet_four_star_one_iff k)
    (fun {s a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3} ⟨hd1, hi1⟩ ⟨hd2, hi2⟩ h0 h1 h2 h3 ↦ by
      have hd := (Nat.add_le_add hd1 hd2).trans
        (div2_add_le (by omega : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) ≤ c0 + c1 + c2 + c3))
      have ha1 := div2_add_le h1; have ha2 := div2_add_le h2; have ha3 := div2_add_le h3
      exact ⟨hd, by linarith⟩)
    (fun {t a b c d} ⟨hdeg, hinv⟩ ↦ ?_) s α
  have z := Nat.zero_le
  by_cases hb2 : 2 ≤ b
  · have := div2_sub2_add_one hb2; exact ⟨0, 2, 0, 0, z _, hb2, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) hb2 (z _) (z _) rfl, by simp only [tsub_zero]; linarith⟩⟩
  by_cases hc2 : 2 ≤ c
  · have := div2_sub2_add_one hc2; exact ⟨0, 0, 2, 0, z _, z _, hc2, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) hc2 (z _) rfl, by simp only [tsub_zero]; linarith⟩⟩
  by_cases hd2 : 2 ≤ d
  · have := div2_sub2_add_one hd2; exact ⟨0, 0, 0, 2, z _, z _, z _, hd2, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) (z _) hd2 rfl, by simp only [tsub_zero]; linarith⟩⟩
  have hbd : b / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hcd : c / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hdd : d / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [hbd, hcd, hdd] at hinv
  have ha1 : 1 ≤ a := by clear hdeg; omega
  by_cases hb1 : 1 ≤ b
  · have hbs : (b - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 1, 0, 0, ha1, hb1, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg ha1 hb1 (z _) (z _) rfl,
        by simp only [tsub_zero, hbs, hcd, hdd]; clear hdeg; omega⟩⟩
  by_cases hc1 : 1 ≤ c
  · have hcs : (c - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 0, 1, 0, ha1, z _, hc1, z _, by decide,
      ⟨div2_sum4_peel hdeg ha1 (z _) hc1 (z _) rfl,
        by simp only [tsub_zero, hbd, hcs, hdd]; clear hdeg; omega⟩⟩
  by_cases hd1 : 1 ≤ d
  · have hds : (d - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 0, 0, 1, ha1, z _, z _, hd1, by decide,
      ⟨div2_sum4_peel hdeg ha1 (z _) (z _) hd1 rfl,
        by simp only [tsub_zero, hbd, hcd, hds]; clear hdeg; omega⟩⟩
  have ha2 : 2 ≤ a := by clear hinv; omega
  exact ⟨2, 0, 0, 0, ha2, z _, z _, z _, by decide,
    ⟨div2_sum4_peel hdeg ha2 (z _) (z _) (z _) rfl,
      by simp only [tsub_zero, hbd, hcd, hdd]; clear hdeg; omega⟩⟩

/-- Exponents of degree `≥ 2 * s + 2` lie in `monomialUpperSet` of the Case 5 power. -/
theorem mem_monomialUpperSet_four_star_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 2 ≤ α.degree) :
    α ∈ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) := by
  rw [degree_fin_four] at hdeg; rw [mem_monomialUpperSet_four_star_pow_iff]
  exact ⟨by omega, by omega⟩

/-- Degree-`(2 * s + 1)` exponents outside the Case 5 upper set have `α 0 = 0` and odd tail. -/
theorem notMem_monomialUpperSet_four_star_pow_iff_of_degree_eq_add_one (k : Type*) [Field k]
    {s : ℕ} {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s + 1) :
    α ∉ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) ↔
      α 0 = 0 ∧ Odd (α 1) ∧ Odd (α 2) ∧ Odd (α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_star_pow_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff,
    show (α 0 + α 1 + α 2 + α 3) / 2 = s by omega, not_and, imp_iff_right le_rfl, not_le]
  exact ⟨fun _ ↦ ⟨by omega, by omega, by omega, by omega⟩, fun ⟨_, _, _, _⟩ ↦ by omega⟩

private lemma card_star_one_odd_odd_odd (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s)).filter
      fun α : Fin 4 →₀ ℕ ↦ α 0 = 1 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1).card =
      Nat.choose s 2 := by
  classical
  rcases s with _ | s'
  · simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  · rw [← card_filter_zero_odd_odd_odd_fin4 s']
    refine Finset.card_bij (fun α _ ↦ mkFin4 0 (α 1) (α 2) (α 3))
      (fun α hα ↦ ?_) (fun α₁ hα₁ α₂ hα₂ heq ↦ ?_) (fun β hβ ↦ ?_)
    · rcases Finset.mem_filter.mp hα with ⟨hanti, _, h1, h2, h3⟩
      have := mem_finsuppAntidiag_fin_four.mp hanti
      rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
      simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
      exact ⟨by omega, trivial, h1, h2, h3⟩
    · have h0₁ := (Finset.mem_filter.mp hα₁).2.1; have h0₂ := (Finset.mem_filter.mp hα₂).2.1
      have h1 : α₁ 1 = α₂ 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
      have h2 : α₁ 2 = α₂ 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
      have h3 : α₁ 3 = α₂ 3 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) heq
      ext i; fin_cases i <;> simp [h0₁, h0₂, h1, h2, h3]
    · rcases Finset.mem_filter.mp hβ with ⟨hanti, h0, h1, h2, h3⟩
      have := mem_finsuppAntidiag_fin_four.mp hanti
      refine ⟨mkFin4 1 (β 1) (β 2) (β 3), ?_, by ext i; fin_cases i <;> simp [h0]⟩
      rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
      simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
      exact ⟨by omega, trivial, h1, h2, h3⟩

/-- Degree-`(2 * s)` Hilbert function of the Case 5 power equals `s * (2 * s + 1)`. -/
theorem quotientHilbertFun_four_star_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) (2 * s) =
      s * (2 * s + 1) := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff
      ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_star_mul_X (k := k))).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  let A : Finset (Fin 4 →₀ ℕ) := (Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s)
  let S₀ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 0
  let S₁ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 % 2 = 1 ∧ α 3 % 2 = 1 ∧ α 2 % 2 = 0
  let S₂ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1 ∧ α 1 % 2 = 0
  let S₃ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 0 = 1 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1
  have hpart : A.filter (fun α ↦ α ∉ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s)) =
      S₀ ∪ (S₁ ∪ (S₂ ∪ S₃)) := by
    ext α
    simp only [A, S₀, S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_star_pow_iff]
    by_cases hsum : α 0 + α 1 + α 2 + α 3 = 2 * s
    · simp only [hsum, true_and, show (2 * s) / 2 = s from Nat.mul_div_right s (by decide),
        not_and, imp_iff_right le_rfl, not_le]
      simpa only [and_left_comm, and_assoc] using add_three_half_lt_iff hsum
    · simp [hsum]
  have hd0 : Disjoint S₀ (S₁ ∪ (S₂ ∪ S₃)) := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S₀, S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hd1 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S₂, S₃, Finset.mem_filter] at h1 h2; omega
  have hS₁ : S₁.card = Nat.choose (s + 1) 2 :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 2 3) 0 1 3 2 (by decide)
      (fun a b c d ↦ a = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0)).trans
      (card_filter_zero_odd_odd_even_fin4 s)
  have hS₂ : S₂.card = Nat.choose (s + 1) 2 :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 1 3 * Equiv.swap 1 2) 0 2 3 1 (by decide)
      (fun a b c d ↦ a = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0)).trans
      (card_filter_zero_odd_odd_even_fin4 s)
  rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, card_filter_zero_odd_odd_even_fin4 s, hS₁, hS₂,
    card_star_one_odd_odd_odd s]
  have h2a : 2 * Nat.choose (s + 1) 2 = s * (s + 1) := by
    zify; exact two_mul_choose_add_one_two_high s
  have h2b : 2 * Nat.choose s 2 = s * (s - 1) := two_mul_choose_two_high s
  rcases s with _ | s'
  · simp
  · simp only [add_tsub_cancel_right] at h2b
    have hring : 3 * ((s' + 1) * (s' + 1 + 1)) + (s' + 1) * s' =
        2 * ((s' + 1) * (2 * (s' + 1) + 1)) := by ring
    omega

/-- Degree-`(2 * s + 1)` Hilbert function of the Case 5 power equals `Nat.choose (s + 1) 2`. -/
theorem quotientHilbertFun_four_star_two_mul_add_one (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) (2 * s + 1) =
      Nat.choose (s + 1) 2 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff
      ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_star_mul_X (k := k))).pow s)
      (2 * s + 1) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl),
    ← card_filter_zero_odd_odd_odd_fin4 s]
  refine congrArg Finset.card (Finset.filter_congr fun α hα ↦ ?_)
  have hsum := mem_finsuppAntidiag_fin_four.mp hα
  rw [mem_monomialUpperSet_four_star_pow_iff, hsum,
    show s ≤ (2 * s + 1) / 2 ↔ True from iff_true_intro (by omega), true_and, not_le]
  exact ⟨fun _ ↦ ⟨by omega, by omega, by omega, by omega⟩, fun ⟨_, _, _, _⟩ ↦ by omega⟩

/-- Vanishing of the Case 5 Hilbert function in degrees `i ≥ 2 * s + 2`. -/
theorem quotientHilbertFun_four_star_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 2 ≤ i) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_star_mul_X (k := k))).pow s)
    fun _ hdeg ↦ mem_monomialUpperSet_four_star_pow_of_degree_ge k (by omega)

/-- High-degree Hilbert series tail `H_s` of the Case 5 star ideal. -/
theorem hilbertSeriesTail_four_star (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) s =
      Polynomial.C ((s * (2 * s + 1) : ℕ) : ℤ) * Polynomial.X ^ (2 * s) +
        Polynomial.C (Nat.choose (s + 1) 2 : ℤ) * Polynomial.X ^ (2 * s + 1) :=
  hilbertSeriesTail_eq_C_mul_X_pow_two_mul_add
    (isQuad_four_of_mul_X (four_star_mul_X (k := k))).isHomogeneous
    (quotientHilbertFun_four_star_two_mul k s) (quotientHilbertFun_four_star_two_mul_add_one k s)
    (fun _ hi ↦ quotientHilbertFun_four_star_of_gt k s hi)

/-- For `1 ≤ s`, `finrank` of the Case 5 quotient power equals
`Nat.choose (2 * s + 3) 4 + s * (2 * s + 1) + Nat.choose (s + 1) 2`. -/
theorem finrank_quotient_four_star_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3} ^ s) =
      Nat.choose (2 * s + 3) 4 + s * (2 * s + 1) + Nat.choose (s + 1) 2 := by
  simpa only [add_assoc] using finrank_quotient_four_pow_of_tail
    (isQuad_four_of_mul_X (four_star_mul_X (k := k))) hs
    (by rw [hilbertSeriesTail_four_star k s]; simp [Nat.cast_add])

/-- Repaired Hilbert coefficients `(16, 12, 6, 1, 0)` of the Case 5 star ideal. -/
theorem idealHilbertCoeff_four_star (k : Type*) [Field k] :
    idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) 0 = 16 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) 1 = 12 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) 2 = 6 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) 3 = 1 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq
    (isQuad_four_of_mul_X (four_star_mul_X (k := k))).isHomogeneous 16 12 6 1 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_star_pow k hs, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  have h2 := two_mul_choose_add_one_two_high s; linarith

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of the Case 5 star ideal are nonnegative. -/
theorem idealHilbertCoeff_four_star_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_star k; interval_cases i <;> omega

/-- Over `ℚ`, `e_3` of the Case 5 star ideal is not `0` (it equals `1`). -/
theorem idealHilbertCoeff_four_star_three_ne_zero :
    idealHilbertCoeff ℚ 4
      (squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3}) 3 ≠ 0 := by
  rw [(idealHilbertCoeff_four_star ℚ).2.2.2.1]; decide

end Case5Star

/-! ### 3. Case 6: Path graph `I_{4, {X 0 * X 1, X 1 * X 2, X 2 * X 3}}` -/

section Case6Path

private lemma four_path_mul_X {k : Type*} [Field k] :
    ∀ p ∈ ({X 0 * X 1, X 1 * X 2, X 2 * X 3} : Set (MvPolynomial (Fin 4) k)),
      ∃ i j : Fin 4, p = X i * X j := by
  rintro _ (rfl | rfl | rfl); exacts [⟨0, 1, rfl⟩, ⟨1, 2, rfl⟩, ⟨2, 3, rfl⟩]

private lemma mem_monomialUpperSet_four_path_one_iff (k : Type*) [Field k] (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) ↔
      1 ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ 1 ≤ (α 0 + α 1) / 2 + α 2 + α 3 / 2 ∧
        1 ≤ α 0 / 2 + α 1 + (α 2 + α 3) / 2 := by
  have himg : ({X 0 * X 1, X 1 * X 2, X 2 * X 3} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (1, 2), (2, 3)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine mem_monomialUpperSet_four_pairs_iff_of (by rintro _ (rfl | rfl | rfl) <;> decide)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> exact ⟨by omega, by omega, by omega⟩)
    (by rintro _ (rfl | rfl | rfl) h1 h2 <;> dsimp only at h1 h2 <;>
      exact ⟨by omega, by omega, by omega⟩) ?_
  rintro ⟨_, hinv1, hinv2⟩ h0 h1 h2 h3
  rw [Nat.div_eq_of_lt h3] at hinv1; rw [Nat.div_eq_of_lt h0] at hinv2
  by_cases h12 : 1 ≤ α 1 ∧ 1 ≤ α 2; · exact ⟨(1, 2), by simp, h12⟩
  by_cases hb : α 1 = 0
  · have h01z : (α 0 + α 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h01z] at hinv1
    exact ⟨(2, 3), by simp, by dsimp only; clear hinv2; omega, by dsimp only; clear hinv1; omega⟩
  have h2z : α 2 = 0 := by omega
  have h23z : (α 2 + α 3) / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [h23z] at hinv2
  exact ⟨(0, 1), by simp, by dsimp only; clear hinv2; omega, by dsimp only; omega⟩

/-- Exponent upper-set characterization for `I_{4, {X 0 * X 1, X 1 * X 2, X 2 * X 3}} ^ s`. -/
theorem mem_monomialUpperSet_four_path_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ s ≤ (α 0 + α 1) / 2 + α 2 + α 3 / 2 ∧
        s ≤ α 0 / 2 + α 1 + (α 2 + α 3) / 2 := by
  refine mem_monomialUpperSet_pow_fin4_of_step
    (isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_path_mul_X (k := k)))
    (fun t a b c d ↦ t ≤ (a + b + c + d) / 2 ∧ t ≤ (a + b) / 2 + c + d / 2 ∧
      t ≤ a / 2 + b + (c + d) / 2)
    (fun _ _ _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
    (mem_monomialUpperSet_four_path_one_iff k)
    (fun {s a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3} ⟨hd1, h11, h12⟩ ⟨hd2, h21, h22⟩ h0 h1 h2 h3 ↦ by
      have hd := (Nat.add_le_add hd1 hd2).trans
        (div2_add_le (by omega : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) ≤ c0 + c1 + c2 + c3))
      have ha01 := div2_add_le (by omega : (a0 + a1) + (b0 + b1) ≤ c0 + c1)
      have ha3 := div2_add_le h3; have ha0 := div2_add_le h0
      have ha23 := div2_add_le (by omega : (a2 + a3) + (b2 + b3) ≤ c2 + c3)
      exact ⟨hd, by linarith, by linarith⟩)
    (fun {t a b c d} ⟨hdeg, hinv1, hinv2⟩ ↦ ?_) s α
  have z := Nat.zero_le
  by_cases ha2 : 2 ≤ a
  · have := div2_sub2_add (y := b) ha2; have := div2_sub2_add_one ha2
    exact ⟨2, 0, 0, 0, ha2, z _, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg ha2 (z _) (z _) (z _) rfl,
        by simp only [tsub_zero]; linarith, by simp only [tsub_zero]; linarith⟩⟩
  by_cases hd2 : 2 ≤ d
  · have := div2_add_sub2 (x := c) hd2; have := div2_sub2_add_one hd2
    exact ⟨0, 0, 0, 2, z _, z _, z _, hd2, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) (z _) hd2 rfl,
        by simp only [tsub_zero]; linarith, by simp only [tsub_zero]; linarith⟩⟩
  have h0d : a / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have h3d : d / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [h3d] at hinv1; rw [h0d] at hinv2
  by_cases ha1 : 1 ≤ a
  · by_cases hb1 : 1 ≤ b
    · have h0s : (a - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      have := div2_sub1_sub1 ha1 hb1
      exact ⟨1, 1, 0, 0, ha1, hb1, z _, z _, by decide,
        ⟨div2_sum4_peel hdeg ha1 hb1 (z _) (z _) rfl,
          by simp only [tsub_zero, h3d]; linarith,
          by simp only [tsub_zero, h0s]; clear hdeg hinv1; omega⟩⟩
    have h01z : (a + b) / 2 = 0 := Nat.div_eq_of_lt (by omega); rw [h01z] at hinv1
    by_cases hd1 : 1 ≤ d
    · have hc1 : 1 ≤ c := by clear hdeg hinv2; omega
      have h3s : (d - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      have := div2_sub1_sub1 hc1 hd1
      exact ⟨0, 0, 1, 1, z _, z _, hc1, hd1, by decide,
        ⟨div2_sum4_peel hdeg (z _) (z _) hc1 hd1 rfl,
          by simp only [tsub_zero, h01z, h3s]; clear hdeg hinv2; omega,
          by simp only [tsub_zero, h0d]; linarith⟩⟩
    have hc2 : 2 ≤ c := by clear hdeg hinv1; omega
    have := div2_sub2_add (y := d) hc2
    exact ⟨0, 0, 2, 0, z _, z _, hc2, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) hc2 (z _) rfl,
        by simp only [tsub_zero, h01z, h3d]; clear hdeg hinv2; omega,
        by simp only [tsub_zero, h0d]; linarith⟩⟩
  obtain rfl : a = 0 := by omega
  by_cases hd1 : 1 ≤ d
  · by_cases hc1 : 1 ≤ c
    · have h3s : (d - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      have := div2_sub1_sub1 hc1 hd1
      exact ⟨0, 0, 1, 1, z _, z _, hc1, hd1, by decide,
        ⟨div2_sum4_peel hdeg (z _) (z _) hc1 hd1 rfl,
          by simp only [tsub_zero, h3s]; clear hdeg hinv2; omega,
          by simp only [tsub_zero, h0d]; linarith⟩⟩
    have h23z : (c + d) / 2 = 0 := Nat.div_eq_of_lt (by omega); rw [h23z] at hinv2
    have hb2 : 2 ≤ b := by clear hdeg hinv2; omega
    have := div2_add_sub2 (x := 0) hb2
    exact ⟨0, 2, 0, 0, z _, hb2, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) hb2 (z _) (z _) rfl,
        by simp only [tsub_zero, h3d]; linarith,
        by simp only [tsub_zero, h0d, h23z]; clear hdeg hinv1; omega⟩⟩
  obtain rfl : d = 0 := by omega
  simp only [zero_add, add_zero] at hinv1 hinv2
  by_cases hb2 : 2 ≤ b
  · have := div2_sub2_add_one hb2; exact ⟨0, 2, 0, 0, z _, hb2, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) hb2 (z _) (z _) rfl,
        by simp only [tsub_zero, h3d, zero_add]; linarith,
        by simp only [tsub_zero, h0d, zero_add, add_zero]; clear hinv1 hinv2; omega⟩⟩
  by_cases hc2 : 2 ≤ c
  · have := div2_sub2_add_one hc2; exact ⟨0, 0, 2, 0, z _, z _, hc2, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) hc2 (z _) rfl,
        by simp only [tsub_zero, h3d, zero_add]; clear hinv1 hinv2; omega,
        by simp only [tsub_zero, h0d, zero_add, add_zero]; linarith⟩⟩
  have hbd : b / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have hcd : c / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [hbd] at hinv1; rw [hcd] at hinv2
  have hb1 : 1 ≤ b := by clear hdeg hinv1; omega
  have hc1 : 1 ≤ c := by clear hdeg hinv2; omega
  obtain rfl : t = 0 := by clear hdeg hinv2; omega
  exact ⟨0, 1, 1, 0, z _, hb1, hc1, z _, by decide, z _, z _, z _⟩

/-- Exponents of degree `≥ 2 * s + 1` lie in `monomialUpperSet` of the Case 6 power. -/
theorem mem_monomialUpperSet_four_path_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s) := by
  rw [degree_fin_four] at hdeg; rw [mem_monomialUpperSet_four_path_pow_iff]
  exact ⟨by omega, by omega, by omega⟩

/-- Characterization of degree-`(2 * s)` exponents outside the Case 6 upper set. -/
theorem notMem_monomialUpperSet_four_path_pow_iff_of_degree_eq (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s) ↔
      (α 2 = 0 ∧ Odd (α 0 + α 1) ∧ Odd (α 3)) ∨
        (α 1 = 0 ∧ Odd (α 0) ∧ Odd (α 2 + α 3)) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_path_pow_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff,
    show (α 0 + α 1 + α 2 + α 3) / 2 = s by omega, not_and, imp_iff_right le_rfl, not_and_or,
    not_le, not_le, half_add_mid_add_half_lt_iff (by omega : α 0 + α 1 + α 2 + α 3 = 2 * s),
    half_add_mid_add_half_lt_iff (by omega : α 0 + α 1 + (α 2 + α 3) = 2 * s)]

/-- Degree-`(2 * s)` Hilbert function of the Case 6 power equals `s * (2 * s + 1)`. -/
theorem quotientHilbertFun_four_path_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s) (2 * s) =
      s * (2 * s + 1) := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff
      ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_path_mul_X (k := k))).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  let A : Finset (Fin 4 →₀ ℕ) := (Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s)
  let S₀ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 1 = 0 ∧ α 2 = 0 ∧ α 0 % 2 = 1 ∧ α 3 % 2 = 1
  let S₁ := A.filter fun α : Fin 4 →₀ ℕ ↦
    α 2 = 0 ∧ 2 - 1 ≤ α 1 ∧ (α 0 + α 1) % 2 = 1 ∧ α 3 % 2 = 1
  let S₂ := A.filter fun α : Fin 4 →₀ ℕ ↦
    α 1 = 0 ∧ 2 - 1 ≤ α 2 ∧ (α 3 + α 2) % 2 = 1 ∧ α 0 % 2 = 1
  have hpart : A.filter (fun α ↦ α ∉ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s)) =
      S₀ ∪ (S₁ ∪ S₂) := by
    ext α
    simp only [A, S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_path_pow_iff]
    by_cases hsum : α 0 + α 1 + α 2 + α 3 = 2 * s
    · have h12 : (α 0 + α 1) + α 2 + α 3 = 2 * s := hsum
      have h23 : α 0 + α 1 + (α 2 + α 3) = 2 * s := by omega
      have hle : (s ≤ (2 * s) / 2) ↔ True :=
        iff_true_intro (by rw [Nat.mul_div_right s (by decide)])
      simp only [hsum, hle, true_and, not_and_or, not_le,
        half_add_mid_add_half_lt_iff h12, half_add_mid_add_half_lt_iff h23]
      rcases Nat.eq_zero_or_pos (α 1) with h1 | h1 <;>
        rcases Nat.eq_zero_or_pos (α 2) with h2 | h2
      · simp [h1, h2]
      · have h2' : α 2 ≠ 0 := Nat.ne_of_gt h2; simp [h1, h2']; omega
      · have h1' : α 1 ≠ 0 := Nat.ne_of_gt h1; simp [h1', h2]; omega
      · have h1' : α 1 ≠ 0 := Nat.ne_of_gt h1; have h2' : α 2 ≠ 0 := Nat.ne_of_gt h2
        simp [h1', h2']
    · simp [hsum]
  have hd0 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hd1 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hS₀ : S₀.card = s :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 0 2 * Equiv.swap 0 1) 1 2 0 3 (by decide)
      (fun a b c d ↦ a = 0 ∧ b = 0 ∧ c % 2 = 1 ∧ d % 2 = 1)).trans (card_zero_zero_odd_odd_fin4 s)
  have hS₁ : S₁.card = s ^ 2 :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 0 1 * Equiv.swap 0 2) 2 0 1 3 (by decide)
      (fun a b c d ↦ a = 0 ∧ 2 - 1 ≤ c ∧ (b + c) % 2 = 1 ∧ d % 2 = 1)).trans
      ((card_sigma_odd_fin4 s 1 (Or.inl rfl)).trans (sum_range_two_mul_add_one_high s))
  have hS₂ : S₂.card = s ^ 2 :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 0 3 * Equiv.swap 0 1) 1 3 2 0 (by decide)
      (fun a b c d ↦ a = 0 ∧ 2 - 1 ≤ c ∧ (b + c) % 2 = 1 ∧ d % 2 = 1)).trans
      ((card_sigma_odd_fin4 s 1 (Or.inl rfl)).trans (sum_range_two_mul_add_one_high s))
  rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1, hS₀, hS₁, hS₂]
  ring

/-- Vanishing of the Case 6 Hilbert function in degrees `i ≥ 2 * s + 1`. -/
theorem quotientHilbertFun_four_path_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_path_mul_X (k := k))).pow s)
    fun _ hdeg ↦ mem_monomialUpperSet_four_path_pow_of_degree_ge k (by omega)

/-- High-degree Hilbert series tail `H_s` of the Case 6 path ideal. -/
theorem hilbertSeriesTail_four_path (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) s =
      Polynomial.C ((s * (2 * s + 1) : ℕ) : ℤ) * Polynomial.X ^ (2 * s) :=
  hilbertSeriesTail_eq_C_mul_X_pow_two_mul
    (isQuad_four_of_mul_X (four_path_mul_X (k := k))).isHomogeneous
    (quotientHilbertFun_four_path_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_four_path_of_gt k s hi)

/-- For `1 ≤ s`, `finrank` of the Case 6 quotient power equals
`Nat.choose (2 * s + 3) 4 + s * (2 * s + 1)`. -/
theorem finrank_quotient_four_path_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3} ^ s) =
      Nat.choose (2 * s + 3) 4 + s * (2 * s + 1) :=
  finrank_quotient_four_pow_of_tail (isQuad_four_of_mul_X (four_path_mul_X (k := k))) hs
    (by rw [hilbertSeriesTail_four_path k s]; simp)

/-- Repaired Hilbert coefficients `(16, 12, 5, 1, 0)` of the Case 6 path ideal. -/
theorem idealHilbertCoeff_four_path (k : Type*) [Field k] :
    idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) 0 = 16 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) 1 = 12 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) 2 = 5 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) 3 = 1 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq
    (isQuad_four_of_mul_X (four_path_mul_X (k := k))).isHomogeneous 16 12 5 1 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_path_pow k hs, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, show 2 * s + 3 = 2 * s - 1 + 4 by omega,
    choose_two_mul_sub_one_add_four hs]
  have h2 := two_mul_choose_add_one_two_high s; linarith

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of the Case 6 path ideal are nonnegative. -/
theorem idealHilbertCoeff_four_path_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_path k; interval_cases i <;> omega

/-- Over `ℚ`, `e_3` of the Case 6 path ideal is not `0` (it equals `1`). -/
theorem idealHilbertCoeff_four_path_three_ne_zero :
    idealHilbertCoeff ℚ 4
      (squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3}) 3 ≠ 0 := by
  rw [(idealHilbertCoeff_four_path ℚ).2.2.2.1]; decide

end Case6Path

/-! ### 4. Case 7: Four-cycle `I_{4, {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}}` -/

section Case7Cycle

private lemma four_cycle_mul_X {k : Type*} [Field k] :
    ∀ p ∈ ({X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} : Set (MvPolynomial (Fin 4) k)),
      ∃ i j : Fin 4, p = X i * X j := by
  rintro _ (rfl | rfl | rfl | rfl); exacts [⟨0, 1, rfl⟩, ⟨1, 2, rfl⟩, ⟨2, 3, rfl⟩, ⟨3, 0, rfl⟩]

private lemma mem_monomialUpperSet_four_cycle_one_iff (k : Type*) [Field k] (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) ↔
      1 ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ 1 ≤ α 0 + α 1 / 2 + α 2 + α 3 / 2 ∧
        1 ≤ α 0 / 2 + α 1 + α 2 / 2 + α 3 := by
  have himg : ({X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (1, 2), (2, 3), (3, 0)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine mem_monomialUpperSet_four_pairs_iff_of (by rintro _ (rfl | rfl | rfl | rfl) <;> decide)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> exact ⟨by omega, by omega, by omega⟩)
    (by rintro _ (rfl | rfl | rfl | rfl) h1 h2 <;> dsimp only at h1 h2 <;>
      exact ⟨by omega, by omega, by omega⟩) ?_
  rintro ⟨_, hinv1, hinv2⟩ h0 h1 h2 h3
  rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h3] at hinv1
  rw [Nat.div_eq_of_lt h0, Nat.div_eq_of_lt h2] at hinv2
  by_cases ha : 1 ≤ α 0
  · by_cases hb : 1 ≤ α 1; · exact ⟨(0, 1), by simp, ha, hb⟩
    exact ⟨(3, 0), by simp, by dsimp only; clear hinv1; omega, ha⟩
  by_cases hb : 1 ≤ α 1
  · exact ⟨(1, 2), by simp, hb, by dsimp only; clear hinv2; omega⟩
  exact ⟨(2, 3), by simp, by dsimp only; clear hinv2; omega, by dsimp only; clear hinv1; omega⟩

/-- Exponent upper-set characterization for powers of the Case 7 four-cycle ideal. -/
theorem mem_monomialUpperSet_four_cycle_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ s ≤ α 0 + α 1 / 2 + α 2 + α 3 / 2 ∧
        s ≤ α 0 / 2 + α 1 + α 2 / 2 + α 3 := by
  refine mem_monomialUpperSet_pow_fin4_of_step
    (isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_cycle_mul_X (k := k)))
    (fun t a b c d ↦ t ≤ (a + b + c + d) / 2 ∧ t ≤ a + b / 2 + c + d / 2 ∧
      t ≤ a / 2 + b + c / 2 + d)
    (fun _ _ _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
    (mem_monomialUpperSet_four_cycle_one_iff k)
    (fun {s a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3} ⟨hd1, h11, h12⟩ ⟨hd2, h21, h22⟩ h0 h1 h2 h3 ↦ by
      have hd := (Nat.add_le_add hd1 hd2).trans
        (div2_add_le (by omega : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) ≤ c0 + c1 + c2 + c3))
      have ha0 := div2_add_le h0; have ha1 := div2_add_le h1
      have ha2 := div2_add_le h2; have ha3 := div2_add_le h3
      exact ⟨hd, by linarith, by linarith⟩)
    (fun {t a b c d} ⟨hdeg, hinv1, hinv2⟩ ↦ ?_) s α
  have z := Nat.zero_le
  by_cases ha : a % 2 = 1
  · have ha1 : 1 ≤ a := (by omega); have ha_s : (a - 1) + 1 = a := (by omega)
    have had := div2_sub1_of_odd ha
    by_cases hb : b % 2 = 1
    · have hb1 : 1 ≤ b := (by omega); have hb_s : (b - 1) + 1 = b := (by omega)
      have hbd := div2_sub1_of_odd hb
      exact ⟨1, 1, 0, 0, ha1, hb1, z _, z _, by decide,
        ⟨div2_sum4_peel hdeg ha1 hb1 (z _) (z _) rfl,
          by simp only [tsub_zero, hbd]; linarith, by simp only [tsub_zero, had]; linarith⟩⟩
    by_cases hd : d % 2 = 1
    · have hd1 : 1 ≤ d := (by omega); have hd_s : (d - 1) + 1 = d := (by omega)
      have hdd := div2_sub1_of_odd hd
      exact ⟨1, 0, 0, 1, ha1, z _, z _, hd1, by decide,
        ⟨div2_sum4_peel hdeg ha1 (z _) (z _) hd1 rfl,
          by simp only [tsub_zero, hdd]; linarith, by simp only [tsub_zero, had]; linarith⟩⟩
    exact cycle_step_even_bd (by omega) (by omega) hdeg hinv1 hinv2
  by_cases hc : c % 2 = 1
  · have hc1 : 1 ≤ c := (by omega); have hc_s : (c - 1) + 1 = c := (by omega)
    have hcd := div2_sub1_of_odd hc
    by_cases hb : b % 2 = 1
    · have hb1 : 1 ≤ b := (by omega); have hb_s : (b - 1) + 1 = b := (by omega)
      have hbd := div2_sub1_of_odd hb
      exact ⟨0, 1, 1, 0, z _, hb1, hc1, z _, by decide,
        ⟨div2_sum4_peel hdeg (z _) hb1 hc1 (z _) rfl,
          by simp only [tsub_zero, hbd]; linarith, by simp only [tsub_zero, hcd]; linarith⟩⟩
    by_cases hd : d % 2 = 1
    · have hd1 : 1 ≤ d := (by omega); have hd_s : (d - 1) + 1 = d := (by omega)
      have hdd := div2_sub1_of_odd hd
      exact ⟨0, 0, 1, 1, z _, z _, hc1, hd1, by decide,
        ⟨div2_sum4_peel hdeg (z _) (z _) hc1 hd1 rfl,
          by simp only [tsub_zero, hdd]; linarith, by simp only [tsub_zero, hcd]; linarith⟩⟩
    exact cycle_step_even_bd (by omega) (by omega) hdeg hinv1 hinv2
  obtain ⟨gb, gc, gd, ga, l1, l2, l3, l0, ⟨g0, g2, g1⟩, r0, r2, r1⟩ :=
    cycle_step_even_bd (t := t) (a := b) (b := c) (c := d) (d := a) (by omega) (by omega)
      (by rwa [show b + c + d + a = a + b + c + d by ac_rfl]) (by linarith) (by linarith)
  exact ⟨ga, gb, gc, gd, l0, l1, l2, l3,
    ⟨by rwa [show ga + gb + gc + gd = gb + gc + gd + ga by ac_rfl], by linarith, by linarith⟩,
    ⟨by rwa [show a - ga + (b - gb) + (c - gc) + (d - gd) =
        b - gb + (c - gc) + (d - gd) + (a - ga) by ac_rfl], by linarith, by linarith⟩⟩

/-- Exponents of degree `≥ 2 * s + 1` lie in `monomialUpperSet` of the Case 7 power. -/
theorem mem_monomialUpperSet_four_cycle_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s) := by
  rw [degree_fin_four] at hdeg; rw [mem_monomialUpperSet_four_cycle_pow_iff]
  exact ⟨by omega, by omega, by omega⟩

/-- Characterization of degree-`(2 * s)` exponents outside the Case 7 upper set. -/
theorem notMem_monomialUpperSet_four_cycle_pow_iff_of_degree_eq (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s) ↔
      (α 0 = 0 ∧ α 2 = 0 ∧ Odd (α 1) ∧ Odd (α 3)) ∨
        (α 1 = 0 ∧ α 3 = 0 ∧ Odd (α 0) ∧ Odd (α 2)) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_cycle_pow_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff,
    show (α 0 + α 1 + α 2 + α 3) / 2 = s by omega, not_and, imp_iff_right le_rfl, not_and_or,
    not_le, not_le,
    show α 0 + α 1 / 2 + α 2 + α 3 / 2 = α 0 + α 2 + α 1 / 2 + α 3 / 2 by ring,
    show α 0 / 2 + α 1 + α 2 / 2 + α 3 = α 1 + α 3 + α 0 / 2 + α 2 / 2 by ring,
    sum_two_add_two_half_lt_iff (by omega), sum_two_add_two_half_lt_iff (by omega)]

/-- Degree-`(2 * s)` Hilbert function of the Case 7 power equals `2 * s`. -/
theorem quotientHilbertFun_four_cycle_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s)
      (2 * s) = 2 * s := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff
      ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_cycle_mul_X (k := k))).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  let A : Finset (Fin 4 →₀ ℕ) := (Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s)
  let S₁ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 2 = 0 ∧ α 1 % 2 = 1 ∧ α 3 % 2 = 1
  let S₂ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 1 = 0 ∧ α 3 = 0 ∧ α 0 % 2 = 1 ∧ α 2 % 2 = 1
  have hpart : A.filter (fun α ↦ α ∉ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s)) =
      S₁ ∪ S₂ := by
    ext α
    simp only [A, S₁, S₂, Finset.mem_union, Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_cycle_pow_iff]
    by_cases hsum : α 0 + α 1 + α 2 + α 3 = 2 * s
    · have hle : (s ≤ (2 * s) / 2) ↔ True :=
        iff_true_intro (by rw [Nat.mul_div_right s (by decide)])
      have h02 : α 0 + α 2 + α 1 + α 3 = 2 * s := by omega
      have h13 : α 1 + α 3 + α 0 + α 2 = 2 * s := by omega
      simp only [hsum, hle, true_and, not_and_or, not_le,
        show α 0 + α 1 / 2 + α 2 + α 3 / 2 = α 0 + α 2 + α 1 / 2 + α 3 / 2 by ring,
        show α 0 / 2 + α 1 + α 2 / 2 + α 3 = α 1 + α 3 + α 0 / 2 + α 2 / 2 by ring,
        sum_two_add_two_half_lt_iff h02, sum_two_add_two_half_lt_iff h13]
    · simp [hsum]
  have hd : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hS₁ : S₁.card = s :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 1 2) 0 2 1 3 (by decide)
      (fun a b c d ↦ a = 0 ∧ b = 0 ∧ c % 2 = 1 ∧ d % 2 = 1)).trans (card_zero_zero_odd_odd_fin4 s)
  have hS₂ : S₂.card = s :=
    (card_perm_eq_fin4 (2 * s) (Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3) 1 3 0 2
      (by decide) (fun a b c d ↦ a = 0 ∧ b = 0 ∧ c % 2 = 1 ∧ d % 2 = 1)).trans
      (card_zero_zero_odd_odd_fin4 s)
  rw [hpart, Finset.card_union_of_disjoint hd, hS₁, hS₂]; omega

/-- Vanishing of the Case 7 Hilbert function in degrees `i ≥ 2 * s + 1`. -/
theorem quotientHilbertFun_four_cycle_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_cycle_mul_X (k := k))).pow s)
    fun _ hdeg ↦ mem_monomialUpperSet_four_cycle_pow_of_degree_ge k (by omega)

/-- High-degree Hilbert series tail `H_s` of the Case 7 four-cycle ideal. -/
theorem hilbertSeriesTail_four_cycle (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) s =
      Polynomial.C (2 * (s : ℤ)) * Polynomial.X ^ (2 * s) := by
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul
    (isQuad_four_of_mul_X (four_cycle_mul_X (k := k))).isHomogeneous
    (quotientHilbertFun_four_cycle_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_four_cycle_of_gt k s hi)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using htail

/-- For `1 ≤ s`, `finrank` of the Case 7 quotient power equals `Nat.choose (2 * s + 3) 4 + 2 * s`.
-/
theorem finrank_quotient_four_cycle_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0} ^ s) =
      Nat.choose (2 * s + 3) 4 + 2 * s :=
  finrank_quotient_four_pow_of_tail (isQuad_four_of_mul_X (four_cycle_mul_X (k := k))) hs
    (by rw [hilbertSeriesTail_four_cycle k s]; simp [Nat.cast_mul])

/-- Repaired Hilbert coefficients `(16, 12, 1, -2, 0)` of the Case 7 four-cycle ideal. -/
theorem idealHilbertCoeff_four_cycle (k : Type*) [Field k] :
    idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 0 = 16 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 1 = 12 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 2 = 1 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 3 = -2 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq
    (isQuad_four_of_mul_X (four_cycle_mul_X (k := k))).isHomogeneous 16 12 1 (-2) 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_cycle_pow k hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  ring

/-- Over every field `k`, `e_3 = -2 < 0` for the Case 7 four-cycle ideal. -/
theorem idealHilbertCoeff_four_cycle_three_lt_zero (k : Type*) [Field k] :
    idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 3 < 0 := by
  rw [(idealHilbertCoeff_four_cycle k).2.2.2.1]; decide

/-- Over `ℚ`, `e_3` of the Case 7 four-cycle ideal is not `2` (it equals `-2`). -/
theorem idealHilbertCoeff_four_cycle_three_ne_two :
    idealHilbertCoeff ℚ 4
      (squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 1 * X 2, X 2 * X 3, X 3 * X 0}) 3 ≠ 2 := by
  rw [(idealHilbertCoeff_four_cycle ℚ).2.2.2.1]; decide

end Case7Cycle

/-! ### 5. Case 8: Four edges `I_{4, {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}}` -/

section Case8FourEdges

private lemma four_four_edges_mul_X {k : Type*} [Field k] :
    ∀ p ∈ ({X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} : Set (MvPolynomial (Fin 4) k)),
      ∃ i j : Fin 4, p = X i * X j := by
  rintro _ (rfl | rfl | rfl | rfl); exacts [⟨0, 1, rfl⟩, ⟨0, 2, rfl⟩, ⟨0, 3, rfl⟩, ⟨1, 2, rfl⟩]

private lemma mem_monomialUpperSet_four_four_edges_one_iff (k : Type*) [Field k]
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) ↔
      1 ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ 1 ≤ α 0 + (α 1 + α 2) / 2 + α 3 / 2 := by
  have himg : ({X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (0, 2), (0, 3), (1, 2)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine mem_monomialUpperSet_four_pairs_iff_of (by rintro _ (rfl | rfl | rfl | rfl) <;> decide)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> exact ⟨by omega, by omega⟩)
    (by rintro _ (rfl | rfl | rfl | rfl) h1 h2 <;> dsimp only at h1 h2 <;>
      exact ⟨by omega, by omega⟩) ?_
  rintro ⟨hdeg, hinv⟩ h0 h1 h2 h3
  rw [Nat.div_eq_of_lt h3] at hinv
  by_cases ha : 1 ≤ α 0
  · by_cases hb : 1 ≤ α 1; · exact ⟨(0, 1), by simp, ha, hb⟩
    by_cases hc : 1 ≤ α 2; · exact ⟨(0, 2), by simp, ha, hc⟩
    exact ⟨(0, 3), by simp, ha, by dsimp only; clear hinv; omega⟩
  exact ⟨(1, 2), by simp, by dsimp only; clear hdeg; omega, by dsimp only; clear hdeg; omega⟩

/-- Exponent upper-set characterization for powers of the Case 8 four-edge ideal. -/
theorem mem_monomialUpperSet_four_four_edges_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ s ≤ α 0 + (α 1 + α 2) / 2 + α 3 / 2 := by
  refine mem_monomialUpperSet_pow_fin4_of_step
    (isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_four_edges_mul_X (k := k)))
    (fun t a b c d ↦ t ≤ (a + b + c + d) / 2 ∧ t ≤ a + (b + c) / 2 + d / 2)
    (fun _ _ _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (mem_monomialUpperSet_four_four_edges_one_iff k)
    (fun {s a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3} ⟨hd1, hi1⟩ ⟨hd2, hi2⟩ h0 h1 h2 h3 ↦ by
      have hd := (Nat.add_le_add hd1 hd2).trans
        (div2_add_le (by omega : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) ≤ c0 + c1 + c2 + c3))
      have ha12 := div2_add_le (by omega : (a1 + a2) + (b1 + b2) ≤ c1 + c2)
      have ha3 := div2_add_le h3; exact ⟨hd, by linarith⟩)
    (fun {t a b c d} ⟨hdeg, hinv⟩ ↦ ?_) s α
  have z := Nat.zero_le
  by_cases hd2 : 2 ≤ d
  · have := div2_sub2_add_one hd2; exact ⟨0, 0, 0, 2, z _, z _, z _, hd2, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) (z _) hd2 rfl, by simp only [tsub_zero]; linarith⟩⟩
  have h3d : d / 2 = 0 := Nat.div_eq_of_lt (by omega); rw [h3d] at hinv
  by_cases hb2 : 2 ≤ b
  · have := div2_sub2_add (y := c) hb2; exact ⟨0, 2, 0, 0, z _, hb2, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) hb2 (z _) (z _) rfl, by simp only [tsub_zero]; linarith⟩⟩
  by_cases hc2 : 2 ≤ c
  · have := div2_add_sub2 (x := b) hc2; exact ⟨0, 0, 2, 0, z _, z _, hc2, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) hc2 (z _) rfl, by simp only [tsub_zero]; linarith⟩⟩
  by_cases hbc : 1 ≤ b ∧ 1 ≤ c
  · have := div2_sub1_sub1 hbc.1 hbc.2; exact ⟨0, 1, 1, 0, z _, hbc.1, hbc.2, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) hbc.1 hbc.2 (z _) rfl, by simp only [tsub_zero]; linarith⟩⟩
  have h12z : (b + c) / 2 = 0 := Nat.div_eq_of_lt (by omega); rw [h12z] at hinv
  have ha1 : 1 ≤ a := by clear hdeg; omega
  by_cases hb1 : 1 ≤ b
  · have h12s : (b - 1 + c) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 1, 0, 0, ha1, hb1, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg ha1 hb1 (z _) (z _) rfl,
        by simp only [tsub_zero, h12s, h3d]; clear hdeg; omega⟩⟩
  by_cases hc1 : 1 ≤ c
  · have h12s : (b + (c - 1)) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 0, 1, 0, ha1, z _, hc1, z _, by decide,
      ⟨div2_sum4_peel hdeg ha1 (z _) hc1 (z _) rfl,
        by simp only [tsub_zero, h12s, h3d]; clear hdeg; omega⟩⟩
  by_cases hd1 : 1 ≤ d
  · have h3s : (d - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨1, 0, 0, 1, ha1, z _, z _, hd1, by decide,
      ⟨div2_sum4_peel hdeg ha1 (z _) (z _) hd1 rfl,
        by simp only [tsub_zero, h12z, h3s]; clear hdeg; omega⟩⟩
  have ha2 : 2 ≤ a := by clear hinv; omega
  exact ⟨2, 0, 0, 0, ha2, z _, z _, z _, by decide,
    ⟨div2_sum4_peel hdeg ha2 (z _) (z _) (z _) rfl,
      by simp only [tsub_zero, h12z, h3d]; clear hdeg; omega⟩⟩

/-- Exponents of degree `≥ 2 * s + 1` lie in `monomialUpperSet` of the Case 8 power. -/
theorem mem_monomialUpperSet_four_four_edges_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} ^ s) := by
  rw [degree_fin_four] at hdeg; rw [mem_monomialUpperSet_four_four_edges_pow_iff]
  exact ⟨by omega, by omega⟩

/-- Characterization of degree-`(2 * s)` exponents outside the Case 8 upper set. -/
theorem notMem_monomialUpperSet_four_four_edges_pow_iff_of_degree_eq (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} ^ s) ↔
      α 0 = 0 ∧ Odd (α 1 + α 2) ∧ Odd (α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_four_edges_pow_iff, Nat.odd_iff, Nat.odd_iff,
    show (α 0 + α 1 + α 2 + α 3) / 2 = s by omega, not_and, imp_iff_right le_rfl, not_le,
    show α 0 + (α 1 + α 2) / 2 + α 3 / 2 = (α 1 + α 2) / 2 + α 0 + α 3 / 2 by ring,
    half_add_mid_add_half_lt_iff (by omega)]

/-- Degree-`(2 * s)` Hilbert function of the Case 8 power equals `2 * Nat.choose (s + 1) 2`. -/
theorem quotientHilbertFun_four_four_edges_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} ^ s)
      (2 * s) = 2 * Nat.choose (s + 1) 2 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff
      ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X
        (four_four_edges_mul_X (k := k))).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl),
    ← sum_range_two_mul_add_two_high s, ← card_sigma_odd_fin4 s 2 (Or.inr rfl)]
  refine congrArg Finset.card (Finset.filter_congr fun α hα ↦ ?_)
  have hsum := mem_finsuppAntidiag_fin_four.mp hα
  have hle : (s ≤ (2 * s) / 2) ↔ True := iff_true_intro (by rw [Nat.mul_div_right s (by decide)])
  simp only [mem_monomialUpperSet_four_four_edges_pow_iff, hsum, hle, true_and, not_le,
    Nat.sub_self, Nat.zero_le,
    show α 0 + (α 1 + α 2) / 2 + α 3 / 2 = (α 1 + α 2) / 2 + α 0 + α 3 / 2 by ring,
    half_add_mid_add_half_lt_iff (by omega : α 1 + α 2 + α 0 + α 3 = 2 * s)]

/-- Vanishing of the Case 8 Hilbert function in degrees `i ≥ 2 * s + 1`. -/
theorem quotientHilbertFun_four_four_edges_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_four_edges_mul_X (k := k))).pow s)
    fun _ hdeg ↦ mem_monomialUpperSet_four_four_edges_pow_of_degree_ge k (by omega)

/-- High-degree Hilbert series tail `H_s` of the Case 8 four-edge ideal. -/
theorem hilbertSeriesTail_four_four_edges (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) s =
      Polynomial.C (2 * (Nat.choose (s + 1) 2 : ℤ)) * Polynomial.X ^ (2 * s) := by
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul
    (isQuad_four_of_mul_X (four_four_edges_mul_X (k := k))).isHomogeneous
    (quotientHilbertFun_four_four_edges_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_four_four_edges_of_gt k s hi)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using htail

/-- For `1 ≤ s`, `finrank` of the Case 8 quotient power equals
`Nat.choose (2 * s + 3) 4 + 2 * Nat.choose (s + 1) 2`. -/
theorem finrank_quotient_four_four_edges_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2} ^ s) =
      Nat.choose (2 * s + 3) 4 + 2 * Nat.choose (s + 1) 2 :=
  finrank_quotient_four_pow_of_tail (isQuad_four_of_mul_X (four_four_edges_mul_X (k := k))) hs
    (by rw [hilbertSeriesTail_four_four_edges k s]; simp)

/-- Exact Hilbert coefficients `(16, 12, 3, 0, 0)` of the Case 8 four-edge ideal. -/
theorem idealHilbertCoeff_four_four_edges (k : Type*) [Field k] :
    idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) 0 = 16 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) 1 = 12 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) 2 = 3 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) 3 = 0 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq
    (isQuad_four_of_mul_X (four_four_edges_mul_X (k := k))).isHomogeneous 16 12 3 0 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_four_edges_pow k hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  ring

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of the Case 8 four-edge ideal are nonnegative. -/
theorem idealHilbertCoeff_four_four_edges_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_four_edges k; interval_cases i <;> omega

end Case8FourEdges

/-! ### 6. Case 9: Five edges `I_{4, {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}}` -/

section Case9FiveEdges

private lemma four_five_edges_mul_X {k : Type*} [Field k] :
    ∀ p ∈ ({X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} :
        Set (MvPolynomial (Fin 4) k)), ∃ i j : Fin 4, p = X i * X j := by
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, 1, rfl⟩, ⟨0, 2, rfl⟩, ⟨0, 3, rfl⟩, ⟨1, 2, rfl⟩, ⟨1, 3, rfl⟩]

private lemma mem_monomialUpperSet_four_five_edges_one_iff (k : Type*) [Field k]
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) ↔
      1 ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ 1 ≤ α 0 + α 1 + α 2 / 2 + α 3 / 2 := by
  have himg : ({X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} :
      Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine mem_monomialUpperSet_four_pairs_iff_of
    (by rintro _ (rfl | rfl | rfl | rfl | rfl) <;> decide)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> exact ⟨by omega, by omega⟩)
    (by rintro _ (rfl | rfl | rfl | rfl | rfl) h1 h2 <;> dsimp only at h1 h2 <;>
      exact ⟨by omega, by omega⟩) ?_
  rintro ⟨hdeg, hinv⟩ h0 h1 h2 h3
  rw [Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3] at hinv
  by_cases ha : 1 ≤ α 0
  · by_cases hb : 1 ≤ α 1; · exact ⟨(0, 1), by simp, ha, hb⟩
    by_cases hc : 1 ≤ α 2; · exact ⟨(0, 2), by simp, ha, hc⟩
    exact ⟨(0, 3), by simp, ha, by dsimp only; clear hinv; omega⟩
  have hb : 1 ≤ α 1 := by clear hdeg; omega
  by_cases hc : 1 ≤ α 2; · exact ⟨(1, 2), by simp, hb, hc⟩
  exact ⟨(1, 3), by simp, hb, by dsimp only; clear hinv; omega⟩

/-- Exponent upper-set characterization for powers of the Case 9 five-edge ideal. -/
theorem mem_monomialUpperSet_four_five_edges_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2 + α 3) / 2 ∧ s ≤ α 0 + α 1 + α 2 / 2 + α 3 / 2 := by
  refine mem_monomialUpperSet_pow_fin4_of_step
    (isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X (four_five_edges_mul_X (k := k)))
    (fun t a b c d ↦ t ≤ (a + b + c + d) / 2 ∧ t ≤ a + b + c / 2 + d / 2)
    (fun _ _ _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (mem_monomialUpperSet_four_five_edges_one_iff k)
    (fun {s a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3} ⟨hd1, hi1⟩ ⟨hd2, hi2⟩ h0 h1 h2 h3 ↦ by
      have hd := (Nat.add_le_add hd1 hd2).trans
        (div2_add_le (by omega : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) ≤ c0 + c1 + c2 + c3))
      have ha2 := div2_add_le h2; have ha3 := div2_add_le h3; exact ⟨hd, by linarith⟩)
    (fun {t a b c d} ⟨hdeg, hinv⟩ ↦ ?_) s α
  have z := Nat.zero_le
  by_cases hc2 : 2 ≤ c
  · have := div2_sub2_add_one hc2; exact ⟨0, 0, 2, 0, z _, z _, hc2, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) hc2 (z _) rfl, by simp only [tsub_zero]; linarith⟩⟩
  by_cases hd2 : 2 ≤ d
  · have := div2_sub2_add_one hd2; exact ⟨0, 0, 0, 2, z _, z _, z _, hd2, by decide,
      ⟨div2_sum4_peel hdeg (z _) (z _) (z _) hd2 rfl, by simp only [tsub_zero]; linarith⟩⟩
  have h2d : c / 2 = 0 := Nat.div_eq_of_lt (by omega)
  have h3d : d / 2 = 0 := Nat.div_eq_of_lt (by omega); rw [h2d, h3d] at hinv
  by_cases ha1 : 1 ≤ a
  · by_cases hc1 : 1 ≤ c
    · have h2s : (c - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      exact ⟨1, 0, 1, 0, ha1, z _, hc1, z _, by decide,
        ⟨div2_sum4_peel hdeg ha1 (z _) hc1 (z _) rfl,
          by simp only [tsub_zero, h2s, h3d]; clear hdeg; omega⟩⟩
    by_cases hd1 : 1 ≤ d
    · have h3s : (d - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      exact ⟨1, 0, 0, 1, ha1, z _, z _, hd1, by decide,
        ⟨div2_sum4_peel hdeg ha1 (z _) (z _) hd1 rfl,
          by simp only [tsub_zero, h2d, h3s]; clear hdeg; omega⟩⟩
    by_cases hb1 : 1 ≤ b
    · exact ⟨1, 1, 0, 0, ha1, hb1, z _, z _, by decide,
        ⟨div2_sum4_peel hdeg ha1 hb1 (z _) (z _) rfl,
          by simp only [tsub_zero, h2d, h3d]; clear hdeg; omega⟩⟩
    have ha2 : 2 ≤ a := by clear hinv; omega
    exact ⟨2, 0, 0, 0, ha2, z _, z _, z _, by decide,
      ⟨div2_sum4_peel hdeg ha2 (z _) (z _) (z _) rfl,
        by simp only [tsub_zero, h2d, h3d]; clear hdeg; omega⟩⟩
  have hb1 : 1 ≤ b := by clear hdeg; omega
  by_cases hc1 : 1 ≤ c
  · have h2s : (c - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨0, 1, 1, 0, z _, hb1, hc1, z _, by decide,
      ⟨div2_sum4_peel hdeg (z _) hb1 hc1 (z _) rfl,
        by simp only [tsub_zero, h2s, h3d]; clear hdeg; omega⟩⟩
  by_cases hd1 : 1 ≤ d
  · have h3s : (d - 1) / 2 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨0, 1, 0, 1, z _, hb1, z _, hd1, by decide,
      ⟨div2_sum4_peel hdeg (z _) hb1 (z _) hd1 rfl,
        by simp only [tsub_zero, h2d, h3s]; clear hdeg; omega⟩⟩
  have hb2 : 2 ≤ b := by clear hinv; omega
  exact ⟨0, 2, 0, 0, z _, hb2, z _, z _, by decide,
    ⟨div2_sum4_peel hdeg (z _) hb2 (z _) (z _) rfl,
      by simp only [tsub_zero, h2d, h3d]; clear hdeg; omega⟩⟩

/-- Exponents of degree `≥ 2 * s + 1` lie in `monomialUpperSet` of the Case 9 power. -/
theorem mem_monomialUpperSet_four_five_edges_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} ^ s) := by
  rw [degree_fin_four] at hdeg; rw [mem_monomialUpperSet_four_five_edges_pow_iff]
  exact ⟨by omega, by omega⟩

/-- Characterization of degree-`(2 * s)` exponents outside the Case 9 upper set. -/
theorem notMem_monomialUpperSet_four_five_edges_pow_iff_of_degree_eq (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} ^ s) ↔
      α 0 = 0 ∧ α 1 = 0 ∧ Odd (α 2) ∧ Odd (α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_five_edges_pow_iff, Nat.odd_iff, Nat.odd_iff,
    show (α 0 + α 1 + α 2 + α 3) / 2 = s by omega, not_and, imp_iff_right le_rfl, not_le,
    sum_two_add_two_half_lt_iff (by omega)]

/-- Degree-`(2 * s)` Hilbert function of the Case 9 power equals `s`. -/
theorem quotientHilbertFun_four_five_edges_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} ^ s) (2 * s) = s := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff
      ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X
        (four_five_edges_mul_X (k := k))).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  conv_rhs => rw [← card_zero_zero_odd_odd_fin4 s]
  refine congrArg Finset.card (Finset.filter_congr fun α hα ↦ ?_)
  have hsum := mem_finsuppAntidiag_fin_four.mp hα
  have hle : (s ≤ (2 * s) / 2) ↔ True := iff_true_intro (by rw [Nat.mul_div_right s (by decide)])
  simp only [mem_monomialUpperSet_four_five_edges_pow_iff, hsum, hle, true_and, not_le,
    sum_two_add_two_half_lt_iff hsum]

/-- Vanishing of the Case 9 Hilbert function in degrees `i ≥ 2 * s + 1`. -/
theorem quotientHilbertFun_four_five_edges_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X
      (four_five_edges_mul_X (k := k))).pow s)
    fun _ hdeg ↦ mem_monomialUpperSet_four_five_edges_pow_of_degree_ge k (by omega)

/-- High-degree Hilbert series tail `H_s` of the Case 9 five-edge ideal. -/
theorem hilbertSeriesTail_four_five_edges (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4 (squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) s =
      Polynomial.C (s : ℤ) * Polynomial.X ^ (2 * s) :=
  hilbertSeriesTail_eq_C_mul_X_pow_two_mul
    (isQuad_four_of_mul_X (four_five_edges_mul_X (k := k))).isHomogeneous
    (quotientHilbertFun_four_five_edges_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_four_five_edges_of_gt k s hi)

/-- For `1 ≤ s`, `finrank` of the Case 9 quotient power equals `Nat.choose (2 * s + 3) 4 + s`. -/
theorem finrank_quotient_four_five_edges_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k (MvPolynomial (Fin 4) k ⧸ squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3} ^ s) =
      Nat.choose (2 * s + 3) 4 + s :=
  finrank_quotient_four_pow_of_tail (isQuad_four_of_mul_X (four_five_edges_mul_X (k := k))) hs
    (by rw [hilbertSeriesTail_four_five_edges k s]; simp)

/-- Repaired Hilbert coefficients `(16, 12, 1, -1, 0)` of the Case 9 five-edge ideal. -/
theorem idealHilbertCoeff_four_five_edges (k : Type*) [Field k] :
    idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 0 = 16 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 1 = 12 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 2 = 1 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 3 = -1 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4
        {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq
    (isQuad_four_of_mul_X (four_five_edges_mul_X (k := k))).isHomogeneous 16 12 1 (-1) 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_five_edges_pow k hs, Nat.cast_add,
    show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  ring

/-- Over every field `k`, `e_3 = -1 < 0` for the Case 9 five-edge ideal. -/
theorem idealHilbertCoeff_four_five_edges_three_lt_zero (k : Type*) [Field k] :
    idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 3 < 0 := by
  rw [(idealHilbertCoeff_four_five_edges k).2.2.2.1]; decide

/-- Over `ℚ`, `e_3` of the Case 9 five-edge ideal is not `1` (it equals `-1`). -/
theorem idealHilbertCoeff_four_five_edges_three_ne_one :
    idealHilbertCoeff ℚ 4 (squarefreeQuadMonomialIdeal ℚ 4
      {X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}) 3 ≠ 1 := by
  rw [(idealHilbertCoeff_four_five_edges ℚ).2.2.2.1]; decide

end Case9FiveEdges

/-! ### 7. Unconditional disproof of Conjecture 1 -/

section ConjectureOneDisproof

/-- Over every field `k`, `QuadraticHilbertCoeffNonnegFor k 4` is false (`e_3 = -1 < 0`). -/
theorem not_quadraticHilbertCoeffNonnegFor_four (k : Type*) [Field k] :
    ¬ QuadraticHilbertCoeffNonnegFor k 4 := by
  intro h
  rw [quadraticHilbertCoeffNonnegFor_iff] at h
  have hnonneg := h _ (isQuad_four_of_mul_X (four_five_edges_mul_X (k := k)))
    (isArtinianRing_quotient_squarefreeQuadMonomialIdeal k 4 _) 3 (by decide)
  exact absurd hnonneg (not_le_of_gt (idealHilbertCoeff_four_five_edges_three_lt_zero k))

universe u in
/-- Unconditional refutation of Conjecture 1 (`QuadraticHilbertCoeffNonnegConjecture.{u}`). -/
theorem not_quadraticHilbertCoeffNonnegConjecture :
    ¬ QuadraticHilbertCoeffNonnegConjecture.{u} :=
  fun h ↦ not_quadraticHilbertCoeffNonnegFor_four (ULift.{u} ℚ)
    (quadraticHilbertCoeffNonnegConjecture_iff.mp h (ULift.{u} ℚ) 4)

end ConjectureOneDisproof

end Papers.arxiv_2311_02860
