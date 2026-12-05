module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04674.Defs

/-!
# Basic Relationships Between Nabla Tempered Fractional Operators

This module formalizes the Chu--Vandermonde semigroup law for `grunwaldNabla`, discrete
Taylor-monomial power rules, untempered fundamental identities, and the basic relationships and
fundamental inversion formulas for `w`-tempered nabla fractional differences and sums from
Section 2 and Section 3.1 of Yiheng Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic
properties of nabla tempered fractional calculus"* (`arXiv:2302.04674v1`).

## Main declarations

* `Papers.arxiv_2302_04674.grunwaldNabla_comp`,
  `Papers.arxiv_2302_04674.iter_backwardDiff_grunwaldNabla`: Chu--Vandermonde composition law
  and iterated backward-difference law for `grunwaldNabla`.
* `Papers.arxiv_2302_04674.gamma_sub_add_one_ne_zero_of_notMem_posInts`,
  `Papers.arxiv_2302_04674.grunwaldNabla_ascPochhammer_div_factorial`,
  `Papers.arxiv_2302_04674.nablaTaylor_initial_grunwald`,
  `Papers.arxiv_2302_04674.nablaTaylor_initial_grunwald_succ`: Gamma nonvanishing away from
  `\mathbb{Z}_+`, fractional action on discrete Taylor monomials, and finite initial Taylor
  decompositions.
* `Papers.arxiv_2302_04674.nablaRLDiff_grunwaldNabla_neg`,
  `Papers.arxiv_2302_04674.nablaCaputoDiff_grunwaldNabla_neg`,
  `Papers.arxiv_2302_04674.grunwaldNabla_neg_nablaRLDiff`,
  `Papers.arxiv_2302_04674.grunwaldNabla_neg_nablaCaputoDiff`,
  `Papers.arxiv_2302_04674.untempered_fundamental_relations`: untempered Riemann--Liouville and
  Caputo inversion relations with `grunwaldNabla`.
* `Papers.arxiv_2302_04674.temperedRLNabla_eq_temperedGrunwaldNabla`,
  `Papers.arxiv_2302_04674.temperedRLNabla_eq_temperedCaputoNabla_add`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_neg_eq_temperedNablaDiff`,
  `Papers.arxiv_2302_04674.tempered_basic_relationships`: equivalence, initial-value offset, and
  difference-shifting relations for `w`-tempered nabla operators.
* `Papers.arxiv_2302_04674.temperedRLNabla_temperedGrunwaldNabla_neg`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_temperedGrunwaldNabla_neg`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_neg_temperedRLNabla`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_neg_temperedCaputoNabla`,
  `Papers.arxiv_2302_04674.tempered_fundamental_relations`: left and right composition formulas
  between `w`-tempered fractional differences and fractional sums.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Lemma2.1}`, `\label{Eq2.6}`--`\label{Eq2.8}`: `nablaRLDiff_grunwaldNabla_neg`,
    `nablaCaputoDiff_grunwaldNabla_neg`, `grunwaldNabla_neg_nablaRLDiff`,
    `grunwaldNabla_neg_nablaCaputoDiff`, `untempered_fundamental_relations`.
  - `\label{Theorem3.1}`, `\label{Eq3.1}`--`\label{Eq3.3}`:
    `temperedRLNabla_eq_temperedGrunwaldNabla`, `temperedRLNabla_eq_temperedCaputoNabla_add`,
    `temperedGrunwaldNabla_neg_eq_temperedNablaDiff`, `tempered_basic_relationships`.
  - `\label{Theorem3.2}`, `\label{Eq3.7}`--`\label{Eq3.9}`:
    `temperedRLNabla_temperedGrunwaldNabla_neg`, `temperedCaputoNabla_temperedGrunwaldNabla_neg`,
    `temperedGrunwaldNabla_neg_temperedRLNabla`, `temperedGrunwaldNabla_neg_temperedCaputoNabla`,
    `tempered_fundamental_relations`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial

/-! ### Semigroup law, difference action, and Taylor monomials -/

private lemma sum_range_sub_eq_sum_antidiagonal (m : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), F i j) =
      ∑ s ∈ Finset.range (m + 1), ∑ ij ∈ Finset.antidiagonal s, F ij.1 ij.2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one]
    have hsplit :
        (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i + 1), F i j) =
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), F i j) +
            ∑ i ∈ Finset.range (m + 1), F i (m + 1 - i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - i = m - i + 1 := Nat.succ_sub hi'
      rw [hsub, Finset.sum_range_succ]
    rw [hsplit, ih, add_assoc]
    symm
    rw [Finset.sum_range_succ]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self]

/-- Chu--Vandermonde semigroup composition law for `grunwaldNabla` on `discreteGrid a`:
`{}_a^{\mathrm{G}}\nabla_k^β ({}_a^{\mathrm{G}}\nabla^γ x)(k) =
{}_a^{\mathrm{G}}\nabla_k^{β + γ} x(k)`. -/
theorem grunwaldNabla_comp {a β γ k : ℝ} (hk : k ∈ discreteGrid a) (x : ℝ → ℝ) :
    grunwaldNabla a β (grunwaldNabla a γ x) k = grunwaldNabla a (β + γ) x k := by
  rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hk with hk' | hle
  · rcases (mem_discreteRay_iff (a + 1) k).mp hk' with ⟨m, rfl⟩
    rw [grunwaldNabla_add_one_add_natCast, grunwaldNabla_add_one_add_natCast]
    have hinner :
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * Ring.choose β i *
            grunwaldNabla a γ x (a + 1 + (m : ℝ) - (i : ℝ))) =
          ∑ i ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (m - i + 1),
              (-1 : ℝ) ^ (i + j) * (Ring.choose β i * Ring.choose γ j) *
                x (a + 1 + (m : ℝ) - ((i + j : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hshift : a + 1 + (m : ℝ) - (i : ℝ) = a + 1 + ((m - i : ℕ) : ℝ) := by
        rw [Nat.cast_sub hi']; ring
      rw [hshift, grunwaldNabla_add_one_add_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hshift2 :
          a + 1 + ((m - i : ℕ) : ℝ) - (j : ℝ) = a + 1 + (m : ℝ) - ((i + j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hi', Nat.cast_add]; ring
      rw [hshift2, pow_add]
      ring
    rw [hinner,
      sum_range_sub_eq_sum_antidiagonal m fun i j ↦
        (-1 : ℝ) ^ (i + j) * (Ring.choose β i * Ring.choose γ j) *
          x (a + 1 + (m : ℝ) - ((i + j : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs :
        (∑ ij ∈ Finset.antidiagonal s,
          (-1 : ℝ) ^ (ij.1 + ij.2) * (Ring.choose β ij.1 * Ring.choose γ ij.2) *
            x (a + 1 + (m : ℝ) - ((ij.1 + ij.2 : ℕ) : ℝ))) =
          (-1 : ℝ) ^ s * (∑ ij ∈ Finset.antidiagonal s, Ring.choose β ij.1 * Ring.choose γ ij.2) *
            x (a + 1 + (m : ℝ) - (s : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal.mp hij]
    rw [hs, ← Ring.add_choose_eq s (Commute.all β γ)]
  · rw [grunwaldNabla_of_le hle, grunwaldNabla_of_le hle]

/-- First-order `grunwaldNabla` agrees with `backwardDiff 1` on `discreteGrid a` for any function
vanishing on `(-∞, a]`. -/
theorem backwardDiff_eq_grunwaldNabla_one {a k : ℝ} (hk : k ∈ discreteGrid a) {f : ℝ → ℝ}
    (hf : ∀ m ≤ a, f m = 0) :
    backwardDiff (1 : ℝ) f k = grunwaldNabla a 1 f k := by
  rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hk with hk' | hle
  · rcases (mem_discreteRay_iff (a + 1) k).mp hk' with ⟨m, rfl⟩
    rw [grunwaldNabla_add_one_add_natCast, backwardDiff_apply]
    cases m with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [Nat.cast_zero, add_zero, pow_zero, Ring.choose_zero_right, one_mul, sub_zero]
      have hfa : f (a + 1 - 1) = 0 := hf _ (by linarith)
      linarith
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ r ∈ Finset.range m,
            (-1 : ℝ) ^ (r + 1 + 1) * Ring.choose (1 : ℝ) (r + 1 + 1) *
              f (a + 1 + ((m + 1 : ℕ) : ℝ) - ((r + 1 + 1 : ℕ) : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hch : Ring.choose (1 : ℝ) (r + 1 + 1) = 0 := by
          have hc := Ring.choose_natCast (R := ℝ) 1 (r + 2)
          have h0 : Nat.choose 1 (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simpa [h0] using hc
        rw [hch]
        ring
      rw [htail]
      simp only [Ring.choose_zero_right, Ring.choose_one_right, pow_zero, pow_one,
        Nat.cast_zero, Nat.cast_one, one_mul, sub_zero, zero_add]
      ring
  · rw [grunwaldNabla_of_le hle, backwardDiff_apply, hf k hle, hf (k - 1) (by linarith), sub_self]

/-- Iterated `backwardDiff 1` of `grunwaldNabla a γ x` shifts the order by `n` across the entire
grid `discreteGrid a`. -/
theorem iter_backwardDiff_grunwaldNabla (n : ℕ) {a γ : ℝ} (x : ℝ → ℝ) :
    ∀ {k : ℝ}, k ∈ discreteGrid a →
      (backwardDiff (1 : ℝ))^[n] (grunwaldNabla a γ x) k =
        grunwaldNabla a ((n : ℝ) + γ) x k := by
  induction n with
  | zero =>
    intro k _
    simp
  | succ n ih =>
    intro k hk
    rw [Function.iterate_succ_apply']
    have hk1 : k - 1 ∈ discreteGrid a := by
      simpa using sub_natCast_mem_discreteGrid hk 1
    have hbd :
        backwardDiff (1 : ℝ) ((backwardDiff (1 : ℝ))^[n] (grunwaldNabla a γ x)) k =
          backwardDiff (1 : ℝ) (grunwaldNabla a ((n : ℝ) + γ) x) k := by
      rw [backwardDiff_apply, backwardDiff_apply, ih hk, ih hk1]
    have hexp : 1 + ((n : ℝ) + γ) = ((n + 1 : ℕ) : ℝ) + γ := by
      push_cast
      ring
    rw [hbd, backwardDiff_eq_grunwaldNabla_one hk (fun m hm ↦ grunwaldNabla_of_le hm x),
      grunwaldNabla_comp hk, hexp]

/-- Finite linear-combination extension of `grunwaldNabla` across `Finset.sum`. -/
theorem grunwaldNabla_finset_sum {ι : Type*} (s : Finset ι) (a α : ℝ) (f : ι → ℝ → ℝ) (k : ℝ) :
    grunwaldNabla a α (fun j ↦ ∑ i ∈ s, f i j) k =
      ∑ i ∈ s, grunwaldNabla a α (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    by_cases h : a + 1 ≤ k <;> simp [grunwaldNabla_def, h]
  | insert b s hbs ih =>
    simp only [Finset.sum_insert hbs, grunwaldNabla_add, ih]

/-- If `α ∉ posInts`, then `(i : ℝ) - α + 1` is never a nonpositive integer, so
`Real.Gamma ((i : ℝ) - α + 1) ≠ 0` for all `i : ℕ`. -/
theorem gamma_sub_add_one_ne_zero_of_notMem_posInts {α : ℝ} (hα : α ∉ posInts) (i : ℕ) :
    Real.Gamma ((i : ℝ) - α + 1) ≠ 0 := by
  refine Real.Gamma_ne_zero fun m ↦ ?_
  intro hm
  apply hα
  rw [mem_posInts_iff]
  refine ⟨i + m + 1, by omega, ?_⟩
  push_cast
  linarith

/-- Action of `grunwaldNabla a β` on the unit impulse at `a + 1`. -/
theorem grunwaldNabla_delta_succ (a β : ℝ) (m : ℕ) :
    grunwaldNabla a β (fun j ↦ if j = a + 1 then (1 : ℝ) else 0) (a + 1 + (m : ℝ)) =
      Ring.multichoose (-β) m := by
  rw [grunwaldNabla_add_one_add_natCast]
  have hsum :
      (∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * Ring.choose β i *
          (if a + 1 + (m : ℝ) - (i : ℝ) = a + 1 then (1 : ℝ) else 0)) =
        ∑ i ∈ Finset.range (m + 1),
          if i = m then (-1 : ℝ) ^ m * Ring.choose β m else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases him : i = m
    · subst him
      have hcond : a + 1 + (i : ℝ) - (i : ℝ) = a + 1 := by ring
      simp [hcond]
    · have hne : (i : ℝ) ≠ (m : ℝ) := by exact_mod_cast him
      have hcond : a + 1 + (m : ℝ) - (i : ℝ) ≠ a + 1 := by
        intro heq
        apply hne
        linarith
      simp [him, hcond]
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  rw [hsum, Finset.sum_ite_eq']
  simp only [hmem, ↓reduceIte, neg_one_pow_mul_choose_eq_multichoose]

/-- Agreement of `(ascPochhammer ℝ i).eval p` and `Real.risingPow p i` away from poles of `Γ(p)`. -/
theorem ascPochhammer_eval_eq_risingPow {p : ℝ} (hp : Real.Gamma p ≠ 0) (i : ℕ) :
    (ascPochhammer ℝ i).eval p = Real.risingPow p (i : ℝ) := by
  induction i with
  | zero =>
    simp [Real.risingPow_zero p hp]
  | succ i ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
      Real.risingPow_def, Real.risingPow_def]
    have hpi : p + (i : ℝ) ≠ 0 := by
      intro h0
      apply hp
      have hp_neg : p = -(i : ℝ) := by linarith
      rw [hp_neg]
      exact Real.Gamma_neg_nat_eq_zero i
    have hadd : p + ((i + 1 : ℕ) : ℝ) = (p + (i : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hpi]
    ring

/-- Relation between `ascPochhammer` divided by `i!` at `m + 1` and `Ring.multichoose`. -/
theorem ascPochhammer_eval_succ_div_factorial (i m : ℕ) :
    (ascPochhammer ℝ i).eval ((m : ℝ) + 1) / (i.factorial : ℝ) =
      Ring.multichoose ((i : ℝ) + 1) m := by
  have hgam : Real.Gamma ((i : ℝ) + 1) ≠ 0 := by
    rw [Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hm : Real.Gamma ((m : ℝ) + 1) ≠ 0 := by
    rw [Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← Real.risingPow_natCast_sub_one_div_Gamma hgam m, ascPochhammer_eval_eq_risingPow hm i]
  have hsub : (i : ℝ) + 1 - 1 = (i : ℝ) := by ring
  rw [hsub, Real.Gamma_nat_eq_factorial]

/-- Representation of the discrete Taylor monomial `(k - a)^{\overline{i}} / i!` on
`discreteRay (a + 1)` as `grunwaldNabla` of the unit impulse at `a + 1`. -/
theorem ascPochhammer_div_factorial_eq_grunwaldNabla {a k : ℝ} (hk : k ∈ discreteRay (a + 1))
    (i : ℕ) :
    (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) =
      grunwaldNabla a (-((i : ℝ) + 1)) (fun j ↦ if j = a + 1 then (1 : ℝ) else 0) k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  have hsub : a + 1 + (m : ℝ) - a = (m : ℝ) + 1 := by ring
  rw [hsub, ascPochhammer_eval_succ_div_factorial, grunwaldNabla_delta_succ, neg_neg]

/-- Fractional power rule for `grunwaldNabla` acting on `(k - a)^{\overline{i}} / i!`. -/
theorem grunwaldNabla_ascPochhammer_div_factorial {a α k : ℝ} (hk : k ∈ discreteRay (a + 1))
    (i : ℕ) (hgam : Real.Gamma ((i : ℝ) - α + 1) ≠ 0) :
    grunwaldNabla a α (fun j ↦ (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)) k =
      Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hcongr :
      grunwaldNabla a α (fun j ↦ (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)) k =
        grunwaldNabla a α
          (grunwaldNabla a (-((i : ℝ) + 1)) (fun j ↦ if j = a + 1 then (1 : ℝ) else 0)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    exact ascPochhammer_div_factorial_eq_grunwaldNabla hj i
  rw [hcongr, grunwaldNabla_comp hk_grid]
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [grunwaldNabla_delta_succ]
  have hexp : -(α + -((i : ℝ) + 1)) = (i : ℝ) - α + 1 := by ring
  have hsub : a + 1 + (m : ℝ) - a = (m : ℝ) + 1 := by ring
  have hexp2 : (i : ℝ) - α + 1 - 1 = (i : ℝ) - α := by ring
  rw [hexp, hsub, ← Real.risingPow_natCast_sub_one_div_Gamma hgam m, hexp2]

private lemma grunwaldNabla_neg_natCast_const_one {a k : ℝ} (hk : k ∈ discreteRay (a + 1))
    (n : ℕ) :
    grunwaldNabla a (-(n : ℝ)) (fun _ ↦ (1 : ℝ)) k =
      (ascPochhammer ℝ n).eval (k - a) / (n.factorial : ℝ) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have h1 :
      grunwaldNabla a (-(n : ℝ)) (fun _ ↦ (1 : ℝ)) k =
        grunwaldNabla a (-(n : ℝ))
          (grunwaldNabla a (-1) (fun j ↦ if j = a + 1 then (1 : ℝ) else 0)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    have h0 := ascPochhammer_div_factorial_eq_grunwaldNabla hj 0
    simpa using h0
  rw [h1, grunwaldNabla_comp hk_grid, ascPochhammer_div_factorial_eq_grunwaldNabla hk n]
  congr 1
  ring_nf

private lemma first_order_telescoping {a j : ℝ} (hj : j ∈ discreteRay (a + 1)) (g : ℝ → ℝ) :
    g j = g a + grunwaldNabla a (-1) (backwardDiff (1 : ℝ) g) j := by
  have hj_grid : j ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hj
  have hj_ray : j ∈ discreteRay a := discreteRay_add_one_subset a hj
  have hg1 : Real.Gamma (1 : ℝ) ≠ 0 := by
    rw [Real.Gamma_one]
    exact one_ne_zero
  rw [grunwaldNabla_neg_eq_nablaFracSum hg1 hj_grid,
    nablaFracSum_one, raySum_backwardDiff_eq_sub hj_ray]
  ring

/-- Finite discrete nabla Taylor decomposition of order `n` on `discreteRay (a + 1)`. -/
theorem nablaTaylor_initial_grunwald (n : ℕ) {a k : ℝ} (hk : k ∈ discreteRay (a + 1))
    (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range n,
        (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x a) +
        grunwaldNabla a (-(n : ℝ)) ((backwardDiff (1 : ℝ))^[n] x) k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  induction n with
  | zero =>
    simp [grunwaldNabla_zero_order hk]
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    let g := (backwardDiff (1 : ℝ))^[n] x
    have hstep :
        grunwaldNabla a (-(n : ℝ)) g k =
          grunwaldNabla a (-(n : ℝ))
            (fun j ↦ g a + grunwaldNabla a (-1) (backwardDiff (1 : ℝ) g) j) k := by
      refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
      exact first_order_telescoping hj g
    have hconst :
        grunwaldNabla a (-(n : ℝ)) (fun _ ↦ g a) k =
          (ascPochhammer ℝ n).eval (k - a) / (n.factorial : ℝ) * g a := by
      have hc : (fun _ : ℝ ↦ g a) = fun _ : ℝ ↦ g a * 1 := by ext; ring
      rw [hc, grunwaldNabla_const_mul, grunwaldNabla_neg_natCast_const_one hk n, mul_comm]
    have hrem :
        grunwaldNabla a (-(n : ℝ)) (grunwaldNabla a (-1) (backwardDiff (1 : ℝ) g)) k =
          grunwaldNabla a (-((n + 1 : ℕ) : ℝ)) ((backwardDiff (1 : ℝ))^[n + 1] x) k := by
      rw [grunwaldNabla_comp hk_grid, Function.iterate_succ_apply']
      congr 1
      push_cast
      ring
    rw [hstep, grunwaldNabla_add, hconst, hrem]

/-- Finite discrete nabla Taylor decomposition of order `K + 1` across `discreteRay a` (including
the basepoint `k = a`). -/
theorem nablaTaylor_initial_grunwald_succ (K : ℕ) {a k : ℝ} (hk : k ∈ discreteRay a)
    (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range (K + 1),
        (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x a) +
        grunwaldNabla a (-((K + 1 : ℕ) : ℝ)) ((backwardDiff (1 : ℝ))^[K + 1] x) k := by
  rcases (mem_discreteRay_iff a k).mp hk with ⟨m, rfl⟩
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self, grunwaldNabla_of_le (le_refl a), add_zero]
    rw [Finset.sum_range_succ']
    have htail :
        (∑ i ∈ Finset.range K,
          (ascPochhammer ℝ (i + 1)).eval 0 / ((i + 1).factorial : ℝ) *
            (backwardDiff (1 : ℝ))^[i + 1] x a) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ascPochhammer_succ_left, eval_mul, eval_X]
      ring
    rw [htail]
    simp
  | succ m =>
    have hk' : a + ((m + 1 : ℕ) : ℝ) ∈ discreteRay (a + 1) :=
      ⟨m, by push_cast; ring⟩
    exact nablaTaylor_initial_grunwald (K + 1) hk' x

/-- At the basepoint `k = a`, `DiscreteFractional.nablaRLDiff a β x a` vanishes identically for
every order `β : ℝ`. -/
@[simp]
theorem nablaRLDiff_at_base_eq_zero (a β : ℝ) (x : ℝ → ℝ) :
    nablaRLDiff a β x a = 0 := by
  rw [nablaRLDiff_def]
  dsimp only
  rw [backwardDiff_iter_eq_sum_range_ring]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hle : a - (j : ℝ) * 1 ≤ a := by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [nablaFracSum_of_le a _ x hle, mul_zero]

/-! ### Untempered fundamental relations -/

/-- Untempered Riemann--Liouville fractional difference is a left inverse to the negative-order
Grünwald--Letnikov fractional sum on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem nablaRLDiff_grunwaldNabla_neg {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    nablaRLDiff a α (grunwaldNabla a (-α) x) k = x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [nablaRLDiff_eq_iter_backwardDiff_grunwaldNabla hn hα hk_grid,
    iter_backwardDiff_grunwaldNabla n _ hk_grid, grunwaldNabla_comp hk_grid]
  have h0 : (n : ℝ) + (α - (n : ℝ)) + -α = 0 := by ring
  rw [h0, grunwaldNabla_zero_order hk]

/-- Untempered Caputo fractional difference is a left inverse to the negative-order
Grünwald--Letnikov fractional sum on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem nablaCaputoDiff_grunwaldNabla_neg {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    nablaCaputoDiff a α (grunwaldNabla a (-α) x) k = x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]
  have hcongr :
      grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] (grunwaldNabla a (-α) x)) k =
        grunwaldNabla a (α - (n : ℝ)) (grunwaldNabla a ((n : ℝ) + -α) x) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    exact iter_backwardDiff_grunwaldNabla n x (discreteRay_succ_subset_discreteGrid a hj)
  rw [hcongr, grunwaldNabla_comp hk_grid]
  have h0 : α - (n : ℝ) + ((n : ℝ) + -α) = 0 := by ring
  rw [h0, grunwaldNabla_zero_order hk]

/-- Untempered fractional sum of the Riemann--Liouville fractional difference on `α ∈ (n - 1, n)`
(`1 ≤ n`). -/
theorem grunwaldNabla_neg_nablaRLDiff {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    grunwaldNabla a (-α) (nablaRLDiff a α x) k =
      x k -
        ∑ i ∈ Finset.range n,
          Real.risingPow (k - a) (α - (i : ℝ) - 1) / Real.Gamma (α - (i : ℝ)) *
            nablaRLDiff a (α - (i : ℝ) - 1) x a := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hcongr :
      grunwaldNabla a (-α) (nablaRLDiff a α x) k =
        grunwaldNabla a (-α) (grunwaldNabla a α x) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    have hj_grid : j ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hj
    rw [nablaRLDiff_eq_iter_backwardDiff_grunwaldNabla hn hα hj_grid,
      iter_backwardDiff_grunwaldNabla n x hj_grid]
    congr 2
    ring
  rw [hcongr, grunwaldNabla_comp hk_grid, neg_add_cancel, grunwaldNabla_zero_order hk]
  simp [nablaRLDiff_at_base_eq_zero]

/-- Untempered fractional sum of the Caputo fractional difference on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem grunwaldNabla_neg_nablaCaputoDiff {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    grunwaldNabla a (-α) (nablaCaputoDiff a α x) k =
      x k -
        ∑ i ∈ Finset.range n,
          Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
            (backwardDiff (1 : ℝ))^[i] x a := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hcongr :
      grunwaldNabla a (-α) (nablaCaputoDiff a α x) k =
        grunwaldNabla a (-α)
          (grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] x)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    exact nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα
      (discreteRay_succ_subset_discreteGrid a hj) x
  rw [hcongr, grunwaldNabla_comp hk_grid]
  have hexp : -α + (α - (n : ℝ)) = -(n : ℝ) := by ring
  rw [hexp]
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  have hgam : Real.Gamma (a + 1 + (m : ℝ) - a) ≠ 0 := by
    have hsub : a + 1 + (m : ℝ) - a = (m : ℝ) + 1 := by ring
    rw [hsub, Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have htay := nablaTaylor_initial_grunwald n hk x
  have hsum_eq :
      (∑ i ∈ Finset.range n,
        Real.risingPow (a + 1 + (m : ℝ) - a) (i : ℝ) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x a) =
        ∑ i ∈ Finset.range n,
          (ascPochhammer ℝ i).eval (a + 1 + (m : ℝ) - a) / (i.factorial : ℝ) *
            (backwardDiff (1 : ℝ))^[i] x a := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ascPochhammer_eval_eq_risingPow hgam i]
  linarith [htay, hsum_eq]

/-- Combined untempered fundamental inversion relations on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem untempered_fundamental_relations {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    nablaRLDiff a α (grunwaldNabla a (-α) x) k = x k ∧
      nablaCaputoDiff a α (grunwaldNabla a (-α) x) k = x k ∧
      grunwaldNabla a (-α) (nablaRLDiff a α x) k =
        x k -
          ∑ i ∈ Finset.range n,
            Real.risingPow (k - a) (α - (i : ℝ) - 1) / Real.Gamma (α - (i : ℝ)) *
              nablaRLDiff a (α - (i : ℝ) - 1) x a ∧
      grunwaldNabla a (-α) (nablaCaputoDiff a α x) k =
        x k -
          ∑ i ∈ Finset.range n,
            Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[i] x a :=
  ⟨nablaRLDiff_grunwaldNabla_neg hn hα hk x,
    nablaCaputoDiff_grunwaldNabla_neg hn hα hk x,
    grunwaldNabla_neg_nablaRLDiff hn hα hk x,
    grunwaldNabla_neg_nablaCaputoDiff hn hα hk x⟩

/-! ### Basic relationships for tempered operators -/

/-- Equivalence of `w`-tempered Riemann--Liouville and Grünwald--Letnikov fractional differences
on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem temperedRLNabla_eq_temperedGrunwaldNabla {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    temperedRLNabla a α w x k = temperedGrunwaldNabla a α w x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedRLNabla_def, temperedGrunwaldNabla_def,
    nablaRLDiff_eq_iter_backwardDiff_grunwaldNabla hn hα hk_grid,
    iter_backwardDiff_grunwaldNabla n _ hk_grid]
  congr 2
  ring

/-- Relationship between `w`-tempered Riemann--Liouville and Caputo fractional differences on
`α ∈ (n - 1, n)` (`1 ≤ n`) with initial-value boundary sum at `a`. -/
theorem temperedRLNabla_eq_temperedCaputoNabla_add {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ} (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w x k =
      temperedCaputoNabla a α w x k +
        ∑ i ∈ Finset.range n,
          Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
            (w a / w k) * temperedNablaDiff i w x a := by
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk]
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let z : ℝ → ℝ := fun m ↦ w m * x m
  have htay :
      grunwaldNabla a α z k =
        grunwaldNabla a α
          (fun j ↦
            (∑ i ∈ Finset.range n,
              (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ) *
                (backwardDiff (1 : ℝ))^[i] z a) +
              grunwaldNabla a (-(n : ℝ)) ((backwardDiff (1 : ℝ))^[n] z) j) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    exact nablaTaylor_initial_grunwald n hj z
  have hnotPos : α ∉ posInts := notMem_posInts_of_mem_Ioo hα
  rw [temperedGrunwaldNabla_def, temperedCaputoNabla_def,
    nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]
  change (w k)⁻¹ * grunwaldNabla a α z k = _
  rw [htay, grunwaldNabla_add, grunwaldNabla_finset_sum, grunwaldNabla_comp hk_grid]
  have hexp : α + -(n : ℝ) = α - (n : ℝ) := by ring
  rw [hexp, mul_add, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul :
      (fun j ↦
        (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] z a) =
        fun j ↦
          (backwardDiff (1 : ℝ))^[i] z a *
            ((ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)) := by
    ext j; ring
  rw [hmul, grunwaldNabla_const_mul,
    grunwaldNabla_ascPochhammer_div_factorial hk i
      (gamma_sub_add_one_ne_zero_of_notMem_posInts hnotPos i),
    temperedNablaDiff_def]
  have hw_cancel : w a * (w a)⁻¹ = 1 := mul_inv_cancel₀ hwa
  calc
    (w k)⁻¹ *
        ((backwardDiff 1)^[i] z a *
          (Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1))) =
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a * (w a)⁻¹) * ((w k)⁻¹ * (backwardDiff 1)^[i] z a) := by
            rw [hw_cancel]; ring
    _ = Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * ((w a)⁻¹ * (backwardDiff 1)^[i] z a) := by
            rw [div_eq_mul_inv]; ring

/-- Order-shifting difference identity for `w`-tempered fractional sums on `discreteRay (a + 1)`. -/
theorem temperedGrunwaldNabla_neg_eq_temperedNablaDiff {a α k : ℝ} (n : ℕ) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a (-α) w x k =
      temperedNablaDiff n w (temperedGrunwaldNabla a (-α - (n : ℝ)) w x) k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedNablaDiff_def, temperedGrunwaldNabla_def]
  congr 1
  have hcongr :
      (backwardDiff (1 : ℝ))^[n]
          (fun m ↦ w m * temperedGrunwaldNabla a (-α - (n : ℝ)) w x m) k =
        (backwardDiff (1 : ℝ))^[n] (grunwaldNabla a (-α - (n : ℝ)) (fun r ↦ w r * x r)) k := by
    rw [backwardDiff_iter_eq_sum_range_ring, backwardDiff_iter_eq_sum_range_ring]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : k - (i : ℝ) * 1 ∈ discreteGrid a := by
      simpa using sub_natCast_mem_discreteGrid hk_grid i
    rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hmem with hm | hle
    · rw [temperedGrunwaldNabla_def, mul_inv_cancel_left₀ (hw _ hm)]
    · rw [temperedGrunwaldNabla_def, grunwaldNabla_of_le hle]
      ring
  rw [hcongr, iter_backwardDiff_grunwaldNabla n _ hk_grid]
  congr 2
  ring

/-- Combined basic relationships between `w`-tempered Riemann--Liouville, Grünwald--Letnikov,
Caputo, and integer-order nabla operators on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem tempered_basic_relationships {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w x k = temperedGrunwaldNabla a α w x k ∧
      temperedRLNabla a α w x k =
        temperedCaputoNabla a α w x k +
          ∑ i ∈ Finset.range n,
            Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w a / w k) * temperedNablaDiff i w x a ∧
      temperedGrunwaldNabla a (-α) w x k =
        temperedNablaDiff n w (temperedGrunwaldNabla a (-α - (n : ℝ)) w x) k :=
  ⟨temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk w x,
    temperedRLNabla_eq_temperedCaputoNabla_add hn hα hwa hk x,
    temperedGrunwaldNabla_neg_eq_temperedNablaDiff n hw hk x⟩

/-! ### Fundamental inversion relations -/

/-- `w`-tempered Riemann--Liouville fractional difference is a left inverse to the `w`-tempered
fractional sum on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem temperedRLNabla_temperedGrunwaldNabla_neg {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w (temperedGrunwaldNabla a (-α) w x) k = x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk, temperedGrunwaldNabla_def]
  have hcongr :
      grunwaldNabla a α (fun m ↦ w m * temperedGrunwaldNabla a (-α) w x m) k =
        grunwaldNabla a α (grunwaldNabla a (-α) (fun r ↦ w r * x r)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedGrunwaldNabla_def, mul_inv_cancel_left₀ (hw j hj)]
  rw [hcongr, grunwaldNabla_comp hk_grid, add_neg_cancel, grunwaldNabla_zero_order hk,
    inv_mul_cancel_left₀ (hw k hk)]

/-- `w`-tempered Caputo fractional difference is a left inverse to the `w`-tempered fractional sum
on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem temperedCaputoNabla_temperedGrunwaldNabla_neg {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a α w (temperedGrunwaldNabla a (-α) w x) k = x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]
  have hcongr :
      grunwaldNabla a (α - (n : ℝ))
          ((backwardDiff (1 : ℝ))^[n] (fun m ↦ w m * temperedGrunwaldNabla a (-α) w x m)) k =
        grunwaldNabla a (α - (n : ℝ))
          ((backwardDiff (1 : ℝ))^[n] (grunwaldNabla a (-α) (fun r ↦ w r * x r))) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    have hj_grid : j ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hj
    rw [backwardDiff_iter_eq_sum_range_ring, backwardDiff_iter_eq_sum_range_ring]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : j - (i : ℝ) * 1 ∈ discreteGrid a := by
      simpa using sub_natCast_mem_discreteGrid hj_grid i
    rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hmem with hm | hle
    · rw [temperedGrunwaldNabla_def, mul_inv_cancel_left₀ (hw _ hm)]
    · rw [temperedGrunwaldNabla_def, grunwaldNabla_of_le hle]
      ring
  rw [hcongr, ← nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid,
    nablaCaputoDiff_grunwaldNabla_neg hn hα hk, inv_mul_cancel_left₀ (hw k hk)]

/-- `w`-tempered fractional sum of the `w`-tempered Riemann--Liouville fractional difference on
`α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem temperedGrunwaldNabla_neg_temperedRLNabla {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a (-α) w (temperedRLNabla a α w x) k =
      x k -
        ∑ i ∈ Finset.range n,
          Real.risingPow (k - a) (α - (i : ℝ) - 1) / Real.Gamma (α - (i : ℝ)) *
            (w a / w k) * temperedRLNabla a (α - (i : ℝ) - 1) w x a := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedGrunwaldNabla_def]
  have hcongr :
      grunwaldNabla a (-α) (fun m ↦ w m * temperedRLNabla a α w x m) k =
        grunwaldNabla a (-α) (nablaRLDiff a α (fun r ↦ w r * x r)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedRLNabla_def, mul_inv_cancel_left₀ (hw j hj)]
  rw [hcongr, grunwaldNabla_neg_nablaRLDiff hn hα hk]
  simp [temperedRLNabla_def, nablaRLDiff_at_base_eq_zero, inv_mul_cancel_left₀ (hw k hk)]

/-- `w`-tempered fractional sum of the `w`-tempered Caputo fractional difference on
`α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem temperedGrunwaldNabla_neg_temperedCaputoNabla {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a (-α) w (temperedCaputoNabla a α w x) k =
      x k -
        ∑ i ∈ Finset.range n,
          Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
            (w a / w k) * temperedNablaDiff i w x a := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedGrunwaldNabla_def]
  have hcongr :
      grunwaldNabla a (-α) (fun m ↦ w m * temperedCaputoNabla a α w x m) k =
        grunwaldNabla a (-α) (nablaCaputoDiff a α (fun r ↦ w r * x r)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedCaputoNabla_def, mul_inv_cancel_left₀ (hw j hj)]
  rw [hcongr, grunwaldNabla_neg_nablaCaputoDiff hn hα hk, mul_sub,
    inv_mul_cancel_left₀ (hw k hk)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [temperedNablaDiff_def]
  have hw_cancel : w a * (w a)⁻¹ = 1 := mul_inv_cancel₀ hwa
  calc
    (w k)⁻¹ *
        (Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
          (backwardDiff 1)^[i] (fun r ↦ w r * x r) a) =
        Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) * (w a * (w a)⁻¹) *
          ((w k)⁻¹ * (backwardDiff 1)^[i] (fun r ↦ w r * x r) a) := by
            rw [hw_cancel]; ring
    _ = Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) * (w a / w k) *
          ((w a)⁻¹ * (backwardDiff 1)^[i] (fun r ↦ w r * x r) a) := by
            rw [div_eq_mul_inv]; ring

/-- Combined fundamental inversion relations between `w`-tempered fractional differences and
fractional sums on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem tempered_fundamental_relations {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w (temperedGrunwaldNabla a (-α) w x) k = x k ∧
      temperedCaputoNabla a α w (temperedGrunwaldNabla a (-α) w x) k = x k ∧
      temperedGrunwaldNabla a (-α) w (temperedRLNabla a α w x) k =
        x k -
          ∑ i ∈ Finset.range n,
            Real.risingPow (k - a) (α - (i : ℝ) - 1) / Real.Gamma (α - (i : ℝ)) *
              (w a / w k) * temperedRLNabla a (α - (i : ℝ) - 1) w x a ∧
      temperedGrunwaldNabla a (-α) w (temperedCaputoNabla a α w x) k =
        x k -
          ∑ i ∈ Finset.range n,
            Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
              (w a / w k) * temperedNablaDiff i w x a :=
  ⟨temperedRLNabla_temperedGrunwaldNabla_neg hn hα hw hk x,
    temperedCaputoNabla_temperedGrunwaldNabla_neg hn hα hw hk x,
    temperedGrunwaldNabla_neg_temperedRLNabla hn hα hw hk x,
    temperedGrunwaldNabla_neg_temperedCaputoNabla hn hα hw hwa hk x⟩

end Papers.arxiv_2302_04674
