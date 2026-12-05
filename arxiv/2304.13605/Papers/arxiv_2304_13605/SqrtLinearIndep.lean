module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13605.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Linear Independence of Square Roots and Straight-Line Program Algebra

Formalizes Section 4.1 (`sec:sum_sqroot_slp`: Lemma 8 / `lemma:pairwise_dependence`,
Corollary 2 / `cor:subsum`, Lemma 9 / `lemma:sqrt_prod`), the one-dimensional reduction
identity in Section 4.3 (`arxiv.tex:447-449`), and the straight-line program algebraic
properties (`arxiv.tex:404, 415`) from Louis Gaillard and Gorav Jindal, *On the Order of
Power Series and the Sum of Square Roots Problem* (`arXiv:2304.13605`), all proved
unconditionally under standard Lean axioms.

## Main results

- `sqrt_div_mem_rat_iff_isSquare_mul` (`lemma:sqrt_prod`, `arxiv.tex:397-402`):
  $\sqrt{a} / \sqrt{b} \in \mathbb{Q} \iff \sqrt{ab} \in \mathbb{N}$ for positive integers $a, b$.
- `sqrt_linearDependent_iff_pairwise` (`lemma:pairwise_dependence`, `arxiv.tex:365-367`):
  Kneser's theorem for square roots of positive integers.
- `sqrt_subsum_decomposition` (`cor:subsum`, `arxiv.tex:369-384`): partition into
  one-dimensional subsums.
- `oneDim_ssr_mul_sqrt_eq_zero_iff` (`arxiv.tex:447-449`): equivalence between a
  one-dimensional signed sum of square roots and an integer sum.
- `IntSLP.eval_abs_le_two_pow_two_pow` (`arxiv.tex:415`): $|b_t| \le 2^{2^t}$.
- `IntSLP.mul`, `IntSLP.mul_eval`, `IntSLP.mul_size` (`arxiv.tex:404`): product of two SLPs
  of size $s_1 + s_2 + 1$.
- `IntSLP.evalMod_eq_emod`: correctness of modular evaluation of an SLP.
-/

public section

namespace Papers.arxiv_2304_13605

open scoped BigOperators

/-! ### Lemma 9 (`lemma:sqrt_prod`): Rationality of $\sqrt{a} / \sqrt{b}$ -/

/-- If a natural number has rational square root in `ℝ`, it is a perfect square in `ℕ`. -/
private lemma isSquare_nat_of_sqrt_mem_rat {n : ℕ} (h : ∃ q : ℚ, (q : ℝ) = Real.sqrt (n : ℝ)) :
    IsSquare n := by
  obtain ⟨q, hq⟩ := h
  have hq2 : ((q ^ 2 : ℚ) : ℝ) = (n : ℝ) := by
    rw [Rat.cast_pow, hq, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hq2' : q ^ 2 = (n : ℚ) := Rat.cast_injective hq2
  have hden : q.den = 1 := by
    have hmul : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
      have h1 : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [h1, div_pow] at hq2'
      have hden0 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz)
      have h2 : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := (div_eq_iff hden0).mp hq2'
      exact_mod_cast h2
    have hdvd : (q.den : ℕ) ∣ q.num.natAbs ^ 2 := by
      have hnat : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
        have := congrArg Int.natAbs hmul
        simpa [Int.natAbs_pow, Int.natAbs_mul] using this
      exact ⟨n * q.den, by rw [hnat]; ring⟩
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
    exact Nat.eq_one_of_dvd_one
      (hcop.dvd_of_dvd_mul_left (by simpa using dvd_mul_of_dvd_right hdvd 1))
  have hnum_eq : q.num.natAbs ^ 2 = n := by
    have h1 : q = (q.num : ℚ) := by
      calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = (q.num : ℚ) := by rw [hden, Nat.cast_one, div_one]
    rw [h1] at hq2'
    have hz : q.num ^ 2 = (n : ℤ) := by exact_mod_cast hq2'
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow] using this
  exact ⟨q.num.natAbs, by rw [← hnum_eq, sq]⟩

/-- **Lemma 9 (`lemma:sqrt_prod`, `arxiv.tex:397-402`)**: For two positive integers $a, b$,
$\frac{\sqrt{a}}{\sqrt{b}} \in \mathbb{Q}$ if and only if $\sqrt{ab} \in \mathbb{N}$
(equivalently `IsSquare (a * b)`). -/
theorem sqrt_div_mem_rat_iff_isSquare_mul {a b : ℕ} (hb : 0 < b) :
    (∃ q : ℚ, (q : ℝ) = Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) ↔ IsSquare (a * b) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsb_pos : (0 : ℝ) < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
  constructor
  · rintro ⟨q, hq⟩
    refine isSquare_nat_of_sqrt_mem_rat ⟨q * b, ?_⟩
    rw [Rat.cast_mul, Rat.cast_natCast, hq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
    field_simp [hsb_pos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg b)]
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℚ) / (b : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    have hkab : Real.sqrt ((a * b : ℕ) : ℝ) = (k : ℝ) := by
      rw [hk, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]
    rw [← hkab, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
    field_simp [hsb_pos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg b)]

/-- Equivalent natural-number square-root formulation of **Lemma 9 (`lemma:sqrt_prod`)**. -/
theorem sqrt_div_mem_rat_iff_exists_nat_sqrt_mul {a b : ℕ} (hb : 0 < b) :
    (∃ q : ℚ, (q : ℝ) = Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) ↔
      ∃ k : ℕ, (k : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) := by
  rw [sqrt_div_mem_rat_iff_isSquare_mul hb]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]⟩
  · rintro ⟨k, hk⟩
    exact isSquare_nat_of_sqrt_mem_rat ⟨(k : ℚ), by simpa using hk⟩

/-! ### Besicovitch–Kneser Linear Independence of Square Roots (`lemma:pairwise_dependence`) -/

private noncomputable def sqrtProd (S : Finset ℕ) : ℝ :=
  Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ)

private lemma sqrtProd_empty : sqrtProd ∅ = 1 := by
  simp [sqrtProd]

private lemma sqrtProd_insert {q : ℕ} {S : Finset ℕ} (hq : q ∉ S) :
    sqrtProd (insert q S) = Real.sqrt (q : ℝ) * sqrtProd S := by
  rw [sqrtProd, Finset.prod_insert hq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg q)]
  rfl

private lemma sq_sqrtProd (S : Finset ℕ) : sqrtProd S ^ 2 = ((∏ p ∈ S, p : ℕ) : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

private noncomputable def sqrtField (P : Finset ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ((fun p : ℕ ↦ Real.sqrt (p : ℝ)) '' (P : Set ℕ))

private lemma sqrtProd_mem_sqrtField {P S : Finset ℕ} (hS : S ⊆ P) :
    sqrtProd S ∈ sqrtField P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sqrtProd_empty]
    exact (sqrtField P).one_mem
  | insert q S hq ih =>
    rw [sqrtProd_insert hq]
    have hqP : q ∈ P := hS (Finset.mem_insert_self q S)
    have hSP : S ⊆ P := Finset.Subset.trans (Finset.subset_insert q S) hS
    refine (sqrtField P).mul_mem ?_ (ih hSP)
    exact IntermediateField.subset_adjoin ℚ _ ⟨q, hqP, rfl⟩

private lemma not_isSquare_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (hne : T.Nonempty) : ¬IsSquare (∏ p ∈ T, p) := by
  rintro ⟨k, hk⟩
  obtain ⟨p, hpT⟩ := hne
  have hp : p.Prime := hT p hpT
  have hprod_ne : ∏ r ∈ T, r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ (hT r hr).ne_zero
  have hk_ne : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk; exact hprod_ne hk
  have hv_lhs : (∏ r ∈ T, r).factorization p = 1 := by
    rw [Nat.factorization_prod_apply (fun r hr ↦ (hT r hr).ne_zero)]
    rw [Finset.sum_eq_single p]
    · exact hp.factorization_self
    · intro r hr hne_rp
      exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hne_rp ((Nat.prime_dvd_prime_iff_eq hp (hT r hr)).mp hdvd).symm
    · intro hnot; exact absurd hpT hnot
  have hv_rhs : (k * k).factorization p = 2 * k.factorization p := by
    rw [Nat.factorization_mul hk_ne hk_ne, Finsupp.add_apply, two_mul]
  rw [hk, hv_rhs] at hv_lhs
  omega

private lemma sqrtField_insert_mem_iff {P : Finset ℕ} {q : ℕ}
    (hq_not : Real.sqrt (q : ℝ) ∉ sqrtField P) (x : ℝ) :
    x ∈ sqrtField (insert q P) ↔ ∃ a b : ℝ, a ∈ sqrtField P ∧ b ∈ sqrtField P ∧
      x = a + b * Real.sqrt (q : ℝ) := by
  constructor
  · intro hx
    -- Define the subfield `{a + b * √q | a, b ∈ sqrtField P}` and show it contains the generators.
    let K : Subfield ℝ := {
      carrier := {y : ℝ | ∃ a b : ℝ, a ∈ sqrtField P ∧ b ∈ sqrtField P ∧
        y = a + b * Real.sqrt (q : ℝ)}
      zero_mem' := ⟨0, 0, (sqrtField P).zero_mem, (sqrtField P).zero_mem, by ring⟩
      one_mem' := ⟨1, 0, (sqrtField P).one_mem, (sqrtField P).zero_mem, by ring⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, (sqrtField P).add_mem ha₁ ha₂, (sqrtField P).add_mem hb₁ hb₂,
          by ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        exact ⟨-a, -b, (sqrtField P).neg_mem ha, (sqrtField P).neg_mem hb, by ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * (q : ℝ), a₁ * b₂ + b₁ * a₂,
          (sqrtField P).add_mem ((sqrtField P).mul_mem ha₁ ha₂)
            ((sqrtField P).mul_mem ((sqrtField P).mul_mem hb₁ hb₂)
              ((sqrtField P).algebraMap_mem (q : ℚ))),
          (sqrtField P).add_mem ((sqrtField P).mul_mem ha₁ hb₂) ((sqrtField P).mul_mem hb₁ ha₂),
          ?_⟩
        have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg q)
        calc (a₁ + b₁ * Real.sqrt q) * (a₂ + b₂ * Real.sqrt q)
            = a₁ * a₂ + b₁ * b₂ * (Real.sqrt q * Real.sqrt q) +
                (a₁ * b₂ + b₁ * a₂) * Real.sqrt q := by ring
          _ = a₁ * a₂ + b₁ * b₂ * (q : ℝ) + (a₁ * b₂ + b₁ * a₂) * Real.sqrt q := by rw [hsq]
      inv_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        by_cases hy : a + b * Real.sqrt (q : ℝ) = 0
        · rw [hy, inv_zero]
          exact ⟨0, 0, (sqrtField P).zero_mem, (sqrtField P).zero_mem, by ring⟩
        · by_cases hb0 : b = 0
          · subst hb0
            refine ⟨a⁻¹, 0, (sqrtField P).inv_mem ha, (sqrtField P).zero_mem, by simp⟩
          · have hconj : a - b * Real.sqrt (q : ℝ) ≠ 0 := by
              intro h0
              apply hq_not
              have hsq_eq : Real.sqrt (q : ℝ) = a / b := by
                have : b * Real.sqrt (q : ℝ) = a := by linarith
                exact eq_div_of_mul_eq hb0 (by linarith)
              rw [hsq_eq]
              exact (sqrtField P).div_mem ha hb
            have hden : a ^ 2 - b ^ 2 * (q : ℝ) ≠ 0 := by
              have hfac : (a + b * Real.sqrt (q : ℝ)) * (a - b * Real.sqrt (q : ℝ)) =
                  a ^ 2 - b ^ 2 * (q : ℝ) := by
                have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
                  Real.mul_self_sqrt (Nat.cast_nonneg q)
                calc (a + b * Real.sqrt q) * (a - b * Real.sqrt q)
                    = a ^ 2 - b ^ 2 * (Real.sqrt q * Real.sqrt q) := by ring
                  _ = a ^ 2 - b ^ 2 * (q : ℝ) := by rw [hsq]
              rw [← hfac]
              exact mul_ne_zero hy hconj
            have hden_mem : a ^ 2 - b ^ 2 * (q : ℝ) ∈ sqrtField P :=
              (sqrtField P).sub_mem ((sqrtField P).pow_mem ha 2)
                ((sqrtField P).mul_mem ((sqrtField P).pow_mem hb 2)
                  ((sqrtField P).algebraMap_mem (q : ℚ)))
            refine ⟨a / (a ^ 2 - b ^ 2 * (q : ℝ)), -b / (a ^ 2 - b ^ 2 * (q : ℝ)),
              (sqrtField P).div_mem ha hden_mem,
              (sqrtField P).div_mem ((sqrtField P).neg_mem hb) hden_mem, ?_⟩
            have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg q)
            field_simp [hy, hden]
            nlinarith [hsq]
    }
    let F : IntermediateField ℚ ℝ := {
      K with
      algebraMap_mem' := fun r ↦ ⟨(r : ℝ), 0, (sqrtField P).algebraMap_mem r,
        (sqrtField P).zero_mem, by simp⟩
    }
    have hle : sqrtField (insert q P) ≤ F := by
      rw [sqrtField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, hr, rfl⟩
      rw [Finset.mem_coe, Finset.mem_insert] at hr
      rcases hr with rfl | hrP
      · exact ⟨0, 1, (sqrtField P).zero_mem, (sqrtField P).one_mem, by ring⟩
      · exact ⟨Real.sqrt (r : ℝ), 0,
          IntermediateField.subset_adjoin ℚ _ ⟨r, hrP, rfl⟩,
          (sqrtField P).zero_mem, by ring⟩
    exact hle hx
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hsub : sqrtField P ≤ sqrtField (insert q P) := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨r, hr, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨r, Finset.mem_insert_of_mem hr, rfl⟩
    have hq_mem : Real.sqrt (q : ℝ) ∈ sqrtField (insert q P) :=
      IntermediateField.subset_adjoin ℚ _ ⟨q, Finset.mem_insert_self q P, rfl⟩
    exact (sqrtField (insert q P)).add_mem (hsub ha)
      ((sqrtField (insert q P)).mul_mem (hsub hb) hq_mem)

private lemma besicovitch_sqrt_induction :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → T.Nonempty → Disjoint T P →
        sqrtProd T ∉ sqrtField P) ∧
      LinearIndependent ℚ (fun S : P.powerset ↦ sqrtProd S.1) := by
  intro P
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨?_, ?_⟩
    · intro T hT hne _ hmem
      have hbot : sqrtField ∅ = ⊥ := by
        simp [sqrtField]
      rw [hbot, IntermediateField.mem_bot] at hmem
      obtain ⟨r, hr⟩ := hmem
      exact not_isSquare_prod_primes hT hne (isSquare_nat_of_sqrt_mem_rat ⟨r, hr⟩)
    · rw [Fintype.linearIndependent_iff]
      intro c hc S
      have hS : S = ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl ∅)⟩ :=
        Subtype.ext (Finset.subset_empty.mp (Finset.mem_powerset.mp S.2))
      subst hS
      have hsum : ∑ i : (∅ : Finset ℕ).powerset, c i • sqrtProd i.1 =
          (c ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl ∅)⟩ : ℝ) := by
        rw [Finset.sum_eq_single ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl ∅)⟩]
        · simp [sqrtProd_empty, Rat.smul_def]
        · intro b _ hb
          exact absurd (Subtype.ext (Finset.subset_empty.mp (Finset.mem_powerset.mp b.2))) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hc
      exact Rat.cast_eq_zero.mp hc
  | insert q P hq_not_P ih =>
    intro hqP
    have hq_prime : q.Prime := hqP q (Finset.mem_insert_self q P)
    have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ hqP p (Finset.mem_insert_of_mem hp)
    obtain ⟨ih_notmem, ih_li⟩ := ih hP_prime
    have hq_not_mem : Real.sqrt (q : ℝ) ∉ sqrtField P := by
      have h1 := ih_notmem {q} (fun p hp ↦ by simpa [Finset.mem_singleton.mp hp] using hq_prime)
        (Finset.singleton_nonempty q) (Finset.disjoint_singleton_left.mpr hq_not_P)
      simpa [sqrtProd] using h1
    refine ⟨?_, ?_⟩
    · intro T hT hTne hdisj hmem
      rw [sqrtField_insert_mem_iff hq_not_mem] at hmem
      obtain ⟨a, b, ha, hb, heq⟩ := hmem
      have hdisjP : Disjoint T P := Disjoint.mono_right (Finset.subset_insert q P) hdisj
      have hq_not_T : q ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self q P)
      by_cases hb0 : b = 0
      · subst hb0
        rw [zero_mul, add_zero] at heq
        exact ih_notmem T hT hTne hdisjP (heq ▸ ha)
      · by_cases ha0 : a = 0
        · subst ha0
          rw [zero_add] at heq
          have hmul : sqrtProd (insert q T) = b * (q : ℝ) := by
            rw [sqrtProd_insert hq_not_T, heq]
            have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg q)
            calc Real.sqrt q * (b * Real.sqrt q)
                = b * (Real.sqrt q * Real.sqrt q) := by ring
              _ = b * (q : ℝ) := by rw [hsq]
          have hmem' : sqrtProd (insert q T) ∈ sqrtField P := by
            rw [hmul]
            exact (sqrtField P).mul_mem hb ((sqrtField P).algebraMap_mem (q : ℚ))
          exact ih_notmem (insert q T)
            (fun p hp ↦ by
              rcases Finset.mem_insert.mp hp with rfl | hpT
              · exact hq_prime
              · exact hT p hpT)
            (Finset.insert_nonempty q T)
            (Finset.disjoint_insert_left.mpr ⟨hq_not_P, hdisjP⟩) hmem'
        · apply hq_not_mem
          have hsq : ((∏ p ∈ T, p : ℕ) : ℝ) =
              a ^ 2 + b ^ 2 * (q : ℝ) + (2 * a * b) * Real.sqrt (q : ℝ) := by
            have h1 := congrArg (· ^ 2) heq
            rw [sq_sqrtProd] at h1
            have hqsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
            nlinarith [h1, hqsq]
          have h2ab : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha0) hb0
          have hsqrtq : Real.sqrt (q : ℝ) =
              (((∏ p ∈ T, p : ℕ) : ℝ) - a ^ 2 - b ^ 2 * (q : ℝ)) / (2 * a * b) := by
            field_simp [h2ab]
            linarith
          rw [hsqrtq]
          exact (sqrtField P).div_mem
            ((sqrtField P).sub_mem
              ((sqrtField P).sub_mem ((sqrtField P).algebraMap_mem ((∏ p ∈ T, p : ℕ) : ℚ))
                ((sqrtField P).pow_mem ha 2))
              ((sqrtField P).mul_mem ((sqrtField P).pow_mem hb 2)
                ((sqrtField P).algebraMap_mem (q : ℚ))))
            ((sqrtField P).mul_mem ((sqrtField P).mul_mem ((sqrtField P).algebraMap_mem (2 : ℚ)) ha)
              hb)
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      let c₀ : P.powerset → ℚ := fun S ↦
        c ⟨S.1, Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp S.2)
          (Finset.subset_insert q P))⟩
      let c₁ : P.powerset → ℚ := fun S ↦
        c ⟨insert q S.1, Finset.mem_powerset.mpr (Finset.insert_subset_insert q
          (Finset.mem_powerset.mp S.2))⟩
      let A : ℝ := ∑ S : P.powerset, c₀ S • sqrtProd S.1
      let B : ℝ := ∑ S : P.powerset, c₁ S • sqrtProd S.1
      have hA_mem : A ∈ sqrtField P :=
        (sqrtField P).sum_mem fun S _ ↦ by
          rw [Rat.smul_def]
          exact (sqrtField P).mul_mem ((sqrtField P).algebraMap_mem (c₀ S))
            (sqrtProd_mem_sqrtField (Finset.mem_powerset.mp S.2))
      have hB_mem : B ∈ sqrtField P :=
        (sqrtField P).sum_mem fun S _ ↦ by
          rw [Rat.smul_def]
          exact (sqrtField P).mul_mem ((sqrtField P).algebraMap_mem (c₁ S))
            (sqrtProd_mem_sqrtField (Finset.mem_powerset.mp S.2))
      have hsplit : ∑ S : (insert q P).powerset, c S • sqrtProd S.1 =
          A + B * Real.sqrt (q : ℝ) := by
        let f₀ : P.powerset ↪ (insert q P).powerset :=
          ⟨fun S ↦ ⟨S.1, Finset.mem_powerset.mpr (Finset.Subset.trans
            (Finset.mem_powerset.mp S.2) (Finset.subset_insert q P))⟩,
           fun S₁ S₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        let f₁ : P.powerset ↪ (insert q P).powerset :=
          ⟨fun S ↦ ⟨insert q S.1, Finset.mem_powerset.mpr (Finset.insert_subset_insert q
            (Finset.mem_powerset.mp S.2))⟩,
           fun S₁ S₂ h ↦ by
             have hv : insert q S₁.1 = insert q S₂.1 := congrArg Subtype.val h
             have hq1 : q ∉ S₁.1 := fun hmem ↦ hq_not_P (Finset.mem_powerset.mp S₁.2 hmem)
             have hq2 : q ∉ S₂.1 := fun hmem ↦ hq_not_P (Finset.mem_powerset.mp S₂.2 hmem)
             apply Subtype.ext
             have he := congrArg (fun s ↦ s.erase q) hv
             rwa [Finset.erase_insert hq1, Finset.erase_insert hq2] at he⟩
        have hdisj_img : Disjoint (Finset.univ.map f₀) (Finset.univ.map f₁) := by
          rw [Finset.disjoint_left]
          intro S hS0 hS1
          obtain ⟨S₀, -, rfl⟩ := Finset.mem_map.mp hS0
          obtain ⟨S₁, -, hEq⟩ := Finset.mem_map.mp hS1
          have hv : insert q S₁.1 = S₀.1 := congrArg Subtype.val hEq
          have hq0 : q ∈ S₀.1 := hv ▸ Finset.mem_insert_self q S₁.1
          exact hq_not_P (Finset.mem_powerset.mp S₀.2 hq0)
        have hunion : (Finset.univ : Finset (insert q P).powerset) =
            Finset.univ.map f₀ ∪ Finset.univ.map f₁ := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
          by_cases hqS : q ∈ S.1
          · refine Or.inr ⟨⟨S.1.erase q, Finset.mem_powerset.mpr ?_⟩, ?_⟩
            · intro p hp
              have hmem := Finset.mem_powerset.mp S.2 (Finset.mem_erase.mp hp).2
              exact (Finset.mem_insert.mp hmem).resolve_left (Finset.mem_erase.mp hp).1
            · apply Subtype.ext
              exact Finset.insert_erase hqS
          · refine Or.inl ⟨⟨S.1, Finset.mem_powerset.mpr ?_⟩, rfl⟩
            intro p hp
            have hmem := Finset.mem_powerset.mp S.2 hp
            exact (Finset.mem_insert.mp hmem).resolve_left (fun hpeq ↦ hqS (hpeq ▸ hp))
        rw [hunion, Finset.sum_union hdisj_img, Finset.sum_map, Finset.sum_map]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hqS : q ∉ S.1 := fun hmem ↦ hq_not_P (Finset.mem_powerset.mp S.2 hmem)
        change c ⟨insert q S.1, Finset.mem_powerset.mpr (Finset.insert_subset_insert q
            (Finset.mem_powerset.mp S.2))⟩ • sqrtProd (insert q S.1) =
          c₁ S • sqrtProd S.1 * Real.sqrt (q : ℝ)
        dsimp only [c₁]
        rw [sqrtProd_insert hqS, Rat.smul_def, Rat.smul_def]
        ring
      rw [hsplit] at hc
      have hB0 : B = 0 := by
        by_contra hBne
        apply hq_not_mem
        have heq : Real.sqrt (q : ℝ) = -A / B := by
          field_simp [hBne]; linarith
        rw [heq]
        exact (sqrtField P).div_mem ((sqrtField P).neg_mem hA_mem) hB_mem
      have hA0 : A = 0 := by rw [hB0, zero_mul, add_zero] at hc; exact hc
      have hc₀0 := Fintype.linearIndependent_iff.mp ih_li c₀ hA0
      have hc₁0 := Fintype.linearIndependent_iff.mp ih_li c₁ hB0
      intro S
      by_cases hqS : q ∈ S.1
      · let S' : P.powerset := ⟨S.1.erase q, Finset.mem_powerset.mpr fun p hp ↦
          (Finset.mem_insert.mp (Finset.mem_powerset.mp S.2
            (Finset.mem_erase.mp hp).2)).resolve_left (Finset.mem_erase.mp hp).1⟩
        have hEq : (⟨insert q S'.1, Finset.mem_powerset.mpr
            (Finset.insert_subset_insert q (Finset.mem_powerset.mp S'.2))⟩ :
            (insert q P).powerset) = S := Subtype.ext (Finset.insert_erase hqS)
        simpa [c₁, hEq] using hc₁0 S'
      · let S' : P.powerset := ⟨S.1, Finset.mem_powerset.mpr fun p hp ↦
          (Finset.mem_insert.mp (Finset.mem_powerset.mp S.2 hp)).resolve_left
            (fun hpeq ↦ hqS (hpeq ▸ hp))⟩
        have hEq : (⟨S'.1, Finset.mem_powerset.mpr (Finset.Subset.trans
            (Finset.mem_powerset.mp S'.2) (Finset.subset_insert q P))⟩ :
            (insert q P).powerset) = S := Subtype.ext rfl
        simpa [c₀, hEq] using hc₀0 S'

private def oddPrimeFactors (a : ℕ) : Finset ℕ :=
  a.primeFactors.filter fun p ↦ Odd (a.factorization p)

private def sqPart (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2)

private lemma eq_sqPart_sq_mul_oddPrimeFactors {a : ℕ} (ha : a ≠ 0) :
    a = sqPart a ^ 2 * ∏ p ∈ oddPrimeFactors a, p := by
  classical
  have hfac := Nat.prod_factorization_pow_eq_self ha
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  conv_lhs => rw [← hfac]
  rw [sqPart, ← Finset.prod_pow, oddPrimeFactors, ← Finset.prod_filter_mul_prod_filter_not
    a.primeFactors (fun p ↦ Odd (a.factorization p))]
  have h1 : ∏ p ∈ a.primeFactors with Odd (a.factorization p), p ^ (a.factorization p) =
      (∏ p ∈ a.primeFactors with Odd (a.factorization p), (p ^ (a.factorization p / 2)) ^ 2) *
        ∏ p ∈ a.primeFactors with Odd (a.factorization p), p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hodd : Odd (a.factorization p) := (Finset.mem_filter.mp hp).2
    rw [← pow_mul, ← pow_succ]
    congr 1
    rcases hodd with ⟨k, hk⟩
    omega
  have h2 : ∏ p ∈ a.primeFactors with ¬Odd (a.factorization p), p ^ (a.factorization p) =
      ∏ p ∈ a.primeFactors with ¬Odd (a.factorization p), (p ^ (a.factorization p / 2)) ^ 2 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have heven : Even (a.factorization p) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hp).2
    rw [← pow_mul]
    congr 1
    rcases heven with ⟨k, hk⟩
    omega
  rw [h1, h2]
  have h3 := Finset.prod_filter_mul_prod_filter_not a.primeFactors
    (fun p ↦ Odd (a.factorization p)) (fun p ↦ (p ^ (a.factorization p / 2)) ^ 2)
  rw [← h3]
  ring

private lemma oddPrimeFactors_eq_iff_isSquare_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    oddPrimeFactors a = oddPrimeFactors b ↔ IsSquare (a * b) := by
  constructor
  · intro heq
    rw [eq_sqPart_sq_mul_oddPrimeFactors ha.ne', eq_sqPart_sq_mul_oddPrimeFactors hb.ne', heq]
    refine ⟨sqPart a * sqPart b * ∏ p ∈ oddPrimeFactors b, p, ?_⟩
    ring
  · rintro ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk; exact Nat.mul_ne_zero ha.ne' hb.ne' hk
    ext p
    simp only [oddPrimeFactors, Finset.mem_filter, Nat.mem_primeFactors]
    have hval : (a * b).factorization p = a.factorization p + b.factorization p :=
      Nat.factorization_mul ha.ne' hb.ne' |> fun h ↦ by simpa using Finsupp.ext_iff.mp h p
    have hvalk : (a * b).factorization p = 2 * k.factorization p := by
      rw [hk, Nat.factorization_mul hk_ne hk_ne]
      simp [two_mul]
    have hparity : Odd (a.factorization p) ↔ Odd (b.factorization p) := by
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    constructor
    · rintro ⟨⟨hp, _, _⟩, hodd⟩
      have hodd_b : Odd (b.factorization p) := hparity.mp hodd
      have hpos_b : b.factorization p ≠ 0 := by rcases hodd_b with ⟨m, hm⟩; omega
      exact ⟨⟨hp, hp.dvd_iff_one_le_factorization hb.ne' |>.mpr (Nat.one_le_iff_ne_zero.mpr hpos_b),
        hb.ne'⟩, hodd_b⟩
    · rintro ⟨⟨hp, _, _⟩, hodd⟩
      have hodd_a : Odd (a.factorization p) := hparity.mpr hodd
      have hpos_a : a.factorization p ≠ 0 := by rcases hodd_a with ⟨m, hm⟩; omega
      exact ⟨⟨hp, hp.dvd_iff_one_le_factorization ha.ne' |>.mpr (Nat.one_le_iff_ne_zero.mpr hpos_a),
        ha.ne'⟩, hodd_a⟩

/-- **Lemma 8 (`lemma:pairwise_dependence`, `arxiv.tex:365-367`; Kneser 1975)**: For positive
integers $a_1, \dots, a_n$, the real numbers $\sqrt{a_1}, \dots, \sqrt{a_n}$ are linearly
dependent over $\mathbb{Q}$ if and only if there exist $1 \le i < j \le n$ such that
$\frac{\sqrt{a_i}}{\sqrt{a_j}} \in \mathbb{Q}$. -/
theorem sqrt_linearDependent_iff_pairwise {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    ¬LinearIndependent ℚ (fun i ↦ Real.sqrt (a i : ℝ)) ↔
      ∃ i j : Fin n, i < j ∧ ∃ q : ℚ, (q : ℝ) = Real.sqrt (a i : ℝ) / Real.sqrt (a j : ℝ) := by
  classical
  constructor
  · intro hdep
    by_contra hno
    push Not at hno
    apply hdep
    let P : Finset ℕ := Finset.univ.biUnion fun i ↦ oddPrimeFactors (a i)
    have hP_prime : ∀ p ∈ P, p.Prime := by
      intro p hp
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hi).1
    have hliP := (besicovitch_sqrt_induction P hP_prime).2
    let idx : Fin n → P.powerset := fun i ↦
      ⟨oddPrimeFactors (a i), Finset.mem_powerset.mpr
        (Finset.subset_biUnion_of_mem (fun k ↦ oddPrimeFactors (a k)) (Finset.mem_univ i))⟩
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      by_contra hne
      have heq : oddPrimeFactors (a i) = oddPrimeFactors (a j) := congrArg Subtype.val hij
      have hsq : IsSquare (a i * a j) :=
        (oddPrimeFactors_eq_iff_isSquare_mul (ha i) (ha j)).mp heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨q, hq⟩ := (sqrt_div_mem_rat_iff_isSquare_mul (ha j)).mpr hsq
        exact hno i j hlt q hq
      · obtain ⟨q, hq⟩ := (sqrt_div_mem_rat_iff_isSquare_mul (ha i)).mpr
          (by rwa [mul_comm] at hsq)
        exact hno j i hgt q hq
    have hli_sub : LinearIndependent ℚ (fun i : Fin n ↦ sqrtProd (oddPrimeFactors (a i))) :=
      hliP.comp idx hidx_inj
    rw [Fintype.linearIndependent_iff] at hli_sub ⊢
    intro c hc i
    have hsqrt_eq : ∀ k : Fin n, Real.sqrt (a k : ℝ) =
        (sqPart (a k) : ℚ) • sqrtProd (oddPrimeFactors (a k)) := fun k ↦ by
      conv_lhs => rw [eq_sqPart_sq_mul_oddPrimeFactors (ha k).ne']
      rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _), Rat.smul_def, Rat.cast_natCast]
      rfl
    have hc' : ∑ k : Fin n, (c k * (sqPart (a k) : ℚ)) • sqrtProd (oddPrimeFactors (a k)) = 0 := by
      simpa only [hsqrt_eq, smul_smul] using hc
    have hmul0 := hli_sub (fun k ↦ c k * (sqPart (a k) : ℚ)) hc' i
    have hsq_ne : (sqPart (a i) : ℚ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (mul_eq_zero.mp hmul0).resolve_right hsq_ne
  · rintro ⟨i, j, hij, q, hq⟩ hli
    have hne : i ≠ j := ne_of_lt hij
    have hsb_ne : Real.sqrt (a j : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha j))).ne'
    have hrel : Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a j : ℝ) := by
      rw [hq, div_mul_cancel₀ _ hsb_ne]
    let c : Fin n → ℚ := fun k ↦ if k = i then 1 else if k = j then -q else 0
    have hsum : ∑ k : Fin n, c k • Real.sqrt (a k : ℝ) = 0 := by
      rw [Finset.sum_eq_add i j hne (fun k _ ⟨hki, hkj⟩ ↦ by simp [c, hki, hkj])
        (fun hi ↦ absurd (Finset.mem_univ i) hi) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [c, ↓reduceIte, hne.symm, one_smul, Rat.smul_def, Rat.cast_neg, hrel]
      ring
    have hi0 := Fintype.linearIndependent_iff.mp hli c hsum i
    simp [c] at hi0

/-! ### Corollary 2 (`cor:subsum`): Partition into one-dimensional subsums -/

/-- **Corollary 2 (`cor:subsum`, `arxiv.tex:369-384`)**: Let $a_1, \dots, a_n$ be positive
integers, $\delta_1, \dots, \delta_n \in \mathbb{Z}$, and let
$(\sqrt{a_{i_1}}, \dots, \sqrt{a_{i_\ell}})$ be a $\mathbb{Q}$-basis of
$\mathrm{span}_{\mathbb{Q}}(\sqrt{a_1}, \dots, \sqrt{a_n})$.
Then for every $1 \le i \le n$, there exists a unique $1 \le j \le \ell$ such that
$\sqrt{a_i} \in \mathbb{Q} \cdot \sqrt{a_{i_j}}$, and
$\sum_{i=1}^n \delta_i \sqrt{a_i} = 0$ if and only if every one-dimensional subsum
$\sum_{i : \sqrt{a_i} \in \mathbb{Q}\sqrt{a_{i_j}}} \delta_i \sqrt{a_i}$ vanishes. -/
theorem sqrt_subsum_decomposition {n l : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (δ : Fin n → ℤ) {idx : Fin l → Fin n}
    (hli : LinearIndependent ℚ (fun j ↦ Real.sqrt (a (idx j) : ℝ)))
    (hspan : Submodule.span ℚ (Set.range fun j ↦ Real.sqrt (a (idx j) : ℝ)) =
      Submodule.span ℚ (Set.range fun i ↦ Real.sqrt (a i : ℝ))) :
    (∀ i : Fin n, ∃! j : Fin l,
        ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a (idx j) : ℝ)) ∧
      (∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ) = 0 ↔
        ∀ j : Fin l,
          ∑ i ∈ @Finset.filter (Fin n) (fun i ↦
              ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a (idx j) : ℝ))
              (Classical.decPred _) Finset.univ,
            (δ i : ℝ) * Real.sqrt (a i : ℝ) = 0) := by
  classical
  have huniq : ∀ i : Fin n, ∃! j : Fin l,
      ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a (idx j) : ℝ) := by
    intro i
    -- Existence from Kneser (`sqrt_linearDependent_iff_pairwise`)
    have hex : ∃ j : Fin l, ∃ q : ℚ,
        Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a (idx j) : ℝ) := by
      let b : Fin (l + 1) → ℕ := Fin.cases (a i) (fun j ↦ a (idx j))
      have hb_pos : ∀ k, 0 < b k := Fin.cases (ha i) (fun j ↦ ha (idx j))
      have hdep : ¬LinearIndependent ℚ (fun k ↦ Real.sqrt (b k : ℝ)) := by
        intro hli'
        have hmem : Real.sqrt (a i : ℝ) ∈
            Submodule.span ℚ (Set.range fun j ↦ Real.sqrt (a (idx j) : ℝ)) := by
          rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        let d : Fin (l + 1) → ℚ := Fin.cases (-1) c
        have hsum : ∑ k : Fin (l + 1), d k • Real.sqrt (b k : ℝ) = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [d, b, Fin.cases_zero, Fin.cases_succ, neg_smul, one_smul, hc]
          ring
        have h0 := Fintype.linearIndependent_iff.mp hli' d hsum 0
        simp [d] at h0
      obtain ⟨k₁, k₂, hlt, q, hq⟩ := (sqrt_linearDependent_iff_pairwise hb_pos).mp hdep
      revert hlt hq
      refine Fin.cases (fun hk₂ hq ↦ ?_) (fun j₁ hj₁ hq ↦ ?_) k₁
      · obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hk₂)
        have hsb_ne : Real.sqrt (a (idx j₂) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha (idx j₂)))).ne'
        refine ⟨j₂, q, ?_⟩
        simp only [b, Fin.cases_zero, Fin.cases_succ] at hq
        rw [hq, div_mul_cancel₀ _ hsb_ne]
      · obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr
          (ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁.succ) hj₁))
        exfalso
        have hlt' : j₁ < j₂ := Fin.succ_lt_succ_iff.mp hj₁
        exact ((sqrt_linearDependent_iff_pairwise (fun j ↦ ha (idx j))).mpr
          ⟨j₁, j₂, hlt', q, by simpa [b] using hq⟩) hli
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
    by_contra hne
    obtain ⟨q₀, hq₀⟩ := hj₀
    obtain ⟨q, hq⟩ := hj
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, zero_mul] at hq
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha i))).ne' hq
    have hdiv : ((q₀ / q : ℚ) : ℝ) =
        Real.sqrt (a (idx j) : ℝ) / Real.sqrt (a (idx j₀) : ℝ) := by
      have hs0 : Real.sqrt (a (idx j₀) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha (idx j₀)))).ne'
      rw [Rat.cast_div]
      field_simp [Rat.cast_ne_zero.mpr hq_ne, hs0]
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((sqrt_linearDependent_iff_pairwise (fun k ↦ ha (idx k))).mpr
        ⟨j, j₀, hlt, q₀ / q, hdiv⟩) hli
    · have hdiv' : ((q / q₀ : ℚ) : ℝ) =
          Real.sqrt (a (idx j₀) : ℝ) / Real.sqrt (a (idx j) : ℝ) := by
        have hq₀_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, Rat.cast_zero, zero_mul] at hq₀
          exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha i))).ne' hq₀
        have hsj : Real.sqrt (a (idx j) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha (idx j)))).ne'
        rw [Rat.cast_div]
        field_simp [Rat.cast_ne_zero.mpr hq₀_ne, hsj]
        linarith
      exact ((sqrt_linearDependent_iff_pairwise (fun k ↦ ha (idx k))).mpr
        ⟨j₀, j, hgt, q / q₀, hdiv'⟩) hli
  refine ⟨huniq, ?_⟩
  let I : Fin l → Finset (Fin n) := fun j ↦
    @Finset.filter (Fin n) (fun i ↦
      ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a (idx j) : ℝ))
      (Classical.decPred _) Finset.univ
  have hpart : ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ) =
      ∑ j : Fin l, ∑ i ∈ I j, (δ i : ℝ) * Real.sqrt (a i : ℝ) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, I, Finset.mem_filter]
      exact (huniq i).exists
    · intro j₁ _ j₂ _ hne
      change Disjoint (I j₁) (I j₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((huniq i).unique (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2)
  have hcoeff : ∀ j : Fin l, ∃ c : ℚ,
      ∑ i ∈ I j, (δ i : ℝ) * Real.sqrt (a i : ℝ) = (c : ℝ) * Real.sqrt (a (idx j) : ℝ) := by
    intro j
    have hq_ex : ∀ i ∈ I j, ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a (idx j) : ℝ) :=
      fun i hi ↦ (Finset.mem_filter.mp hi).2
    choose q hq using hq_ex
    refine ⟨∑ i ∈ (I j).attach, (δ i.1 : ℚ) * q i.1 i.2, ?_⟩
    rw [Rat.cast_sum, Finset.sum_mul, ← Finset.sum_attach (I j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq i.1 i.2, Rat.cast_mul, Rat.cast_intCast]
    ring
  choose c hc using hcoeff
  rw [hpart]
  constructor
  · intro hsum j
    have hlin : ∑ k : Fin l, c k • Real.sqrt (a (idx k) : ℝ) = 0 := by
      simpa only [hc, Rat.smul_def] using hsum
    have hcj0 : c j = 0 := Fintype.linearIndependent_iff.mp hli c hlin j
    rw [hc j, hcj0, Rat.cast_zero, zero_mul]
  · intro hall
    exact Finset.sum_eq_zero fun j _ ↦ hall j

/-! ### Section 4.3 (`arxiv.tex:447-449`): One-dimensional variant identity -/

/-- **Section 4.3 identity (`arxiv.tex:447-449`)**: If $a_1, \dots, a_n$ are positive integers
whose square roots all lie in $\mathbb{Q} \cdot \sqrt{a_1}$, then every $a_i a_1$ is a perfect
square and $\sum_{i=1}^n \delta_i \sqrt{a_i} = 0 \iff \sum_{i=1}^n \delta_i \sqrt{a_i a_1} = 0$
(an exact integer sum). -/
theorem oneDim_ssr_mul_sqrt_eq_zero_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (δ : Fin n → ℤ)
    (h1dim : ∀ i : Fin n, ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a ⟨0, hn⟩ : ℝ)) :
    (∀ i : Fin n, IsSquare (a i * a ⟨0, hn⟩)) ∧
      (∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ) = 0 ↔
        ∑ i : Fin n, δ i * (Nat.sqrt (a i * a ⟨0, hn⟩) : ℤ) = 0) := by
  have hsq : ∀ i : Fin n, IsSquare (a i * a ⟨0, hn⟩) := fun i ↦ by
    obtain ⟨q, hq⟩ := h1dim i
    refine (sqrt_div_mem_rat_iff_isSquare_mul (ha ⟨0, hn⟩)).mp ⟨q, ?_⟩
    have hs0 : Real.sqrt (a ⟨0, hn⟩ : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha ⟨0, hn⟩))).ne'
    rw [hq, mul_div_cancel_right₀ _ hs0]
  refine ⟨hsq, ?_⟩
  have hs0 : Real.sqrt (a ⟨0, hn⟩ : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha ⟨0, hn⟩))).ne'
  have hmul : (∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)) * Real.sqrt (a ⟨0, hn⟩ : ℝ) =
      ((∑ i : Fin n, δ i * (Nat.sqrt (a i * a ⟨0, hn⟩) : ℤ) : ℤ) : ℝ) := by
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := hsq i
    have hnat : Nat.sqrt (a i * a ⟨0, hn⟩) = k := by
      rw [hk, Nat.sqrt_eq]
    rw [Int.cast_mul, Int.cast_natCast, hnat, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _),
      ← Nat.cast_mul, hk, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]
  constructor
  · intro h0
    rw [h0, zero_mul] at hmul
    exact Int.cast_eq_zero.mp hmul.symm
  · intro h0
    rw [h0, Int.cast_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hs0

/-! ### Straight-Line Program Algebraic Properties (`arxiv.tex:404, 415`) -/

/-- **Double-exponential size bound (`arxiv.tex:415`)**: Every integer computed by a valid
straight-line program of size $t$ satisfies $|b_t| \le 2^{2^t}$. -/
theorem IntSLP.eval_abs_le_two_pow_two_pow {P : IntSLP} (hP : P.IsValid) :
    |P.eval| ≤ (2 : ℤ) ^ (2 ^ P.size) := by
  have hregs : ∀ (l : List SLPInstr),
      (∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i) →
      ∀ (k : ℕ) (hk : k < (IntSLP.mk l).evalTable.length),
        |(IntSLP.mk l).evalTable[k]| ≤ (2 : ℤ) ^ (2 ^ k) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp
    | append_singleton l instr ih =>
      intro hval k hk
      have hval_l : ∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i := by
        intro i hi
        have h1 := hval i (by simp; omega)
        simpa [List.getElem_append_left hi] using h1
      have hih := ih hval_l
      have hlen_l : (IntSLP.mk l).evalTable.length = l.length + 1 :=
        (IntSLP.mk l).evalTable_length
      have hsnoc := IntSLP.evalTable_snoc l instr
      have hlen_all : (IntSLP.mk (l ++ [instr])).evalTable.length = l.length + 2 := by
        rw [(IntSLP.mk (l ++ [instr])).evalTable_length]
        simp
      by_cases hkl : k < (IntSLP.mk l).evalTable.length
      · have heq : (IntSLP.mk (l ++ [instr])).evalTable[k] = (IntSLP.mk l).evalTable[k] := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[k]? =
              ((IntSLP.mk l).evalTable)[k]? := by
            rw [hsnoc]; exact List.getElem?_append_left hkl
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkl] at h1
          exact Option.some.inj h1
        rw [heq]
        exact hih k hkl
      · have hk_eq : k = l.length + 1 := by omega
        subst hk_eq
        have hinstr := hval l.length (by simp)
        have hget : (l ++ [instr])[l.length]'(by simp) = instr := by simp
        rw [hget] at hinstr
        have hlhs_lt : instr.lhs < (IntSLP.mk l).evalTable.length := by omega
        have hrhs_lt : instr.rhs < (IntSLP.mk l).evalTable.length := by omega
        have heq_last : (IntSLP.mk (l ++ [instr])).evalTable[l.length + 1] =
            instr.op.evalInt ((IntSLP.mk l).evalTable[instr.lhs])
              ((IntSLP.mk l).evalTable[instr.rhs]) := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[l.length + 1]? =
              some (instr.op.evalInt ((IntSLP.mk l).evalTable.getD instr.lhs 0)
                ((IntSLP.mk l).evalTable.getD instr.rhs 0)) := by
            rw [hsnoc, List.getElem?_append_right (by omega), hlen_l, Nat.sub_self]
            rfl
          rw [List.getElem?_eq_getElem hk] at h1
          have h2 := Option.some.inj h1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlhs_lt,
            List.getElem?_eq_getElem hrhs_lt, Option.getD_some] at h2
          exact h2
        rw [heq_last]
        have ha := hih instr.lhs hlhs_lt
        have hb := hih instr.rhs hrhs_lt
        have ha' : |(IntSLP.mk l).evalTable[instr.lhs]| ≤ (2 : ℤ) ^ (2 ^ l.length) :=
          ha.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hinstr.1))
        have hb' : |(IntSLP.mk l).evalTable[instr.rhs]| ≤ (2 : ℤ) ^ (2 ^ l.length) :=
          hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hinstr.2))
        have hpow_mul : (2 : ℤ) ^ (2 ^ l.length) * (2 : ℤ) ^ (2 ^ l.length) =
            (2 : ℤ) ^ (2 ^ (l.length + 1)) := by
          rw [← pow_add, pow_succ, mul_two]
        have h2pow : (2 : ℤ) * (2 : ℤ) ^ (2 ^ l.length) ≤ (2 : ℤ) ^ (2 ^ (l.length + 1)) := by
          rw [← hpow_mul]
          have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ l.length) := by
            calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
              _ ≤ (2 : ℤ) ^ (2 ^ l.length) :=
                pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
          nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) (2 ^ l.length)]
        cases h_op : instr.op with
        | add =>
          simp only [SLPOp.evalInt_add]
          exact (abs_add_le _ _).trans (by linarith)
        | sub =>
          simp only [SLPOp.evalInt_sub]
          exact (abs_sub _ _).trans (by linarith)
        | mul =>
          simp only [SLPOp.evalInt_mul, abs_mul]
          rw [← hpow_mul]
          exact mul_le_mul ha' hb' (abs_nonneg _) (by positivity)
  rw [P.eval_eq_getElem_size]
  exact hregs P.steps hP P.size (by rw [P.evalTable_length]; omega)

/-- Shift an SLP instruction by an offset `off` (keeping register `0` fixed at `1`). -/
@[expose] def SLPInstr.shift (off : ℕ) (instr : SLPInstr) : SLPInstr :=
  ⟨instr.op, if instr.lhs = 0 then 0 else instr.lhs + off,
    if instr.rhs = 0 then 0 else instr.rhs + off⟩

/-- Shifting an instruction preserves its operation. -/
@[simp] theorem SLPInstr.shift_op (off : ℕ) (instr : SLPInstr) :
    (instr.shift off).op = instr.op := rfl

/-- Left register index of a shifted instruction. -/
@[simp] theorem SLPInstr.shift_lhs (off : ℕ) (instr : SLPInstr) :
    (instr.shift off).lhs = if instr.lhs = 0 then 0 else instr.lhs + off := rfl

/-- Right register index of a shifted instruction. -/
@[simp] theorem SLPInstr.shift_rhs (off : ℕ) (instr : SLPInstr) :
    (instr.shift off).rhs = if instr.rhs = 0 then 0 else instr.rhs + off := rfl

/-- Product of two integer straight-line programs (`arxiv.tex:404`): if `P` has size `s₁` and `Q`
has size `s₂`, `P.mul Q` has size `s₁ + s₂ + 1` and computes `P.eval * Q.eval`. -/
@[expose] def IntSLP.mul (P Q : IntSLP) : IntSLP :=
  ⟨P.steps ++ Q.steps.map (SLPInstr.shift P.size) ++
    [⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩]⟩

/-- Instruction list of the product SLP `P.mul Q`. -/
theorem IntSLP.mul_steps (P Q : IntSLP) :
    (P.mul Q).steps = P.steps ++ Q.steps.map (SLPInstr.shift P.size) ++
      [⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩] := rfl

/-- The size of `P.mul Q` is `P.size + Q.size + 1` (`arxiv.tex:404`). -/
theorem IntSLP.mul_size (P Q : IntSLP) : (P.mul Q).size = P.size + Q.size + 1 := by
  cases P with | mk sP =>
  cases Q with | mk sQ =>
  simp [IntSLP.mul]
  omega

/-- `P.mul Q` is valid whenever `P` and `Q` are valid. -/
theorem IntSLP.mul_isValid {P Q : IntSLP} (hP : P.IsValid) (hQ : Q.IsValid) :
    (P.mul Q).IsValid := by
  cases P with | mk sP =>
  cases Q with | mk sQ =>
  intro i hi
  dsimp only [IntSLP.mul] at hi ⊢
  have hi_len : i < sP.length + sQ.length + 1 := by
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    omega
  by_cases hi1 : i < sP.length
  · have hget : (sP ++ sQ.map (SLPInstr.shift (IntSLP.mk sP).size) ++
        [⟨.mul, (IntSLP.mk sP).size,
          if (IntSLP.mk sQ).size = 0 then 0
          else (IntSLP.mk sP).size + (IntSLP.mk sQ).size⟩])[i]'hi = sP[i]'hi1 := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
    rw [hget]
    exact hP i hi1
  · by_cases hi2 : i < sP.length + sQ.length
    · have hj : i - sP.length < sQ.length := by omega
      have hget : (sP ++ sQ.map (SLPInstr.shift (IntSLP.mk sP).size) ++
          [⟨.mul, (IntSLP.mk sP).size,
            if (IntSLP.mk sQ).size = 0 then 0
            else (IntSLP.mk sP).size + (IntSLP.mk sQ).size⟩])[i]'hi =
          (sQ[i - sP.length]'hj).shift (IntSLP.mk sP).size := by
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega), List.getElem_map]
      rw [hget]
      have hqj := hQ (i - sP.length) hj
      dsimp only at hqj
      simp only [SLPInstr.shift_lhs, SLPInstr.shift_rhs, IntSLP.size_mk]
      constructor <;> split_ifs <;> omega
    · have hi3 : i = sP.length + sQ.length := by omega
      have hget : (sP ++ sQ.map (SLPInstr.shift (IntSLP.mk sP).size) ++
          [⟨.mul, (IntSLP.mk sP).size,
            if (IntSLP.mk sQ).size = 0 then 0
            else (IntSLP.mk sP).size + (IntSLP.mk sQ).size⟩])[i]'hi =
          ⟨.mul, (IntSLP.mk sP).size,
            if (IntSLP.mk sQ).size = 0 then 0
            else (IntSLP.mk sP).size + (IntSLP.mk sQ).size⟩ := by
        rw [List.getElem_append_right (by simp; omega)]
        simp [hi3]
      rw [hget]
      simp only [IntSLP.size_mk]
      constructor
      · omega
      · by_cases hQ0 : sQ.length = 0 <;> simp [hQ0]
        omega

/-- `P.mul Q` computes `P.eval * Q.eval`. -/
theorem IntSLP.mul_eval {P Q : IntSLP} (_hP : P.IsValid) (hQ : Q.IsValid) :
    (P.mul Q).eval = P.eval * Q.eval := by
  cases P with | mk sP =>
  cases Q with | mk sQ =>
  let P : IntSLP := ⟨sP⟩
  let Q : IntSLP := ⟨sQ⟩
  have hPsize : P.size = sP.length := rfl
  have hQsize : Q.size = sQ.length := rfl
  -- Prove that appending shifted `Q` computes `Q`'s registers at shifted indices.
  have hshift_table : ∀ (l : List SLPInstr),
      (∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i) →
      let base := P.evalTable
      let ext := (IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable
      ext.length = P.size + l.length + 1 ∧
        (∀ k, k ≤ P.size → ext[k]? = base[k]?) ∧
        (∀ k, k ≤ l.length →
          ext[if k = 0 then 0 else k + P.size]? = (IntSLP.mk l).evalTable[k]?) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simpa using P.evalTable_length, fun _ _ ↦ by simp [P], fun k hk ↦ ?_⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp only [↓reduceIte, List.map_nil, List.append_nil]
      rw [show (IntSLP.mk sP) = P from rfl, P.evalTable_zero]
      rfl
    | append_singleton l instr ih =>
      intro hval
      have hval_l : ∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i := fun i hi ↦ by
        have h1 := hval i (by simp; omega)
        simpa [List.getElem_append_left hi] using h1
      obtain ⟨hlen, hbase, hq⟩ := ih hval_l
      have hinstr := hval l.length (by simp)
      have hget : (l ++ [instr])[l.length]'(by simp) = instr := by simp
      rw [hget] at hinstr
      have hsnoc_ext :
          (IntSLP.mk (sP ++ (l ++ [instr]).map (SLPInstr.shift P.size))).evalTable =
            (IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable ++
              [(instr.shift P.size).op.evalInt
                ((IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable.getD
                  (instr.shift P.size).lhs 0)
                ((IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable.getD
                  (instr.shift P.size).rhs 0)] := by
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        exact IntSLP.evalTable_snoc _ _
      have hsnoc_q := IntSLP.evalTable_snoc l instr
      have hlhs_eq :
          (IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable.getD
              (instr.shift P.size).lhs 0 =
            (IntSLP.mk l).evalTable.getD instr.lhs 0 := by
        simp only [List.getD_eq_getElem?_getD, SLPInstr.shift_lhs]
        rw [hq instr.lhs hinstr.1]
      have hrhs_eq :
          (IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable.getD
              (instr.shift P.size).rhs 0 =
            (IntSLP.mk l).evalTable.getD instr.rhs 0 := by
        simp only [List.getD_eq_getElem?_getD, SLPInstr.shift_rhs]
        rw [hq instr.rhs hinstr.2]
      refine ⟨by rw [hsnoc_ext, List.length_append, List.length_singleton, hlen, List.length_append,
          List.length_singleton]; omega, ?_, ?_⟩
      · intro k hk
        rw [hsnoc_ext, List.getElem?_append_left (by omega)]
        exact hbase k hk
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hkl : k ≤ l.length
        · have hidx_lt : (if k = 0 then 0 else k + P.size) <
              (IntSLP.mk (sP ++ l.map (SLPInstr.shift P.size))).evalTable.length := by
            rw [hlen]; split_ifs <;> omega
          have hq_lt : k < (IntSLP.mk l).evalTable.length := by
            rw [(IntSLP.mk l).evalTable_length]; simp; omega
          rw [hsnoc_ext, List.getElem?_append_left hidx_lt, hq k hkl,
            hsnoc_q, List.getElem?_append_left hq_lt]
        · have hk_eq : k = l.length + 1 := by omega
          subst hk_eq
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [hsnoc_ext, List.getElem?_append_right (by omega), hlen,
            show l.length + 1 + P.size - (P.size + l.length + 1) = 0 by omega,
            hsnoc_q, List.getElem?_append_right (by rw [(IntSLP.mk l).evalTable_length]; simp),
            (IntSLP.mk l).evalTable_length]
          simp only [IntSLP.size_mk, Nat.sub_self, List.getElem?_cons_zero]
          rw [hlhs_eq, hrhs_eq]
          rfl
  obtain ⟨hlen, hbase, hq⟩ := hshift_table sQ hQ
  let lastInstr : SLPInstr := ⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩
  have hsnoc := IntSLP.evalTable_snoc (sP ++ sQ.map (SLPInstr.shift P.size)) lastInstr
  have hmul_eq : P.mul Q = IntSLP.mk
      ((sP ++ sQ.map (SLPInstr.shift P.size)) ++ [lastInstr]) := rfl
  change (P.mul Q).eval = P.eval * Q.eval
  rw [hmul_eq, IntSLP.eval_eq_getElem_size]
  have hlen_full : (IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++
      [lastInstr])).evalTable.length = P.size + Q.size + 2 := by
    rw [hsnoc, List.length_append, List.length_singleton, hlen, hQsize]
  have hsize_full : (IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++
      [lastInstr])).size = P.size + Q.size + 1 := by
    simp [hPsize, hQsize]; omega
  have hget_last :
      ((IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++
        [lastInstr])).evalTable)[P.size + Q.size + 1]? =
      some (P.eval * Q.eval) := by
    rw [hsnoc, List.getElem?_append_right (by rw [hlen, hQsize]), hlen, hQsize, Nat.sub_self,
      List.getElem?_cons_zero]
    dsimp only [lastInstr]
    rw [SLPOp.evalInt_mul]
    congr 1
    have h1 : (IntSLP.mk (sP ++ sQ.map (SLPInstr.shift P.size))).evalTable.getD P.size 0 =
        P.eval := by
      rw [List.getD_eq_getElem?_getD, hbase P.size le_rfl, P.eval_eq_getElem_size,
        List.getElem?_eq_getElem (by rw [P.evalTable_length]; omega), Option.getD_some]
    have h2 : (IntSLP.mk (sP ++ sQ.map (SLPInstr.shift P.size))).evalTable.getD
        (if Q.size = 0 then 0 else P.size + Q.size) 0 = Q.eval := by
      rw [List.getD_eq_getElem?_getD]
      have hqQ := hq Q.size (by rw [hQsize])
      have hcomm : (if Q.size = 0 then 0 else P.size + Q.size) =
          (if Q.size = 0 then 0 else Q.size + P.size) := by
        split_ifs <;> omega
      rw [hcomm, hqQ, show (IntSLP.mk sQ) = Q from rfl, Q.eval_eq_getElem_size,
        List.getElem?_eq_getElem (by rw [Q.evalTable_length]; omega), Option.getD_some]
    rw [h1, h2]
  have hlt : P.size + Q.size + 1 <
      (IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++ [lastInstr])).evalTable.length := by
    rw [hlen_full]; omega
  rw [List.getElem?_eq_getElem hlt] at hget_last
  have hidx_eq :
      (IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++ [lastInstr])).evalTable[
        (IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++ [lastInstr])).size]'(by
          rw [IntSLP.evalTable_length]; omega) =
      (IntSLP.mk ((sP ++ sQ.map (SLPInstr.shift P.size)) ++ [lastInstr])).evalTable[
        P.size + Q.size + 1]'hlt := by
    congr 1
  rw [hidx_eq]
  exact Option.some.inj hget_last

/-- Modular evaluation of an SLP agrees with `(P.eval % m)` for any modulus `m > 0`. -/
theorem IntSLP.evalMod_eq_emod {P : IntSLP} (hP : P.IsValid) {m : ℕ} (hm : 0 < m) :
    (P.evalMod m : ℤ) = P.eval % (m : ℤ) := by
  have htable : ∀ (l : List SLPInstr),
      (∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i) →
      ((IntSLP.mk l).evalModTable m).length = l.length + 1 ∧
        ∀ (k : ℕ) (hk : k < (IntSLP.mk l).evalTable.length),
          ((IntSLP.mk l).evalModTable m)[k]?.map Nat.cast =
            some (((IntSLP.mk l).evalTable[k]) % (m : ℤ)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simp, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp
    | append_singleton l instr ih =>
      intro hval
      have hval_l : ∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i := fun i hi ↦ by
        have h1 := hval i (by simp; omega)
        simpa [List.getElem_append_left hi] using h1
      obtain ⟨hlenM, hih⟩ := ih hval_l
      have hinstr := hval l.length (by simp)
      have hget : (l ++ [instr])[l.length]'(by simp) = instr := by simp
      rw [hget] at hinstr
      have hsnocM := IntSLP.evalModTable_snoc l instr m
      have hsnocE := IntSLP.evalTable_snoc l instr
      refine ⟨by rw [hsnocM, List.length_append, List.length_singleton, hlenM, List.length_append,
        List.length_singleton], fun k hk ↦ ?_⟩
      have hlenE := (IntSLP.mk l).evalTable_length
      by_cases hkl : k < (IntSLP.mk l).evalTable.length
      · have hklM : k < ((IntSLP.mk l).evalModTable m).length := by
          rw [hlenM]; rw [hlenE] at hkl; simpa using hkl
        have heqE : (IntSLP.mk (l ++ [instr])).evalTable[k] = (IntSLP.mk l).evalTable[k] := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[k]? =
              ((IntSLP.mk l).evalTable)[k]? := by
            rw [hsnocE]; exact List.getElem?_append_left hkl
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkl] at h1
          exact Option.some.inj h1
        rw [hsnocM, List.getElem?_append_left hklM, heqE]
        exact hih k hkl
      · have hk_eq : k = l.length + 1 := by
          have := (IntSLP.mk (l ++ [instr])).evalTable_length
          simp at this hlenE
          omega
        subst hk_eq
        have hlhs_lt : instr.lhs < (IntSLP.mk l).evalTable.length := by
          rw [hlenE]; simp; omega
        have hrhs_lt : instr.rhs < (IntSLP.mk l).evalTable.length := by
          rw [hlenE]; simp; omega
        have hlhs_m : ((IntSLP.mk l).evalModTable m).getD instr.lhs 0 =
            (((IntSLP.mk l).evalTable[instr.lhs]) % (m : ℤ)).toNat := by
          have h1 := hih instr.lhs hlhs_lt
          have hltM : instr.lhs < ((IntSLP.mk l).evalModTable m).length := by omega
          rw [List.getElem?_eq_getElem hltM] at h1
          have h2 : (((IntSLP.mk l).evalModTable m)[instr.lhs] : ℤ) =
              ((IntSLP.mk l).evalTable[instr.lhs]) % (m : ℤ) := by simpa using h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltM, Option.getD_some, ← h2]
          simp
        have hrhs_m : ((IntSLP.mk l).evalModTable m).getD instr.rhs 0 =
            (((IntSLP.mk l).evalTable[instr.rhs]) % (m : ℤ)).toNat := by
          have h1 := hih instr.rhs hrhs_lt
          have hltM : instr.rhs < ((IntSLP.mk l).evalModTable m).length := by omega
          rw [List.getElem?_eq_getElem hltM] at h1
          have h2 : (((IntSLP.mk l).evalModTable m)[instr.rhs] : ℤ) =
              ((IntSLP.mk l).evalTable[instr.rhs]) % (m : ℤ) := by simpa using h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltM, Option.getD_some, ← h2]
          simp
        have heq_lastE : (IntSLP.mk (l ++ [instr])).evalTable[l.length + 1] =
            instr.op.evalInt ((IntSLP.mk l).evalTable[instr.lhs])
              ((IntSLP.mk l).evalTable[instr.rhs]) := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[l.length + 1]? =
              some (instr.op.evalInt ((IntSLP.mk l).evalTable.getD instr.lhs 0)
                ((IntSLP.mk l).evalTable.getD instr.rhs 0)) := by
            rw [hsnocE, List.getElem?_append_right (by rw [hlenE]; simp), hlenE]
            simp
          rw [List.getElem?_eq_getElem hk] at h1
          have h2 := Option.some.inj h1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlhs_lt,
            List.getElem?_eq_getElem hrhs_lt, Option.getD_some] at h2
          exact h2
        rw [hsnocM, List.getElem?_append_right (by rw [hlenM]), hlenM, Nat.sub_self,
          List.getElem?_cons_zero, Option.map_some, heq_lastE]
        congr 1
        set x : ℤ := (IntSLP.mk l).evalTable[instr.lhs]
        set y : ℤ := (IntSLP.mk l).evalTable[instr.rhs]
        have hxnn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (Nat.cast_ne_zero.mpr hm.ne')
        have hynn : 0 ≤ y % (m : ℤ) := Int.emod_nonneg y (Nat.cast_ne_zero.mpr hm.ne')
        have hylt : (y % (m : ℤ)).toNat < m := by
          have h1 := Int.emod_lt_of_pos y (Nat.cast_pos.mpr hm)
          omega
        rw [hlhs_m, hrhs_m]
        cases instr.op with
        | add =>
          simp only [SLPOp.evalMod_add, SLPOp.evalInt_add]
          rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn,
            Int.add_emod_emod, Int.emod_add_emod]
        | sub =>
          simp only [SLPOp.evalMod_sub, SLPOp.evalInt_sub]
          rw [Nat.mod_eq_of_lt hylt, Int.natCast_emod, Nat.cast_add,
            Nat.cast_sub (le_of_lt hylt), Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn]
          have : (x % (m : ℤ) + ((m : ℤ) - y % (m : ℤ))) % (m : ℤ) =
              ((x % (m : ℤ) - y % (m : ℤ)) + (m : ℤ)) % (m : ℤ) := by ring_nf
          rw [this, Int.add_emod_right, Int.sub_emod_emod, Int.emod_sub_emod]
        | mul =>
          simp only [SLPOp.evalMod_mul, SLPOp.evalInt_mul]
          rw [Int.natCast_emod, Nat.cast_mul, Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn,
            ← Int.mul_emod]
  obtain ⟨_, hih⟩ := htable P.steps hP
  have h1 := hih P.size (by rw [P.evalTable_length]; omega)
  have hltM : P.size < (P.evalModTable m).length := by rw [P.evalModTable_length]; omega
  rw [List.getElem?_eq_getElem hltM, Option.map_some, Option.some.injEq] at h1
  rw [P.evalMod_eq_getElem_size m, P.eval_eq_getElem_size, h1]

end Papers.arxiv_2304_13605
