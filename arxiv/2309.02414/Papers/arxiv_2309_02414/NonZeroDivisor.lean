module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02414.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Regular.Basic

/-!
# Non-Zero-Divisor Lemma and Example 2.11

This module formalizes Lemma 2.10 (`NZDOnSModuloJLemma`) and Example 2.11 of Shuai Wei,
*Cohen-Macaulay Weighted Chordal Graphs* (`arXiv:2309.02414`):

- `lemma210Ideal`: the ideal
  `J = (I₁ X₁, …, Iₖ Xₖ, {Xᵢ^{mᵢⱼ} Xⱼ^{mᵢⱼ}}_{1 ≤ i < j ≤ n}) ⊆ R[X₁, …, Xₙ]`.
- `mem_lemma210Ideal_of_mul_sum_X_mem` and `isRegular_sum_X_quotient_lemma210Ideal`:
  `∑ i, X i` is a non-zero-divisor on `R[X₁, …, Xₙ] / J` (valid over any commutative ring `R`,
  without needing Noetherianity).
- `example_2_11_decomposition`: the ideal decomposition chain of Example 2.11 in
  `K[Y][X₁, X₂, X₃]`, together with regularity of `X₁ + X₂ + X₃` modulo `J`.
-/

namespace Papers.arxiv_2309_02414

public section

open MvPolynomial

/-! ### Monomial-graded coefficient ideals -/

private def monomialCoeffIdeal {R : Type*} [CommRing R] {n : ℕ}
    (c : (Fin n →₀ ℕ) → Ideal R) (hc : ∀ e₁ e₂, (∀ i, e₁ i ≤ e₂ i) → c e₁ ≤ c e₂) :
    Ideal (MvPolynomial (Fin n) R) where
  carrier := {f | ∀ e : Fin n →₀ ℕ, f.coeff e ∈ c e}
  add_mem' ha hb e := by
    change lcoeff R e (_ + _) ∈ c e; rw [map_add]; exact (c e).add_mem (ha e) (hb e)
  zero_mem' e := by change lcoeff R e 0 ∈ c e; rw [map_zero]; exact (c e).zero_mem
  smul_mem' p f hf e := by
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun x hx ↦ Ideal.mul_mem_left (c e) (p.coeff x.1) (hc x.2 e (fun i ↦ ?_)
      (hf x.2))
    have := congr_arg (fun g : Fin n →₀ ℕ ↦ g i) (Finset.mem_antidiagonal.mp hx)
    simp only [Finsupp.coe_add, Pi.add_apply] at this; omega

private theorem mem_monomialCoeffIdeal_iff {R : Type*} [CommRing R] {n : ℕ}
    {c : (Fin n →₀ ℕ) → Ideal R} {hc : ∀ e₁ e₂, (∀ i, e₁ i ≤ e₂ i) → c e₁ ≤ c e₂}
    {f : MvPolynomial (Fin n) R} :
    f ∈ monomialCoeffIdeal c hc ↔ ∀ e : Fin n →₀ ℕ, f.coeff e ∈ c e := by rfl

/-! ### Lemma 2.10 (`NZDOnSModuloJLemma`) -/

/-- The ideal `J = (I₁ X₁, …, Iₖ Xₖ, {Xᵢ^{mᵢⱼ} Xⱼ^{mᵢⱼ}}_{i < j})` of `R[X₁, …, Xₙ]` from
Lemma 2.10 (`NZDOnSModuloJLemma`). -/
noncomputable def lemma210Ideal {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) : Ideal (MvPolynomial (Fin n) R) :=
  (⨆ j : Fin k, Ideal.map MvPolynomial.C (I j) * Ideal.span {X ⟨j.1, j.2.trans hk⟩}) ⊔
    Ideal.span {f | ∃ i j : Fin n, i < j ∧ f = X i ^ m i j * X j ^ m i j}

/-- Definitional unfolding of `lemma210Ideal`. -/
theorem lemma210Ideal_def {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) :
    lemma210Ideal hk I m =
      (⨆ j : Fin k, Ideal.map MvPolynomial.C (I j) * Ideal.span {X ⟨j.1, j.2.trans hk⟩}) ⊔
        Ideal.span {f | ∃ i j : Fin n, i < j ∧ f = X i ^ m i j * X j ^ m i j} := by rfl

private noncomputable def coeffIdeal {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) (e : Fin n →₀ ℕ) : Ideal R := by
  classical
  exact if ∃ i j : Fin n, i < j ∧ m i j ≤ e i ∧ m i j ≤ e j then ⊤
    else ⨆ (j : Fin k) (_ : 1 ≤ e ⟨j.1, j.2.trans hk⟩), I j

private theorem coeffIdeal_mono {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) :
    ∀ e₁ e₂ : Fin n →₀ ℕ, (∀ i, e₁ i ≤ e₂ i) → coeffIdeal hk I m e₁ ≤ coeffIdeal hk I m e₂ := by
  classical
  intro e₁ e₂ hle; unfold coeffIdeal; split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · obtain ⟨i, j, hij, hi, hj⟩ := h₁
    exact (h₂ ⟨i, j, hij, hi.trans (hle i), hj.trans (hle j)⟩).elim
  · exact le_top
  · exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hj.trans (hle ⟨j.1, j.2.trans hk⟩)) le_rfl

private theorem lemma210Ideal_eq_monomialCoeffIdeal {R : Type*} [CommRing R] {n k : ℕ}
    (hk : k < n) (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) :
    lemma210Ideal hk I m =
      monomialCoeffIdeal (coeffIdeal hk I m) (coeffIdeal_mono hk I m) := by
  classical
  refine le_antisymm (sup_le (iSup_le fun j ↦ ?_) (Ideal.span_le.mpr ?_)) (fun f hf ↦ ?_)
  · rw [Ideal.map, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ⟨r, hr, rfl⟩, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb; subst hb
    rw [SetLike.mem_coe, mem_monomialCoeffIdeal_iff]; intro e; dsimp only
    rw [X, C_mul_monomial, mul_one, coeff_monomial]; split_ifs with he
    · unfold coeffIdeal; split_ifs
      · trivial
      · exact Ideal.mem_iSup_of_mem j
          (Ideal.mem_iSup_of_mem (by rw [← he, Finsupp.single_eq_same]) hr)
    · exact (coeffIdeal hk I m e).zero_mem
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, mem_monomialCoeffIdeal_iff]; intro e
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
    split_ifs with he
    · unfold coeffIdeal
      have hcond : ∃ i' j' : Fin n, i' < j' ∧ m i' j' ≤ e i' ∧ m i' j' ≤ e j' :=
        ⟨i, j, hij, by rw [← he, Finsupp.add_apply, Finsupp.single_eq_same]; omega,
          by rw [← he, Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩
      simp only [hcond, ↓reduceIte]; trivial
    · exact (coeffIdeal hk I m e).zero_mem
  · rw [mem_monomialCoeffIdeal_iff] at hf; rw [f.as_sum]
    refine Ideal.sum_mem _ fun e _ ↦ ?_
    have hce := hf e; unfold coeffIdeal at hce
    split_ifs at hce with hpair
    · obtain ⟨i, j, hij, hi, hj⟩ := hpair
      let d : Fin n →₀ ℕ := Finsupp.single i (m i j) + Finsupp.single j (m i j)
      have hd_le : d ≤ e := fun t ↦ by
        simp only [d, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hti : i = t
        · subst hti; simp [hij.ne', hi]
        · by_cases htj : j = t
          · subst htj; simp [hti, hj]
          · simp [hti, htj]
      rw [show monomial e (f.coeff e) = monomial (e - d) (f.coeff e) *
          ((X i : MvPolynomial (Fin n) R) ^ m i j * X j ^ m i j) by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial,
          mul_one, mul_one, tsub_add_cancel_of_le hd_le]]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span ⟨i, j, hij, rfl⟩))
    · let S : Ideal R :=
        { carrier := {r : R | monomial e r ∈ lemma210Ideal hk I m}
          add_mem' := fun {a b} ha hb ↦ by
            change monomial e (a + b) ∈ lemma210Ideal hk I m
            rw [map_add]; exact (lemma210Ideal hk I m).add_mem ha hb
          zero_mem' := by
            change monomial e 0 ∈ lemma210Ideal hk I m
            rw [map_zero]; exact (lemma210Ideal hk I m).zero_mem
          smul_mem' := fun a r hr ↦ by
            change monomial e (a * r) ∈ lemma210Ideal hk I m
            rw [← C_mul_monomial]; exact Ideal.mul_mem_left _ _ hr }
      have hleS : (⨆ (j : Fin k) (_ : 1 ≤ e ⟨j.1, j.2.trans hk⟩), I j) ≤ S := by
        refine iSup₂_le fun j hj r hr ↦ ?_
        change monomial e r ∈ lemma210Ideal hk I m
        let j' : Fin n := ⟨j.1, j.2.trans hk⟩
        have hle : Finsupp.single j' 1 ≤ e := fun t ↦ by
          simp only [Finsupp.single_apply]; split_ifs with h
          · subst h; exact hj
          · exact Nat.zero_le _
        rw [show monomial e r = monomial (e - Finsupp.single j' 1) (1 : R) * (C r * X j') by
          rw [X, C_mul_monomial, mul_one, monomial_mul_monomial, one_mul,
            tsub_add_cancel_of_le hle]]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.mem_iSup_of_mem j
          (Ideal.mul_mem_mul (Ideal.mem_map_of_mem C hr) (Ideal.subset_span rfl))))
      exact hleS hce

private noncomputable def pieceCoeff {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (T : Finset (Fin k)) (d : Fin n → ℕ) (e : Fin n →₀ ℕ) : Ideal R := by
  classical
  exact if (∃ j : Fin k, j ∉ T ∧ 1 ≤ e ⟨j.1, j.2.trans hk⟩) ∨
      (∃ i : Fin n, 0 < d i ∧ d i ≤ e i) then ⊤
    else ⨆ j ∈ T, I j

private theorem pieceCoeff_mono {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (T : Finset (Fin k)) (d : Fin n → ℕ) :
    ∀ e₁ e₂ : Fin n →₀ ℕ, (∀ i, e₁ i ≤ e₂ i) →
      pieceCoeff hk I T d e₁ ≤ pieceCoeff hk I T d e₂ := by
  classical
  intro e₁ e₂ hle; unfold pieceCoeff
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exfalso; rcases h₁ with ⟨j, hjT, hj⟩ | ⟨i, hdi, hi⟩
    · exact h₂ (Or.inl ⟨j, hjT, hj.trans (hle ⟨j.1, j.2.trans hk⟩)⟩)
    · exact h₂ (Or.inr ⟨i, hdi, hi.trans (hle i)⟩)
  · exact le_top
  · exact le_rfl

private noncomputable def pieceIdeal {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (T : Finset (Fin k)) (d : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  monomialCoeffIdeal (pieceCoeff hk I T d) (pieceCoeff_mono hk I T d)

private theorem pieceCoeff_le_of_ne_ell {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (T : Finset (Fin k)) (d : Fin n → ℕ) (ℓ : Fin n)
    (hℓT : ∀ j : Fin k, ⟨j.1, j.2.trans hk⟩ = ℓ → j ∈ T) (hℓd : d ℓ = 0)
    {e₁ e₂ : Fin n →₀ ℕ} (hle : ∀ t : Fin n, t ≠ ℓ → e₁ t ≤ e₂ t) :
    pieceCoeff hk I T d e₁ ≤ pieceCoeff hk I T d e₂ := by
  classical
  unfold pieceCoeff; split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exfalso; rcases h₁ with ⟨j, hjT, hj⟩ | ⟨t, hdt, ht⟩
    · exact h₂ (Or.inl ⟨j, hjT, hj.trans (hle _ fun h ↦ hjT (hℓT j h))⟩)
    · exact h₂ (Or.inr ⟨t, hdt, ht.trans (hle t fun h ↦ by subst h; omega)⟩)
  · exact le_top
  · exact le_rfl

private theorem mem_pieceIdeal_of_mul_sum_X_mem {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (T : Finset (Fin k)) (d : Fin n → ℕ) (ℓ : Fin n)
    (hℓT : ∀ j : Fin k, ⟨j.1, j.2.trans hk⟩ = ℓ → j ∈ T) (hℓd : d ℓ = 0)
    {f : MvPolynomial (Fin n) R}
    (hf : f * (∑ i : Fin n, X i) ∈ pieceIdeal hk I T d) :
    f ∈ pieceIdeal hk I T d := by
  classical
  by_contra hnot
  rw [pieceIdeal, mem_monomialCoeffIdeal_iff] at hnot
  push Not at hnot; obtain ⟨e₀, he₀⟩ := hnot
  let S : Finset (Fin n →₀ ℕ) := f.support.filter (fun e ↦ f.coeff e ∉ pieceCoeff hk I T d e)
  have hSne : S.Nonempty := ⟨e₀, Finset.mem_filter.mpr
    ⟨by rw [mem_support_iff]; intro h0; exact he₀ (h0 ▸ (pieceCoeff hk I T d e₀).zero_mem), he₀⟩⟩
  obtain ⟨e, heS, hmax⟩ := Finset.exists_max_image S (fun e ↦ e ℓ) hSne
  have he_not : f.coeff e ∉ pieceCoeff hk I T d e := (Finset.mem_filter.mp heS).2
  have hgt : ∀ e' : Fin n →₀ ℕ, e ℓ < e' ℓ → f.coeff e' ∈ pieceCoeff hk I T d e' := by
    intro e' hlt; by_contra hbad
    have he'S : e' ∈ S := Finset.mem_filter.mpr
      ⟨by rw [mem_support_iff]; intro h0; exact hbad (h0 ▸ (pieceCoeff hk I T d e').zero_mem), hbad⟩
    have := hmax e' he'S; omega
  have hmul_mem : (f * ∑ i : Fin n, X i).coeff (e + Finsupp.single ℓ 1) ∈
      pieceCoeff hk I T d e :=
    pieceCoeff_le_of_ne_ell hk I T d ℓ hℓT hℓd
      (fun t ht ↦ by simp [Finsupp.single_eq_of_ne ht]) (hf (e + Finsupp.single ℓ 1))
  have hexpand : (f * ∑ i : Fin n, X i).coeff (e + Finsupp.single ℓ 1) =
      f.coeff e + ∑ i ∈ Finset.univ.erase ℓ, (f * X i).coeff (e + Finsupp.single ℓ 1) := by
    rw [Finset.mul_sum, coeff_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), coeff_mul_X]
  rw [hexpand] at hmul_mem
  have hrest_mem : (∑ i ∈ Finset.univ.erase ℓ, (f * X i).coeff (e + Finsupp.single ℓ 1)) ∈
      pieceCoeff hk I T d e := by
    refine Ideal.sum_mem _ fun i hi ↦ ?_
    have hiℓ : i ≠ ℓ := (Finset.mem_erase.mp hi).1
    rw [coeff_mul_X']; split_ifs with hmem
    · let e' : Fin n →₀ ℕ := e + Finsupp.single ℓ 1 - Finsupp.single i 1
      have hlt : e ℓ < e' ℓ := by
        simp only [e', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hiℓ.symm, tsub_zero]; omega
      exact pieceCoeff_le_of_ne_ell hk I T d ℓ hℓT hℓd
        (fun t ht ↦ by
          simp only [e', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne ht,
            add_zero]
          exact Nat.sub_le _ _)
        (hgt e' hlt)
    · exact (pieceCoeff hk I T d e).zero_mem
  exact he_not ((Ideal.add_mem_iff_left _ hrest_mem).mp hmul_mem)

/-- Lemma 2.10 (`NZDOnSModuloJLemma`), ideal-membership form: if `f * (∑ i, X i) ∈ J`, then
`f ∈ J`. Holds over any commutative ring `R`. -/
theorem mem_lemma210Ideal_of_mul_sum_X_mem {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) {f : MvPolynomial (Fin n) R}
    (hf : f * (∑ i : Fin n, X i) ∈ lemma210Ideal hk I m) :
    f ∈ lemma210Ideal hk I m := by
  classical
  by_cases hpos : ∀ i j : Fin n, i < j → 0 < m i j
  · rw [lemma210Ideal_eq_monomialCoeffIdeal, mem_monomialCoeffIdeal_iff]; intro e
    by_cases hpair : ∃ i j : Fin n, i < j ∧ m i j ≤ e i ∧ m i j ≤ e j
    · unfold coeffIdeal; simp only [hpair, ↓reduceIte]; trivial
    · let T : Finset (Fin k) :=
        Finset.univ.filter (fun j : Fin k ↦ 1 ≤ e ⟨j.1, j.2.trans hk⟩)
      let A : Finset (Fin n) :=
        Finset.univ.filter (fun i : Fin n ↦ ∀ j : Fin k, ⟨j.1, j.2.trans hk⟩ = i → j ∈ T)
      have hAne : A.Nonempty := ⟨⟨k, hk⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j hj ↦ by have : j.1 = k := congr_arg Fin.val hj; omega⟩⟩
      obtain ⟨ℓ, hℓA, hℓmax⟩ := Finset.exists_max_image A (fun i ↦ e i) hAne
      let d : Fin n → ℕ := fun i ↦ if i ∈ A ∧ i ≠ ℓ then e i + 1 else 0
      have hℓT : ∀ j : Fin k, ⟨j.1, j.2.trans hk⟩ = ℓ → j ∈ T := (Finset.mem_filter.mp hℓA).2
      have hℓd : d ℓ = 0 := by simp [d]
      have hJ_le : lemma210Ideal hk I m ≤ pieceIdeal hk I T d := by
        rw [lemma210Ideal_eq_monomialCoeffIdeal]
        intro g hg u
        have hcu : coeffIdeal hk I m u ≤ pieceCoeff hk I T d u := by
          unfold coeffIdeal pieceCoeff
          split_ifs with hu hp hp
          · exact le_rfl
          · exfalso; obtain ⟨i, j, hij, hui, huj⟩ := hu
            have hmij : 0 < m i j := hpos i j hij
            by_cases hiA : i ∈ A
            · by_cases hjA : j ∈ A
              · have hnotboth : e i < m i j ∨ e j < m i j := by
                  by_contra h; push Not at h; exact hpair ⟨i, j, hij, h.1, h.2⟩
                by_cases hiℓ : i = ℓ
                · have hjℓ : j ≠ ℓ := by rw [← hiℓ]; exact hij.ne'
                  have hej_le : e j ≤ e i := hiℓ ▸ hℓmax j hjA
                  exact hp (Or.inr ⟨j, by simp [d, hjA, hjℓ], by simp [d, hjA, hjℓ]; omega⟩)
                · by_cases hjℓ : j = ℓ
                  · have hei_le : e i ≤ e j := hjℓ ▸ hℓmax i hiA
                    exact hp (Or.inr ⟨i, by simp [d, hiA, hiℓ], by simp [d, hiA, hiℓ]; omega⟩)
                  · rcases hnotboth with hei_lt | hej_lt
                    · exact hp (Or.inr ⟨i, by simp [d, hiA, hiℓ], by simp [d, hiA, hiℓ]; omega⟩)
                    · exact hp (Or.inr ⟨j, by simp [d, hjA, hjℓ], by simp [d, hjA, hjℓ]; omega⟩)
              · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hjA
                obtain ⟨j₀, hj₀eq, hj₀T⟩ := hjA
                exact hp (Or.inl ⟨j₀, hj₀T, by rw [hj₀eq]; omega⟩)
            · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hiA
              obtain ⟨j₀, hj₀eq, hj₀T⟩ := hiA
              exact hp (Or.inl ⟨j₀, hj₀T, by rw [hj₀eq]; omega⟩)
          · exact le_top
          · refine iSup₂_le fun j hj ↦ ?_
            have hjT : j ∈ T := by by_contra hjT; exact hp (Or.inl ⟨j, hjT, hj⟩)
            exact le_iSup₂_of_le j hjT le_rfl
        exact hcu (hg u)
      have hf_piece : f ∈ pieceIdeal hk I T d :=
        mem_pieceIdeal_of_mul_sum_X_mem hk I T d ℓ hℓT hℓd (hJ_le hf)
      have hce_eq : pieceCoeff hk I T d e = coeffIdeal hk I m e := by
        unfold pieceCoeff coeffIdeal
        have hnotp : ¬ ((∃ j : Fin k, j ∉ T ∧ 1 ≤ e ⟨j.1, j.2.trans hk⟩) ∨
            (∃ i : Fin n, 0 < d i ∧ d i ≤ e i)) := by
          rintro (⟨j, hjT, hj⟩ | ⟨i, hdi, hi⟩)
          · exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          · simp only [d] at hdi hi; split_ifs at hdi hi <;> omega
        simp only [hpair, hnotp, ↓reduceIte]
        exact le_antisymm
          (iSup₂_le fun j hjT ↦ le_iSup₂_of_le j (Finset.mem_filter.mp hjT).2 le_rfl)
          (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            le_rfl)
      rw [← hce_eq]; exact hf_piece e
  · push Not at hpos
    obtain ⟨i, j, hij, hm0⟩ := hpos
    have hm0' : m i j = 0 := Nat.eq_zero_of_le_zero hm0
    have h1 : (1 : MvPolynomial (Fin n) R) ∈ lemma210Ideal hk I m := by
      rw [lemma210Ideal_def]
      have hmem : (X i : MvPolynomial (Fin n) R) ^ m i j * X j ^ m i j ∈
          (⨆ j : Fin k, Ideal.map MvPolynomial.C (I j) * Ideal.span {X ⟨j.1, j.2.trans hk⟩}) ⊔
            Ideal.span {f | ∃ a b : Fin n, a < b ∧ f = X a ^ m a b * X b ^ m a b} :=
        Ideal.mem_sup_right (Ideal.subset_span ⟨i, j, hij, rfl⟩)
      simpa [hm0'] using hmem
    rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]; trivial

/-- Lemma 2.10 (`NZDOnSModuloJLemma`): `∑ i : Fin n, X i` is a non-zero-divisor on
`MvPolynomial (Fin n) R ⧸ lemma210Ideal hk I m` over any commutative ring `R`. -/
theorem isRegular_sum_X_quotient_lemma210Ideal {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n)
    (I : Fin k → Ideal R) (m : Fin n → Fin n → ℕ) :
    IsRegular (Ideal.Quotient.mk (lemma210Ideal hk I m) (∑ i : Fin n, X i)) := by
  have hright : IsRightRegular (Ideal.Quotient.mk (lemma210Ideal hk I m) (∑ i : Fin n, X i)) := by
    intro a b hab
    refine Quotient.inductionOn₂' a b (fun f g h ↦ ?_) hab
    change Ideal.Quotient.mk _ f * Ideal.Quotient.mk _ (∑ i : Fin n, X i) =
      Ideal.Quotient.mk _ g * Ideal.Quotient.mk _ (∑ i : Fin n, X i) at h
    have hsub : Ideal.Quotient.mk (lemma210Ideal hk I m) ((f - g) * ∑ i : Fin n, X i) = 0 := by
      rw [map_mul, map_sub, sub_mul, h, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at hsub
    exact Ideal.Quotient.eq.mpr (mem_lemma210Ideal_of_mul_sum_X_mem hk I m hsub)
  exact ⟨fun a b hab ↦ hright (by simpa [mul_comm] using hab), hright⟩

/-! ### Example 2.11 -/

private theorem example211_span_eq_lemma210Ideal (K : Type*) [CommRing K] :
    let Y : MvPolynomial (Fin 3) (Polynomial K) := C Polynomial.X
    Ideal.span ({Y * X 0, Y * X 1, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 2, X 1 ^ 2 * X 2 ^ 2} :
        Set (MvPolynomial (Fin 3) (Polynomial K))) =
      lemma210Ideal (by decide : 2 < 3)
        (fun _ : Fin 2 ↦ Ideal.span ({Polynomial.X} : Set (Polynomial K)))
        (fun _ _ : Fin 3 ↦ 2) := by
  intro Y; rw [lemma210Ideal_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (iSup_le fun j ↦ ?_) (Ideal.span_le.mpr ?_))
  · rintro f (rfl | rfl | rfl | rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.mem_iSup_of_mem (0 : Fin 2)
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem C (Ideal.subset_span rfl))
          (Ideal.subset_span rfl)))
    · exact Ideal.mem_sup_left (Ideal.mem_iSup_of_mem (1 : Fin 2)
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem C (Ideal.subset_span rfl))
          (Ideal.subset_span rfl)))
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, 1, by decide, rfl⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, 2, by decide, rfl⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, 2, by decide, rfl⟩)
  · rw [Ideal.map, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ⟨r, hr, rfl⟩, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb; subst hb
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hr
    obtain ⟨q, rfl⟩ := hr; dsimp only
    rw [map_mul, mul_assoc, mul_comm (C q), ← mul_assoc]
    refine Ideal.mul_mem_right (C q) _ (Ideal.subset_span ?_)
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [Y]
  · rintro _ ⟨i, j, hij, rfl⟩
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => exact Ideal.subset_span (by simp)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd hij (by simp)

private theorem span_X01_le_monomial {K : Type*} [CommRing K] :
    Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 3) (Polynomial K))) ≤
      monomialCoeffIdeal (fun u : Fin 3 →₀ ℕ ↦ if 1 ≤ u 0 ∨ 1 ≤ u 1 then ⊤ else ⊥)
        (fun u₁ u₂ hle ↦ by
          split_ifs with h₁ h₂ h₂
          · exact le_rfl
          · exact (h₂ (h₁.imp (fun h ↦ h.trans (hle 0)) (fun h ↦ h.trans (hle 1)))).elim
          · exact le_top
          · exact le_rfl) := by
  rw [Ideal.span_le]
  rintro g (rfl | rfl) u
  · rw [X, coeff_monomial]; split_ifs with hu
    · simp only [show 1 ≤ u 0 by rw [← hu]; simp, true_or, ↓reduceIte]; trivial
    · exact Ideal.zero_mem _
  · rw [X, coeff_monomial]; split_ifs with hu
    · simp only [show 1 ≤ u 1 by rw [← hu]; simp, or_true, ↓reduceIte]; trivial
    · exact Ideal.zero_mem _

private theorem span_YK_le_monomial {K : Type*} [CommRing K] :
    let Y : MvPolynomial (Fin 3) (Polynomial K) := C Polynomial.X
    let K_id : Ideal (MvPolynomial (Fin 3) (Polynomial K)) :=
      Ideal.span {X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 2, X 1 ^ 2 * X 2 ^ 2}
    Ideal.span {Y} ⊔ K_id ≤
      monomialCoeffIdeal
        (fun u : Fin 3 →₀ ℕ ↦
          if ∃ i j : Fin 3, i < j ∧ 2 ≤ u i ∧ 2 ≤ u j then ⊤
          else Ideal.span {Polynomial.X})
        (fun u₁ u₂ hle ↦ by
          split_ifs with h₁ h₂ h₂
          · exact le_rfl
          · obtain ⟨i, j, hij, hi, hj⟩ := h₁
            exact (h₂ ⟨i, j, hij, hi.trans (hle i), hj.trans (hle j)⟩).elim
          · exact le_top
          · exact le_rfl) := by
  intro Y K_id
  have hpair : ∀ (i j : Fin 3), i < j → ∀ u : Fin 3 →₀ ℕ,
      ((X i : MvPolynomial (Fin 3) (Polynomial K)) ^ 2 * X j ^ 2).coeff u ∈
        if ∃ a b : Fin 3, a < b ∧ 2 ≤ u a ∧ 2 ≤ u b then ⊤
        else Ideal.span {Polynomial.X} := fun i j hij u ↦ by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
    split_ifs with hcond hu hu
    · trivial
    · trivial
    · exact (hcond ⟨i, j, hij, by rw [← hu, Finsupp.add_apply, Finsupp.single_eq_same]; omega,
        by rw [← hu, Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩).elim
    · exact Ideal.zero_mem _
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ rfl u
    change (C (Polynomial.X : Polynomial K)).coeff u ∈ _
    rw [coeff_C]; dsimp only
    split_ifs
    · trivial
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span rfl
    · exact Ideal.zero_mem _
  · rintro g (rfl | rfl | rfl) u
    · exact hpair 0 1 (by decide) u
    · exact hpair 0 2 (by decide) u
    · exact hpair 1 2 (by decide) u

/-- Example 2.11: for `R = K[Y]` and `S = R[X₁, X₂, X₃]`, the ideal
`J = (Y X₁, Y X₂, X₁² X₂², X₁² X₃², X₂² X₃²)S` satisfies the full decomposition equality chain
of Example 2.11 and has `X₁ + X₂ + X₃` as a non-zero-divisor on `S / J`. -/
theorem example_2_11_decomposition (K : Type*) [CommRing K] :
    let Y : MvPolynomial (Fin 3) (Polynomial K) := C Polynomial.X
    let K_id : Ideal (MvPolynomial (Fin 3) (Polynomial K)) :=
      Ideal.span {X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 2, X 1 ^ 2 * X 2 ^ 2}
    let J : Ideal (MvPolynomial (Fin 3) (Polynomial K)) :=
      Ideal.span {Y * X 0, Y * X 1, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 2, X 1 ^ 2 * X 2 ^ 2}
    J = Ideal.span {Y * X 0, Y * X 1} ⊔ K_id ∧
      J = (Ideal.span {X 0, X 1} ⊓ Ideal.span {Y, X 1} ⊓
            Ideal.span {Y, X 0} ⊓ Ideal.span {Y}) ⊔ K_id ∧
      J = (Ideal.span {X 0, X 1} ⊔ K_id) ⊓ (Ideal.span {Y, X 1} ⊔ K_id) ⊓
            (Ideal.span {Y, X 0} ⊔ K_id) ⊓ (Ideal.span {Y} ⊔ K_id) ∧
      J = Ideal.span {X 0, X 1} ⊓ Ideal.span {Y, X 1, X 0 ^ 2 * X 2 ^ 2} ⊓
            Ideal.span {Y, X 0, X 1 ^ 2 * X 2 ^ 2} ⊓ (Ideal.span {Y} ⊔ K_id) ∧
      J = Ideal.span {X 0, X 1} ⊓ (Ideal.span {Y} ⊔ K_id) ∧
      J = (Ideal.span {X 0, X 1} ⊔ K_id) ⊓ (Ideal.span {Y} ⊔ K_id) ∧
      IsRegular (Ideal.Quotient.mk J (X 0 + X 1 + X 2)) := by
  classical
  intro Y K_id J
  have h1 : J = Ideal.span {Y * X 0, Y * X 1} ⊔ K_id := by
    change Ideal.span _ = Ideal.span _ ⊔ Ideal.span _
    rw [← Ideal.span_union]; congr 1; ext x; simp; tauto
  have hsq : ∀ {I : Ideal (MvPolynomial (Fin 3) (Polynomial K))} (a b : Fin 3),
      (X a : MvPolynomial (Fin 3) (Polynomial K)) ∈ I → X a ^ 2 * X b ^ 2 ∈ I := fun a b ha ↦ by
    rw [show (X a : MvPolynomial (Fin 3) (Polynomial K)) ^ 2 * X b ^ 2 = (X a * X b ^ 2) * X a by
      ring]
    exact Ideal.mul_mem_left _ _ ha
  have hsq' : ∀ {I : Ideal (MvPolynomial (Fin 3) (Polynomial K))} (a b : Fin 3),
      (X b : MvPolynomial (Fin 3) (Polynomial K)) ∈ I → X a ^ 2 * X b ^ 2 ∈ I := fun a b hb ↦ by
    rw [mul_comm]; exact hsq b a hb
  have hK_le_X01 : K_id ≤ Ideal.span {X 0, X 1} := Ideal.span_le.mpr <| by
    rintro f (rfl | rfl | rfl)
    · exact hsq 0 1 (Ideal.subset_span (by simp))
    · exact hsq 0 2 (Ideal.subset_span (by simp))
    · exact hsq 1 2 (Ideal.subset_span (by simp))
  have hX01_sup_K : Ideal.span {X 0, X 1} ⊔ K_id = Ideal.span {X 0, X 1} :=
    sup_eq_left.mpr hK_le_X01
  have hYX1_sup_K : Ideal.span {Y, X 1} ⊔ K_id = Ideal.span {Y, X 1, X 0 ^ 2 * X 2 ^ 2} :=
    le_antisymm
      (sup_le (Ideal.span_mono (by rintro x (rfl | rfl) <;> simp)) (Ideal.span_le.mpr <| by
        rintro f (rfl | rfl | rfl)
        · exact hsq' 0 1 (Ideal.subset_span (by simp))
        · exact Ideal.subset_span (by simp)
        · exact hsq 1 2 (Ideal.subset_span (by simp))))
      (Ideal.span_le.mpr <| by
        rintro f (rfl | rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hYX0_sup_K : Ideal.span {Y, X 0} ⊔ K_id = Ideal.span {Y, X 0, X 1 ^ 2 * X 2 ^ 2} :=
    le_antisymm
      (sup_le (Ideal.span_mono (by rintro x (rfl | rfl) <;> simp)) (Ideal.span_le.mpr <| by
        rintro f (rfl | rfl | rfl)
        · exact hsq 0 1 (Ideal.subset_span (by simp))
        · exact hsq 0 2 (Ideal.subset_span (by simp))
        · exact Ideal.subset_span (by simp)))
      (Ideal.span_le.mpr <| by
        rintro f (rfl | rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hJ_eq_inf : J = Ideal.span {X 0, X 1} ⊓ (Ideal.span {Y} ⊔ K_id) := by
    apply le_antisymm
    · rw [h1]
      refine le_inf (sup_le (Ideal.span_le.mpr ?_) hK_le_X01)
        (sup_le (Ideal.span_le.mpr ?_) le_sup_right)
      · rintro f (rfl | rfl) <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · rintro f (rfl | rfl) <;>
          exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    · intro f ⟨hfX01, hfYK⟩
      change f ∈ Ideal.span _
      rw [example211_span_eq_lemma210Ideal, lemma210Ideal_eq_monomialCoeffIdeal,
        mem_monomialCoeffIdeal_iff]
      intro e; unfold coeffIdeal
      split_ifs with hpair
      · trivial
      · have heX := span_X01_le_monomial hfX01 e
        have heYK := span_YK_le_monomial hfYK e
        simp only [hpair, ↓reduceIte] at heYK
        by_cases he01 : 1 ≤ e 0 ∨ 1 ≤ e 1
        · rcases he01 with he0 | he1
          · exact Ideal.mem_iSup_of_mem (0 : Fin 2) (Ideal.mem_iSup_of_mem he0 heYK)
          · exact Ideal.mem_iSup_of_mem (1 : Fin 2) (Ideal.mem_iSup_of_mem he1 heYK)
        · simp only [he01, ↓reduceIte, Ideal.mem_bot] at heX
          rw [heX]; exact Ideal.zero_mem _
  have hYX01_eq_inf : Ideal.span {Y * X 0, Y * X 1} = Ideal.span {X 0, X 1} ⊓ Ideal.span {Y} := by
    apply le_antisymm
    · refine le_inf (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro f (rfl | rfl) <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · rintro f (rfl | rfl) <;> exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · intro f ⟨hfX01, hfY⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hfY
      obtain ⟨g, rfl⟩ := hfY
      rw [g.as_sum, Finset.mul_sum]
      refine Ideal.sum_mem _ fun u _ ↦ ?_
      have hmem := span_X01_le_monomial hfX01 u
      have hstep : ∀ i : Fin 3, (i = 0 ∨ i = 1) → 1 ≤ u i →
          Y * monomial u (g.coeff u) ∈ Ideal.span {Y * X 0, Y * X 1} := fun i hi hui ↦ by
        have hle : Finsupp.single i 1 ≤ u := fun t ↦ by
          simp only [Finsupp.single_apply]; split_ifs with ht
          · subst ht; exact hui
          · exact Nat.zero_le _
        have hmon : Y * monomial u (g.coeff u) =
            monomial (u - Finsupp.single i 1) (g.coeff u) * (Y * X i) :=
          calc Y * monomial u (g.coeff u)
              = Y * (monomial (u - Finsupp.single i 1) (g.coeff u) * X i) := by
                rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
            _ = monomial (u - Finsupp.single i 1) (g.coeff u) * (Y * X i) := by ring
        rw [hmon]; rcases hi with rfl | rfl <;>
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      by_cases hu : 1 ≤ u 0 ∨ 1 ≤ u 1
      · rcases hu with hu0 | hu1
        · exact hstep 0 (Or.inl rfl) hu0
        · exact hstep 1 (Or.inr rfl) hu1
      · simp only [hu, ↓reduceIte, Ideal.mem_bot] at hmem
        have hYcoeff : (Y * g).coeff u = Polynomial.X * g.coeff u := by simp [Y, coeff_C_mul]
        rw [hYcoeff] at hmem
        have hg0 : g.coeff u = 0 := by
          ext d
          simpa [Polynomial.coeff_X_mul] using
            congr_arg (fun p : Polynomial K ↦ p.coeff (d + 1)) hmem
        rw [hg0, map_zero, mul_zero]; exact Ideal.zero_mem _
  have hY_le_YX1 : Ideal.span ({Y} : Set _) ≤ Ideal.span {Y, X 1} :=
    Ideal.span_mono (by rintro _ rfl; simp)
  have hY_le_YX0 : Ideal.span ({Y} : Set _) ≤ Ideal.span {Y, X 0} :=
    Ideal.span_mono (by rintro _ rfl; simp)
  have hinf4_eq :
      Ideal.span {X 0, X 1} ⊓ Ideal.span {Y, X 1} ⊓ Ideal.span {Y, X 0} ⊓ Ideal.span {Y} =
        Ideal.span {X 0, X 1} ⊓ Ideal.span {Y} :=
    le_antisymm (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right)
      (le_inf (le_inf (le_inf inf_le_left (inf_le_right.trans hY_le_YX1))
        (inf_le_right.trans hY_le_YX0)) inf_le_right)
  have hinf4K_eq :
      (Ideal.span {X 0, X 1} ⊔ K_id) ⊓ (Ideal.span {Y, X 1} ⊔ K_id) ⊓
        (Ideal.span {Y, X 0} ⊔ K_id) ⊓ (Ideal.span {Y} ⊔ K_id) =
        Ideal.span {X 0, X 1} ⊓ (Ideal.span {Y} ⊔ K_id) := by
    rw [hX01_sup_K]
    exact le_antisymm (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right)
      (le_inf (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le_sup_right hY_le_YX1 K_id)))
        (inf_le_right.trans (sup_le_sup_right hY_le_YX0 K_id))) inf_le_right)
  have hreg : IsRegular (Ideal.Quotient.mk J (X 0 + X 1 + X 2)) := by
    have hsum : (∑ i : Fin 3, (X i : MvPolynomial (Fin 3) (Polynomial K))) = X 0 + X 1 + X 2 := by
      simp [Fin.sum_univ_three]
    rw [← hsum, show J = lemma210Ideal (by decide : 2 < 3)
        (fun _ : Fin 2 ↦ Ideal.span ({Polynomial.X} : Set (Polynomial K)))
        (fun _ _ : Fin 3 ↦ 2) from example211_span_eq_lemma210Ideal K]
    exact isRegular_sum_X_quotient_lemma210Ideal (by decide : 2 < 3) _ _
  refine ⟨h1, ?_, ?_, ?_, hJ_eq_inf, ?_, hreg⟩
  · rw [hinf4_eq, ← hYX01_eq_inf, h1]
  · rw [hinf4K_eq, hJ_eq_inf]
  · rw [← hX01_sup_K, ← hYX1_sup_K, ← hYX0_sup_K, hinf4K_eq, hJ_eq_inf]
  · rw [hX01_sup_K, hJ_eq_inf]

end

end Papers.arxiv_2309_02414
