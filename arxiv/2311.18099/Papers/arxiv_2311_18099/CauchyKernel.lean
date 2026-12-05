module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
# Formal Cauchy Kernel and Bivariate Power Series Product

This module constructs the formal power series embedding and Cauchy kernel infrastructure for
`arXiv:2311.18099` (*Dual Schubert polynomials via a Cauchy identity*):

1. **Disjoint-variable bivariate power series embeddings**: `inX`, `inY`, the exponent pairing
   `splitFinsupp`, unique decomposition `eq_splitFinsupp`, and the coefficient factorization
   `coeff_inX_mul_inY`.
2. **Formal Cauchy kernel**: `cauchyExponent A = ∑_{i ≥ 0} x_i y_i`, `cauchyKernel A =
   exp(cauchyExponent A)`, and its explicit multi-factorial diagonal coefficient formula
   `coeff_cauchyKernel`.
3. **Locally finite bivariate products**: `cauchyProdSeries f g = ∑_w f_w(x) g_w(y)`,
   `coeff_cauchyProdSeries`, and unconditional topological convergence `hasSum_cauchyProdSeries`.

## Main declarations

* `inX`, `inY`, `splitFinsupp`, `splitFinsupp_inj`, `eq_splitFinsupp`, `coeff_inX_mul_inY`.
* `cauchyExponent`, `constantCoeff_cauchyExponent`, `cauchyKernel`, `coeff_cauchyKernel`.
* `cauchyProdSeries`, `coeff_cauchyProdSeries`, `hasSum_cauchyProdSeries`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 1
  * Section 3 (expansion of `exp(x₁ y₁ + x₂ y₂ + ⋯)`)
-/

public section

namespace Papers.arxiv_2311_18099

open scoped MvPowerSeries.WithPiTopology

section CauchyKernel

/-- Embedding of `x`-polynomials into `MvPowerSeries (ℕ ⊕ ℕ) A`. -/
noncomputable def inX {A : Type*} [CommRing A] (p : MvPolynomial ℕ A) :
    MvPowerSeries (ℕ ⊕ ℕ) A :=
  ((MvPolynomial.rename Sum.inl p : MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A)

/-- Definitional unfolding of `inX`. -/
lemma inX_def {A : Type*} [CommRing A] (p : MvPolynomial ℕ A) :
    inX p = ((MvPolynomial.rename Sum.inl p : MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A) :=
  (rfl)

/-- Embedding of `y`-polynomials into `MvPowerSeries (ℕ ⊕ ℕ) A`. -/
noncomputable def inY {A : Type*} [CommRing A] (q : MvPolynomial ℕ A) :
    MvPowerSeries (ℕ ⊕ ℕ) A :=
  ((MvPolynomial.rename Sum.inr q : MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A)

/-- Definitional unfolding of `inY`. -/
lemma inY_def {A : Type*} [CommRing A] (q : MvPolynomial ℕ A) :
    inY q = ((MvPolynomial.rename Sum.inr q : MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A) :=
  (rfl)

/-- Combining `α, β : ℕ →₀ ℕ` into an exponent vector `(α, β) : (ℕ ⊕ ℕ) →₀ ℕ`. -/
noncomputable def splitFinsupp (α β : ℕ →₀ ℕ) : (ℕ ⊕ ℕ) →₀ ℕ :=
  α.mapDomain Sum.inl + β.mapDomain Sum.inr

/-- Definitional unfolding of `splitFinsupp`. -/
lemma splitFinsupp_def (α β : ℕ →₀ ℕ) :
    splitFinsupp α β = α.mapDomain Sum.inl + β.mapDomain Sum.inr :=
  (rfl)

@[simp] theorem splitFinsupp_apply_inl (α β : ℕ →₀ ℕ) (i : ℕ) :
    splitFinsupp α β (Sum.inl i) = α i := by
  rw [splitFinsupp_def, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]

@[simp] theorem splitFinsupp_apply_inr (α β : ℕ →₀ ℕ) (i : ℕ) :
    splitFinsupp α β (Sum.inr i) = β i := by
  rw [splitFinsupp_def, Finsupp.add_apply,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]

/-- Injectivity of `splitFinsupp`. -/
theorem splitFinsupp_inj {α₁ β₁ α₂ β₂ : ℕ →₀ ℕ}
    (h : splitFinsupp α₁ β₁ = splitFinsupp α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨Finsupp.ext fun i ↦ ?_, Finsupp.ext fun i ↦ ?_⟩
  · simpa using DFunLike.congr_fun h (Sum.inl i)
  · simpa using DFunLike.congr_fun h (Sum.inr i)

/-- Every `γ : (ℕ ⊕ ℕ) →₀ ℕ` decomposes uniquely as `splitFinsupp α β`. -/
theorem eq_splitFinsupp (γ : (ℕ ⊕ ℕ) →₀ ℕ) :
    γ = splitFinsupp (γ.comapDomain Sum.inl Sum.inl_injective.injOn)
      (γ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  ext s
  cases s with
  | inl i => simp [Finsupp.comapDomain_apply]
  | inr i => simp [Finsupp.comapDomain_apply]

@[simp] theorem coeff_inX_mul_inY {A : Type*} [CommRing A] (p q : MvPolynomial ℕ A)
    (α β : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (splitFinsupp α β) (inX p * inY q) = p.coeff α * q.coeff β := by
  classical
  have hpoly : ∀ p' q' : MvPolynomial ℕ A, inX p' * inY q' =
      ((MvPolynomial.rename Sum.inl p' *
        MvPolynomial.rename Sum.inr q' : MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A) :=
    fun p' q' ↦ by rw [inX_def, inY_def, ← MvPolynomial.coe_mul]
  rw [hpoly, MvPolynomial.coeff_coe]
  clear hpoly
  induction p using MvPolynomial.induction_on' generalizing q with
  | monomial α₀ a =>
    induction q using MvPolynomial.induction_on' with
    | monomial β₀ b =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      change (if α₀.mapDomain Sum.inl + β₀.mapDomain Sum.inr = splitFinsupp α β
          then a * b else 0) = _
      have heq : (α₀.mapDomain Sum.inl + β₀.mapDomain Sum.inr = splitFinsupp α β) ↔
          α₀ = α ∧ β₀ = β :=
        ⟨fun h ↦ splitFinsupp_inj h, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, splitFinsupp_def]⟩
      by_cases h1 : α₀ = α <;> by_cases h2 : β₀ = β
      · subst h1; subst h2; simp [splitFinsupp_def]
      · have hnot : ¬ (α₀.mapDomain Sum.inl + β₀.mapDomain Sum.inr = splitFinsupp α β) :=
          mt heq.mp (fun ⟨_, hb⟩ ↦ h2 hb)
        simp [hnot, h2]
      · have hnot : ¬ (α₀.mapDomain Sum.inl + β₀.mapDomain Sum.inr = splitFinsupp α β) :=
          mt heq.mp (fun ⟨ha, _⟩ ↦ h1 ha)
        simp [hnot, h1]
      · have hnot : ¬ (α₀.mapDomain Sum.inl + β₀.mapDomain Sum.inr = splitFinsupp α β) :=
          mt heq.mp (fun ⟨ha, _⟩ ↦ h1 ha)
        simp [hnot, h1, h2]
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
      rw [hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rw [hp₁ q, hp₂ q]

/-- The formal Cauchy exponent $\sum_{i \ge 0} x_i y_i$ in `MvPowerSeries (ℕ ⊕ ℕ) A`. -/
noncomputable def cauchyExponent (A : Type*) [CommRing A] : MvPowerSeries (ℕ ⊕ ℕ) A := by
  classical
  exact fun γ ↦
    if ∃ i : ℕ, γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 then 1 else 0

@[simp] theorem coeff_cauchyExponent (A : Type*) [CommRing A] (γ : (ℕ ⊕ ℕ) →₀ ℕ)
    [Decidable (∃ i : ℕ, γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)] :
    MvPowerSeries.coeff γ (cauchyExponent A) =
      if ∃ i : ℕ, γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
      then 1 else 0 := by
  classical
  change (cauchyExponent A) γ = _
  simp only [cauchyExponent]
  by_cases hex : ∃ i : ℕ, γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
  · simp [hex]
  · simp [hex]

@[simp] theorem constantCoeff_cauchyExponent (A : Type*) [CommRing A] :
    MvPowerSeries.constantCoeff (cauchyExponent A) = 0 := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cauchyExponent]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hc := DFunLike.congr_fun hi (Sum.inl i)
    simp at hc
  · rfl

/-- The formal Cauchy kernel $e^{\sum_{i \ge 0} x_i y_i}$ in `MvPowerSeries (ℕ ⊕ ℕ) A`. -/
noncomputable def cauchyKernel (A : Type*) [CommRing A] [Algebra ℚ A] :
    MvPowerSeries (ℕ ⊕ ℕ) A :=
  MvPowerSeries.formalExp (cauchyExponent A)

/-- Definitional unfolding of `cauchyKernel`. -/
lemma cauchyKernel_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    cauchyKernel A = MvPowerSeries.formalExp (cauchyExponent A) :=
  (rfl)

private lemma coeff_formalExp_pair {A : Type*} [CommRing A] [Algebra ℚ A] (i : ℕ)
    (γ : (ℕ ⊕ ℕ) →₀ ℕ)
    [Decidable (∃ k : ℕ, γ = k • (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1))] :
    MvPowerSeries.coeff γ (MvPowerSeries.formalExp
        (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i) :
          MvPowerSeries (ℕ ⊕ ℕ) A)) =
      if ∃ k : ℕ, γ = k • (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) then
        algebraMap ℚ A (1 / ((γ (Sum.inl i)).factorial : ℚ))
      else 0 := by
  classical
  set z : MvPowerSeries (ℕ ⊕ ℕ) A := MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i)
  have hz0 : MvPowerSeries.constantCoeff z = 0 := by simp [z]
  have hzpow : ∀ k : ℕ, z ^ k =
      MvPowerSeries.monomial
        (k • (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)) 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, show z = MvPowerSeries.monomial
          (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) 1 by
        simp [z, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial]]
      rw [MvPowerSeries.monomial_mul_monomial, one_mul, succ_nsmul]
  rw [MvPowerSeries.formalExp_def,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hz0)]
  simp_rw [PowerSeries.coeff_exp]
  by_cases hex : ∃ k : ℕ, γ = k • (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)
  · simp only [hex, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hex
    rw [finsum_eq_single _ k]
    · rw [hzpow, MvPowerSeries.coeff_monomial]
      simp only [↓reduceIte, smul_eq_mul, mul_one, Finsupp.smul_apply, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne Sum.inl_ne_inr, add_zero, mul_one]
    · intro n hn
      rw [hzpow, MvPowerSeries.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hv := DFunLike.congr_fun heq (Sum.inl i)
        simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne Sum.inl_ne_inr, smul_eq_mul, mul_one, add_zero] at hv
        exact hn hv.symm
      · simp
  · simp only [hex, ↓reduceIte]
    refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    rw [hzpow, MvPowerSeries.coeff_monomial]
    split_ifs with heq
    · exact absurd ⟨n, heq⟩ hex
    · simp

private lemma coeff_prod_formalExp_pair_eq_zero_of_ge {A : Type*} [CommRing A] [Algebra ℚ A] :
    ∀ (N : ℕ) {γ : (ℕ ⊕ ℕ) →₀ ℕ}, (∃ j ≥ N, γ (Sum.inl j) ≠ 0 ∨ γ (Sum.inr j) ≠ 0) →
      MvPowerSeries.coeff γ
        (∏ i ∈ Finset.range N, MvPowerSeries.formalExp
          (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i) :
            MvPowerSeries (ℕ ⊕ ℕ) A)) = 0 := by
  intro N
  induction N with
  | zero =>
    intro γ ⟨j, _, hj⟩
    have hγ0 : γ ≠ 0 := by
      intro h0
      subst h0
      simp at hj
    classical
    simp [MvPowerSeries.coeff_one, hγ0]
  | succ N ih =>
    classical
    intro γ ⟨j, hjN, hj⟩
    rw [Finset.prod_range_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hpj : (p.1 (Sum.inl j) ≠ 0 ∨ p.1 (Sum.inr j) ≠ 0) ∨
        (p.2 (Sum.inl j) ≠ 0 ∨ p.2 (Sum.inr j) ≠ 0) := by
      have h1 := DFunLike.congr_fun hp (Sum.inl j)
      have h2 := DFunLike.congr_fun hp (Sum.inr j)
      rw [Finsupp.add_apply] at h1 h2
      omega
    rcases hpj with h1 | h2
    · rw [ih ⟨j, by omega, h1⟩, zero_mul]
    · rw [coeff_formalExp_pair]
      split_ifs with hex
      · obtain ⟨k, hk⟩ := hex
        exfalso
        have hjn : j ≠ N := by omega
        have hl := DFunLike.congr_fun hk (Sum.inl j)
        have hr := DFunLike.congr_fun hk (Sum.inr j)
        simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hl hr
        rcases h2 with h2 | h2
        · exact h2 (by simpa [hjn] using hl)
        · exact h2 (by simpa [hjn] using hr)
      · rw [mul_zero]

private lemma coeff_prod_formalExp_pair {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ)
    (α β : ℕ →₀ ℕ) (hα : ∀ i ∈ α.support, i < N) (hβ : ∀ i ∈ β.support, i < N) :
    MvPowerSeries.coeff (splitFinsupp α β)
        (∏ i ∈ Finset.range N, MvPowerSeries.formalExp
          (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i) :
            MvPowerSeries (ℕ ⊕ ℕ) A)) =
      if α = β then algebraMap ℚ A (1 / (MvPolynomial.multiFactorial α : ℚ)) else 0 := by
  classical
  induction N generalizing α β with
  | zero =>
    have hα0 : α = 0 := Finsupp.ext fun i ↦ Finsupp.notMem_support_iff.mp fun hi ↦
      Nat.not_lt_zero i (hα i hi)
    have hβ0 : β = 0 := Finsupp.ext fun i ↦ Finsupp.notMem_support_iff.mp fun hi ↦
      Nat.not_lt_zero i (hβ i hi)
    subst hα0; subst hβ0
    simp [splitFinsupp_def]
  | succ N ih =>
    rw [Finset.prod_range_succ, MvPowerSeries.coeff_mul]
    set α' := α.erase N
    set β' := β.erase N
    have hα_decomp : α = α' + Finsupp.single N (α N) := (Finsupp.erase_add_single N α).symm
    have hβ_decomp : β = β' + Finsupp.single N (β N) := (Finsupp.erase_add_single N β).symm
    have hα'_lt : ∀ i ∈ α'.support, i < N := fun i hi ↦ by
      dsimp only [α'] at hi
      rw [Finsupp.support_erase, Finset.mem_erase] at hi
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hα i hi.2)) hi.1
    have hβ'_lt : ∀ i ∈ β'.support, i < N := fun i hi ↦ by
      dsimp only [β'] at hi
      rw [Finsupp.support_erase, Finset.mem_erase] at hi
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hβ i hi.2)) hi.1
    by_cases hN : α N = β N
    · set p0 : ((ℕ ⊕ ℕ) →₀ ℕ) × ((ℕ ⊕ ℕ) →₀ ℕ) :=
        (splitFinsupp α' β', Finsupp.single (Sum.inl N) (α N) + Finsupp.single (Sum.inr N) (α N))
      have hp0_mem : p0 ∈ Finset.antidiagonal (splitFinsupp α β) := by
        rw [Finset.mem_antidiagonal]
        ext s
        cases s with
        | inl i =>
          simp only [p0, Finsupp.add_apply, splitFinsupp_apply_inl, Finsupp.single_apply,
            Sum.inl.injEq]
          by_cases hi : i = N
          · subst hi; simp [α']
          · simp [α', hi, Ne.symm hi]
        | inr i =>
          simp only [p0, Finsupp.add_apply, splitFinsupp_apply_inr, Finsupp.single_apply,
            Sum.inr.injEq]
          by_cases hi : i = N
          · subst hi; simp [β', hN]
          · simp [β', hi, Ne.symm hi]
      rw [Finset.sum_eq_single p0]
      · simp only [p0]
        rw [ih α' β' hα'_lt hβ'_lt]
        have hsing : Finsupp.single (Sum.inl N) (α N) + Finsupp.single (Sum.inr N) (α N) =
            (α N) • (Finsupp.single (Sum.inl N) 1 + Finsupp.single (Sum.inr N) 1) := by
          rw [smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        have hexN : ∃ k : ℕ,
            (α N) • (Finsupp.single (Sum.inl N) 1 + Finsupp.single (Sum.inr N) 1) =
              k • (Finsupp.single (Sum.inl N) 1 + Finsupp.single (Sum.inr N) 1) :=
          ⟨α N, rfl⟩
        rw [hsing, coeff_formalExp_pair]
        simp only [hexN, ↓reduceIte, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne Sum.inl_ne_inr, smul_eq_mul,
          mul_one, add_zero]
        by_cases hαβ' : α' = β'
        · have hαβ : α = β := by rw [hα_decomp, hβ_decomp, hαβ', hN]
          split_ifs
          rw [← map_mul]
          congr 1
          rw [hα_decomp, MvPolynomial.multiFactorial_def, MvPolynomial.multiFactorial_def]
          have hdisj : N ∉ α'.support := fun h ↦ by
            dsimp only [α'] at h
            rw [Finsupp.support_erase, Finset.mem_erase] at h
            exact h.1 rfl
          by_cases h0 : α N = 0
          · simp [h0, α']
          · have hsupp : (α' + Finsupp.single N (α N)).support = insert N α'.support := by
              ext i
              simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
                Finset.mem_insert]
              by_cases hi : i = N
              · subst hi; simp [α', h0]
              · simp [hi, Ne.symm hi]
            rw [Finsupp.prod, Finsupp.prod, hsupp, Finset.prod_insert hdisj]
            have hcongr : (∏ i ∈ α'.support, (α' i + Finsupp.single N (α N) i).factorial) =
                ∏ i ∈ α'.support, (α' i).factorial :=
              Finset.prod_congr rfl fun i hi ↦ by
                dsimp only [α'] at hi
                rw [Finsupp.support_erase, Finset.mem_erase] at hi
                rw [Finsupp.single_eq_of_ne hi.1, add_zero]
            simp only [Finsupp.add_apply, Finsupp.single_eq_same]
            rw [show α' N = 0 from Finsupp.erase_same, zero_add, hcongr, Nat.cast_mul,
              one_div, one_div, one_div, mul_inv]
            ring
        · have hαβ : α ≠ β := fun h ↦ hαβ' (by simp [α', β', h])
          simp only [hαβ', hαβ, ↓reduceIte, zero_mul]
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp1N : p.1 (Sum.inl N) ≠ 0 ∨ p.1 (Sum.inr N) ≠ 0
        · rw [coeff_prod_formalExp_pair_eq_zero_of_ge N ⟨N, le_rfl, hp1N⟩, zero_mul]
        · push Not at hp1N
          rw [coeff_formalExp_pair]
          split_ifs with hex
          · obtain ⟨k, hk⟩ := hex
            exfalso
            apply hpne
            have hk_eq : k = α N := by
              have h1 := DFunLike.congr_fun hp (Sum.inl N)
              rw [Finsupp.add_apply, hp1N.1, zero_add, hk] at h1
              simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (Sum.inl_ne_inr), add_zero, smul_eq_mul, mul_one,
                splitFinsupp_apply_inl] at h1
              exact h1
            subst hk_eq
            have hp1_eq : p.1 = splitFinsupp α' β' := by
              ext s
              have hs := DFunLike.congr_fun hp s
              rw [Finsupp.add_apply, hk] at hs
              cases s with
              | inl i =>
                by_cases hi : i = N
                · subst hi; simp [hp1N.1, α']
                · have hs' : p.1 (Sum.inl i) = α i := by simpa [hi] using hs
                  simp [hs', α', Finsupp.erase_ne hi]
              | inr i =>
                by_cases hi : i = N
                · subst hi; simp [hp1N.2, β']
                · have hs' : p.1 (Sum.inr i) = β i := by simpa [hi] using hs
                  simp [hs', β', Finsupp.erase_ne hi]
            exact Prod.ext hp1_eq (hk.trans (by
              rw [smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]))
          · rw [mul_zero]
      · intro hnot; exact absurd hp0_mem hnot
    · have hαβ : α ≠ β := fun h ↦ hN (by rw [h])
      simp only [hαβ, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1N : p.1 (Sum.inl N) ≠ 0 ∨ p.1 (Sum.inr N) ≠ 0
      · rw [coeff_prod_formalExp_pair_eq_zero_of_ge N ⟨N, le_rfl, hp1N⟩, zero_mul]
      · push Not at hp1N
        rw [coeff_formalExp_pair]
        split_ifs with hex
        · obtain ⟨k, hk⟩ := hex
          exfalso
          have h1 := DFunLike.congr_fun hp (Sum.inl N)
          have h2 := DFunLike.congr_fun hp (Sum.inr N)
          rw [Finsupp.add_apply, hp1N.1, zero_add, hk] at h1
          rw [Finsupp.add_apply, hp1N.2, zero_add, hk] at h2
          simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (Sum.inl_ne_inr), Finsupp.single_eq_of_ne (Sum.inr_ne_inl),
            smul_eq_mul, mul_one, add_zero, zero_add,
            splitFinsupp_apply_inl, splitFinsupp_apply_inr] at h1 h2
          exact hN (h1.symm.trans h2)
        · rw [mul_zero]

private noncomputable def cauchyTail (A : Type*) [CommRing A] (N : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) A := by
  classical
  exact fun δ ↦
    if ∃ i : ℕ, N ≤ i ∧ δ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
    then (1 : A) else 0

private lemma coeff_cauchyTail {A : Type*} [CommRing A] (N : ℕ) (δ : (ℕ ⊕ ℕ) →₀ ℕ)
    [Decidable (∃ i : ℕ, N ≤ i ∧
      δ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)] :
    MvPowerSeries.coeff δ (cauchyTail A N) =
      if ∃ i : ℕ, N ≤ i ∧ δ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
      then (1 : A) else 0 := by
  classical
  change (cauchyTail A N) δ = _
  simp only [cauchyTail]
  by_cases h : ∃ i : ℕ, N ≤ i ∧
      δ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
  · simp [h]
  · simp [h]

private lemma coeff_tail_cauchy_pow {A : Type*} [CommRing A] (N k : ℕ) (hk : 1 ≤ k) :
    ∀ {γ : (ℕ ⊕ ℕ) →₀ ℕ},
      MvPowerSeries.coeff γ (cauchyTail A N ^ k) ≠ 0 →
      ∃ j ≥ N, γ (Sum.inl j) ≠ 0 := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro γ hγ
    rw [pow_one, coeff_cauchyTail] at hγ
    split_ifs at hγ with hex
    · obtain ⟨i, hiN, rfl⟩ := hex
      exact ⟨i, hiN, by simp⟩
    · exact absurd rfl hγ
  | succ k hk ih =>
    intro γ hγ
    rw [pow_succ, MvPowerSeries.coeff_mul] at hγ
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : MvPowerSeries.coeff p.1 (cauchyTail A N ^ k) ≠ 0 := fun h ↦ by simp [h] at hpne
    obtain ⟨j, hjN, hj⟩ := ih hp1
    refine ⟨j, hjN, ?_⟩
    have := DFunLike.congr_fun hp (Sum.inl j)
    rw [Finsupp.add_apply] at this
    omega

/-- Explicit coefficient formula for `cauchyKernel A = exp(∑ x_i y_i)`. -/
theorem coeff_cauchyKernel {A : Type*} [CommRing A] [Algebra ℚ A] (α β : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (splitFinsupp α β) (cauchyKernel A) =
      if α = β then algebraMap ℚ A (1 / (MvPolynomial.multiFactorial α : ℚ)) else 0 := by
  classical
  set N := (α.support ∪ β.support).sup id + 1
  have hα : ∀ i ∈ α.support, i < N := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hi))
  have hβ : ∀ i ∈ β.support, i < N := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hi))
  set head : MvPowerSeries (ℕ ⊕ ℕ) A :=
    ∑ i ∈ Finset.range N, MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i)
  have hsplit : cauchyExponent A = head + cauchyTail A N := by
    ext γ
    change MvPowerSeries.coeff γ (cauchyExponent A) =
      MvPowerSeries.coeff γ (head + cauchyTail A N)
    rw [map_add, coeff_cauchyExponent, coeff_cauchyTail]
    have hhead : MvPowerSeries.coeff γ head =
        if ∃ i : ℕ, i < N ∧
          γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 then 1 else 0 := by
      rw [map_sum]
      have hterm : ∀ i : ℕ, MvPowerSeries.coeff γ
          (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i) :
            MvPowerSeries (ℕ ⊕ ℕ) A) =
          if γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 then 1 else 0 :=
        fun i ↦ by
          rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
            one_mul, MvPowerSeries.coeff_monomial]
      simp_rw [hterm]
      by_cases hex : ∃ i : ℕ, i < N ∧
          γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
      · obtain ⟨i₀, hi₀, rfl⟩ := hex
        have hex0 : ∃ i : ℕ, i < N ∧
            Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr i₀) 1 =
              Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := ⟨i₀, hi₀, rfl⟩
        simp only [hex0, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          have hne : Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr i₀) 1 ≠
              Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := fun h ↦ by
            have h1 := DFunLike.congr_fun h (Sum.inl i)
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
            have hne' : i₀ ≠ i := Ne.symm hi
            simp [hne'] at h1
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi₀) hnot
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : γ ≠ Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 :=
          fun h ↦ hex ⟨i, Finset.mem_range.mp hi, h⟩
        simp [hne]
    rw [hhead]
    by_cases hex1 : ∃ i, i < N ∧
        γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
    · obtain ⟨i, hiN, rfl⟩ := hex1
      have hnot : ¬ ∃ j, N ≤ j ∧
          Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 =
            Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 := by
        rintro ⟨j, hjN, hj⟩
        have hval := DFunLike.congr_fun hj (Sum.inl i)
        have hne : i ≠ j := by omega
        simp [hne] at hval
      have hex_all : ∃ j, Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 =
          Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 := ⟨i, rfl⟩
      have hex_lt : ∃ j, j < N ∧
          Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 =
            Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 := ⟨i, hiN, rfl⟩
      simp only [hex_all, hex_lt, hnot, ↓reduceIte, add_zero]
    · by_cases hex2 : ∃ j, N ≤ j ∧
          γ = Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1
      · obtain ⟨j, hjN, rfl⟩ := hex2
        have hex_all : ∃ k, Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 =
            Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr k) 1 := ⟨j, rfl⟩
        have hex_ge : ∃ k, N ≤ k ∧
            Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 =
              Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr k) 1 := ⟨j, hjN, rfl⟩
        simp only [hex_all, hex1, hex_ge, ↓reduceIte, zero_add]
      · have hnot : ¬ ∃ i, γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := by
          rintro ⟨i, hi⟩
          by_cases hiN : i < N
          · exact hex1 ⟨i, hiN, hi⟩
          · exact hex2 ⟨i, Nat.le_of_not_lt hiN, hi⟩
        simp only [hnot, hex1, hex2, ↓reduceIte, add_zero]
  have hc_head : MvPowerSeries.constantCoeff head = 0 := by simp [head]
  have hc_tail : MvPowerSeries.constantCoeff (cauchyTail A N) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cauchyTail]
    split_ifs with h
    · obtain ⟨i, _, hi⟩ := h
      have hc := DFunLike.congr_fun hi (Sum.inl i)
      simp at hc
    · rfl
  have hexp_head : MvPowerSeries.formalExp head =
      ∏ i ∈ Finset.range N, MvPowerSeries.formalExp
        (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i) :
          MvPowerSeries (ℕ ⊕ ℕ) A) := by
    dsimp only [head]
    clear hsplit hc_head hα hβ
    induction N with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ, MvPowerSeries.formalExp_add, ihk]
      · simp
      · simp
  rw [cauchyKernel_def, hsplit, MvPowerSeries.formalExp_add hc_head hc_tail, hexp_head,
    MvPowerSeries.coeff_mul]
  have hp0_mem : (splitFinsupp α β, (0 : (ℕ ⊕ ℕ) →₀ ℕ)) ∈
      Finset.antidiagonal (splitFinsupp α β) := by
    rw [Finset.mem_antidiagonal, add_zero]
  rw [Finset.sum_eq_single (splitFinsupp α β, 0)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_formalExp hc_tail,
      mul_one, coeff_prod_formalExp_pair N α β hα hβ]
  · intro p hp hpne
    rw [Finset.mem_antidiagonal] at hp
    have hp2_ne : p.2 ≠ 0 := fun h0 ↦ hpne (Prod.ext (by simpa [h0] using hp) h0)
    have htail0 : MvPowerSeries.coeff p.2 (MvPowerSeries.formalExp (cauchyTail A N)) = 0 := by
      rw [MvPowerSeries.formalExp_def,
        PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hc_tail)]
      refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
      cases k with
      | zero => simp [MvPowerSeries.coeff_one, hp2_ne]
      | succ k =>
        by_cases hc : MvPowerSeries.coeff p.2 (cauchyTail A N ^ (k + 1)) = 0
        · simp [hc]
        · exfalso
          obtain ⟨j, hjN, hj⟩ := coeff_tail_cauchy_pow N (k + 1) (Nat.succ_pos k) hc
          have hsum := DFunLike.congr_fun hp (Sum.inl j)
          rw [Finsupp.add_apply, splitFinsupp_apply_inl] at hsum
          have hαj : α j = 0 := Finsupp.notMem_support_iff.mp fun h ↦
            Nat.not_le.mpr (hα j h) hjN
          omega
    rw [htail0, mul_zero]
  · intro hnot; exact absurd hp0_mem hnot

/-- Formal bivariate series $\sum_{w \in \iota} f_w(x) g_w(y)$ in `MvPowerSeries (ℕ ⊕ ℕ) A`,
defined coefficientwise for locally finite families. -/
noncomputable def cauchyProdSeries {ι A : Type*} [CommRing A] (f g : ι → MvPolynomial ℕ A) :
    MvPowerSeries (ℕ ⊕ ℕ) A :=
  fun γ ↦ ∑ᶠ w : ι, MvPowerSeries.coeff γ (inX (f w) * inY (g w))

@[simp] theorem coeff_cauchyProdSeries {ι A : Type*} [CommRing A] (f g : ι → MvPolynomial ℕ A)
    (α β : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (splitFinsupp α β) (cauchyProdSeries f g) =
      ∑ᶠ w : ι, (f w).coeff α * (g w).coeff β := by
  change (cauchyProdSeries f g) (splitFinsupp α β) = _
  simp only [cauchyProdSeries, coeff_inX_mul_inY]

/-- Whenever every monomial coefficient has finite support across `w : ι`, the family
`w ↦ inX (f w) * inY (g w)` is summable in the coefficientwise topology on `MvPowerSeries`
for any `TopologicalSpace A` (with sum `cauchyProdSeries f g`). -/
theorem hasSum_cauchyProdSeries {ι A : Type*} [CommRing A] [TopologicalSpace A]
    (f g : ι → MvPolynomial ℕ A)
    (hfin : ∀ α β : ℕ →₀ ℕ, {w : ι | (f w).coeff α * (g w).coeff β ≠ 0}.Finite) :
    HasSum (fun w : ι ↦ inX (f w) * inY (g w)) (cauchyProdSeries f g) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro γ
  rw [eq_splitFinsupp γ, coeff_cauchyProdSeries]
  simp_rw [coeff_inX_mul_inY]
  set α := γ.comapDomain Sum.inl Sum.inl_injective.injOn
  set β := γ.comapDomain Sum.inr Sum.inr_injective.injOn
  rw [finsum_eq_sum _ (hfin α β)]
  refine hasSum_sum_of_ne_finset_zero fun w hw ↦ ?_
  by_contra hne
  exact hw ((hfin α β).mem_toFinset.mpr hne)

end CauchyKernel

end Papers.arxiv_2311_18099
