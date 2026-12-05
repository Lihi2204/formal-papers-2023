/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/
public import Papers.arxiv_2310_12519.Asymptotics
public import Papers.arxiv_2310_12519.NormalForms
/-!
# Coprime Factorization, Multiplicativity, and CRT Decomposition of Sublattices
Formalizes the coprime factorization and Chinese Remainder Theorem (CRT) decompositions:
1. **Theorem 2.1**: `ZLattice.Sublattice.existsUnique_of_index_mul_coprime`,
   `ZLattice.Sublattice.coprimeComponent`, `ZLattice.Sublattice.indexMulEquivProd`.
2. **Theorem 2.2**: multiplicativity of `sublatticeCount`, `intSublatticeCount`,
   `unimodularClassCount`, and `intUnimodularClassCount`, together with CRT bijections
   `Matrix.hnfSetEquivProd`, `Matrix.snfSetEquivProd`, `Matrix.hnfSetEquivPiPrimeFactors`,
   `Matrix.snfSetEquivPiPrimeFactors`, `Matrix.hnfSetEquivPiDistinctPrimes`,
   `Matrix.snfSetEquivPiDistinctPrimes`, and prime-power intersection decompositions.
3. **Equations `(1.2)` and `(1.3)`**: prime-power evaluations and product formulas for `f_n(m)`
   and `g_n(m)`, via `ZLattice.snfSetPrimePowEquivPartitionTuple`.
4. **Corollary 2.2**: invariant-factor CRT compatibility and multiplicativity/CRT decomposition of
   `ZLattice.InvFactorClass` and `Matrix.HNFInvFactorSet`.
## Source correspondence
Corresponds to `main.tex`:
* Eq. `(1.2)` and `(1.3)` (lines 81–88); Theorem `\label{thm:2.1}` (lines 112–122);
* Theorem `\label{thm:2.2}` and remark (lines 153–164); Corollary `\label{cor:2.2}` (lines 208–212).
-/
@[expose] public section
namespace Papers.arxiv_2310_12519
open Finset
open scoped Function _root_.Matrix Pointwise
/-! ## Submodule CRT Splitting Infrastructure -/
namespace Submodule
open _root_.Submodule
section IntCRT
private lemma bezout_int_comb {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    ∃ a b : ℤ, a * (m₁ : ℤ) + b * (m₂ : ℤ) = 1 := by
  refine ⟨Int.gcdA (m₁ : ℤ) (m₂ : ℤ), Int.gcdB (m₁ : ℤ) (m₂ : ℤ), ?_⟩
  have h := Int.gcd_eq_gcd_ab (m₁ : ℤ) (m₂ : ℤ)
  rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one] at h; linarith
/-- If a `ℤ`-submodule `L` has index dividing `m`, then `(m : ℤ) • ⊤ ≤ L`. -/
theorem smul_top_le_of_index_dvd {A : Type*} [AddCommGroup A] {L : Submodule ℤ A} {m : ℕ}
    (hdvd : L.toAddSubgroup.index ∣ m) : (m : ℤ) • (⊤ : Submodule ℤ A) ≤ L := by
  intro x hx; obtain ⟨y, _, rfl⟩ := (mem_smul_pointwise_iff_exists x (m : ℤ) ⊤).mp hx
  obtain ⟨k, rfl⟩ := hdvd
  have hmem' : ((L.toAddSubgroup.index : ℤ) • y) ∈ L := by
    simpa [natCast_zsmul] using (mem_toAddSubgroup L).mp (L.toAddSubgroup.nsmul_index_mem y)
  rw [show ((L.toAddSubgroup.index * k : ℕ) : ℤ) • y =
    (k : ℤ) • ((L.toAddSubgroup.index : ℤ) • y) by rw [Nat.cast_mul, mul_comm, mul_smul]]
  exact L.smul_mem (k : ℤ) hmem'
/-- Two `ℤ`-submodules containing coprime multiples of `⊤` generate `⊤`. -/
theorem coprime_smul_top_sup_eq_top {A : Type*} [AddCommGroup A] (L₁ L₂ : Submodule ℤ A)
    {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (h₁ : (m₁ : ℤ) • (⊤ : Submodule ℤ A) ≤ L₁)
    (h₂ : (m₂ : ℤ) • (⊤ : Submodule ℤ A) ≤ L₂) : L₁ ⊔ L₂ = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_; obtain ⟨a, b, hab⟩ := bezout_int_comb hcop
  rw [show x = a • ((m₁ : ℤ) • x) + b • ((m₂ : ℤ) • x) by
    rw [smul_smul, smul_smul, ← add_smul, hab, one_smul]]
  exact add_mem_sup (L₁.smul_mem a (h₁ (smul_mem_pointwise_smul x (m₁ : ℤ) ⊤ trivial)))
    (L₂.smul_mem b (h₂ (smul_mem_pointwise_smul x (m₂ : ℤ) ⊤ trivial)))
/-- For coprime `m₁, m₂`, `(L ⊔ m₁ • ⊤) ⊓ (L ⊔ m₂ • ⊤) = L ⊔ (m₁ * m₂) • ⊤`. -/
theorem sup_smul_top_inf_sup_smul_top {A : Type*} [AddCommGroup A] (L : Submodule ℤ A)
    {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    (L ⊔ (m₁ : ℤ) • (⊤ : Submodule ℤ A)) ⊓ (L ⊔ (m₂ : ℤ) • (⊤ : Submodule ℤ A)) =
      L ⊔ ((m₁ * m₂ : ℕ) : ℤ) • (⊤ : Submodule ℤ A) := by
  apply le_antisymm
  · intro x ⟨hx₁, hx₂⟩; obtain ⟨s₁, hs₁, y₁, hy₁, rfl⟩ := mem_sup.mp hx₁
    obtain ⟨u₁, _, rfl⟩ := (mem_smul_pointwise_iff_exists y₁ (m₁ : ℤ) ⊤).mp hy₁
    obtain ⟨s₂, hs₂, y₂, hy₂, hxy⟩ := mem_sup.mp hx₂
    obtain ⟨u₂, _, rfl⟩ := (mem_smul_pointwise_iff_exists y₂ (m₂ : ℤ) ⊤).mp hy₂
    obtain ⟨a, b, hab⟩ := bezout_int_comb hcop
    have hm₂x : (m₂ : ℤ) • (s₁ + (m₁ : ℤ) • u₁) ∈ L ⊔ ((m₁ * m₂ : ℕ) : ℤ) • ⊤ := by
      rw [smul_add, smul_smul, mul_comm (m₂ : ℤ), ← Nat.cast_mul]
      exact add_mem_sup (L.smul_mem _ hs₁) (smul_mem_pointwise_smul u₁ _ ⊤ trivial)
    have hm₁x : (m₁ : ℤ) • (s₁ + (m₁ : ℤ) • u₁) ∈ L ⊔ ((m₁ * m₂ : ℕ) : ℤ) • ⊤ := by
      rw [← hxy, smul_add, smul_smul, ← Nat.cast_mul]
      exact add_mem_sup (L.smul_mem _ hs₂) (smul_mem_pointwise_smul u₂ _ ⊤ trivial)
    rw [show s₁ + (m₁ : ℤ) • u₁ = a • ((m₁ : ℤ) • (s₁ + (m₁ : ℤ) • u₁)) +
      b • ((m₂ : ℤ) • (s₁ + (m₁ : ℤ) • u₁)) by rw [smul_smul, smul_smul, ← add_smul, hab, one_smul]]
    exact add_mem (smul_mem _ a hm₁x) (smul_mem _ b hm₂x)
  · refine le_inf (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> intro x hx <;>
      obtain ⟨y, _, rfl⟩ := (mem_smul_pointwise_iff_exists x ((m₁ * m₂ : ℕ) : ℤ) ⊤).mp hx
    · rw [Nat.cast_mul, show ((m₁ : ℤ) * (m₂ : ℤ)) • y = (m₁ : ℤ) • ((m₂ : ℤ) • y) by rw [mul_smul]]
      exact mem_sup_right (smul_mem_pointwise_smul _ (m₁ : ℤ) ⊤ trivial)
    · rw [Nat.cast_mul, show ((m₁ : ℤ) * (m₂ : ℤ)) • y = (m₂ : ℤ) • ((m₁ : ℤ) • y) by
        rw [mul_comm (m₁ : ℤ), mul_smul]]
      exact mem_sup_right (smul_mem_pointwise_smul _ (m₂ : ℤ) ⊤ trivial)
/-- Recovery of `L₁` from `L₁ ⊓ L₂` when `L₁, L₂` contain coprime multiples of `⊤`. -/
theorem inf_sup_smul_top_eq_left {A : Type*} [AddCommGroup A] {L₁ L₂ : Submodule ℤ A}
    {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (h₁ : (m₁ : ℤ) • (⊤ : Submodule ℤ A) ≤ L₁)
    (h₂ : (m₂ : ℤ) • (⊤ : Submodule ℤ A) ≤ L₂) :
    (L₁ ⊓ L₂) ⊔ (m₁ : ℤ) • (⊤ : Submodule ℤ A) = L₁ := by
  refine le_antisymm (sup_le inf_le_left h₁) fun x hx₁ ↦ ?_
  obtain ⟨a, b, hab⟩ := bezout_int_comb hcop
  rw [show x = b • ((m₂ : ℤ) • x) + a • ((m₁ : ℤ) • x) by
    rw [smul_smul, smul_smul, ← add_smul, add_comm, hab, one_smul]]
  exact add_mem_sup ((L₁ ⊓ L₂).smul_mem b
      ⟨L₁.smul_mem (m₂ : ℤ) hx₁, h₂ (smul_mem_pointwise_smul x (m₂ : ℤ) ⊤ trivial)⟩)
    (smul_mem _ a (smul_mem_pointwise_smul x (m₁ : ℤ) ⊤ trivial))
/-- If `L₁ ⊔ L₂ = ⊤`, then the index of `L₁ ⊓ L₂` is the product of the indices. -/
theorem index_inf_of_sup_eq_top {A : Type*} [AddCommGroup A] {L₁ L₂ : Submodule ℤ A}
    (hsup : L₁ ⊔ L₂ = ⊤) :
    (L₁ ⊓ L₂).toAddSubgroup.index = L₁.toAddSubgroup.index * L₂.toAddSubgroup.index := by
  have hsup' : L₁.toAddSubgroup ⊔ L₂.toAddSubgroup = ⊤ := by
    rw [← sup_toAddSubgroup, hsup, top_toAddSubgroup]
  change (L₁.toAddSubgroup ⊓ L₂.toAddSubgroup).index = _
  rw [AddSubgroup.index_inf, ← AddSubgroup.relIndex_sup_right (H := L₂.toAddSubgroup),
    sup_comm, hsup', AddSubgroup.relIndex_top_right]
private lemma coprime_of_smul_top_le {A : Type*} [AddCommGroup A] {L : Submodule ℤ A}
    {m₁ m₂ : ℕ} (hfin : L.toAddSubgroup.index ≠ 0) (hle : (m₁ : ℤ) • (⊤ : Submodule ℤ A) ≤ L)
    (hcop : m₁.Coprime m₂) : L.toAddSubgroup.index.Coprime m₂ := by
  let _ : L.toAddSubgroup.FiniteIndex := ⟨hfin⟩
  have hfin_q : Finite (A ⧸ L.toAddSubgroup) := AddSubgroup.finite_quotient_of_finiteIndex
  refine Nat.coprime_of_dvd fun p hp hpL hpm₂ ↦ ?_; rw [AddSubgroup.index_eq_card] at hpL
  obtain ⟨q, hq⟩ := @exists_prime_addOrderOf_dvd_card' _ _ _ _ ⟨hp⟩ hpL
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hm₁_zero : m₁ • (x : A ⧸ L.toAddSubgroup) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    simpa [natCast_zsmul] using hle (smul_mem_pointwise_smul x (m₁ : ℤ) ⊤ trivial)
  exact hp.not_dvd_one
    (hcop ▸ Nat.dvd_gcd (hq ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm₁_zero) hpm₂)
/-- The index of `L ⊔ m₁ • ⊤` equals `m₁` when `L` has index `m₁ * m₂ > 0` with `m₁.Coprime m₂`.
-/
theorem index_sup_smul_top_eq {A : Type*} [AddCommGroup A] {L : Submodule ℤ A} {m₁ m₂ : ℕ}
    (hm₁₂ : L.toAddSubgroup.index = m₁ * m₂) (hm : 0 < m₁ * m₂) (hcop : m₁.Coprime m₂) :
    (L ⊔ (m₁ : ℤ) • (⊤ : Submodule ℤ A)).toAddSubgroup.index = m₁ := by
  set L₁ := L ⊔ (m₁ : ℤ) • (⊤ : Submodule ℤ A); set L₂ := L ⊔ (m₂ : ℤ) • (⊤ : Submodule ℤ A)
  have hinf : L₁ ⊓ L₂ = L := by
    rw [sup_smul_top_inf_sup_smul_top L hcop, sup_eq_left]
    exact smul_top_le_of_index_dvd (by rw [hm₁₂])
  have hsup : L₁ ⊔ L₂ = ⊤ := coprime_smul_top_sup_eq_top L₁ L₂ hcop le_sup_right le_sup_right
  have hprod : L₁.toAddSubgroup.index * L₂.toAddSubgroup.index = m₁ * m₂ := by
    rw [← index_inf_of_sup_eq_top hsup, hinf, hm₁₂]
  have h1 := coprime_of_smul_top_le (left_ne_zero_of_mul (hprod.trans_ne hm.ne')) le_sup_right hcop
  have h2 := (coprime_of_smul_top_le
    (right_ne_zero_of_mul (hprod.trans_ne hm.ne')) le_sup_right hcop.symm).symm
  exact Nat.dvd_antisymm (h1.dvd_of_dvd_mul_right ⟨L₂.toAddSubgroup.index, hprod.symm⟩)
    (h2.dvd_of_dvd_mul_right ⟨m₂, hprod⟩)
/-- Index of a finite infimum of submodules of pairwise coprime indices equals the product. -/
theorem index_iInf_finset_eq_prod {A : Type*} [AddCommGroup A] {ι : Type*} (q : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on q))
    (f : ∀ i : ι, {Lᵢ : Submodule ℤ A // Lᵢ.toAddSubgroup.index = q i}) (s : Finset ι) :
    (⨅ i ∈ s, (f i).1).toAddSubgroup.index = ∏ i ∈ s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.prod_insert ha]
    have hsup : (f a).1 ⊔ (⨅ i ∈ s, (f i).1) = ⊤ := coprime_smul_top_sup_eq_top _ _
      (Nat.Coprime.prod_right fun i hi ↦ hcop (ne_of_mem_of_not_mem hi ha).symm)
      (smul_top_le_of_index_dvd (by rw [(f a).2])) (smul_top_le_of_index_dvd (by rw [ih]))
    rw [index_inf_of_sup_eq_top hsup, (f a).2, ih]
/-- A submodule of index `∏ i, q i` equals the infimum of its `q i`-components. -/
theorem iInf_sup_smul_top_univ_eq {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]
    {L : Submodule ℤ A} (q : ι → ℕ) (hcop : Pairwise (Nat.Coprime on q))
    (hL : L.toAddSubgroup.index = ∏ i, q i) :
    (⨅ i : ι, (L ⊔ (q i : ℤ) • (⊤ : Submodule ℤ A))) = L := by
  classical
  have hind : ∀ s : Finset ι, (⨅ i ∈ s, (L ⊔ (q i : ℤ) • (⊤ : Submodule ℤ A))) =
      L ⊔ ((∏ i ∈ s, q i : ℕ) : ℤ) • (⊤ : Submodule ℤ A) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.iInf_insert, ih, Finset.prod_insert ha]
      exact sup_smul_top_inf_sup_smul_top L
        (Nat.Coprime.prod_right fun i hi ↦ hcop (ne_of_mem_of_not_mem hi ha).symm)
  have h := hind Finset.univ; simp only [Finset.mem_univ, iInf_true] at h
  rw [h, sup_eq_left]; exact smul_top_le_of_index_dvd (by rw [hL])
/-- Finite-product CRT bijection for `ℤ`-submodules of pairwise coprime positive indices. -/
noncomputable def indexProdEquivPi (A : Type*) [AddCommGroup A] {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hcop : Pairwise (Nat.Coprime on q)) :
    {L : Submodule ℤ A // L.toAddSubgroup.index = ∏ i, q i} ≃
      ∀ i : ι, {Lᵢ : Submodule ℤ A // Lᵢ.toAddSubgroup.index = q i} where
  toFun L i := ⟨L.1 ⊔ (q i : ℤ) • (⊤ : Submodule ℤ A), by
    classical
    have hprod : ∏ j, q j = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    exact index_sup_smul_top_eq (L.2.trans hprod) (mul_pos (hq i) (Finset.prod_pos fun j _ ↦ hq j))
      (Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm)⟩
  invFun f := ⟨⨅ i : ι, (f i).1, by simpa using index_iInf_finset_eq_prod q hcop f Finset.univ⟩
  left_inv L := Subtype.ext <| by dsimp only; exact iInf_sup_smul_top_univ_eq q hcop L.2
  right_inv f := funext fun a ↦ Subtype.ext <| by
    classical
    dsimp only
    have hsplit : (⨅ i : ι, (f i).1) = (f a).1 ⊓ ⨅ i ∈ Finset.univ.erase a, (f i).1 := by
      calc (⨅ i : ι, (f i).1) = ⨅ i ∈ (Finset.univ : Finset ι), (f i).1 := by simp
        _ = ⨅ i ∈ insert a (Finset.univ.erase a), (f i).1 := by
            rw [Finset.insert_erase (Finset.mem_univ a)]
        _ = (f a).1 ⊓ ⨅ i ∈ Finset.univ.erase a, (f i).1 := Finset.iInf_insert _ _ _
    have hidx := index_iInf_finset_eq_prod q hcop f (Finset.univ.erase a)
    rw [hsplit]; exact inf_sup_smul_top_eq_left
      (Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm)
      (smul_top_le_of_index_dvd (by rw [(f a).2])) (smul_top_le_of_index_dvd (by rw [← hidx]))
@[simp] theorem indexProdEquivPi_apply (A : Type*) [AddCommGroup A] {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hcop : Pairwise (Nat.Coprime on q))
    (L : {L : Submodule ℤ A // L.toAddSubgroup.index = ∏ i, q i}) (i : ι) :
    ((indexProdEquivPi A q hq hcop L i : Submodule ℤ A)) = L.1 ⊔ (q i : ℤ) • (⊤ : Submodule ℤ A) :=
  rfl
/-- Chinese Remainder isomorphism `(A ⧸ (L₁ ⊓ L₂)) ≃+ (A ⧸ L₁) × (A ⧸ L₂)` when `L₁ ⊔ L₂ = ⊤`. -/
noncomputable def quotientInfAddEquivProd {A : Type*} [AddCommGroup A]
    {L₁ L₂ : Submodule ℤ A} (hsup : L₁ ⊔ L₂ = ⊤) : (A ⧸ (L₁ ⊓ L₂)) ≃+ (A ⧸ L₁) × (A ⧸ L₂) :=
  let φ : A →ₗ[ℤ] (A ⧸ L₁) × (A ⧸ L₂) := L₁.mkQ.prod L₂.mkQ
  have hker : LinearMap.ker φ = L₁ ⊓ L₂ := by ext x; simp [φ]
  have hsurj : Function.Surjective φ := by
    rintro ⟨q₁, q₂⟩; obtain ⟨x₁, rfl⟩ := _root_.Submodule.Quotient.mk_surjective L₁ q₁
    obtain ⟨x₂, rfl⟩ := _root_.Submodule.Quotient.mk_surjective L₂ q₂
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := mem_sup.mp (show x₂ - x₁ ∈ L₁ ⊔ L₂ by rw [hsup]; trivial)
    refine ⟨x₁ + u₁, Prod.ext (by simp [φ, hu₁]) ?_⟩
    have heq : x₁ + u₁ - x₂ = -u₂ := by
      rw [show x₁ + u₁ - x₂ = u₁ - (x₂ - x₁) by abel, ← hsum]; abel
    change _root_.Submodule.Quotient.mk (x₁ + u₁) = _root_.Submodule.Quotient.mk x₂
    rw [_root_.Submodule.Quotient.eq, heq]; exact L₂.neg_mem hu₂
  ((quotEquivOfEq (LinearMap.ker φ) (L₁ ⊓ L₂) hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).toAddEquiv
end IntCRT
end Submodule
/-! ## Theorem 2.1: Coprime Factorization of Sublattices -/
namespace ZLattice
open _root_.ZLattice
namespace Sublattice
section CoprimeFactorization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
  [DiscreteTopology Λ]
/-- The `m`-component `S ⊔ (m : ℤ) • Λ` of a sublattice `S` of `Λ`. -/
def coprimeComponent (S : Sublattice Λ) (m : ℕ) : Sublattice Λ where
  toSubmodule := S.toSubmodule ⊔ (m : ℤ) • Λ
  le_ambient := sup_le S.le_ambient (Submodule.smul_le_self_of_tower (m : ℤ) Λ)
  isZLattice := by
    have hMΛ := sup_le S.le_ambient (Submodule.smul_le_self_of_tower (m : ℤ) Λ)
    let _ : DiscreteTopology ↥(S.toSubmodule ⊔ (m : ℤ) • Λ) :=
      DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hMΛ)
        (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective hMΛ)
    exact ⟨top_unique (S.isZLattice.span_top ▸ Submodule.span_mono (by simp))⟩
/-- Definitional equation unfolding `ZLattice.Sublattice.coprimeComponent`. -/
theorem coprimeComponent_def (S : Sublattice Λ) (m : ℕ) :
    (S.coprimeComponent m).toSubmodule = S.toSubmodule ⊔ (m : ℤ) • Λ := rfl
@[simp] theorem toSubmodule_coprimeComponent (S : Sublattice Λ) (m : ℕ) :
    (S.coprimeComponent m).toSubmodule = S.toSubmodule ⊔ (m : ℤ) • Λ := rfl
theorem le_coprimeComponent (S : Sublattice Λ) (m : ℕ) : S ≤ S.coprimeComponent m :=
  Sublattice.le_def.mpr le_sup_left
/-- Preimage of `S.coprimeComponent m` inside `Λ`. -/
theorem comap_coprimeComponent (S : Sublattice Λ) (m : ℕ) :
    (S.coprimeComponent m).toSubmodule.comap Λ.subtype =
      S.toSubmodule.comap Λ.subtype ⊔ (m : ℤ) • (⊤ : Submodule ℤ Λ) := by
  apply le_antisymm
  · intro ⟨x, hx⟩ hmem; obtain ⟨s, hs, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y (m : ℤ) Λ).mp hy
    rw [show (⟨x, hx⟩ : Λ) = ⟨s, S.le_ambient hs⟩ + (m : ℤ) • ⟨z, hz⟩ from Subtype.ext hxy.symm]
    exact Submodule.add_mem_sup hs (Submodule.smul_mem_pointwise_smul _ (m : ℤ) ⊤ trivial)
  · refine sup_le (Submodule.comap_mono le_sup_left) fun ⟨x, hx⟩ hmem ↦ ?_
    obtain ⟨y, _, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists (⟨x, hx⟩ : Λ) (m : ℤ) ⊤).mp hmem
    exact Submodule.mem_sup_right ⟨y.1, y.2, congrArg Subtype.val hyx⟩
private lemma map_comap_sublattice (S : Sublattice Λ) :
    (S.toSubmodule.comap Λ.subtype).map Λ.subtype = S.toSubmodule :=
  Submodule.map_comap_eq_of_le (Λ.range_subtype.symm ▸ S.le_ambient)
private lemma relIndex_eq_relIndex_comap (S Λ' : Sublattice Λ) :
    S.toSubmodule.toAddSubgroup.relIndex Λ'.toSubmodule.toAddSubgroup =
      (S.toSubmodule.comap Λ.subtype).toAddSubgroup.relIndex
        (Λ'.toSubmodule.comap Λ.subtype).toAddSubgroup := by
  have hmap : (Λ'.toSubmodule.comap Λ.subtype).toAddSubgroup.map Λ.subtype.toAddMonoidHom =
      Λ'.toSubmodule.toAddSubgroup := by
    ext x; simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
      LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Λ'.le_ambient hx, hx⟩⟩
  change _ = (S.toSubmodule.toAddSubgroup.comap Λ.subtype.toAddMonoidHom).relIndex _
  rw [AddSubgroup.relIndex_comap, hmap]
/-- Intersection of the two coprime components recovers `S`. -/
theorem toSubmodule_eq_coprimeComponent_inf {S : Sublattice Λ} {m₁ m₂ : ℕ}
    (hm₁₂ : S.index = m₁ * m₂) (hcop : m₁.Coprime m₂) :
    S.toSubmodule = (S.coprimeComponent m₁).toSubmodule ⊓ (S.coprimeComponent m₂).toSubmodule := by
  have hcomap := Submodule.sup_smul_top_inf_sup_smul_top (S.toSubmodule.comap Λ.subtype) hcop
  have hle : ((m₁ * m₂ : ℕ) : ℤ) • (⊤ : Submodule ℤ Λ) ≤ S.toSubmodule.comap Λ.subtype :=
    Submodule.smul_top_le_of_index_dvd (by rw [← S.index_def, hm₁₂])
  rw [sup_eq_left.mpr hle, ← comap_coprimeComponent, ← comap_coprimeComponent] at hcomap
  have hmap := congrArg (Submodule.map Λ.subtype) hcomap
  rw [Submodule.map_inf _ Λ.injective_subtype, map_comap_sublattice, map_comap_sublattice,
    map_comap_sublattice] at hmap; exact hmap.symm
/-- The two coprime components generate `Λ`: `Λ₁.toSubmodule ⊔ Λ₂.toSubmodule = Λ`. -/
theorem coprimeComponent_sup_eq_ambient (S : Sublattice Λ) {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    (S.coprimeComponent m₁).toSubmodule ⊔ (S.coprimeComponent m₂).toSubmodule = Λ := by
  have hsup := Submodule.coprime_smul_top_sup_eq_top
    ((S.coprimeComponent m₁).toSubmodule.comap Λ.subtype)
    ((S.coprimeComponent m₂).toSubmodule.comap Λ.subtype) hcop
    (by rw [comap_coprimeComponent]; exact le_sup_right)
    (by rw [comap_coprimeComponent]; exact le_sup_right)
  have hmap := congrArg (Submodule.map Λ.subtype) hsup
  rw [Submodule.map_sup, map_comap_sublattice, map_comap_sublattice, Submodule.map_top,
    Submodule.range_subtype] at hmap; exact hmap
variable [FiniteDimensional ℝ E] [IsZLattice ℝ Λ]
/-- Infimum of two sublattices of `Λ` as a sublattice. -/
noncomputable instance instMin : Min (Sublattice Λ) where
  min S₁ S₂ :=
    let m : ℕ := S₁.index * S₂.index
    have hle : S₁.toSubmodule ⊓ S₂.toSubmodule ≤ Λ := inf_le_left.trans S₁.le_ambient
    ⟨S₁.toSubmodule ⊓ S₂.toSubmodule, hle, by
      let _ : DiscreteTopology ↥(S₁.toSubmodule ⊓ S₂.toSubmodule) :=
        DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
          (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective hle)
      refine ⟨top_unique ?_⟩
      rw [← IsZLattice.span_top (K := ℝ) (L := Λ), Submodule.span_le]; intro x hx
      have hmem : ∀ T : Sublattice Λ, (T.index : ℤ) • x ∈ T.toSubmodule := fun T ↦ by
        simpa [T.index_def, natCast_zsmul] using
          (T.toSubmodule.comap Λ.subtype).toAddSubgroup.nsmul_index_mem (⟨x, hx⟩ : Λ)
      have hm_mem : (m : ℤ) • x ∈ S₁.toSubmodule ⊓ S₂.toSubmodule :=
        ⟨by rw [show ((S₁.index * S₂.index : ℕ) : ℤ) • x = (S₂.index : ℤ) • ((S₁.index : ℤ) • x)
              by rw [Nat.cast_mul, mul_comm (S₁.index : ℤ) _, mul_smul]]
            exact S₁.toSubmodule.smul_mem _ (hmem S₁),
         by rw [show ((S₁.index * S₂.index : ℕ) : ℤ) • x = (S₁.index : ℤ) • ((S₂.index : ℤ) • x)
              by rw [Nat.cast_mul, mul_smul]]; exact S₂.toSubmodule.smul_mem _ (hmem S₂)⟩
      have hinv := Submodule.smul_mem _ (m : ℝ)⁻¹ (by exact_mod_cast Submodule.subset_span hm_mem :
        (m : ℝ) • x ∈ Submodule.span ℝ ((S₁.toSubmodule ⊓ S₂.toSubmodule : Submodule ℤ E) : Set E))
      rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (mul_pos S₁.index_pos S₂.index_pos).ne')] at hinv⟩
@[simp] theorem toSubmodule_inf (S₁ S₂ : Sublattice Λ) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl
/-- When `[Λ : S₁]` and `[Λ : S₂]` are coprime, `(S₁ ⊓ S₂).index = m₁ * m₂`. -/
theorem index_inf_of_coprime {S₁ S₂ : Sublattice Λ} {m₁ m₂ : ℕ}
    (hm₁ : S₁.index = m₁) (hm₂ : S₂.index = m₂) (hcop : m₁.Coprime m₂) :
    (S₁ ⊓ S₂).index = m₁ * m₂ := by
  have hsup := Submodule.coprime_smul_top_sup_eq_top _ _ hcop
    (Submodule.smul_top_le_of_index_dvd (by rw [← S₁.index_def, hm₁]))
    (Submodule.smul_top_le_of_index_dvd (by rw [← S₂.index_def, hm₂]))
  rw [index_def, toSubmodule_inf, Submodule.comap_inf]
  exact (Submodule.index_inf_of_sup_eq_top hsup).trans
    (by rw [← S₁.index_def, ← S₂.index_def, hm₁, hm₂])
/-- The `m₁`-component `S.coprimeComponent m₁` has index `m₁` when `S.index = m₁ * m₂` with
`m₁.Coprime m₂`. -/
theorem index_coprimeComponent {S : Sublattice Λ} {m₁ m₂ : ℕ}
    (hm₁₂ : S.index = m₁ * m₂) (hcop : m₁.Coprime m₂) : (S.coprimeComponent m₁).index = m₁ := by
  rw [index_def, comap_coprimeComponent]
  exact Submodule.index_sup_smul_top_eq hm₁₂ (hm₁₂ ▸ S.index_pos) hcop
/-- Relative index of `S` inside `S.coprimeComponent m₁` equals `m₂`. -/
theorem relIndex_coprimeComponent {S : Sublattice Λ} {m₁ m₂ : ℕ}
    (hm₁₂ : S.index = m₁ * m₂) (hcop : m₁.Coprime m₂) :
    S.toSubmodule.toAddSubgroup.relIndex
      (S.coprimeComponent m₁).toSubmodule.toAddSubgroup = m₂ := by
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hm₁₂ ▸ S.index_pos).ne')
  rw [relIndex_eq_relIndex_comap S (S.coprimeComponent m₁)]
  have hmul := AddSubgroup.relIndex_mul_index
    (show (S.toSubmodule.comap Λ.subtype).toAddSubgroup ≤
      ((S.coprimeComponent m₁).toSubmodule.comap Λ.subtype).toAddSubgroup from
        Submodule.comap_mono (S.le_coprimeComponent m₁))
  change _ * (S.coprimeComponent m₁).index = S.index at hmul
  rw [index_coprimeComponent hm₁₂ hcop, hm₁₂, mul_comm m₁ m₂] at hmul
  exact Nat.eq_of_mul_eq_mul_right hm₁_pos hmul
/-- **Theorem 2.1**: Let `S` be a sublattice of `Λ` with index `m₁ * m₂` where `m₁` and `m₂` are
coprime. Then there exists a unique sublattice `Λ'` of `Λ` containing `S` such that
`[Λ : Λ'] = m₁` and `[Λ' : S] = m₂`. -/
theorem existsUnique_of_index_mul_coprime (S : Sublattice Λ) {m₁ m₂ : ℕ}
    (hm₁₂ : S.index = m₁ * m₂) (hcop : m₁.Coprime m₂) :
    ∃! Λ' : Sublattice Λ, S ≤ Λ' ∧ Λ'.index = m₁ ∧
      S.toSubmodule.toAddSubgroup.relIndex Λ'.toSubmodule.toAddSubgroup = m₂ := by
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hm₁₂ ▸ S.index_pos).ne')
  let Λ₁ := S.coprimeComponent m₁; have hidx := index_coprimeComponent hm₁₂ hcop
  refine ⟨Λ₁, ⟨S.le_coprimeComponent m₁, hidx, relIndex_coprimeComponent hm₁₂ hcop⟩, ?_⟩
  rintro Λ' ⟨hSΛ', hΛ'_idx, -⟩
  have hcomap_le : Λ₁.toSubmodule.comap Λ.subtype ≤ Λ'.toSubmodule.comap Λ.subtype := by
    rw [comap_coprimeComponent]; exact sup_le (Submodule.comap_mono hSΛ')
      (Submodule.smul_top_le_of_index_dvd (by rw [← Λ'.index_def, hΛ'_idx]))
  have hmul := AddSubgroup.relIndex_mul_index
    (show (Λ₁.toSubmodule.comap Λ.subtype).toAddSubgroup ≤
      (Λ'.toSubmodule.comap Λ.subtype).toAddSubgroup from hcomap_le)
  change _ * Λ'.index = Λ₁.index at hmul; rw [hΛ'_idx, hidx] at hmul
  have hle' : Λ'.toSubmodule.comap Λ.subtype ≤ Λ₁.toSubmodule.comap Λ.subtype :=
    AddSubgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right hm₁_pos (by simpa using hmul))
  apply Sublattice.ext
  rw [← map_comap_sublattice Λ', le_antisymm hle' hcomap_le, map_comap_sublattice Λ₁]
/-- Sublattice-relative formulation of **Theorem 2.1**. -/
theorem existsUnique_sublattice_of_index_mul_coprime (S : Sublattice Λ) {m₁ m₂ : ℕ}
    (hm₁₂ : S.index = m₁ * m₂) (hcop : m₁.Coprime m₂) :
    ∃! Λ' : Sublattice Λ, ∃ hle : S ≤ Λ', Λ'.index = m₁ ∧
      (⟨S.toSubmodule, hle, S.isZLattice⟩ : Sublattice Λ'.toSubmodule).index = m₂ := by
  obtain ⟨Λ', ⟨hle, hidx, hrel⟩, huniq⟩ := existsUnique_of_index_mul_coprime S hm₁₂ hcop
  refine ⟨Λ', ⟨hle, hidx, by simpa [index_eq_relIndex] using hrel⟩,
    fun Λ'' ⟨hle'', hidx'', hrel''⟩ ↦ huniq Λ'' ⟨hle'', hidx'', ?_⟩⟩
  simpa [index_eq_relIndex] using hrel''
end CoprimeFactorization
section IndexBijection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- **Bijection from Theorem 2.1**: for coprime `m₁, m₂`, sublattices of `Λ` of index `m₁ * m₂`
are in bijection with pairs of sublattices of indices `m₁` and `m₂`. -/
noncomputable def indexMulEquivProd (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) : {S : Sublattice Λ // S.index = m₁ * m₂} ≃
      {S₁ : Sublattice Λ // S₁.index = m₁} × {S₂ : Sublattice Λ // S₂.index = m₂} where
  toFun S :=
    (⟨S.1.coprimeComponent m₁, index_coprimeComponent S.2 hcop⟩,
     ⟨S.1.coprimeComponent m₂, index_coprimeComponent (S.2.trans (mul_comm m₁ m₂)) hcop.symm⟩)
  invFun p := ⟨p.1.1 ⊓ p.2.1, index_inf_of_coprime p.1.2 p.2.2 hcop⟩
  left_inv S := Subtype.ext <| Sublattice.ext <| by
    simpa [toSubmodule_inf] using (toSubmodule_eq_coprimeComponent_inf S.2 hcop).symm
  right_inv p := by
    have hstep : ∀ {S₁ S₂ : Sublattice Λ} {a b : ℕ}, S₁.index = a → S₂.index = b → a.Coprime b →
        ((S₁ ⊓ S₂).coprimeComponent a).toSubmodule = S₁.toSubmodule := by
      intro S₁ S₂ a b ha hb hcab
      have h := Submodule.inf_sup_smul_top_eq_left hcab
        (Submodule.smul_top_le_of_index_dvd (by rw [← S₁.index_def, ha]))
        (Submodule.smul_top_le_of_index_dvd (by rw [← S₂.index_def, hb]))
      rw [← Submodule.comap_inf, ← toSubmodule_inf, ← comap_coprimeComponent (S₁ ⊓ S₂) a] at h
      have hm := congrArg (Submodule.map Λ.subtype) h
      rwa [map_comap_sublattice, map_comap_sublattice] at hm
    exact Prod.ext (Subtype.ext <| Sublattice.ext <| hstep p.1.2 p.2.2 hcop)
      (Subtype.ext <| Sublattice.ext <| by
        have hcomm : p.1.1 ⊓ p.2.1 = p.2.1 ⊓ p.1.1 := Sublattice.ext (inf_comm _ _)
        dsimp only; rw [hcomm]; exact hstep p.2.2 p.1.2 hcop.symm)
@[simp] theorem indexMulEquivProd_apply_fst (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (S : {S : Sublattice Λ // S.index = m₁ * m₂}) :
    (indexMulEquivProd Λ hcop S).1.1 = S.1.coprimeComponent m₁ := rfl
@[simp] theorem indexMulEquivProd_apply_snd (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (S : {S : Sublattice Λ // S.index = m₁ * m₂}) :
    (indexMulEquivProd Λ hcop S).2.1 = S.1.coprimeComponent m₂ := rfl
@[simp] theorem indexMulEquivProd_symm_apply (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (p : {S₁ : Sublattice Λ // S₁.index = m₁} × {S₂ : Sublattice Λ // S₂.index = m₂}) :
    ((indexMulEquivProd Λ hcop).symm p).1 = p.1.1 ⊓ p.2.1 := rfl
end IndexBijection
end Sublattice
end ZLattice
/-! ## Theorem 2.2: Multiplicativity and CRT Bijections for HNF and SNF -/
namespace Matrix
open _root_.Matrix
section HNFCRT
private lemma diag_eq_one_of_prod_eq_one {n : ℕ} {M : Fin n → ℤ} (hpos : ∀ k, 0 < M k)
    (hprod : ∏ k, M k = 1) (k : Fin n) : M k = 1 := by
  have hle : M k ≤ ∏ t : Fin n, M t := by
    rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ k)]
    have hrest : 1 ≤ ∏ t ∈ Finset.univ.erase k, M t := by
      have : 0 < ∏ t ∈ Finset.univ.erase k, M t := Finset.prod_pos fun t _ ↦ hpos t
      omega
    exact le_mul_of_one_le_right (hpos k).le hrest
  have hk := hpos k; omega
/-- Transport `Matrix.HNFSet` along an equality of determinants, preserving the matrix. -/
def HNFSet.congr (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) : HNFSet n m₁ ≃ HNFSet n m₂ where
  toFun H := ⟨H.1, H.isRowHNF, H.det_eq.trans (congrArg Nat.cast h)⟩
  invFun H := ⟨H.1, H.isRowHNF, H.det_eq.trans (congrArg Nat.cast h.symm)⟩
  left_inv _ := HNFSet.ext rfl
  right_inv _ := HNFSet.ext rfl
@[simp] theorem HNFSet.coe_congr (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (H : HNFSet n m₁) :
    (HNFSet.congr n h H).1 = H.1 := rfl
/-- The identity matrix is the unique element of `Matrix.HNFSet n 1`. -/
instance HNFSet.uniqueOne (n : ℕ) : Unique (HNFSet n 1) where
  default := ⟨1, IsRowHNF.one, by simp⟩
  uniq H := HNFSet.ext <| Matrix.ext fun i j ↦ by
    let M := H.1; have hM : (Matrix.IsRowHNF M) := H.isRowHNF
    have hdiag := diag_eq_one_of_prod_eq_one (Matrix.IsRowHNF.diag_pos hM)
      ((Matrix.IsRowHNF.det_eq_prod_diag hM).symm.trans (H.det_eq.trans Nat.cast_one))
    change M i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := (Matrix.IsRowHNF.nonneg_of_lt hM) hij; have hlt :=
      (Matrix.IsRowHNF.lt_diag_of_lt hM) hij
      rw [hdiag j] at hlt; rw [Matrix.one_apply_ne hij.ne]; omega
    · rw [hdiag i, Matrix.one_apply_eq]
    · rw [(Matrix.IsRowHNF.isUpperTriangular hM) hij, Matrix.one_apply_ne hij.ne']
/-- Every diagonal entry of a row-HNF matrix of prime-power determinant `p ^ r` is a power of `p`
with exponent at most `r`. -/
theorem HNFSet.exists_diag_eq_prime_pow {n p r : ℕ} (hp : p.Prime) (H : HNFSet n (p ^ r))
    (i : Fin n) : ∃ k ≤ r, H.1 i i = (p ^ k : ℤ) := by
  let M := H.1; have hM : (Matrix.IsRowHNF M) := H.isRowHNF
  have hdet : ∏ j : Fin n, M j j = ((p ^ r : ℕ) : ℤ) :=
    (Matrix.IsRowHNF.det_eq_prod_diag hM).symm.trans H.det_eq
  have hdvd : M i i ∣ ((p ^ r : ℕ) : ℤ) := hdet ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp <| Int.natCast_dvd.mp
    (show ((M i i).natAbs : ℤ) ∣ ((p ^ r : ℕ) : ℤ) by
      rwa [Int.natCast_natAbs, abs_of_nonneg ((Matrix.IsRowHNF.diag_pos hM) i).le])
  refine ⟨k, hk_le, ?_⟩
  have hcast : ((M i i).natAbs : ℤ) = (p ^ k : ℤ) := congrArg Nat.cast hk_eq
  rwa [Int.natAbs_of_nonneg ((Matrix.IsRowHNF.diag_pos hM) i).le] at hcast
private lemma hnf_pos_of_prod {n : ℕ} {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (H : HNFSet n (∏ i, q i)) (i : ι) : 0 < q i := by
  by_contra h0; have hqi : q i = 0 := by omega
  have := (Matrix.IsRowHNF.det_pos H.isRowHNF); have := H.det_eq
  have hzero : ∏ t, q t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hqi; omega
/-- General finite-product CRT bijection for `Matrix.HNFSet` along pairwise coprime moduli. -/
noncomputable def hnfSetEquivPiOfPairwiseCoprime (n : ℕ) {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) : HNFSet n (∏ i, q i) ≃ ∀ i : ι, HNFSet n (q i) :=
  if hq : ∀ i, 0 < q i then
    (hnfSetEquivSubmodule n (Finset.prod_pos fun i _ ↦ hq i)).trans
      ((Submodule.indexProdEquivPi (Fin n → ℤ) q hq hcop).trans
        (Equiv.piCongrRight fun i ↦ (hnfSetEquivSubmodule n (hq i)).symm))
  else
    let _ : IsEmpty (HNFSet n (∏ i, q i)) := ⟨fun H ↦ by exact hq (hnf_pos_of_prod H)⟩
    let _ : IsEmpty (∀ i : ι, HNFSet n (q i)) := ⟨fun f ↦ by
      exact hq fun i ↦ by
        have hpos := Matrix.IsRowHNF.det_pos (f i).isRowHNF
        have hdet := (f i).det_eq
        omega⟩
    Equiv.equivOfIsEmpty _ _
@[simp] theorem rowLattice_hnfSetEquivPiOfPairwiseCoprime_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (Nat.Coprime on q)) (H : HNFSet n (∏ i, q i)) (i : ι) :
    (Matrix.rowLattice ((hnfSetEquivPiOfPairwiseCoprime n q hcop H i).1)) =
      (Matrix.rowLattice H.1) ⊔ (q i : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  have hq : ∀ j, 0 < q j := hnf_pos_of_prod H
  rw [hnfSetEquivPiOfPairwiseCoprime, dite_eq_left hq, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.piCongrRight_apply]
  have h := congrArg (fun L : {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index = q i} ↦ L.1)
    ((hnfSetEquivSubmodule n (hq i)).apply_symm_apply
      (Submodule.indexProdEquivPi (Fin n → ℤ) q hq hcop
        (hnfSetEquivSubmodule n (Finset.prod_pos fun j _ ↦ hq j) H) i))
  rwa [hnfSetEquivSubmodule_apply, Submodule.indexProdEquivPi_apply,
    hnfSetEquivSubmodule_apply] at h
/-- **Binary CRT bijection for HNF matrices**: for coprime `a, b : ℕ`,
`Matrix.HNFSet n (a * b) ≃ Matrix.HNFSet n a × Matrix.HNFSet n b`. -/
noncomputable def hnfSetEquivProd (n : ℕ) {a b : ℕ} (hcop : a.Coprime b) :
    HNFSet n (a * b) ≃ HNFSet n a × HNFSet n b :=
  let q : Bool → ℕ := fun c ↦ if c then a else b
  have hprod : a * b = ∏ c : Bool, q c := by simp [q]
  have hcop_q : Pairwise (Nat.Coprime on q) := fun c₁ c₂ hne ↦ by
    cases c₁ <;> cases c₂ <;> first | exact absurd rfl hne | exact hcop | exact hcop.symm
  let eBool : (∀ c : Bool, HNFSet n (q c)) ≃ HNFSet n a × HNFSet n b :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p c ↦ if hc : c then HNFSet.congr n (by simp [q, hc]) p.1
        else HNFSet.congr n (by simp [q, hc]) p.2
      left_inv := fun f ↦ funext fun c ↦ by cases c <;> simp [HNFSet.ext_iff]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (HNFSet.ext rfl) (HNFSet.ext rfl) }
  (HNFSet.congr n hprod).trans ((hnfSetEquivPiOfPairwiseCoprime n q hcop_q).trans eBool)
@[simp] theorem rowLattice_hnfSetEquivProd_fst {n a b : ℕ} (hcop : a.Coprime b)
    (H : HNFSet n (a * b)) : (Matrix.rowLattice ((hnfSetEquivProd n hcop H).1.1)) =
      (Matrix.rowLattice H.1) ⊔ (a : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  rw [hnfSetEquivProd, Equiv.trans_apply, Equiv.trans_apply]
  exact (rowLattice_hnfSetEquivPiOfPairwiseCoprime_apply _ _ _ true).trans rfl
@[simp] theorem rowLattice_hnfSetEquivProd_snd {n a b : ℕ} (hcop : a.Coprime b)
    (H : HNFSet n (a * b)) : (Matrix.rowLattice ((hnfSetEquivProd n hcop H).2.1)) =
      (Matrix.rowLattice H.1) ⊔ (b : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  rw [hnfSetEquivProd, Equiv.trans_apply, Equiv.trans_apply]
  exact (rowLattice_hnfSetEquivPiOfPairwiseCoprime_apply _ _ _ false).trans rfl
theorem rowLattice_hnfSetEquivProd_inf {n a b : ℕ} (hcop : a.Coprime b) (H : HNFSet n (a * b)) :
    (Matrix.rowLattice ((hnfSetEquivProd n hcop H).1.1)) ⊓ (Matrix.rowLattice
      ((hnfSetEquivProd n hcop H).2.1)) =
      (Matrix.rowLattice H.1) := by
  rw [rowLattice_hnfSetEquivProd_fst, rowLattice_hnfSetEquivProd_snd,
    Submodule.sup_smul_top_inf_sup_smul_top (Matrix.rowLattice H.1) hcop, sup_eq_left]
  have hidx : (Matrix.rowLattice H.1).toAddSubgroup.index = a * b := by
    rw [index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H.isRowHNF), H.det_eq,
      Int.natAbs_natCast]
  exact Submodule.smul_top_le_of_index_dvd (by rw [hidx])
theorem rowLattice_hnfSetEquivProd_sup {n a b : ℕ} (hcop : a.Coprime b) (H : HNFSet n (a * b)) :
    (Matrix.rowLattice ((hnfSetEquivProd n hcop H).1.1)) ⊔ (Matrix.rowLattice
      ((hnfSetEquivProd n hcop H).2.1)) = ⊤ := by
  rw [rowLattice_hnfSetEquivProd_fst, rowLattice_hnfSetEquivProd_snd]
  exact Submodule.coprime_smul_top_sup_eq_top _ _ hcop le_sup_right le_sup_right
/-- **Theorem 2.2 (prime-factors form for HNF)**: for `0 < m`, `Matrix.HNFSet n m` is in bijection
with `∀ p : m.primeFactors, Matrix.HNFSet n (p.1 ^ m.factorization p.1)`. -/
noncomputable def hnfSetEquivPiPrimeFactors (n : ℕ) {m : ℕ} (hm : 0 < m) :
    HNFSet n m ≃ ∀ p : m.primeFactors, HNFSet n (p.1 ^ m.factorization p.1) :=
  (HNFSet.congr n (Nat.prod_primeFactors_coe_pow_factorization hm.ne')).trans
    (hnfSetEquivPiOfPairwiseCoprime n (fun p : m.primeFactors ↦ (p : ℕ) ^ m.factorization p)
      m.pairwise_coprime_pow_primeFactors_factorization)
@[simp] theorem rowLattice_hnfSetEquivPiPrimeFactors_apply {n m : ℕ} (hm : 0 < m)
    (H : HNFSet n m) (p : m.primeFactors) : (Matrix.rowLattice
      ((hnfSetEquivPiPrimeFactors n hm H p).1)) =
      (Matrix.rowLattice H.1) ⊔ ((p.1 ^ m.factorization p.1 : ℕ) : ℤ) • (⊤ : Submodule ℤ (Fin
        n → ℤ)) := by
  rw [hnfSetEquivPiPrimeFactors, Equiv.trans_apply,
    rowLattice_hnfSetEquivPiOfPairwiseCoprime_apply, HNFSet.coe_congr]
/-- **Theorem 2.2 (distinct-primes form for HNF)**: for `m = ∏ k : Fin l, p k ^ r k` with distinct
primes `p`, `Matrix.HNFSet n m ≃ ∀ k : Fin l, Matrix.HNFSet n (p k ^ r k)`. -/
noncomputable def hnfSetEquivPiDistinctPrimes (n : ℕ) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) : HNFSet n m ≃ ∀ k : Fin l, HNFSet n (p k ^ r k) :=
  have hcop : Pairwise (Nat.Coprime on fun k ↦ p k ^ r k) :=
    fun _ _ hij ↦ ((Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hij)).pow _ _
  (HNFSet.congr n hm).trans (hnfSetEquivPiOfPairwiseCoprime n (fun k ↦ p k ^ r k) hcop)
@[simp] theorem rowLattice_hnfSetEquivPiDistinctPrimes_apply (n : ℕ) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) (H : HNFSet n m) (k : Fin l) :
    (Matrix.rowLattice ((hnfSetEquivPiDistinctPrimes n hp hinj hm H k).1)) =
      (Matrix.rowLattice H.1) ⊔ ((p k ^ r k : ℕ) : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  rw [hnfSetEquivPiDistinctPrimes, Equiv.trans_apply]
  exact (rowLattice_hnfSetEquivPiOfPairwiseCoprime_apply (fun k ↦ p k ^ r k) _
    ((HNFSet.congr n hm) H) k).trans rfl
end HNFCRT
section SNFCRT
/-- Transport `Matrix.SNFSet` along an equality of determinants, preserving the matrix. -/
def SNFSet.congr (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) : SNFSet n m₁ ≃ SNFSet n m₂ where
  toFun S := ⟨S.1, S.isSNF, S.det_eq.trans (congrArg Nat.cast h)⟩
  invFun S := ⟨S.1, S.isSNF, S.det_eq.trans (congrArg Nat.cast h.symm)⟩
  left_inv _ := SNFSet.ext rfl; right_inv _ := SNFSet.ext rfl
@[simp] theorem SNFSet.coe_congr (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (S : SNFSet n m₁) :
    (SNFSet.congr n h S).1 = S.1 := rfl
@[simp] theorem SNFSet.coe_congr_symm (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (S : SNFSet n m₂) :
    ((SNFSet.congr n h).symm S).1 = S.1 := rfl
/-- The identity matrix is the unique element of `Matrix.SNFSet n 1`. -/
instance SNFSet.uniqueOne (n : ℕ) : Unique (SNFSet n 1) where
  default := ⟨1, IsSNF.one, by simp⟩
  uniq S := SNFSet.ext <| Matrix.ext fun i j ↦ by
    let M := S.1; have hS : (Matrix.IsSNF M) := S.isSNF
    have hdiag := diag_eq_one_of_prod_eq_one (Matrix.IsSNF.diag_pos hS)
      ((Matrix.IsSNF.det_eq_prod_diag hS).symm.trans (S.det_eq.trans Nat.cast_one))
    change M i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag i, Matrix.one_apply_eq]
    · rw [hS.off_diag_zero hij, Matrix.one_apply_ne hij]
/-- Every diagonal entry of a Smith normal form matrix of prime-power determinant `p ^ r` is a
power of `p` with exponent at most `r`. -/
theorem SNFSet.exists_diag_eq_prime_pow {n p r : ℕ} (hp : p.Prime) (S : SNFSet n (p ^ r))
    (i : Fin n) : ∃ k ≤ r, S.1 i i = (p ^ k : ℤ) :=
  HNFSet.exists_diag_eq_prime_pow hp ⟨S.1, S.isSNF.isRowHNF, S.det_eq⟩ i
/-- Product of `|(S i i)|` equals `m` for `S : Matrix.SNFSet n m`. -/
theorem SNFSet.prod_diag_natAbs {n m : ℕ} (S : SNFSet n m) : ∏ i : Fin n, (S.1 i i).natAbs = m := by
  apply Int.ofNat.inj
  calc ((∏ i : Fin n, (S.1 i i).natAbs : ℕ) : ℤ) = ∏ i : Fin n, ((S.1 i i).natAbs : ℤ) := by
        push_cast; rfl
    _ = ∏ i : Fin n, S.1 i i :=
        Finset.prod_congr rfl fun i _ ↦ Int.natAbs_of_nonneg ((Matrix.IsSNF.diag_pos S.isSNF) i).le
    _ = (m : ℤ) := (Matrix.IsSNF.det_eq_prod_diag S.isSNF).symm.trans S.det_eq
/-- Each diagonal entry of `S : Matrix.SNFSet n m` divides `m`. -/
theorem SNFSet.diag_natAbs_dvd {n m : ℕ} (S : SNFSet n m) (i : Fin n) : (S.1 i i).natAbs ∣ m := by
  simpa [S.prod_diag_natAbs] using Finset.dvd_prod_of_mem (fun j ↦ (S.1 j j).natAbs) (mem_univ i)
private lemma nat_gcd_mul_right_of_coprime (x : ℕ) {a b : ℕ} (hcop : a.Coprime b) :
    Nat.gcd x (a * b) = Nat.gcd x a * Nat.gcd x b := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd ((hcop.gcd_both x x).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x b))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right x a) (Nat.gcd_dvd_right x b)))
  rw [← (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr (Nat.gcd_dvd_right x (a * b))]
  exact Nat.mul_dvd_mul
    (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ a) (Nat.gcd_dvd_left x _)) (Nat.gcd_dvd_right _ a))
    (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ b) (Nat.gcd_dvd_left x _)) (Nat.gcd_dvd_right _ b))
/-- Greatest common divisor distributes over a pairwise coprime finite product. -/
theorem nat_gcd_prod_of_pairwise_coprime {ι : Type*} (x : ℕ) (q : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) (s : Finset ι) :
    Nat.gcd x (∏ i ∈ s, q i) = ∏ i ∈ s, Nat.gcd x (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    exact nat_gcd_mul_right_of_coprime x
      (Nat.Coprime.prod_right fun i hi ↦ hcop (ne_of_mem_of_not_mem hi ha).symm)
/-- Determinant product of SNF gcd factors along pairwise coprime moduli. -/
theorem SNFSet.prod_gcd_eq_of_pairwise {n : ℕ} {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) (S : SNFSet n (∏ i, q i)) (i : ι) :
    (∏ j : Fin n, Nat.gcd (S.1 j j).natAbs (q i)) = q i := by
  classical
  have hq_pos : ∀ k : ι, 0 < q k := fun k ↦ by
    by_contra h0; have hqk : q k = 0 := by omega
    have := (Matrix.IsSNF.det_pos S.isSNF); have := S.det_eq
    have hzero : ∏ t, q t = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hqk; omega
  let A : ι → ℕ := fun k ↦ ∏ j : Fin n, Nat.gcd (S.1 j j).natAbs (q k)
  have hprod_A : ∏ k : ι, A k = ∏ k : ι, q k := by
    calc ∏ k : ι, A k = ∏ j : Fin n, ∏ k : ι, Nat.gcd (S.1 j j).natAbs (q k) := Finset.prod_comm
      _ = ∏ j : Fin n, Nat.gcd (S.1 j j).natAbs (∏ k : ι, q k) := Finset.prod_congr rfl fun j _ ↦
          (nat_gcd_prod_of_pairwise_coprime _ q hcop Finset.univ).symm
      _ = ∏ j : Fin n, (S.1 j j).natAbs :=
          Finset.prod_congr rfl fun j _ ↦ Nat.gcd_eq_left (S.diag_natAbs_dvd j)
      _ = ∏ k : ι, q k := S.prod_diag_natAbs
  have hq_le_A : ∀ k, q k ≤ A k := fun k ↦ Nat.le_of_dvd (Finset.prod_pos fun j _ ↦
      Nat.gcd_pos_of_pos_left (q k) (Int.natAbs_pos.mpr
        ((Matrix.IsSNF.diag_pos S.isSNF) j).ne')) <| by
    have hcop_rest : (q k).Coprime (∏ t ∈ Finset.univ.erase k, A t) :=
      Nat.Coprime.prod_right fun t ht ↦ Nat.Coprime.prod_right fun j _ ↦
        (hcop (Finset.ne_of_mem_erase ht).symm).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    refine hcop_rest.dvd_of_dvd_mul_right ?_
    rw [Finset.mul_prod_erase Finset.univ A (Finset.mem_univ k), hprod_A]
    exact Finset.dvd_prod_of_mem q (Finset.mem_univ k)
  have hmul_le : A i * (∏ k ∈ Finset.univ.erase i, q k) ≤ q i * (∏ k ∈ Finset.univ.erase i, q k) :=
    calc A i * (∏ k ∈ Finset.univ.erase i, q k) ≤ A i * (∏ k ∈ Finset.univ.erase i, A k) :=
          Nat.mul_le_mul_left (A i) (Finset.prod_le_prod fun k _ ↦ hq_le_A k)
      _ = q i * (∏ k ∈ Finset.univ.erase i, q k) :=
          ((Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i)).trans hprod_A).trans
            (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
  exact le_antisymm
    (Nat.le_of_mul_le_mul_right hmul_le (Finset.prod_pos fun k _ ↦ hq_pos k)) (hq_le_A i)
/-- General finite-product CRT bijection for `Matrix.SNFSet` along pairwise coprime moduli. -/
noncomputable def snfSetEquivPiOfPairwiseCoprime (n : ℕ) {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) : SNFSet n (∏ i, q i) ≃ ∀ i : ι, SNFSet n (q i) where
  toFun S i :=
    ⟨diagonal fun j ↦ (Nat.gcd (S.1 j j).natAbs (q i) : ℤ),
      (isSNF_diagonal_iff _).mpr ⟨fun j ↦ Nat.cast_pos.mpr
          (Nat.gcd_pos_of_pos_left (q i) (Int.natAbs_pos.mpr
            ((Matrix.IsSNF.diag_pos S.isSNF) j).ne')),
        fun _ _ hij ↦ Int.ofNat_dvd.mpr <| Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_left _ (q i)) (Int.natAbs_dvd_natAbs.mpr (S.isSNF.diag_dvd hij)))
          (Nat.gcd_dvd_right _ (q i))⟩,
      by rw [det_diagonal]; norm_cast; exact S.prod_gcd_eq_of_pairwise q hcop i⟩
  invFun f :=
    ⟨diagonal fun j ↦ ∏ i : ι, (f i).1 j j,
      (isSNF_diagonal_iff _).mpr ⟨fun j ↦ Finset.prod_pos fun i _ ↦ (Matrix.IsSNF.diag_pos
        ((f i).isSNF)) j,
        fun _ _ hij ↦ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ (f i).isSNF.diag_dvd hij⟩,
      by rw [det_diagonal, Finset.prod_comm]; push_cast
         exact Finset.prod_congr rfl fun i _ ↦ (Matrix.IsSNF.det_eq_prod_diag
           ((f i).isSNF)).symm.trans (f i).det_eq⟩
  left_inv S := SNFSet.ext <| by
    dsimp only; conv_rhs => rw [S.isSNF.eq_diagonal]
    congr 1; ext j
    have hgcd : ∏ i : ι, Nat.gcd (S.1 j j).natAbs (q i) = (S.1 j j).natAbs := by
      rw [← nat_gcd_prod_of_pairwise_coprime _ q hcop Finset.univ]
      exact Nat.gcd_eq_left (S.diag_natAbs_dvd j)
    simp only [diagonal_apply_eq]
    rw [show (∏ i : ι, (Nat.gcd (S.1 j j).natAbs (q i) : ℤ)) = ((S.1 j j).natAbs : ℤ) by
      exact_mod_cast hgcd, Int.natAbs_of_nonneg ((Matrix.IsSNF.diag_pos S.isSNF) j).le]
  right_inv f := funext fun a ↦ SNFSet.ext <| by
    classical
    dsimp only; conv_rhs => rw [(f a).isSNF.eq_diagonal]
    congr 1; ext j
    have hnat_prod : (∏ i : ι, (f i).1 j j).natAbs = ∏ i : ι, ((f i).1 j j).natAbs :=
      Int.ofNat.inj <| by
        calc ((∏ i : ι, (f i).1 j j).natAbs : ℤ) = ∏ i : ι, (f i).1 j j := Int.natAbs_of_nonneg
              (Finset.prod_nonneg fun i _ ↦ ((Matrix.IsSNF.diag_pos ((f i).isSNF)) j).le)
          _ = ((∏ i : ι, ((f i).1 j j).natAbs : ℕ) : ℤ) := by
              push_cast; exact Finset.prod_congr rfl fun i _ ↦
                (abs_of_nonneg ((Matrix.IsSNF.diag_pos ((f i).isSNF)) j).le).symm
    have hgcd : Nat.gcd (∏ i : ι, ((f i).1 j j).natAbs) (q a) = ((f a).1 j j).natAbs := by
      rw [← Finset.prod_erase_mul Finset.univ (fun i ↦ ((f i).1 j j).natAbs) (Finset.mem_univ a)]
      exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.prod_left fun i hi ↦
        (hcop (Finset.ne_of_mem_erase hi)).coprime_dvd_left ((f i).diag_natAbs_dvd j))
        ((f a).diag_natAbs_dvd j)
    simp only [diagonal_apply_eq]
    rw [hnat_prod, hgcd, Int.natAbs_of_nonneg ((Matrix.IsSNF.diag_pos ((f a).isSNF)) j).le]
@[simp] theorem snfSetEquivPiOfPairwiseCoprime_symm_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (Nat.Coprime on q)) (f : ∀ i : ι, SNFSet n (q i)) :
    ((snfSetEquivPiOfPairwiseCoprime n q hcop).symm f).1 =
      diagonal fun j ↦ ∏ i : ι, (f i).1 j j := rfl
/-- **Binary CRT bijection for SNF matrices**: for coprime `a, b : ℕ`,
`Matrix.SNFSet n (a * b) ≃ Matrix.SNFSet n a × Matrix.SNFSet n b`. -/
noncomputable def snfSetEquivProd (n : ℕ) {a b : ℕ} (hcop : a.Coprime b) :
    SNFSet n (a * b) ≃ SNFSet n a × SNFSet n b :=
  let q : Bool → ℕ := fun c ↦ if c then a else b
  have hprod : a * b = ∏ c : Bool, q c := by simp [q]
  have hcop_q : Pairwise (Nat.Coprime on q) := fun {c₁ c₂} hne ↦ by
    cases c₁ <;> cases c₂ <;> first | exact absurd rfl hne | exact hcop | exact hcop.symm
  let eBool : (∀ c : Bool, SNFSet n (q c)) ≃ SNFSet n a × SNFSet n b :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p c ↦ if hc : c then SNFSet.congr n (by simp [q, hc]) p.1
        else SNFSet.congr n (by simp [q, hc]) p.2
      left_inv := fun f ↦ funext fun c ↦ by cases c <;> simp [SNFSet.ext_iff]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (SNFSet.ext rfl) (SNFSet.ext rfl) }
  (SNFSet.congr n hprod).trans ((snfSetEquivPiOfPairwiseCoprime n q hcop_q).trans eBool)
@[simp] theorem snfSetEquivProd_apply_fst (n : ℕ) {a b : ℕ} (hcop : a.Coprime b)
    (S : SNFSet n (a * b)) :
    (snfSetEquivProd n hcop S).1.1 = diagonal fun i ↦ (Nat.gcd (S.1 i i).natAbs a : ℤ) := rfl
@[simp] theorem snfSetEquivProd_apply_snd (n : ℕ) {a b : ℕ} (hcop : a.Coprime b)
    (S : SNFSet n (a * b)) :
    (snfSetEquivProd n hcop S).2.1 = diagonal fun i ↦ (Nat.gcd (S.1 i i).natAbs b : ℤ) := rfl
@[simp] theorem snfSetEquivProd_symm_apply (n : ℕ) {a b : ℕ} (hcop : a.Coprime b)
    (p : SNFSet n a × SNFSet n b) :
    ((snfSetEquivProd n hcop).symm p).1 = diagonal fun i ↦ p.1.1 i i * p.2.1 i i := by
  rw [snfSetEquivProd, Equiv.symm_trans_apply, Equiv.symm_trans_apply, SNFSet.coe_congr_symm]
  exact (snfSetEquivPiOfPairwiseCoprime_symm_apply _ _ _).trans (by congr 1; ext i; simp)
/-- **Theorem 2.2 (prime-factors form for SNF)**: for `0 < m`, `Matrix.SNFSet n m` is in bijection
with `∀ p : m.primeFactors, Matrix.SNFSet n (p.1 ^ m.factorization p.1)`. -/
noncomputable def snfSetEquivPiPrimeFactors (n : ℕ) {m : ℕ} (hm : 0 < m) :
    SNFSet n m ≃ ∀ p : m.primeFactors, SNFSet n (p.1 ^ m.factorization p.1) :=
  (SNFSet.congr n (Nat.prod_primeFactors_coe_pow_factorization hm.ne')).trans
    (snfSetEquivPiOfPairwiseCoprime n (fun p : m.primeFactors ↦ (p : ℕ) ^ m.factorization p)
      m.pairwise_coprime_pow_primeFactors_factorization)
/-- **Theorem 2.2 (distinct-primes form for SNF)**: for `m = ∏ k : Fin l, p k ^ r k` with distinct
primes `p`, `Matrix.SNFSet n m ≃ ∀ k : Fin l, Matrix.SNFSet n (p k ^ r k)`. -/
noncomputable def snfSetEquivPiDistinctPrimes (n : ℕ) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) : SNFSet n m ≃ ∀ k : Fin l, SNFSet n (p k ^ r k) :=
  have hcop : Pairwise (Nat.Coprime on fun k ↦ p k ^ r k) :=
    fun _ _ hij ↦ ((Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hij)).pow _ _
  (SNFSet.congr n hm).trans (snfSetEquivPiOfPairwiseCoprime n (fun k ↦ p k ^ r k) hcop)
end SNFCRT
end Matrix
namespace ZLattice
open _root_.ZLattice
namespace Sublattice
section PrimeComponents
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- General finite-product CRT bijection for sublattices of `Λ` along pairwise coprime indices. -/
noncomputable def indexProdEquivPiOfPairwiseCoprime (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {ι : Type*} [Fintype ι] (q : ι → ℕ) (hcop : Pairwise (Nat.Coprime on q)) :
    {S : Sublattice Λ // S.index = ∏ i, q i} ≃ ∀ i : ι, {Sᵢ : Sublattice Λ // Sᵢ.index = q i} :=
  if hq : ∀ i, 0 < q i then
    (equivOfBasis (canonicalBasis Λ) (Finset.prod_pos fun i _ ↦ hq i)).trans
      ((Submodule.indexProdEquivPi (Fin (Module.finrank ℝ E) → ℤ) q hq hcop).trans
        (Equiv.piCongrRight fun i ↦ (equivOfBasis (canonicalBasis Λ) (hq i)).symm))
  else
    let _ : IsEmpty {S : Sublattice Λ // S.index = ∏ i, q i} := ⟨fun S ↦ by
      have hpos : 0 < ∏ i, q i := S.2 ▸ S.1.index_pos
      exact hq fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' (Finset.prod_eq_zero (mem_univ i) h0)⟩
    let _ : IsEmpty (∀ i : ι, {Sᵢ : Sublattice Λ // Sᵢ.index = q i}) := ⟨fun f ↦ by
      exact hq fun i ↦ (f i).2 ▸ (f i).1.index_pos⟩
    Equiv.equivOfIsEmpty _ _
/-- Transport `{S : Sublattice Λ // S.index = m}` along an equality of indices. -/
def indexSubtypeCongr (Λ : Submodule ℤ E) [DiscreteTopology Λ] {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    {S : Sublattice Λ // S.index = m₁} ≃ {S : Sublattice Λ // S.index = m₂} where
  toFun S := ⟨S.1, S.2.trans h⟩; invFun S := ⟨S.1, S.2.trans h.symm⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- Prime-factors CRT bijection for sublattices of `Λ` of index `m > 0`. -/
noncomputable def indexEquivPiPrimeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (hm : 0 < m) :
    {S : Sublattice Λ // S.index = m} ≃
      ∀ p : m.primeFactors, {Sₚ : Sublattice Λ // Sₚ.index = p.1 ^ m.factorization p.1} :=
  (indexSubtypeCongr Λ (Nat.prod_primeFactors_coe_pow_factorization hm.ne')).trans
    (indexProdEquivPiOfPairwiseCoprime Λ (fun p : m.primeFactors ↦ (p : ℕ) ^ m.factorization p)
      m.pairwise_coprime_pow_primeFactors_factorization)
/-- Distinct-primes CRT bijection for sublattices of `Λ` of index `m = ∏ k, p k ^ r k`. -/
noncomputable def indexEquivPiDistinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ} (hm : m = ∏ k : Fin l, p k ^ r k) :
    {S : Sublattice Λ // S.index = m} ≃ ∀ k : Fin l, {Sₖ : Sublattice Λ // Sₖ.index = p k ^ r k} :=
  have hcop : Pairwise (Nat.Coprime on fun k ↦ p k ^ r k) :=
    fun _ _ hij ↦ ((Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hij)).pow _ _
  (indexSubtypeCongr Λ hm).trans (indexProdEquivPiOfPairwiseCoprime Λ (fun k ↦ p k ^ r k) hcop)
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Image of `(k : ℤ) • ⊤` under `b.equivFun`. -/
theorem map_equivFun_smul_top {Λ : Submodule ℤ E}
    {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) (k : ℕ) :
    ((k : ℤ) • (⊤ : Submodule ℤ Λ)).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) =
      (k : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  ext v; simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
    true_and, LinearEquiv.coe_coe]
  refine ⟨fun ⟨_, ⟨x, hx⟩, hxv⟩ ↦ ⟨b.equivFun x, by rw [← hxv, ← hx, map_zsmul]⟩,
    fun ⟨w, hvw⟩ ↦ ⟨(k : ℤ) • b.equivFun.symm w, ⟨b.equivFun.symm w, rfl⟩,
      by rw [map_zsmul, b.equivFun.apply_symm_apply, hvw]⟩⟩
/-- Coordinate compatibility between `Matrix.hnfSetEquivPiPrimeFactors` (`Φ`) and
`ZLattice.Sublattice.coprimeComponent`. -/
theorem sublatticeEquivHNF_hnfSetEquivPiPrimeFactors {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    {m : ℕ} (hm : 0 < m) (S : {S : Sublattice Λ // S.index = m}) (p : m.primeFactors) :
    ((sublatticeEquivHNF b (p.1 ^ m.factorization p.1)).symm
      (Matrix.hnfSetEquivPiPrimeFactors n hm (sublatticeEquivHNF b m S) p)).1 =
        S.1.coprimeComponent (p.1 ^ m.factorization p.1) := by
  set H := sublatticeEquivHNF b m S; set Hp := Matrix.hnfSetEquivPiPrimeFactors n hm H p
  set Sp := (sublatticeEquivHNF b (p.1 ^ m.factorization p.1)).symm Hp
  have hrow_Sp : (Matrix.rowLattice Hp.1) =
      (Sp.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) := by
    have h := rowLattice_sublatticeEquivHNF b (p.1 ^ m.factorization p.1) Sp
    rwa [(sublatticeEquivHNF b (p.1 ^ m.factorization p.1)).apply_symm_apply Hp] at h
  apply Sublattice.ext
  rw [← map_comap_sublattice Sp.1, ← map_comap_sublattice (S.1.coprimeComponent _)]
  congr 1; apply Submodule.map_injective_of_injective b.equivFun.injective
  rw [← hrow_Sp, Matrix.rowLattice_hnfSetEquivPiPrimeFactors_apply hm H p,
    rowLattice_sublatticeEquivHNF b m S, comap_coprimeComponent, Submodule.map_sup,
    map_equivFun_smul_top b (p.1 ^ m.factorization p.1)]
omit [FiniteDimensional ℝ E] in
/-- **Remark (Theorem 2.2)**: for `0 < m`, every sublattice `S` of `Λ` of index `m` is the
intersection of its prime-power components inside `Λ`. -/
theorem eq_iInf_coprimeComponent_primeFactors {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    {m : ℕ} (hm : 0 < m) (S : {S : Sublattice Λ // S.index = m}) :
    S.1.toSubmodule.comap Λ.subtype = ⨅ p : m.primeFactors,
      (S.1.coprimeComponent (p.1 ^ m.factorization p.1)).toSubmodule.comap Λ.subtype := by
  have h := Submodule.iInf_sup_smul_top_univ_eq (L := S.1.toSubmodule.comap Λ.subtype)
    (fun p : m.primeFactors ↦ (p : ℕ) ^ m.factorization p)
    m.pairwise_coprime_pow_primeFactors_factorization
    (S.2.trans (Nat.prod_primeFactors_coe_pow_factorization hm.ne'))
  simp_rw [← comap_coprimeComponent] at h; exact h.symm
omit [FiniteDimensional ℝ E] in
/-- When `1 < m`, a sublattice `S` of index `m` equals the infimum `⨅ p : m.primeFactors, ...` of
its prime-power components in `E`. -/
theorem toSubmodule_eq_iInf_coprimeComponent_primeFactors {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    {m : ℕ} (hm : 1 < m) (S : {S : Sublattice Λ // S.index = m}) : S.1.toSubmodule =
      ⨅ p : m.primeFactors, (S.1.coprimeComponent (p.1 ^ m.factorization p.1)).toSubmodule := by
  have hne : Nonempty m.primeFactors := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hm; exact ⟨⟨p, hp⟩⟩
  have hmap := congrArg (Submodule.map Λ.subtype)
    (eq_iInf_coprimeComponent_primeFactors (by omega : 0 < m) S)
  rw [map_comap_sublattice S.1] at hmap
  refine hmap.trans (le_antisymm (by rw [Submodule.map_le_iff_le_comap, Submodule.comap_iInf]) ?_)
  intro x hx; have hp₀ := Classical.arbitrary m.primeFactors
  have hmem := (Submodule.mem_iInf fun p : m.primeFactors ↦
    (S.1.coprimeComponent (p.1 ^ m.factorization p.1)).toSubmodule).mp hx
  exact ⟨⟨x, (S.1.coprimeComponent _).le_ambient (hmem hp₀)⟩,
    (Submodule.mem_iInf _).mpr fun p ↦ hmem p, rfl⟩
/-- Under `Φ` (`Matrix.hnfSetEquivPiPrimeFactors`), the sublattice `S` of index `m > 1` equals the
intersection of the sublattices corresponding to its prime-power HNF components. -/
theorem toSubmodule_eq_iInf_sublatticeEquivHNF {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) {m : ℕ} (hm : 1 < m)
    (S : {S : Sublattice Λ // S.index = m}) :
    S.1.toSubmodule = ⨅ p : m.primeFactors, ((sublatticeEquivHNF b (p.1 ^ m.factorization p.1)).symm
      (Matrix.hnfSetEquivPiPrimeFactors n (by omega)
        (sublatticeEquivHNF b m S) p)).1.toSubmodule := by
  rw [toSubmodule_eq_iInf_coprimeComponent_primeFactors hm S]
  exact iInf_congr fun p ↦ by rw [sublatticeEquivHNF_hnfSetEquivPiPrimeFactors b (by omega) S p]
end PrimeComponents
end Sublattice
section MultiplicativityCounts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- `f_n(1) = 1`: the ambient lattice `Λ` is the unique sublattice of index `1`. -/
@[simp] theorem sublatticeCount_one (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    sublatticeCount Λ 1 = 1 := by
  rw [sublatticeCount_def]
  have huniq : Unique {S : Sublattice Λ // S.index = 1} :=
    { default := ⟨⊤, by rw [Sublattice.index_def, Sublattice.toSubmodule_top,
        Submodule.comap_subtype_self]; exact AddSubgroup.index_top⟩
      uniq := fun S ↦ Subtype.ext <| Sublattice.ext <| le_antisymm S.1.le_ambient fun x hx ↦
        show (⟨x, hx⟩ : Λ) ∈ (S.1.toSubmodule.comap Λ.subtype).toAddSubgroup from
          (AddSubgroup.index_eq_one.mp S.2) ▸ trivial }
  exact Nat.card_unique
section FiniteDimCounts
variable [FiniteDimensional ℝ E]
/-- Multiplicativity of `f_n`: for coprime `m₁, m₂`,
`sublatticeCount Λ (m₁ * m₂) = sublatticeCount Λ m₁ * sublatticeCount Λ m₂`. -/
theorem sublatticeCount_mul_of_coprime (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    sublatticeCount Λ (m₁ * m₂) = sublatticeCount Λ m₁ * sublatticeCount Λ m₂ := by
  rw [sublatticeCount_def, sublatticeCount_def, sublatticeCount_def,
    Nat.card_congr (Sublattice.indexMulEquivProd Λ hcop), Nat.card_prod]
/-- Prime-power factorization of `sublatticeCount Λ m` for nonzero `m`. -/
theorem sublatticeCount_eq_prod_primeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (hm : m ≠ 0) :
    sublatticeCount Λ m = ∏ p ∈ m.primeFactors, sublatticeCount Λ (p ^ m.factorization p) := by
  rw [sublatticeCount_def,
    Nat.card_congr (Sublattice.indexEquivPiPrimeFactors Λ (Nat.pos_of_ne_zero hm)), Nat.card_pi]
  simp only [sublatticeCount_def]
  exact Finset.prod_coe_sort m.primeFactors fun p ↦
    Nat.card {S : Sublattice Λ // S.index = p ^ m.factorization p}
/-- Distinct-primes factorization of `sublatticeCount Λ m`. -/
theorem sublatticeCount_eq_prod_distinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ} (hm : m = ∏ k : Fin l, p k ^ r k) :
    sublatticeCount Λ m = ∏ k : Fin l, sublatticeCount Λ (p k ^ r k) := by
  rw [sublatticeCount_def,
    Nat.card_congr (Sublattice.indexEquivPiDistinctPrimes Λ hp hinj hm), Nat.card_pi]; rfl
end FiniteDimCounts
/-- `intSublatticeCount n 1 = 1`. -/
@[simp] theorem intSublatticeCount_one (n : ℕ) : intSublatticeCount n 1 = 1 := by
  rw [intSublatticeCount_def, Fintype.card_unique]
/-- Multiplicativity of `intSublatticeCount`: for coprime `m₁, m₂`,
`intSublatticeCount n (m₁ * m₂) = intSublatticeCount n m₁ * intSublatticeCount n m₂`. -/
theorem intSublatticeCount_mul_of_coprime (n : ℕ) {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    intSublatticeCount n (m₁ * m₂) = intSublatticeCount n m₁ * intSublatticeCount n m₂ := by
  rw [intSublatticeCount_def, intSublatticeCount_def, intSublatticeCount_def,
    Fintype.card_congr (Matrix.hnfSetEquivProd n hcop), Fintype.card_prod]
/-- Prime-power factorization of `intSublatticeCount n m` for nonzero `m`. -/
theorem intSublatticeCount_eq_prod_primeFactors (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    intSublatticeCount n m =
      ∏ p ∈ m.primeFactors, intSublatticeCount n (p ^ m.factorization p) := by
  rw [intSublatticeCount_def,
    Fintype.card_congr (Matrix.hnfSetEquivPiPrimeFactors n (Nat.pos_of_ne_zero hm)),
    Fintype.card_pi]; simp only [intSublatticeCount_def]
  exact Finset.prod_coe_sort m.primeFactors fun p ↦
    Fintype.card (Matrix.HNFSet n (p ^ m.factorization p))
/-- `intUnimodularClassCount n 1 = 1`. -/
@[simp] theorem intUnimodularClassCount_one (n : ℕ) : intUnimodularClassCount n 1 = 1 := by
  rw [intUnimodularClassCount_def, Fintype.card_unique]
/-- Multiplicativity of `intUnimodularClassCount`: for coprime `m₁, m₂`,
`intUnimodularClassCount n (m₁ * m₂) =
  intUnimodularClassCount n m₁ * intUnimodularClassCount n m₂`. -/
theorem intUnimodularClassCount_mul_of_coprime (n : ℕ) {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    intUnimodularClassCount n (m₁ * m₂) =
      intUnimodularClassCount n m₁ * intUnimodularClassCount n m₂ := by
  rw [intUnimodularClassCount_def, intUnimodularClassCount_def, intUnimodularClassCount_def,
    Fintype.card_congr (Matrix.snfSetEquivProd n hcop), Fintype.card_prod]
/-- Prime-power factorization of `intUnimodularClassCount n m` for nonzero `m`. -/
theorem intUnimodularClassCount_eq_prod_primeFactors (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    intUnimodularClassCount n m =
      ∏ p ∈ m.primeFactors, intUnimodularClassCount n (p ^ m.factorization p) := by
  rw [intUnimodularClassCount_def,
    Fintype.card_congr (Matrix.snfSetEquivPiPrimeFactors n (Nat.pos_of_ne_zero hm)),
    Fintype.card_pi]; simp only [intUnimodularClassCount_def]
  exact Finset.prod_coe_sort m.primeFactors fun p ↦
    Fintype.card (Matrix.SNFSet n (p ^ m.factorization p))
section UnimodularCounts
variable [FiniteDimensional ℝ E]
/-- `g_n(1) = 1`: all index-`1` sublattices of `Λ` form a single unimodular equivalence class. -/
@[simp] theorem unimodularClassCount_one (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    unimodularClassCount Λ 1 = 1 := by
  rw [unimodularClassCount_eq_intUnimodularClassCount, intUnimodularClassCount_one]
/-- Multiplicativity of `g_n`: for coprime `m₁, m₂`,
`unimodularClassCount Λ (m₁ * m₂) = unimodularClassCount Λ m₁ * unimodularClassCount Λ m₂`. -/
theorem unimodularClassCount_mul_of_coprime (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    unimodularClassCount Λ (m₁ * m₂) = unimodularClassCount Λ m₁ * unimodularClassCount Λ m₂ := by
  simp_rw [unimodularClassCount_eq_intUnimodularClassCount]
  exact intUnimodularClassCount_mul_of_coprime (Module.finrank ℝ E) hcop
/-- Prime-power factorization of `unimodularClassCount Λ m` for nonzero `m`. -/
theorem unimodularClassCount_eq_prod_primeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (hm : m ≠ 0) :
    unimodularClassCount Λ m =
      ∏ p ∈ m.primeFactors, unimodularClassCount Λ (p ^ m.factorization p) := by
  simp_rw [unimodularClassCount_eq_intUnimodularClassCount]
  exact intUnimodularClassCount_eq_prod_primeFactors (Module.finrank ℝ E) hm
/-- Distinct-primes factorization of `unimodularClassCount Λ m`. -/
theorem unimodularClassCount_eq_prod_distinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ} (hm : m = ∏ k : Fin l, p k ^ r k) :
    unimodularClassCount Λ m = ∏ k : Fin l, unimodularClassCount Λ (p k ^ r k) := by
  simp_rw [unimodularClassCount_eq_intUnimodularClassCount, intUnimodularClassCount_def]
  rw [Fintype.card_congr (Matrix.snfSetEquivPiDistinctPrimes (Module.finrank ℝ E) hp hinj hm),
    Fintype.card_pi]
end UnimodularCounts
end MultiplicativityCounts
/-! ## Equations (1.2) and (1.3): Prime-Power Formulas -/
section EquationsOneTwoThree
/-- For prime `p`, `intSublatticeCount n (p ^ r) = primePowerSublatticeCount p n r`. -/
theorem intSublatticeCount_prime_pow {p : ℕ} (hp : p.Prime) (n r : ℕ) :
    intSublatticeCount n (p ^ r) = primePowerSublatticeCount p n r := by
  rw [intSublatticeCount_eq_sum_divisorTuples, primePowerSublatticeCount_def]
  refine Finset.sum_bij (fun d _ ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (d j).factorization p)
    ?_ ?_ ?_ ?_
  · intro d hd; rw [mem_divisorTuples_iff (pow_pos hp.pos r)] at hd
    have hpow_d : ∀ j : Fin n, p ^ (d j).factorization p = d j := fun j ↦ by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hd.2 ▸ Finset.dvd_prod_of_mem d (mem_univ j))
      rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
    have hsum : ∑ j : Fin n, (d j).factorization p = r := Nat.pow_right_injective hp.one_lt (by
      dsimp only; rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl fun j _ ↦ hpow_d j, hd.2])
    simpa [Finset.mem_finsuppAntidiag] using hsum
  · intro d₁ hd₁ d₂ hd₂ h; rw [mem_divisorTuples_iff (pow_pos hp.pos r)] at hd₁ hd₂; ext j
    have hj : (d₁ j).factorization p = (d₂ j).factorization p :=
      congrArg (fun α : Fin n →₀ ℕ ↦ α j) h
    obtain ⟨k₁, _, hk₁⟩ := (Nat.dvd_prime_pow hp).mp
      (hd₁.2 ▸ Finset.dvd_prod_of_mem d₁ (mem_univ j))
    obtain ⟨k₂, _, hk₂⟩ := (Nat.dvd_prime_pow hp).mp
      (hd₂.2 ▸ Finset.dvd_prod_of_mem d₂ (mem_univ j))
    rw [hk₁, hk₂, hp.factorization_pow, hp.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same] at hj; rw [hk₁, hk₂, hj]
  · intro α hα; rw [Finset.mem_finsuppAntidiag] at hα
    exact ⟨fun j ↦ p ^ α j, (mem_divisorTuples_iff (pow_pos hp.pos r)).mpr
      ⟨fun j ↦ pow_pos hp.pos _, by rw [Finset.prod_pow_eq_pow_sum, hα.1]⟩,
      by ext j; simp [hp.factorization_pow]⟩
  · intro d hd; rw [mem_divisorTuples_iff (pow_pos hp.pos r)] at hd
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hd.2 ▸ Finset.dvd_prod_of_mem d (mem_univ j))
    change d j ^ (j : ℕ) = p ^ ((j : ℕ) * (d j).factorization p)
    rw [hk, hp.factorization_pow, Finsupp.single_eq_same, ← pow_mul, mul_comm k (j : ℕ)]
/-- For prime `p`, `sublatticeCount Λ (p ^ r) = primePowerSublatticeCount p (finrank ℝ E) r`. -/
theorem sublatticeCount_prime_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    sublatticeCount Λ (p ^ r) = primePowerSublatticeCount p (Module.finrank ℝ E) r := by
  rw [sublatticeCount_eq_intSublatticeCount, intSublatticeCount_prime_pow hp]
section EqOneTwo
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- First denominator-cleared Zong–Gruber formula `(1.2)` over `ℕ` (prime-factors form). -/
theorem sublatticeCount_mul_prod_primeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ} (hm : m ≠ 0) : sublatticeCount Λ m *
      (∏ p ∈ m.primeFactors, ∏ j ∈ Finset.Icc 1 (m.factorization p), (p ^ j - 1)) =
      ∏ p ∈ m.primeFactors, ∏ j ∈ Finset.Icc 1 (m.factorization p),
        (p ^ (j + Module.finrank ℝ E - 1) - 1) := by
  rw [sublatticeCount_eq_prod_primeFactors Λ hm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦ (sublatticeCount_prime_pow Λ
    (Nat.prime_of_mem_primeFactors hp) _).symm ▸
    primePowerSublatticeCount_mul_prod_Icc_sub_one p hn (m.factorization p)
/-- Second denominator-cleared Zong–Gruber formula `(1.2)` over `ℕ` (prime-factors form). -/
theorem sublatticeCount_mul_prod_primeFactors' (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ} (hm : m ≠ 0) : sublatticeCount Λ m *
      (∏ p ∈ m.primeFactors, ∏ j ∈ Finset.Icc 1 (Module.finrank ℝ E - 1), (p ^ j - 1)) =
      ∏ p ∈ m.primeFactors, ∏ j ∈ Finset.Icc 1 (Module.finrank ℝ E - 1),
        (p ^ (j + m.factorization p) - 1) := by
  rw [sublatticeCount_eq_prod_primeFactors Λ hm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦ (sublatticeCount_prime_pow Λ
    (Nat.prime_of_mem_primeFactors hp) _).symm ▸
    primePowerSublatticeCount_mul_prod_Icc_sub_one' p hn (m.factorization p)
/-- **Equation `(1.2)` (first form, prime-factors)**: rational product formula for `f_n(m)`. -/
theorem sublatticeCount_cast_rat_eq_prod_primeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ} (hm : m ≠ 0) :
    (sublatticeCount Λ m : ℚ) = ∏ p ∈ m.primeFactors, ∏ j ∈ Finset.Icc 1 (m.factorization p),
      (((p : ℚ) ^ (j + Module.finrank ℝ E - 1) - 1) / ((p : ℚ) ^ j - 1)) := by
  rw [sublatticeCount_eq_prod_primeFactors Λ hm, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hp; rw [sublatticeCount_prime_pow Λ hpp]
    exact primePowerSublatticeCount_cast_rat_eq_prod_Icc p hpp.one_lt hn (m.factorization p)
/-- **Equation `(1.2)` (second form, prime-factors)**: rational product formula for `f_n(m)`. -/
theorem sublatticeCount_cast_rat_eq_prod_primeFactors' (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ} (hm : m ≠ 0) :
    (sublatticeCount Λ m : ℚ) = ∏ p ∈ m.primeFactors, ∏ j ∈ Finset.Icc 1 (Module.finrank ℝ E - 1),
      (((p : ℚ) ^ (j + m.factorization p) - 1) / ((p : ℚ) ^ j - 1)) := by
  rw [sublatticeCount_eq_prod_primeFactors Λ hm, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hp; rw [sublatticeCount_prime_pow Λ hpp]
    exact primePowerSublatticeCount_cast_rat_eq_prod_Icc' p hpp.one_lt hn (m.factorization p)
/-- First denominator-cleared formula `(1.2)` over `ℕ` (distinct-primes `Fin l` form). -/
theorem sublatticeCount_mul_prod_distinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) :
    sublatticeCount Λ m * (∏ k : Fin l, ∏ j ∈ Finset.Icc 1 (r k), (p k ^ j - 1)) =
      ∏ k : Fin l, ∏ j ∈ Finset.Icc 1 (r k), (p k ^ (j + Module.finrank ℝ E - 1) - 1) := by
  rw [sublatticeCount_eq_prod_distinctPrimes Λ hp hinj hm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ (sublatticeCount_prime_pow Λ (hp k) _).symm ▸
    primePowerSublatticeCount_mul_prod_Icc_sub_one (p k) hn (r k)
/-- Second denominator-cleared formula `(1.2)` over `ℕ` (distinct-primes `Fin l` form). -/
theorem sublatticeCount_mul_prod_distinctPrimes' (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) : sublatticeCount Λ m *
      (∏ k : Fin l, ∏ j ∈ Finset.Icc 1 (Module.finrank ℝ E - 1), (p k ^ j - 1)) =
      ∏ k : Fin l, ∏ j ∈ Finset.Icc 1 (Module.finrank ℝ E - 1), (p k ^ (j + r k) - 1) := by
  rw [sublatticeCount_eq_prod_distinctPrimes Λ hp hinj hm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ (sublatticeCount_prime_pow Λ (hp k) _).symm ▸
    primePowerSublatticeCount_mul_prod_Icc_sub_one' (p k) hn (r k)
/-- **Equation `(1.2)` (first form, distinct-primes `Fin l`)**: rational product formula. -/
theorem sublatticeCount_cast_rat_eq_prod_distinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) : (sublatticeCount Λ m : ℚ) =
      ∏ k : Fin l, ∏ j ∈ Finset.Icc 1 (r k),
        (((p k : ℚ) ^ (j + Module.finrank ℝ E - 1) - 1) / ((p k : ℚ) ^ j - 1)) := by
  rw [sublatticeCount_eq_prod_distinctPrimes Λ hp hinj hm, Nat.cast_prod]
  exact Finset.prod_congr rfl fun k _ ↦ (sublatticeCount_prime_pow Λ (hp k) _).symm ▸
    primePowerSublatticeCount_cast_rat_eq_prod_Icc (p k) (hp k).one_lt hn (r k)
/-- **Equation `(1.2)` (second form, distinct-primes `Fin l`)**: rational product formula. -/
theorem sublatticeCount_cast_rat_eq_prod_distinctPrimes' (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) : (sublatticeCount Λ m : ℚ) =
      ∏ k : Fin l, ∏ j ∈ Finset.Icc 1 (Module.finrank ℝ E - 1),
        (((p k : ℚ) ^ (j + r k) - 1) / ((p k : ℚ) ^ j - 1)) := by
  rw [sublatticeCount_eq_prod_distinctPrimes Λ hp hinj hm, Nat.cast_prod]
  exact Finset.prod_congr rfl fun k _ ↦ (sublatticeCount_prime_pow Λ (hp k) _).symm ▸
    primePowerSublatticeCount_cast_rat_eq_prod_Icc' (p k) (hp k).one_lt hn (r k)
end EqOneTwo
section EqOneThree
/-- For prime `p`, `Matrix.SNFSet n (p ^ r) ≃ ZLattice.PartitionTuple n r`, mapping `S` to its
`p`-adic exponent tuple `i ↦ multiplicity p (S.1 i i).natAbs`. -/
noncomputable def snfSetPrimePowEquivPartitionTuple {p : ℕ} (hp : p.Prime) (n r : ℕ) :
    Matrix.SNFSet n (p ^ r) ≃ PartitionTuple n r where
  toFun S := ⟨fun i ↦ multiplicity p (S.1 i i).natAbs, by
    have hpow : ∀ i : Fin n, p ^ multiplicity p (S.1 i i).natAbs = (S.1 i i).natAbs := fun i ↦ by
      obtain ⟨k, _, hk⟩ := S.exists_diag_eq_prime_pow hp i
      have hnat : (S.1 i i).natAbs = p ^ k := by have := congrArg Int.natAbs hk; simpa using this
      rw [hnat, Nat.multiplicity_eq_factorization hp, hp.factorization_pow]; simp
    refine ⟨fun i j hij ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ?_,
      Nat.pow_right_injective hp.one_lt (by
        dsimp only; rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl fun i _ ↦ hpow i,
          S.prod_diag_natAbs])⟩
    rw [hpow i, hpow j]; exact Int.natAbs_dvd_natAbs.mpr (S.isSNF.diag_dvd hij)⟩
  invFun α :=
    ⟨Matrix.diagonal fun i ↦ (p ^ α i : ℤ), (Matrix.isSNF_diagonal_iff _).mpr
      ⟨fun i ↦ Nat.cast_pos.mpr (pow_pos hp.pos _),
       fun _ _ hij ↦ Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (α.monotone hij))⟩,
      by rw [Matrix.det_diagonal]; push_cast; rw [Finset.prod_pow_eq_pow_sum, α.sum_eq]⟩
  left_inv S := Matrix.SNFSet.ext <| by
    dsimp only; conv_rhs => rw [S.isSNF.eq_diagonal]
    congr 1; ext i; obtain ⟨k, _, hk⟩ := S.exists_diag_eq_prime_pow hp i
    have hnat : (S.1 i i).natAbs = p ^ k := by have := congrArg Int.natAbs hk; simpa using this
    rw [hnat, Nat.multiplicity_eq_factorization hp, hp.factorization_pow]
    simpa [Finsupp.single_eq_same] using hk.symm
  right_inv α := PartitionTuple.ext fun i ↦ by
    dsimp only; rw [Matrix.diagonal_apply_eq]
    have hnat : ((p ^ α i : ℤ).natAbs) = p ^ α i := Int.natAbs_natCast _
    rw [hnat, Nat.multiplicity_eq_factorization hp, hp.factorization_pow, Finsupp.single_eq_same]
/-- For prime `p`, `intUnimodularClassCount n (p ^ r) = partitionTupleCount n r`. -/
theorem intUnimodularClassCount_prime_pow {p : ℕ} (hp : p.Prime) (n r : ℕ) :
    intUnimodularClassCount n (p ^ r) = partitionTupleCount n r := by
  rw [intUnimodularClassCount_def, partitionTupleCount_def,
    Fintype.card_congr (snfSetPrimePowEquivPartitionTuple hp n r)]
/-- For prime `p`, `unimodularClassCount Λ (p ^ r) = partitionTupleCount (finrank ℝ E) r`. -/
theorem unimodularClassCount_prime_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    unimodularClassCount Λ (p ^ r) = partitionTupleCount (Module.finrank ℝ E) r := by
  rw [unimodularClassCount_eq_intUnimodularClassCount, intUnimodularClassCount_prime_pow hp]
/-- **Equation `(1.3)` (prime-factors form)**: for nonzero `m`,
`g_n(m) = ∏ p ∈ m.primeFactors, p_n(v_p(m))`. -/
theorem unimodularClassCount_eq_prod_partitionTupleCount {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (hm : m ≠ 0) : unimodularClassCount Λ m =
      ∏ p ∈ m.primeFactors, partitionTupleCount (Module.finrank ℝ E) (m.factorization p) := by
  rw [unimodularClassCount_eq_prod_primeFactors Λ hm]
  exact Finset.prod_congr rfl fun p hp ↦
    unimodularClassCount_prime_pow Λ (Nat.prime_of_mem_primeFactors hp) _
/-- **Equation `(1.3)` (distinct-primes `Fin l` form)**: for `m = ∏ k, p k ^ r k`,
`g_n(m) = ∏ k, p_n(r k)`. -/
theorem unimodularClassCount_eq_prod_partitionTupleCount_distinctPrimes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ} {m : ℕ} (hm : m = ∏ k : Fin l, p k ^ r k) :
    unimodularClassCount Λ m = ∏ k : Fin l, partitionTupleCount (Module.finrank ℝ E) (r k) := by
  rw [unimodularClassCount_eq_prod_distinctPrimes Λ hp hinj hm]
  exact Finset.prod_congr rfl fun k _ ↦ unimodularClassCount_prime_pow Λ (hp k) (r k)
end EqOneThree
end EquationsOneTwoThree
end ZLattice
end Papers.arxiv_2310_12519
