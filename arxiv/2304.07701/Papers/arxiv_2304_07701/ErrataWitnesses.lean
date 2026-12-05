module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_07701.SauermannWigderson

/-!
# Zero-Ring Counterexamples and Non-Domain Witnesses (`arXiv:2304.07701`)

This module provides concrete machine-checked counterexamples over the zero commutative ring
`ZMod 1` justifying the `[Nontrivial R]` hypotheses added to dominant-monic, quotient-rank,
Gröbner-basis, and set-difference existence statements, together with intended-domain
non-vacuity witnesses over `ZMod 6` (`ℤ/6ℤ`, a commutative ring with zero divisors `2 * 3 = 0`)
and `ℤ` (where Condition `(D)` holds without Condition `(F)`).

## Main declarations

* `Papers.arxiv_2304_07701.zmod_one_not_isDomMonic`: over `ZMod 1`, every polynomial has empty
  support and hence fails to be dominant-monic.
* `Papers.arxiv_2304_07701.lemma41_zmod_one_counterexample`: over `ZMod 1`, all hypotheses of
  the Taylor-grid quotient rank formula hold with `ζ₁ = 1`, whereas `minGenRank = 0`.
* `Papers.arxiv_2304_07701.thm51_zmod_one_counterexample`: over `ZMod 1`, Condition `(D)`,
  co-finiteness of `∇(D)`, `0 ∉ Bₐ`, and `ζ₁ = ζ₂ = 1` all hold, yet `mezeiPoly` is neither
  dominant-monic nor a dominant-monic Gröbner basis of `mezeiIdeal`.
* `Papers.arxiv_2304_07701.thm54_zmod_one_counterexample`: over `ZMod 1`, `E k ⊆ S k`,
  positive multiplicity, Condition `(D)`, `0 < t`, and nonemptiness of `∏ i, S i` all hold, yet
  `sauermannWigdersonBasis` is neither dominant-monic nor a dominant-monic Gröbner basis of
  `sauermannWigdersonIdeal`.
* `Papers.arxiv_2304_07701.cor52_part4_zmod_one_counterexample`: over `ZMod 1`, all hypotheses
  of the Sauermann–Wigderson set-difference witness hold, yet no polynomial lies outside the
  power-product ideal `ℐ₁`.
* `Papers.arxiv_2304_07701.zmod_six_not_isDomain`,
  `Papers.arxiv_2304_07701.zmod_six_satisfiesConditionD_pair`,
  `Papers.arxiv_2304_07701.zmod_six_punctured_and_alon_furedi_witness`,
  `Papers.arxiv_2304_07701.int_satisfiesConditionD_not_conditionF`: non-vacuity witnesses on
  `ZMod 6` and `ℤ` jointly instantiating the multiset, punctured, and Alon–Füredi hypotheses.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped nonZeroDivisors

/-! ### Counterexamples over the zero commutative ring `ZMod 1` -/

section ZeroRingCounterexamples

private lemma zmod_one_support_eq_empty (g : MvPolynomial (Fin 1) (ZMod 1)) :
    g.support = ∅ := by
  ext α; simp [Subsingleton.elim (g.coeff α) 0]

/-- Over the zero commutative ring `ZMod 1`, no multivariate polynomial is dominant-monic
because every polynomial has empty support. -/
theorem zmod_one_not_isDomMonic (g : MvPolynomial (Fin 1) (ZMod 1)) :
    ¬ IsDomMonic g := by
  rw [isDomMonic_iff]; rintro ⟨θ, hθ, -⟩; simp [zmod_one_support_eq_empty g] at hθ

private lemma compl_upperClosure_single_fin_one :
    (upperClosure ({Finsupp.single (0 : Fin 1) 1} : Set (Fin 1 →₀ ℕ)) :
      Set (Fin 1 →₀ ℕ))ᶜ = {0} := by
  ext α
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, Set.mem_singleton_iff,
    exists_eq_left]
  refine ⟨fun hnot ↦ Finsupp.ext fun i ↦ ?_, ?_⟩
  · rw [Fin.eq_zero i, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    refine hnot fun j ↦ ?_
    rw [Fin.eq_zero j, Finsupp.single_eq_same]; omega
  · rintro rfl hle; have h0 := hle 0; simp at h0

private lemma piFinset_singleton_zmod_one :
    Fintype.piFinset (fun _ : Fin 1 ↦ ({0} : Finset (ZMod 1))) = {0} := by
  ext a
  simp only [Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim a 0, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Over `ZMod 1`, the singleton grid `S = fun _ ↦ {0}` and exponent family
`B = fun _ ↦ {Finsupp.single 0 1}` satisfy Condition `(F)` and upper-closure co-finiteness with
`zeta1 S B = 1`, yet the quotient module has `minGenRank` equal to `0` rather than `zeta1 S B`. -/
theorem lemma41_zmod_one_counterexample :
    let S : Fin 1 → Finset (ZMod 1) := fun _ ↦ {0}
    let B : (Fin 1 → ZMod 1) → Set (Fin 1 →₀ ℕ) := fun _ ↦ {Finsupp.single 0 1}
    (∀ i, SatisfiesConditionF (S i : Set (ZMod 1))) ∧
    (∀ a : Fin 1 → ZMod 1, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin 1 →₀ ℕ))ᶜ).Finite) ∧
    zeta1 S B = 1 ∧
    minGenRank (ZMod 1) (MvPolynomial (Fin 1) (ZMod 1) ⧸ taylorGridIdeal S B) = 0 ∧
    minGenRank (ZMod 1) (MvPolynomial (Fin 1) (ZMod 1) ⧸ taylorGridIdeal S B) ≠
      zeta1 S B := by
  intro S B
  have hSF : ∀ i, SatisfiesConditionF (S i : Set (ZMod 1)) :=
    fun _ ↦ satisfiesConditionF_iff.mpr fun a b _ _ hab ↦ absurd (Subsingleton.elim a b) hab
  have hBfin : ∀ a : Fin 1 → ZMod 1, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin 1 →₀ ℕ))ᶜ).Finite := fun _ _ ↦ by
    dsimp only [B]; rw [compl_upperClosure_single_fin_one]; exact Set.finite_singleton 0
  have hzeta1 : zeta1 S B = 1 := by
    rw [zeta1_def, piFinset_singleton_zmod_one, Finset.sum_singleton]
    dsimp only [B]; rw [compl_upperClosure_single_fin_one, Set.ncard_singleton]
  have hspan : Submodule.span (ZMod 1)
      ((∅ : Finset (MvPolynomial (Fin 1) (ZMod 1) ⧸ taylorGridIdeal S B)) :
        Set (MvPolynomial (Fin 1) (ZMod 1) ⧸ taylorGridIdeal S B)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx0 : x = 0 := by rw [← one_smul (ZMod 1) x, Subsingleton.elim (1 : ZMod 1) 0, zero_smul]
    rw [hx0]; exact Submodule.zero_mem _
  have hrank :
      minGenRank (ZMod 1) (MvPolynomial (Fin 1) (ZMod 1) ⧸ taylorGridIdeal S B) = 0 :=
    Nat.eq_zero_of_le_zero (minGenRank_le_of_span_eq_top hspan)
  exact ⟨hSF, hBfin, hzeta1, hrank, by rw [hrank, hzeta1]; decide⟩

/-- Over `ZMod 1`, the singleton grid `S = fun _ ↦ {0}` with unit-indexed multiplicity
`ε = fun _ _ _ ↦ 1` satisfies Condition `(D)`, co-finiteness of `(upperClosure (mezeiD S ε))ᶜ`,
nonemptiness of the grid, `0 ∉ mezeiBa ε a`, and `zeta1 S (mezeiBa ε) = zeta2 (mezeiD S ε)`, yet
`mezeiPoly S ε ()` is not dominant-monic and `mezeiPoly S ε` is not a dominant-monic Gröbner
basis of `mezeiIdeal S ε`. -/
theorem thm51_zmod_one_counterexample :
    let S : Fin 1 → Finset (ZMod 1) := fun _ ↦ {0}
    let ε : Fin 1 → ZMod 1 → Unit → ℕ := fun _ _ _ ↦ 1
    (∀ k, SatisfiesConditionD (S k : Set (ZMod 1))) ∧
    (∃ a : Fin 1 → ZMod 1, ∀ i, a i ∈ S i) ∧
    (∀ a : Fin 1 → ZMod 1, (∀ i, a i ∈ S i) → (0 : Fin 1 →₀ ℕ) ∉ mezeiBa ε a) ∧
    ((upperClosure (mezeiD S ε) : Set (Fin 1 →₀ ℕ))ᶜ).Finite ∧
    zeta1 S (mezeiBa ε) = zeta2 (mezeiD S ε) ∧
    ¬ IsDomMonic (mezeiPoly S ε ()) ∧
    ¬ IsDomGrobnerBasis (mezeiPoly S ε) (mezeiIdeal S ε) := by
  intro S ε
  have hSD : ∀ k, SatisfiesConditionD (S k : Set (ZMod 1)) :=
    fun _ ↦ satisfiesConditionD_iff.mpr fun a b _ _ hab ↦ absurd (Subsingleton.elim a b) hab
  have htheta : mezeiTheta S ε () = Finsupp.single 0 1 :=
    Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, mezeiTheta_apply]; simp [S, ε]
  have hD : mezeiD S ε = {Finsupp.single 0 1} := by ext α; simp [htheta, eq_comm]
  have hBa : ∀ a : Fin 1 → ZMod 1, mezeiBa ε a = {Finsupp.single 0 1} := fun a ↦ by
    have hpt : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 ↦ ε i (a i) ()) =
        Finsupp.single 0 1 := Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simp [ε]
    ext α; simp [hpt, eq_comm]
  have hB0 : ∀ a : Fin 1 → ZMod 1, (∀ i, a i ∈ S i) → (0 : Fin 1 →₀ ℕ) ∉ mezeiBa ε a := by
    intro a _ hmem; rw [hBa a, Set.mem_singleton_iff] at hmem
    have h0 := DFunLike.congr_fun hmem 0; simp at h0
  have hDfin : ((upperClosure (mezeiD S ε) : Set (Fin 1 →₀ ℕ))ᶜ).Finite := by
    rw [hD, compl_upperClosure_single_fin_one]; exact Set.finite_singleton 0
  have hzeta1 : zeta1 S (mezeiBa ε) = 1 := by
    rw [zeta1_def, piFinset_singleton_zmod_one, Finset.sum_singleton, hBa 0,
      compl_upperClosure_single_fin_one, Set.ncard_singleton]
  have hzeta2 : zeta2 (mezeiD S ε) = 1 := by
    rw [zeta2_def, hD, compl_upperClosure_single_fin_one, Set.ncard_singleton]
  have hnotMonic : ¬ IsDomMonic (mezeiPoly S ε ()) :=
    zmod_one_not_isDomMonic (mezeiPoly S ε ())
  refine ⟨hSD, ⟨0, fun _ ↦ Finset.mem_singleton_self 0⟩, hB0, hDfin,
    hzeta1.trans hzeta2.symm, hnotMonic, fun hgb ↦ hnotMonic (hgb.isDomMonic ())⟩

/-- Over `ZMod 1`, `S = E = fun _ ↦ {0}`, `ψ = fun _ _ ↦ 1`, and `t = 1` satisfy `E k ⊆ S k`,
positive multiplicity, Condition `(D)`, `0 < t`, and nonemptiness of `∏ i, S i`, yet no polynomial
in `sauermannWigdersonBasis S E ψ 1` is dominant-monic and `sauermannWigdersonBasis S E ψ 1` is not
a dominant-monic Gröbner basis of `sauermannWigdersonIdeal S E ψ 1`. -/
theorem thm54_zmod_one_counterexample :
    let S : Fin 1 → Finset (ZMod 1) := fun _ ↦ {0}
    let E : Fin 1 → Finset (ZMod 1) := fun _ ↦ {0}
    let ψ : Fin 1 → ZMod 1 → ℕ := fun _ _ ↦ 1
    (∀ k, E k ⊆ S k) ∧
    (∀ k, IsPosMultiset (S k : Set (ZMod 1)) (ψ k)) ∧
    (∀ k, SatisfiesConditionD (S k : Set (ZMod 1))) ∧
    0 < (1 : ℕ) ∧
    (∃ v : Fin 1 → ZMod 1, ∀ i, v i ∈ S i) ∧
    (∀ α, ¬ IsDomMonic (sauermannWigdersonBasis S E ψ 1 α)) ∧
    ¬ IsDomGrobnerBasis (sauermannWigdersonBasis S E ψ 1)
      (sauermannWigdersonIdeal S E ψ 1) := by
  intro S E ψ
  have hnotMonic : ∀ α, ¬ IsDomMonic (sauermannWigdersonBasis S E ψ 1 α) :=
    fun α ↦ zmod_one_not_isDomMonic (sauermannWigdersonBasis S E ψ 1 α)
  obtain ⟨α₀, hα₀⟩ := nonempty_sauermannWigdersonIndex 1 1
  exact ⟨fun _ ↦ Finset.Subset.refl _,
    fun _ ↦ by simp [ψ, isPosMultiset_iff],
    fun _ ↦ satisfiesConditionD_iff.mpr fun a b _ _ hab ↦ absurd (Subsingleton.elim a b) hab,
    Nat.zero_lt_one,
    ⟨0, fun _ ↦ Finset.mem_singleton_self 0⟩,
    hnotMonic,
    fun hgb ↦ hnotMonic ⟨α₀, hα₀⟩ (hgb.isDomMonic ⟨α₀, hα₀⟩)⟩

/-- Over `ZMod 1`, `S = E = fun _ ↦ {0}` and `ψ = fun _ _ ↦ 1` satisfy Condition `(D)`, positive
multiplicity, coordinatewise inclusion `E k ⊆ S k`, and nonemptiness of `∏ i, E i`, yet no
polynomial lies outside `powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) 1`. -/
theorem cor52_part4_zmod_one_counterexample :
    let S : Fin 1 → Finset (ZMod 1) := fun _ ↦ {0}
    let E : Fin 1 → Finset (ZMod 1) := fun _ ↦ {0}
    let ψ : Fin 1 → ZMod 1 → ℕ := fun _ _ ↦ 1
    (∀ k, SatisfiesConditionD (S k : Set (ZMod 1))) ∧
    (∀ k, IsPosMultiset (S k : Set (ZMod 1)) (ψ k)) ∧
    (∀ k, E k ⊆ S k) ∧
    (∃ v : Fin 1 → ZMod 1, ∀ i, v i ∈ E i) ∧
    ¬ ∃ f : MvPolynomial (Fin 1) (ZMod 1),
      f ∉ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) 1 := by
  intro S E ψ
  refine ⟨fun _ ↦ satisfiesConditionD_iff.mpr fun a b _ _ hab ↦
      absurd (Subsingleton.elim a b) hab,
    fun _ ↦ by simp [ψ, isPosMultiset_iff],
    fun _ ↦ Finset.Subset.refl _,
    ⟨0, fun _ ↦ Finset.mem_singleton_self 0⟩, ?_⟩
  rintro ⟨f, hf⟩
  have hf0 : f = 0 := by ext d; exact Subsingleton.elim _ _
  exact hf (hf0 ▸ Ideal.zero_mem _)

end ZeroRingCounterexamples

/-! ### Non-vacuity witnesses over `ZMod 6` and `ℤ` -/

section NonDomainWitnesses

/-- The commutative ring `ZMod 6` (`ℤ/6ℤ`) is not an integral domain because `2 ≠ 0`, `3 ≠ 0`,
and `2 * 3 = 0`. -/
theorem zmod_six_not_isDomain : ¬ IsDomain (ZMod 6) := by
  intro h
  let _ : IsDomain (ZMod 6) := h
  have hmul : (2 : ZMod 6) * 3 = 0 := by decide
  rcases mul_eq_zero.mp hmul with h2 | h3 <;> [revert h2; revert h3] <;> decide

/-- In the non-domain commutative ring `ZMod 6`, the pair `S₀ = {0, 1}` has cardinality `2` and
satisfies both Condition `(F)` and Condition `(D)` since `1 - 0 = 1` and `0 - 1 = -1` are
multiplicative units. -/
theorem zmod_six_satisfiesConditionD_pair :
    let S₀ : Finset (ZMod 6) := {0, 1}
    S₀.card = 2 ∧
    SatisfiesConditionF (S₀ : Set (ZMod 6)) ∧
    SatisfiesConditionD (S₀ : Set (ZMod 6)) := by
  intro S₀
  have hSF : SatisfiesConditionF (S₀ : Set (ZMod 6)) := by
    rw [satisfiesConditionF_iff]
    intro a b ha hb hab
    simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      [exact absurd rfl hab; simp; simp; exact absurd rfl hab]
  exact ⟨by decide, hSF, hSF.satisfiesConditionD⟩

/-- Over the non-domain commutative ring `ZMod 6`, the Boolean square `S = fun _ ↦ {0, 1}`,
puncture `E = fun _ ↦ {0}`, multiplicity `ψ = fun _ _ ↦ 1`, polynomial
`f = (X 0 - 1) * (X 1 - 1)`, and exponent bound `β = (1, 1)` jointly satisfy all hypotheses of
the multiset, punctured, and generalized Alon–Füredi Nullstellensätze, with normal-form remainder
`f` of exact total degree `2`. -/
theorem zmod_six_punctured_and_alon_furedi_witness :
    let S : Fin 2 → Finset (ZMod 6) := fun _ ↦ {0, 1}
    let E : Fin 2 → Finset (ZMod 6) := fun _ ↦ {0}
    let ψ : Fin 2 → ZMod 6 → ℕ := fun _ _ ↦ 1
    let f : MvPolynomial (Fin 2) (ZMod 6) := (X 0 - 1) * (X 1 - 1)
    let β : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
    ¬ IsDomain (ZMod 6) ∧
    (∀ k, (S k).Nonempty) ∧
    (∀ k, E k ⊆ S k) ∧
    (∀ k, IsPosMultiset (S k : Set (ZMod 6)) (ψ k)) ∧
    (∀ k, SatisfiesConditionD (S k : Set (ZMod 6))) ∧
    (∀ a : Fin 2 → ZMod 6, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ γ : Fin 2 →₀ ℕ,
      (∑ i, γ i / ψ i (a i) : ℤ) ≤ (1 : ℤ) - 1 → (taylor a f).coeff γ = 0) ∧
    ((∀ i, (0 : Fin 2 → ZMod 6) i ∈ S i) ∧ f.eval 0 ≠ 0) ∧
    (f ∉ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) 1) ∧
    (f ≠ 0 ∧ (∀ k, β k ≤ (S k).card - 1) ∧ ∀ α ∈ f.support, α ≤ β) ∧
    ((∏ k : Fin 2, ∏ u ∈ S k \ E k, (X k - C u : MvPolynomial (Fin 2) (ZMod 6)) ^ ψ k u) ∣ f ∧
      f.totalDegree = 2) := by
  intro S E ψ f β
  obtain ⟨hcard0, -, hSD0⟩ := zmod_six_satisfiesConditionD_pair
  have hSne : ∀ k, (S k).Nonempty := fun _ ↦ ⟨0, by simp [S]⟩
  have hES : ∀ k, E k ⊆ S k := fun _ u hu ↦ by simp [E] at hu; simp [S, hu]
  have hψ : ∀ k, IsPosMultiset (S k : Set (ZMod 6)) (ψ k) :=
    fun _ ↦ by simp [ψ, isPosMultiset_iff]
  have hSD : ∀ k, SatisfiesConditionD (S k : Set (ZMod 6)) := fun _ ↦ hSD0
  have hf_van : ∀ a : Fin 2 → ZMod 6, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) →
      ∀ γ : Fin 2 →₀ ℕ, (∑ i, γ i / ψ i (a i) : ℤ) ≤ (1 : ℤ) - 1 →
        (taylor a f).coeff γ = 0 := by
    intro a haS hnotE γ hle
    have hγ0 : γ = 0 := by
      have hsum : (γ 0 : ℤ) + (γ 1 : ℤ) ≤ 0 := by simpa [ψ, Fin.sum_univ_two] using hle
      refine Finsupp.ext fun i ↦ ?_
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp <;> omega
    subst hγ0
    rw [← constantCoeff_eq, constantCoeff_taylor]
    push Not at hnotE
    obtain ⟨i, hiE⟩ := hnotE
    have hiS := haS i
    simp only [E, Finset.mem_singleton] at hiE
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
    have hi1 : a i = 1 := hiS.resolve_left hiE
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [f, hi1]
  have hwS : ∀ i, (0 : Fin 2 → ZMod 6) i ∈ S i := fun _ ↦ by simp [S]
  have hfw : f.eval 0 ≠ 0 := by
    rw [show f.eval 0 = (1 : ZMod 6) by simp [f]]
    decide
  have hf_not_mem : f ∉ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) 1 := by
    rw [mem_powerProductIdeal_multiset_iff S ψ hψ hSD 1 f]
    intro hall
    have h0 := hall 0 hwS 0 (by simp)
    rw [← constantCoeff_eq, constantCoeff_taylor] at h0
    exact hfw h0
  have hsupp_factor : ∀ (i : Fin 2) (γ : Fin 2 →₀ ℕ),
      γ ∈ (X i - 1 : MvPolynomial (Fin 2) (ZMod 6)).support → γ ≤ Finsupp.single i 1 := by
    intro i γ hγ
    rw [show (X i - 1 : MvPolynomial (Fin 2) (ZMod 6)) = X i + C (-1 : ZMod 6) by
      simp [sub_eq_add_neg]] at hγ
    rcases Finset.mem_union.mp (support_add hγ) with hX | hC
    · rw [X] at hX
      exact (Finset.mem_singleton.mp (support_monomial_subset hX)).le
    · have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := (0 : Fin 2 →₀ ℕ)) hC)
      simp [h0]
  have hf_supp : ∀ α ∈ f.support, α ≤ β := by
    intro α hα
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hα)
    have h₁ := hsupp_factor 0 γ₁ hγ₁
    have h₂ := hsupp_factor 1 γ₂ hγ₂
    intro j
    have h1j := h₁ j
    have h2j := h₂ j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [Finsupp.coe_add, Pi.add_apply, β,
        Finsupp.coe_equivFunOnFinite_symm] at h1j h2j ⊢ <;>
      simp at h1j h2j <;> omega
  have hrem : ∀ γ ∈ f.support, ∀ α : Fin 2 →₀ ℕ, (∑ i, α i) = 1 →
      ∃ k : Fin 2, (γ k : ℤ) ≤ ((∑ u ∈ S k, ψ k u) * α k : ℤ) - 1 := by
    intro γ hγ α hα
    have hγβ := hf_supp γ hγ
    have hsum_ψ : ∀ k : Fin 2, ∑ u ∈ S k, ψ k u = 2 := fun k ↦ by dsimp only [S, ψ]; simp [hcard0]
    rw [Fin.sum_univ_two] at hα
    by_cases hα0 : 1 ≤ α 0
    · exact ⟨0, by have : γ 0 ≤ 1 := (by simpa [β] using hγβ 0); rw [hsum_ψ 0]; omega⟩
    · exact ⟨1, by have : γ 1 ≤ 1 := (by simpa [β] using hγβ 1); rw [hsum_ψ 1]; omega⟩
  have hdiff : f - f ∈ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) 1 := by
    rw [sub_self]; exact Ideal.zero_mem _
  have hdvd :
      (∏ k : Fin 2, ∏ u ∈ S k \ E k, (X k - C u : MvPolynomial (Fin 2) (ZMod 6)) ^ ψ k u) ∣ f :=
    ((existsUnique_remainder_punctured_multiset S E hES ψ hψ hSD 1 hf_van).2 f hdiff hrem).2.2
  have hdeg_low : 2 ≤ f.totalDegree := by
    have hb := (degree_bound_punctured_multiset S E hES ψ hψ hSD Nat.one_pos hf_van hdiff hrem
      ⟨0, hwS, hfw⟩ 0).1
    have hsdiff : ∀ k : Fin 2, ∑ u ∈ S k \ E k, ψ k u = 1 := fun k ↦ by
      rw [show S k \ E k = {1} by decide]; simp [ψ]
    simpa [hsdiff] using hb
  have hdeg_high : f.totalDegree ≤ 2 := Finset.sup_le fun α hα ↦ by
    have h0 : α 0 ≤ 1 := by simpa [β] using hf_supp α hα 0
    have h1 : α 1 ≤ 1 := by simpa [β] using hf_supp α hα 1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  refine ⟨zmod_six_not_isDomain, hSne, hES, hψ, hSD, hf_van, ⟨hwS, hfw⟩, hf_not_mem,
    ⟨fun h0 ↦ hfw (by simp [h0]), fun k ↦ ?_, hf_supp⟩, ⟨hdvd, le_antisymm hdeg_high hdeg_low⟩⟩
  have hcardk : (S k).card = 2 := hcard0
  simp [β, hcardk]

/-- Over `ℤ`, the pair `{0, 2}` satisfies Condition `(D)` because `±2` are non-zero-divisors,
yet fails Condition `(F)` because `2` is not a unit in `ℤ`. -/
theorem int_satisfiesConditionD_not_conditionF :
    let S₀ : Finset ℤ := {0, 2}
    S₀.card = 2 ∧
    SatisfiesConditionD (S₀ : Set ℤ) ∧
    ¬ SatisfiesConditionF (S₀ : Set ℤ) := by
  intro S₀
  refine ⟨by decide, satisfiesConditionD_of_isDomain (S₀ : Set ℤ), fun hSF ↦ ?_⟩
  have hunit : IsUnit ((2 : ℤ) - 0) :=
    satisfiesConditionF_iff.mp hSF (by simp [S₀]) (by simp [S₀]) (by decide)
  rw [sub_zero, Int.isUnit_iff] at hunit
  omega

end NonDomainWitnesses

end Papers.arxiv_2304_07701
