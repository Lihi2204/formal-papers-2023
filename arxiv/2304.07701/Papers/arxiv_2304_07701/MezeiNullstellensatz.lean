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

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2304_07701.TaylorVanishing
public import Papers.arxiv_2304_07701.UnivariatePowers

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Variables
import Papers.arxiv_2304_07701.ExponentCounting

/-!
# Extensions of Mezei's Nullstellensatz and Multiset Nullstellensätze (`arXiv:2304.07701`)

This module formalizes the commutative-ring extension of Mezei's Nullstellensatz (`Lemma 5.1`
and `Theorem 5.1`), the power-product ideal `ℐ_t(g_1, ..., g_n)` (`Notation 5.1` and
`Proposition 5.1`), and the common generalization of the Kós–Rónyai–Mészáros multiset
Nullstellensatz and Ball–Serra Nullstellensatz with multiplicity (`Theorem 5.2`) from Sections 5.1
and 5.2 of Yang Xu, Haibin Kan, and Guangyue Han, *A Gröbner Basis Approach to Combinatorial
Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.mezeiPoly`, `Papers.arxiv_2304_07701.mezeiTheta`,
  `Papers.arxiv_2304_07701.mezeiD`, `Papers.arxiv_2304_07701.mezeiBa`,
  `Papers.arxiv_2304_07701.mezeiIdeal`: equations `(5.1)–(5.5)` and structural lemmas.
* `Papers.arxiv_2304_07701.zeta1_mezeiBa_le_zeta2_mezeiD`: `Lemma 5.1`.
* `Papers.arxiv_2304_07701.isDomGrobnerBasis_mezeiPoly_of_conditionD`,
  `Papers.arxiv_2304_07701.exists_linearCombination_and_maximal_mezei`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_mezeiPoly_iff`: `Theorem 5.1 (1)–(2)`.
* `Papers.arxiv_2304_07701.powerProductIdeal`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_powerProductIdeal`,
  `Papers.arxiv_2304_07701.existsUnique_remainder_powerProductIdeal`,
  `Papers.arxiv_2304_07701.supp_and_orderDeg_of_remainder_powerProductIdeal`: `Notation 5.1`
  and `Proposition 5.1 (1)–(2)`.
* `Papers.arxiv_2304_07701.mem_powerProductIdeal_multiset_iff`,
  `Papers.arxiv_2304_07701.exists_linearCombination_and_maximal_multiset`,
  `Papers.arxiv_2304_07701.conditionD_of_taylor_vanishing_imp_mem_powerProductIdeal`:
  `Theorem 5.2 (1)–(3)`.

## Source correspondence

Corresponds to Section 5.1 (equations `(5.1)–(5.6)`, Lemma 5.1, Theorem 5.1, lines 549–606)
and Section 5.2 (Notation 5.1, Proposition 5.1, Theorem 5.2, lines 611–702) of
`main.tex` (`arXiv:2304.07701`).

## Formalization Notes

* Section 2 (`main.tex` line 141) does not explicitly assume `1_R ≠ 0_R`, allowing the zero
  commutative ring `ZMod 1` (`1_R = 0_R`) on which `mezeiPoly` has empty support and is neither
  dominant-monic nor a dominant-monic Gröbner basis (`thm51_zmod_one_counterexample`).
  Accordingly, `isDomMonic_mezeiPoly`, `domLeadingExp_mezeiPoly`,
  `isDomGrobnerBasis_mezeiPoly_of_conditionD`, and `isDomGrobnerBasis_mezeiPoly_iff` include
  `[Nontrivial R]` (see `README.md#formalization-notes`, item 2), whereas
  `exists_linearCombination_and_maximal_mezei`
  holds over arbitrary `[CommRing R]`.
* `Proposition 5.1 (2)` and `Theorem 5.2 (1)` express `β_s ≤ deg(g_s) α_s - 1` and
  `∑ ⌊β_i / ψ_i(a_i)⌋ ≤ t - 1` over `ℤ` so that `α_s = 0` and `t = 0` (`ℐ_0 = ⊤`, `ψ = 0`) are
  handled without truncated natural-number subtraction.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise

/-! ### Section 5.1: Definitions `(5.1)–(5.5)` and structural properties -/

section MezeiDefs

variable {n : ℕ} {R : Type*} {Λ : Type*}

/-- The leading exponent vector
`θ(r) = (∑ u ∈ S 0, ε 0 u r, ..., ∑ u ∈ S (n - 1), ε (n - 1) u r) ∈ Fin n →₀ ℕ`. -/
noncomputable def mezeiTheta (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) (r : Λ) :
    Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ ∑ u ∈ S i, ε i u r

/-- Definitional unfolding of `mezeiTheta`. -/
theorem mezeiTheta_def (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) :
    mezeiTheta S ε = fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ ∑ u ∈ S i, ε i u r := by
  ext r
  rw [mezeiTheta]

/-- Coordinate evaluation of `mezeiTheta`. -/
@[simp, grind =]
theorem mezeiTheta_apply (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) (r : Λ) (i : Fin n) :
    mezeiTheta S ε r i = ∑ u ∈ S i, ε i u r := by
  rw [mezeiTheta_def, Finsupp.coe_equivFunOnFinite_symm]

/-- The leading-exponent set `D = {θ(r) | r ∈ Λ} ⊆ Fin n →₀ ℕ`. -/
noncomputable def mezeiD (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) : Set (Fin n →₀ ℕ) :=
  Set.range (mezeiTheta S ε)

/-- Definitional unfolding of `mezeiD`. -/
theorem mezeiD_def (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) :
    mezeiD S ε = Set.range (mezeiTheta S ε) := by
  rw [mezeiD]

/-- Membership characterization for `mezeiD`. -/
@[simp, grind =]
theorem mem_mezeiD_iff {S : Fin n → Finset R} {ε : Fin n → R → Λ → ℕ} {α : Fin n →₀ ℕ} :
    α ∈ mezeiD S ε ↔ ∃ r : Λ, mezeiTheta S ε r = α := by
  rw [mezeiD_def]
  rfl

/-- The local exponent set
`Bₐ = {(ε(0, a 0, r), ..., ε(n - 1, a (n - 1), r)) | r ∈ Λ} ⊆ Fin n →₀ ℕ`. -/
noncomputable def mezeiBa (ε : Fin n → R → Λ → ℕ) (a : Fin n → R) : Set (Fin n →₀ ℕ) :=
  Set.range fun r : Λ ↦ Finsupp.equivFunOnFinite.symm fun i ↦ ε i (a i) r

/-- Definitional unfolding of `mezeiBa`. -/
theorem mezeiBa_def (ε : Fin n → R → Λ → ℕ) (a : Fin n → R) :
    mezeiBa ε a = Set.range fun r : Λ ↦ Finsupp.equivFunOnFinite.symm fun i ↦ ε i (a i) r := by
  rw [mezeiBa]

/-- Membership characterization for `mezeiBa`. -/
@[simp, grind =]
theorem mem_mezeiBa_iff {ε : Fin n → R → Λ → ℕ} {a : Fin n → R} {α : Fin n →₀ ℕ} :
    α ∈ mezeiBa ε a ↔ ∃ r : Λ, (Finsupp.equivFunOnFinite.symm fun i ↦ ε i (a i) r) = α := by
  rw [mezeiBa_def]
  rfl

/-- Finiteness of `(upperClosure (mezeiBa ε a))ᶜ` for every grid point `a ∈ ∏ i, S i` when
`(upperClosure (mezeiD S ε))ᶜ` is finite. -/
theorem finite_compl_upperClosure_mezeiBa (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (hDfin : ((upperClosure (mezeiD S ε) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    {a : Fin n → R} (ha : ∀ i, a i ∈ S i) :
    ((upperClosure (mezeiBa ε a) : Set (Fin n →₀ ℕ))ᶜ).Finite := by
  rw [finite_compl_upperClosure_iff] at hDfin ⊢
  intro k
  obtain ⟨_, ⟨r, rfl⟩, hsupp⟩ := hDfin k
  refine ⟨Finsupp.equivFunOnFinite.symm fun i ↦ ε i (a i) r, ⟨r, rfl⟩, fun l hlk ↦ ?_⟩
  rw [Finsupp.coe_equivFunOnFinite_symm]
  have hle : ε l (a l) r ≤ ∑ u ∈ S l, ε l u r :=
    Finset.single_le_sum (f := fun u ↦ ε l u r) (fun _ _ ↦ Nat.zero_le _) (ha l)
  have h0 : ∑ u ∈ S l, ε l u r = 0 := by simpa using hsupp l hlk
  omega

variable [CommRing R]

/-- The Mezei product polynomial
`g(r) = ∏ i : Fin n, ∏ u ∈ S i, (X i - C u) ^ ε i u r`. -/
noncomputable def mezeiPoly (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) (r : Λ) :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ u ∈ S i, (X i - C u) ^ ε i u r

/-- Definitional unfolding of `mezeiPoly`. -/
theorem mezeiPoly_def (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) :
    mezeiPoly S ε = fun r ↦ ∏ i : Fin n, ∏ u ∈ S i, (X i - C u) ^ ε i u r := by
  ext r
  rw [mezeiPoly]

/-- Evaluation of `mezeiPoly` at an index `r : Λ`. -/
theorem mezeiPoly_apply (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) (r : Λ) :
    mezeiPoly S ε r = ∏ i : Fin n, ∏ u ∈ S i, (X i - C u) ^ ε i u r := by
  rw [mezeiPoly]

/-- The Mezei grid Taylor-shift ideal
`Q = {f | supp(f(x + a)) ⊆ ∇(Bₐ) for all a ∈ ∏ i, S i}`. -/
noncomputable def mezeiIdeal (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  taylorGridIdeal S (mezeiBa ε)

/-- Definitional unfolding of `mezeiIdeal`. -/
theorem mezeiIdeal_def (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) :
    mezeiIdeal S ε = taylorGridIdeal S (mezeiBa ε) := by
  rw [mezeiIdeal]

/-- Membership characterization for `mezeiIdeal`. -/
@[simp, grind =]
theorem mem_mezeiIdeal_iff {S : Fin n → Finset R} {ε : Fin n → R → Λ → ℕ}
    {f : MvPolynomial (Fin n) R} :
    f ∈ mezeiIdeal S ε ↔
      ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
        ((taylor a f).support : Set (Fin n →₀ ℕ)) ⊆
          (upperClosure (mezeiBa ε a) : Set (Fin n →₀ ℕ)) := by
  rw [mezeiIdeal_def, mem_taylorGridIdeal_iff]
  simp only [mem_taylorShiftIdeal_iff]

/-- Over a nontrivial commutative ring, each `mezeiPoly S ε r` is dominant-monic. -/
theorem isDomMonic_mezeiPoly [Nontrivial R] (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (r : Λ) : IsDomMonic (mezeiPoly S ε r) := by
  rw [mezeiPoly_apply]
  refine isDomMonic_prod Finset.univ _ fun i _ ↦ ?_
  exact isDomMonic_prod (S i) _ fun u _ ↦ isDomMonic_pow (isDomMonic_X_sub_C i u) (ε i u r)

/-- Over a nontrivial commutative ring, `domLeadingExp (mezeiPoly S ε r) = mezeiTheta S ε r`. -/
theorem domLeadingExp_mezeiPoly [Nontrivial R] (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (r : Λ) : domLeadingExp (mezeiPoly S ε r) = mezeiTheta S ε r := by
  rw [mezeiPoly_apply, domLeadingExp_prod Finset.univ _ fun i _ ↦
    isDomMonic_prod (S i) _ fun u _ ↦ isDomMonic_pow (isDomMonic_X_sub_C i u) (ε i u r)]
  ext j
  rw [Finset.sum_apply', mezeiTheta_apply]
  have hcoord : ∀ i : Fin n,
      domLeadingExp (∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ ε i u r) j =
        if i = j then ∑ u ∈ S i, ε i u r else 0 := fun i ↦ by
    rw [domLeadingExp_prod (S i) _ fun u _ ↦ isDomMonic_pow (isDomMonic_X_sub_C i u) (ε i u r),
      Finset.sum_apply']
    simp_rw [domLeadingExp_pow (isDomMonic_X_sub_C i _), domLeadingExp_X_sub_C,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hcoord]
  simp

/-- Each generator `mezeiPoly S ε r` belongs to `mezeiIdeal S ε`. -/
theorem mezeiPoly_mem_mezeiIdeal (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ) (r : Λ) :
    mezeiPoly S ε r ∈ mezeiIdeal S ε := by
  rw [mem_mezeiIdeal_iff]
  intro a ha
  let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ε i (a i) r
  have hβ : β ∈ mezeiBa ε a := ⟨r, rfl⟩
  have hshift : taylor a (mezeiPoly S ε r) =
      ∏ i : Fin n, ∏ u ∈ S i, (X i + C (a i - u)) ^ ε i u r := by
    rw [mezeiPoly_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [map_pow, map_sub, taylor_X, add_sub_assoc]
  have hdvd : monomial β (1 : R) ∣ taylor a (mezeiPoly S ε r) := by
    rw [monomial_one_eq_prod_X_pow, hshift]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
    have hfactor : (X i + C (a i - a i)) ^ ε i (a i) r ∣
        ∏ u ∈ S i, (X i + C (a i - u)) ^ ε i u r :=
      Finset.dvd_prod_of_mem _ (ha i)
    simpa [β] using hfactor
  obtain ⟨q, hq⟩ := hdvd
  intro γ hγ
  rw [Finset.mem_coe, hq] at hγ
  obtain ⟨δ₁, hδ₁, δ₂, _, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hγ)
  have hδ₁_eq : δ₁ = β := Finset.mem_singleton.mp (support_monomial_subset hδ₁)
  subst hδ₁_eq
  exact ⟨β, hβ, le_self_add⟩

end MezeiDefs

/-! ### Lemma 5.1 and Theorem 5.1: Commutative-ring extension of Mezei's Nullstellensatz -/

section Lemma51AndTheorem51

variable {n : ℕ} {R : Type*} {Λ : Type*}

/-- For any finite subsets `S 0, ..., S (n - 1)` of a type `R`, `ζ₁ ≤ ζ₂` whenever
`ℕⁿ - ∇(D)` is finite. -/
theorem zeta1_mezeiBa_le_zeta2_mezeiD [Finite Λ]
    (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (hDfin : ((upperClosure (mezeiD S ε) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    zeta1 S (mezeiBa ε) ≤ zeta2 (mezeiD S ε) := by
  classical
  let P : Fin n → Finset ℚ := fun i ↦ (Finset.range (S i).card).image Nat.cast
  have hcard : ∀ i : Fin n, (P i).card = (S i).card := fun i ↦ by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  let ω : ∀ i : Fin n, P i ≃ S i := fun i ↦
    ((P i).equivFin.trans (finCongr (hcard i))).trans (S i).equivFin.symm
  let σ : Fin n → ℚ → Λ → ℕ := fun i v r ↦
    if hv : v ∈ P i then ε i (ω i ⟨v, hv⟩).1 r else 0
  have htheta : ∀ r : Λ, mezeiTheta P σ r = mezeiTheta S ε r := fun r ↦ by
    ext i
    simp only [mezeiTheta_apply]
    calc
      ∑ v ∈ P i, σ i v r = ∑ v : P i, σ i v.1 r := (Finset.sum_coe_sort (P i) (σ i · r)).symm
      _ = ∑ v : P i, ε i (ω i v).1 r := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            dsimp only [σ]
            split_ifs with h
            · rfl
            · exact absurd v.2 h
      _ = ∑ u : S i, ε i u.1 r := (ω i).sum_comp (fun u : S i ↦ ε i u.1 r)
      _ = ∑ u ∈ S i, ε i u r := Finset.sum_coe_sort (S i) (ε i · r)
  have hDeq : mezeiD P σ = mezeiD S ε := by
    ext α
    simp only [mem_mezeiD_iff, htheta]
  have hDfinP : ((upperClosure (mezeiD P σ) : Set (Fin n →₀ ℕ))ᶜ).Finite :=
    hDeq.symm ▸ hDfin
  let φ : {d : Fin n → ℚ // ∀ i, d i ∈ P i} ≃ {a : Fin n → R // ∀ i, a i ∈ S i} :=
    { toFun d := ⟨fun i ↦ (ω i ⟨d.1 i, d.2 i⟩).1, fun i ↦ (ω i ⟨d.1 i, d.2 i⟩).2⟩
      invFun a := ⟨fun i ↦ ((ω i).symm ⟨a.1 i, a.2 i⟩).1,
        fun i ↦ ((ω i).symm ⟨a.1 i, a.2 i⟩).2⟩
      left_inv d := Subtype.ext <| funext fun i ↦ by
        simp [Equiv.symm_apply_apply]
      right_inv a := Subtype.ext <| funext fun i ↦ by
        simp [Equiv.apply_symm_apply] }
  have hBaeq : ∀ d : {d : Fin n → ℚ // ∀ i, d i ∈ P i},
      mezeiBa σ d.1 = mezeiBa ε (φ d).1 := fun d ↦ by
    ext α
    simp only [mem_mezeiBa_iff]
    refine exists_congr fun r ↦ ?_
    have hfun : (fun i ↦ σ i (d.1 i) r) = fun i ↦ ε i ((φ d).1 i) r := funext fun i ↦ by
      dsimp only [σ, φ]
      split_ifs with h
      · rfl
      · exact absurd (d.2 i) h
    rw [hfun]
  have hzeta1 : zeta1 P (mezeiBa σ) = zeta1 S (mezeiBa ε) := by
    let eP : {d : Fin n → ℚ // ∀ i, d i ∈ P i} ≃ ↥(Fintype.piFinset P) :=
      { toFun d := ⟨d.1, Fintype.mem_piFinset.mpr d.2⟩
        invFun d := ⟨d.1, Fintype.mem_piFinset.mp d.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    let eS : {a : Fin n → R // ∀ i, a i ∈ S i} ≃ ↥(Fintype.piFinset S) :=
      { toFun a := ⟨a.1, Fintype.mem_piFinset.mpr a.2⟩
        invFun a := ⟨a.1, Fintype.mem_piFinset.mp a.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    let _ : Fintype {d : Fin n → ℚ // ∀ i, d i ∈ P i} :=
      Fintype.ofEquiv ↥(Fintype.piFinset P) eP.symm
    let _ : Fintype {a : Fin n → R // ∀ i, a i ∈ S i} :=
      Fintype.ofEquiv ↥(Fintype.piFinset S) eS.symm
    calc
      zeta1 P (mezeiBa σ)
          = ∑ d : ↥(Fintype.piFinset P),
              ((upperClosure (mezeiBa σ d.1) : Set (Fin n →₀ ℕ))ᶜ).ncard := by
            rw [zeta1_def, ← Finset.sum_coe_sort (Fintype.piFinset P)
              (fun d ↦ ((upperClosure (mezeiBa σ d) : Set (Fin n →₀ ℕ))ᶜ).ncard)]
      _ = ∑ d : {d : Fin n → ℚ // ∀ i, d i ∈ P i},
              ((upperClosure (mezeiBa σ d.1) : Set (Fin n →₀ ℕ))ᶜ).ncard :=
            (eP.sum_comp (fun d : ↥(Fintype.piFinset P) ↦
              ((upperClosure (mezeiBa σ d.1) : Set (Fin n →₀ ℕ))ᶜ).ncard)).symm
      _ = ∑ d : {d : Fin n → ℚ // ∀ i, d i ∈ P i},
              ((upperClosure (mezeiBa ε (φ d).1) : Set (Fin n →₀ ℕ))ᶜ).ncard :=
            Finset.sum_congr rfl fun d _ ↦ by rw [hBaeq d]
      _ = ∑ a : {a : Fin n → R // ∀ i, a i ∈ S i},
              ((upperClosure (mezeiBa ε a.1) : Set (Fin n →₀ ℕ))ᶜ).ncard :=
            φ.sum_comp (fun a : {a : Fin n → R // ∀ i, a i ∈ S i} ↦
              ((upperClosure (mezeiBa ε a.1) : Set (Fin n →₀ ℕ))ᶜ).ncard)
      _ = ∑ a : ↥(Fintype.piFinset S),
              ((upperClosure (mezeiBa ε a.1) : Set (Fin n →₀ ℕ))ᶜ).ncard :=
            eS.sum_comp (fun a : ↥(Fintype.piFinset S) ↦
              ((upperClosure (mezeiBa ε a.1) : Set (Fin n →₀ ℕ))ᶜ).ncard)
      _ = zeta1 S (mezeiBa ε) := by
            rw [zeta1_def, ← Finset.sum_coe_sort (Fintype.piFinset S)
              (fun a ↦ ((upperClosure (mezeiBa ε a) : Set (Fin n →₀ ℕ))ᶜ).ncard)]
  have hDr : (Set.range fun r ↦ domLeadingExp (mezeiPoly P σ r)) = mezeiD P σ := by
    ext α
    simp only [Set.mem_range, mem_mezeiD_iff]
    exact exists_congr fun r ↦ by rw [domLeadingExp_mezeiPoly]
  have hle := zeta1_le_zeta2_of_conditionF
    (fun i ↦ satisfiesConditionF_of_field (P i : Set ℚ))
    (fun d hd ↦ finite_compl_upperClosure_mezeiBa P σ hDfinP hd)
    (isDomMonic_mezeiPoly P σ)
    (Set.range_subset_iff.mpr (mezeiPoly_mem_mezeiIdeal P σ))
    (hDr ▸ hDfinP)
  rwa [hzeta1, hDr, hDeq] at hle

variable [CommRing R]

/-- Over a nontrivial commutative ring, if `ζ₁ = ζ₂` and each `S k` satisfies Condition `(D)` in
`R`, then `(mezeiPoly S ε r | r ∈ Λ)` is a dominant-monic Gröbner basis of `mezeiIdeal S ε`. -/
theorem isDomGrobnerBasis_mezeiPoly_of_conditionD [NeZero n] [Nontrivial R] [Finite Λ]
    (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R))
    (hDfin : ((upperClosure (mezeiD S ε) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (heq : zeta1 S (mezeiBa ε) = zeta2 (mezeiD S ε)) :
    IsDomGrobnerBasis (mezeiPoly S ε) (mezeiIdeal S ε) := by
  have hDr : (Set.range fun r ↦ domLeadingExp (mezeiPoly S ε r)) = mezeiD S ε := by
    ext α
    simp only [Set.mem_range, mem_mezeiD_iff]
    exact exists_congr fun r ↦ by rw [domLeadingExp_mezeiPoly]
  exact (isDomGrobnerBasis_iff_zeta1_eq_zeta2_of_conditionD hSD
    (fun a ha ↦ finite_compl_upperClosure_mezeiBa S ε hDfin ha)
    (isDomMonic_mezeiPoly S ε)
    (Set.range_subset_iff.mpr (mezeiPoly_mem_mezeiIdeal S ε))
    (hDr ▸ hDfin)).mpr (hDr ▸ heq)

/-- Under `ζ₁ = ζ₂` and Condition `(D)`, every `f ∈ mezeiIdeal S ε` admits a support-bounded
linear combination `f = ∑ r, p r * mezeiPoly S ε r`, and every maximal exponent `β ∈ f.support`
satisfies `∑ u ∈ S k, ε k u r ≤ β k` for all `k` and some `r ∈ Λ`. -/
theorem exists_linearCombination_and_maximal_mezei [NeZero n] [Fintype Λ]
    (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R))
    (hDfin : ((upperClosure (mezeiD S ε) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (heq : zeta1 S (mezeiBa ε) = zeta2 (mezeiD S ε))
    {f : MvPolynomial (Fin n) R} (hf : f ∈ mezeiIdeal S ε) :
    (∃ p : Λ → MvPolynomial (Fin n) R, f = ∑ r : Λ, p r * mezeiPoly S ε r ∧
      ∀ r : Λ, ((p r).support : Set (Fin n →₀ ℕ)) +
        ((mezeiPoly S ε r).support : Set (Fin n →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
    (∀ β : Fin n →₀ ℕ, Maximal (· ∈ (f.support : Set (Fin n →₀ ℕ))) β →
      ∃ r : Λ, ∀ k : Fin n, ∑ u ∈ S k, ε k u r ≤ β k) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · refine ⟨⟨fun _ ↦ 0, ?_, fun r x hx ↦ ?_⟩, fun β hβ ↦ ?_⟩
    · simp [Subsingleton.elim f 0]
    · rcases hx with ⟨a, ha, _⟩
      simp at ha
    · have hf0 : f = 0 := Subsingleton.elim f 0
      have hmem := hβ.prop
      simp [hf0] at hmem
  · have hDr : (Set.range fun r ↦ domLeadingExp (mezeiPoly S ε r)) = mezeiD S ε := by
      ext α
      simp only [Set.mem_range, mem_mezeiD_iff]
      exact exists_congr fun r ↦ by rw [domLeadingExp_mezeiPoly]
    obtain ⟨hlin, hmax⟩ := exists_linearCombination_and_maximal_of_zeta1_eq_zeta2_of_conditionD hSD
      (fun a ha ↦ finite_compl_upperClosure_mezeiBa S ε hDfin ha)
      (isDomMonic_mezeiPoly S ε)
      (Set.range_subset_iff.mpr (mezeiPoly_mem_mezeiIdeal S ε))
      (hDr ▸ hDfin) (hDr ▸ heq) hf
    refine ⟨hlin, fun β hβ ↦ ?_⟩
    obtain ⟨r, hr⟩ := hmax β hβ
    refine ⟨r, fun k ↦ ?_⟩
    have hrk := hr k
    rwa [domLeadingExp_mezeiPoly, mezeiTheta_apply] at hrk

/-- Over a nontrivial commutative ring, if `∏ i, S i` is nonempty and `0 ∉ Bₐ` for all
`a ∈ ∏ i, S i`, then `(mezeiPoly S ε r | r ∈ Λ)` is a dominant-monic Gröbner basis of
`mezeiIdeal S ε` if and only if `ζ₁ = ζ₂` and every `S k` satisfies Condition `(D)` in `R`. -/
theorem isDomGrobnerBasis_mezeiPoly_iff [NeZero n] [Nontrivial R] [Finite Λ]
    (S : Fin n → Finset R) (ε : Fin n → R → Λ → ℕ)
    (hSne : ∃ a : Fin n → R, ∀ i, a i ∈ S i)
    (hB0 : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → (0 : Fin n →₀ ℕ) ∉ mezeiBa ε a)
    (hDfin : ((upperClosure (mezeiD S ε) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    IsDomGrobnerBasis (mezeiPoly S ε) (mezeiIdeal S ε) ↔
      zeta1 S (mezeiBa ε) = zeta2 (mezeiD S ε) ∧
        ∀ k : Fin n, SatisfiesConditionD (S k : Set R) := by
  have hDr : (Set.range fun r ↦ domLeadingExp (mezeiPoly S ε r)) = mezeiD S ε := by
    ext α
    simp only [Set.mem_range, mem_mezeiD_iff]
    exact exists_congr fun r ↦ by rw [domLeadingExp_mezeiPoly]
  constructor
  · intro hgb
    have := zeta1_eq_zeta2_and_conditionD_of_isDomGrobnerBasis hSne hB0
      (fun a ha ↦ finite_compl_upperClosure_mezeiBa S ε hDfin ha)
      (hDr ▸ hDfin) (hDr ▸ zeta1_mezeiBa_le_zeta2_mezeiD S ε hDfin) hgb
    rwa [hDr] at this
  · rintro ⟨heq, hSD⟩
    exact isDomGrobnerBasis_mezeiPoly_of_conditionD S ε hSD hDfin heq

end Lemma51AndTheorem51

/-! ### Section 5.2: Power-product ideals (`Notation 5.1` and `Proposition 5.1`) -/

section PowerProductIdeal

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The power-product ideal
`ℐ_t(g_1, ..., g_n) = ⟨{∏ k, g k ^ α k | α : Fin n →₀ ℕ, ∑ i, α i = t}⟩`. -/
noncomputable def powerProductIdeal (g : Fin n → MvPolynomial (Fin n) R) (t : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span {f | ∃ α : Fin n →₀ ℕ, (∑ i, α i) = t ∧ f = ∏ k, g k ^ α k}

/-- Definitional unfolding of `powerProductIdeal`. -/
theorem powerProductIdeal_def (g : Fin n → MvPolynomial (Fin n) R) (t : ℕ) :
    powerProductIdeal g t =
      Ideal.span {f | ∃ α : Fin n →₀ ℕ, (∑ i, α i) = t ∧ f = ∏ k, g k ^ α k} := by
  rw [powerProductIdeal]

/-- Every power product `∏ k, g k ^ α k` with `∑ i, α i = t` belongs to `powerProductIdeal g t`. -/
theorem prod_pow_mem_powerProductIdeal (g : Fin n → MvPolynomial (Fin n) R) {t : ℕ}
    {α : Fin n →₀ ℕ} (hα : (∑ i, α i) = t) :
    (∏ k, g k ^ α k) ∈ powerProductIdeal g t :=
  Ideal.subset_span ⟨α, hα, rfl⟩

/-- `powerProductIdeal g t` is spanned by the indexed family
`α : {α : Fin n →₀ ℕ // (∑ i, α i) = t} ↦ ∏ k, g k ^ (α.1 k)`. -/
theorem powerProductIdeal_eq_span_range (g : Fin n → MvPolynomial (Fin n) R) (t : ℕ) :
    powerProductIdeal g t =
      Ideal.span (Set.range fun α : {α : Fin n →₀ ℕ // (∑ i, α i) = t} ↦
        ∏ k, g k ^ (α.1 k)) := by
  rw [powerProductIdeal_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨α, hα, hf⟩ ↦ ⟨α, hα, hf.symm⟩, fun ⟨α, hα, hf⟩ ↦ ⟨α, hα, hf.symm⟩⟩

/-- If `h k ∣ g k` for all `k`, then `powerProductIdeal g t ≤ powerProductIdeal h t`. -/
theorem powerProductIdeal_mono_of_dvd {g h : Fin n → MvPolynomial (Fin n) R}
    (hdvd : ∀ k, h k ∣ g k) (t : ℕ) :
    powerProductIdeal g t ≤ powerProductIdeal h t := by
  rw [powerProductIdeal_def, Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦ pow_dvd_pow_of_dvd (hdvd k) (α k)
  rw [hq, mul_comm]
  exact Ideal.mul_mem_left _ q (prod_pow_mem_powerProductIdeal h hα)

/-- Finiteness of the weak-composition exponent set `{α : Fin n →₀ ℕ | (∑ i, α i) = t}`. -/
theorem finite_setOf_sum_eq (n t : ℕ) :
    ({α : Fin n →₀ ℕ | (∑ i, α i) = t}).Finite := by
  classical
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range (t + 1)
  refine (box.finite_toSet.image Finsupp.equivFunOnFinite.symm).subset fun α hα ↦ ?_
  rw [Set.mem_ofPred_eq] at hα
  refine ⟨(α : Fin n → ℕ), ?_, Finsupp.equivFunOnFinite_symm_coe α⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : α i ≤ ∑ j, α j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- For `n ≥ 1` and univariate dominant-monic polynomials `g 0, ..., g (n - 1)`, the family
`(∏ k, g k ^ α k | ∑ i, α i = t)` is a dominant-monic Gröbner basis of `powerProductIdeal g t`. -/
theorem isDomGrobnerBasis_powerProductIdeal [NeZero n]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (t : ℕ) :
    IsDomGrobnerBasis (fun α : {α : Fin n →₀ ℕ // (∑ i, α i) = t} ↦ ∏ k, g k ^ (α.1 k))
      (powerProductIdeal g t) := by
  rw [powerProductIdeal_eq_span_range]
  exact isDomGrobnerBasis_prod_pow_of_finite_of_neZero hg hgv (finite_setOf_sum_eq n t)

private lemma not_domLeadingExp_prod_pow_le_iff [NeZero n]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α β : Fin n →₀ ℕ) :
    ¬ domLeadingExp (∏ k, g k ^ α k) ≤ β ↔
      ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1 := by
  constructor
  · intro hnot
    have hex : ∃ s : Fin n, ¬ (domLeadingExp (∏ k, g k ^ α k) s ≤ β s) := by
      by_contra! hle
      exact hnot fun s ↦ hle s
    obtain ⟨s, hs⟩ := hex
    rw [domLeadingExp_prod_pow_apply_of_neZero hg hgv] at hs
    exact ⟨s, by omega⟩
  · rintro ⟨s, hs⟩ hle
    have hles := hle s
    change domLeadingExp (∏ k, g k ^ α k) s ≤ β s at hles
    rw [domLeadingExp_prod_pow_apply_of_neZero hg hgv] at hles
    omega

/-- Normal form modulo `powerProductIdeal g t` for `n ≥ 1`: every `f` has a unique remainder `ψ`
with `f - ψ ∈ powerProductIdeal g t` such that every `β ∈ ψ.support` satisfies
`∃ s, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1` for every `α` with `∑ i, α i = t`. -/
theorem existsUnique_remainder_powerProductIdeal [NeZero n]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (t : ℕ) (f : MvPolynomial (Fin n) R) :
    ∃! ψ : MvPolynomial (Fin n) R, f - ψ ∈ powerProductIdeal g t ∧
      ∀ β ∈ ψ.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
        ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1 := by
  classical
  let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
  have hΛfin : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
  let _ := Fintype.ofFinite Λ
  let G : Λ → MvPolynomial (Fin n) R := fun α ↦ ∏ k, g k ^ (α.1 k)
  have hGdom : ∀ α : Λ, IsDomMonic (G α) := fun α ↦ isDomMonic_prod_pow_of_neZero hg α.1
  have hgb : IsDomGrobnerBasis G (powerProductIdeal g t) :=
    isDomGrobnerBasis_powerProductIdeal hg hgv t
  obtain ⟨p, ψ, hfdecomp, -, hψrem, -⟩ :=
    exists_linearCombination_remainder_of_isDomMonic hGdom f
  have hψdiff : f - ψ ∈ powerProductIdeal g t := by
    have hsub : f - ψ = ∑ α : Λ, p α * G α := by
      rw [hfdecomp]
      ring
    rw [hsub]
    exact (powerProductIdeal g t).sum_mem fun α _ ↦
      (powerProductIdeal g t).mul_mem_left (p α) (prod_pow_mem_powerProductIdeal g α.2)
  refine ⟨ψ, ⟨hψdiff, fun β hβ α hα ↦
    (not_domLeadingExp_prod_pow_le_iff hg hgv α β).mp (hψrem ⟨α, hα⟩ β hβ)⟩, ?_⟩
  intro ψ' ⟨hdiff', hrem'⟩
  have hsub_mem : ψ' - ψ ∈ powerProductIdeal g t := by
    have heq : ψ' - ψ = (f - ψ) - (f - ψ') := by ring
    rw [heq]
    exact (powerProductIdeal g t).sub_mem hψdiff hdiff'
  have hsupp_mem : ψ' - ψ ∈ restrictSupport R
      (upperClosure (Set.range fun α : Λ ↦ domLeadingExp (G α)) : Set (Fin n →₀ ℕ))ᶜ := by
    rw [mem_restrictSupport_iff]
    intro β hβ
    simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, Set.mem_range,
      exists_exists_eq_and, not_exists]
    intro α hle
    rw [sub_eq_add_neg] at hβ
    rcases Finset.mem_union.mp (support_add hβ) with hβ' | hβneg
    · exact (not_domLeadingExp_prod_pow_le_iff hg hgv α.1 β).mpr (hrem' β hβ' α.1 α.2) hle
    · have hβψ : β ∈ ψ.support := by simpa using hβneg
      exact hψrem α β hβψ hle
  have hdisj :=
    (isDomGrobnerBasis_iff_disjoint_restrictSupport hGdom (isDomGrobnerBasis_iff.mp hgb).2.1).mp hgb
  have hinter : ψ' - ψ ∈ (powerProductIdeal g t : Set (MvPolynomial (Fin n) R)) ∩
      (restrictSupport R
        (upperClosure (Set.range fun α : Λ ↦ domLeadingExp (G α)) : Set (Fin n →₀ ℕ))ᶜ :
        Set (MvPolynomial (Fin n) R)) := ⟨hsub_mem, hsupp_mem⟩
  rw [hdisj, Set.mem_singleton_iff, sub_eq_zero] at hinter
  exact hinter

/-- Support lower-closure and `orderDeg` bounds for the unique normal-form remainder modulo
`powerProductIdeal g t`. -/
theorem supp_and_orderDeg_of_remainder_powerProductIdeal [NeZero n]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (t : ℕ)
    {f ψ : MvPolynomial (Fin n) R} (hdiff : f - ψ ∈ powerProductIdeal g t)
    (hrem : ∀ β ∈ ψ.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1) :
    ((ψ.support : Set (Fin n →₀ ℕ)) ⊆
      (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
    orderDeg ψ ≤ orderDeg f := by
  classical
  let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
  have hΛfin : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
  let _ := Fintype.ofFinite Λ
  let G : Λ → MvPolynomial (Fin n) R := fun α ↦ ∏ k, g k ^ (α.1 k)
  obtain ⟨p, ψ₀, hfdecomp, -, hψ₀rem, hψ₀sub⟩ :=
    exists_linearCombination_remainder_of_isDomMonic
      (fun α : Λ ↦ isDomMonic_prod_pow_of_neZero hg α.1) f
  have hψ_eq : ψ = ψ₀ := by
    refine (existsUnique_remainder_powerProductIdeal hg hgv t f).unique ⟨hdiff, hrem⟩ ⟨?_, ?_⟩
    · have hsub : f - ψ₀ = ∑ α : Λ, p α * G α := by rw [hfdecomp]; ring
      rw [hsub]
      exact (powerProductIdeal g t).sum_mem fun α _ ↦
        (powerProductIdeal g t).mul_mem_left (p α) (prod_pow_mem_powerProductIdeal g α.2)
    · intro β hβ α hα
      exact (not_domLeadingExp_prod_pow_le_iff hg hgv α β).mp (hψ₀rem ⟨α, hα⟩ β hβ)
  subst hψ_eq
  exact ⟨hψ₀sub, orderDeg_le_of_support_subset hψ₀sub⟩

end PowerProductIdeal

/-! ### Section 5.2: Multiset and multiplicity Nullstellensatz (`Theorem 5.2`) -/

section Theorem52

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Each univariate multiset factor `∏ u ∈ S k, (X k - C u) ^ ψ k u` is dominant-monic over a
nontrivial ring. -/
theorem isDomMonic_multisetProd [Nontrivial R] (S : Fin n → Finset R) (ψ : Fin n → R → ℕ)
    (k : Fin n) :
    IsDomMonic (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) :=
  isDomMonic_prod (S k) _ fun u _ ↦ isDomMonic_pow (isDomMonic_X_sub_C k u) (ψ k u)

/-- Leading exponent of `∏ u ∈ S k, (X k - C u) ^ ψ k u` is `Finsupp.single k (∑ u ∈ S k, ψ k u)`.
-/
theorem domLeadingExp_multisetProd [Nontrivial R] (S : Fin n → Finset R) (ψ : Fin n → R → ℕ)
    (k : Fin n) :
    domLeadingExp (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) =
      Finsupp.single k (∑ u ∈ S k, ψ k u) := by
  rw [domLeadingExp_prod (S k) _ fun u _ ↦ isDomMonic_pow (isDomMonic_X_sub_C k u) (ψ k u)]
  simp_rw [domLeadingExp_pow (isDomMonic_X_sub_C k _), domLeadingExp_X_sub_C,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  ext j
  simp [Finsupp.single_apply]

/-- Total degree of `∏ u ∈ S k, (X k - C u) ^ ψ k u` equals `∑ u ∈ S k, ψ k u`. -/
theorem totalDegree_multisetProd [Nontrivial R] (S : Fin n → Finset R) (ψ : Fin n → R → ℕ)
    (k : Fin n) :
    (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u).totalDegree = ∑ u ∈ S k, ψ k u := by
  rw [(isDomMonic_multisetProd S ψ k).totalDegree_eq, domLeadingExp_multisetProd]
  exact Finsupp.sum_single_index rfl

/-- Variables of `∏ u ∈ S k, (X k - C u) ^ ψ k u` are contained in `{k}`. -/
theorem vars_multisetProd_subset (S : Fin n → Finset R) (ψ : Fin n → R → ℕ) (k : Fin n) :
    ((∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u).vars : Set (Fin n)) ⊆ {k} := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · intro j hj
    have h0 : (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) = 0 :=
      Subsingleton.elim _ _
    simp [h0] at hj
  · intro j hj
    rw [Finset.mem_coe] at hj
    obtain ⟨u, _, hju⟩ := Finset.mem_biUnion.mp (vars_prod (s := S k)
      (fun u ↦ (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) hj)
    have hju' : j ∈ (X k - C u : MvPolynomial (Fin n) R).vars := vars_pow _ _ hju
    rw [sub_eq_add_neg, ← C_neg] at hju'
    rcases Finset.mem_union.mp (vars_add_subset _ _ hju') with hjX | hjC
    · rw [vars_X, Finset.mem_singleton] at hjX
      exact Set.mem_singleton_iff.mpr hjX
    · simp at hjC

/-- Power products of `g k = ∏ u ∈ S k, (X k - C u) ^ ψ k u` coincide with
`mezeiPoly S (fun i u α ↦ ψ i u * α.1 i) α`. -/
theorem multisetProd_eq_mezeiPoly (S : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ)
    (α : {α : Fin n →₀ ℕ // (∑ i, α i) = t}) :
    (∏ k : Fin n, (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) ^ (α.1 k)) =
      mezeiPoly S (fun i u (β : {β : Fin n →₀ ℕ // (∑ i, β i) = t}) ↦ ψ i u * β.1 i) α := by
  rw [mezeiPoly_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun u _ ↦ (pow_mul _ _ _).symm

private lemma ideal_eq_span_range_of_isDomGrobnerBasis {Λ : Type*} [Finite Λ]
    {g : Λ → MvPolynomial (Fin n) R} {Q : Ideal (MvPolynomial (Fin n) R)}
    (hgb : IsDomGrobnerBasis g Q) :
    Q = Ideal.span (Set.range g) := by
  let _ := Fintype.ofFinite Λ
  have hgb' := isDomGrobnerBasis_iff.mp hgb
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr hgb'.2.1)
  obtain ⟨p, hdecomp, -⟩ :=
    (isDomGrobnerBasis_iff_forall_mem_ideal_support_subset hgb'.1 hgb'.2.1).mp hgb f hf
  rw [hdecomp]
  exact Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ (p r) (Ideal.subset_span ⟨r, rfl⟩)

private lemma multiset_mezei_setup (S : Fin n → Finset R) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k)) (t : ℕ) :
    let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
    let ε : Fin n → R → Λ → ℕ := fun i u α ↦ ψ i u * α.1 i
    ((upperClosure (mezeiD S ε) : Set (Fin n →₀ ℕ))ᶜ).Finite ∧
      (∀ f : MvPolynomial (Fin n) R, f ∈ mezeiIdeal S ε ↔
        ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ∀ β : Fin n →₀ ℕ,
          (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0) ∧
      (NeZero n → zeta1 S (mezeiBa ε) = zeta2 (mezeiD S ε)) := by
  classical
  intro Λ ε
  let M : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ∑ u ∈ S i, ψ i u
  have hDeq : mezeiD S ε = linearAntichain M t := by
    ext β
    simp only [mem_mezeiD_iff, mem_linearAntichain_iff]
    constructor
    · rintro ⟨⟨θ, hθ⟩, rfl⟩
      refine ⟨θ, hθ, Finsupp.ext fun j ↦ ?_⟩
      rw [Finset.sum_apply']
      simp [M, ε, Finsupp.single_apply, Finset.sum_mul]
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨⟨θ, hθ⟩, Finsupp.ext fun j ↦ ?_⟩
      rw [Finset.sum_apply']
      simp [M, ε, Finsupp.single_apply, Finset.sum_mul]
  have hBaeq : ∀ a : Fin n → R,
      mezeiBa ε a = linearAntichain (Finsupp.equivFunOnFinite.symm fun i ↦ ψ i (a i)) t := by
    intro a
    ext β
    simp only [mem_mezeiBa_iff, mem_linearAntichain_iff]
    constructor
    · rintro ⟨⟨θ, hθ⟩, rfl⟩
      refine ⟨θ, hθ, Finsupp.ext fun j ↦ ?_⟩
      rw [Finset.sum_apply']
      simp [ε, Finsupp.single_apply]
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨⟨θ, hθ⟩, Finsupp.ext fun j ↦ ?_⟩
      rw [Finset.sum_apply']
      simp [ε, Finsupp.single_apply]
  refine ⟨hDeq ▸ finite_compl_upperClosure_linearAntichain M t, fun f ↦ ?_, fun _ ↦ ?_⟩
  · rw [mem_mezeiIdeal_iff]
    refine forall₂_congr fun a ha ↦ ?_
    let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ ψ j (a j)
    have hpos : ∀ i, 0 < m i := fun i ↦ (isPosMultiset_iff.mp (hψ i)) (a i) (ha i)
    rw [hBaeq a]
    have hcompl := compl_upperClosure_linearAntichain_eq_int hpos t
    constructor
    · intro hsub β hle
      by_contra hcoeff
      have hβsupp : β ∈ ((taylor a f).support : Set (Fin n →₀ ℕ)) :=
        Finset.mem_coe.mpr (mem_support_iff.mpr hcoeff)
      have hβU : β ∈ (upperClosure (linearAntichain m t) : Set (Fin n →₀ ℕ)) := hsub hβsupp
      have hβc : β ∈ (upperClosure (linearAntichain m t) : Set (Fin n →₀ ℕ))ᶜ := by
        rw [hcompl]
        simpa [m, Nat.cast_sum] using hle
      exact hβc hβU
    · intro hvan β hβ
      by_contra hnotU
      have hβc : β ∈ (upperClosure (linearAntichain m t) : Set (Fin n →₀ ℕ))ᶜ := hnotU
      rw [hcompl] at hβc
      have hle : (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 := by
        simpa [m, Nat.cast_sum] using hβc
      exact (mem_support_iff.mp (Finset.mem_coe.mp hβ)) (hvan β hle)
  · rw [zeta1_def, zeta2_def, hDeq, ncard_compl_upperClosure_linearAntichain M t]
    have hsum_terms :
        ∑ a ∈ Fintype.piFinset S, ((upperClosure (mezeiBa ε a) : Set (Fin n →₀ ℕ))ᶜ).ncard =
          ∑ a ∈ Fintype.piFinset S, (∏ i, ψ i (a i)) * (n + t - 1).choose n := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hBaeq a, ncard_compl_upperClosure_linearAntichain _ t]
      simp
    let e : (∀ i : Fin n, S i) ≃ ↥(Fintype.piFinset S) :=
      { toFun a := ⟨fun i ↦ (a i).1, Fintype.mem_piFinset.mpr fun i ↦ (a i).2⟩
        invFun a i := ⟨a.1 i, Fintype.mem_piFinset.mp a.2 i⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hprod_sum : (∏ i : Fin n, ∑ u ∈ S i, ψ i u) =
        ∑ a ∈ Fintype.piFinset S, ∏ i : Fin n, ψ i (a i) := by
      calc
        (∏ i : Fin n, ∑ u ∈ S i, ψ i u)
            = ∏ i : Fin n, ∑ u : S i, ψ i u.1 :=
              Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort (S i) (ψ i ·)).symm
        _ = ∑ a : ∀ i : Fin n, S i, ∏ i : Fin n, ψ i (a i).1 :=
              Fintype.prod_sum fun i (u : S i) ↦ ψ i u.1
        _ = ∑ a : ↥(Fintype.piFinset S), ∏ i : Fin n, ψ i (a.1 i) :=
              e.sum_comp (fun a : ↥(Fintype.piFinset S) ↦ ∏ i : Fin n, ψ i (a.1 i))
        _ = ∑ a ∈ Fintype.piFinset S, ∏ i : Fin n, ψ i (a i) :=
              Finset.sum_coe_sort (Fintype.piFinset S) (fun a ↦ ∏ i : Fin n, ψ i (a i))
    rw [hsum_terms, ← Finset.sum_mul, ← hprod_sum]
    simp [M]

/-- For `n ≥ 1`, if each `S k` satisfies Condition `(D)` in `R` and `(S k, ψ k)` is a positive
multiset, then `f ∈ ℐ_t(g_1, ..., g_n)` if and only if `(taylor a f).coeff β = 0` for all
`a ∈ ∏ i, S i` and `β` with `∑ i, ⌊β i / ψ i (a i)⌋ ≤ t - 1`. -/
theorem mem_powerProductIdeal_multiset_iff [NeZero n]
    (S : Fin n → Finset R) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ) (f : MvPolynomial (Fin n) R) :
    f ∈ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) t ↔
      ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ∀ β : Fin n →₀ ℕ,
        (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0 := by
  classical
  let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
  let ε : Fin n → R → Λ → ℕ := fun i u α ↦ ψ i u * α.1 i
  obtain ⟨hDfin, hmem_iff, hzeta⟩ := multiset_mezei_setup S ψ hψ t
  have hideal : powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) t = mezeiIdeal S ε := by
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact Subsingleton.elim _ _
    · have hΛfin : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
      have hgb : IsDomGrobnerBasis (mezeiPoly S ε) (mezeiIdeal S ε) :=
        isDomGrobnerBasis_mezeiPoly_of_conditionD S ε hSD hDfin (hzeta inferInstance)
      rw [ideal_eq_span_range_of_isDomGrobnerBasis hgb, powerProductIdeal_eq_span_range]
      congr 1
      ext p
      simp only [Set.mem_range]
      refine exists_congr fun α ↦ ?_
      rw [multisetProd_eq_mezeiPoly S ψ t α]
  rw [hideal, hmem_iff]

/-- For `n ≥ 1`, under Condition `(D)` and positive multisets `(S k, ψ k)`, any `f` satisfying the
Taylor vanishing condition admits a support-bounded and `orderDeg`-bounded representation
`f = ∑ᶠ α, p α * ∏ k, g k ^ α k`, and every maximal exponent `β ∈ f.support` satisfies
`(∑ u ∈ S k, ψ k u) * γ k ≤ β k` for all `k` and some `γ` with `∑ i, γ i = t`. -/
theorem exists_linearCombination_and_maximal_multiset [NeZero n]
    (S : Fin n → Finset R) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ) {f : MvPolynomial (Fin n) R}
    (hf : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0) :
    let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
    ∃ p : {α : Fin n →₀ ℕ // (∑ i, α i) = t} → MvPolynomial (Fin n) R,
      f = (∑ᶠ α, p α * (∏ k, g k ^ (α.1 k))) ∧
      (∀ α, ((p α).support : Set (Fin n →₀ ℕ)) +
        ((∏ k, g k ^ (α.1 k)).support : Set (Fin n →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
      (∀ α, orderDeg (p α) + orderDeg (∏ k, g k ^ (α.1 k)) ≤ orderDeg f) ∧
      ∀ β : Fin n →₀ ℕ, Maximal (· ∈ (f.support : Set (Fin n →₀ ℕ))) β →
        ∃ γ : Fin n →₀ ℕ, (∑ i, γ i) = t ∧ ∀ k : Fin n, (∑ u ∈ S k, ψ k u) * γ k ≤ β k := by
  classical
  intro g
  let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
  have : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
  let _ := Fintype.ofFinite Λ
  let ε : Fin n → R → Λ → ℕ := fun i u α ↦ ψ i u * α.1 i
  obtain ⟨hDfin, hmem_iff, hzeta⟩ := multiset_mezei_setup S ψ hψ t
  have hfQ : f ∈ mezeiIdeal S ε := (hmem_iff f).mpr hf
  obtain ⟨⟨p, hdecomp, hsupp⟩, hmax⟩ :=
    exists_linearCombination_and_maximal_mezei S ε hSD hDfin (hzeta inferInstance) hfQ
  have hprod_eq : ∀ α : Λ, (∏ k, g k ^ (α.1 k)) = mezeiPoly S ε α :=
    multisetProd_eq_mezeiPoly S ψ t
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    simpa only [hprod_eq] using hdecomp
  · intro α
    simpa only [hprod_eq] using hsupp α
  · intro α
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · simp [Subsingleton.elim (p α) 0]
    · have hdom : IsDomMonic (∏ k, g k ^ (α.1 k)) :=
        isDomMonic_prod_pow_of_neZero (isDomMonic_multisetProd S ψ) α.1
      refine orderDeg_add_le_of_support_add_subset hdom.ne_zero ?_
      simpa only [hprod_eq] using hsupp α
  · intro β hβ
    obtain ⟨γ, hγ⟩ := hmax β hβ
    refine ⟨γ.1, γ.2, fun k ↦ ?_⟩
    have hγk := hγ k
    simpa only [ε, ← Finset.sum_mul] using hγk

/-- Converse necessity of Condition `(D)` for `n ≥ 1`: if `∏ i, S i` is nonempty, `0 < t`,
`(S k, ψ k)` is a positive multiset for each `k`, and every `f` satisfying the Taylor vanishing
condition lies in `ℐ_t(g_1, ..., g_n)`, then every `S k` satisfies Condition `(D)` in `R`. -/
theorem conditionD_of_taylor_vanishing_imp_mem_powerProductIdeal [NeZero n]
    (S : Fin n → Finset R) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSne : ∃ a : Fin n → R, ∀ i, a i ∈ S i) {t : ℕ} (ht : 0 < t)
    (hvan : ∀ f : MvPolynomial (Fin n) R,
      (∀ a : Fin n → R, (∀ i, a i ∈ S i) → ∀ β : Fin n →₀ ℕ,
        (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0) →
      f ∈ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) t) :
    ∀ k : Fin n, SatisfiesConditionD (S k : Set R) := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · intro k
    rw [satisfiesConditionD_iff]
    intro a b _ _ hab
    exact absurd (Subsingleton.elim a b) hab
  · let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
    have hΛfin : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
    let ε : Fin n → R → Λ → ℕ := fun i u α ↦ ψ i u * α.1 i
    obtain ⟨hDfin, hmem_iff, _⟩ := multiset_mezei_setup S ψ hψ t
    have hB0 : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → (0 : Fin n →₀ ℕ) ∉ mezeiBa ε a := by
      rintro a ha ⟨α, hα0⟩
      have hαsum := α.2
      have hzero : ∀ i : Fin n, α.1 i = 0 := fun i ↦ by
        have hi := DFunLike.congr_fun hα0 i
        simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply, ε] at hi
        have hpos : 0 < ψ i (a i) := (isPosMultiset_iff.mp (hψ i)) (a i) (ha i)
        rcases Nat.mul_eq_zero.mp hi with h1 | h2
        · omega
        · exact h2
      simp [hzero] at hαsum
      omega
    have hideal :
        powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u) t = mezeiIdeal S ε := by
      refine le_antisymm ?_ (fun f hf ↦ hvan f ((hmem_iff f).mp hf))
      rw [powerProductIdeal_eq_span_range, Ideal.span_le]
      rintro _ ⟨α, rfl⟩
      dsimp only
      rw [multisetProd_eq_mezeiPoly S ψ t α]
      exact mezeiPoly_mem_mezeiIdeal S ε α
    have hgb_prod := isDomGrobnerBasis_powerProductIdeal
      (isDomMonic_multisetProd S ψ) (vars_multisetProd_subset S ψ) t
    have hgb_mezei : IsDomGrobnerBasis (mezeiPoly S ε) (mezeiIdeal S ε) := by
      have hfun : (fun α : Λ ↦ ∏ k : Fin n,
          (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) ^ (α.1 k)) =
            mezeiPoly S ε :=
        funext (multisetProd_eq_mezeiPoly S ψ t)
      rwa [hfun, hideal] at hgb_prod
    exact ((isDomGrobnerBasis_mezeiPoly_iff S ε hSne hB0 hDfin).mp hgb_mezei).2

end Theorem52

end Papers.arxiv_2304_07701
