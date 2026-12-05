module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song JuAe, "Congruences on tropical
   rational function semifields and tropical curves", arXiv:2305.04204,
   https://arxiv.org/abs/2305.04204. Original paper copyright (c) 2023 Song JuAe, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.RationalFunction.Basic
public import PaperLib.Algebra.Tropical.RationalFunction.CongruenceVariety

/-!
# Preliminaries and Canonical Carriers (`arXiv:2305.04204`, Section 2)

Canonical carrier abbreviations and basic algebraic definitions for Song JuAe's paper
*Congruences on tropical rational function semifields and tropical curves* (`arXiv:2305.04204`),
built directly on `Mathlib` and `PaperLib.Algebra.Tropical.RationalFunction`.

## Main declarations

* `Papers.arxiv_2305_04204.Trop`: the tropical semifield `MaxTropical (WithBot ℝ)`.
* `Papers.arxiv_2305_04204.TropPoly`: the tropical polynomial semiring in `n` variables.
* `Papers.arxiv_2305_04204.TropPolyFunc`: the tropical polynomial function semiring in `n`
  variables.
* `Papers.arxiv_2305_04204.TropRatFunc`: the tropical rational function semifield in `n`
  variables.
* `Papers.arxiv_2305_04204.IsSemifieldOverTrop`: predicate for a semifield over `Trop`
  (Section 2.1, `main.tex:85`).
* `Papers.arxiv_2305_04204.IsProperCon`: predicate for a proper ring congruence `E ≠ ⊤`
  (Section 2.2, `main.tex:152`).
* `Papers.arxiv_2305_04204.polyVanishingCon`, `Papers.arxiv_2305_04204.congruenceVariety`,
  `Papers.arxiv_2305_04204.vanishingCon`, `Papers.arxiv_2305_04204.twistedProd`,
  `Papers.arxiv_2305_04204.twistedCon`: canonical evaluation/vanishing congruences, congruence
  varieties, and twisted products.
* `Papers.arxiv_2305_04204.example_2_1_noncancellative`: Example 2.1 (`main.tex:112-128`).
* `Papers.arxiv_2305_04204.ker_mk_eq`: Section 2.2 kernel of the quotient map (`main.tex:158`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04204

/-! ### Section 2.1: Tropical semifield, polynomials, and rational functions -/

/-- The tropical semifield `T = R ∪ {-∞}` with operations `max` and `+` (`main.tex:93-102`). -/
abbrev Trop : Type := MaxTropical (WithBot ℝ)

/-- The tropical polynomial semiring `T[X₁, ..., Xₙ]` in `n` variables (`main.tex:108-109`). -/
abbrev TropPoly (n : ℕ) : Type := MvPolynomial (Fin n) (MaxTropical (WithBot ℝ))

/-- The tropical polynomial function semiring `T[X₁, ..., Xₙ] / E(Tⁿ)₀` (`main.tex:249-253`). -/
abbrev TropPolyFunc (n : ℕ) : Type := Tropical.PolyFunc (Fin n)

/-- The tropical rational function semifield, i.e. the fraction semifield of `TropPolyFunc n`
(`main.tex:254-256`). -/
abbrev TropRatFunc (n : ℕ) : Type := Tropical.RatFunc (Fin n)

/-- A commutative `Trop`-algebra `S` is a *semifield over `Trop`* if `S` is a semifield and the
structure map `algebraMap Trop S : Trop →+* S` is injective (Section 2.1, `main.tex:85`). -/
def IsSemifieldOverTrop (S : Type*) [CommSemiring S] [Algebra Trop S] : Prop :=
  Tropical.RatFunc.IsSemifieldRing S ∧ Function.Injective (algebraMap Trop S)

/-- Definitional unfolding of `IsSemifieldOverTrop`. -/
theorem isSemifieldOverTrop_def (S : Type*) [CommSemiring S] [Algebra Trop S] :
    IsSemifieldOverTrop S =
      (Tropical.RatFunc.IsSemifieldRing S ∧ Function.Injective (algebraMap Trop S)) := by
  rfl

/-- Equivalence characterization of `IsSemifieldOverTrop`. -/
@[simp]
theorem isSemifieldOverTrop_iff (S : Type*) [CommSemiring S] [Algebra Trop S] :
    IsSemifieldOverTrop S ↔
      Tropical.RatFunc.IsSemifieldRing S ∧ Function.Injective (algebraMap Trop S) := by
  rfl

/-- `TropRatFunc n` is a semifield over `Trop`. -/
theorem isSemifieldOverTrop_tropRatFunc (n : ℕ) : IsSemifieldOverTrop (TropRatFunc n) := by
  refine ⟨Tropical.RatFunc.isSemifieldRing_iff _ |>.mpr
    ⟨inferInstance, fun f hf ↦ IsUnit.mk0 f hf⟩, fun a b hab ↦ ?_⟩
  have h := congrArg (Tropical.RatFunc.evalReal (fun _ : Fin n ↦ (0 : ℝ))) hab
  simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h

/-! ### Example 2.1: Non-cancellativity of formal tropical polynomials -/

/-- **Example 2.1** (`main.tex:112-128`): in `TropPoly 1`, setting `X := X₁`, both
`q₁ = X² + trop(-2) * X + 1` and `q₂ = X² + trop(-1) * X + 1` satisfy
`(X + 1) * qᵢ = X³ + X² + X + 1`, while `q₁ ≠ q₂`. Hence `TropPoly 1` is not multiplicatively
cancellative (`¬ IsCancelMulZero (TropPoly 1)`). -/
theorem example_2_1_noncancellative :
    let X : TropPoly 1 := MvPolynomial.X 0
    let q₁ : TropPoly 1 :=
      X ^ 2 + MvPolynomial.C (MaxTropical.trop ((-2 : ℝ) : WithBot ℝ)) * X + 1
    let q₂ : TropPoly 1 :=
      X ^ 2 + MvPolynomial.C (MaxTropical.trop ((-1 : ℝ) : WithBot ℝ)) * X + 1
    (X + 1) * q₁ = X ^ 3 + X ^ 2 + X + 1 ∧
      (X + 1) * q₂ = X ^ 3 + X ^ 2 + X + 1 ∧
      q₁ ≠ q₂ ∧
      ¬ IsCancelMulZero (TropPoly 1) := by
  dsimp only
  set X : TropPoly 1 := MvPolynomial.X 0
  set c₂ : Trop := MaxTropical.trop ((-2 : ℝ) : WithBot ℝ)
  set c₁ : Trop := MaxTropical.trop ((-1 : ℝ) : WithBot ℝ)
  set q₁ : TropPoly 1 := X ^ 2 + MvPolynomial.C c₂ * X + 1
  set q₂ : TropPoly 1 := X ^ 2 + MvPolynomial.C c₁ * X + 1
  have h1c : ∀ r : ℝ, r ≤ 0 → (1 : Trop) + MaxTropical.trop (r : WithBot ℝ) = 1 := fun r hr ↦
    MaxTropical.untrop_injective <| by
      change max ((0 : ℝ) : WithBot ℝ) (r : WithBot ℝ) = ((0 : ℝ) : WithBot ℝ)
      rw [← WithBot.coe_max]
      exact congrArg WithBot.some (max_eq_left hr)
  have hmul : ∀ c : Trop, (1 : Trop) + c = 1 →
      (X + 1) * (X ^ 2 + MvPolynomial.C c * X + 1) = X ^ 3 + X ^ 2 + X + 1 := fun c hc ↦ by
    have hexp :
        (X + 1) * (X ^ 2 + MvPolynomial.C c * X + 1) =
          X ^ 3 + MvPolynomial.C (1 + c) * X ^ 2 + MvPolynomial.C (1 + c) * X + 1 := by
      rw [map_add, map_one]
      ring
    rw [hexp, hc, map_one, one_mul, one_mul]
  have hprod₁ : (X + 1) * q₁ = X ^ 3 + X ^ 2 + X + 1 :=
    hmul c₂ (h1c (-2) (by norm_num))
  have hprod₂ : (X + 1) * q₂ = X ^ 3 + X ^ 2 + X + 1 :=
    hmul c₁ (h1c (-1) (by norm_num))
  have hneq : q₁ ≠ q₂ := by
    intro heq
    have hcoeff := congrArg (fun f : TropPoly 1 ↦ f.coeff (Finsupp.single (0 : Fin 1) 1)) heq
    have hx2 : (X ^ 2).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
      rw [show X ^ 2 = MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (1 : Trop) from
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ by simpa using congrArg (fun m : Fin 1 →₀ ℕ ↦ m 0) h]
    have h1 : (1 : TropPoly 1).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
      rw [MvPolynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ by simpa using congrArg (fun m : Fin 1 →₀ ℕ ↦ m 0) h]
    have hqcoeff : ∀ c : Trop,
        (X ^ 2 + MvPolynomial.C c * X + 1).coeff (Finsupp.single (0 : Fin 1) 1) = c := fun c ↦ by
      simp [X, hx2, h1, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [hqcoeff c₂, hqcoeff c₁] at hcoeff
    have hreal : (-2 : ℝ) = (-1 : ℝ) :=
      WithBot.coe_injective (MaxTropical.trop_injective hcoeff)
    norm_num at hreal
  have hX1_ne : X + 1 ≠ 0 := fun h0 ↦ by
    simpa [X] using congrArg (fun f : TropPoly 1 ↦ f.coeff 0) h0
  have hnotcancel : ¬ IsCancelMulZero (TropPoly 1) := fun _ ↦
    hneq (mul_left_cancel₀ hX1_ne (hprod₁.trans hprod₂.symm))
  exact ⟨hprod₁, hprod₂, hneq, hnotcancel⟩

/-! ### Section 2.2: Congruences and the quotient kernel -/

/-- A congruence `E` on a commutative semiring `S` is *proper* if it is not the improper
congruence `⊤ = S × S` (Section 2.2, `main.tex:152`). -/
def IsProperCon {S : Type*} [CommSemiring S] (E : RingCon S) : Prop :=
  E ≠ ⊤

/-- Definitional unfolding of `IsProperCon`. -/
theorem isProperCon_def {S : Type*} [CommSemiring S] (E : RingCon S) :
    IsProperCon E = (E ≠ ⊤) := by
  rfl

/-- Equivalence characterization of `IsProperCon`. -/
@[simp]
theorem isProperCon_iff {S : Type*} [CommSemiring S] (E : RingCon S) :
    IsProperCon E ↔ E ≠ ⊤ := by
  rfl

/-- A congruence `E` on `S` is proper if and only if the quotient `E.Quotient` is nontrivial. -/
theorem isProperCon_iff_nontrivial_quotient {S : Type*} [CommSemiring S] (E : RingCon S) :
    IsProperCon E ↔ Nontrivial E.Quotient := by
  rw [isProperCon_iff, nontrivial_iff]
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext x y
    exact ⟨fun _ ↦ trivial, fun _ ↦ E.eq.mp (h x y)⟩
  · rintro ⟨a, b, hab⟩ htop
    induction a using Quotient.inductionOn' with
    | h x =>
      induction b using Quotient.inductionOn' with
      | h y =>
        apply hab
        exact Quotient.sound' (htop.symm ▸ trivial)

/-- Fundamental homomorphism theorem note (Section 2.2, `main.tex:158`): for the canonical quotient
homomorphism `E.mk' : S →+* E.Quotient`, its kernel congruence equals `E`. -/
theorem ker_mk_eq {S : Type*} [CommSemiring S] (E : RingCon S) : RingCon.ker E.mk' = E := by
  ext x y
  exact E.eq

/-! ### Section 3 congruence, variety, and twisted-product abbreviations -/

/-- The polynomial evaluation congruence `E(V)₀` on `TropPoly n` associated to `V ⊆ Tropⁿ`
(`main.tex:234-238`). -/
abbrev polyVanishingCon {n : ℕ} (V : Set (Fin n → Trop)) : RingCon (TropPoly n) :=
  Tropical.polyEvalCon (Fin n) V

/-- The congruence variety `V(E) ⊆ ℝⁿ` associated to a congruence `E` on `TropRatFunc n`
(Definition 3.5, `main.tex:307-315`). -/
abbrev congruenceVariety {n : ℕ} (E : RingCon (TropRatFunc n)) : Set (Fin n → ℝ) :=
  Tropical.RatFunc.congruenceVariety E

/-- The vanishing congruence `E(V)` on `TropRatFunc n` associated to `V ⊆ ℝⁿ`. -/
abbrev vanishingCon {n : ℕ} (V : Set (Fin n → ℝ)) : RingCon (TropRatFunc n) :=
  Tropical.RatFunc.vanishingCon V

/-- The twisted product `(f₁, f₂) ⋊ (g₁, g₂) = (f₁ * g₁ + f₂ * g₂, f₁ * g₂ + f₂ * g₁)` on pairs
of tropical rational functions (`main.tex:343`). -/
noncomputable abbrev twistedProd {n : ℕ} (p q : TropRatFunc n × TropRatFunc n) :
    TropRatFunc n × TropRatFunc n :=
  Tropical.RatFunc.twistedProd p q

/-- The twisted product congruence `E ⋊ F` on `TropRatFunc n` generated by all twisted products
of pairs in `E` and `F` (`main.tex:344`). -/
noncomputable abbrev twistedCon {n : ℕ} (E F : RingCon (TropRatFunc n)) :
    RingCon (TropRatFunc n) :=
  Tropical.RatFunc.twistedCon E F

end Papers.arxiv_2305_04204

end
