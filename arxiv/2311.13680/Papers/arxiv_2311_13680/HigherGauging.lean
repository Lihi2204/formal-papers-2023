module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.AbelianMTC
public import TauCeti.Algebra.Module.CharacterModule

/-!
# Higher-Gauging Data, Cochains, and Discrete Torsion on Abelian MTCs

Formalization of higher-gauging data $(Q, [\sigma])$, the 3-coboundary non-anomaly condition
$F = d\tau$, discrete torsion $[\sigma] \in H^2(Q, U(1))$, and the basis-independent phase
$\Xi(g, h)$ from Section 2.2.1 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 474–511) of
`arXiv:2311.13680v1`, proved from standard Lean axioms.

## Main declarations

- `IsThreeCoboundaryOn`, `IsTwoCocycleOn`, `xiFromCochains`: explicit cochain anomaly condition,
  discrete torsion cocycle predicate, and complex phase $\Xi(g, h)$.
- `HigherGauging`: basis-independent higher-gauging pair $(Q, \xi)$ with `diag_eq`.
- `HigherGauging.ofCochains`, `HigherGauging.xiComplex`: lift from cochains $(\tau, \sigma)$
  to `HigherGauging` and its complex phase.
- `exists_higherGauging_of_order_nsmul_quadratic`: existence of `HigherGauging` on $Q$
  whenever $\mathrm{ord}(h) q(h) = 0$ for all $h \in Q$.
-/

public section

open TauCeti

universe u

namespace Papers.arxiv_2311_13680

section

variable {A : FiniteQuadraticModule.{u}}

/-! ### 1. Cochains, Discrete Torsion, and the Phase $\Xi$ -/

/-- Non-anomaly 3-coboundary condition $F(h_1, h_2, h_3) = d\tau(h_1, h_2, h_3)$ on $Q \le A$. -/
def IsThreeCoboundaryOn (B : CyclicBasis A) (Q : AddSubgroup A) (τ : Q → Q → ℂˣ) : Prop :=
  ∀ h₁ h₂ h₃ : Q, fSymbol B h₁.1 h₂.1 h₃.1 =
    (((τ h₂ h₃ * τ h₁ (h₂ + h₃)) / (τ (h₁ + h₂) h₃ * τ h₁ h₂) : ℂˣ) : ℂ)

theorem isThreeCoboundaryOn_def (B : CyclicBasis A) (Q : AddSubgroup A) (τ : Q → Q → ℂˣ) :
    IsThreeCoboundaryOn B Q τ = ∀ h₁ h₂ h₃ : Q, fSymbol B h₁.1 h₂.1 h₃.1 =
      (((τ h₂ h₃ * τ h₁ (h₂ + h₃)) / (τ (h₁ + h₂) h₃ * τ h₁ h₂) : ℂˣ) : ℂ) := by rfl

@[simp]
theorem isThreeCoboundaryOn_iff (B : CyclicBasis A) (Q : AddSubgroup A)
    (τ : Q → Q → ℂˣ) : IsThreeCoboundaryOn B Q τ ↔ ∀ h₁ h₂ h₃ : Q, fSymbol B h₁.1 h₂.1 h₃.1 =
      (((τ h₂ h₃ * τ h₁ (h₂ + h₃)) / (τ (h₁ + h₂) h₃ * τ h₁ h₂) : ℂˣ) : ℂ) := by rfl

/-- Multiplicative 2-cocycle condition $d\sigma = 1$ on $Q \le A$ for discrete torsion. -/
def IsTwoCocycleOn (Q : AddSubgroup A) (σ : Q → Q → ℂˣ) : Prop :=
  ∀ g₁ g₂ g₃ : Q, σ g₂ g₃ * σ g₁ (g₂ + g₃) = σ (g₁ + g₂) g₃ * σ g₁ g₂

theorem isTwoCocycleOn_def (Q : AddSubgroup A) (σ : Q → Q → ℂˣ) :
    IsTwoCocycleOn Q σ = ∀ g₁ g₂ g₃ : Q,
      σ g₂ g₃ * σ g₁ (g₂ + g₃) = σ (g₁ + g₂) g₃ * σ g₁ g₂ := by rfl

@[simp]
theorem isTwoCocycleOn_iff (Q : AddSubgroup A) (σ : Q → Q → ℂˣ) :
    IsTwoCocycleOn Q σ ↔ ∀ g₁ g₂ g₃ : Q,
      σ g₂ g₃ * σ g₁ (g₂ + g₃) = σ (g₁ + g₂) g₃ * σ g₁ g₂ := by rfl

/-- Phase $\Xi(g, h) = R(h, g) \frac{\tau(h, g)\sigma(h, g)}{\tau(g, h)\sigma(g, h)}$. -/
noncomputable def xiFromCochains (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ)
    (g h : Q) : ℂ := rSymbol B h.1 g.1 * (((τ h g * σ h g) / (τ g h * σ g h) : ℂˣ) : ℂ)

theorem xiFromCochains_def (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ) :
    xiFromCochains B τ σ = fun g h ↦
      rSymbol B h.1 g.1 * (((τ h g * σ h g) / (τ g h * σ g h) : ℂˣ) : ℂ) := by rfl

theorem xiFromCochains_apply (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ)
    (g h : Q) : xiFromCochains B τ σ g h =
      rSymbol B h.1 g.1 * (((τ h g * σ h g) / (τ g h * σ g h) : ℂˣ) : ℂ) := by rfl

private theorem altRatio_add_right {G : Type*} [AddCommGroup G] (α : G → G → ℂˣ) (h g₁ g₂ : G) :
    (α h (g₁ + g₂) / α (g₁ + g₂) h) = (α h g₁ / α g₁ h) * (α h g₂ / α g₂ h) *
      (((α g₁ g₂ * α h (g₁ + g₂)) / (α (h + g₁) g₂ * α h g₁)) *
        ((α g₂ h * α g₁ (g₂ + h)) / (α (g₁ + g₂) h * α g₁ g₂)) /
        ((α h g₂ * α g₁ (h + g₂)) / (α (g₁ + h) g₂ * α g₁ h))) := by
  rw [add_comm h g₁, add_comm g₂ h]; ext; push_cast
  have u1 : (α g₁ h : ℂ) ≠ 0 := Units.ne_zero _; have u2 : (α g₂ h : ℂ) ≠ 0 := Units.ne_zero _
  have u3 : (α (g₁ + g₂) h : ℂ) ≠ 0 := Units.ne_zero _
  have u4 : (α (g₁ + h) g₂ : ℂ) ≠ 0 := Units.ne_zero _
  have u5 : (α h g₁ : ℂ) ≠ 0 := Units.ne_zero _; have u6 : (α g₁ g₂ : ℂ) ≠ 0 := Units.ne_zero _
  have u7 : (α h g₂ : ℂ) ≠ 0 := Units.ne_zero _
  have u8 : (α g₁ (h + g₂) : ℂ) ≠ 0 := Units.ne_zero _; field_simp

@[simp]
theorem xiFromCochains_self (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ)
    (g : Q) : xiFromCochains B τ σ g g = topSpin A g.1 := by
  rw [xiFromCochains_apply, div_self', Units.val_one, mul_one, rSymbol_self]

theorem xiFromCochains_mul_swap (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ)
    (g h : Q) : xiFromCochains B τ σ g h * xiFromCochains B τ σ h g = sMatrix A g.1 h.1 := by
  rw [xiFromCochains_apply, xiFromCochains_apply]
  have hu : (((τ h g * σ h g) / (τ g h * σ g h) : ℂˣ) : ℂ) *
      (((τ g h * σ g h) / (τ h g * σ h g) : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, div_mul_div_cancel', div_self', Units.val_one]
  calc rSymbol B h.1 g.1 * ↑((τ h g * σ h g) / (τ g h * σ g h)) *
        (rSymbol B g.1 h.1 * ↑((τ g h * σ g h) / (τ h g * σ h g)))
      = (rSymbol B h.1 g.1 * rSymbol B g.1 h.1) *
          (↑((τ h g * σ h g) / (τ g h * σ g h)) * ↑((τ g h * σ g h) / (τ h g * σ h g))) := by ring
    _ = sMatrix A g.1 h.1 := by rw [rSymbol_mul_swap, hu, mul_one, sMatrix_comm]

theorem xiFromCochains_ne_zero (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ)
    (g h : Q) : xiFromCochains B τ σ g h ≠ 0 := by
  rw [xiFromCochains_apply]; exact mul_ne_zero (rSymbol_ne_zero B h.1 g.1) (Units.ne_zero _)

theorem xiFromCochains_add_left (B : CyclicBasis A) {Q : AddSubgroup A} {τ σ : Q → Q → ℂˣ}
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (g₁ g₂ h : Q) :
    xiFromCochains B τ σ (g₁ + g₂) h =
      xiFromCochains B τ σ g₁ h * xiFromCochains B τ σ g₂ h := by
  rw [xiFromCochains_apply, xiFromCochains_apply, xiFromCochains_apply]
  have hr := rSymbol_add_right B h.1 g₁.1 g₂.1
  have hd : ∀ x y : ℂˣ, ((x / y : ℂˣ) : ℂ) = (x : ℂ) / (y : ℂ) := fun x y ↦ by
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
  have hτ_alt : (((τ h (g₁ + g₂) / τ (g₁ + g₂) h : ℂˣ) : ℂ)) =
      (((τ h g₁ / τ g₁ h : ℂˣ) : ℂ)) * (((τ h g₂ / τ g₂ h : ℂˣ) : ℂ)) *
        fSymbol B h.1 g₁.1 g₂.1 := by
    have ha := congrArg (Units.val : ℂˣ → ℂ) (altRatio_add_right τ h g₁ g₂)
    rwa [Units.val_mul, Units.val_mul, hd (_ * _) _, Units.val_mul, ← hτ h g₁ g₂, ← hτ g₁ g₂ h,
      ← hτ g₁ h g₂, fSymbol_comm B g₁.1 g₂.1 h.1,
      mul_div_cancel_right₀ _ (fSymbol_ne_zero B g₁.1 h.1 g₂.1)] at ha
  have hσ_alt : (((σ h (g₁ + g₂) / σ (g₁ + g₂) h : ℂˣ) : ℂ)) =
      (((σ h g₁ / σ g₁ h : ℂˣ) : ℂ)) * (((σ h g₂ / σ g₂ h : ℂˣ) : ℂ)) := by
    have ha := altRatio_add_right σ h g₁ g₂
    rw [hσ h g₁ g₂, hσ g₁ g₂ h, hσ g₁ h g₂, div_self', div_self', div_self', mul_one, div_one,
      mul_one] at ha; exact_mod_cast ha
  have hsp : ∀ a b : Q, (((τ a b * σ a b) / (τ b a * σ b a) : ℂˣ) : ℂ) =
      (((τ a b / τ b a : ℂˣ) : ℂ)) * (((σ a b / σ b a : ℂˣ) : ℂ)) := fun a b ↦ by
    rw [← Units.val_mul, mul_div_mul_comm]
  rw [AddSubgroup.coe_add] at *; rw [hr, hsp h (g₁ + g₂), hsp h g₁, hsp h g₂, hτ_alt, hσ_alt]
  have hsq : fSymbol B h.1 g₁.1 g₂.1 ^ 2 = 1 := fSymbol_sq_eq_one B h.1 g₁.1 g₂.1
  calc rSymbol B h.1 g₁.1 * rSymbol B h.1 g₂.1 * fSymbol B h.1 g₁.1 g₂.1 *
        (↑(τ h g₁ / τ g₁ h) * ↑(τ h g₂ / τ g₂ h) * fSymbol B h.1 g₁.1 g₂.1 *
          (↑(σ h g₁ / σ g₁ h) * ↑(σ h g₂ / σ g₂ h)))
      = rSymbol B h.1 g₁.1 * (↑(τ h g₁ / τ g₁ h) * ↑(σ h g₁ / σ g₁ h)) *
          (rSymbol B h.1 g₂.1 * (↑(τ h g₂ / τ g₂ h) * ↑(σ h g₂ / σ g₂ h))) *
          (fSymbol B h.1 g₁.1 g₂.1 ^ 2) := by ring
    _ = _ := by rw [hsq, mul_one]

theorem xiFromCochains_add_right (B : CyclicBasis A) {Q : AddSubgroup A} {τ σ : Q → Q → ℂˣ}
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (g h₁ h₂ : Q) :
    xiFromCochains B τ σ g (h₁ + h₂) =
      xiFromCochains B τ σ g h₁ * xiFromCochains B τ σ g h₂ := by
  apply mul_right_cancel₀ (xiFromCochains_ne_zero B τ σ (h₁ + h₂) g)
  rw [xiFromCochains_mul_swap, xiFromCochains_add_left B hτ hσ h₁ h₂ g, AddSubgroup.coe_add,
    sMatrix_add_right, ← xiFromCochains_mul_swap B τ σ g h₁,
    ← xiFromCochains_mul_swap B τ σ g h₂]; ring

theorem xiFromCochains_zero_left (B : CyclicBasis A) {Q : AddSubgroup A}
    {τ σ : Q → Q → ℂˣ} (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (h : Q) :
    xiFromCochains B τ σ 0 h = 1 :=
  mul_left_cancel₀ (xiFromCochains_ne_zero B τ σ 0 h)
    (by rw [← xiFromCochains_add_left B hτ hσ 0 0 h, zero_add, mul_one])

theorem xiFromCochains_zero_right (B : CyclicBasis A) {Q : AddSubgroup A}
    {τ σ : Q → Q → ℂˣ} (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (g : Q) :
    xiFromCochains B τ σ g 0 = 1 :=
  mul_left_cancel₀ (xiFromCochains_ne_zero B τ σ g 0)
    (by rw [← xiFromCochains_add_right B hτ hσ g 0 0, zero_add, mul_one])

theorem xiFromCochains_nsmul_left (B : CyclicBasis A) {Q : AddSubgroup A} {τ σ : Q → Q → ℂˣ}
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (n : ℕ) (g h : Q) :
    xiFromCochains B τ σ (n • g) h = xiFromCochains B τ σ g h ^ n := by
  induction n with
  | zero => rw [zero_nsmul, xiFromCochains_zero_left B hτ hσ, pow_zero]
  | succ n ih => rw [succ_nsmul, xiFromCochains_add_left B hτ hσ, ih, pow_succ]

theorem xiFromCochains_mul_coboundary (B : CyclicBasis A) {Q : AddSubgroup A} (τ σ : Q → Q → ℂˣ)
    (α : Q → ℂˣ) (g h : Q) :
    xiFromCochains B τ (fun x y ↦ σ x y * (α (x + y) / (α x * α y))) g h =
      xiFromCochains B τ σ g h := by
  rw [xiFromCochains_apply, xiFromCochains_apply]; congr 1
  rw [add_comm h g, mul_comm (α h) (α g)]
  have hd : ∀ x y : ℂˣ, ((x / y : ℂˣ) : ℂ) = (x : ℂ) / (y : ℂ) := fun x y ↦ by
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
  rw [hd, hd, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, ← mul_assoc, ← mul_assoc, mul_div_mul_right _ _ (Units.ne_zero _)]

theorem topSpin_pow_addOrderOf_eq_one_of_isThreeCoboundaryOn {B : CyclicBasis A}
    {Q : AddSubgroup A} {τ : Q → Q → ℂˣ} (hτ : IsThreeCoboundaryOn B Q τ) {h : A} (hh : h ∈ Q) :
    topSpin A h ^ addOrderOf h = 1 := by
  let hQ : Q := ⟨h, hh⟩; have h1 : IsTwoCocycleOn Q (fun _ _ ↦ 1) := fun _ _ _ ↦ by simp
  have hord : addOrderOf h • hQ = 0 := Subtype.ext (addOrderOf_nsmul_eq_zero h)
  rw [← xiFromCochains_self B τ (fun _ _ ↦ 1) hQ, ← xiFromCochains_nsmul_left B hτ h1, hord,
    xiFromCochains_zero_left B hτ h1]

theorem topSpin_pow_addOrderOf_eq_one_iff (h : A) :
    topSpin A h ^ addOrderOf h = 1 ↔ addOrderOf h • A.quadratic h = 0 := by
  rw [topSpin_apply, ← AddChar.map_nsmul_eq_pow, expCircle_eq_one_iff]

/-! ### 2. Basis-Independent Higher-Gauging Data -/

private theorem expCircle_injective : Function.Injective expCircle := fun x y h ↦ by
  have hm : expCircle x * expCircle (-y) = 1 := by
    rw [h, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, expCircle_eq_one_iff] at hm
  exact sub_eq_zero.mp hm

private theorem characterModule_add_apply {M : Type*} [AddCommGroup M]
    (c₁ c₂ : CharacterModule M) (x : M) : (c₁ + c₂) x = c₁ x + c₂ x := rfl

/-- Basis-independent higher-gauging data $(Q, \xi)$ on an Abelian Chern-Simons theory $A$. -/
structure HigherGauging (A : FiniteQuadraticModule.{u}) where
  /-- Gauged 1-form symmetry subgroup $Q \le A$. -/
  Q : AddSubgroup A
  /-- Bi-additive phase pairing $\xi : Q \to \widehat{Q}$ valued in `AddCircle (1 : ℚ)`. -/
  ξ : Q →+ CharacterModule Q
  /-- Diagonal compatibility $\xi(g, g) = q(g)$ for all $g \in Q$. -/
  diag_eq : ∀ g : Q, ξ g g = A.quadratic g.1

namespace HigherGauging

@[ext (iff := false)]
theorem ext {D₁ D₂ : HigherGauging A} (hQ : D₁.Q = D₂.Q)
    (hξ : ∀ (g h : A) (hg₁ : g ∈ D₁.Q) (hh₁ : h ∈ D₁.Q),
      D₁.ξ ⟨g, hg₁⟩ ⟨h, hh₁⟩ = D₂.ξ ⟨g, hQ ▸ hg₁⟩ ⟨h, hQ ▸ hh₁⟩) : D₁ = D₂ := by
  rcases D₁ with ⟨Q₁, ξ₁, d₁⟩; rcases D₂ with ⟨Q₂, ξ₂, d₂⟩; dsimp only at hQ hξ; subst hQ; congr
  exact AddMonoidHom.ext fun g ↦ CharacterModule.ext _ fun h ↦ hξ g.1 h.1 g.2 h.2

theorem xi_add_swap (D : HigherGauging A) (g h : D.Q) :
    D.ξ g h + D.ξ h g = A.toFiniteBilinearModule.pairing g.1 h.1 := by
  have hd := D.diag_eq (g + h)
  rw [map_add D.ξ, characterModule_add_apply, map_add, map_add, D.diag_eq g, D.diag_eq h,
    AddSubgroup.coe_add] at hd
  have hp := A.polar_eq_pairing g.1 h.1; simp only [QuadraticMap.polar] at hp
  rw [← hp, ← hd]; abel

/-- Complex-valued phase $\Xi(g, h) = \exp(2\pi i \xi(g, h))$ of `HigherGauging`. -/
noncomputable def xiComplex (D : HigherGauging A) (g h : D.Q) : ℂ := expCircle (D.ξ g h)

theorem xiComplex_def (D : HigherGauging A) :
    D.xiComplex = fun g h ↦ expCircle (D.ξ g h) := by rfl

theorem xiComplex_apply (D : HigherGauging A) (g h : D.Q) :
    D.xiComplex g h = expCircle (D.ξ g h) := by rfl

@[simp]
theorem xiComplex_self (D : HigherGauging A) (g : D.Q) :
    D.xiComplex g g = topSpin A g.1 := by rw [xiComplex_apply, D.diag_eq, topSpin_apply]

theorem xiComplex_mul_swap (D : HigherGauging A) (g h : D.Q) :
    D.xiComplex g h * D.xiComplex h g = sMatrix A g.1 h.1 := by
  rw [xiComplex_apply, xiComplex_apply, ← AddChar.map_add_eq_mul, D.xi_add_swap, sMatrix_apply]

theorem xiComplex_add_left (D : HigherGauging A) (g₁ g₂ h : D.Q) :
    D.xiComplex (g₁ + g₂) h = D.xiComplex g₁ h * D.xiComplex g₂ h := by
  rw [xiComplex_apply, map_add, characterModule_add_apply, AddChar.map_add_eq_mul,
    ← xiComplex_apply, ← xiComplex_apply]

theorem xiComplex_add_right (D : HigherGauging A) (g h₁ h₂ : D.Q) :
    D.xiComplex g (h₁ + h₂) = D.xiComplex g h₁ * D.xiComplex g h₂ := by
  rw [xiComplex_apply, map_add, AddChar.map_add_eq_mul, ← xiComplex_apply, ← xiComplex_apply]

theorem xiComplex_ne_zero (D : HigherGauging A) (g h : D.Q) : D.xiComplex g h ≠ 0 := fun hz ↦
  zero_ne_one <| by
    have hn := norm_expCircle (D.ξ g h); rwa [← xiComplex_apply, hz, norm_zero] at hn

private theorem exists_expCircle_xiFromCochains (B : CyclicBasis A) {Q : AddSubgroup A}
    {τ σ : Q → Q → ℂˣ} (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (g h : Q) :
    ∃ x : AddCircle (1 : ℚ), expCircle x = xiFromCochains B τ σ g h := by
  have hne : addOrderOf g ≠ 0 :=
    Nat.ne_of_gt (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g))
  let _ : NeZero (addOrderOf g) := ⟨hne⟩
  have hpow : xiFromCochains B τ σ g h ^ addOrderOf g = 1 := by
    rw [← xiFromCochains_nsmul_left B hτ hσ, addOrderOf_nsmul_eq_zero,
      xiFromCochains_zero_left B hτ hσ]
  obtain ⟨k, _, hk⟩ := (isPrimitiveRoot_expCircle (addOrderOf g) hne).eq_pow_of_pow_eq_one hpow
  exact ⟨k • ((1 / addOrderOf g : ℚ) : AddCircle (1 : ℚ)), by rw [AddChar.map_nsmul_eq_pow, hk]⟩

/-- Bi-additive lift $\xi : Q \to \widehat{Q}$ extracted from cochains $(\tau, \sigma)$. -/
noncomputable def xiOfCochains (B : CyclicBasis A) (Q : AddSubgroup A) (τ σ : Q → Q → ℂˣ)
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) : Q →+ CharacterModule Q :=
  let c := fun g h ↦ Classical.choose (exists_expCircle_xiFromCochains B hτ hσ g h)
  have hc := fun g h ↦ Classical.choose_spec (exists_expCircle_xiFromCochains B hτ hσ g h)
  AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk' (c g) fun h₁ h₂ ↦ expCircle_injective <| by
    rw [AddChar.map_add_eq_mul, hc, hc, hc, xiFromCochains_add_right B hτ hσ])
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ expCircle_injective <| by
      change expCircle (c (g₁ + g₂) h) = expCircle (c g₁ h + c g₂ h)
      rw [AddChar.map_add_eq_mul, hc, hc, hc, xiFromCochains_add_left B hτ hσ]

@[simp]
theorem expCircle_xiOfCochains (B : CyclicBasis A) (Q : AddSubgroup A)
    (τ σ : Q → Q → ℂˣ) (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) (g h : Q) :
    expCircle (xiOfCochains B Q τ σ hτ hσ g h) = xiFromCochains B τ σ g h :=
  Classical.choose_spec (exists_expCircle_xiFromCochains B hτ hσ g h)

/-- Construct `HigherGauging` from a non-anomalous 2-cochain $\tau$ and 2-cocycle $\sigma$. -/
noncomputable def ofCochains (B : CyclicBasis A) (Q : AddSubgroup A) (τ σ : Q → Q → ℂˣ)
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) : HigherGauging A where
  Q := Q; ξ := xiOfCochains B Q τ σ hτ hσ
  diag_eq g := expCircle_injective <| by
    rw [expCircle_xiOfCochains, xiFromCochains_self, topSpin_apply]

@[simp]
theorem ofCochains_Q (B : CyclicBasis A) (Q : AddSubgroup A) (τ σ : Q → Q → ℂˣ)
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ) :
    (ofCochains B Q τ σ hτ hσ).Q = Q := by rfl

theorem ofCochains_xiComplex (B : CyclicBasis A) (Q : AddSubgroup A) (τ σ : Q → Q → ℂˣ)
    (hτ : IsThreeCoboundaryOn B Q τ) (hσ : IsTwoCocycleOn Q σ)
    (g h : (ofCochains B Q τ σ hτ hσ).Q) : (ofCochains B Q τ σ hτ hσ).xiComplex g h =
      xiFromCochains B τ σ ⟨g.1, (ofCochains_Q B Q τ σ hτ hσ).le g.2⟩
        ⟨h.1, (ofCochains_Q B Q τ σ hτ hσ).le h.2⟩ := expCircle_xiOfCochains B Q τ σ hτ hσ _ _

end HigherGauging

private def zmodSmulHom {M : Type*} [AddCommGroup M] (n : ℕ) [NeZero n] (u : M) (hu : n • u = 0) :
    ZMod n →+ M where
  toFun x := x.val • u; map_zero' := by simp
  map_add' x y := by
    have hx := ZMod.val_lt x; have hy := ZMod.val_lt y; rw [ZMod.val_add]
    by_cases hlt : x.val + y.val < n
    · rw [Nat.mod_eq_of_lt hlt, add_nsmul]
    · have hsub : x.val + y.val = (x.val + y.val - n) + n := by omega
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega),
        ← add_zero ((x.val + y.val - n) • u), ← hu, ← add_nsmul, ← hsub, add_nsmul]

private def zmodBilinHom (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (u : AddCircle (1 : ℚ))
    (hu₁ : n₁ • u = 0) (hu₂ : n₂ • u = 0) : ZMod n₁ →+ CharacterModule (ZMod n₂) :=
  zmodSmulHom n₁ (zmodSmulHom n₂ u hu₂) <| CharacterModule.ext _ fun y ↦ by
    change n₁ • (y.val • u) = 0; rw [← mul_nsmul', mul_comm, mul_nsmul', hu₁, smul_zero]

private theorem zmodBilinHom_apply (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (u : AddCircle (1 : ℚ))
    (hu₁ : n₁ • u = 0) (hu₂ : n₂ • u = 0) (x : ZMod n₁) (y : ZMod n₂) :
    zmodBilinHom n₁ n₂ u hu₁ hu₂ x y = (x.val * y.val) • u := by
  have hsmul : ∀ (k : ℕ) (χ : ZMod n₂ →+ AddCircle (1 : ℚ)), (k • χ) y = k • χ y := fun k χ ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + χ y) ih
  change (x.val • zmodSmulHom n₂ u hu₂) y = (x.val * y.val) • u
  rw [hsmul]; exact (mul_nsmul' u x.val y.val).symm

private theorem piSingle_nsmul_eq_zero' {m : ℕ} {n : Fin m → ℕ} (i : Fin m) :
    n i • (Pi.single i 1 : ∀ j : Fin m, ZMod (n j)) = 0 := by
  ext j; simp only [Pi.smul_apply, Pi.zero_apply]
  by_cases hij : j = i
  · subst hij; rw [Pi.single_eq_same, nsmul_one, CharP.cast_eq_zero]
  · rw [Pi.single_eq_of_ne hij, smul_zero]

private theorem pairing_sum_left' {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    A.pairing (∑ i ∈ s, f i) y = ∑ i ∈ s, A.pairing (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, A.pairing_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, A.pairing_add_left, ih, Finset.sum_insert ha]

private theorem quadratic_sum_fin' :
    ∀ (m : ℕ) (x : Fin m → A), A.quadratic (∑ i : Fin m, x i) = (∑ i : Fin m, A.quadratic (x i)) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), A.pairing (x p.1) (x p.2)
  | 0, _ => by simp
  | m + 1, x => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hp := A.polar_eq_pairing (∑ i : Fin m, x i.castSucc) (x (Fin.last m))
    simp only [QuadraticMap.polar] at hp
    have hq : A.quadratic ((∑ i : Fin m, x i.castSucc) + x (Fin.last m)) =
        A.quadratic (∑ i : Fin m, x i.castSucc) + A.quadratic (x (Fin.last m)) +
          A.pairing (∑ i : Fin m, x i.castSucc) (x (Fin.last m)) := by rw [← hp]; abel
    have hsum_flt : ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2),
          A.pairing (x p.1) (x p.2) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i < j then A.pairing (x i) (x j) else 0 := by
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    have hsum_flt' : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
          A.pairing (x p.1.castSucc) (x p.2.castSucc) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i < j then A.pairing (x i.castSucc) (x j.castSucc) else 0 := by
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    rw [hq, quadratic_sum_fin' m (fun i ↦ x i.castSucc), pairing_sum_left', hsum_flt, hsum_flt',
      Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge j.le_last), add_zero]
    have hinit : ∀ i : Fin m, (∑ j : Fin (m + 1), if i.castSucc < j then
          A.pairing (x i.castSucc) (x j) else 0) =
        (∑ j : Fin m, if i < j then A.pairing (x i.castSucc) (x j.castSucc) else 0) +
          A.pairing (x i.castSucc) (x (Fin.last m)) := fun i ↦ by
      rw [Fin.sum_univ_castSucc, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.castSucc_lt_last i) h]
      simp only [Fin.castSucc_lt_castSucc_iff]
    rw [Finset.sum_congr rfl fun i _ ↦ hinit i, Finset.sum_add_distrib]; abel

theorem exists_higherGauging_of_order_nsmul_quadratic (Q : AddSubgroup A)
    (hQ : ∀ h ∈ Q, addOrderOf h • A.quadratic h = 0) : ∃ D : HigherGauging A, D.Q = Q := by
  obtain ⟨m, n, _, ⟨e⟩⟩ := nonempty_cyclicBasis_of_finite Q
  let u : Fin m → Q := fun i ↦ e (Pi.single i 1)
  have hnu : ∀ i : Fin m, n i • (u i).1 = 0 := fun i ↦ congrArg Subtype.val
    (by dsimp only [u]; rw [← map_nsmul, piSingle_nsmul_eq_zero', map_zero] : n i • u i = 0)
  have hq_kill : ∀ i : Fin m, n i • A.quadratic (u i).1 = 0 := fun i ↦ by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hnu i)
    rw [hk, mul_comm, mul_nsmul', hQ (u i).1 (u i).2, smul_zero]
  have hp_kill₁ : ∀ i j : Fin m, n i • A.pairing (u i).1 (u j).1 = 0 := fun i j ↦ by
    rw [← A.pairing_nsmul_left, hnu i, A.pairing_zero_left]
  have hp_kill₂ : ∀ i j : Fin m, n j • A.pairing (u i).1 (u j).1 = 0 := fun i j ↦ by
    rw [← map_nsmul, hnu j, map_zero]
  let bDiag := fun i : Fin m ↦
    zmodBilinHom (n i) (n i) (A.quadratic (u i).1) (hq_kill i) (hq_kill i)
  let bOff := fun p : Fin m × Fin m ↦ zmodBilinHom (n p.1) (n p.2)
    (A.pairing (u p.1).1 (u p.2).1) (hp_kill₁ p.1 p.2) (hp_kill₂ p.1 p.2)
  let S := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  let ξP : (∀ k : Fin m, ZMod (n k)) →+ CharacterModule (∀ k : Fin m, ZMod (n k)) :=
    AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
      (fun y ↦ (∑ i : Fin m, bDiag i (x i) (y i)) + ∑ p ∈ S, bOff p (x p.1) (y p.2))
      fun y₁ y₂ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]; abel)
      fun x₁ x₂ ↦ CharacterModule.ext _ fun y ↦ by
        change (∑ i : Fin m, bDiag i (x₁ i + x₂ i) (y i)) +
            ∑ p ∈ S, bOff p (x₁ p.1 + x₂ p.1) (y p.2) =
          ((∑ i : Fin m, bDiag i (x₁ i) (y i)) + ∑ p ∈ S, bOff p (x₁ p.1) (y p.2)) +
          ((∑ i : Fin m, bDiag i (x₂ i) (y i)) + ∑ p ∈ S, bOff p (x₂ p.1) (y p.2))
        simp_rw [map_add, characterModule_add_apply, Finset.sum_add_distrib]; abel
  have hξP_diag : ∀ x : (∀ k : Fin m, ZMod (n k)), ξP x x = A.quadratic (e x).1 := fun x ↦ by
    have hq : ∑ i : Fin m, (x i).val • u i = e x := by
      apply e.symm.injective; rw [map_sum, e.symm_apply_apply]; ext j; rw [Finset.sum_apply]
      have hs : ∀ i : Fin m, e.symm ((x i).val • u i) j = if i = j then x j else 0 := fun i ↦ by
        dsimp only [u]; rw [map_nsmul, e.symm_apply_apply, Pi.smul_apply]
        by_cases hij : i = j
        · subst hij; simp [Pi.single_eq_same]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, Pi.single_eq_of_ne (Ne.symm hij),
            smul_zero]
      simp_rw [hs]; simp
    have hexp : ∑ i : Fin m, (x i).val • (u i).1 = (e x).1 :=
      (map_sum Q.subtype _ _).symm.trans (congrArg Subtype.val hq)
    conv_rhs => rw [← hexp, quadratic_sum_fin']
    change (∑ i : Fin m, bDiag i (x i) (x i)) + ∑ p ∈ S, bOff p (x p.1) (x p.2) = _
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [bDiag]; rw [zmodBilinHom_apply]
      have hq' := A.quadratic.map_smul ((x i).val : ℤ) (u i).1
      rw [Nat.cast_smul_eq_nsmul] at hq'; rw [hq', ← Nat.cast_mul, Nat.cast_smul_eq_nsmul]
    · exact Finset.sum_congr rfl fun p _ ↦ by
        dsimp only [bOff]; rw [zmodBilinHom_apply, A.pairing_nsmul_left, map_nsmul, mul_nsmul']
  refine ⟨{ Q := Q
            ξ := AddMonoidHom.mk' (fun g ↦ (ξP (e.symm g)).comp e.symm.toAddMonoidHom)
              fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
                change ξP (e.symm (g₁ + g₂)) (e.symm h) =
                  ξP (e.symm g₁) (e.symm h) + ξP (e.symm g₂) (e.symm h)
                rw [map_add]; exact DFunLike.congr_fun (map_add ξP _ _) _
            diag_eq := fun g ↦ by
              change ξP (e.symm g) (e.symm g) = A.quadratic g.1
              rw [hξP_diag, e.apply_symm_apply] }, rfl⟩

end

end Papers.arxiv_2311_13680
