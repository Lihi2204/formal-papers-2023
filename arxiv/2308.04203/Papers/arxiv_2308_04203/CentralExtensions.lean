module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitheou, Sylvain Attan, Kinvi
   Kangni, "Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras",
   arXiv:2308.04203, https://arxiv.org/abs/2308.04203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04203.ZigzagCohomology

/-!
# Central Extensions and `α^s`-Adjoint Representations

Formalization of central extensions of Hom-Jacobi-Jordan algebras and the `α^s`-adjoint
representations from Section 4.3 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`).

## Main declarations

- `trivialCoboundary`, `trivialDeltaCoboundary`: coboundary operators for the trivial module.
- `centralExtHomAlgebra`, `isHomJacobiJordan_centralExtHomAlgebra_iff`: central extensions
  `(A × K, μ_θ, α̃)` governed by `2`-cocycles `θ ∈ Z^2_α(A, K)` (Theorem 4.5).
- `HomAlgebraEquiv`, `centralExtIso`: isomorphism of central extensions determined by cohomologous
  `2`-cocycles (Proposition 4.6).
- `alphaPowAdjointRep`, `instIsHomJacobiJordanRepAlphaPowAdjoint`,
  `mem_cocycleOne_alphaPowAdjoint_iff`: `α^s`-adjoint representations `ad_s` and characterization
  of `1`-cocycles as `α^{s+1}`-antiderivations (Definition 4.7, Lemma 4.8, Proposition 4.9).

All proofs in this file are complete under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

private theorem sum_orderedPair {m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : {p : Fin m × Fin m // p.1 < p.2} → M) :
    (∑ p, g p) =
      ∑ a : Fin m, ∑ b : Fin m, if h : a < b then g ⟨(a, b), h⟩ else 0 := by
  let f : Fin m × Fin m → M := fun q ↦ if h : q.1 < q.2 then g ⟨q, h⟩ else 0
  have h1 : (∑ p : {p : Fin m × Fin m // p.1 < p.2}, g p) =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2}, f p.1 :=
    Finset.sum_congr rfl fun p _ ↦ by
      dsimp [f]; split_ifs with h
      · rfl
      · exact absurd p.2 h
  have h2 : (∑ p : {p : Fin m × Fin m // p.1 < p.2}, f p.1) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), f q :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp [f]; split_ifs <;> rfl

private theorem sum_orderedPair_two {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 2 × Fin 2 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ := by
  rw [sum_orderedPair, Fin.sum_univ_two]; simp [Fin.sum_univ_two]

private theorem sum_orderedPair_three {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 3 × Fin 3 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
  rw [sum_orderedPair, Fin.sum_univ_three]; simp [Fin.sum_univ_three, add_assoc]

/-! ### Trivial Representation and Central Extensions -/

section CentralExtension

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-- Coboundary operator `d^n` for the trivial representation `trivialRep H (HomModule.id K K)`. -/
def trivialCoboundary (H : HomAlgebra K A) (n : ℕ)
    (f : HomCochain H (HomModule.id K K) n) : HomCochain H (HomModule.id K K) (n + 1) :=
  dCoboundary H (HomModule.id K K) (trivialRep H (HomModule.id K K)) n f

/-- Simplified evaluation formula for `trivialCoboundary`. -/
theorem trivialCoboundary_apply (H : HomAlgebra K A) (n : ℕ)
    (f : HomCochain H (HomModule.id K K) n) (x : Fin (n + 1) → A) :
    (trivialCoboundary H n f).1 x =
      ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
        f.1 (insertMulTwist H x p.1.1 p.1.2 p.2) := by
  simp only [trivialCoboundary, dCoboundary_apply, trivialRep_apply,
    Finset.sum_const_zero, zero_add]

/-- `δ`-coboundary operator `δ^n` for the trivial representation
`trivialRep H (HomModule.id K K)`. -/
def trivialDeltaCoboundary (H : HomAlgebra K A) (n : ℕ)
    (f : HomCochain H (HomModule.id K K) n) : HomCochain H (HomModule.id K K) (n + 1) :=
  deltaCoboundary H (HomModule.id K K) (trivialRep H (HomModule.id K K)) n f

/-- Simplified evaluation formula for `trivialDeltaCoboundary`. -/
theorem trivialDeltaCoboundary_apply (H : HomAlgebra K A) (n : ℕ)
    (f : HomCochain H (HomModule.id K K) n) (x : Fin (n + 1) → A) :
    (trivialDeltaCoboundary H n f).1 x =
      -∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
        f.1 (insertMulTwist H x p.1.1 p.1.2 p.2) := by
  simp only [trivialDeltaCoboundary, deltaCoboundary_apply, trivialRep_apply,
    Finset.sum_const_zero, zero_sub]

/-- The central extension multiplicative Hom-algebra `(A × K, μ_θ, α̃)` defined by
`μ_θ((u, s), (v, t)) = (u * v, θ(u, v))` and `α̃(u, s) = (α(u), s)` for an equivariant bilinear
form `θ : A →ₗ[K] A →ₗ[K] K`. -/
def centralExtHomAlgebra (H : HomAlgebra K A) (θ : A →ₗ[K] A →ₗ[K] K)
    (hθ : ∀ u v : A, θ (H.twist u) (H.twist v) = θ u v) : HomAlgebra K (A × K) where
  twist :=
    { toFun := fun p ↦ (H.twist p.1, p.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  mul :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (H.mul p.1 q.1, θ p.1 q.1)
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp }
  map_mul' _ _ := by ext <;> simp [hθ]

/-- Evaluation of `centralExtHomAlgebra` twisting map. -/
@[simp, grind =]
theorem centralExtHomAlgebra_twist (H : HomAlgebra K A) (θ : A →ₗ[K] A →ₗ[K] K)
    (hθ : ∀ u v : A, θ (H.twist u) (H.twist v) = θ u v) (p : A × K) :
    (centralExtHomAlgebra H θ hθ).twist p = (H.twist p.1, p.2) := rfl

/-- Evaluation of `centralExtHomAlgebra` multiplication. -/
@[simp, grind =]
theorem centralExtHomAlgebra_mul (H : HomAlgebra K A) (θ : A →ₗ[K] A →ₗ[K] K)
    (hθ : ∀ u v : A, θ (H.twist u) (H.twist v) = θ u v) (p q : A × K) :
    (centralExtHomAlgebra H θ hθ).mul p q = (H.mul p.1 q.1, θ p.1 q.1) := rfl

/-- **Theorem 4.5**: for a symmetric `2`-Hom-cochain `θ ∈ C^2_α(A, K)`, the central extension
`(A × K, μ_θ, α̃)` is a Hom-Jacobi-Jordan algebra if and only if `d^2 θ = 0`. -/
theorem isHomJacobiJordan_centralExtHomAlgebra_iff (H : HomAlgebra K A) [IsHomJacobiJordan H]
    (θ : A →ₗ[K] A →ₗ[K] K) (hθ : ∀ u v : A, θ (H.twist u) (H.twist v) = θ u v)
    (hsym : ∀ u v : A, θ u v = θ v u) :
    IsHomJacobiJordan (centralExtHomAlgebra H θ hθ) ↔
      trivialCoboundary H 2 (cochainOfBilinear H (HomModule.id K K) θ hθ) = 0 := by
  have hd2 : ∀ x : Fin 3 → A,
      (trivialCoboundary H 2 (cochainOfBilinear H (HomModule.id K K) θ hθ)).1 x =
        θ (H.mul (x 0) (x 1)) (H.twist (x 2)) +
          θ (H.mul (x 1) (x 2)) (H.twist (x 0)) +
          θ (H.mul (x 2) (x 0)) (H.twist (x 1)) := by
    intro x
    rw [trivialCoboundary_apply, sum_orderedPair_three]
    have h01 : insertMulTwist H x 0 1 (by decide) = ![H.mul (x 0) (x 1), H.twist (x 2)] := by
      ext i; fin_cases i <;> rfl
    have h02 : insertMulTwist H x 0 2 (by decide) = ![H.mul (x 0) (x 2), H.twist (x 1)] := by
      ext i; fin_cases i <;> rfl
    have h12 : insertMulTwist H x 1 2 (by decide) = ![H.mul (x 1) (x 2), H.twist (x 0)] := by
      ext i; fin_cases i <;> rfl
    rw [h01, h02, h12]
    change θ (H.mul (x 0) (x 1)) (H.twist (x 2)) + θ (H.mul (x 0) (x 2)) (H.twist (x 1)) +
      θ (H.mul (x 1) (x 2)) (H.twist (x 0)) = _
    rw [HomAlgebra.IsCommutative.mul_comm (x 0) (x 2)]
    exact add_right_comm _ _ _
  rw [isHomJacobiJordan_iff]
  constructor
  · rintro ⟨_, hj⟩
    ext x
    rw [hd2]
    have h := congrArg Prod.snd (hj (x 0, 0) (x 1, 0) (x 2, 0))
    simp only [homJacobian_def, Prod.snd_add, centralExtHomAlgebra_mul,
      centralExtHomAlgebra_twist, Prod.snd_zero] at h
    exact h
  · intro hd
    refine ⟨⟨fun p q ↦ ?_⟩, fun p q r ↦ ?_⟩
    · ext
      · exact HomAlgebra.IsCommutative.mul_comm p.1 q.1
      · exact hsym p.1 q.1
    · ext
      · exact IsHomJacobiJordan.homJacobian_eq_zero p.1 q.1 r.1
      · have h := congrFun (congrArg (fun g ↦ (g.1 : (Fin 3 → A) → K)) hd) ![p.1, q.1, r.1]
        rw [hd2] at h
        simp only [homJacobian_def, Prod.snd_add, centralExtHomAlgebra_mul,
          centralExtHomAlgebra_twist, Prod.snd_zero]
        exact h

/-- An isomorphism (equivalence) of multiplicative Hom-algebras. -/
@[ext]
structure HomAlgebraEquiv {R : Type*} [CommRing R]
    {A₁ : Type*} [AddCommGroup A₁] [Module R A₁]
    {A₂ : Type*} [AddCommGroup A₂] [Module R A₂]
    (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂) extends
    HomModuleEquiv H₁.toHomModule H₂.toHomModule where
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : A₁, toLinearEquiv (H₁.mul x y) = H₂.mul (toLinearEquiv x) (toLinearEquiv y)

/-- **Proposition 4.6**: if `θ₁ - θ₂ = δ^1 η` for an equivariant linear form `η : A →ₗ[K] K`,
then `(u, s) ↦ (u, s + η(u))` is a Hom-algebra isomorphism between the central extensions
defined by `θ₁` and `θ₂`. -/
def centralExtIso (H : HomAlgebra K A)
    (θ₁ θ₂ : A →ₗ[K] A →ₗ[K] K)
    (hθ₁ : ∀ u v : A, θ₁ (H.twist u) (H.twist v) = θ₁ u v)
    (hθ₂ : ∀ u v : A, θ₂ (H.twist u) (H.twist v) = θ₂ u v)
    (η : A →ₗ[K] K) (hη : ∀ u : A, η (H.twist u) = η u)
    (hexact : ∀ u v : A,
      θ₁ u v - θ₂ u v = (trivialDeltaCoboundary H 1
        (cochainOfLinearMap H (HomModule.id K K) η hη)).1 ![u, v]) :
    HomAlgebraEquiv (centralExtHomAlgebra H θ₁ hθ₁) (centralExtHomAlgebra H θ₂ hθ₂) where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1, p.2 + η p.1)
      invFun := fun p ↦ (p.1, p.2 - η p.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun r p ↦ by
        ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_eq_mul]
          ring }
  map_twist' p := by ext <;> simp [hη]
  map_mul' p q := by
    have hex := hexact p.1 q.1
    rw [trivialDeltaCoboundary_apply, sum_orderedPair_two] at hex
    have hi : insertMulTwist H ![p.1, q.1] 0 1 (by decide) = ![H.mul p.1 q.1] := by
      ext i; fin_cases i; rfl
    rw [hi] at hex
    change θ₁ p.1 q.1 - θ₂ p.1 q.1 = -η (H.mul p.1 q.1) at hex
    ext
    · rfl
    · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, centralExtHomAlgebra_mul]
      calc θ₁ p.1 q.1 + η (H.mul p.1 q.1)
          = (θ₁ p.1 q.1 - θ₂ p.1 q.1) + θ₂ p.1 q.1 + η (H.mul p.1 q.1) := by ring
        _ = -η (H.mul p.1 q.1) + θ₂ p.1 q.1 + η (H.mul p.1 q.1) := by rw [hex]
        _ = θ₂ p.1 q.1 := by ring

end CentralExtension

/-! ### `α^s`-Adjoint Representations -/

section AlphaPowAdjoint

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

private theorem twist_twistZPow_comm (H : HomAlgebra K A) [IsRegular H] (s : ℤ) (u : A) :
    H.twist (IsRegular.twistZPow H s u) = IsRegular.twistZPow H s (H.twist u) := by
  calc H.twist (IsRegular.twistZPow H s u)
      = IsRegular.twistZPow H 1 (IsRegular.twistZPow H s u) := (IsRegular.twistZPow_one H _).symm
    _ = IsRegular.twistZPow H (1 + s) u := (IsRegular.twistZPow_add H 1 s u).symm
    _ = IsRegular.twistZPow H (s + 1) u := by rw [add_comm]
    _ = IsRegular.twistZPow H s (IsRegular.twistZPow H 1 u) := IsRegular.twistZPow_add H s 1 u
    _ = IsRegular.twistZPow H s (H.twist u) := by rw [IsRegular.twistZPow_one]

/-- **Definition 4.7**: for any integer `s : ℤ`, the `α^s`-adjoint action `ad_s(u)(v) = α^s(u) * v`
of a regular Hom-algebra `H = (A, *, α)` on itself. -/
noncomputable def alphaPowAdjointRep (H : HomAlgebra K A) [IsRegular H] (s : ℤ) :
    HomAlgebra.LeftAction H H.toHomModule where
  act :=
    { toFun := fun u ↦ H.mul (IsRegular.twistZPow H s u)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_twist' u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, H.map_mul, twist_twistZPow_comm]

/-- Evaluation of `alphaPowAdjointRep`. -/
@[simp, grind =]
theorem alphaPowAdjointRep_apply (H : HomAlgebra K A) [IsRegular H] (s : ℤ) (u v : A) :
    (alphaPowAdjointRep H s).act u v = H.mul (IsRegular.twistZPow H s u) v := rfl

/-- **Lemma 4.8**: for every `s : ℤ`, `alphaPowAdjointRep H s` is a representation of a regular
Hom-Jacobi-Jordan algebra `H`. -/
instance instIsHomJacobiJordanRepAlphaPowAdjoint (H : HomAlgebra K A) [IsHomJacobiJordan H]
    [IsRegular H] (s : ℤ) :
    IsHomJacobiJordanRep H H.toHomModule (alphaPowAdjointRep H s) where
  mul_twist_apply x y v := by
    simp only [alphaPowAdjointRep_apply, IsRegular.twistZPow_mul, ← twist_twistZPow_comm]
    have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H)
      (IsRegular.twistZPow H s x) (IsRegular.twistZPow H s y) v
    rw [homJacobian_def, add_assoc] at hj
    have hsol := eq_neg_of_add_eq_zero_left hj
    rw [hsol, HomAlgebra.IsCommutative.mul_comm (H.mul (IsRegular.twistZPow H s y) v)
        (H.twist (IsRegular.twistZPow H s x)),
      HomAlgebra.IsCommutative.mul_comm (H.mul v (IsRegular.twistZPow H s x))
        (H.twist (IsRegular.twistZPow H s y)),
      HomAlgebra.IsCommutative.mul_comm v (IsRegular.twistZPow H s x)]
    abel

/-- **Proposition 4.9**: `D ∈ C^1_{α,α}(A, A)` is a `1`-cocycle with respect to the
`α^s`-adjoint representation `ad_s` if and only if `D` is an `α^{s+1}`-antiderivation:
`D(u * v) = -D(u) * α^{s+1}(v) - α^{s+1}(u) * D(v)`. -/
theorem mem_cocycleOne_alphaPowAdjoint_iff (H : HomAlgebra K A) [IsHomJacobiJordan H]
    [IsRegular H] (s : ℤ) (D : A →ₗ[K] A) (hD : ∀ x : A, D (H.twist x) = H.twist (D x)) :
    cochainOfLinearMap H H.toHomModule D hD ∈
      HomCocycle H H.toHomModule (alphaPowAdjointRep H s) 1 ↔
      ∀ u v : A, D (H.mul u v) =
        -H.mul (D u) (IsRegular.twistZPow H (s + 1) v) -
          H.mul (IsRegular.twistZPow H (s + 1) u) (D v) := by
  rw [mem_homCocycleOne_iff]
  have hstep : ∀ w : A, IsRegular.twistZPow H s (H.twist w) = IsRegular.twistZPow H (s + 1) w := by
    intro w
    rw [← IsRegular.twistZPow_one H w, ← IsRegular.twistZPow_add]
  constructor
  · intro h u v
    have huv := h u v
    dsimp only [cochainOfLinearMap_apply, Matrix.cons_val_zero, alphaPowAdjointRep_apply] at huv
    rw [hstep u, hstep v] at huv
    rw [huv, HomAlgebra.IsCommutative.mul_comm (IsRegular.twistZPow H (s + 1) u) (D v),
      HomAlgebra.IsCommutative.mul_comm (IsRegular.twistZPow H (s + 1) v) (D u)]
    abel
  · intro h u v
    dsimp only [cochainOfLinearMap_apply, Matrix.cons_val_zero, alphaPowAdjointRep_apply]
    rw [hstep u, hstep v, h u v,
      HomAlgebra.IsCommutative.mul_comm (D u) (IsRegular.twistZPow H (s + 1) v),
      HomAlgebra.IsCommutative.mul_comm (IsRegular.twistZPow H (s + 1) u) (D v)]
    abel

end AlphaPowAdjoint

end Papers.arxiv_2308_04203
