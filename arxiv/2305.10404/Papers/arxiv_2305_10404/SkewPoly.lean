module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10404.Preliminaries
public import TauCeti.Algebra.OreExtension.Degree

/-!
# Skew Polynomial Rings and Word–Quotient Equivalence

Formalization of Definition 1, Theorem 2.1, and the skew quotient module $S[x;\Theta]/\langle x^n -
1\rangle$ from Section 2 of Om Prakash, Shikha Patel, and Habibul Islam,
*"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes"*
(`arXiv:2305.10404v1`):

1. **Skew polynomial rings $S[x;\Theta]$ and $\mathcal{R}[x;\theta]$**: `SkewPoly` modeled as an
   Ore extension with zero derivation, multiplication rule, noncommutativity when $\Theta \ne
   \mathrm{id}$, and idempotent component maps `etaSkewPoly`, `fstSkewPoly`, `idempSndSkewPoly`,
   `ofBaseSkewPoly`.
2. **Componentwise skew cyclicity over $\mathcal{R}$ (Theorem 2.1)**:
   `isSkewCyclicCode_idempRing_iff` and `isSkewCyclicCode_ringCodeFromComps_iff`.
3. **Word–polynomial bridge and skew quotient module**: `wordToSkewPoly`, `skewPolyToWord`,
   `modXSubOne`, `SkewQuot`, `isTwoSided_span_X_pow_sub_one_iff`, and `wordToSkewQuotEquiv`.

## Main declarations

* `Papers.arxiv_2305_10404.SkewPoly`, `Papers.arxiv_2305_10404.etaSkewPoly`,
  `Papers.arxiv_2305_10404.ofBaseSkewPoly`, `Papers.arxiv_2305_10404.fstSkewPoly`,
  `Papers.arxiv_2305_10404.idempSndSkewPoly`.
* `Papers.arxiv_2305_10404.isSkewCyclicCode_idempRing_iff` (Theorem 2.1).
* `Papers.arxiv_2305_10404.wordToSkewPoly`, `Papers.arxiv_2305_10404.skewPolyToWord`,
  `Papers.arxiv_2305_10404.SkewQuot`, `Papers.arxiv_2305_10404.modXSubOne`,
  `Papers.arxiv_2305_10404.wordToSkewQuotEquiv`,
  `Papers.arxiv_2305_10404.X_smul_wordToSkewQuotEquiv`.

## Source correspondence

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Section 2, lines 124–143 (Definition 1, skew polynomial multiplication, quotient module,
  Theorem 2.1).
-/

@[expose] public noncomputable section

open TauCeti TauCeti.OreExtension

namespace Papers.arxiv_2305_10404

/-! ### 1. Skew polynomial rings $S[x;\Theta]$ and $\mathcal{R}[x;\theta]$ -/

section SkewPolyBasic

/-- **Definition 1** (Section 2, lines 125–129): the skew polynomial ring $S[x;\Theta]$ with
coefficients in a semiring $S$ and twist endomorphism $\Theta : S \to+* S$, modeled as the Ore
extension with zero skew derivation. -/
abbrev SkewPoly (S : Type*) [Semiring S] (Θ : S →+* S) :=
  TauCeti.OreExtension Θ.toNatAlgHom (0 : TauCeti.SigmaDerivation Θ.toNatAlgHom)

variable {S : Type*} [Semiring S]

@[simp] theorem X_mul_C_skew (Θ : S →+* S) (a : S) :
    (X : SkewPoly S Θ) * C a = C (Θ a) * X := by
  rw [X_mul_C]; simp [RingHom.toNatAlgHom_apply]

theorem X_pow_mul_C_skew (Θ : S →+* S) (i : ℕ) (a : S) :
    (X : SkewPoly S Θ) ^ i * C a = C (Θ^[i] a) * X ^ i := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, X_mul_C_skew, ← mul_assoc, ih, mul_assoc, ← pow_succ,
      ← Function.iterate_succ_apply Θ i a, Function.iterate_succ_apply']

/-- Skew multiplication rule `(C a * X ^ i) * (C b * X ^ j) = C (a * (Θ^[i] b)) * X ^ (i + j)`
(Section 2, line 127). -/
theorem C_mul_X_pow_mul_C_mul_X_pow (Θ : S →+* S) (a b : S) (i j : ℕ) :
    ((C a : SkewPoly S Θ) * X ^ i) * (C b * X ^ j) = C (a * (Θ^[i] b)) * X ^ (i + j) := by
  calc ((C a : SkewPoly S Θ) * X ^ i) * (C b * X ^ j)
      = C a * (X ^ i * C b) * X ^ j := by simp only [mul_assoc]
    _ = C a * (C (Θ^[i] b) * X ^ i) * X ^ j := by rw [X_pow_mul_C_skew]
    _ = (C a * C (Θ^[i] b)) * (X ^ i * X ^ j) := by simp only [mul_assoc]
    _ = C (a * (Θ^[i] b)) * X ^ (i + j) := by rw [← C_mul, ← pow_add]

theorem monomial_mul_monomial (Θ : S →+* S) (i j : ℕ) (a b : S) :
    (monomial i a : SkewPoly S Θ) * monomial j b = monomial (i + j) (a * Θ^[i] b) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul_X_pow_mul_C_mul_X_pow,
    C_mul_X_pow_eq_monomial]

/-- `SkewPoly S Θ` is noncommutative whenever `Θ ≠ RingHom.id S` (Section 2, lines 127, 129). -/
theorem exists_mul_ne_mul_of_ne_id (Θ : S →+* S) (hΘ : Θ ≠ RingHom.id S) :
    ∃ p q : SkewPoly S Θ, p * q ≠ q * p := by
  have ha : ∃ a : S, Θ a ≠ a := by by_contra h; push Not at h; exact hΘ (RingHom.ext h)
  obtain ⟨a, ha⟩ := ha; refine ⟨X, C a, fun heq ↦ ha ?_⟩
  have h1 := congrArg (fun p : SkewPoly S Θ ↦ p.coeff 1) heq
  rw [X_mul_C_skew, ← pow_one (X : SkewPoly S Θ), C_mul_X_pow_eq_monomial,
    C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial] at h1
  simpa using h1

instance instIsScalarTowerSkewPoly {S₁ : Type*} [SMulZeroClass S₁ S]
    [IsScalarTower S₁ S S] (Θ : S →+* S) :
    IsScalarTower S₁ (SkewPoly S Θ) (SkewPoly S Θ) where
  smul_assoc c p q := by
    have hsmul : ∀ r : SkewPoly S Θ, c • r = C (c • (1 : S)) * r := fun r ↦ by
      apply OreExtension.ext; intro n; rw [coeff_smul, coeff_C_mul, smul_mul_assoc, one_mul]
    change (c • p) * q = c • (p * q); rw [hsmul p, hsmul (p * q), mul_assoc]

end SkewPolyBasic

section IdempRingSkew

variable {R : Type*} [CommRing R]

instance instIsScalarTowerIdempRingBase : IsScalarTower (IdempRing R) R R where
  smul_assoc s a b := by change (IdempRing.eta s * a) * b = IdempRing.eta s * (a * b); ring

/-- The fixed subring `{x : IdempRing R | Θ x.fst = x.fst ∧ Θ x.snd = x.snd}` invariant under
`IdempRing.liftEnd Θ` (Section 2, line 129). -/
def IdempRing.fixedSubring (Θ : R →+* R) : Subring (IdempRing R) where
  carrier := {x : IdempRing R | Θ x.fst = x.fst ∧ Θ x.snd = x.snd}
  zero_mem' := ⟨map_zero Θ, map_zero Θ⟩
  one_mem' := ⟨map_one Θ, map_zero Θ⟩
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  neg_mem' {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  mul_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.1, hx.2, hy.1, hy.2]⟩

@[simp, grind =] theorem IdempRing.mem_fixedSubring_iff {Θ : R →+* R} {x : IdempRing R} :
    x ∈ IdempRing.fixedSubring Θ ↔ Θ x.fst = x.fst ∧ Θ x.snd = x.snd := Iff.rfl

theorem IdempRing.liftEnd_eq_self_of_mem_fixedSubring {Θ : R →+* R} {x : IdempRing R}
    (hx : x ∈ IdempRing.fixedSubring Θ) : IdempRing.liftEnd Θ x = x := by ext <;> simp [hx.1, hx.2]

@[simp] theorem IdempRing.liftEnd_iterate_fst (Θ : R →+* R) (k : ℕ) (x : IdempRing R) :
    ((IdempRing.liftEnd Θ)^[k] x).fst = Θ^[k] x.fst := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', liftEnd_fst, ih]

@[simp] theorem IdempRing.liftEnd_iterate_snd (Θ : R →+* R) (k : ℕ) (x : IdempRing R) :
    ((IdempRing.liftEnd Θ)^[k] x).snd = Θ^[k] x.snd := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', liftEnd_snd, ih]

/-- `IdempRing.liftEnd Θ` has the same iteration order as `Θ`:
`(IdempRing.liftEnd Θ)^[k] = RingHom.id (IdempRing R) ↔ Θ^[k] = RingHom.id R` (Section 2,
line 129). -/
theorem IdempRing.liftEnd_iterate_eq_id_iff (Θ : R →+* R) (k : ℕ) :
    (IdempRing.liftEnd Θ)^[k] = RingHom.id (IdempRing R) ↔ Θ^[k] = RingHom.id R :=
  ⟨fun h ↦ funext fun a ↦ by simpa using congrArg IdempRing.fst (congrFun h ⟨a, 0⟩),
   fun h ↦ funext fun x ↦ IdempRing.ext (by simpa using congrFun h x.fst)
     (by simpa using congrFun h x.snd)⟩

/-- Coefficientwise projection ring homomorphism
`etaSkewPoly Θ : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ) →+* SkewPoly R Θ` induced by
`IdempRing.eta` (Section 2, line 157). -/
def etaSkewPoly (Θ : R →+* R) : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ) →+* SkewPoly R Θ :=
  TauCeti.OreExtension.lift (CRingHom.comp IdempRing.eta) X fun s ↦ by
    simp [SigmaDerivation.coe_zero, X_mul_C_skew, RingHom.toNatAlgHom_apply]

@[simp] theorem etaSkewPoly_C (Θ : R →+* R) (s : IdempRing R) :
    etaSkewPoly Θ (C s) = C (IdempRing.eta s) := by simp [etaSkewPoly]
@[simp] theorem etaSkewPoly_X (Θ : R →+* R) : etaSkewPoly Θ X = X := by simp [etaSkewPoly]
@[simp] theorem etaSkewPoly_monomial (Θ : R →+* R) (n : ℕ) (s : IdempRing R) :
    etaSkewPoly Θ (monomial n s) = monomial n (IdempRing.eta s) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, etaSkewPoly_C, etaSkewPoly_X,
    C_mul_X_pow_eq_monomial]
@[simp] theorem coeff_etaSkewPoly (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (n : ℕ) :
    (etaSkewPoly Θ p).coeff n = IdempRing.eta (p.coeff n) := by
  induction p using TauCeti.OreExtension.induction_on with | zero => simp | add m a p _ _ ih =>
    simp only [map_add, coeff_add, etaSkewPoly_monomial, coeff_monomial, ih]; split_ifs <;> rfl

/-- First idempotent component ring homomorphism, coinciding with `etaSkewPoly Θ`. -/
def fstSkewPoly (Θ : R →+* R) :
    SkewPoly (IdempRing R) (IdempRing.liftEnd Θ) →+* SkewPoly R Θ := etaSkewPoly Θ
@[simp] theorem fstSkewPoly_C (Θ : R →+* R) (s : IdempRing R) :
    fstSkewPoly Θ (C s) = C s.fst := etaSkewPoly_C Θ s
@[simp] theorem fstSkewPoly_X (Θ : R →+* R) : fstSkewPoly Θ X = X := etaSkewPoly_X Θ
@[simp] theorem coeff_fstSkewPoly (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (n : ℕ) :
    (fstSkewPoly Θ p).coeff n = (p.coeff n).fst := coeff_etaSkewPoly Θ p n

/-- Second idempotent component ring homomorphism induced by `IdempRing.idempSndHom`. -/
def idempSndSkewPoly (Θ : R →+* R) :
    SkewPoly (IdempRing R) (IdempRing.liftEnd Θ) →+* SkewPoly R Θ :=
  TauCeti.OreExtension.lift (CRingHom.comp IdempRing.idempSndHom) X fun s ↦ by
    simp [SigmaDerivation.coe_zero, X_mul_C_skew, RingHom.toNatAlgHom_apply]
@[simp] theorem idempSndSkewPoly_C (Θ : R →+* R) (s : IdempRing R) :
    idempSndSkewPoly Θ (C s) = C s.idempSnd := by simp [idempSndSkewPoly]
@[simp] theorem idempSndSkewPoly_X (Θ : R →+* R) : idempSndSkewPoly Θ X = X := by
  simp [idempSndSkewPoly]
@[simp] theorem idempSndSkewPoly_monomial (Θ : R →+* R) (n : ℕ) (s : IdempRing R) :
    idempSndSkewPoly Θ (monomial n s) = monomial n s.idempSnd := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, idempSndSkewPoly_C, idempSndSkewPoly_X,
    C_mul_X_pow_eq_monomial]
@[simp] theorem coeff_idempSndSkewPoly (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (n : ℕ) :
    (idempSndSkewPoly Θ p).coeff n = (p.coeff n).idempSnd := by
  induction p using TauCeti.OreExtension.induction_on with | zero => simp | add m a p _ _ ih =>
    simp only [map_add, coeff_add, idempSndSkewPoly_monomial, coeff_monomial, ih]
    split_ifs <;> simp [IdempRing.idempSnd_def]; ring

/-- Canonical ring section `SkewPoly R Θ →+* SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)`
induced by `IdempRing.ofBase`. -/
def ofBaseSkewPoly (Θ : R →+* R) : SkewPoly R Θ →+* SkewPoly (IdempRing R) (IdempRing.liftEnd Θ) :=
  TauCeti.OreExtension.lift (CRingHom.comp IdempRing.ofBase) X fun a ↦ by
    simp only [RingHom.comp_apply, CRingHom_eq_C, SigmaDerivation.coe_zero, Pi.zero_apply,
      map_zero, add_zero, X_mul_C_skew, RingHom.toNatAlgHom_apply]
    congr 2; ext <;> simp
@[simp] theorem ofBaseSkewPoly_C (Θ : R →+* R) (a : R) :
    ofBaseSkewPoly Θ (C a) = C (IdempRing.ofBase a) := by simp [ofBaseSkewPoly]
@[simp] theorem ofBaseSkewPoly_X (Θ : R →+* R) : ofBaseSkewPoly Θ X = X := by simp [ofBaseSkewPoly]
@[simp] theorem ofBaseSkewPoly_monomial (Θ : R →+* R) (n : ℕ) (a : R) :
    ofBaseSkewPoly Θ (monomial n a) = monomial n (IdempRing.ofBase a) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ofBaseSkewPoly_C, ofBaseSkewPoly_X,
    C_mul_X_pow_eq_monomial]
@[simp] theorem coeff_ofBaseSkewPoly (Θ : R →+* R) (p : SkewPoly R Θ) (n : ℕ) :
    (ofBaseSkewPoly Θ p).coeff n = IdempRing.ofBase (p.coeff n) := by
  induction p using TauCeti.OreExtension.induction_on with | zero => simp | add m a p _ _ ih =>
    simp only [map_add, coeff_add, ofBaseSkewPoly_monomial, coeff_monomial, ih]; split_ifs <;> rfl
@[simp] theorem etaSkewPoly_ofBaseSkewPoly (Θ : R →+* R) (p : SkewPoly R Θ) :
    etaSkewPoly Θ (ofBaseSkewPoly Θ p) = p := by apply OreExtension.ext; intro n; simp
@[simp] theorem fstSkewPoly_ofBaseSkewPoly (Θ : R →+* R) (p : SkewPoly R Θ) :
    fstSkewPoly Θ (ofBaseSkewPoly Θ p) = p := etaSkewPoly_ofBaseSkewPoly Θ p
@[simp] theorem idempSndSkewPoly_ofBaseSkewPoly (Θ : R →+* R) (p : SkewPoly R Θ) :
    idempSndSkewPoly Θ (ofBaseSkewPoly Θ p) = p := by
  apply OreExtension.ext; intro n; simp [IdempRing.idempSnd_def]
@[simp] theorem fstSkewPoly_xi1_smul (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) :
    fstSkewPoly Θ ((IdempRing.xi1 : IdempRing R) • p) = fstSkewPoly Θ p := by
  apply OreExtension.ext; intro n; simp
@[simp] theorem fstSkewPoly_xi2_smul (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) :
    fstSkewPoly Θ ((IdempRing.xi2 : IdempRing R) • p) = 0 := by
  apply OreExtension.ext; intro n; simp
@[simp] theorem idempSndSkewPoly_xi1_smul (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) :
    idempSndSkewPoly Θ ((IdempRing.xi1 : IdempRing R) • p) = 0 := by
  apply OreExtension.ext; intro n; simp
@[simp] theorem idempSndSkewPoly_xi2_smul (Θ : R →+* R)
    (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) :
    idempSndSkewPoly Θ ((IdempRing.xi2 : IdempRing R) • p) = idempSndSkewPoly Θ p := by
  apply OreExtension.ext; intro n; simp

/-- Every skew polynomial over `IdempRing R` decomposes in idempotent form as
`xi1 • ofBaseSkewPoly Θ (fstSkewPoly Θ p) + xi2 • ofBaseSkewPoly Θ (idempSndSkewPoly Θ p)`. -/
theorem eq_xi1_add_xi2_skewPoly (Θ : R →+* R) (p : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) :
    p = (IdempRing.xi1 : IdempRing R) • ofBaseSkewPoly Θ (fstSkewPoly Θ p) +
      (IdempRing.xi2 : IdempRing R) • ofBaseSkewPoly Θ (idempSndSkewPoly Θ p) := by
  apply OreExtension.ext; intro n; apply IdempRing.ext_idemp <;> simp [IdempRing.idempSnd_def]

theorem skewPoly_idempRing_ext_iff (Θ : R →+* R)
    {p q : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)} :
    p = q ↔ fstSkewPoly Θ p = fstSkewPoly Θ q ∧ idempSndSkewPoly Θ p = idempSndSkewPoly Θ q :=
  ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ by
    rw [eq_xi1_add_xi2_skewPoly Θ p, eq_xi1_add_xi2_skewPoly Θ q, h1, h2]⟩

end IdempRingSkew

/-! ### 2. Componentwise skew cyclicity over $\mathcal{R}$ (Theorem 2.1) -/

section RingSkewCyclic

variable {R : Type*} [CommRing R]

@[simp] theorem skewShift_wordOfIdemp (Θ : R →+* R) {β : ℕ} (v₁ v₂ : Fin β → R) :
    skewShift (IdempRing.liftEnd Θ) β (wordOfIdemp v₁ v₂) =
      wordOfIdemp (skewShift Θ β v₁) (skewShift Θ β v₂) := by
  ext i : 1; simp only [skewShift_apply, wordOfIdemp_apply, IdempRing.liftEnd_ofIdemp]

/-- **Theorem 2.1** (Section 2, line 137, component form): `ringCodeFromComps C₁ C₂` is skew cyclic
with respect to `IdempRing.liftEnd Θ` if and only if `C₁` and `C₂` are skew cyclic with respect to
`Θ`. -/
theorem isSkewCyclicCode_ringCodeFromComps_iff (Θ : R →+* R) {β : ℕ}
    (C₁ C₂ : LinearCode R (Fin β)) :
    IsSkewCyclicCode (IdempRing.liftEnd Θ) (ringCodeFromComps C₁ C₂) ↔
      IsSkewCyclicCode Θ C₁ ∧ IsSkewCyclicCode Θ C₂ := by
  constructor
  · intro hC; refine ⟨fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩
    · have hw := hC (wordOfIdemp v₁ 0) (by simp [hv₁])
      rw [skewShift_wordOfIdemp, wordOfIdemp_mem_ringCodeFromComps_iff] at hw; exact hw.1
    · have hw := hC (wordOfIdemp 0 v₂) (by simp [hv₂])
      rw [skewShift_wordOfIdemp, wordOfIdemp_mem_ringCodeFromComps_iff] at hw; exact hw.2
  · rintro ⟨h₁, h₂⟩ w hw; rw [eq_wordOfIdemp w, wordOfIdemp_mem_ringCodeFromComps_iff] at hw
    rw [eq_wordOfIdemp w, skewShift_wordOfIdemp, wordOfIdemp_mem_ringCodeFromComps_iff]
    exact ⟨h₁ _ hw.1, h₂ _ hw.2⟩

/-- **Theorem 2.1** (Section 2, line 137): a linear code `C` of length `β` over `IdempRing R` is
skew cyclic with respect to `IdempRing.liftEnd Θ` if and only if its component codes
`ringCodeComp1 C` and `ringCodeComp2 C` are skew cyclic with respect to `Θ`. -/
theorem isSkewCyclicCode_idempRing_iff (Θ : R →+* R) {β : ℕ}
    (C : LinearCode (IdempRing R) (Fin β)) :
    IsSkewCyclicCode (IdempRing.liftEnd Θ) C ↔
      IsSkewCyclicCode Θ (ringCodeComp1 C) ∧ IsSkewCyclicCode Θ (ringCodeComp2 C) := by
  conv_lhs => rw [ringCode_eq_ringCodeFromComps C]
  exact isSkewCyclicCode_ringCodeFromComps_iff Θ (ringCodeComp1 C) (ringCodeComp2 C)

end RingSkewCyclic

/-! ### 3. Word–polynomial correspondence and quotient modules -/

section WordPolyBridge

variable {S : Type*} [Semiring S]

/-- Polynomial embedding `(Fin n → S) → SkewPoly S Θ` sending `c` to
`∑ i : Fin n, monomial i (c i)` (Section 2, lines 135, 155). -/
def wordToSkewPoly (Θ : S →+* S) {n : ℕ} (c : Fin n → S) :
    SkewPoly S Θ := ∑ i : Fin n, TauCeti.OreExtension.monomial (i : ℕ) (c i)

/-- Definitional expansion of `wordToSkewPoly`. -/
theorem wordToSkewPoly_def (Θ : S →+* S) {n : ℕ} (c : Fin n → S) :
    wordToSkewPoly Θ c = ∑ i : Fin n, TauCeti.OreExtension.monomial (i : ℕ) (c i) := rfl

/-- Truncation `SkewPoly S Θ → (Fin n → S)` extracting the first `n` left coefficients. -/
def skewPolyToWord (Θ : S →+* S) (n : ℕ) (p : SkewPoly S Θ) :
    Fin n → S := fun i ↦ p.coeff (i : ℕ)

/-- Definitional expansion of `skewPolyToWord`. -/
theorem skewPolyToWord_def (Θ : S →+* S) (n : ℕ) (p : SkewPoly S Θ) :
    skewPolyToWord Θ n p = fun i : Fin n ↦ p.coeff (i : ℕ) := rfl

@[simp] theorem wordToSkewPoly_zero (Θ : S →+* S) {n : ℕ} :
    wordToSkewPoly Θ (0 : Fin n → S) = 0 := by simp [wordToSkewPoly]
@[simp] theorem wordToSkewPoly_add (Θ : S →+* S) {n : ℕ} (c₁ c₂ : Fin n → S) :
    wordToSkewPoly Θ (c₁ + c₂) = wordToSkewPoly Θ c₁ + wordToSkewPoly Θ c₂ := by
  simp [wordToSkewPoly, Finset.sum_add_distrib]
@[simp] theorem wordToSkewPoly_smul (Θ : S →+* S) {n : ℕ} (a : S) (c : Fin n → S) :
    wordToSkewPoly Θ (a • c) = a • wordToSkewPoly Θ c := by
  simp [wordToSkewPoly, Finset.smul_sum, smul_monomial]
@[simp] theorem skewPolyToWord_zero (Θ : S →+* S) (n : ℕ) :
    skewPolyToWord Θ n (0 : SkewPoly S Θ) = 0 := by ext i; simp [skewPolyToWord]
@[simp] theorem skewPolyToWord_add (Θ : S →+* S) (n : ℕ) (p q : SkewPoly S Θ) :
    skewPolyToWord Θ n (p + q) = skewPolyToWord Θ n p + skewPolyToWord Θ n q := by
  ext i; simp [skewPolyToWord]
@[simp] theorem skewPolyToWord_smul (Θ : S →+* S) (n : ℕ) (a : S) (p : SkewPoly S Θ) :
    skewPolyToWord Θ n (a • p) = a • skewPolyToWord Θ n p := by ext i; simp [skewPolyToWord]

/-- `S`-linear map version of `wordToSkewPoly`. -/
def wordToSkewPolyLinearMap (Θ : S →+* S) (n : ℕ) : (Fin n → S) →ₗ[S] SkewPoly S Θ where
  toFun := wordToSkewPoly Θ; map_add' := wordToSkewPoly_add Θ; map_smul' := wordToSkewPoly_smul Θ
/-- `S`-linear map version of `skewPolyToWord`. -/
def skewPolyToWordLinearMap (Θ : S →+* S) (n : ℕ) : SkewPoly S Θ →ₗ[S] (Fin n → S) where
  toFun := skewPolyToWord Θ n; map_add' := skewPolyToWord_add Θ n
  map_smul' := skewPolyToWord_smul Θ n

theorem coeff_wordToSkewPoly_eq_ite (Θ : S →+* S) {n : ℕ} (c : Fin n → S) (k : ℕ) :
    (wordToSkewPoly Θ c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  classical
  rw [wordToSkewPoly, finsetSum_coeff]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi; simp [show (i : ℕ) ≠ k from fun hv ↦ hi (Fin.ext hv)]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact Finset.sum_eq_zero fun i _ ↦ by
      simp [show (i : ℕ) ≠ k from fun hv ↦ h (hv ▸ i.2)]

@[simp, grind =] theorem coeff_wordToSkewPoly (Θ : S →+* S) {n : ℕ} (c : Fin n → S) (i : Fin n) :
    (wordToSkewPoly Θ c).coeff (i : ℕ) = c i := by rw [coeff_wordToSkewPoly_eq_ite]; simp [i.2]
theorem coeff_wordToSkewPoly_of_ge (Θ : S →+* S) {n : ℕ} (c : Fin n → S) {k : ℕ} (hk : n ≤ k) :
    (wordToSkewPoly Θ c).coeff k = 0 := by
  rw [coeff_wordToSkewPoly_eq_ite]; simp [Nat.not_lt.mpr hk]
@[simp, grind =] theorem skewPolyToWord_wordToSkewPoly (Θ : S →+* S) {n : ℕ} (c : Fin n → S) :
    skewPolyToWord Θ n (wordToSkewPoly Θ c) = c := funext fun i ↦ coeff_wordToSkewPoly Θ c i
theorem wordToSkewPoly_injective (Θ : S →+* S) {n : ℕ} :
    Function.Injective (wordToSkewPoly Θ (n := n)) :=
  Function.LeftInverse.injective (skewPolyToWord_wordToSkewPoly Θ)
theorem natDegree_wordToSkewPoly_lt (Θ : S →+* S) {n : ℕ} (hn : 0 < n) (c : Fin n → S) :
    (wordToSkewPoly Θ c).natDegree < n :=
  Nat.lt_of_le_of_lt (natDegree_le_iff.mpr fun _ hk ↦ coeff_wordToSkewPoly_of_ge Θ c (by omega))
    (Nat.sub_lt hn zero_lt_one)
theorem wordToSkewPoly_skewPolyToWord_of_natDegree_lt (Θ : S →+* S) {n : ℕ} {p : SkewPoly S Θ}
    (hp : p.natDegree < n) : wordToSkewPoly Θ (skewPolyToWord Θ n p) = p := by
  apply OreExtension.ext; intro k; rw [coeff_wordToSkewPoly_eq_ite]; split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (Nat.not_lt.mp hk))).symm

end WordPolyBridge

section IdempWordPolyBridge

variable {R : Type*} [CommRing R]

@[simp] theorem fstSkewPoly_wordToSkewPoly (Θ : R →+* R) {n : ℕ} (w : Fin n → IdempRing R) :
    fstSkewPoly Θ (wordToSkewPoly (IdempRing.liftEnd Θ) w) =
      wordToSkewPoly Θ (fun i ↦ (w i).fst) := by
  apply OreExtension.ext; intro k
  rw [coeff_fstSkewPoly, coeff_wordToSkewPoly_eq_ite, coeff_wordToSkewPoly_eq_ite]
  split_ifs <;> rfl
@[simp] theorem idempSndSkewPoly_wordToSkewPoly (Θ : R →+* R) {n : ℕ} (w : Fin n → IdempRing R) :
    idempSndSkewPoly Θ (wordToSkewPoly (IdempRing.liftEnd Θ) w) =
      wordToSkewPoly Θ (fun i ↦ (w i).idempSnd) := by
  apply OreExtension.ext; intro k
  rw [coeff_idempSndSkewPoly, coeff_wordToSkewPoly_eq_ite, coeff_wordToSkewPoly_eq_ite]
  split_ifs <;> simp

end IdempWordPolyBridge

section ShiftAndQuotientPrelim

variable {S : Type*} [Ring S]

/-- Fundamental skew-shift identity: for `n ≠ 0`, `wordToSkewPoly Θ (skewShift Θ n c)` equals
`X * wordToSkewPoly Θ c - C (Θ (c ⟨n - 1, _⟩)) * (X ^ n - 1)`. -/
theorem wordToSkewPoly_skewShift (Θ : S →+* S) {n : ℕ} [NeZero n] (c : Fin n → S) :
    wordToSkewPoly Θ (skewShift Θ n c) =
      X * wordToSkewPoly Θ c -
        C (Θ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * (X ^ n - 1) := by
  have hpos : 0 < n := NeZero.pos n
  set a : S := Θ (c ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩)
  rw [show (X : SkewPoly S Θ) * wordToSkewPoly Θ c - C a * (X ^ n - 1) =
    X * wordToSkewPoly Θ c - monomial n a + C a by
      rw [mul_sub, mul_one, C_mul_X_pow_eq_monomial, sub_sub_eq_add_sub, add_sub_right_comm]]
  apply OreExtension.ext; intro k
  rw [coeff_wordToSkewPoly_eq_ite, coeff_add, coeff_sub, coeff_monomial, coeff_C]
  cases k with
  | zero =>
    have hc0 : coeff ((X : SkewPoly S Θ) * wordToSkewPoly Θ c) 0 = 0 := by
      rw [coeff_X_mul_zero]; rfl
    have hm0 : (if n = 0 then a else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne n)
    simp only [hpos, ↓reduceDIte, hc0, hm0, ↓reduceIte, sub_zero, zero_add]
    rw [skewShift_apply]; congr 2; ext; rw [cyclicShiftPerm_symm_apply_val]
    simp [Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
  | succ m =>
    have hsucc : coeff ((X : SkewPoly S Θ) * wordToSkewPoly Θ c) (m + 1) =
        Θ (coeff (wordToSkewPoly Θ c) m) := by
      rw [coeff_X_mul_succ]; simp [RingHom.toNatAlgHom_apply]
    have hc1 : (if m + 1 = 0 then a else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
    rw [hsucc, coeff_wordToSkewPoly_eq_ite, hc1, add_zero]
    by_cases hm1 : m + 1 < n
    · have hmn : m < n := by omega
      have hne : n ≠ m + 1 := by omega
      simp only [hm1, hmn, hne, ↓reduceDIte, ↓reduceIte, sub_zero]
      rw [skewShift_apply]; congr 2; ext; rw [cyclicShiftPerm_symm_apply_val]; dsimp
      rw [show m + 1 + (n - 1) = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hmn]
    · by_cases hmeq : m + 1 = n
      · have hmn : m < n := by omega
        have heq : n = m + 1 := hmeq.symm
        simp only [heq, ↓reduceIte]
        have hidx : (⟨m, hmn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        simp [hidx, a]
      · have hmn : ¬ m < n := by omega
        have hne : n ≠ m + 1 := fun h ↦ hmeq h.symm
        simp only [hm1, hmn, hne, ↓reduceDIte, ↓reduceIte, map_zero, sub_self]

theorem wordToSkewPoly_skewShift_succ (Θ : S →+* S) {m : ℕ} (c : Fin (m + 1) → S) :
    wordToSkewPoly Θ (skewShift Θ (m + 1) c) =
      X * wordToSkewPoly Θ c - C (Θ (c (Fin.last m))) * (X ^ (m + 1) - 1) := by
  simpa [Fin.last] using wordToSkewPoly_skewShift Θ c

/-- When `Θ^[β] = RingHom.id S`, `X ^ β - 1` commutes with every element of `SkewPoly S Θ`. -/
theorem commute_X_pow_sub_one (Θ : S →+* S) (β : ℕ) (hΘ : Θ^[β] = RingHom.id S)
    (p : SkewPoly S Θ) : Commute (X ^ β - 1 : SkewPoly S Θ) p := by
  induction p using TauCeti.OreExtension.induction_on_mul with
  | C a => rw [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, X_pow_mul_C_skew,
      congrFun hΘ a, RingHom.id_apply]
  | X => rw [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, ← pow_succ, ← pow_succ']
  | add _ _ hp hq => exact Commute.add_right hp hq
  | mul _ _ hp hq => exact Commute.mul_right hp hq

/-- `X ^ β - 1` lies in `Subring.center (SkewPoly S Θ)` whenever `Θ^[β] = RingHom.id S`
(Section 2, line 133). -/
theorem X_pow_sub_one_mem_center (Θ : S →+* S) (β : ℕ) (hΘ : Θ^[β] = RingHom.id S) :
    (X ^ β - 1 : SkewPoly S Θ) ∈ Subring.center (SkewPoly S Θ) :=
  Subring.mem_center_iff.mpr fun p ↦ (commute_X_pow_sub_one Θ β hΘ p).symm

end ShiftAndQuotientPrelim

section SkewQuotDef

/-- The left quotient module `SkewPoly S Θ ⧸ Submodule.span (SkewPoly S Θ) {X ^ n - 1}`
(Section 2, line 133). -/
abbrev SkewQuot (S : Type*) [Ring S] (Θ : S →+* S) (n : ℕ) :=
  SkewPoly S Θ ⧸ Submodule.span (SkewPoly S Θ) ({X ^ n - 1} : Set (SkewPoly S Θ))

end SkewQuotDef

section ShiftAndQuotientCont

variable {S : Type*} [Ring S]

theorem mem_span_X_pow_sub_one_iff (Θ : S →+* S) (n : ℕ) (p : SkewPoly S Θ) :
    p ∈ Submodule.span (SkewPoly S Θ) ({X ^ n - 1} : Set (SkewPoly S Θ)) ↔
      ∃ q : SkewPoly S Θ, q * (X ^ n - 1) = p := Submodule.mem_span_singleton

/-- For `0 < β` and `[Nontrivial S]`, the left ideal `⟨X ^ β - 1⟩` is closed under right
multiplication if and only if `Θ^[β] = RingHom.id S` (Section 2, line 133). -/
theorem isTwoSided_span_X_pow_sub_one_iff [Nontrivial S] (Θ : S →+* S) {β : ℕ} (hβ : 0 < β) :
    (∀ p q : SkewPoly S Θ, p ∈ Submodule.span (SkewPoly S Θ) ({X ^ β - 1} : Set (SkewPoly S Θ)) →
        p * q ∈ Submodule.span (SkewPoly S Θ) ({X ^ β - 1} : Set (SkewPoly S Θ))) ↔
      Θ^[β] = RingHom.id S := by
  constructor
  · intro h; ext a
    obtain ⟨q, hq⟩ := (mem_span_X_pow_sub_one_iff Θ β _).mp
      (h (X ^ β - 1) (C a) (Submodule.subset_span rfl))
    have hmul : (q - C (Θ^[β] a)) * (X ^ β - 1) = C (Θ^[β] a - a) := by
      rw [sub_mul, hq, sub_mul, mul_sub, one_mul, mul_one, X_pow_mul_C_skew, map_sub]; abel
    by_cases hr : q - C (Θ^[β] a) = 0
    · rw [hr, zero_mul] at hmul
      have h0 := congrArg (fun r : SkewPoly S Θ ↦ r.coeff 0) hmul
      simp only [coeff_zero, coeff_C, ↓reduceIte] at h0; exact sub_eq_zero.mp h0.symm
    · have hXdeg : (X ^ β - 1 : SkewPoly S Θ).natDegree = β := by
        refine le_antisymm ((natDegree_add_le (X ^ β) (-1)).trans (max_le (by simp) ?_))
          (le_natDegree_of_ne_zero ?_)
        · rw [show (-1 : SkewPoly S Θ) = C (-1) by rw [← C_one, ← map_neg], natDegree_C]
          exact Nat.zero_le β
        · rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ite_eq_left_iff.mpr (by simp),
            ← C_one, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hβ.ne', sub_zero]
          exact one_ne_zero
      have hXlead : (X ^ β - 1 : SkewPoly S Θ).leadingCoeff = 1 := by
        rw [leadingCoeff_def, hXdeg, coeff_sub, X_pow_eq_monomial, coeff_monomial,
          ite_eq_left_iff.mpr (by simp), ← C_one, coeff_C,
          ite_eq_right_iff.mpr fun h ↦ absurd h hβ.ne', sub_zero]
      have hne : coeff ((q - C (Θ^[β] a)) * (X ^ β - 1)) ((q - C (Θ^[β] a)).natDegree + β) ≠ 0 := by
        have ht := coeff_mul_degree_add_degree (q - C (Θ^[β] a)) (X ^ β - 1)
        rw [hXdeg, hXlead] at ht; simpa [ht] using leadingCoeff_eq_zero.not.mpr hr
      rw [hmul, coeff_C] at hne; split_ifs at hne with hz
      · omega
      · exact (hne rfl).elim
  · intro hΘ p q hp; rw [mem_span_X_pow_sub_one_iff] at hp ⊢; obtain ⟨r, rfl⟩ := hp
    exact ⟨r * q, by rw [mul_assoc r (X ^ β - 1) q, (commute_X_pow_sub_one Θ β hΘ q).eq,
      ← mul_assoc]⟩

/-- Right reduction of `p : SkewPoly S Θ` modulo right multiples `q * (X ^ n - 1)`. -/
def modXSubOne (Θ : S →+* S) (n : ℕ) (p : SkewPoly S Θ) : SkewPoly S Θ :=
  ⟨p.toFinsupp.mapDomain (· % n)⟩
@[simp] theorem modXSubOne_zero (Θ : S →+* S) (n : ℕ) :
    modXSubOne Θ n (0 : SkewPoly S Θ) = 0 := by simp [modXSubOne]
@[simp] theorem modXSubOne_add (Θ : S →+* S) (n : ℕ) (p q : SkewPoly S Θ) :
    modXSubOne Θ n (p + q) = modXSubOne Θ n p + modXSubOne Θ n q := by
  apply toFinsupp_injective; simp [modXSubOne, Finsupp.mapDomain_add]
@[simp] theorem modXSubOne_neg (Θ : S →+* S) (n : ℕ) (p : SkewPoly S Θ) :
    modXSubOne Θ n (-p) = -modXSubOne Θ n p := by
  apply eq_neg_of_add_eq_zero_left; rw [← modXSubOne_add, neg_add_cancel, modXSubOne_zero]
@[simp] theorem modXSubOne_sub (Θ : S →+* S) (n : ℕ) (p q : SkewPoly S Θ) :
    modXSubOne Θ n (p - q) = modXSubOne Θ n p - modXSubOne Θ n q := by simp [sub_eq_add_neg]
@[simp] theorem modXSubOne_smul (Θ : S →+* S) (n : ℕ) (a : S) (p : SkewPoly S Θ) :
    modXSubOne Θ n (a • p) = a • modXSubOne Θ n p := by
  apply toFinsupp_injective; simp [modXSubOne, Finsupp.mapDomain_smul]
@[simp] theorem modXSubOne_monomial (Θ : S →+* S) (n m : ℕ) (a : S) :
    modXSubOne Θ n (monomial m a : SkewPoly S Θ) = monomial (m % n) a := by
  apply toFinsupp_injective; simp [modXSubOne]
/-- `S`-linear map version of `modXSubOne`. -/
def modXSubOneLinearMap (Θ : S →+* S) (n : ℕ) : SkewPoly S Θ →ₗ[S] SkewPoly S Θ where
  toFun := modXSubOne Θ n; map_add' := modXSubOne_add Θ n; map_smul' := modXSubOne_smul Θ n

private theorem monomial_sub_mod_mem_span (Θ : S →+* S) (n k r : ℕ) (a : S) :
    (monomial (n * k + r) a - monomial r a : SkewPoly S Θ) ∈
      Submodule.span (SkewPoly S Θ) ({X ^ n - 1} : Set (SkewPoly S Θ)) := by
  induction k with | zero => simp | succ k ih =>
    have hstep : (monomial (n * (k + 1) + r) a - monomial (n * k + r) a : SkewPoly S Θ) =
        monomial (n * k + r) a * (X ^ n - 1) := by
      rw [mul_sub, mul_one, ← C_mul_X_pow_eq_monomial (n := n * k + r) (a := a), mul_assoc,
        ← pow_add, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]; congr 3; ring
    rw [show (monomial (n * (k + 1) + r) a - monomial r a : SkewPoly S Θ) =
      (monomial (n * (k + 1) + r) a - monomial (n * k + r) a) +
        (monomial (n * k + r) a - monomial r a) by abel, hstep]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ih

theorem sub_modXSubOne_mem_span (Θ : S →+* S) (n : ℕ) (p : SkewPoly S Θ) :
    p - modXSubOne Θ n p ∈ Submodule.span (SkewPoly S Θ) ({X ^ n - 1} : Set (SkewPoly S Θ)) := by
  induction p using TauCeti.OreExtension.induction_on with | zero => simp | add m a p _ _ ih =>
    rw [modXSubOne_add, modXSubOne_monomial,
      show monomial m a + p - (monomial (m % n) a + modXSubOne Θ n p) =
        (monomial m a - monomial (m % n) a) + (p - modXSubOne Θ n p) by abel]
    refine Submodule.add_mem _ ?_ ih
    have hm := monomial_sub_mod_mem_span Θ n (m / n) (m % n) a; rwa [Nat.div_add_mod] at hm

@[simp] theorem modXSubOne_mul_X_pow_sub_one (Θ : S →+* S) (n : ℕ) (q : SkewPoly S Θ) :
    modXSubOne Θ n (q * (X ^ n - 1)) = 0 := by
  induction q using TauCeti.OreExtension.induction_on with | zero => simp | add m a q _ _ ih =>
    rw [add_mul, modXSubOne_add, ih, add_zero, mul_sub, mul_one, ← C_mul_X_pow_eq_monomial,
      mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, modXSubOne_sub,
      modXSubOne_monomial, modXSubOne_monomial, Nat.add_mod_right, sub_self]

theorem modXSubOne_eq_of_sub_mem_span (Θ : S →+* S) (n : ℕ) {p q : SkewPoly S Θ}
    (h : p - q ∈ Submodule.span (SkewPoly S Θ) ({X ^ n - 1} : Set (SkewPoly S Θ))) :
    modXSubOne Θ n p = modXSubOne Θ n q := by
  rw [mem_span_X_pow_sub_one_iff] at h; obtain ⟨r, hr⟩ := h
  have h0 : modXSubOne Θ n (p - q) = 0 := by rw [← hr, modXSubOne_mul_X_pow_sub_one]
  rwa [modXSubOne_sub, sub_eq_zero] at h0

theorem natDegree_modXSubOne_lt (Θ : S →+* S) (n : ℕ) [NeZero n] (p : SkewPoly S Θ) :
    (modXSubOne Θ n p).natDegree < n := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp [NeZero.pos n]
  | add m a p _ _ ih =>
    rw [modXSubOne_add, modXSubOne_monomial]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt ((natDegree_monomial_le (m % n) a).trans_lt (Nat.mod_lt m (NeZero.pos n))) ih)

@[simp] theorem modXSubOne_wordToSkewPoly (Θ : S →+* S) {n : ℕ} (c : Fin n → S) :
    modXSubOne Θ n (wordToSkewPoly Θ c) = wordToSkewPoly Θ c := by
  rw [wordToSkewPoly]
  have hsum : ∀ s : Finset (Fin n),
      modXSubOne Θ n (∑ i ∈ s, (monomial (i : ℕ) (c i) : SkewPoly S Θ)) =
        ∑ i ∈ s, monomial (i : ℕ) (c i) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi, modXSubOne_add, modXSubOne_monomial, Nat.mod_eq_of_lt i.2, ih]
  exact hsum Finset.univ

theorem wordToSkewPoly_skewPolyToWord_modXSubOne (Θ : S →+* S) (n : ℕ) [NeZero n]
    (p : SkewPoly S Θ) :
    wordToSkewPoly Θ (skewPolyToWord Θ n (modXSubOne Θ n p)) = modXSubOne Θ n p :=
  wordToSkewPoly_skewPolyToWord_of_natDegree_lt Θ (natDegree_modXSubOne_lt Θ n p)

/-- Canonical `S`-linear map `(Fin n → S) →ₗ[S] SkewQuot S Θ n`. -/
def wordToSkewQuotLinearMap (Θ : S →+* S) (n : ℕ) : (Fin n → S) →ₗ[S] SkewQuot S Θ n :=
  ((Submodule.span (SkewPoly S Θ) ({X ^ n - 1} : Set (SkewPoly S Θ))).mkQ.restrictScalars S).comp
    (wordToSkewPolyLinearMap Θ n)
@[simp] theorem wordToSkewQuotLinearMap_apply (Θ : S →+* S) (n : ℕ) (c : Fin n → S) :
    wordToSkewQuotLinearMap Θ n c = Submodule.Quotient.mk (wordToSkewPoly Θ c) := rfl

/-- Canonical `S`-linear equivalence `(Fin n → S) ≃ₗ[S] SkewQuot S Θ n` for `n ≠ 0` (Section 2,
line 135). -/
def wordToSkewQuotEquiv (Θ : S →+* S) (n : ℕ) [NeZero n] : (Fin n → S) ≃ₗ[S] SkewQuot S Θ n where
  toLinearMap := wordToSkewQuotLinearMap Θ n
  invFun := Quotient.lift (fun p ↦ skewPolyToWord Θ n (modXSubOne Θ n p)) fun p q h ↦ by
    rw [modXSubOne_eq_of_sub_mem_span Θ n ((Submodule.Quotient.eq _).mp (Quotient.sound h))]
  left_inv c := by
    change skewPolyToWord Θ n (modXSubOne Θ n (wordToSkewPoly Θ c)) = c
    rw [modXSubOne_wordToSkewPoly, skewPolyToWord_wordToSkewPoly]
  right_inv q := Submodule.Quotient.induction_on _ q fun p ↦ by
    change Submodule.Quotient.mk (wordToSkewPoly Θ (skewPolyToWord Θ n (modXSubOne Θ n p))) =
      Submodule.Quotient.mk p
    rw [wordToSkewPoly_skewPolyToWord_modXSubOne, Submodule.Quotient.eq]
    exact neg_mem_iff.mp (by simpa using sub_modXSubOne_mem_span Θ n p)

@[simp] theorem wordToSkewQuotEquiv_apply (Θ : S →+* S) (n : ℕ) [NeZero n] (c : Fin n → S) :
    wordToSkewQuotEquiv Θ n c = Submodule.Quotient.mk (wordToSkewPoly Θ c) := rfl
@[simp] theorem wordToSkewQuotEquiv_symm_mk (Θ : S →+* S) (n : ℕ) [NeZero n] (p : SkewPoly S Θ) :
    (wordToSkewQuotEquiv Θ n).symm (Submodule.Quotient.mk p) =
      skewPolyToWord Θ n (modXSubOne Θ n p) := rfl

theorem X_smul_wordToSkewQuotEquiv (Θ : S →+* S) (n : ℕ) [NeZero n] (c : Fin n → S) :
    (X : SkewPoly S Θ) • wordToSkewQuotEquiv Θ n c =
      wordToSkewQuotEquiv Θ n (skewShift Θ n c) := by
  rw [wordToSkewQuotEquiv_apply, wordToSkewQuotEquiv_apply, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, Submodule.Quotient.eq, wordToSkewPoly_skewShift,
    show X * wordToSkewPoly Θ c - (X * wordToSkewPoly Θ c -
        C (Θ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * (X ^ n - 1)) =
      C (Θ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * (X ^ n - 1) by abel]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end ShiftAndQuotientCont

end Papers.arxiv_2305_10404
