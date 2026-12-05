module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cansu Özdemir, Ilmar Gahramanov, "Algebraic
   Structures Behind the Yang-Baxterization Process", arXiv:2305.03011 (v1),
   https://arxiv.org/abs/2305.03011v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03011.Defs
public import TauCeti.Algebra.TemperleyLieb.Basic
public import PaperLib.Algebra.TemperleyLieb.KauffmanPair
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# n-CB Algebras and Signed BMW Generators

Formalization of the $n = 2$ Temperley--Lieb algebra relations, the unified $n = 3$ signed
Birman--Murakami--Wenzl algebras $\mathrm{BMW}(\varepsilon)$ ($\varepsilon = 1$ for $\mathrm{BMW}'$
and $\varepsilon = -1$ for $\mathrm{BMW}^+$), the $n = 4$ (`4-CB`) and $n = 5$ (`5-CB`) algebra
relations from Pictures 1--5 of the appendix, and concrete rational matrix witnesses.

## Main declarations

* `Papers.arxiv_2305_03011.SatisfiesTLRelations`: $m$-strand Temperley--Lieb relations, with
  bridges to `TauCeti.TemperleyLieb.e`, `TauCeti.IsTemperleyLiebPair`, and
  `TauCeti.TemperleyLieb.lift`.
* `Papers.arxiv_2305_03011.IsSignedBMWGenerators`,
  `Papers.arxiv_2305_03011.IsBMWPrimeGenerators`,
  `Papers.arxiv_2305_03011.IsBMWPlusGenerators`: unified signed $\mathrm{BMW}(\varepsilon)$
  generators and their derived curl, parameter, cubic, skein, mirror, and triple-product
  identities.
* `Papers.arxiv_2305_03011.SatisfiesFourCBSkein`,
  `Papers.arxiv_2305_03011.SatisfiesFourCBRels`,
  `Papers.arxiv_2305_03011.SatisfiesFiveCBAdditional`: the `4-CB` and `5-CB` skein and diagram
  relations, proved to hold for every `IsSignedBMWGenerators`.
* `Papers.arxiv_2305_03011.bmwPrime3x3_isBMWPrime`,
  `Papers.arxiv_2305_03011.bmwPrime5x5_isBMWPrime`,
  `Papers.arxiv_2305_03011.bmwPlus3x3_isBMWPlus`: explicit $\mathbb{Q}$-matrix realizations.

## Source correspondence

* `main.tex:1177-1185`: `SatisfiesTLRelations` (repairing `L1183` typo $E_i E_{i\pm 1} E_i = E_i$).
* `main.tex:1445-1457, 1858-1865`: `IsSignedBMWGenerators`, `IsBMWPrimeGenerators`,
  `IsBMWPlusGenerators`.
* `main.tex:1781-1789, 1997-4582`: `SatisfiesFourCBSkein`, `SatisfiesFourCBRels` (Pictures 1--4),
  `SatisfiesFiveCBAdditional` (Picture 5).
-/

public section

namespace Papers.arxiv_2305_03011

open TauCeti
open scoped BigOperators

/-! ### 1. Temperley-Lieb algebra relations and bridges to TauCeti -/

section TemperleyLiebRels

/-- Defining relations of the $m$-strand Temperley--Lieb algebra for a generator family
$E_0, \dots, E_{m-2}$ with loop parameter $\delta$ (`main.tex:1181-1185`, repairing the
adjacent-absorption typo $E_i E_{i \pm 1} E_i = E_{i \pm 1}$ at `main.tex:1183` to the standard
zigzag relation $E_i E_{i \pm 1} E_i = E_i$). -/
structure SatisfiesTLRelations {K A : Type*} [Semiring K] [Semiring A] [Module K A]
    (m : ℕ) (δ : K) (E : Fin (m - 1) → A) : Prop where
  /-- Disjoint generators commute: $E_i E_j = E_j E_i$ for $|i - j| \ge 2$. -/
  comm : ∀ {i j : Fin (m - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → E i * E j = E j * E i
  /-- Adjacent zigzag absorption: $E_i E_j E_i = E_i$ for $|i - j| = 1$. -/
  adj : ∀ {i j : Fin (m - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → E i * E j * E i = E i
  /-- Quadratic loop relation: $E_i^2 = \delta E_i$. -/
  sq : ∀ i : Fin (m - 1), E i * E i = δ • E i

theorem satisfiesTLRelations_iff {K A : Type*} [Semiring K] [Semiring A] [Module K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} :
    SatisfiesTLRelations m δ E ↔
      (∀ {i j : Fin (m - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → E i * E j = E j * E i) ∧
      (∀ {i j : Fin (m - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → E i * E j * E i = E i) ∧
      (∀ i : Fin (m - 1), E i * E i = δ • E i) :=
  ⟨fun h ↦ ⟨h.comm, h.adj, h.sq⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem SatisfiesTLRelations.adj_succ {K A : Type*} [Semiring K] [Semiring A] [Module K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (h : SatisfiesTLRelations m δ E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E i * E ⟨(i : ℕ) + 1, hi⟩ * E i = E i :=
  h.adj (Or.inl rfl)

theorem SatisfiesTLRelations.adj_pred {K A : Type*} [Semiring K] [Semiring A] [Module K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (h : SatisfiesTLRelations m δ E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * E i * E ⟨(i : ℕ) + 1, hi⟩ = E ⟨(i : ℕ) + 1, hi⟩ :=
  h.adj (Or.inr rfl)

/-- The canonical generators `TauCeti.TemperleyLieb.e` satisfy `SatisfiesTLRelations`. -/
theorem satisfiesTLRelations_temperleyLieb_e {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) :
    SatisfiesTLRelations m δ (TemperleyLieb.e (R := K) (n := m) δ) where
  comm h := (TemperleyLieb.commute_e h).eq
  adj h := TemperleyLieb.e_mul_e_mul_e h
  sq i := TemperleyLieb.e_mul_self i

/-- Three-strand `SatisfiesTLRelations` is equivalent to `TauCeti.IsTemperleyLiebPair`. -/
theorem satisfiesTLRelations_three_iff_isTemperleyLiebPair {K A : Type*} [Semiring K] [Semiring A]
    [Module K A] (δ : K) (e₁ e₂ : A) :
    SatisfiesTLRelations 3 δ ![e₁, e₂] ↔ IsTemperleyLiebPair δ e₁ e₂ := by
  rw [satisfiesTLRelations_iff, isTemperleyLiebPair_iff_mul_self]
  refine ⟨fun ⟨_, hadj, hsq⟩ ↦ ⟨hsq 0, hsq 1, ?_, ?_⟩, fun ⟨hs1, hs2, ha1, ha2⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa using hadj (i := 0) (j := 1) (Or.inl rfl)
  · simpa using hadj (i := 1) (j := 0) (Or.inr rfl)
  · intro i j hij; omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ha1
    · exact ha2
  · intro i; fin_cases i <;> assumption

/-- Universal $K$-algebra homomorphism out of `TauCeti.TemperleyLieb K δ m` induced by a
generator family satisfying `SatisfiesTLRelations`. -/
def algebraHomOfTLRelations {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (h : SatisfiesTLRelations m δ E) :
    TemperleyLieb K δ m →ₐ[K] A :=
  TemperleyLieb.lift E h.sq h.adj h.comm

theorem algebraHomOfTLRelations_def {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (h : SatisfiesTLRelations m δ E) :
    algebraHomOfTLRelations h = TemperleyLieb.lift E h.sq h.adj h.comm := by rfl

@[simp]
theorem algebraHomOfTLRelations_e {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (h : SatisfiesTLRelations m δ E) (i : Fin (m - 1)) :
    algebraHomOfTLRelations h (TemperleyLieb.e δ i) = E i := by
  rw [algebraHomOfTLRelations_def, TemperleyLieb.lift_e]

end TemperleyLiebRels

/-! ### 2. 4-CB skein predicate and unified signed BMW(ε) algebra -/

section SignedBMW

/-- Four-term `4-CB` skein relation $G^2 = \alpha + \beta E + \gamma G + \delta G^{-1}$
(`main.tex:1786`). -/
def SatisfiesFourCBSkein {K A : Type*} [Ring K] [Ring A] [Module K A]
    (α β γ δ : K) (G GInv E : A) : Prop :=
  G * G = α • (1 : A) + β • E + γ • G + δ • GInv

theorem satisfiesFourCBSkein_def {K A : Type*} [Ring K] [Ring A] [Module K A]
    (α β γ δ : K) (G GInv E : A) :
    SatisfiesFourCBSkein α β γ δ G GInv E =
      (G * G = α • (1 : A) + β • E + γ • G + δ • GInv) := by rfl

@[simp]
theorem satisfiesFourCBSkein_iff {K A : Type*} [Ring K] [Ring A] [Module K A]
    (α β γ δ : K) (G GInv E : A) :
    SatisfiesFourCBSkein α β γ δ G GInv E ↔
      G * G = α • (1 : A) + β • E + γ • G + δ • GInv := by
  rw [satisfiesFourCBSkein_def]

/-- Unified signed $\mathrm{BMW}(\varepsilon)$ presentation ($\varepsilon^2 = 1$; `ε = 1` gives
$\mathrm{BMW}'$ from `main.tex:1445-1457`, and `ε = -1` gives $\mathrm{BMW}^+$ from
`main.tex:1858-1865`). -/
structure IsSignedBMWGenerators {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (m : ℕ) (ε mParam delta : K) (l : Kˣ)
    (G : Fin (m - 1) → Aˣ) (E : Fin (m - 1) → A) : Prop where
  /-- Sign parameter satisfies $\varepsilon^2 = 1$. -/
  eps_sq : ε ^ 2 = 1
  /-- Braid-group relations: far commutation and adjacent Artin braid relation. -/
  braid : ∀ {i j : Fin (m - 1)},
    ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → (G i : A) * (G j : A) = (G j : A) * (G i : A)) ∧
    ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      (G i : A) * (G j : A) * (G i : A) = (G j : A) * (G i : A) * (G j : A))
  /-- Temperley--Lieb relations for $\{E_i\}$ with loop parameter `delta`. -/
  tl : SatisfiesTLRelations m delta E
  /-- Signed skein relation $G_i^{-1} - \varepsilon G_i = m(E_i - \varepsilon \cdot 1)$. -/
  skein : ∀ i : Fin (m - 1),
    (((G i)⁻¹ : Aˣ) : A) - ε • (G i : A) = mParam • (E i - ε • (1 : A))
  /-- Left braid absorption: $G_{i+1} G_i E_{i+1} = E_i E_{i+1}$. -/
  braid_absorb_left : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ =
      E i * E ⟨(i : ℕ) + 1, hi⟩
  /-- Right braid absorption: $E_i G_{i+1} G_i = E_i E_{i+1}$. -/
  braid_absorb_right : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) * (G i : A) = E i * E ⟨(i : ℕ) + 1, hi⟩
  /-- Conjugation swap: $G_{i+1} E_i G_{i+1} = G_i^{-1} E_{i+1} G_i^{-1}$. -/
  conj_swap : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) =
      (((G i)⁻¹ : Aˣ) : A) * E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A)
  /-- Cup absorption: $G_{i+1} E_i E_{i+1} = G_i^{-1} E_{i+1}$. -/
  cup_absorb : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i * E ⟨(i : ℕ) + 1, hi⟩ =
      (((G i)⁻¹ : Aˣ) : A) * E ⟨(i : ℕ) + 1, hi⟩
  /-- Left curl framing: $G_i E_i = l^{-1} E_i$. -/
  curl_left : ∀ i : Fin (m - 1), (G i : A) * E i = ((l⁻¹ : Kˣ) : K) • E i
  /-- Right curl framing: $E_i G_i = l^{-1} E_i$. -/
  curl_right : ∀ i : Fin (m - 1), E i * (G i : A) = ((l⁻¹ : Kˣ) : K) • E i
  /-- Sandwich framing: $E_i G_{i+1} E_i = l E_i$. -/
  sandwich : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i = (l : K) • E i

/-- $\mathrm{BMW}'$ generators (`ε = 1`, `main.tex:1445-1457`). -/
def IsBMWPrimeGenerators {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (m : ℕ) (mParam delta : K) (l : Kˣ) (G : Fin (m - 1) → Aˣ) (E : Fin (m - 1) → A) : Prop :=
  IsSignedBMWGenerators m 1 mParam delta l G E

theorem isBMWPrimeGenerators_def {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (m : ℕ) (mParam delta : K) (l : Kˣ) (G : Fin (m - 1) → Aˣ) (E : Fin (m - 1) → A) :
    IsBMWPrimeGenerators m mParam delta l G E =
      IsSignedBMWGenerators m 1 mParam delta l G E := by rfl

@[simp]
theorem isBMWPrimeGenerators_iff {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {mParam delta : K} {l : Kˣ} {G : Fin (m - 1) → Aˣ} {E : Fin (m - 1) → A} :
    IsBMWPrimeGenerators m mParam delta l G E ↔
      IsSignedBMWGenerators m 1 mParam delta l G E := by
  rw [isBMWPrimeGenerators_def]

/-- $\mathrm{BMW}^+$ generators (`ε = -1`, `main.tex:1858-1865`). -/
def IsBMWPlusGenerators {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (m : ℕ) (mParam delta : K) (l : Kˣ) (G : Fin (m - 1) → Aˣ) (E : Fin (m - 1) → A) : Prop :=
  IsSignedBMWGenerators m (-1) mParam delta l G E

theorem isBMWPlusGenerators_def {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (m : ℕ) (mParam delta : K) (l : Kˣ) (G : Fin (m - 1) → Aˣ) (E : Fin (m - 1) → A) :
    IsBMWPlusGenerators m mParam delta l G E =
      IsSignedBMWGenerators m (-1) mParam delta l G E := by rfl

@[simp]
theorem isBMWPlusGenerators_iff {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {mParam delta : K} {l : Kˣ} {G : Fin (m - 1) → Aˣ} {E : Fin (m - 1) → A} :
    IsBMWPlusGenerators m mParam delta l G E ↔
      IsSignedBMWGenerators m (-1) mParam delta l G E := by
  rw [isBMWPlusGenerators_def]

namespace IsSignedBMWGenerators

section Derived

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
variable {m : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (m - 1) → Aˣ} {E : Fin (m - 1) → A}

private theorem unit_mul_inv (u : Aˣ) : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 :=
  u.mul_inv

private theorem unit_inv_mul (u : Aˣ) : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 :=
  u.inv_mul

private theorem unit_mul_inv_cancel_left (u : Aˣ) (x : A) :
    (u : A) * (((u⁻¹ : Aˣ) : A) * x) = x := by
  rw [← mul_assoc, unit_mul_inv, one_mul]

private theorem inv_unit_mul_cancel_left (u : Aˣ) (x : A) :
    ((u⁻¹ : Aˣ) : A) * ((u : A) * x) = x := by
  rw [← mul_assoc, unit_inv_mul, one_mul]

theorem braid_comm (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i j : Fin (m - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (G i : A) * (G j : A) = (G j : A) * (G i : A) :=
  (h.braid).1 hij

theorem braid_adj (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (G i : A) * (G j : A) * (G i : A) = (G j : A) * (G i : A) * (G j : A) :=
  (h.braid).2 hij

theorem braid_succ (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * (G i : A) * (G ⟨(i : ℕ) + 1, hi⟩ : A) =
      (G i : A) * (G ⟨(i : ℕ) + 1, hi⟩ : A) * (G i : A) :=
  h.braid_adj (Or.inr rfl)

theorem inv_curl_left (h : IsSignedBMWGenerators m ε mParam delta l G E) (i : Fin (m - 1)) :
    (((G i)⁻¹ : Aˣ) : A) * E i = (l : K) • E i := by
  have hl := congrArg (fun x ↦ (((G i)⁻¹ : Aˣ) : A) * ((l : K) • x)) (h.curl_left i)
  rw [mul_smul_comm, ← mul_assoc, unit_inv_mul, one_mul, smul_smul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_smul] at hl
  exact hl.symm

theorem inv_curl_right (h : IsSignedBMWGenerators m ε mParam delta l G E) (i : Fin (m - 1)) :
    E i * (((G i)⁻¹ : Aˣ) : A) = (l : K) • E i := by
  have hl := congrArg (fun x ↦ ((l : K) • x) * (((G i)⁻¹ : Aˣ) : A)) (h.curl_right i)
  rw [smul_mul_assoc, mul_assoc, unit_mul_inv, mul_one, smul_smul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_smul] at hl
  exact hl.symm

theorem param_eq_of_E (h : IsSignedBMWGenerators m ε mParam delta l G E) (i : Fin (m - 1)) :
    ((l : K) - ε * ((l⁻¹ : Kˣ) : K)) • E i = (mParam * (delta - ε)) • E i := by
  have hs := congrArg (· * E i) (h.skein i)
  simp only [sub_mul, smul_mul_assoc, one_mul, h.inv_curl_left i, h.curl_left i,
    h.tl.sq i, smul_smul] at hs
  rw [sub_smul, hs, smul_sub, smul_smul, smul_smul, ← sub_smul, ← mul_sub]

theorem skein_inv_eq (h : IsSignedBMWGenerators m ε mParam delta l G E) (i : Fin (m - 1)) :
    (((G i)⁻¹ : Aˣ) : A) = ε • (G i : A) + mParam • E i - (ε * mParam) • (1 : A) := by
  rw [eq_add_of_sub_eq' (h.skein i), smul_sub, smul_smul, mul_comm mParam ε, add_sub_assoc]

theorem skein_eq (h : IsSignedBMWGenerators m ε mParam delta l G E) (i : Fin (m - 1)) :
    (G i : A) = ε • (((G i)⁻¹ : Aˣ) : A) - (ε * mParam) • E i + mParam • (1 : A) := by
  have heps : ε * ε = 1 := by simpa only [sq] using h.eps_sq
  have h0 := congrArg (ε • ·) (h.skein_inv_eq i)
  simp only [smul_sub, smul_add, smul_smul, heps, one_smul, ← mul_assoc] at h0
  rw [h0]; module

theorem fourCBSkein_three_term (h : IsSignedBMWGenerators m ε mParam delta l G E)
    (i : Fin (m - 1)) :
    (G i : A) * (G i : A) =
      ε • (1 : A) - (ε * mParam * ((l⁻¹ : Kˣ) : K)) • E i + mParam • (G i : A) := by
  have heps : ε * ε = 1 := by simpa only [sq] using h.eps_sq
  have hs := congrArg ((G i : A) * ·) (h.skein i)
  simp only [mul_sub, unit_mul_inv, mul_smul_comm, h.curl_left i, mul_one] at hs
  have hsq : ε • ((G i : A) * (G i : A)) =
      (1 : A) - (mParam * ((l⁻¹ : Kˣ) : K)) • E i + (ε * mParam) • (G i : A) := by
    have hs' := congrArg (1 - ·) hs
    simp only [sub_sub_cancel] at hs'
    rw [hs', smul_sub, smul_smul, smul_smul, mul_comm mParam ε]; module
  have hs2 := congrArg (ε • ·) hsq
  simpa only [smul_add, smul_sub, smul_smul, heps, one_smul, ← mul_assoc, one_mul] using hs2

theorem fourCBSkein (h : IsSignedBMWGenerators m ε mParam delta l G E) (i : Fin (m - 1)) :
    SatisfiesFourCBSkein (ε - mParam * ((l⁻¹ : Kˣ) : K)) 0
      (mParam + ((l⁻¹ : Kˣ) : K)) (-(ε * ((l⁻¹ : Kˣ) : K)))
      (G i : A) (((G i)⁻¹ : Aˣ) : A) (E i) := by
  rw [satisfiesFourCBSkein_iff, h.fourCBSkein_three_term i]
  have heps : ε * ε = 1 := by simpa only [sq] using h.eps_sq
  have hmE : mParam • E i = (((G i)⁻¹ : Aˣ) : A) - ε • (G i : A) + (ε * mParam) • (1 : A) := by
    rw [h.skein_inv_eq i]; module
  have hsub : (ε * mParam * ((l⁻¹ : Kˣ) : K)) • E i =
      (ε * ((l⁻¹ : Kˣ) : K)) • (mParam • E i) := by rw [smul_smul]; congr 1; ring
  have h1 : ε * ((l⁻¹ : Kˣ) : K) * ε = ((l⁻¹ : Kˣ) : K) := by
    calc ε * ((l⁻¹ : Kˣ) : K) * ε = (ε * ε) * ((l⁻¹ : Kˣ) : K) := by ring
      _ = ((l⁻¹ : Kˣ) : K) := by rw [heps, one_mul]
  rw [hsub, hmE]
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc]
  rw [h1, mul_comm ((l⁻¹ : Kˣ) : K) mParam]; module

theorem cubic_rel (h : IsSignedBMWGenerators m ε mParam delta l G E)
    (i : Fin (m - 1)) {k1 k2 : K} (hk_add : k1 + k2 = mParam) (hk_mul : k1 * k2 = -ε) :
    ((G i : A) - k1 • (1 : A)) * ((G i : A) - k2 • (1 : A)) *
        ((G i : A) - ((l⁻¹ : Kˣ) : K) • (1 : A)) = 0 ∧
      (G i : A) ^ 2 = (mParam + ((l⁻¹ : Kˣ) : K)) • (G i : A) +
        (ε - mParam * ((l⁻¹ : Kˣ) : K)) • (1 : A) -
        (ε * ((l⁻¹ : Kˣ) : K)) • (((G i)⁻¹ : Aˣ) : A) := by
  constructor
  · have hquad : ((G i : A) - k1 • (1 : A)) * ((G i : A) - k2 • (1 : A)) =
        -(ε * mParam * ((l⁻¹ : Kˣ) : K)) • E i := by
      have hexp : ((G i : A) - k1 • (1 : A)) * ((G i : A) - k2 • (1 : A)) =
          (G i : A) * (G i : A) - (k1 + k2) • (G i : A) + (k1 * k2) • (1 : A) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
      rw [hexp, h.fourCBSkein_three_term i, hk_add, hk_mul]; module
    rw [hquad, smul_mul_assoc, mul_sub, h.curl_right i, mul_smul_comm, mul_one, sub_self,
      smul_zero]
  · have h4 := (satisfiesFourCBSkein_iff _ _ _ _ _ _ _).mp (h.fourCBSkein i)
    rw [sq, h4, zero_smul, add_zero]; module

private theorem G_succ_mul_E_eq (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i = (((G i)⁻¹ : Aˣ) : A) * E ⟨(i : ℕ) + 1, hi⟩ * E i := by
  simpa only [mul_assoc, h.tl.adj_succ hi] using congrArg (· * E i) (h.cup_absorb hi)

theorem braid_absorb_left_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (G i : A) * (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i = E ⟨(i : ℕ) + 1, hi⟩ * E i := by
  rw [mul_assoc, h.G_succ_mul_E_eq hi, ← mul_assoc, ← mul_assoc, unit_mul_inv, one_mul]

private theorem E_mul_G_succ_eq (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) = E i * E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A) := by
  have hc := congrArg (E i * ·) (h.conj_swap hi)
  simp only [← mul_assoc] at hc
  rw [h.sandwich hi, h.inv_curl_right i] at hc
  simpa only [smul_mul_assoc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul] using congrArg (((l⁻¹ : Kˣ) : K) • ·) hc

theorem cup_absorb_right_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) = E i * E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  have hL : E i * (((G i1)⁻¹ : Aˣ) : A) =
      ε • (E i * E i1 * (((G i)⁻¹ : Aˣ) : A)) + mParam • (E i * E i1) - (ε * mParam) • E i := by
    rw [h.skein_inv_eq i1, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_one, h.E_mul_G_succ_eq hi]
  have hR : E i * E i1 * (G i : A) =
      ε • (E i * E i1 * (((G i)⁻¹ : Aˣ) : A)) - (ε * mParam) • E i + mParam • (E i * E i1) := by
    rw [h.skein_eq i, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
      h.tl.adj_succ hi]
  rw [hL, hR]; module

theorem inv_braid_absorb_right (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * (((G i)⁻¹ : Aˣ) : A) =
      E i * E ⟨(i : ℕ) + 1, hi⟩ := by
  rw [h.cup_absorb_right_rev hi, mul_assoc, unit_mul_inv, mul_one]

theorem inv_braid_absorb_left (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * (((G i)⁻¹ : Aˣ) : A) *
        E ⟨(i : ℕ) + 1, hi⟩ = E i * E ⟨(i : ℕ) + 1, hi⟩ := by
  have hc := congrArg ((((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * ·) (h.cup_absorb hi)
  simpa only [← mul_assoc, unit_inv_mul, one_mul] using hc.symm

theorem inv_braid_absorb_eq (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * (((G i)⁻¹ : Aˣ) : A) * E ⟨(i : ℕ) + 1, hi⟩ =
      E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * (((G i)⁻¹ : Aˣ) : A) :=
  (h.inv_braid_absorb_left hi).trans (h.inv_braid_absorb_right hi).symm

theorem inv_braid_absorb_right_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A) * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) =
      E ⟨(i : ℕ) + 1, hi⟩ * E i := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  have h2 : (G i : A) * ((G i1 : A) * E i * (G i1 : A)) * (G i : A) = E i1 := by
    rw [h.conj_swap hi]; simp only [mul_assoc, unit_inv_mul, mul_one, unit_mul_inv_cancel_left]; rfl
  have h3 := congrArg (· * ((((G i)⁻¹ : Aˣ) : A) * (((G i1)⁻¹ : Aˣ) : A))) h2
  simp only [mul_assoc] at h3
  rw [unit_mul_inv_cancel_left, ← mul_assoc (G i1 : A), unit_mul_inv, mul_one] at h3
  dsimp only [i1] at h3
  rw [mul_assoc, ← h3, ← mul_assoc, h.braid_absorb_left_rev hi]

theorem cup_absorb_left (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) =
      E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A) := by
  have hc := congrArg (· * (G ⟨(i : ℕ) + 1, hi⟩ : A)) (h.inv_braid_absorb_right_rev hi)
  rw [mul_assoc, unit_inv_mul, mul_one] at hc; exact hc.symm

private theorem E_succ_mul_E_mul_G_succ_inv (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) =
      E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  have hL : E i1 * E i * (((G i1)⁻¹ : Aˣ) : A) =
      ε • (E i1 * (((G i)⁻¹ : Aˣ) : A)) + mParam • E i1 - (ε * mParam) • (E i1 * E i) := by
    rw [h.skein_inv_eq i1, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_one, h.cup_absorb_left hi, h.tl.adj_pred hi]
  have hR : E i1 * (G i : A) =
      ε • (E i1 * (((G i)⁻¹ : Aˣ) : A)) - (ε * mParam) • (E i1 * E i) + mParam • E i1 := by
    rw [h.skein_eq i, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
  rw [hL, hR]; module

theorem braid_absorb_right_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) * (G ⟨(i : ℕ) + 1, hi⟩ : A) =
      E ⟨(i : ℕ) + 1, hi⟩ * E i := by
  rw [← h.E_succ_mul_E_mul_G_succ_inv hi, mul_assoc, mul_assoc, unit_inv_mul, mul_one]

theorem inv_sandwich_right (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A) * E ⟨(i : ℕ) + 1, hi⟩ =
      ((l⁻¹ : Kˣ) : K) • E ⟨(i : ℕ) + 1, hi⟩ := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  rw [← h.cup_absorb_left hi, mul_assoc _ (G i1 : A), h.curl_left i1, mul_smul_comm,
    h.tl.adj_pred hi]

theorem inv_sandwich_left (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i = ((l⁻¹ : Kˣ) : K) • E i := by
  have heps : ε * ε = 1 := by simpa only [sq] using h.eps_sq
  have hp := congrArg (ε • ·) (h.param_eq_of_E i)
  have hL : ε * ((l : K) - ε * ((l⁻¹ : Kˣ) : K)) = ε * (l : K) - ((l⁻¹ : Kˣ) : K) := by
    calc ε * ((l : K) - ε * ((l⁻¹ : Kˣ) : K))
        = ε * (l : K) - (ε * ε) * ((l⁻¹ : Kˣ) : K) := by ring
      _ = ε * (l : K) - ((l⁻¹ : Kˣ) : K) := by rw [heps, one_mul]
  have hR : ε * (mParam * (delta - ε)) = ε * mParam * delta - mParam := by
    calc ε * (mParam * (delta - ε)) = ε * mParam * delta - (ε * ε) * mParam := by ring
      _ = ε * mParam * delta - mParam := by rw [heps, one_mul]
  simp only [smul_smul, hL, hR] at hp
  have hexp : E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i =
      (ε * (l : K)) • E i - (ε * mParam * delta - mParam) • E i := by
    rw [h.skein_inv_eq ⟨(i : ℕ) + 1, hi⟩]
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, h.sandwich hi, h.tl.adj_succ hi, h.tl.sq i, smul_smul]; module
  rw [hexp, ← hp]; module

theorem sandwich_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ =
      (l : K) • E ⟨(i : ℕ) + 1, hi⟩ := by
  have hp := (h.param_eq_of_E ⟨(i : ℕ) + 1, hi⟩).symm
  have hexp : E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ =
      (ε * ((l⁻¹ : Kˣ) : K)) • E ⟨(i : ℕ) + 1, hi⟩ +
        (mParam * (delta - ε)) • E ⟨(i : ℕ) + 1, hi⟩ := by
    rw [h.skein_eq i]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, h.inv_sandwich_right hi, h.tl.adj_pred hi, h.tl.sq ⟨(i : ℕ) + 1, hi⟩, smul_smul]
    module
  rw [hexp, hp]; module

theorem conj_swap_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) =
      (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i *
        (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  have hmid : (G i1 : A) * ((G i : A) * E i1 * (G i : A)) * (G i1 : A) = E i := by
    calc (G i1 : A) * ((G i : A) * E i1 * (G i : A)) * (G i1 : A)
        = (G i1 : A) * (G i : A) * E i1 * ((G i : A) * (G i1 : A)) := by simp only [mul_assoc]
      _ = (E i * E i1) * ((G i : A) * (G i1 : A)) := by rw [h.braid_absorb_left hi]
      _ = E i * (E i1 * (G i : A) * (G i1 : A)) := by simp only [mul_assoc]
      _ = E i * (E i1 * E i) := by rw [h.braid_absorb_right_rev hi]
      _ = E i := by rw [← mul_assoc, h.tl.adj_succ hi]
  dsimp only [i1] at hmid
  rw [← hmid]; simp only [mul_assoc, unit_mul_inv, mul_one, inv_unit_mul_cancel_left]

theorem cup_absorb_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ * E i = (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i := by
  have hc := congrArg (· * E i) (h.conj_swap_rev hi)
  simp only [mul_assoc, h.curl_left i, h.inv_sandwich_left hi] at hc
  have hc' : ((l⁻¹ : Kˣ) : K) • ((G i : A) * E ⟨(i : ℕ) + 1, hi⟩ * E i) =
      ((l⁻¹ : Kˣ) : K) • ((((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i) := by
    simpa only [mul_smul_comm, mul_assoc] using hc
  simpa only [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_smul] using congrArg ((l : K) • ·) hc'

theorem inv_braid_absorb_left_rev (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (((G i)⁻¹ : Aˣ) : A) * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i =
      E ⟨(i : ℕ) + 1, hi⟩ * E i := by
  have hc := congrArg ((((G i)⁻¹ : Aˣ) : A) * ·) (h.cup_absorb_rev hi)
  simpa only [← mul_assoc, unit_inv_mul, one_mul] using hc.symm

theorem inv_braid_absorb_rev_eq (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A) * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) =
      (((G i)⁻¹ : Aˣ) : A) * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i :=
  (h.inv_braid_absorb_right_rev hi).trans (h.inv_braid_absorb_left_rev hi).symm

theorem conj_swap_mixed_left (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i * (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) =
      (((G i)⁻¹ : Aˣ) : A) * E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  have hab : E i1 * (G i : A) * (G i1 : A) = (G i : A) * (G i1 : A) * E i :=
    (h.braid_absorb_right_rev hi).trans (h.braid_absorb_left_rev hi).symm
  calc (G i1 : A) * E i * (((G i1)⁻¹ : Aˣ) : A)
      = (((G i)⁻¹ : Aˣ) : A) * ((G i : A) * (G i1 : A) * E i) * (((G i1)⁻¹ : Aˣ) : A) := by
          simp only [mul_assoc, inv_unit_mul_cancel_left]
    _ = (((G i)⁻¹ : Aˣ) : A) * E i1 * (G i : A) := by
          rw [← hab]; simp only [mul_assoc, unit_mul_inv, mul_one]

theorem conj_swap_mixed_right (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) =
      (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ * (((G i)⁻¹ : Aˣ) : A) := by
  let i1 : Fin (m - 1) := ⟨(i : ℕ) + 1, hi⟩
  have hab := (h.inv_braid_absorb_rev_eq hi).symm
  calc (((G i1)⁻¹ : Aˣ) : A) * E i * (G i1 : A)
      = (G i : A) * ((((G i)⁻¹ : Aˣ) : A) * (((G i1)⁻¹ : Aˣ) : A) * E i) * (G i1 : A) := by
          simp only [mul_assoc, unit_mul_inv_cancel_left]
    _ = (G i : A) * (E i1 * (((G i)⁻¹ : Aˣ) : A) * (((G i1)⁻¹ : Aˣ) : A)) * (G i1 : A) := by
          rw [hab]
    _ = (G i : A) * E i1 * (((G i)⁻¹ : Aˣ) : A) := by
          simp only [mul_assoc, unit_inv_mul, mul_one]

/-- All Picture 1 braid-sign variants and mixed conjugation identities (`Pic 1_1..1_8`,
`Pic 2_3, 2_4`) derived from `IsSignedBMWGenerators`. -/
theorem inv_braid_variants (h : IsSignedBMWGenerators m ε mParam delta l G E)
    {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) :
    let G0 : A := (G i : A)
    let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let G0i : A := (((G i)⁻¹ : Aˣ) : A)
    let G1i : A := (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A)
    let E0 : A := E i
    let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    (G1 * G0 * G1 = G0 * G1 * G0) ∧
    (G1 * G0 * G1i = G0i * G1 * G0) ∧
    (G1i * G0 * G1 = G0 * G1 * G0i) ∧
    (G1 * G0i * G1i = G0i * G1i * G0) ∧
    (G1i * G0i * G1i = G0i * G1i * G0i) ∧
    (G1i * G0i * G1 = G0 * G1i * G0i) ∧
    (G1i * (1 : A) * G1 = G0 * (1 : A) * G0i) ∧
    (G1 * (1 : A) * G1i = G0i * (1 : A) * G0) ∧
    (G1 * E0 * G1i = G0i * E1 * G0) ∧
    (G1i * E0 * G1 = G0 * E1 * G0i) := by
  dsimp only
  let u0 : Aˣ := G i; let u1 : Aˣ := G ⟨(i : ℕ) + 1, hi⟩
  have hbr : (u1 : A) * (u0 : A) * (u1 : A) = (u0 : A) * (u1 : A) * (u0 : A) := h.braid_succ hi
  have hbrU : u1 * u0 * u1 = u0 * u1 * u0 := Units.ext (by simpa only [Units.val_mul] using hbr)
  have hbr_invU : u1⁻¹ * u0⁻¹ * u1⁻¹ = u0⁻¹ * u1⁻¹ * u0⁻¹ := by
    simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv hbrU
  have hbr_inv : ((u1⁻¹ : Aˣ) : A) * ((u0⁻¹ : Aˣ) : A) * ((u1⁻¹ : Aˣ) : A) =
      ((u0⁻¹ : Aˣ) : A) * ((u1⁻¹ : Aˣ) : A) * ((u0⁻¹ : Aˣ) : A) := by
    simpa only [Units.val_mul] using congrArg Units.val hbr_invU
  refine ⟨hbr, ?_, ?_, ?_, hbr_inv, ?_, ?_, ?_, h.conj_swap_mixed_left hi,
    h.conj_swap_mixed_right hi⟩
  · have hc := congrArg (fun x ↦ ((u0⁻¹ : Aˣ) : A) * x * ((u1⁻¹ : Aˣ) : A)) hbr
    simp only [mul_assoc, unit_mul_inv, mul_one, inv_unit_mul_cancel_left] at hc
    simpa only [mul_assoc] using hc.symm
  · have hc := congrArg (fun x ↦ ((u1⁻¹ : Aˣ) : A) * x * ((u0⁻¹ : Aˣ) : A)) hbr
    simp only [mul_assoc, unit_mul_inv, mul_one, inv_unit_mul_cancel_left] at hc
    simpa only [mul_assoc] using hc.symm
  · have hc := congrArg (fun x ↦ (u1 : A) * x * (u0 : A)) hbr_inv
    simp only [mul_assoc, unit_inv_mul, mul_one, unit_mul_inv_cancel_left] at hc
    simpa only [mul_assoc] using hc.symm
  · have hc := congrArg (fun x ↦ (u0 : A) * x * (u1 : A)) hbr_inv
    simp only [mul_assoc, unit_inv_mul, mul_one, unit_mul_inv_cancel_left] at hc
    simpa only [mul_assoc] using hc.symm
  · simp only [mul_one, unit_inv_mul, unit_mul_inv]
  · simp only [mul_one, unit_inv_mul, unit_mul_inv]

end Derived

end IsSignedBMWGenerators

end SignedBMW

/-! ### 3. 4-CB and 5-CB algebra relations (Pictures 1--5) -/

section FourAndFiveCB

/-- All 37 diagram relations of the `4-CB` algebra from Pictures 1--4 of Appendix 6.1
(`main.tex:1788-1789, 1997-4016`), together with the subalgebra far-commutation and
Temperley--Lieb identities (`comm_G`, `tl`) and the identifications $1_i = 1$ and $b = \delta$
(`main.tex:3092`).

Repairs of the 7 typographical errors in Appendix 6.1 of `main.tex`:
1. `main.tex:3038` (Picture 2): $G_{i+1} G_i E_i \to G_{i+1} G_i E_{i+1}$ (matching TikZ and
   `main.tex:1452`).
2. `main.tex:3066` (Picture 2): $E_{i+1} G_i^{-1} E_{i+1} = l E_{i+1} \to l^{-1} E_{i+1}$.
3. `main.tex:3557` (Picture 3): $E_i G_{i+1}^{-1} E_i = l E_i \to l^{-1} E_i$.
4. `main.tex:3521` (Picture 3): $E_i 1_{i+1} G_i = l E_i \to l^{-1} E_i$.
5. `main.tex:3527` (Picture 3): $E_{i+1} 1_i G_{i+1} = l E_{i+1} \to l^{-1} E_{i+1}$.
6. `main.tex:3545` (Picture 3): $G_i 1_{i+1} E_i = l E_i \to l^{-1} E_i$.
7. `main.tex:3551` (Picture 3): $G_{i+1} 1_i E_{i+1} = l E_{i+1} \to l^{-1} E_{i+1}$.

In Picture 4 (`main.tex:3939-4003`), the boxed elements $k_i, k_{i+1}, s_i, s_{i+1}$ are arbitrary
elements of $A$ and $1_i = 1$. -/
structure SatisfiesFourCBRels {K A : Type*} [Ring K] [Ring A] [Module K A]
    (m : ℕ) (delta : K) (l : Kˣ) (G : Fin (m - 1) → Aˣ) (E : Fin (m - 1) → A) : Prop where
  /-- Disjoint braid generators commute for $|i - j| \ge 2$. -/
  comm_G : ∀ {i j : Fin (m - 1)},
    (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → (G i : A) * (G j : A) = (G j : A) * (G i : A)
  /-- Underlying $m$-strand Temperley--Lieb relations for $\{E_i\}$. -/
  tl : SatisfiesTLRelations m delta E
  /-- The 8 Picture 1 braid-sign and identity-conjugation relations (`main.tex:2467-2514`). -/
  pic1 : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    let G0 : A := (G i : A)
    let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let G0i : A := (((G i)⁻¹ : Aˣ) : A)
    let G1i : A := (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A)
    (G1 * G0 * G1 = G0 * G1 * G0) ∧
    (G1 * G0 * G1i = G0i * G1 * G0) ∧
    (G1i * G0 * G1 = G0 * G1 * G0i) ∧
    (G1 * G0i * G1i = G0i * G1i * G0) ∧
    (G1i * G0i * G1i = G0i * G1i * G0i) ∧
    (G1i * G0i * G1 = G0 * G1i * G0i) ∧
    (G1i * (1 : A) * G1 = G0 * (1 : A) * G0i) ∧
    (G1 * (1 : A) * G1i = G0i * (1 : A) * G0)
  /-- The 10 repaired Picture 2 mixed relations (`main.tex:3036-3094`). -/
  pic2 : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    let G0 : A := (G i : A)
    let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let G0i : A := (((G i)⁻¹ : Aˣ) : A)
    let G1i : A := (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A)
    let E0 : A := E i
    let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    (E0 * E1 * E0 = (1 : A) * E0 * (1 : A)) ∧
    (E0 * (1 : A) * E0 = delta • E0) ∧
    (G1 * E0 * G1i = G0i * E1 * G0) ∧
    (G1i * E0 * G1 = G0 * E1 * G0i) ∧
    (G1 * G0 * E1 = E0 * G1 * G0) ∧
    (G1i * G0i * E1 = E0 * G1i * G0i) ∧
    (E1 * G0i * G1i = G0i * G1i * E0) ∧
    (E1 * G0 * G1 = G0 * G1 * E0) ∧
    (E0 * G1 * E0 = (l : K) • E0) ∧
    (E1 * G0i * E1 = ((l⁻¹ : Kˣ) : K) • E1)
  /-- The 10 repaired Picture 3 framing relations (`main.tex:3507-3565`). -/
  pic3 : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    let G0 : A := (G i : A)
    let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let G0i : A := (((G i)⁻¹ : Aˣ) : A)
    let G1i : A := (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A)
    let E0 : A := E i
    let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    (E0 * G1i * E0 = ((l⁻¹ : Kˣ) : K) • E0) ∧
    (E1 * G0 * E1 = (l : K) • E1) ∧
    (E0 * (1 : A) * G0i = (l : K) • E0) ∧
    (E1 * (1 : A) * G1i = (l : K) • E1) ∧
    (E0 * (1 : A) * G0 = ((l⁻¹ : Kˣ) : K) • E0) ∧
    (E1 * (1 : A) * G1 = ((l⁻¹ : Kˣ) : K) • E1) ∧
    (G0i * (1 : A) * E0 = (l : K) • E0) ∧
    (G1i * (1 : A) * E1 = (l : K) • E1) ∧
    (G0 * (1 : A) * E0 = ((l⁻¹ : Kˣ) : K) • E0) ∧
    (G1 * (1 : A) * E1 = ((l⁻¹ : Kˣ) : K) • E1)
  /-- The 9 Picture 4 identity-placement relations (`main.tex:3923-4001`). -/
  pic4 : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1) (k0 k1 s0 s1 : A),
    let G0 : A := (G i : A)
    let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let G0i : A := (((G i)⁻¹ : Aˣ) : A)
    let G1i : A := (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A)
    (G0 * (1 : A) * G0i = G0i * (1 : A) * G0) ∧
    (G0i * (1 : A) * G0 = G1i * (1 : A) * G1) ∧
    (G1 * (1 : A) * G1i = G1i * (1 : A) * G1) ∧
    (k1 * s0 * (1 : A) = (1 : A) * k1 * s0) ∧
    ((1 : A) * k0 * s1 = k0 * s1 * (1 : A)) ∧
    (k0 * (1 : A) * (1 : A) = (1 : A) * k0 * (1 : A)) ∧
    ((1 : A) * (1 : A) * k0 = (1 : A) * k0 * (1 : A)) ∧
    ((1 : A) * k1 * (1 : A) = (1 : A) * (1 : A) * k1) ∧
    ((1 : A) * k1 * (1 : A) = k1 * (1 : A) * (1 : A))

/-- Every unified signed $\mathrm{BMW}(\varepsilon)$ generator family satisfies all 37 repaired
`4-CB` diagram relations of Pictures 1--4. -/
theorem isSignedBMWGenerators_satisfiesFourCBRels {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {m : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (m - 1) → Aˣ}
    {E : Fin (m - 1) → A} (h : IsSignedBMWGenerators m ε mParam delta l G E) :
    SatisfiesFourCBRels m delta l G E where
  comm_G hij := h.braid_comm hij
  tl := h.tl
  pic1 hi := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := h.inv_braid_variants hi
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  pic2 hi := by
    obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := h.inv_braid_variants hi
    refine ⟨?_, ?_, h9, h10, ?_, h.inv_braid_absorb_eq hi, h.inv_braid_absorb_rev_eq hi, ?_,
      h.sandwich hi, h.inv_sandwich_right hi⟩
    · simp only [mul_one, one_mul, h.tl.adj_succ hi]
    · simp only [mul_one, h.tl.sq]
    · exact (h.braid_absorb_left hi).trans (h.braid_absorb_right hi).symm
    · exact (h.braid_absorb_right_rev hi).trans (h.braid_absorb_left_rev hi).symm
  pic3 {i} hi := by
    dsimp only
    refine ⟨h.inv_sandwich_left hi, h.sandwich_rev hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_one, h.inv_curl_right i]
    · rw [mul_one, h.inv_curl_right ⟨(i : ℕ) + 1, hi⟩]
    · rw [mul_one, h.curl_right i]
    · rw [mul_one, h.curl_right ⟨(i : ℕ) + 1, hi⟩]
    · rw [mul_one, h.inv_curl_left i]
    · rw [mul_one, h.inv_curl_left ⟨(i : ℕ) + 1, hi⟩]
    · rw [mul_one, h.curl_left i]
    · rw [mul_one, h.curl_left ⟨(i : ℕ) + 1, hi⟩]
  pic4 {i} hi k0 k1 s0 s1 := by
    dsimp only
    simp only [mul_one, one_mul, IsSignedBMWGenerators.unit_mul_inv,
      IsSignedBMWGenerators.unit_inv_mul]
    repeat' constructor

/-- The 8 additional `5-CB` diagram relations from Picture 5 of Appendix 6.2
(`main.tex:4535-4579`), repairing the subscript typo $G_{i^{-1}} \to G_i^{-1}$
at `main.tex:4551`. -/
structure SatisfiesFiveCBAdditional {A : Type*} [Ring A] (m : ℕ) (G : Fin (m - 1) → Aˣ)
    (E : Fin (m - 1) → A) : Prop where
  /-- Definition of the square notation $G_i G_i = G_i^2$ (`main.tex:4535-4537`). -/
  sq_def : ∀ i : Fin (m - 1), (G i : A) * (G i : A) = (G i : A) ^ 2
  /-- Remaining 7 Picture 5 higher-order relations (`main.tex:4541-4579`). -/
  rel : ∀ {i : Fin (m - 1)} (hi : (i : ℕ) + 1 < m - 1),
    let G0 : A := (G i : A)
    let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let G0i : A := (((G i)⁻¹ : Aˣ) : A)
    let G1i : A := (((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A)
    let E0 : A := E i
    let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    (G1 ^ 2 * G0 * G1 = G0 * G1 * G0 ^ 2) ∧
    (G0 ^ 2 * G1i * G0i = G1i * G0i * G1 ^ 2) ∧
    (G1i * G0 ^ 2 * G1 = G0 * G1 ^ 2 * G0i) ∧
    (G0 * G1i * E0 = G0 ^ 2 * E1 * E0) ∧
    (E0 * G1i * G0 = E0 * E1 * G0 ^ 2) ∧
    (G0 ^ 2 * G1 * E0 = G0 * E1 * E0) ∧
    (E0 * E1 * G0 = E0 * G1 * G0 ^ 2)

/-- Every unified signed $\mathrm{BMW}(\varepsilon)$ generator family automatically satisfies all 8
additional `5-CB` diagram relations of Picture 5. -/
theorem isSignedBMWGenerators_satisfiesFiveCBAdditional {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {m : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (m - 1) → Aˣ}
    {E : Fin (m - 1) → A} (h : IsSignedBMWGenerators m ε mParam delta l G E) :
    SatisfiesFiveCBAdditional m G E where
  sq_def i := (sq (G i : A)).symm
  rel {i} hi := by
    dsimp only
    obtain ⟨hbr, -, hconj, -, -, hswap_inv, -, -⟩ := h.inv_braid_variants hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sq, mul_assoc _ _ (G i : A), mul_assoc (G ⟨(i : ℕ) + 1, hi⟩ : A), hbr,
        ← mul_assoc (G ⟨(i : ℕ) + 1, hi⟩ : A), ← mul_assoc (G ⟨(i : ℕ) + 1, hi⟩ : A) (G i : A),
        hbr, mul_assoc, mul_assoc, ← sq, ← mul_assoc]
    · rw [sq, mul_assoc (G i : A) (G i : A), mul_assoc (G i : A), ← hswap_inv,
        ← mul_assoc (G i : A), ← mul_assoc (G i : A), ← hswap_inv,
        mul_assoc ((((G ⟨(i : ℕ) + 1, hi⟩)⁻¹ : Aˣ) : A) * (((G i)⁻¹ : Aˣ) : A)), ← sq]
    · have hsq := congrArg (fun x ↦ x * x) hconj
      simp only [mul_assoc] at hsq
      rw [IsSignedBMWGenerators.unit_mul_inv_cancel_left,
        IsSignedBMWGenerators.inv_unit_mul_cancel_left] at hsq
      simpa only [sq, mul_assoc] using hsq
    · rw [mul_assoc, ← h.cup_absorb_rev hi, ← mul_assoc, ← mul_assoc, ← sq]
    · rw [h.cup_absorb_right_rev hi, sq, mul_assoc]
    · rw [sq, mul_assoc (G i : A) (G i : A), mul_assoc (G i : A), h.braid_absorb_left_rev hi,
        ← mul_assoc]
    · rw [← h.braid_absorb_right hi, sq, mul_assoc]

end FourAndFiveCB

/-! ### 4. Concrete rational matrix witnesses -/

section MatrixWitnesses

private theorem isSignedBMWGenerators_three_of_checks {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {ε mParam delta : K} {l : Kˣ} {G0 G1 : Aˣ} {E0 E1 : A}
    (heps : ε ^ 2 = 1)
    (hbraid : (G0 : A) * (G1 : A) * (G0 : A) = (G1 : A) * (G0 : A) * (G1 : A))
    (hEadj0 : E0 * E1 * E0 = E0) (hEadj1 : E1 * E0 * E1 = E1)
    (hEsq0 : E0 * E0 = delta • E0) (hEsq1 : E1 * E1 = delta • E1)
    (hskein0 : (((G0⁻¹ : Aˣ) : A)) - ε • (G0 : A) = mParam • (E0 - ε • (1 : A)))
    (hskein1 : (((G1⁻¹ : Aˣ) : A)) - ε • (G1 : A) = mParam • (E1 - ε • (1 : A)))
    (hbal : (G1 : A) * (G0 : A) * E1 = E0 * E1)
    (hbar : E0 * (G1 : A) * (G0 : A) = E0 * E1)
    (hconj : (G1 : A) * E0 * (G1 : A) = (((G0⁻¹ : Aˣ) : A)) * E1 * (((G0⁻¹ : Aˣ) : A)))
    (hcup : (G1 : A) * E0 * E1 = (((G0⁻¹ : Aˣ) : A)) * E1)
    (hcurlL0 : (G0 : A) * E0 = ((l⁻¹ : Kˣ) : K) • E0)
    (hcurlL1 : (G1 : A) * E1 = ((l⁻¹ : Kˣ) : K) • E1)
    (hcurlR0 : E0 * (G0 : A) = ((l⁻¹ : Kˣ) : K) • E0)
    (hcurlR1 : E1 * (G1 : A) = ((l⁻¹ : Kˣ) : K) • E1)
    (hsand : E0 * (G1 : A) * E0 = (l : K) • E0) :
    IsSignedBMWGenerators 3 ε mParam delta l ![G0, G1] ![E0, E1] where
  eps_sq := heps
  braid := by
    intro i j
    refine ⟨fun hij ↦ by have := i.isLt; have := j.isLt; omega, fun hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact hbraid
    · exact hbraid.symm
    · simp at hij
  tl := by
    refine ⟨fun {i j} hij ↦ by have := i.isLt; have := j.isLt; omega, fun {i j} hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · simp at hij
      · exact hEadj0
      · exact hEadj1
      · simp at hij
    · intro i; fin_cases i <;> [exact hEsq0; exact hEsq1]
  skein i := by fin_cases i <;> [exact hskein0; exact hskein1]
  braid_absorb_left := fun {i} hi ↦ by fin_cases i <;> [exact hbal; simp at hi]
  braid_absorb_right := fun {i} hi ↦ by fin_cases i <;> [exact hbar; simp at hi]
  conj_swap := fun {i} hi ↦ by fin_cases i <;> [exact hconj; simp at hi]
  cup_absorb := fun {i} hi ↦ by fin_cases i <;> [exact hcup; simp at hi]
  curl_left i := by fin_cases i <;> [exact hcurlL0; exact hcurlL1]
  curl_right i := by fin_cases i <;> [exact hcurlR0; exact hcurlR1]
  sandwich := fun {i} hi ↦ by fin_cases i <;> [exact hsand; simp at hi]

private theorem coe_units_map_algHom {K A B : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (u : Aˣ) :
    ((Units.map f.toMonoidHom u : Bˣ) : B) = f (u : A) := rfl

private theorem coe_units_map_algHom_inv {K A B : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (u : Aˣ) :
    (((Units.map f.toMonoidHom u)⁻¹ : Bˣ) : B) = f ((u⁻¹ : Aˣ) : A) := rfl

/-- Functorial pushforward of signed $\mathrm{BMW}(\varepsilon)$ generators along any
$K$-algebra homomorphism $f : A \to_K B$. -/
theorem IsSignedBMWGenerators.map_algHom {K A B : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {m : ℕ} {ε mParam delta : K} {l : Kˣ}
    {G : Fin (m - 1) → Aˣ} {E : Fin (m - 1) → A}
    (h : IsSignedBMWGenerators m ε mParam delta l G E) (f : A →ₐ[K] B) :
    IsSignedBMWGenerators m ε mParam delta l (fun i ↦ Units.map f.toMonoidHom (G i))
      (fun i ↦ f (E i)) where
  eps_sq := h.eps_sq
  braid := fun {i j} ↦ ⟨
    fun hij ↦ by
      simpa only [coe_units_map_algHom, map_mul] using congrArg f (h.braid_comm hij),
    fun hij ↦ by
      simpa only [coe_units_map_algHom, map_mul] using congrArg f (h.braid_adj hij)⟩
  tl := ⟨
    fun hij ↦ by simpa only [map_mul] using congrArg f (h.tl.comm hij),
    fun hij ↦ by simpa only [map_mul] using congrArg f (h.tl.adj hij),
    fun i ↦ by simpa only [map_mul, map_smul] using congrArg f (h.tl.sq i)⟩
  skein i := by
    simpa only [map_sub, map_smul, map_one, coe_units_map_algHom_inv, coe_units_map_algHom] using
      congrArg f (h.skein i)
  braid_absorb_left hi := by
    simpa only [coe_units_map_algHom, map_mul] using congrArg f (h.braid_absorb_left hi)
  braid_absorb_right hi := by
    simpa only [coe_units_map_algHom, map_mul] using congrArg f (h.braid_absorb_right hi)
  conj_swap hi := by
    simpa only [coe_units_map_algHom, coe_units_map_algHom_inv, map_mul] using
      congrArg f (h.conj_swap hi)
  cup_absorb hi := by
    simpa only [coe_units_map_algHom, coe_units_map_algHom_inv, map_mul] using
      congrArg f (h.cup_absorb hi)
  curl_left i := by
    simpa only [coe_units_map_algHom, map_mul, map_smul] using congrArg f (h.curl_left i)
  curl_right i := by
    simpa only [coe_units_map_algHom, map_mul, map_smul] using congrArg f (h.curl_right i)
  sandwich hi := by
    simpa only [coe_units_map_algHom, map_mul, map_smul] using congrArg f (h.sandwich hi)

private theorem fromBlocks_diag_mul {K n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    (A A' : Matrix n₁ n₁ K) (D D' : Matrix n₂ n₂ K) :
    Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A' 0 0 D' =
      Matrix.fromBlocks (A * A') 0 0 (D * D') := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private theorem fromBlocks_diag_sub {K n₁ n₂ : Type*} [CommRing K]
    (A A' : Matrix n₁ n₁ K) (D D' : Matrix n₂ n₂ K) :
    Matrix.fromBlocks A 0 0 D - Matrix.fromBlocks A' 0 0 D' =
      Matrix.fromBlocks (A - A') 0 0 (D - D') := by
  ext (i | i) (j | j) <;> simp

/-- Block-diagonal unit pairing two invertible matrices via `Matrix.fromBlocks`. -/
def blockUnit {K n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (u₁ : (Matrix n₁ n₁ K)ˣ) (u₂ : (Matrix n₂ n₂ K)ˣ) :
    (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) K)ˣ where
  val := Matrix.fromBlocks (u₁ : Matrix n₁ n₁ K) 0 0 (u₂ : Matrix n₂ n₂ K)
  inv := Matrix.fromBlocks ((u₁⁻¹ : _) : Matrix n₁ n₁ K) 0 0 ((u₂⁻¹ : _) : Matrix n₂ n₂ K)
  val_inv := by rw [fromBlocks_diag_mul, u₁.mul_inv, u₂.mul_inv, Matrix.fromBlocks_one]
  inv_val := by rw [fromBlocks_diag_mul, u₁.inv_mul, u₂.inv_mul, Matrix.fromBlocks_one]

@[simp]
theorem coe_blockUnit {K n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (u₁ : (Matrix n₁ n₁ K)ˣ) (u₂ : (Matrix n₂ n₂ K)ˣ) :
    (blockUnit u₁ u₂ : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) K) =
      Matrix.fromBlocks (u₁ : Matrix n₁ n₁ K) 0 0 (u₂ : Matrix n₂ n₂ K) := by rfl

theorem coe_blockUnit_inv {K n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (u₁ : (Matrix n₁ n₁ K)ˣ) (u₂ : (Matrix n₂ n₂ K)ˣ) :
    (((blockUnit u₁ u₂)⁻¹ : (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) K)ˣ) :
        Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) K) =
      Matrix.fromBlocks ((u₁⁻¹ : _) : Matrix n₁ n₁ K) 0 0 ((u₂⁻¹ : _) : Matrix n₂ n₂ K) := by rfl

/-- Block-diagonal direct sum of two signed $\mathrm{BMW}(\varepsilon)$ matrix representations
sharing the same parameters $(\varepsilon, m, \delta, l)$. -/
theorem IsSignedBMWGenerators.fromBlocks {K n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {m : ℕ} {ε mParam delta : K} {l : Kˣ}
    {G₁ : Fin (m - 1) → (Matrix n₁ n₁ K)ˣ} {E₁ : Fin (m - 1) → Matrix n₁ n₁ K}
    {G₂ : Fin (m - 1) → (Matrix n₂ n₂ K)ˣ} {E₂ : Fin (m - 1) → Matrix n₂ n₂ K}
    (h₁ : IsSignedBMWGenerators m ε mParam delta l G₁ E₁)
    (h₂ : IsSignedBMWGenerators m ε mParam delta l G₂ E₂) :
    IsSignedBMWGenerators m ε mParam delta l
      (fun i ↦ blockUnit (G₁ i) (G₂ i))
      (fun i ↦ Matrix.fromBlocks (E₁ i) 0 0 (E₂ i)) where
  eps_sq := h₁.eps_sq
  braid := fun {i j} ↦ ⟨
    fun hij ↦ by
      simp only [coe_blockUnit, fromBlocks_diag_mul, h₁.braid_comm hij, h₂.braid_comm hij],
    fun hij ↦ by
      simp only [coe_blockUnit, fromBlocks_diag_mul, h₁.braid_adj hij, h₂.braid_adj hij]⟩
  tl := ⟨
    fun hij ↦ by simp only [fromBlocks_diag_mul, h₁.tl.comm hij, h₂.tl.comm hij],
    fun hij ↦ by simp only [fromBlocks_diag_mul, h₁.tl.adj hij, h₂.tl.adj hij],
    fun i ↦ by
      simp only [fromBlocks_diag_mul, Matrix.fromBlocks_smul, smul_zero, h₁.tl.sq i, h₂.tl.sq i]⟩
  skein i := by
    simp only [coe_blockUnit_inv, coe_blockUnit, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      smul_zero, fromBlocks_diag_sub, h₁.skein i, h₂.skein i]
  braid_absorb_left hi := by
    simp only [coe_blockUnit, fromBlocks_diag_mul, h₁.braid_absorb_left hi,
      h₂.braid_absorb_left hi]
  braid_absorb_right hi := by
    simp only [coe_blockUnit, fromBlocks_diag_mul, h₁.braid_absorb_right hi,
      h₂.braid_absorb_right hi]
  conj_swap hi := by
    simp only [coe_blockUnit, coe_blockUnit_inv, fromBlocks_diag_mul, h₁.conj_swap hi,
      h₂.conj_swap hi]
  cup_absorb hi := by
    simp only [coe_blockUnit, coe_blockUnit_inv, fromBlocks_diag_mul, h₁.cup_absorb hi,
      h₂.cup_absorb hi]
  curl_left i := by
    simp only [coe_blockUnit, fromBlocks_diag_mul, Matrix.fromBlocks_smul, smul_zero,
      h₁.curl_left i, h₂.curl_left i]
  curl_right i := by
    simp only [coe_blockUnit, fromBlocks_diag_mul, Matrix.fromBlocks_smul, smul_zero,
      h₁.curl_right i, h₂.curl_right i]
  sandwich hi := by
    simp only [coe_blockUnit, fromBlocks_diag_mul, Matrix.fromBlocks_smul, smul_zero,
      h₁.sandwich hi, h₂.sandwich hi]

/-- Framing parameter $l = 3$ for the `3×3` and `5×5` $\mathrm{BMW}'$ rational matrix witnesses
($q = 2$, $m = 3/2$, $\delta = 25/9$). -/
def bmwPrimeL : ℚˣ := Units.mk0 3 (by norm_num)

@[simp] theorem coe_bmwPrimeL : (bmwPrimeL : ℚ) = 3 := by rfl

theorem coe_bmwPrimeL_inv : ((bmwPrimeL⁻¹ : ℚˣ) : ℚ) = 1 / 3 := by
  rw [Units.val_inv_eq_inv_val, coe_bmwPrimeL]; norm_num

/-- First braid generator $G_1$ of the `3×3` $\mathrm{BMW}'$ witness. -/
def bmwPrimeG1 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1 / 3, 2, -1 / 2]

theorem bmwPrimeG1_def : bmwPrimeG1 = Matrix.diagonal ![1 / 3, 2, -1 / 2] := by rfl

/-- First Temperley--Lieb generator $E_1$ of the `3×3` $\mathrm{BMW}'$ witness. -/
def bmwPrimeE1 : Matrix (Fin 3) (Fin 3) ℚ := !![25 / 9, 0, 0; 0, 0, 0; 0, 0, 0]

theorem bmwPrimeE1_def : bmwPrimeE1 = !![25 / 9, 0, 0; 0, 0, 0; 0, 0, 0] := by rfl

/-- Second braid generator $G_2$ of the `3×3` $\mathrm{BMW}'$ witness. -/
def bmwPrimeG2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![27 / 25, 184 / 225, -352 / 225;
     9 / 50, 1 / 150, 11 / 75;
     -18 / 25, 23 / 75, 56 / 75]

theorem bmwPrimeG2_def :
    bmwPrimeG2 = !![27 / 25, 184 / 225, -352 / 225;
       9 / 50, 1 / 150, 11 / 75; -18 / 25, 23 / 75, 56 / 75] := by rfl

/-- Second Temperley--Lieb generator $E_2$ of the `3×3` $\mathrm{BMW}'$ witness. -/
def bmwPrimeE2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![9 / 25, 368 / 225, 176 / 225;
     9 / 25, 368 / 225, 176 / 225;
     9 / 25, 368 / 225, 176 / 225]

theorem bmwPrimeE2_def :
    bmwPrimeE2 = !![9 / 25, 368 / 225, 176 / 225;
       9 / 25, 368 / 225, 176 / 225; 9 / 25, 368 / 225, 176 / 225] := by rfl

/-- Unit wrapper for `bmwPrimeG1`. -/
def bmwPrimeG1Unit : (Matrix (Fin 3) (Fin 3) ℚ)ˣ where
  val := bmwPrimeG1
  inv := Matrix.diagonal ![3, 1 / 2, -2]
  val_inv := by
    rw [bmwPrimeG1_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  inv_val := by
    rw [bmwPrimeG1_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num

/-- Unit wrapper for `bmwPrimeG2`. -/
def bmwPrimeG2Unit : (Matrix (Fin 3) (Fin 3) ℚ)ˣ where
  val := bmwPrimeG2
  inv := bmwPrimeG2 + (3 / 2 : ℚ) • bmwPrimeE2 - (3 / 2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [bmwPrimeG2_def, bmwPrimeE2_def, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [bmwPrimeG2_def, bmwPrimeE2_def, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num

@[simp] theorem coe_bmwPrimeG1Unit :
    (bmwPrimeG1Unit : Matrix (Fin 3) (Fin 3) ℚ) = bmwPrimeG1 := by rfl

theorem coe_bmwPrimeG1Unit_inv :
    ((bmwPrimeG1Unit⁻¹ : (Matrix (Fin 3) (Fin 3) ℚ)ˣ) : Matrix (Fin 3) (Fin 3) ℚ) =
      Matrix.diagonal ![3, 1 / 2, -2] := by rfl

@[simp] theorem coe_bmwPrimeG2Unit :
    (bmwPrimeG2Unit : Matrix (Fin 3) (Fin 3) ℚ) = bmwPrimeG2 := by rfl

theorem coe_bmwPrimeG2Unit_inv :
    ((bmwPrimeG2Unit⁻¹ : (Matrix (Fin 3) (Fin 3) ℚ)ˣ) : Matrix (Fin 3) (Fin 3) ℚ) =
      bmwPrimeG2 + (3 / 2 : ℚ) • bmwPrimeE2 - (3 / 2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  rfl

/-- Pair of unit braid generators for the `3×3` $\mathrm{BMW}'$ witness. -/
def bmwPrimeGUnit : Fin 2 → (Matrix (Fin 3) (Fin 3) ℚ)ˣ := ![bmwPrimeG1Unit, bmwPrimeG2Unit]

/-- Pair of Temperley--Lieb generators for the `3×3` $\mathrm{BMW}'$ witness. -/
def bmwPrimeE : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ := ![bmwPrimeE1, bmwPrimeE2]

theorem bmwPrimeGUnit_def : bmwPrimeGUnit = ![bmwPrimeG1Unit, bmwPrimeG2Unit] := by rfl

theorem bmwPrimeE_def : bmwPrimeE = ![bmwPrimeE1, bmwPrimeE2] := by rfl

/-- The explicit `3×3` rational matrices satisfy `IsBMWPrimeGenerators` with parameters
$m = 3/2$, $\delta = 25/9$, and $l = 3$. -/
theorem bmwPrime3x3_isBMWPrime :
    IsBMWPrimeGenerators 3 (3 / 2 : ℚ) (25 / 9 : ℚ) bmwPrimeL bmwPrimeGUnit bmwPrimeE := by
  rw [isBMWPrimeGenerators_iff, bmwPrimeGUnit_def, bmwPrimeE_def]
  refine isSignedBMWGenerators_three_of_checks (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [coe_bmwPrimeG1Unit, coe_bmwPrimeG1Unit_inv, coe_bmwPrimeG2Unit,
        coe_bmwPrimeG2Unit_inv, coe_bmwPrimeL, coe_bmwPrimeL_inv, bmwPrimeG1_def, bmwPrimeE1_def,
        bmwPrimeG2_def, bmwPrimeE2_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num)

theorem bmwPrime3x3_satisfiesFourCBRels :
    SatisfiesFourCBRels 3 (25 / 9 : ℚ) bmwPrimeL bmwPrimeGUnit bmwPrimeE :=
  isSignedBMWGenerators_satisfiesFourCBRels bmwPrime3x3_isBMWPrime

theorem bmwPrime3x3_satisfiesFiveCBAdditional :
    SatisfiesFiveCBAdditional 3 bmwPrimeGUnit bmwPrimeE :=
  isSignedBMWGenerators_satisfiesFiveCBAdditional bmwPrime3x3_isBMWPrime

/-- Both `bmwPrimeG1` and `bmwPrimeG2` have distinct rational eigenvalues $1/3$, $2$, and $-1/2$
with explicit nonzero eigenvectors. -/
theorem bmwPrime3x3_eigenvalues :
    (1 / 3 : ℚ) ≠ 2 ∧ (1 / 3 : ℚ) ≠ -1 / 2 ∧ (2 : ℚ) ≠ -1 / 2 ∧
    (∃ v₁ v₂ v₃ : Fin 3 → ℚ, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₃ ≠ 0 ∧
      Matrix.mulVec bmwPrimeG1 v₁ = (1 / 3 : ℚ) • v₁ ∧
      Matrix.mulVec bmwPrimeG1 v₂ = (2 : ℚ) • v₂ ∧
      Matrix.mulVec bmwPrimeG1 v₃ = (-1 / 2 : ℚ) • v₃) ∧
    (∃ u₁ u₂ u₃ : Fin 3 → ℚ, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₃ ≠ 0 ∧
      Matrix.mulVec bmwPrimeG2 u₁ = (1 / 3 : ℚ) • u₁ ∧
      Matrix.mulVec bmwPrimeG2 u₂ = (2 : ℚ) • u₂ ∧
      Matrix.mulVec bmwPrimeG2 u₃ = (-1 / 2 : ℚ) • u₃) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
      (ext i; fin_cases i <;>
        simp only [bmwPrimeG1_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply,
          smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> norm_num)
  · refine ⟨![1, 1, 1], ![368, 18, -207], ![176, -99, 126], by decide, by decide, by decide,
        ?_, ?_, ?_⟩ <;>
      (ext i; fin_cases i <;>
        simp only [bmwPrimeG2_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> norm_num)

/-- The matrices $1, G_1, E_1$ of the `3×3` $\mathrm{BMW}'$ witness are $\mathbb{Q}$-linearly
independent. -/
theorem bmwPrime3x3_linearIndependent : LinearIndependent ℚ ![1, bmwPrimeG1, bmwPrimeE1] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h22 := congrFun (congrFun hc 2) 2
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, bmwPrimeG1_def,
    bmwPrimeE1_def, Matrix.diagonal_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul,
    ↓reduceIte] at h00 h11 h22
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  fin_cases i <;> assumption

/-- First `2×2` Hecke $(2, 1)$ matrix generator. -/
def heckeG1 : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 2, 0; 1, 2]

theorem heckeG1_def : heckeG1 = !![-1 / 2, 0; 1, 2] := by rfl

/-- Second `2×2` Hecke $(2, 1)$ matrix generator. -/
def heckeG2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 0, -1 / 2]

theorem heckeG2_def : heckeG2 = !![2, 1; 0, -1 / 2] := by rfl

/-- Unit wrapper for `heckeG1`. -/
def heckeG1Unit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := heckeG1
  inv := heckeG1 - (3 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [heckeG1_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [heckeG1_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- Unit wrapper for `heckeG2`. -/
def heckeG2Unit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := heckeG2
  inv := heckeG2 - (3 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [heckeG2_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [heckeG2_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

@[simp] theorem coe_heckeG1Unit : (heckeG1Unit : Matrix (Fin 2) (Fin 2) ℚ) = heckeG1 := by rfl

theorem coe_heckeG1Unit_inv :
    ((heckeG1Unit⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) =
      heckeG1 - (3 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by rfl

@[simp] theorem coe_heckeG2Unit : (heckeG2Unit : Matrix (Fin 2) (Fin 2) ℚ) = heckeG2 := by rfl

theorem coe_heckeG2Unit_inv :
    ((heckeG2Unit⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) =
      heckeG2 - (3 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by rfl

/-- Pair of unit braid generators for the `2×2` Hecke $(2, 1)$ representation. -/
def heckeGUnit : Fin 2 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ![heckeG1Unit, heckeG2Unit]

theorem heckeGUnit_def : heckeGUnit = ![heckeG1Unit, heckeG2Unit] := by rfl

/-- The `2×2` Hecke $(2, 1)$ representation with $E_1 = E_2 = 0$ satisfies `IsBMWPrimeGenerators`
for any parameters with $m = 3/2$ (in particular $\delta = 25/9$ and $l = 3$). -/
theorem hecke_isBMWPrime :
    IsBMWPrimeGenerators 3 (3 / 2 : ℚ) (25 / 9 : ℚ) bmwPrimeL heckeGUnit ![0, 0] := by
  rw [isBMWPrimeGenerators_iff, heckeGUnit_def]
  apply isSignedBMWGenerators_three_of_checks (by norm_num)
  case hbraid =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [coe_heckeG1Unit, coe_heckeG2Unit, heckeG1_def, heckeG2_def, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  case hskein0 => simp only [coe_heckeG1Unit_inv, coe_heckeG1Unit]; module
  case hskein1 => simp only [coe_heckeG2Unit_inv, coe_heckeG2Unit]; module
  all_goals simp only [mul_zero, zero_mul, smul_zero]

/-- `5×5` block-diagonal $\mathrm{BMW}'$ unit generators combining `bmwPrimeGUnit` (`3×3`) and
`heckeGUnit` (`2×2`) on `Fin 3 ⊕ Fin 2`. -/
def bmwPrime5x5GUnit : Fin 2 → (Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ)ˣ :=
  fun i ↦ blockUnit (bmwPrimeGUnit i) (heckeGUnit i)

/-- `5×5` block-diagonal $\mathrm{BMW}'$ Temperley--Lieb generators on `Fin 3 ⊕ Fin 2`. -/
def bmwPrime5x5E : Fin 2 → Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ :=
  fun i ↦ Matrix.fromBlocks (bmwPrimeE i) 0 0 0

@[simp]
theorem bmwPrime5x5GUnit_apply (i : Fin 2) :
    (bmwPrime5x5GUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) =
      Matrix.fromBlocks (bmwPrimeGUnit i : Matrix (Fin 3) (Fin 3) ℚ) 0 0
        (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ) := by rfl

@[simp]
theorem bmwPrime5x5E_apply (i : Fin 2) :
    bmwPrime5x5E i = Matrix.fromBlocks (bmwPrimeE i) 0 0 (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rfl

/-- The `5×5` block-diagonal rational representation satisfies `IsBMWPrimeGenerators 3 (3/2)
(25/9) 3`, with $E_1 \ne 0$ and $G_1 \ne G_2$ on the $E = 0$ summand. -/
theorem bmwPrime5x5_isBMWPrime :
    IsBMWPrimeGenerators 3 (3 / 2 : ℚ) (25 / 9 : ℚ) bmwPrimeL bmwPrime5x5GUnit bmwPrime5x5E := by
  rw [isBMWPrimeGenerators_iff]
  have h1 := isBMWPrimeGenerators_iff.mp bmwPrime3x3_isBMWPrime
  have h2 := isBMWPrimeGenerators_iff.mp hecke_isBMWPrime
  convert h1.fromBlocks h2 using 1 <;> (funext i; fin_cases i <;> rfl)

/-- Framing parameter $l = 4/5$ for the `3×3` $\mathrm{BMW}^+$ rational matrix witness
($\varepsilon = -1$, $k_1 = 2$, $k_2 = 1/2$, $m = 5/2$, $\delta = -9/50$). -/
def bmwPlusL : ℚˣ := Units.mk0 (4 / 5) (by norm_num)

@[simp] theorem coe_bmwPlusL : (bmwPlusL : ℚ) = 4 / 5 := by rfl

theorem coe_bmwPlusL_inv : ((bmwPlusL⁻¹ : ℚˣ) : ℚ) = 5 / 4 := by
  rw [Units.val_inv_eq_inv_val, coe_bmwPlusL]; norm_num

/-- First braid generator $G_1$ of the `3×3` $\mathrm{BMW}^+$ witness. -/
def bmwPlusG1 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![5 / 4, 2, 1 / 2]

theorem bmwPlusG1_def : bmwPlusG1 = Matrix.diagonal ![5 / 4, 2, 1 / 2] := by rfl

/-- First Temperley--Lieb generator $E_1$ of the `3×3` $\mathrm{BMW}^+$ witness. -/
def bmwPlusE1 : Matrix (Fin 3) (Fin 3) ℚ := !![-9 / 50, 0, 0; 0, 0, 0; 0, 0, 0]

theorem bmwPlusE1_def : bmwPlusE1 = !![-9 / 50, 0, 0; 0, 0, 0; 0, 0, 0] := by rfl

/-- Second braid generator $G_2$ of the `3×3` $\mathrm{BMW}^+$ witness. -/
def bmwPlusG2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-40 / 9, 1517 / 900, 902 / 225;
     -25 / 9, 35 / 36, 55 / 18;
     -100 / 9, 185 / 36, 65 / 9]

theorem bmwPlusG2_def :
    bmwPlusG2 = !![-40 / 9, 1517 / 900, 902 / 225;
       -25 / 9, 35 / 36, 55 / 18; -100 / 9, 185 / 36, 65 / 9] := by rfl

/-- Second Temperley--Lieb generator $E_2$ of the `3×3` $\mathrm{BMW}^+$ witness. -/
def bmwPlusE2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-50 / 9, 1517 / 450, 451 / 225;
     -50 / 9, 1517 / 450, 451 / 225;
     -50 / 9, 1517 / 450, 451 / 225]

theorem bmwPlusE2_def :
    bmwPlusE2 = !![-50 / 9, 1517 / 450, 451 / 225;
       -50 / 9, 1517 / 450, 451 / 225; -50 / 9, 1517 / 450, 451 / 225] := by rfl

/-- Unit wrapper for `bmwPlusG1`. -/
def bmwPlusG1Unit : (Matrix (Fin 3) (Fin 3) ℚ)ˣ where
  val := bmwPlusG1
  inv := Matrix.diagonal ![4 / 5, 1 / 2, 2]
  val_inv := by
    rw [bmwPlusG1_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  inv_val := by
    rw [bmwPlusG1_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp

/-- Unit wrapper for `bmwPlusG2`. -/
def bmwPlusG2Unit : (Matrix (Fin 3) (Fin 3) ℚ)ˣ where
  val := bmwPlusG2
  inv := -bmwPlusG2 + (5 / 2 : ℚ) • bmwPlusE2 + (5 / 2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [bmwPlusG2_def, bmwPlusE2_def, Matrix.mul_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [bmwPlusG2_def, bmwPlusE2_def, Matrix.mul_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num

@[simp] theorem coe_bmwPlusG1Unit :
    (bmwPlusG1Unit : Matrix (Fin 3) (Fin 3) ℚ) = bmwPlusG1 := by rfl

theorem coe_bmwPlusG1Unit_inv :
    ((bmwPlusG1Unit⁻¹ : (Matrix (Fin 3) (Fin 3) ℚ)ˣ) : Matrix (Fin 3) (Fin 3) ℚ) =
      Matrix.diagonal ![4 / 5, 1 / 2, 2] := by rfl

@[simp] theorem coe_bmwPlusG2Unit :
    (bmwPlusG2Unit : Matrix (Fin 3) (Fin 3) ℚ) = bmwPlusG2 := by rfl

theorem coe_bmwPlusG2Unit_inv :
    ((bmwPlusG2Unit⁻¹ : (Matrix (Fin 3) (Fin 3) ℚ)ˣ) : Matrix (Fin 3) (Fin 3) ℚ) =
      -bmwPlusG2 + (5 / 2 : ℚ) • bmwPlusE2 + (5 / 2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  rfl

/-- Pair of unit braid generators for the `3×3` $\mathrm{BMW}^+$ witness. -/
def bmwPlusGUnit : Fin 2 → (Matrix (Fin 3) (Fin 3) ℚ)ˣ := ![bmwPlusG1Unit, bmwPlusG2Unit]

/-- Pair of Temperley--Lieb generators for the `3×3` $\mathrm{BMW}^+$ witness. -/
def bmwPlusE : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ := ![bmwPlusE1, bmwPlusE2]

theorem bmwPlusGUnit_def : bmwPlusGUnit = ![bmwPlusG1Unit, bmwPlusG2Unit] := by rfl

theorem bmwPlusE_def : bmwPlusE = ![bmwPlusE1, bmwPlusE2] := by rfl

/-- The explicit `3×3` rational matrices satisfy `IsBMWPlusGenerators` with parameters
$m = 5/2$, $\delta = -9/50$, and $l = 4/5$ ($\varepsilon = -1$). -/
theorem bmwPlus3x3_isBMWPlus :
    IsBMWPlusGenerators 3 (5 / 2 : ℚ) (-9 / 50 : ℚ) bmwPlusL bmwPlusGUnit bmwPlusE := by
  rw [isBMWPlusGenerators_iff, bmwPlusGUnit_def, bmwPlusE_def]
  refine isSignedBMWGenerators_three_of_checks (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [coe_bmwPlusG1Unit, coe_bmwPlusG1Unit_inv, coe_bmwPlusG2Unit, coe_bmwPlusG2Unit_inv,
        coe_bmwPlusL, coe_bmwPlusL_inv, bmwPlusG1_def, bmwPlusE1_def, bmwPlusG2_def, bmwPlusE2_def,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num)

theorem bmwPlus3x3_satisfiesFourCBRels :
    SatisfiesFourCBRels 3 (-9 / 50 : ℚ) bmwPlusL bmwPlusGUnit bmwPlusE :=
  isSignedBMWGenerators_satisfiesFourCBRels bmwPlus3x3_isBMWPlus

theorem bmwPlus3x3_satisfiesFiveCBAdditional :
    SatisfiesFiveCBAdditional 3 bmwPlusGUnit bmwPlusE :=
  isSignedBMWGenerators_satisfiesFiveCBAdditional bmwPlus3x3_isBMWPlus

end MatrixWitnesses

end Papers.arxiv_2305_03011
