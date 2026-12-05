module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam, Tung
   T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019,
   https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam,
and Tung T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019 (v1),
https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2312_01019/README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.Nat.Squarefree

/-!
# Radical Extensions, Finite Number Rings, and Helper Definitions

Core algebraic carriers and shared helper definitions for Hwang, Jeon, Nam, and Nguyen,
*A Note on Finite Number Rings* (`arXiv:2312.01019v1`).

For a commutative ring `R`, a positive integer `m`, and an element `r : R`, the radical extension
`RadicalExtension R m r` models the ring of formal linear combinations
`∑_{i = 0}^{m - 1} x_i (r^{1/m})^i` with componentwise addition and scalar multiplication and
multiplication governed by the relation `(r^{1/m})^m = r`.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2312_01019`:

- **Radical extension carrier and cardinality**:
  `RadicalExtension`, `RadicalExtension.coeffEquiv`, `RadicalExtension.natCard_eq`,
  `RadicalExtension.card_eq`.
- **Additive, module, basis, and multiplication structure**:
  `RadicalExtension.coeffLinearEquiv`, `RadicalExtension.basis`, `RadicalExtension.basisElem`,
  `RadicalExtension.coeff_mul`, `RadicalExtension.coeff_mul_eq_sum`.
- **Unital ring, algebra, radical generator, and quadratic/cubic constructors**:
  `RadicalExtension.rad`, `RadicalExtension.rad_pow_eq_basisElem`,
  `RadicalExtension.rad_pow_self`, `RadicalExtension.eq_sum_coeff_smul_rad_pow`,
  `RadicalExtension.rad_pow_mul_rad_pow_of_lt`, `RadicalExtension.rad_pow_mul_rad_pow_of_eq`,
  `RadicalExtension.rad_pow_mul_rad_pow_of_gt`, `RadicalExtension.mk2`, `RadicalExtension.mk3`.
- **Quotient isomorphism and functoriality**:
  `RadicalExtension.algEquivAdjoinRoot`, `RadicalExtension.algEquivQuotient`,
  `RadicalExtension.ringEquivQuotient`, `RadicalExtension.mapRingHom`,
  `RadicalExtension.mapRingEquiv`, `RadicalExtension.piRingEquiv`.
- **Finite number ring specializations and shared helpers**:
  `FiniteNumberRing`, `GaussianZMod`, `powMap`, `natRadical`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.01019v1`):

- Section 1 (Introduction, lines 116–135, Eq. `(1)`, and quotient isomorphism):
  `RadicalExtension`, `RadicalExtension.coeff_mul`, `RadicalExtension.rad`,
  `RadicalExtension.rad_pow_mul_rad_pow_of_lt`, `RadicalExtension.rad_pow_mul_rad_pow_of_eq`,
  `RadicalExtension.rad_pow_mul_rad_pow_of_gt`, `RadicalExtension.algEquivQuotient`,
  `RadicalExtension.ringEquivQuotient`, `RadicalExtension.algEquivAdjoinRoot`,
  `FiniteNumberRing`, `GaussianZMod`.
- Section 2 (line 203 CRT isomorphism and Section 2.1–2.2):
  `RadicalExtension.piRingEquiv`, `RadicalExtension.coeff_mul_eq_sum`,
  `RadicalExtension.mk2`, `RadicalExtension.mk3`.
- Section 3 (line 602 `\F_q[\sqrt[m]{r}]`, line 631 `k`-th power map `f^{[k]}`, line 665
  `\mathrm{rad}(a)`): `RadicalExtension`, `powMap`, `natRadical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_01019

open Polynomial

/-- Formal radical extension `R[r^{1/m}]` of a type `R` by an `m`-th root of `r : R`,
represented by its coefficient tuple `x : Fin m → R` for `∑_{i=0}^{m-1} x_i (r^{1/m})^i`. -/
@[ext]
structure RadicalExtension (R : Type*) (m : ℕ) (r : R) where
  /-- Coefficient tuple `(x_0, ..., x_{m-1})` of an element in `RadicalExtension R m r`. -/
  coeff : Fin m → R

namespace RadicalExtension

section Basic

variable {R : Type*} {m : ℕ} {r : R}

/-- Decidable equality on `RadicalExtension R m r` inherited from `R`. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (RadicalExtension R m r) := fun ⟨a⟩ ⟨b⟩ ↦
  match decEq a b with
  | isTrue h => isTrue (congrArg mk h)
  | isFalse h => isFalse fun h' ↦ h (congrArg coeff h')

/-- Canonical equivalence between `RadicalExtension R m r` and `Fin m → R`. -/
def coeffEquiv : RadicalExtension R m r ≃ (Fin m → R) where
  toFun := coeff
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coeffEquiv_apply (a : RadicalExtension R m r) :
    coeffEquiv a = a.coeff := rfl

@[simp]
theorem coeffEquiv_symm_apply (f : Fin m → R) :
    (coeffEquiv (R := R) (m := m) (r := r)).symm f = ⟨f⟩ := rfl

/-- Inhabited instance on `RadicalExtension R m r` inherited from `R`. -/
instance instInhabited [Inhabited R] : Inhabited (RadicalExtension R m r) :=
  ⟨⟨fun _ ↦ default⟩⟩

/-- Finiteness of `RadicalExtension R m r` when `R` is finite. -/
instance instFinite [Finite R] : Finite (RadicalExtension R m r) :=
  Finite.of_equiv (Fin m → R) coeffEquiv.symm

/-- `Fintype` structure on `RadicalExtension R m r` inherited from `R`. -/
instance instFintype [Fintype R] : Fintype (RadicalExtension R m r) :=
  Fintype.ofEquiv (Fin m → R) coeffEquiv.symm

/-- Subsingleton structure on `RadicalExtension R m r` inherited from `R`. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (RadicalExtension R m r) :=
  coeffEquiv.subsingleton

/-- Nontriviality of `RadicalExtension R m r` when `R` is nontrivial and `m ≠ 0`. -/
instance instNontrivial [Nontrivial R] [NeZero m] : Nontrivial (RadicalExtension R m r) :=
  coeffEquiv.nontrivial

/-- Cardinality of `RadicalExtension R m r` equals `(Nat.card R) ^ m`. -/
theorem natCard_eq :
    Nat.card (RadicalExtension R m r) = Nat.card R ^ m := by
  rw [Nat.card_congr (coeffEquiv (R := R) (m := m) (r := r)), Nat.card_fun, Nat.card_fin]

/-- `Fintype.card` of `RadicalExtension R m r` over a `Fintype` base `R` equals `|R| ^ m`. -/
@[simp]
theorem card_eq [Fintype R] :
    Fintype.card (RadicalExtension R m r) = Fintype.card R ^ m := by
  rw [Fintype.card_congr (coeffEquiv (R := R) (m := m) (r := r)), Fintype.card_fun,
    Fintype.card_fin]

end Basic

section CommRingBase

variable {R : Type*} [CommRing R] {m : ℕ} {r : R}

/-- Componentwise zero on `RadicalExtension R m r`. -/
instance instZero : Zero (RadicalExtension R m r) := ⟨⟨0⟩⟩

/-- Componentwise addition on `RadicalExtension R m r`. -/
instance instAdd : Add (RadicalExtension R m r) := ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩

/-- Componentwise negation on `RadicalExtension R m r`. -/
instance instNeg : Neg (RadicalExtension R m r) := ⟨fun a ↦ ⟨-a.coeff⟩⟩

/-- Componentwise subtraction on `RadicalExtension R m r`. -/
instance instSub : Sub (RadicalExtension R m r) := ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩

/-- Componentwise scalar multiplication on `RadicalExtension R m r`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (RadicalExtension R m r) :=
  ⟨fun s a ↦ ⟨fun i ↦ s • a.coeff i⟩⟩

/-- Componentwise `AddCommGroup` structure on `RadicalExtension R m r`. -/
instance instAddCommGroup : AddCommGroup (RadicalExtension R m r) := fast_instance% by
  refine coeffEquiv.injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem coeff_zero (i : Fin m) : (0 : RadicalExtension R m r).coeff i = 0 := rfl

@[simp]
theorem coeff_add (a b : RadicalExtension R m r) (i : Fin m) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl

@[simp]
theorem coeff_neg (a : RadicalExtension R m r) (i : Fin m) :
    (-a).coeff i = -a.coeff i := rfl

@[simp]
theorem coeff_sub (a b : RadicalExtension R m r) (i : Fin m) :
    (a - b).coeff i = a.coeff i - b.coeff i := rfl

@[simp]
theorem coeff_nsmul (n : ℕ) (a : RadicalExtension R m r) (i : Fin m) :
    (n • a).coeff i = n • a.coeff i := rfl

@[simp]
theorem coeff_zsmul (z : ℤ) (a : RadicalExtension R m r) (i : Fin m) :
    (z • a).coeff i = z • a.coeff i := rfl

@[simp]
theorem coeff_smul (c : R) (a : RadicalExtension R m r) (i : Fin m) :
    (c • a).coeff i = c * a.coeff i := rfl

/-- Componentwise `R`-module structure on `RadicalExtension R m r`. -/
instance instModule : Module R (RadicalExtension R m r) where
  one_smul a := by ext i; simp
  mul_smul c₁ c₂ a := by ext i; simp [mul_assoc]
  smul_zero c := by ext i; simp
  smul_add c a b := by ext i; simp [mul_add]
  add_smul c₁ c₂ a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

/-- `R`-linear equivalence between `RadicalExtension R m r` and `Fin m → R`. -/
def coeffLinearEquiv : RadicalExtension R m r ≃ₗ[R] (Fin m → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coeffLinearEquiv_apply (a : RadicalExtension R m r) :
    coeffLinearEquiv a = a.coeff := rfl

@[simp]
theorem coeffLinearEquiv_symm_apply (f : Fin m → R) :
    (coeffLinearEquiv (R := R) (m := m) (r := r)).symm f = ⟨f⟩ := rfl

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → RadicalExtension R m r) (i : Fin m) :
    (∑ k ∈ s, f k).coeff i = ∑ k ∈ s, (f k).coeff i := by
  rw [← coeffLinearEquiv_apply (R := R) (m := m) (r := r), map_sum, Finset.sum_apply]
  rfl

/-- Standard basis element `(r^{1/m})^i` in `RadicalExtension R m r`. -/
def basisElem (i : Fin m) : RadicalExtension R m r :=
  ⟨fun j ↦ if j = i then 1 else 0⟩

@[simp]
theorem coeff_basisElem (i j : Fin m) :
    (basisElem i : RadicalExtension R m r).coeff j = if j = i then 1 else 0 := rfl

/-- Canonical `R`-basis `(1, r^{1/m}, ..., (r^{1/m})^{m-1})` of `RadicalExtension R m r`. -/
noncomputable def basis : Module.Basis (Fin m) R (RadicalExtension R m r) :=
  Module.Basis.ofEquivFun coeffLinearEquiv

/-- Freeness of `RadicalExtension R m r` as an `R`-module. -/
instance instModuleFree : Module.Free R (RadicalExtension R m r) := .of_basis basis

/-- Finiteness of `RadicalExtension R m r` as an `R`-module. -/
instance instModuleFinite : Module.Finite R (RadicalExtension R m r) := .of_basis basis

@[simp]
theorem basis_apply (i : Fin m) :
    (basis (R := R) (m := m) (r := r)) i = basisElem i := by
  ext j
  simp [basis, Pi.single_apply]

@[simp]
theorem basis_repr_apply (a : RadicalExtension R m r) (i : Fin m) :
    (basis.repr a) i = a.coeff i := rfl

/-- Multiplication on `RadicalExtension R m r` determined by `(r^{1/m})^m = r`. -/
instance instMul : Mul (RadicalExtension R m r) where
  mul a b := ⟨fun k ↦ ∑ i : Fin m, ∑ j : Fin m,
    if (i.1 + j.1) % m = k.1 then r ^ ((i.1 + j.1) / m) * a.coeff i * b.coeff j else 0⟩

/-- Explicit product coefficient formula matching `(r^{1/m})^m = r`. -/
theorem coeff_mul (a b : RadicalExtension R m r) (k : Fin m) :
    (a * b).coeff k = ∑ i : Fin m, ∑ j : Fin m,
      if (i.1 + j.1) % m = k.1 then r ^ ((i.1 + j.1) / m) * a.coeff i * b.coeff j else 0 := rfl

/-- Single-sum column formula for multiplication in `RadicalExtension R m r`. -/
theorem coeff_mul_eq_sum (a b : RadicalExtension R m r) (k : Fin m) :
    (a * b).coeff k = ∑ j : Fin m,
      (if h : j.1 ≤ k.1 then a.coeff ⟨k.1 - j.1, by omega⟩ * b.coeff j
       else a.coeff ⟨m + k.1 - j.1, by omega⟩ * r * b.coeff j) := by
  rw [coeff_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjk
  · have hlt : k.1 - j.1 < m := by omega
    rw [Finset.sum_eq_single ⟨k.1 - j.1, hlt⟩]
    · have hsum : (k.1 - j.1) + j.1 = k.1 := by omega
      have hdiv : ((k.1 - j.1) + j.1) / m = 0 := by rw [hsum, Nat.div_eq_of_lt k.isLt]
      have hmod : ((k.1 - j.1) + j.1) % m = k.1 := by rw [hsum, Nat.mod_eq_of_lt k.isLt]
      simp [hdiv, hmod]
    · intro i _ hi
      have hne : (i.1 + j.1) % m ≠ k.1 := by
        intro hmod
        apply hi
        ext
        dsimp only
        rcases Nat.lt_or_ge (i.1 + j.1) m with hltm | hgem
        · rw [Nat.mod_eq_of_lt hltm] at hmod
          omega
        · have hltm' : i.1 + j.1 - m < m := by omega
          have heq : i.1 + j.1 = m + (i.1 + j.1 - m) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hltm'] at hmod
          omega
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hlt : m + k.1 - j.1 < m := by omega
    rw [Finset.sum_eq_single ⟨m + k.1 - j.1, hlt⟩]
    · have hsum : (m + k.1 - j.1) + j.1 = m + k.1 := by omega
      have hdiv : ((m + k.1 - j.1) + j.1) / m = 1 := by
        rw [hsum, Nat.add_div_left _ (by omega), Nat.div_eq_of_lt k.isLt, zero_add]
      have hmod : ((m + k.1 - j.1) + j.1) % m = k.1 := by
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
      simp [hdiv, hmod, mul_comm, mul_assoc]
    · intro i _ hi
      have hne : (i.1 + j.1) % m ≠ k.1 := by
        intro hmod
        apply hi
        ext
        dsimp only
        rcases Nat.lt_or_ge (i.1 + j.1) m with hltm | hgem
        · rw [Nat.mod_eq_of_lt hltm] at hmod
          omega
        · have hltm' : i.1 + j.1 - m < m := by omega
          have heq : i.1 + j.1 = m + (i.1 + j.1 - m) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hltm'] at hmod
          omega
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Multiplicative identity `1` on `RadicalExtension R m r`, with `coeff 0 = 1` and `0` elsewhere.
-/
instance instOne : One (RadicalExtension R m r) where
  one := ⟨fun i ↦ if (i : ℕ) = 0 then 1 else 0⟩

@[simp]
theorem coeff_one (i : Fin m) :
    (1 : RadicalExtension R m r).coeff i = if (i : ℕ) = 0 then 1 else 0 := rfl

private lemma coeff_mul_assoc_left_aux (a b c : RadicalExtension R m r) (k : Fin m) :
    ((a * b) * c).coeff k = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      if (i.1 + j.1 + l.1) % m = k.1 then
        r ^ ((i.1 + j.1 + l.1) / m) * a.coeff i * b.coeff j * c.coeff l
      else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact Fin.elim0 k
  rw [coeff_mul]
  calc ∑ u : Fin m, ∑ l : Fin m,
        (if (u.1 + l.1) % m = k.1 then
          r ^ ((u.1 + l.1) / m) * (a * b).coeff u * c.coeff l else 0)
      = ∑ u : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
          (if (u.1 + l.1) % m = k.1 then
            (if (i.1 + j.1) % m = u.1 then
              r ^ ((u.1 + l.1) / m) * (r ^ ((i.1 + j.1) / m) * a.coeff i * b.coeff j) *
                c.coeff l
            else 0)
          else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with h
          · simp only [coeff_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
          · simp
    _ = ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ u : Fin m,
          (if (u.1 + l.1) % m = k.1 then
            (if (i.1 + j.1) % m = u.1 then
              r ^ ((u.1 + l.1) / m) * (r ^ ((i.1 + j.1) / m) * a.coeff i * b.coeff j) *
                c.coeff l
            else 0)
          else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, ∑ u : Fin m,
          (if (u.1 + l.1) % m = k.1 then
            (if (i.1 + j.1) % m = u.1 then
              r ^ ((u.1 + l.1) / m) * (r ^ ((i.1 + j.1) / m) * a.coeff i * b.coeff j) *
                c.coeff l
            else 0)
          else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          (if (i.1 + j.1 + l.1) % m = k.1 then
            r ^ ((i.1 + j.1 + l.1) / m) * a.coeff i * b.coeff j * c.coeff l
          else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          let u₀ : Fin m := ⟨(i.1 + j.1) % m, Nat.mod_lt _ hmpos⟩
          rw [Finset.sum_eq_single u₀]
          · have hu : (i.1 + j.1) % m = u₀.1 := rfl
            have hmod : (u₀.1 + l.1) % m = (i.1 + j.1 + l.1) % m := by
              rw [← hu, Nat.mod_add_mod]
            have hdiv : (u₀.1 + l.1) / m + (i.1 + j.1) / m = (i.1 + j.1 + l.1) / m := by
              have h1 : m * ((i.1 + j.1) / m) + u₀.1 = i.1 + j.1 := Nat.div_add_mod _ _
              have h2 : i.1 + j.1 + l.1 = (u₀.1 + l.1) + m * ((i.1 + j.1) / m) := by omega
              rw [h2, Nat.add_mul_div_left _ _ hmpos, add_comm]
            simp only [hu, ↓reduceIte, hmod]
            split_ifs
            · calc r ^ ((u₀.1 + l.1) / m) *
                    (r ^ ((i.1 + j.1) / m) * a.coeff i * b.coeff j) * c.coeff l
                  = (r ^ ((u₀.1 + l.1) / m) * r ^ ((i.1 + j.1) / m)) *
                      a.coeff i * b.coeff j * c.coeff l := by ring
                _ = r ^ ((i.1 + j.1 + l.1) / m) * a.coeff i * b.coeff j * c.coeff l := by
                  rw [← pow_add, hdiv]
            · rfl
          · intro u _ hne
            have hne' : (i.1 + j.1) % m ≠ u.1 := fun heq ↦ hne (Fin.ext heq.symm)
            split_ifs <;> simp
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem

private lemma coeff_mul_comm_aux (a b : RadicalExtension R m r) (k : Fin m) :
    (a * b).coeff k = (b * a).coeff k := by
  rw [coeff_mul, coeff_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm i.1 j.1]
  split_ifs
  · ring
  · rfl

private lemma coeff_one_mul_aux (a : RadicalExtension R m r) (k : Fin m) :
    ((1 : RadicalExtension R m r) * a).coeff k = a.coeff k := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact Fin.elim0 k
  rw [coeff_mul, Finset.sum_eq_single ⟨0, hmpos⟩]
  · rw [Finset.sum_eq_single k]
    · simp [Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt]
    · intro j _ hjk
      have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
      simp [Nat.mod_eq_of_lt j.isLt, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Commutative ring structure on `RadicalExtension R m r`. -/
instance instCommRing : CommRing (RadicalExtension R m r) where
  mul_assoc a b c := by
    ext k
    rw [coeff_mul_assoc_left_aux]
    have hcomm : a * (b * c) = (b * c) * a := by
      ext l
      exact coeff_mul_comm_aux a (b * c) l
    rw [hcomm, coeff_mul_assoc_left_aux]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          (if (i.1 + j.1 + l.1) % m = k.1 then
            r ^ ((i.1 + j.1 + l.1) / m) * a.coeff i * b.coeff j * c.coeff l else 0)
        = ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
            (if (i.1 + j.1 + l.1) % m = k.1 then
              r ^ ((i.1 + j.1 + l.1) / m) * a.coeff i * b.coeff j * c.coeff l else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
            (if (j.1 + l.1 + i.1) % m = k.1 then
              r ^ ((j.1 + l.1 + i.1) / m) * b.coeff j * c.coeff l * a.coeff i else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun i _ ↦ ?_
            have hadd : i.1 + j.1 + l.1 = j.1 + l.1 + i.1 := by omega
            rw [hadd]
            split_ifs
            · ring
            · rfl
  one_mul a := by
    ext k
    exact coeff_one_mul_aux a k
  mul_one a := by
    ext k
    rw [coeff_mul_comm_aux, coeff_one_mul_aux]
  mul_comm a b := by
    ext k
    exact coeff_mul_comm_aux a b k
  zero_mul a := by
    ext k
    simp [coeff_mul]
  mul_zero a := by
    ext k
    simp [coeff_mul]
  left_distrib a b c := by
    ext k
    simp only [coeff_mul, coeff_add, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  right_distrib a b c := by
    ext k
    simp only [coeff_mul, coeff_add, add_mul, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  natCast n := ⟨fun i ↦ if (i : ℕ) = 0 then (n : R) else 0⟩
  natCast_zero := by ext i; simp
  natCast_succ n := by
    ext i
    change (if (i : ℕ) = 0 then ((n + 1 : ℕ) : R) else 0) =
      (if (i : ℕ) = 0 then (n : R) else 0) + (if (i : ℕ) = 0 then (1 : R) else 0)
    split_ifs <;> simp
  intCast z := ⟨fun i ↦ if (i : ℕ) = 0 then (z : R) else 0⟩
  intCast_ofNat n := by
    ext i
    change (if (i : ℕ) = 0 then ((n : ℤ) : R) else 0) =
      (if (i : ℕ) = 0 then (n : R) else 0)
    split_ifs <;> simp
  intCast_negSucc n := by
    ext i
    change (if (i : ℕ) = 0 then (Int.negSucc n : R) else 0) =
      -(if (i : ℕ) = 0 then ((n + 1 : ℕ) : R) else 0)
    split_ifs <;> simp

/-- `R`-algebra structure on `RadicalExtension R m r` via embedding `c` in degree `0`. -/
instance instAlgebra : Algebra R (RadicalExtension R m r) where
  algebraMap :=
    { toFun c := ⟨fun i ↦ if (i : ℕ) = 0 then c else 0⟩
      map_one' := rfl
      map_mul' c₁ c₂ := by
        ext k
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact Fin.elim0 k
        rw [coeff_mul, Finset.sum_eq_single ⟨0, hmpos⟩]
        · rw [Finset.sum_eq_single ⟨0, hmpos⟩]
          · simp [eq_comm]
          · intro j _ hj
            have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp [hj0]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro i _ hi
          have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hi0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      map_zero' := by
        ext i
        change (if (i : ℕ) = 0 then (0 : R) else 0) = 0
        split_ifs <;> rfl
      map_add' c₁ c₂ := by
        ext i
        change (if (i : ℕ) = 0 then c₁ + c₂ else 0) =
          (if (i : ℕ) = 0 then c₁ else 0) + (if (i : ℕ) = 0 then c₂ else 0)
        split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' c a := by
    ext k
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact Fin.elim0 k
    change c * a.coeff k =
      ((⟨fun i ↦ if (i : ℕ) = 0 then c else 0⟩ : RadicalExtension R m r) * a).coeff k
    rw [coeff_mul, Finset.sum_eq_single ⟨0, hmpos⟩]
    · rw [Finset.sum_eq_single k]
      · simp [Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt]
      · intro j _ hjk
        have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        simp [Nat.mod_eq_of_lt j.isLt, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

@[simp]
theorem coeff_algebraMap (c : R) (i : Fin m) :
    (algebraMap R (RadicalExtension R m r) c).coeff i = if (i : ℕ) = 0 then c else 0 := rfl

/-- Distinguished radical generator `r^{1/m}` in `RadicalExtension R m r`
(equal to `basisElem ⟨1, hm⟩` when `1 < m`, and `algebraMap R _ r` when `m ≤ 1`). -/
def rad : RadicalExtension R m r :=
  if hm : 1 < m then basisElem ⟨1, hm⟩ else algebraMap R _ r

/-- Coefficients of `rad` when `1 < m`. -/
theorem coeff_rad_of_one_lt (hm : 1 < m) (k : Fin m) :
    (rad : RadicalExtension R m r).coeff k = if k.1 = 1 then 1 else 0 := by
  simp [rad, hm, Fin.ext_iff]

/-- When `m = 1`, `rad` equals `algebraMap R _ r`. -/
theorem rad_of_one (hm : m = 1) :
    (rad : RadicalExtension R m r) = algebraMap R _ r := by
  simp [rad, hm]

/-- Powers of `rad` up to `m - 1` equal the canonical basis elements `basisElem i`. -/
theorem rad_pow_eq_basisElem (i : Fin m) :
    (rad : RadicalExtension R m r) ^ (i : ℕ) = basisElem i := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    change (rad : RadicalExtension R m r) ^ 0 = basisElem ⟨0, hn⟩
    rw [pow_zero]
    ext k
    simp only [coeff_one, coeff_basisElem, Fin.ext_iff]
  | succ n ih =>
    have hn' : n < m := Nat.lt_of_succ_lt hn
    have hm : 1 < m := by omega
    rw [pow_succ, ih hn']
    ext k
    rw [coeff_mul, Finset.sum_eq_single ⟨n, hn'⟩]
    · rw [Finset.sum_eq_single ⟨1, hm⟩]
      · have hdiv : (n + 1) / m = 0 := Nat.div_eq_of_lt hn
        have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hn
        simp [coeff_rad_of_one_lt hm, hdiv, hmod, Fin.ext_iff, eq_comm]
      · intro j _ hj
        have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
        simp [coeff_rad_of_one_lt hm, hj1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro i' _ hi'
      simp [hi']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- The defining relation `(r^{1/m})^m = r` in `RadicalExtension R m r`. -/
theorem rad_pow_self :
    (rad : RadicalExtension R m r) ^ m = algebraMap R _ r := by
  by_cases hm : 1 < m
  · have hm1 : m - 1 < m := by omega
    have hpow : (rad : RadicalExtension R m r) ^ m = rad ^ (m - 1) * rad := by
      rw [← pow_succ]
      exact congrArg ((rad : RadicalExtension R m r) ^ ·)
        (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    rw [hpow, rad_pow_eq_basisElem ⟨m - 1, hm1⟩]
    ext k
    rw [coeff_mul, Finset.sum_eq_single ⟨m - 1, hm1⟩]
    · rw [Finset.sum_eq_single ⟨1, hm⟩]
      · have hsum : (m - 1) + 1 = m := by omega
        have hdiv : ((m - 1) + 1) / m = 1 := by rw [hsum, Nat.div_self (by omega)]
        have hmod : ((m - 1) + 1) % m = 0 := by rw [hsum, Nat.mod_self]
        simp [coeff_rad_of_one_lt hm, hdiv, hmod, eq_comm]
      · intro j _ hj
        have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
        simp [coeff_rad_of_one_lt hm, hj1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · ext k
      exact Fin.elim0 k
    · have hm1 : m = 1 := by omega
      rw [rad_of_one hm1]
      exact (congrArg ((algebraMap R (RadicalExtension R m r) r) ^ ·) hm1).trans (pow_one _)

/-- Every element of `RadicalExtension R m r` expands as `∑ i : Fin m, a.coeff i • rad ^ i.1`. -/
theorem eq_sum_coeff_smul_rad_pow (a : RadicalExtension R m r) :
    a = ∑ i : Fin m, a.coeff i • (rad : RadicalExtension R m r) ^ (i : ℕ) := by
  ext k
  simp [rad_pow_eq_basisElem]

/-- First branch of the generator product rule: if `i + j < m`, then
`rad ^ i * rad ^ j = rad ^ (i + j)`. -/
theorem rad_pow_mul_rad_pow_of_lt {i j : Fin m} (h : i.1 + j.1 < m) :
    (rad : RadicalExtension R m r) ^ i.1 * rad ^ j.1 = rad ^ (i.1 + j.1) := by
  have hmul : (rad : RadicalExtension R m r) ^ i.1 * rad ^ j.1 = basisElem ⟨i.1 + j.1, h⟩ := by
    rw [rad_pow_eq_basisElem, rad_pow_eq_basisElem]
    ext k
    rw [coeff_mul, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Fin.ext_iff, eq_comm]
      · intro j' _ hj'
        simp [hj']
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro i' _ hi'
      simp [hi']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hmul, ← rad_pow_eq_basisElem ⟨i.1 + j.1, h⟩]

/-- Third branch of the generator product rule: if `i + j = m`, then
`rad ^ i * rad ^ j = algebraMap R _ r`. -/
theorem rad_pow_mul_rad_pow_of_eq {i j : Fin m} (h : i.1 + j.1 = m) :
    (rad : RadicalExtension R m r) ^ i.1 * rad ^ j.1 = algebraMap R _ r := by
  rw [← pow_add, h, rad_pow_self]

/-- Second branch of the generator product rule: if `i + j > m` and `k < m` with
`k ≡ i + j [MOD m]`, then `rad ^ i * rad ^ j = r • rad ^ k`. -/
theorem rad_pow_mul_rad_pow_of_gt {i j : Fin m} {k : ℕ} (hgt : m < i.1 + j.1) (hk : k < m)
    (hmod : k ≡ i.1 + j.1 [MOD m]) :
    (rad : RadicalExtension R m r) ^ i.1 * rad ^ j.1 = r • rad ^ k := by
  have hmpos : 0 < m := by omega
  have hsum : i.1 + j.1 = m + k := by
    have hlt2 : i.1 + j.1 < 2 * m := by omega
    have hmod_eq : k % m = (i.1 + j.1) % m := hmod
    rw [Nat.mod_eq_of_lt hk] at hmod_eq
    have h1 : m * ((i.1 + j.1) / m) + (i.1 + j.1) % m = i.1 + j.1 := Nat.div_add_mod _ _
    have hdiv1 : (i.1 + j.1) / m = 1 := by
      have heq : i.1 + j.1 = (i.1 + j.1 - m) + m := by omega
      rw [heq, Nat.add_div_right _ hmpos, Nat.div_eq_of_lt (by omega)]
    rw [hdiv1, mul_one, ← hmod_eq] at h1
    omega
  rw [← pow_add, hsum, pow_add, rad_pow_self, ← Algebra.smul_def]

end CommRingBase

section CommRingUnital

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {r : R}

@[simp]
theorem algebraMap_injective :
    Function.Injective (algebraMap R (RadicalExtension R m r)) := by
  intro c₁ c₂ h
  have h0 := congrArg (fun x ↦ x.coeff ⟨0, NeZero.pos m⟩) h
  simpa using h0

@[simp]
theorem algebraMap_inj {c₁ c₂ : R} :
    algebraMap R (RadicalExtension R m r) c₁ = algebraMap R _ c₂ ↔ c₁ = c₂ :=
  algebraMap_injective.eq_iff

@[simp]
theorem basisElem_zero :
    (basisElem (0 : Fin m) : RadicalExtension R m r) = 1 := by
  ext i
  simp only [coeff_basisElem, coeff_one, Fin.ext_iff, Fin.val_zero]

end CommRingUnital

section QuadraticCubic

variable {R : Type*} {r : R}

/-- Construct an element `a + b * r^{1/2}` of a quadratic radical extension
`RadicalExtension R 2 r`. -/
def mk2 (a b : R) : RadicalExtension R 2 r :=
  ⟨![a, b]⟩

@[simp]
theorem coeff_mk2 (a b : R) (i : Fin 2) :
    (mk2 a b : RadicalExtension R 2 r).coeff i = ![a, b] i := rfl

/-- Surjectivity of the quadratic constructor `mk2`. -/
theorem mk2_surjective (x : RadicalExtension R 2 r) :
    ∃ a b : R, mk2 a b = x :=
  ⟨x.coeff 0, x.coeff 1, by ext i; fin_cases i <;> simp⟩

/-- Construct an element `a₀ + a₁ * r^{1/3} + a₂ * (r^{1/3})^2` of a cubic radical extension
`RadicalExtension R 3 r`. -/
def mk3 (a₀ a₁ a₂ : R) : RadicalExtension R 3 r :=
  ⟨![a₀, a₁, a₂]⟩

@[simp]
theorem coeff_mk3 (a₀ a₁ a₂ : R) (i : Fin 3) :
    (mk3 a₀ a₁ a₂ : RadicalExtension R 3 r).coeff i = ![a₀, a₁, a₂] i := rfl

/-- Surjectivity of the cubic constructor `mk3`. -/
theorem mk3_surjective (x : RadicalExtension R 3 r) :
    ∃ a₀ a₁ a₂ : R, mk3 a₀ a₁ a₂ = x :=
  ⟨x.coeff 0, x.coeff 1, x.coeff 2, by ext i; fin_cases i <;> simp⟩

section CommRing

variable [CommRing R]

/-- Expansion of `mk2 a b` as `algebraMap R _ a + b • rad`. -/
theorem mk2_eq_add_smul_rad (a b : R) :
    (mk2 a b : RadicalExtension R 2 r) = algebraMap R _ a + b • rad := by
  ext i
  fin_cases i <;> simp [coeff_rad_of_one_lt (m := 2) (by omega)]

@[simp]
theorem mk2_zero_zero : (mk2 (0 : R) 0 : RadicalExtension R 2 r) = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem mk2_eq_zero_iff (a b : R) :
    (mk2 a b : RadicalExtension R 2 r) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun x ↦ x.coeff 0) h,
      by simpa using congrArg (fun x ↦ x.coeff 1) h⟩
  · rintro ⟨rfl, rfl⟩
    exact mk2_zero_zero

/-- Expansion of `mk3 a₀ a₁ a₂` as `algebraMap R _ a₀ + a₁ • rad + a₂ • rad ^ 2`. -/
theorem mk3_eq_add_smul_rad (a₀ a₁ a₂ : R) :
    (mk3 a₀ a₁ a₂ : RadicalExtension R 3 r) =
      algebraMap R _ a₀ + a₁ • rad + a₂ • rad ^ 2 := by
  have hrad2 : (rad : RadicalExtension R 3 r) ^ 2 = basisElem ⟨2, by omega⟩ :=
    rad_pow_eq_basisElem ⟨2, by omega⟩
  ext i
  fin_cases i <;> simp [hrad2, coeff_rad_of_one_lt (m := 3) (by omega)]

@[simp]
theorem mk3_zero_zero_zero : (mk3 (0 : R) 0 0 : RadicalExtension R 3 r) = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem mk3_eq_zero_iff (a₀ a₁ a₂ : R) :
    (mk3 a₀ a₁ a₂ : RadicalExtension R 3 r) = 0 ↔ a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun x ↦ x.coeff 0) h,
      by simpa using congrArg (fun x ↦ x.coeff 1) h,
      by simpa using congrArg (fun x ↦ x.coeff 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact mk3_zero_zero_zero

end CommRing

end QuadraticCubic

section QuotientEquiv

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {r : R}

/-- Canonical `R`-algebra isomorphism
`RadicalExtension R m r ≃ₐ[R] Polynomial R ⧸ Ideal.span {X ^ m - C r}`. -/
noncomputable def algEquivQuotient :
    RadicalExtension R m r ≃ₐ[R] (Polynomial R ⧸ Ideal.span {X ^ m - C r}) :=
  let toRad : (Polynomial R ⧸ Ideal.span {X ^ m - C r}) →ₐ[R] RadicalExtension R m r :=
    Ideal.Quotient.liftₐ (Ideal.span {X ^ m - C r}) (aeval (rad : RadicalExtension R m r))
      (fun p hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp [rad_pow_self])
  AlgEquiv.symm
    { __ := toRad
      invFun a := Ideal.Quotient.mk _ (∑ i : Fin m, C (a.coeff i) * X ^ (i : ℕ))
      left_inv x := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        let g : R[X] := X ^ m - C r
        have hg : g.Monic := monic_X_pow_sub_C r (NeZero.ne m)
        have hdeg : g.degree ≤ (m : WithBot ℕ) := by
          calc g.degree ≤ max (X ^ m : R[X]).degree (C r).degree := degree_sub_le _ _
            _ ≤ max (m : WithBot ℕ) 0 := max_le_max (degree_X_pow_le m) degree_C_le
            _ ≤ (m : WithBot ℕ) := max_le le_rfl (by simp)
        let q : R[X] := p %ₘ g
        have hmk : Ideal.Quotient.mk (Ideal.span {g}) p = Ideal.Quotient.mk (Ideal.span {g}) q := by
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          change g ∣ p - p %ₘ g
          rw [modByMonic_eq_sub_mul_div p g]
          exact ⟨p /ₘ g, by ring⟩
        have hsum_q : (∑ i : Fin m, C (q.coeff i) * X ^ (i : ℕ)) = q := by
          simpa [C_mul_X_pow_eq_monomial] using sum_modByMonic_coeff hg hdeg (p := p)
        have haeval :
            (aeval (rad : RadicalExtension R m r) q).coeff = fun i : Fin m ↦ q.coeff i := by
          conv_lhs => rw [← hsum_q]
          ext k
          simp only [map_sum, map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, coeff_sum,
            coeff_smul, rad_pow_eq_basisElem, coeff_basisElem, mul_ite, mul_one, mul_zero]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change Ideal.Quotient.mk (Ideal.span {g})
          (∑ i : Fin m, C ((toRad (Ideal.Quotient.mk (Ideal.span {g}) p)).coeff i) *
            X ^ (i : ℕ)) = Ideal.Quotient.mk (Ideal.span {g}) p
        rw [hmk]
        have hlift : (toRad (Ideal.Quotient.mk (Ideal.span {g}) q)).coeff =
            fun i : Fin m ↦ q.coeff i := by
          change (aeval (rad : RadicalExtension R m r) q).coeff = _
          exact haeval
        rw [hlift, hsum_q]
      right_inv a := by
        change toRad
          (Ideal.Quotient.mk _ (∑ i : Fin m, C (a.coeff i) * X ^ (i : ℕ))) = a
        change aeval (rad : RadicalExtension R m r)
          (∑ i : Fin m, C (a.coeff i) * X ^ (i : ℕ)) = a
        simp only [map_sum, map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def]
        exact (eq_sum_coeff_smul_rad_pow a).symm }

/-- Polynomial-quotient expansion of `RadicalExtension.algEquivQuotient`. -/
theorem algEquivQuotient_apply (a : RadicalExtension R m r) :
    algEquivQuotient a =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - Polynomial.C r})
        (∑ i : Fin m, Polynomial.C (a.coeff i) * Polynomial.X ^ (i : ℕ)) := rfl

@[simp]
theorem algEquivQuotient_rad :
    algEquivQuotient (rad : RadicalExtension R m r) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - Polynomial.C r}) Polynomial.X := by
  by_cases hm : 1 < m
  · rw [algEquivQuotient_apply]
    congr 1
    rw [Finset.sum_eq_single ⟨1, hm⟩]
    · simp [coeff_rad_of_one_lt hm]
    · intro i _ hi
      have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
      simp [coeff_rad_of_one_lt hm, hi1]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hm1 : m = 1 := by
      have := NeZero.pos m
      omega
    rw [rad_of_one hm1, AlgEquiv.commutes]
    change Ideal.Quotient.mk _ (Polynomial.C r) = Ideal.Quotient.mk _ Polynomial.X
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-1, ?_⟩
    rw [hm1, pow_one]
    ring

@[simp]
theorem algEquivQuotient_symm_mk_X :
    (algEquivQuotient (R := R) (m := m) (r := r)).symm
        (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - Polynomial.C r}) Polynomial.X) =
      rad :=
  (algEquivQuotient (R := R) (m := m) (r := r)).symm_apply_eq.mpr algEquivQuotient_rad.symm

/-- Canonical ring isomorphism
`RadicalExtension R m r ≃+* Polynomial R ⧸ Ideal.span {X ^ m - C r}`. -/
noncomputable def ringEquivQuotient :
    RadicalExtension R m r ≃+* (Polynomial R ⧸ Ideal.span {Polynomial.X ^ m - Polynomial.C r}) :=
  (algEquivQuotient (R := R) (m := m) (r := r)).toRingEquiv

@[simp]
theorem ringEquivQuotient_apply (a : RadicalExtension R m r) :
    ringEquivQuotient a = algEquivQuotient a := rfl

@[simp]
theorem ringEquivQuotient_symm_apply
    (x : Polynomial R ⧸ Ideal.span {Polynomial.X ^ m - Polynomial.C r}) :
    ringEquivQuotient.symm x = (algEquivQuotient (R := R) (m := m) (r := r)).symm x := rfl

/-- Canonical `R`-algebra isomorphism
`RadicalExtension R m r ≃ₐ[R] AdjoinRoot (X ^ m - C r)`. -/
noncomputable def algEquivAdjoinRoot :
    RadicalExtension R m r ≃ₐ[R] AdjoinRoot (Polynomial.X ^ m - Polynomial.C r) :=
  algEquivQuotient

/-- Polynomial-quotient expansion of `RadicalExtension.algEquivAdjoinRoot`. -/
theorem algEquivAdjoinRoot_apply (a : RadicalExtension R m r) :
    algEquivAdjoinRoot a =
      AdjoinRoot.mk (Polynomial.X ^ m - Polynomial.C r)
        (∑ i : Fin m, Polynomial.C (a.coeff i) * Polynomial.X ^ (i : ℕ)) := rfl

@[simp]
theorem algEquivAdjoinRoot_rad :
    algEquivAdjoinRoot (rad : RadicalExtension R m r) =
      AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C r) :=
  algEquivQuotient_rad

@[simp]
theorem algEquivAdjoinRoot_symm_root :
    (algEquivAdjoinRoot (R := R) (m := m) (r := r)).symm
        (AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C r)) =
      rad :=
  algEquivQuotient_symm_mk_X

end QuotientEquiv

section Functoriality

variable {R : Type*} [CommRing R] {m : ℕ} {r : R}

/-- Ring homomorphism `RadicalExtension R m r →+* RadicalExtension S m s` induced by a base ring
homomorphism `f : R →+* S` satisfying `f r = s`. -/
def mapRingHom {S : Type*} [CommRing S] (f : R →+* S) {s : S} (hf : f r = s) :
    RadicalExtension R m r →+* RadicalExtension S m s where
  toFun a := ⟨fun i ↦ f (a.coeff i)⟩
  map_one' := by
    ext i
    simp only [coeff_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext k
    simp only [coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hf]
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

@[simp]
theorem coeff_mapRingHom {S : Type*} [CommRing S] (f : R →+* S) {s : S} (hf : f r = s)
    (a : RadicalExtension R m r) (i : Fin m) :
    (mapRingHom f hf a).coeff i = f (a.coeff i) := rfl

@[simp]
theorem mapRingHom_rad {S : Type*} [CommRing S] (f : R →+* S) {s : S} (hf : f r = s) :
    mapRingHom f hf (rad : RadicalExtension R m r) = rad := by
  by_cases hm : 1 < m
  · ext i
    simp only [coeff_mapRingHom, coeff_rad_of_one_lt hm]
    split_ifs <;> simp
  · ext i
    simp only [coeff_mapRingHom, rad, hm, ↓reduceDIte, coeff_algebraMap]
    split_ifs <;> simp [hf]

/-- Ring equivalence `RadicalExtension R m r ≃+* RadicalExtension S m s` induced by a base ring
equivalence `e : R ≃+* S` satisfying `e r = s`. -/
def mapRingEquiv {S : Type*} [CommRing S] (e : R ≃+* S) {s : S} (he : e r = s) :
    RadicalExtension R m r ≃+* RadicalExtension S m s where
  __ := mapRingHom (e : R →+* S) he
  invFun := mapRingHom (e.symm : S →+* R) (e.symm_apply_eq.mpr he.symm)
  left_inv a := by
    ext i
    change e.symm (e (a.coeff i)) = a.coeff i
    exact e.symm_apply_apply _
  right_inv b := by
    ext i
    change e (e.symm (b.coeff i)) = b.coeff i
    exact e.apply_symm_apply _

@[simp]
theorem coeff_mapRingEquiv {S : Type*} [CommRing S] (e : R ≃+* S) {s : S} (he : e r = s)
    (a : RadicalExtension R m r) (i : Fin m) :
    (mapRingEquiv e he a).coeff i = e (a.coeff i) := rfl

@[simp]
theorem coeff_mapRingEquiv_symm {S : Type*} [CommRing S] (e : R ≃+* S) {s : S} (he : e r = s)
    (b : RadicalExtension S m s) (i : Fin m) :
    ((mapRingEquiv e he).symm b).coeff i = e.symm (b.coeff i) := rfl

@[simp]
theorem mapRingEquiv_rad {S : Type*} [CommRing S] (e : R ≃+* S) {s : S} (he : e r = s) :
    mapRingEquiv e he (rad : RadicalExtension R m r) = rad :=
  mapRingHom_rad (e : R →+* S) he

/-- Canonical ring isomorphism between a radical extension of a product of commutative rings and
the product of the component radical extensions. -/
def piRingEquiv {ι : Type*} {S : ι → Type*} [∀ idx, CommRing (S idx)] {r : ∀ idx, S idx} :
    RadicalExtension (∀ idx, S idx) m r ≃+* ∀ idx, RadicalExtension (S idx) m (r idx) where
  toFun a idx := ⟨fun i ↦ a.coeff i idx⟩
  invFun f := ⟨fun i idx ↦ (f idx).coeff i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    ext idx k
    simp only [Pi.mul_apply, coeff_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  map_add' _ _ := rfl

@[simp]
theorem piRingEquiv_apply_coeff {ι : Type*} {S : ι → Type*} [∀ idx, CommRing (S idx)]
    {r : ∀ idx, S idx} (a : RadicalExtension (∀ idx, S idx) m r) (idx : ι) (i : Fin m) :
    (piRingEquiv a idx).coeff i = a.coeff i idx := rfl

@[simp]
theorem piRingEquiv_symm_apply_coeff {ι : Type*} {S : ι → Type*} [∀ idx, CommRing (S idx)]
    {r : ∀ idx, S idx} (f : ∀ idx, RadicalExtension (S idx) m (r idx)) (i : Fin m) (idx : ι) :
    ((piRingEquiv (S := S) (m := m) (r := r)).symm f).coeff i idx = (f idx).coeff i := rfl

@[simp]
theorem piRingEquiv_rad {ι : Type*} {S : ι → Type*} [∀ idx, CommRing (S idx)]
    {r : ∀ idx, S idx} (idx : ι) :
    piRingEquiv (rad : RadicalExtension (∀ idx, S idx) m r) idx = rad := by
  by_cases hm : 1 < m
  · ext i
    simp only [piRingEquiv_apply_coeff, coeff_rad_of_one_lt hm]
    split_ifs <;> rfl
  · ext i
    simp only [piRingEquiv_apply_coeff, rad, hm, ↓reduceDIte, coeff_algebraMap]
    split_ifs <;> rfl

end Functoriality

end RadicalExtension

/-- The finite number ring `ℤ_n[r^{1/m}]` as a specialization of `RadicalExtension` to
`R = ZMod n`. -/
abbrev FiniteNumberRing (n m : ℕ) (r : ZMod n) : Type :=
  RadicalExtension (ZMod n) m r

/-- The Gaussian integers modulo `n`, `ℤ_n[i] = ℤ_n[√(-1)]`. -/
abbrev GaussianZMod (n : ℕ) : Type :=
  FiniteNumberRing n 2 (-1)

section SharedHelpers

/-- The `k`-th power map `a ↦ a ^ k` on a monoid `R`. -/
def powMap (R : Type*) [Monoid R] (k : ℕ) (a : R) : R :=
  a ^ k

/-- Definitional expansion of `powMap`. -/
theorem powMap_def (R : Type*) [Monoid R] (k : ℕ) :
    powMap R k = fun a : R ↦ a ^ k := rfl

/-- Evaluation of `powMap R k` at `a : R`. -/
@[simp, grind =]
theorem powMap_apply (R : Type*) [Monoid R] (k : ℕ) (a : R) :
    powMap R k a = a ^ k := rfl

/-- The `1`-st power map is the identity on `R`. -/
theorem powMap_one (R : Type*) [Monoid R] (a : R) :
    powMap R 1 a = a := by
  simp

/-- Composition law for power maps: `powMap R (k * l) a = powMap R l (powMap R k a)`. -/
theorem powMap_mul (R : Type*) [Monoid R] (k l : ℕ) (a : R) :
    powMap R (k * l) a = powMap R l (powMap R k a) := by
  simp [pow_mul]

/-- The radical of a natural number `a`, defined as the product of its distinct prime factors. -/
def natRadical (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors, p

/-- Definitional expansion of `natRadical`. -/
theorem natRadical_def (a : ℕ) :
    natRadical a = ∏ p ∈ a.primeFactors, p := rfl

/-- The radical of `1` is `1`. -/
@[simp]
theorem natRadical_one : natRadical 1 = 1 := by
  simp [natRadical_def]

/-- The radical of any natural number `a` is strictly positive. -/
theorem natRadical_pos (a : ℕ) : 0 < natRadical a := by
  rw [natRadical_def]
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

/-- The radical of any natural number `a` is squarefree. -/
theorem squarefree_natRadical (a : ℕ) : Squarefree (natRadical a) :=
  Nat.squarefree_prod_primeFactors a

/-- The radical of `a` divides `a`. -/
theorem natRadical_dvd_self (a : ℕ) : natRadical a ∣ a :=
  Nat.prod_primeFactors_dvd a

/-- For `a ≠ 0` and a prime `p`, `p ∣ natRadical a ↔ p ∣ a`. -/
theorem prime_dvd_natRadical_iff {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) :
    p ∣ natRadical a ↔ p ∣ a :=
  ⟨fun h ↦ h.trans (natRadical_dvd_self a),
   fun h ↦ Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, ha⟩)⟩

end SharedHelpers

end Papers.arxiv_2312_01019
