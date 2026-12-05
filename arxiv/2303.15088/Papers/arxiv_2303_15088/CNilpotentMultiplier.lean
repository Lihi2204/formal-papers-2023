module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.FreePresentation
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2303_15088.RankOneDecomposition

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The `c`-Nilpotent Multiplier and Exact Sequences (`\label{p11}`)

Formalization of the relative lower central series $\gamma_{k+1}(M, L)$, $n$-central ideals,
the $c$-nilpotent multiplier $\mathcal{M}^{(c)}(L) = (R \cap \gamma_{c+1}(F)) / \gamma_{c+1}(R, F)$,
and both exact sequences of Lemma `\label{p11}` (`main.tex:210-216`)
in Section 1 of Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie
superalgebras of class two and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`):

1. `relativeLowerCentralSeries`, `IsNCentralIdeal`, `cNilpotentMultiplier`, and
   `cNilpotentMultiplierOneEquivSchurMultiplier` (identifying $\mathcal{M}^{(1)}(L) \cong
   \mathcal{M}(L)$).
2. **Lemma `\label{p11}`(1)** (`cNilpotentMultiplier_exact_seq_one`): for any graded ideal $M$ of
   $L$ and $c \ge 1$, the exact sequence
   $\ker(\theta_c) \to \mathcal{M}^{(c)}(L) \to \mathcal{M}^{(c)}(L / M) \to
   (M \cap \gamma_{c+1}(L)) / \gamma_{c+1}(M, L) \to 0$.
3. **Lemma `\label{p11}`(2)** (`cNilpotentMultiplier_exact_seq_two`): when $M$ is an $n$-central
   ideal with $1 \le n \le c$, the graded Leibniz / Three Subgroups inclusion for
   `relativeLowerCentralSeries` and the exact sequence
   $M \otimes (L / \gamma_{n+1}(L))^{\otimes c} \to \mathcal{M}^{(c)}(L) \to
   \mathcal{M}^{(c)}(L / M) \to M \cap \gamma_{c+1}(L) \to 0$ (stating the left term via the
   tensor product so the iterated superbracket is multilinear).

## Main declarations

- `Papers.«arxiv-2303.15088».relativeLowerCentralSeries`
- `Papers.«arxiv-2303.15088».IsNCentralIdeal`
- `Papers.«arxiv-2303.15088».cNilpotentMultiplier`
- `Papers.«arxiv-2303.15088».cNilpotentMultiplierOneEquivSchurMultiplier`
- `Papers.«arxiv-2303.15088».cNilpotentMultiplier_exact_seq_one`
- `Papers.«arxiv-2303.15088».bracket_mem_relativeLowerCentralSeries_add`
- `Papers.«arxiv-2303.15088».cCentralExtensionMap`
- `Papers.«arxiv-2303.15088».cNilpotentMultiplier_exact_seq_two`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv
open scoped TensorProduct

/-! ### Relative lower central series and `n`-central ideals -/

section RelativeLowerCentralSeries

variable {R L L₁ L₂ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The relative lower central series `γ_{k + 1}(M, L)` of a submodule `M ≤ L` in a Lie
superalgebra `(L, ℒ)`, defined by `γ_1(M, L) = M` and `γ_{k + 2}(M, L) = [L, γ_{k + 1}(M, L)]`. -/
@[expose] def relativeLowerCentralSeries (M : Submodule R L) : ℕ → Submodule R L
  | 0 => M
  | k + 1 => bracketIdeal ℒ (relativeLowerCentralSeries M k)

/-- Base step `relativeLowerCentralSeries ℒ M 0 = M`. -/
@[simp] theorem relativeLowerCentralSeries_zero (M : Submodule R L) :
    relativeLowerCentralSeries ℒ M 0 = M := rfl

/-- Recursive step `relativeLowerCentralSeries ℒ M (k + 1) =
bracketIdeal ℒ (relativeLowerCentralSeries ℒ M k)`. -/
@[simp] theorem relativeLowerCentralSeries_succ (M : Submodule R L) (k : ℕ) :
    relativeLowerCentralSeries ℒ M (k + 1) =
      bracketIdeal ℒ (relativeLowerCentralSeries ℒ M k) := rfl

/-- First step `relativeLowerCentralSeries ℒ M 1 = bracketIdeal ℒ M`. -/
theorem relativeLowerCentralSeries_one (M : Submodule R L) :
    relativeLowerCentralSeries ℒ M 1 = bracketIdeal ℒ M := rfl

/-- Specializing `M = ⊤` recovers `lowerCentralSeries ℒ c`. -/
theorem relativeLowerCentralSeries_top (c : ℕ) :
    relativeLowerCentralSeries ℒ ⊤ c = lowerCentralSeries ℒ c := by
  induction c with
  | zero => rfl
  | succ k ih => rw [relativeLowerCentralSeries_succ, lowerCentralSeries_succ, ih]

/-- Monotonicity of `relativeLowerCentralSeries ℒ M k` in `M`. -/
theorem relativeLowerCentralSeries_mono {M N : Submodule R L} (hMN : M ≤ N) (k : ℕ) :
    relativeLowerCentralSeries ℒ M k ≤ relativeLowerCentralSeries ℒ N k := by
  induction k with
  | zero => exact hMN
  | succ k ih => exact bracketIdeal_mono ℒ ih

/-- Every relative lower central series term is contained in `lowerCentralSeries ℒ k`. -/
theorem relativeLowerCentralSeries_le_lowerCentralSeries (M : Submodule R L) (k : ℕ) :
    relativeLowerCentralSeries ℒ M k ≤ lowerCentralSeries ℒ k :=
  (relativeLowerCentralSeries_mono ℒ le_top k).trans_eq (relativeLowerCentralSeries_top ℒ k)

/-- For a graded submodule `M`, `relativeLowerCentralSeries ℒ M k` is a graded submodule. -/
theorem isGradedSubmodule_relativeLowerCentralSeries {M : Submodule R L}
    (hM : IsGradedSubmodule ℒ M) (k : ℕ) :
    IsGradedSubmodule ℒ (relativeLowerCentralSeries ℒ M k) := by
  induction k with
  | zero => exact hM
  | succ k ih => exact isGradedSubmodule_bracketIdeal ℒ ih

/-- For a graded ideal `M`, `relativeLowerCentralSeries ℒ M k` is a graded ideal. -/
theorem isGradedIdeal_relativeLowerCentralSeries {M : Submodule R L}
    (hM : IsGradedIdeal ℒ M) (k : ℕ) :
    IsGradedIdeal ℒ (relativeLowerCentralSeries ℒ M k) := by
  induction k with
  | zero => exact hM
  | succ k ih => exact isGradedIdeal_bracketIdeal ℒ ih

/-- Antitonicity of `relativeLowerCentralSeries ℒ M k` in `k` for a graded ideal `M`. -/
theorem relativeLowerCentralSeries_antitone {M : Submodule R L} (hM : IsGradedIdeal ℒ M)
    {k m : ℕ} (hkm : k ≤ m) :
    relativeLowerCentralSeries ℒ M m ≤ relativeLowerCentralSeries ℒ M k := by
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ((bracketIdeal_le_derivedSubmodule_inf ℒ
      (isGradedIdeal_relativeLowerCentralSeries ℒ hM m)).trans inf_le_right).trans ih

/-- Additive index splitting `relativeLowerCentralSeries ℒ M (a + b) =
relativeLowerCentralSeries ℒ (relativeLowerCentralSeries ℒ M b) a`. -/
theorem relativeLowerCentralSeries_add (M : Submodule R L) (a b : ℕ) :
    relativeLowerCentralSeries ℒ M (a + b) =
      relativeLowerCentralSeries ℒ (relativeLowerCentralSeries ℒ M b) a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, relativeLowerCentralSeries_succ, ih, relativeLowerCentralSeries_succ]

/-- For a graded ideal `M`, `relativeLowerCentralSeries ℒ M k ≤ M`. -/
theorem relativeLowerCentralSeries_le_of_isGradedIdeal {M : Submodule R L}
    (hM : IsGradedIdeal ℒ M) (k : ℕ) :
    relativeLowerCentralSeries ℒ M k ≤ M :=
  relativeLowerCentralSeries_antitone ℒ hM (Nat.zero_le k)

/-- A Lie superalgebra homomorphism maps `relativeLowerCentralSeries ℒ₁ M k` into
`relativeLowerCentralSeries ℒ₂ N k` whenever `M.map f.toLinearMap ≤ N`. -/
theorem map_relativeLowerCentralSeries_le {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : Hom _ ℒ₁ ℒ₂)
    {M : Submodule R L₁} {N : Submodule R L₂} (hMN : M.map f.toLinearMap ≤ N) (k : ℕ) :
    (relativeLowerCentralSeries ℒ₁ M k).map f.toLinearMap ≤
      relativeLowerCentralSeries ℒ₂ N k := by
  induction k with
  | zero => exact hMN
  | succ k ih => exact f.map_bracketIdeal_le ih

/-- A surjective Lie superalgebra homomorphism maps `relativeLowerCentralSeries ℒ₁ M k` onto
`relativeLowerCentralSeries ℒ₂ (M.map f.toLinearMap) k`. -/
theorem map_relativeLowerCentralSeries_eq_of_surjective {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : Hom _ ℒ₁ ℒ₂)
    (hf : Function.Surjective f) (M : Submodule R L₁) (k : ℕ) :
    (relativeLowerCentralSeries ℒ₁ M k).map f.toLinearMap =
      relativeLowerCentralSeries ℒ₂ (M.map f.toLinearMap) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [relativeLowerCentralSeries_succ, f.map_bracketIdeal_eq_of_surjective hf, ih,
      relativeLowerCentralSeries_succ]

/-- A Lie superalgebra homomorphism maps `lowerCentralSeries ℒ₁ k` into
`lowerCentralSeries ℒ₂ k`. -/
theorem map_lowerCentralSeries_le {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : Hom _ ℒ₁ ℒ₂) (k : ℕ) :
    (lowerCentralSeries ℒ₁ k).map f.toLinearMap ≤ lowerCentralSeries ℒ₂ k := by
  rw [← relativeLowerCentralSeries_top ℒ₁ k, ← relativeLowerCentralSeries_top ℒ₂ k]
  exact map_relativeLowerCentralSeries_le f le_top k

/-- A surjective Lie superalgebra homomorphism maps `lowerCentralSeries ℒ₁ k` onto
`lowerCentralSeries ℒ₂ k`. -/
theorem map_lowerCentralSeries_eq_of_surjective {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : Hom _ ℒ₁ ℒ₂)
    (hf : Function.Surjective f) (k : ℕ) :
    (lowerCentralSeries ℒ₁ k).map f.toLinearMap = lowerCentralSeries ℒ₂ k := by
  rw [← relativeLowerCentralSeries_top ℒ₁ k, ← relativeLowerCentralSeries_top ℒ₂ k,
    map_relativeLowerCentralSeries_eq_of_surjective f hf ⊤ k,
    Submodule.map_top, LinearMap.range_eq_top.mpr hf]

/-- A graded ideal `M` of `(L, ℒ)` is an **`n`-central ideal** if `γ_{n + 1}(M, L) = ⊥`. -/
def IsNCentralIdeal (n : ℕ) (M : Submodule R L) : Prop :=
  IsGradedIdeal ℒ M ∧ relativeLowerCentralSeries ℒ M n = ⊥

/-- Definitional unfolding of `IsNCentralIdeal ℒ n M`. -/
theorem isNCentralIdeal_def (n : ℕ) (M : Submodule R L) :
    IsNCentralIdeal ℒ n M = (IsGradedIdeal ℒ M ∧ relativeLowerCentralSeries ℒ M n = ⊥) := by rfl

/-- Characterization of `IsNCentralIdeal ℒ n M`. -/
@[simp] theorem isNCentralIdeal_iff {n : ℕ} {M : Submodule R L} :
    IsNCentralIdeal ℒ n M ↔ IsGradedIdeal ℒ M ∧ relativeLowerCentralSeries ℒ M n = ⊥ := Iff.rfl

variable {ℒ} in
/-- An `n`-central ideal is a graded ideal. -/
theorem IsNCentralIdeal.isGradedIdeal {n : ℕ} {M : Submodule R L}
    (hM : IsNCentralIdeal ℒ n M) : IsGradedIdeal ℒ M := hM.1

variable {ℒ} in
/-- An `n`-central ideal satisfies `relativeLowerCentralSeries ℒ M n = ⊥`. -/
theorem IsNCentralIdeal.relativeLowerCentralSeries_eq_bot {n : ℕ} {M : Submodule R L}
    (hM : IsNCentralIdeal ℒ n M) : relativeLowerCentralSeries ℒ M n = ⊥ := hM.2

/-- A graded ideal `M` is `1`-central iff `M ≤ centerSubmodule ℒ`. -/
theorem isNCentralIdeal_one_iff {M : Submodule R L} :
    IsNCentralIdeal ℒ 1 M ↔ IsGradedIdeal ℒ M ∧ M ≤ centerSubmodule ℒ := by
  refine ⟨fun ⟨hM, hbot⟩ ↦ ⟨hM, fun y hy ↦ (mem_centerSubmodule_iff ℒ).mpr fun x ↦ ?_⟩,
    fun ⟨hM, hZ⟩ ↦ ⟨hM, bracketIdeal_eq_bot_of_le_center ℒ hZ⟩⟩
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → a ∈ M → b ∈ ℒ j → bracket ℒ a b = 0 :=
    fun {i j a b} ha haM hb ↦ by
      have h0 : bracket ℒ b a = 0 :=
        (Submodule.mem_bot R).mp (hbot ▸ bracket_mem_bracketIdeal ℒ b haM)
      rw [bracket_skew ha hb, h0, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ y, ← proj_zero_add_proj_one ℒ x]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 y) (hM.isGradedSubmodule 0 y hy) (proj_mem ℒ 0 x),
      hhom (proj_mem ℒ 0 y) (hM.isGradedSubmodule 0 y hy) (proj_mem ℒ 1 x),
      hhom (proj_mem ℒ 1 y) (hM.isGradedSubmodule 1 y hy) (proj_mem ℒ 0 x),
      hhom (proj_mem ℒ 1 y) (hM.isGradedSubmodule 1 y hy) (proj_mem ℒ 1 x)]
  simp

end RelativeLowerCentralSeries

/-! ### The `c`-nilpotent multiplier `M^{(c)}(L)` -/

section CNilpotentMultiplierDefs

variable {R L F : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup F] [Module R F]
  {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
  [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]

/-- The **`c`-nilpotent multiplier** `M^{(c)}(L) = (R ∩ γ_{c + 1}(F)) ⧸ γ_{c + 1}(R, F)`
associated to a free presentation `P : FreePresentation ℒ ℱ` of `(L, ℒ)`. -/
@[expose] def cNilpotentMultiplier (P : FreePresentation ℒ ℱ) (c : ℕ) : Type _ :=
  ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) ⧸
    ((relativeLowerCentralSeries ℱ P.π.kerSubmodule c).comap
      (P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype)

instance (P : FreePresentation ℒ ℱ) (c : ℕ) : AddCommGroup (cNilpotentMultiplier P c) :=
  inferInstanceAs (AddCommGroup (↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) ⧸
    ((relativeLowerCentralSeries ℱ P.π.kerSubmodule c).comap
      (P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype)))

instance (P : FreePresentation ℒ ℱ) (c : ℕ) : Module R (cNilpotentMultiplier P c) :=
  inferInstanceAs (Module R (↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) ⧸
    ((relativeLowerCentralSeries ℱ P.π.kerSubmodule c).comap
      (P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype)))

/-- Canonical quotient projection onto `cNilpotentMultiplier P c`. -/
def cNilpotentMultiplier.mk (P : FreePresentation ℒ ℱ) (c : ℕ)
    (x : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) : cNilpotentMultiplier P c :=
  Submodule.Quotient.mk x

/-- Definitional unfolding of `cNilpotentMultiplier.mk P c`. -/
theorem cNilpotentMultiplier.mk_def (P : FreePresentation ℒ ℱ) (c : ℕ)
    (x : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) :
    cNilpotentMultiplier.mk P c x = Submodule.Quotient.mk x := by rfl

/-- Surjectivity of `cNilpotentMultiplier.mk P c`. -/
theorem cNilpotentMultiplier.mk_surjective (P : FreePresentation ℒ ℱ) (c : ℕ) :
    Function.Surjective (cNilpotentMultiplier.mk P c) :=
  Submodule.mkQ_surjective _

/-- Equality criterion in `cNilpotentMultiplier P c`. -/
theorem cNilpotentMultiplier.mk_eq_iff (P : FreePresentation ℒ ℱ) (c : ℕ)
    (x y : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) :
    cNilpotentMultiplier.mk P c x = cNilpotentMultiplier.mk P c y ↔
      x.1 - y.1 ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule c :=
  Submodule.Quotient.eq _

/-- Zero criterion in `cNilpotentMultiplier P c`. -/
@[simp] theorem cNilpotentMultiplier.mk_eq_zero_iff (P : FreePresentation ℒ ℱ) (c : ℕ)
    (x : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) :
    cNilpotentMultiplier.mk P c x = 0 ↔ x.1 ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule c :=
  Submodule.Quotient.mk_eq_zero _

/-- Zero preservation of `cNilpotentMultiplier.mk P c`. -/
theorem cNilpotentMultiplier.mk_zero (P : FreePresentation ℒ ℱ) (c : ℕ) :
    cNilpotentMultiplier.mk P c 0 = 0 :=
  Submodule.Quotient.mk_zero _

/-- Additivity of `cNilpotentMultiplier.mk P c`. -/
theorem cNilpotentMultiplier.mk_add (P : FreePresentation ℒ ℱ) (c : ℕ)
    (x y : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) :
    cNilpotentMultiplier.mk P c (x + y) =
      cNilpotentMultiplier.mk P c x + cNilpotentMultiplier.mk P c y :=
  Submodule.Quotient.mk_add _

/-- Scalar multiplication preservation of `cNilpotentMultiplier.mk P c`. -/
theorem cNilpotentMultiplier.mk_smul (P : FreePresentation ℒ ℱ) (c : ℕ) (r : R)
    (x : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) :
    cNilpotentMultiplier.mk P c (r • x) = r • cNilpotentMultiplier.mk P c x :=
  Submodule.Quotient.mk_smul _ r x

/-- For `c = 1`, `cNilpotentMultiplier P 1` is canonically `R`-linearly isomorphic to
`schurMultiplier P`. -/
def cNilpotentMultiplierOneEquivSchurMultiplier (P : FreePresentation ℒ ℱ) :
    cNilpotentMultiplier P 1 ≃ₗ[R] schurMultiplier P :=
  have heq : P.π.kerSubmodule ⊓ lowerCentralSeries ℱ 1 = derivedSubmodule ℱ ⊓ P.π.kerSubmodule := by
    rw [lowerCentralSeries_one, inf_comm]
  let eTop :
      ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ 1) ≃ₗ[R]
        ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule) :=
    LinearEquiv.ofEq _ _ heq
  Submodule.Quotient.equiv _ _ eTop (by
    ext ⟨y, hy⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz⟩, hz', hzy⟩
      have hyz : z = y := congrArg Subtype.val hzy
      exact hyz ▸ hz'
    · intro hy'
      exact ⟨⟨y, (heq ▸ hy : y ∈ P.π.kerSubmodule ⊓ lowerCentralSeries ℱ 1)⟩, hy', rfl⟩)

end CNilpotentMultiplierDefs

/-! ### Lemma `\label{p11}`(1): Exact sequence for an arbitrary graded ideal -/

section ExactSequenceOne

variable {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
  [AddCommGroup F'] [Module F F']
  {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
  [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]

private lemma isGradedIdeal_comap (f : Hom _ ℱ ℒ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M) :
    IsGradedIdeal ℱ (M.comap f.toLinearMap) :=
  (isGradedIdeal_iff ℱ).mpr
    ⟨fun i x hx ↦ by
       rw [Submodule.mem_comap, Hom.toLinearMap_apply, ← f.proj_map i x]
       exact hM.isGradedSubmodule i (f x) hx,
     fun x hx y ↦ by
       rw [Submodule.mem_comap, Hom.toLinearMap_apply, f.map_bracket]
       exact hM.bracket_mem_left hx (f y)⟩

private lemma quotient_ker_eq_comap (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} (hM : IsGradedIdeal ℒ M) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    (P.quotient hM).π.kerSubmodule = M.comap P.π.toLinearMap := by
  intro _ _
  ext x
  rw [Hom.mem_kerSubmodule_iff, FreePresentation.quotient_π_apply, mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Hom.toLinearMap_apply]

/-- The restriction map `θ_c : γ_{c + 1}(S, F) →ₗ[F] M` induced by `P.π`, where
`S = M.comap P.π.toLinearMap` (`\label{p11}`(1)). -/
def cThetaMap (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ) :
    ↥(relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c) →ₗ[F] ↥M :=
  (P.π.toLinearMap.comp
      (relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c).subtype).codRestrict
    M fun x ↦
      relativeLowerCentralSeries_le_of_isGradedIdeal ℒ hM c
        (map_relativeLowerCentralSeries_le P.π (Submodule.map_comap_le _ _) c ⟨x.1, x.2, rfl⟩)

/-- The canonical map `ι_c : LinearMap.ker (cThetaMap P hM c) →ₗ[F] cNilpotentMultiplier P c`
(`\label{p11}`(1)). -/
def cKerThetaIncl (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M)
    (c : ℕ) :
    LinearMap.ker (cThetaMap P hM c) →ₗ[F] cNilpotentMultiplier P c where
  toFun x :=
    cNilpotentMultiplier.mk P c
      ⟨x.1.1,
       P.π.mem_kerSubmodule_iff.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.2)),
       relativeLowerCentralSeries_le_lowerCentralSeries ℱ (M.comap P.π.toLinearMap) c x.1.2⟩
  map_add' x y :=
    (congrArg (cNilpotentMultiplier.mk P c)
      (Subtype.ext (rfl : (x + y).1.1 = x.1.1 + y.1.1))).trans
      (cNilpotentMultiplier.mk_add P c _ _)
  map_smul' r x :=
    (congrArg (cNilpotentMultiplier.mk P c)
      (Subtype.ext (rfl : (r • x).1.1 = r • x.1.1))).trans
      (cNilpotentMultiplier.mk_smul P c r
        ⟨x.1.1, P.π.mem_kerSubmodule_iff.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.2)),
          relativeLowerCentralSeries_le_lowerCentralSeries ℱ
            (M.comap P.π.toLinearMap) c x.1.2⟩)

/-- The quotient presentation map `φ_c : cNilpotentMultiplier P c →ₗ[F]
cNilpotentMultiplier (P.quotient hM) c` (`\label{p11}`(1)). -/
def cQuotientMultiplierMap (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M)
    (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    cNilpotentMultiplier P c →ₗ[F] cNilpotentMultiplier (P.quotient hM) c :=
  let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
  let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
  have hker : P.π.kerSubmodule ≤ (P.quotient hM).π.kerSubmodule := fun x hx ↦ by
    rw [quotient_ker_eq_comap P hM, Submodule.mem_comap, Hom.toLinearMap_apply,
      P.π.mem_kerSubmodule_iff.mp hx]
    exact zero_mem M
  Submodule.mapQ
    ((relativeLowerCentralSeries ℱ P.π.kerSubmodule c).comap
      (P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype)
    ((relativeLowerCentralSeries ℱ (P.quotient hM).π.kerSubmodule c).comap
      ((P.quotient hM).π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype)
    (Submodule.inclusion (inf_le_inf_right _ hker))
    (fun _ hx ↦ relativeLowerCentralSeries_mono ℱ hker c hx)

/-- The transgression map `δ_c : cNilpotentMultiplier (P.quotient hM) c →ₗ[F]
(M ⊓ lowerCentralSeries ℒ c) ⧸ γ_{c + 1}(M, L)` (`\label{p11}`(1)). -/
def cTransgressionMap (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M)
    (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    cNilpotentMultiplier (P.quotient hM) c →ₗ[F]
      ↥(M ⊓ lowerCentralSeries ℒ c) ⧸
        ((relativeLowerCentralSeries ℒ M c).comap (M ⊓ lowerCentralSeries ℒ c).subtype) :=
  let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
  let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
  have hS : (P.quotient hM).π.kerSubmodule = M.comap P.π.toLinearMap :=
    quotient_ker_eq_comap P hM
  Submodule.mapQ
    ((relativeLowerCentralSeries ℱ (P.quotient hM).π.kerSubmodule c).comap
      ((P.quotient hM).π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype)
    ((relativeLowerCentralSeries ℒ M c).comap (M ⊓ lowerCentralSeries ℒ c).subtype)
    ((P.π.toLinearMap.comp
      ((P.quotient hM).π.kerSubmodule ⊓ lowerCentralSeries ℱ c).subtype).codRestrict
      (M ⊓ lowerCentralSeries ℒ c) fun x ↦
        ⟨by
           have hxS : (x : F') ∈ M.comap P.π.toLinearMap := hS ▸ x.2.1
           exact hxS,
         map_lowerCentralSeries_le P.π c ⟨x.1, x.2.2, rfl⟩⟩)
    (fun x hx ↦ by
      rw [Submodule.mem_comap]
      change P.π x.1 ∈ relativeLowerCentralSeries ℒ M c
      have hx' : x.1 ∈ relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c := hS ▸ hx
      exact map_relativeLowerCentralSeries_le P.π (Submodule.map_comap_le _ _) c ⟨x.1, hx', rfl⟩)

private lemma cQuotientMultiplierMap_mk (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ)
    (x : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    cQuotientMultiplierMap P hM c (cNilpotentMultiplier.mk P c x) =
      cNilpotentMultiplier.mk (P.quotient hM) c
        ⟨x.1, by
          change x.1 ∈ (P.quotient hM).π.kerSubmodule
          rw [quotient_ker_eq_comap P hM, Submodule.mem_comap, Hom.toLinearMap_apply,
            P.π.mem_kerSubmodule_iff.mp x.2.1]
          exact zero_mem M, x.2.2⟩ := by
  intro _ _
  rw [cNilpotentMultiplier.mk_def, cNilpotentMultiplier.mk_def]
  rfl

private lemma cTransgressionMap_mk (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    ∀ x : ↥((P.quotient hM).π.kerSubmodule ⊓ lowerCentralSeries ℱ c),
      cTransgressionMap P hM c (cNilpotentMultiplier.mk (P.quotient hM) c x) =
        Submodule.Quotient.mk
          ⟨P.π x.1, by
            have hxS : (x : F') ∈ M.comap P.π.toLinearMap := quotient_ker_eq_comap P hM ▸ x.2.1
            exact hxS,
           map_lowerCentralSeries_le P.π c ⟨x.1, x.2.2, rfl⟩⟩ := by
  intro _ _ x
  rw [cNilpotentMultiplier.mk_def]
  rfl

/-- Exactness at `cNilpotentMultiplier P c` in Lemma `\label{p11}`(1). -/
theorem range_cKerThetaIncl_eq_ker_cQuotientMultiplierMap
    (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    LinearMap.range (cKerThetaIncl P hM c) =
      LinearMap.ker (cQuotientMultiplierMap P hM c) := by
  intro _ _
  have hS : (P.quotient hM).π.kerSubmodule = M.comap P.π.toLinearMap :=
    quotient_ker_eq_comap P hM
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change cQuotientMultiplierMap P hM c (cNilpotentMultiplier.mk P c ⟨x.1.1, _⟩) = 0
    rw [cQuotientMultiplierMap_mk P hM c, cNilpotentMultiplier.mk_eq_zero_iff]
    change x.1.1 ∈ relativeLowerCentralSeries ℱ (P.quotient hM).π.kerSubmodule c
    rw [hS]
    exact x.1.2
  · intro q hq
    rcases cNilpotentMultiplier.mk_surjective P c q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, cQuotientMultiplierMap_mk P hM c,
      cNilpotentMultiplier.mk_eq_zero_iff] at hq
    have hxS : x.1 ∈ relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c := hS ▸ hq
    refine ⟨⟨⟨x.1, hxS⟩,
      LinearMap.mem_ker.mpr (Subtype.ext (P.π.mem_kerSubmodule_iff.mp x.2.1))⟩, ?_⟩
    exact congrArg (cNilpotentMultiplier.mk P c) (Subtype.ext rfl)

/-- Exactness at `cNilpotentMultiplier (P.quotient hM) c` in Lemma `\label{p11}`(1). -/
theorem range_cQuotientMultiplierMap_eq_ker_cTransgressionMap
    (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    LinearMap.range (cQuotientMultiplierMap P hM c) =
      LinearMap.ker (cTransgressionMap P hM c) := by
  intro _ _
  have hS : (P.quotient hM).π.kerSubmodule = M.comap P.π.toLinearMap :=
    quotient_ker_eq_comap P hM
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    rcases cNilpotentMultiplier.mk_surjective P c q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, cQuotientMultiplierMap_mk P hM c, cTransgressionMap_mk P hM c,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change P.π x.1 ∈ relativeLowerCentralSeries ℒ M c
    rw [P.π.mem_kerSubmodule_iff.mp x.2.1]
    exact zero_mem _
  · intro q hq
    rcases cNilpotentMultiplier.mk_surjective (P.quotient hM) c q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, cTransgressionMap_mk P hM c, Submodule.Quotient.mk_eq_zero] at hq
    have hmem : P.π x.1 ∈ relativeLowerCentralSeries ℒ M c := hq
    have hmapS : (M.comap P.π.toLinearMap).map P.π.toLinearMap = M :=
      Submodule.map_comap_eq_of_surjective P.surjective M
    have hmem' : P.π x.1 ∈
        (relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c).map P.π.toLinearMap := by
      rw [map_relativeLowerCentralSeries_eq_of_surjective P.π P.surjective, hmapS]
      exact hmem
    rcases hmem' with ⟨u, huS, hux⟩
    change P.π u = P.π x.1 at hux
    have hu_ker : u ∈ (P.quotient hM).π.kerSubmodule := by
      rw [hS]
      exact relativeLowerCentralSeries_le_of_isGradedIdeal ℱ (isGradedIdeal_comap P.π hM) c huS
    have hy_ker : x.1 - u ∈ P.π.kerSubmodule :=
      P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, hux, sub_self])
    have hy_lcs : x.1 - u ∈ lowerCentralSeries ℱ c :=
      sub_mem x.2.2 (relativeLowerCentralSeries_le_lowerCentralSeries ℱ _ c huS)
    refine ⟨cNilpotentMultiplier.mk P c ⟨x.1 - u, hy_ker, hy_lcs⟩, ?_⟩
    rw [cQuotientMultiplierMap_mk P hM c]
    refine (cNilpotentMultiplier.mk_eq_iff (P.quotient hM) c _ x).mpr ?_
    change (x.1 - u) - x.1 ∈ relativeLowerCentralSeries ℱ (P.quotient hM).π.kerSubmodule c
    rw [sub_sub_cancel_left, hS]
    exact neg_mem huS

/-- Surjectivity of `cTransgressionMap` at the right end of Lemma `\label{p11}`(1). -/
theorem cTransgressionMap_surjective
    (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    Function.Surjective (cTransgressionMap P hM c) := by
  intro _ _ q
  have hS : (P.quotient hM).π.kerSubmodule = M.comap P.π.toLinearMap :=
    quotient_ker_eq_comap P hM
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨m, hmM, hmγ⟩, rfl⟩
  rw [← map_lowerCentralSeries_eq_of_surjective P.π P.surjective c] at hmγ
  rcases hmγ with ⟨x, hxγ, hxm⟩
  change P.π x = m at hxm
  have hxS : x ∈ (P.quotient hM).π.kerSubmodule := by
    rw [hS, Submodule.mem_comap, Hom.toLinearMap_apply, hxm]
    exact hmM
  refine ⟨cNilpotentMultiplier.mk (P.quotient hM) c ⟨x, hxS, hxγ⟩, ?_⟩
  rw [cTransgressionMap_mk P hM c]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hxm)

/-- **Lemma 1.5(1) (`\label{p11}`, `main.tex:213`)**: For any graded ideal `M` of `(L, ℒ)` and
`c : ℕ`, the sequence `ker(θ_c) → M^{(c)}(L) → M^{(c)}(L ⧸ M) →
(M ⊓ γ_{c + 1}(L)) ⧸ γ_{c + 1}(M, L) → 0` is exact. -/
theorem cNilpotentMultiplier_exact_seq_one
    (P : FreePresentation ℒ ℱ) {M : Submodule F L} (hM : IsGradedIdeal ℒ M) (c : ℕ) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM
    LinearMap.range (cKerThetaIncl P hM c) = LinearMap.ker (cQuotientMultiplierMap P hM c) ∧
    LinearMap.range (cQuotientMultiplierMap P hM c) = LinearMap.ker (cTransgressionMap P hM c) ∧
    Function.Surjective (cTransgressionMap P hM c) :=
  ⟨range_cKerThetaIncl_eq_ker_cQuotientMultiplierMap P hM c,
   range_cQuotientMultiplierMap_eq_ker_cTransgressionMap P hM c,
   cTransgressionMap_surjective P hM c⟩

end ExactSequenceOne

/-! ### Lemma `\label{p11}`(2): Graded Leibniz inclusion and `n`-central exact sequence -/

section ExactSequenceTwo

section Leibniz

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- **Graded Three Subgroups / Leibniz inclusion**: for a graded ideal `I` of `(L, ℒ)`,
`[γ_{k + 1}(I, L), γ_{m + 1}(L)] ≤ γ_{k + m + 2}(I, L)`. -/
theorem bracket_mem_relativeLowerCentralSeries_add_one
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (k m : ℕ)
    {a b : L} (ha : a ∈ relativeLowerCentralSeries ℒ I k)
    (hb : b ∈ lowerCentralSeries ℒ m) :
    bracket ℒ a b ∈ relativeLowerCentralSeries ℒ I (k + m + 1) := by
  induction m generalizing k a b with
  | zero =>
    exact bracket_mem_bracketIdeal_right ℒ
      (isGradedSubmodule_relativeLowerCentralSeries ℒ hI.isGradedSubmodule k) ha b
  | succ m ih =>
    rw [lowerCentralSeries_succ, bracketIdeal_def] at hb
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
      rw [map_add]; exact add_mem hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hb
    rintro _ ⟨x, y, hy, rfl⟩
    have hhom : ∀ {i j : ZMod 2} {p q : L},
        p ∈ ℒ i → p ∈ relativeLowerCentralSeries ℒ I k → q ∈ ℒ j →
          bracket ℒ p (bracket ℒ q y) ∈ relativeLowerCentralSeries ℒ I (k + (m + 1) + 1) := by
      intro i j p q hp hpI hq
      have hjac : bracket ℒ p (bracket ℒ q y) =
          bracket ℒ (bracket ℒ p q) y + koszulSign i j • bracket ℒ q (bracket ℒ p y) :=
        bracket_jacobi y hp hq
      rw [hjac, Units.smul_def]
      have h1 : bracket ℒ (bracket ℒ p q) y ∈ relativeLowerCentralSeries ℒ I (k + (m + 1) + 1) := by
        have hpq : bracket ℒ p q ∈ relativeLowerCentralSeries ℒ I (k + 1) :=
          bracket_mem_bracketIdeal_right ℒ
            (isGradedSubmodule_relativeLowerCentralSeries ℒ hI.isGradedSubmodule k) hpI q
        have h1' := ih (k + 1) hpq hy
        rwa [show k + 1 + m + 1 = k + (m + 1) + 1 by omega] at h1'
      have h2 : bracket ℒ q (bracket ℒ p y) ∈ relativeLowerCentralSeries ℒ I (k + (m + 1) + 1) := by
        have hpy : bracket ℒ p y ∈ relativeLowerCentralSeries ℒ I (k + m + 1) := ih k hpI hy
        have h2' := bracket_mem_bracketIdeal ℒ q hpy
        rwa [← relativeLowerCentralSeries_succ ℒ I (k + m + 1),
          show k + m + 1 + 1 = k + (m + 1) + 1 by omega] at h2'
      exact add_mem h1 (zsmul_mem h2 _)
    have ha0 := isGradedSubmodule_relativeLowerCentralSeries ℒ hI.isGradedSubmodule k 0 a ha
    have ha1 := isGradedSubmodule_relativeLowerCentralSeries ℒ hI.isGradedSubmodule k 1 a ha
    rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ x]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
      exact hhom (proj_mem ℒ _ _) (by first | exact ha0 | exact ha1) (proj_mem ℒ _ _)

/-- Relaxed index form `[γ_{k + 1}(I, L), γ_{m + 1}(L)] ≤ γ_{k + m + 1}(I, L)`. -/
theorem bracket_mem_relativeLowerCentralSeries_add
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (k m : ℕ)
    {a b : L} (ha : a ∈ relativeLowerCentralSeries ℒ I k)
    (hb : b ∈ lowerCentralSeries ℒ m) :
    bracket ℒ a b ∈ relativeLowerCentralSeries ℒ I (k + m) :=
  relativeLowerCentralSeries_antitone ℒ hI (Nat.le_succ (k + m))
    (bracket_mem_relativeLowerCentralSeries_add_one ℒ hI k m ha hb)

end Leibniz

section IteratedBracket

variable {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
  [AddCommGroup F'] [Module F F']
  {ℒ : ZMod 2 → Submodule F L}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

/-- Left-nested `c`-fold iterated superbracket `[...[s, x_0], ..., x_{c - 1}]`. -/
@[expose] def iterBracket (ℱ : ZMod 2 → Submodule F F')
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ] :
    ∀ (c : ℕ), F' → (Fin c → F') → F'
  | 0, s, _ => s
  | c + 1, s, xs => bracket ℱ (iterBracket ℱ c s (Fin.init xs)) (xs (Fin.last c))

variable {ℱ : ZMod 2 → Submodule F F'} [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]

/-- Base case `iterBracket ℱ 0 s xs = s`. -/
@[simp] theorem iterBracket_zero (s : F') (xs : Fin 0 → F') :
    iterBracket ℱ 0 s xs = s := rfl

/-- Recursive step `iterBracket ℱ (c + 1) s xs =
bracket ℱ (iterBracket ℱ c s (Fin.init xs)) (xs (Fin.last c))`. -/
@[simp] theorem iterBracket_succ (c : ℕ) (s : F') (xs : Fin (c + 1) → F') :
    iterBracket ℱ (c + 1) s xs =
      bracket ℱ (iterBracket ℱ c s (Fin.init xs)) (xs (Fin.last c)) := rfl

private lemma iterBracket_add_left (c : ℕ) (s₁ s₂ : F') (xs : Fin c → F') :
    iterBracket ℱ c (s₁ + s₂) xs = iterBracket ℱ c s₁ xs + iterBracket ℱ c s₂ xs := by
  induction c with
  | zero => rfl
  | succ c ih => simp [ih]

private lemma iterBracket_smul_left (c : ℕ) (r : F) (s : F') (xs : Fin c → F') :
    iterBracket ℱ c (r • s) xs = r • iterBracket ℱ c s xs := by
  induction c with
  | zero => rfl
  | succ c ih => simp [ih]

private lemma iterBracket_update_add (c : ℕ) (s : F') (xs : Fin c → F') (i : Fin c) (x y : F') :
    iterBracket ℱ c s (Function.update xs i (x + y)) =
      iterBracket ℱ c s (Function.update xs i x) + iterBracket ℱ c s (Function.update xs i y) := by
  induction c with
  | zero => exact Fin.elim0 i
  | succ c ih =>
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.init_update_last]
    · intro j
      have hinit : ∀ z : F', Fin.init (Function.update xs j.castSucc z) =
          Function.update (Fin.init xs) j z := fun z ↦ by
        ext k; simp [Fin.init, Function.update_apply]
      have hlast : ∀ z : F', Function.update xs j.castSucc z (Fin.last c) = xs (Fin.last c) :=
        fun z ↦ Function.update_of_ne (Fin.castSucc_ne_last j).symm z xs
      simp [hinit, hlast, ih]

private lemma iterBracket_update_smul (c : ℕ) (s : F') (xs : Fin c → F') (i : Fin c) (r : F)
    (x : F') :
    iterBracket ℱ c s (Function.update xs i (r • x)) =
      r • iterBracket ℱ c s (Function.update xs i x) := by
  induction c with
  | zero => exact Fin.elim0 i
  | succ c ih =>
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.init_update_last]
    · intro j
      have hinit : ∀ z : F', Fin.init (Function.update xs j.castSucc z) =
          Function.update (Fin.init xs) j z := fun z ↦ by
        ext k; simp [Fin.init, Function.update_apply]
      have hlast : ∀ z : F', Function.update xs j.castSucc z (Fin.last c) = xs (Fin.last c) :=
        fun z ↦ Function.update_of_ne (Fin.castSucc_ne_last j).symm z xs
      simp [hinit, hlast, ih]

private lemma iterBracket_mem_relativeLowerCentralSeries {I : Submodule F F'}
    (hI : IsGradedSubmodule ℱ I) (c : ℕ) {s : F'} (hs : s ∈ I) (xs : Fin c → F') :
    iterBracket ℱ c s xs ∈ relativeLowerCentralSeries ℱ I c := by
  induction c with
  | zero => exact hs
  | succ c ih =>
    exact bracket_mem_bracketIdeal_right ℱ (isGradedSubmodule_relativeLowerCentralSeries ℱ hI c)
      (ih (Fin.init xs)) (xs (Fin.last c))

private lemma iterBracket_mem_of_slot_mem_lcs {I : Submodule F F'}
    (hI : IsGradedIdeal ℱ I) (c n : ℕ) {s : F'} (hs : s ∈ I) (xs : Fin c → F')
    {i : Fin c} (hi : xs i ∈ lowerCentralSeries ℱ n) :
    iterBracket ℱ c s xs ∈ relativeLowerCentralSeries ℱ I (c + n) := by
  induction c with
  | zero => exact Fin.elim0 i
  | succ c ih =>
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have hprev :=
        iterBracket_mem_relativeLowerCentralSeries hI.isGradedSubmodule c hs (Fin.init xs)
      have hbr := bracket_mem_relativeLowerCentralSeries_add_one ℱ hI c n hprev hlast
      rwa [show c + n + 1 = c + 1 + n by omega] at hbr
    · intro j hj
      have hprev := ih (Fin.init xs) hj
      have hbr := bracket_mem_bracketIdeal_right ℱ
        (isGradedSubmodule_relativeLowerCentralSeries ℱ hI.isGradedSubmodule (c + n))
        hprev (xs (Fin.last c))
      rwa [← relativeLowerCentralSeries_succ ℱ I (c + n),
        show c + n + 1 = c + 1 + n by omega] at hbr

private lemma iterBracket_mem_of_slot_mem_ker (P : FreePresentation ℒ ℱ) (c : ℕ) (s : F')
    (xs : Fin c → F') {i : Fin c} (hi : xs i ∈ P.π.kerSubmodule) :
    iterBracket ℱ c s xs ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule c := by
  induction c with
  | zero => exact Fin.elim0 i
  | succ c ih =>
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have hprev : iterBracket ℱ c s (Fin.init xs) ∈ lowerCentralSeries ℱ c := by
        rw [← relativeLowerCentralSeries_top ℱ c]
        exact iterBracket_mem_relativeLowerCentralSeries
          (isGradedIdeal_top ℱ).isGradedSubmodule c trivial (Fin.init xs)
      have hhom : ∀ {p q : ZMod 2} {a b : F'}, a ∈ ℱ p → a ∈ lowerCentralSeries ℱ c →
          b ∈ ℱ q → b ∈ P.π.kerSubmodule →
          bracket ℱ a b ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule (c + 1) := by
        intro p q a b ha ha_lcs hb hbR
        rw [bracket_skew ha hb, Units.smul_def]
        have hba := bracket_mem_relativeLowerCentralSeries_add_one ℱ
          P.π.isGradedIdeal_kerSubmodule 0 c hbR ha_lcs
        rw [zero_add] at hba
        exact neg_mem (zsmul_mem hba _)
      have hprev_graded : IsGradedSubmodule ℱ (lowerCentralSeries ℱ c) := by
        rw [← relativeLowerCentralSeries_top ℱ c]
        exact isGradedSubmodule_relativeLowerCentralSeries ℱ
          (isGradedIdeal_top ℱ).isGradedSubmodule c
      have ha0 := hprev_graded 0 _ hprev
      have ha1 := hprev_graded 1 _ hprev
      have hr0 := P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule 0 _ hlast
      have hr1 := P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule 1 _ hlast
      rw [iterBracket_succ, ← proj_zero_add_proj_one ℱ (iterBracket ℱ c s (Fin.init xs)),
        ← proj_zero_add_proj_one ℱ (xs (Fin.last c))]
      simp only [map_add, LinearMap.add_apply]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
        exact hhom (proj_mem ℱ _ _) (by first | exact ha0 | exact ha1)
          (proj_mem ℱ _ _) (by first | exact hr0 | exact hr1)
    · intro j hj
      exact bracket_mem_bracketIdeal_right ℱ
        (isGradedSubmodule_relativeLowerCentralSeries ℱ
          P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule c)
        (ih (Fin.init xs) hj) (xs (Fin.last c))

private lemma mem_mul_domain_of_mem_rel_comap (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c)
    {w : F'} (hw : w ∈ relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c) :
    w ∈ P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c := by
  have hS_ideal : IsGradedIdeal ℱ (M.comap P.π.toLinearMap) :=
    isGradedIdeal_comap P.π hM.isGradedIdeal
  have hSn_ker :
      relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) n ≤ P.π.kerSubmodule := by
    intro y hy
    rw [Hom.mem_kerSubmodule_iff, ← Submodule.mem_bot (R := F),
      ← hM.relativeLowerCentralSeries_eq_bot]
    exact map_relativeLowerCentralSeries_le P.π (Submodule.map_comap_le _ _) n ⟨y, hy, rfl⟩
  exact ⟨hSn_ker (relativeLowerCentralSeries_antitone ℱ hS_ideal hnc hw),
    relativeLowerCentralSeries_le_lowerCentralSeries ℱ _ c hw⟩

/-- For an `n`-central ideal `M` with `n ≤ c` and `P.π s ∈ M`, the `c`-fold iterated bracket
`iterBracket ℱ c s xs` lies in `P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c`. -/
theorem iterBracket_mem_mul_domain (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c)
    {s : F'} (hs : P.π s ∈ M) (xs : Fin c → F') :
    iterBracket ℱ c s xs ∈ P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c :=
  mem_mul_domain_of_mem_rel_comap P hM hnc
    (iterBracket_mem_relativeLowerCentralSeries
      (isGradedIdeal_comap P.π hM.isGradedIdeal).isGradedSubmodule c hs xs)

private lemma iterBracket_sub_mem_ker (P : FreePresentation ℒ ℱ) (c : ℕ)
    {s₁ s₂ : F'} (h : P.π s₁ = P.π s₂) (xs : Fin c → F') :
    iterBracket ℱ c s₁ xs - iterBracket ℱ c s₂ xs ∈
      relativeLowerCentralSeries ℱ P.π.kerSubmodule c := by
  rw [sub_eq_add_neg, ← neg_one_smul F, ← iterBracket_smul_left, ← iterBracket_add_left]
  exact iterBracket_mem_relativeLowerCentralSeries
    P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule c
    (P.π.mem_kerSubmodule_iff.mpr (by rw [map_add, map_smul, h]; module)) xs

private noncomputable def cCentralExtensionRaw (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c) :
    (Fin c → F') →ₘₗ[F] (↥M →ₗ[F] cNilpotentMultiplier P c) where
  toFun xs :=
    { toFun := fun m ↦
        let s := Classical.choose (P.surjective m.1)
        have hs : P.π s = m.1 := Classical.choose_spec (P.surjective m.1)
        cNilpotentMultiplier.mk P c
          ⟨iterBracket ℱ c s xs, iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) xs⟩
      map_add' := fun m₁ m₂ ↦ by
        let s₁ := Classical.choose (P.surjective m₁.1)
        have hs₁ : P.π s₁ = m₁.1 := Classical.choose_spec (P.surjective m₁.1)
        let s₂ := Classical.choose (P.surjective m₂.1)
        have hs₂ : P.π s₂ = m₂.1 := Classical.choose_spec (P.surjective m₂.1)
        let s₁₂ := Classical.choose (P.surjective (m₁ + m₂).1)
        have hs₁₂ : P.π s₁₂ = (m₁ + m₂).1 := Classical.choose_spec (P.surjective (m₁ + m₂).1)
        have hπ : P.π s₁₂ = P.π (s₁ + s₂) := by rw [map_add, hs₁₂, hs₁, hs₂]; rfl
        let t₁ : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
          ⟨iterBracket ℱ c s₁ xs, iterBracket_mem_mul_domain P hM hnc (hs₁ ▸ m₁.2) xs⟩
        let t₂ : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
          ⟨iterBracket ℱ c s₂ xs, iterBracket_mem_mul_domain P hM hnc (hs₂ ▸ m₂.2) xs⟩
        let t₁₂ : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
          ⟨iterBracket ℱ c s₁₂ xs, iterBracket_mem_mul_domain P hM hnc (hs₁₂ ▸ (m₁ + m₂).2) xs⟩
        have hmem : (t₁₂ - (t₁ + t₂)).1 ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule c := by
          change iterBracket ℱ c s₁₂ xs -
            (iterBracket ℱ c s₁ xs + iterBracket ℱ c s₂ xs) ∈
              relativeLowerCentralSeries ℱ P.π.kerSubmodule c
          rw [← iterBracket_add_left]
          exact iterBracket_sub_mem_ker P c hπ xs
        exact ((cNilpotentMultiplier.mk_eq_iff P c t₁₂ (t₁ + t₂)).mpr hmem).trans
          (cNilpotentMultiplier.mk_add P c t₁ t₂)
      map_smul' := fun r m ↦ by
        let s := Classical.choose (P.surjective m.1)
        have hs : P.π s = m.1 := Classical.choose_spec (P.surjective m.1)
        let sr := Classical.choose (P.surjective (r • m).1)
        have hsr : P.π sr = (r • m).1 := Classical.choose_spec (P.surjective (r • m).1)
        have hπ : P.π sr = P.π (r • s) := by rw [map_smul, hsr, hs]; rfl
        let t : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
          ⟨iterBracket ℱ c s xs, iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) xs⟩
        let tr : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
          ⟨iterBracket ℱ c sr xs, iterBracket_mem_mul_domain P hM hnc (hsr ▸ (r • m).2) xs⟩
        have hmem : (tr - r • t).1 ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule c := by
          change iterBracket ℱ c sr xs - r • iterBracket ℱ c s xs ∈
            relativeLowerCentralSeries ℱ P.π.kerSubmodule c
          rw [← iterBracket_smul_left]
          exact iterBracket_sub_mem_ker P c hπ xs
        rw [RingHom.id_apply]
        exact ((cNilpotentMultiplier.mk_eq_iff P c tr (r • t)).mpr hmem).trans
          (cNilpotentMultiplier.mk_smul P c r t) }
  map_update_add' := fun {inst} xs i x y ↦ by
    have hinst : inst = instDecidableEqFin c := Subsingleton.elim _ _
    subst hinst
    ext m
    let s := Classical.choose (P.surjective m.1)
    have hs : P.π s = m.1 := Classical.choose_spec (P.surjective m.1)
    let tx : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
      ⟨iterBracket ℱ c s (Function.update xs i x),
       iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) _⟩
    let ty : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
      ⟨iterBracket ℱ c s (Function.update xs i y),
       iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) _⟩
    let txy : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
      ⟨iterBracket ℱ c s (Function.update xs i (x + y)),
       iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) _⟩
    have hxy : txy = tx + ty := Subtype.ext (iterBracket_update_add c s xs i x y)
    exact (congrArg (cNilpotentMultiplier.mk P c) hxy).trans (cNilpotentMultiplier.mk_add P c tx ty)
  map_update_smul' := fun {inst} xs i r x ↦ by
    have hinst : inst = instDecidableEqFin c := Subsingleton.elim _ _
    subst hinst
    ext m
    let s := Classical.choose (P.surjective m.1)
    have hs : P.π s = m.1 := Classical.choose_spec (P.surjective m.1)
    let tx : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
      ⟨iterBracket ℱ c s (Function.update xs i x),
       iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) _⟩
    let trx : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
      ⟨iterBracket ℱ c s (Function.update xs i (r • x)),
       iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) _⟩
    have hrx : trx = r • tx := Subtype.ext (iterBracket_update_smul c s xs i r x)
    exact (congrArg (cNilpotentMultiplier.mk P c) hrx).trans
      (cNilpotentMultiplier.mk_smul P c r tx)

private lemma cCentralExtensionRaw_apply (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c)
    {s : F'} (hs : P.π s ∈ M) (xs : Fin c → F') :
    cCentralExtensionRaw P hM hnc xs ⟨P.π s, hs⟩ =
      cNilpotentMultiplier.mk P c
        ⟨iterBracket ℱ c s xs, iterBracket_mem_mul_domain P hM hnc hs xs⟩ := by
  dsimp [cCentralExtensionRaw]
  let s₀ := Classical.choose (P.surjective (P.π s))
  have hs₀ : P.π s₀ = P.π s := Classical.choose_spec (P.surjective (P.π s))
  let t₀ : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
    ⟨iterBracket ℱ c s₀ xs, iterBracket_mem_mul_domain P hM hnc (hs₀ ▸ hs) xs⟩
  let t : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
    ⟨iterBracket ℱ c s xs, iterBracket_mem_mul_domain P hM hnc hs xs⟩
  exact (cNilpotentMultiplier.mk_eq_iff P c t₀ t).mpr (iterBracket_sub_mem_ker P c hs₀ xs)

private lemma cCentralExtensionRaw_eq_zero_of_slot_mem (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c)
    (xs : Fin c → F') {i : Fin c} (hi : P.π (xs i) ∈ lowerCentralSeries ℒ n) :
    cCentralExtensionRaw P hM hnc xs = 0 := by
  have hS_ideal : IsGradedIdeal ℱ (M.comap P.π.toLinearMap) :=
    isGradedIdeal_comap P.π hM.isGradedIdeal
  rw [← map_lowerCentralSeries_eq_of_surjective P.π P.surjective n] at hi
  rcases hi with ⟨y, hyγ, hyx⟩
  have hr : xs i - y ∈ P.π.kerSubmodule :=
    P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hyx.symm)
  have hupd : xs = Function.update xs i (y + (xs i - y)) := by
    rw [add_sub_cancel, Function.update_eq_self]
  ext m
  rcases P.surjective m.1 with ⟨s, hs⟩
  have hm : m = ⟨P.π s, hs ▸ m.2⟩ := Subtype.ext hs.symm
  rw [hm, cCentralExtensionRaw_apply P hM hnc (hs ▸ m.2) xs, LinearMap.zero_apply,
    cNilpotentMultiplier.mk_eq_zero_iff]
  change iterBracket ℱ c s xs ∈ relativeLowerCentralSeries ℱ P.π.kerSubmodule c
  rw [hupd, iterBracket_update_add]
  refine add_mem ?_
    (iterBracket_mem_of_slot_mem_ker P c s (Function.update xs i (xs i - y)) (i := i)
      (by rw [Function.update_self]; exact hr))
  have h1 := iterBracket_mem_of_slot_mem_lcs hS_ideal c n (hs ▸ m.2)
    (Function.update xs i y) (i := i) (by rw [Function.update_self]; exact hyγ)
  rw [relativeLowerCentralSeries_add] at h1
  refine relativeLowerCentralSeries_mono ℱ (fun z hz ↦ ?_) c h1
  rw [Hom.mem_kerSubmodule_iff, ← Submodule.mem_bot (R := F),
    ← hM.relativeLowerCentralSeries_eq_bot]
  exact map_relativeLowerCentralSeries_le P.π (Submodule.map_comap_le _ _) n ⟨z, hz, rfl⟩

private noncomputable def quotLcsSection (P : FreePresentation ℒ ℱ) (n : ℕ) :
    (L ⧸ lowerCentralSeries ℒ n) →ₗ[F] F' :=
  let p : F' →ₗ[F] (L ⧸ lowerCentralSeries ℒ n) :=
    (lowerCentralSeries ℒ n).mkQ.comp P.π.toLinearMap
  have hp : Function.Surjective p :=
    (Submodule.mkQ_surjective _).comp P.surjective
  Classical.choose (LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp))

private lemma quotLcsSection_spec (P : FreePresentation ℒ ℱ) (n : ℕ)
    (q : L ⧸ lowerCentralSeries ℒ n) :
    (lowerCentralSeries ℒ n).mkQ (P.π (quotLcsSection P n q)) = q :=
  DFunLike.congr_fun
    (Classical.choose_spec
      (LinearMap.exists_rightInverse_of_surjective
        ((lowerCentralSeries ℒ n).mkQ.comp P.π.toLinearMap)
        (LinearMap.range_eq_top.mpr ((Submodule.mkQ_surjective _).comp P.surjective)))) q

/-- Canonical `F`-linear map `ψ_c : ↥M ⊗[F] (⨂[F] _ : Fin c, (L ⧸ lowerCentralSeries ℒ n)) →ₗ[F]
cNilpotentMultiplier P c` sending `π(s) ⊗ (⨂_i (π(x_i) + γ_{n + 1}(L)))` to
`[...[s, x_0], ..., x_{c - 1}] + γ_{c + 1}(R, F)` for an `n`-central ideal `M` with `n ≤ c`
(`\label{p11}`(2)). -/
noncomputable def cCentralExtensionMap (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c) :
    ↥M ⊗[F] (⨂[F] _ : Fin c, (L ⧸ lowerCentralSeries ℒ n)) →ₗ[F]
      cNilpotentMultiplier P c :=
  TensorProduct.lift
    ((PiTensorProduct.lift
      ((cCentralExtensionRaw P hM hnc).compLinearMap (fun _ ↦ quotLcsSection P n))).flip)

/-- Evaluation of `cCentralExtensionMap` on pure tensors. -/
@[simp] theorem cCentralExtensionMap_tmul (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c)
    {s : F'} (hs : P.π s ∈ M) (xs : Fin c → F') :
    cCentralExtensionMap P hM hnc
      (⟨P.π s, hs⟩ ⊗ₜ[F]
        PiTensorProduct.tprod F
          (fun i ↦ (Submodule.Quotient.mk (P.π (xs i)) : L ⧸ lowerCentralSeries ℒ n))) =
      cNilpotentMultiplier.mk P c
        ⟨iterBracket ℱ c s xs, iterBracket_mem_mul_domain P hM hnc hs xs⟩ := by
  let sec := quotLcsSection P n
  let ys : Fin c → F' := fun i ↦ sec ((lowerCentralSeries ℒ n).mkQ (P.π (xs i)))
  have hys : ∀ i : Fin c, P.π (ys i - xs i) ∈ lowerCentralSeries ℒ n := fun i ↦ by
    rw [map_sub, ← Submodule.Quotient.mk_eq_zero]
    change (lowerCentralSeries ℒ n).mkQ (P.π (ys i)) -
      (lowerCentralSeries ℒ n).mkQ (P.π (xs i)) = 0
    rw [quotLcsSection_spec, sub_self]
  have hstep : ∀ (k : ℕ) (hk : k ≤ c),
      cCentralExtensionRaw P hM hnc
        (fun i : Fin c ↦ if i.1 < k then ys i else xs i) ⟨P.π s, hs⟩ =
      cCentralExtensionRaw P hM hnc xs ⟨P.π s, hs⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < c := Nat.lt_of_succ_le hk
      let idx : Fin c := ⟨k, hk'⟩
      let ws : Fin c → F' := fun i ↦ if i.1 < k then ys i else xs i
      have hupd1 : (fun i : Fin c ↦ if i.1 < k + 1 then ys i else xs i) =
          Function.update ws idx (xs idx + (ys idx - xs idx)) := by
        ext i
        simp only [ws, Function.update_apply, Fin.ext_iff, idx]
        by_cases hi : i.1 = k
        · subst hi; simp
        · simp only [hi, ↓reduceIte]
          have hiff : i.1 < k + 1 ↔ i.1 < k :=
            ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hi,
            fun h ↦ Nat.lt_succ_of_lt h⟩
          simp [hiff]
      have hupd0 : Function.update ws idx (xs idx) = ws := by
        ext i
        simp only [ws, Function.update_apply, Fin.ext_iff, idx]
        by_cases hi : i.1 = k
        · subst hi; simp
        · simp [hi]
      have hidx : P.π (Function.update ws idx (ys idx - xs idx) idx) ∈ lowerCentralSeries ℒ n := by
        rw [Function.update_self]
        exact hys idx
      have hzero : cCentralExtensionRaw P hM hnc
          (Function.update ws idx (ys idx - xs idx)) ⟨P.π s, hs⟩ = 0 := by
        rw [cCentralExtensionRaw_eq_zero_of_slot_mem P hM hnc _ hidx, LinearMap.zero_apply]
      rw [hupd1, MultilinearMap.map_update_add, LinearMap.add_apply, hzero, add_zero, hupd0]
      exact ih (Nat.le_of_lt hk')
  have heq_all : cCentralExtensionRaw P hM hnc ys ⟨P.π s, hs⟩ =
      cCentralExtensionRaw P hM hnc xs ⟨P.π s, hs⟩ := by
    have h := hstep c le_rfl
    simpa [ys] using h
  rw [cCentralExtensionMap, TensorProduct.lift.tmul, LinearMap.flip_apply,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply]
  exact heq_all.trans (cCentralExtensionRaw_apply P hM hnc hs xs)

private lemma span_iterBracket_eq_relativeLowerCentralSeries (I : Submodule F F')
    (hI : IsGradedSubmodule ℱ I) (c : ℕ) :
    Submodule.span F {z | ∃ s ∈ I, ∃ xs : Fin c → F', iterBracket ℱ c s xs = z} =
      relativeLowerCentralSeries ℱ I c := by
  induction c with
  | zero =>
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, _, rfl⟩
      exact hs
    · exact fun s hs ↦ Submodule.subset_span ⟨s, hs, Fin.elim0, rfl⟩
  | succ c ih =>
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, xs, rfl⟩
      exact iterBracket_mem_relativeLowerCentralSeries hI (c + 1) hs xs
    · rw [relativeLowerCentralSeries_succ, ← ih, bracketIdeal_def, Submodule.span_le]
      rintro _ ⟨x, y, hy, rfl⟩
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [map_add]; exact add_mem hu hv)
        (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hy
      rintro _ ⟨s, hs, xs, rfl⟩
      have hhom : ∀ {p q : ZMod 2} {a b : F'}, a ∈ ℱ p → b ∈ ℱ q →
          b ∈ relativeLowerCentralSeries ℱ I c →
          bracket ℱ a b ∈ Submodule.span F
            {z | ∃ s' ∈ I, ∃ ys : Fin (c + 1) → F', iterBracket ℱ (c + 1) s' ys = z} := by
        intro p q a b ha hb hbI
        rw [bracket_skew ha hb, Units.smul_def]
        refine neg_mem (zsmul_mem ?_ _)
        have hb' : b ∈ Submodule.span F
            {z | ∃ s' ∈ I, ∃ xs' : Fin c → F', iterBracket ℱ c s' xs' = z} := by
          rwa [ih]
        refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
          rw [map_add, LinearMap.add_apply]; exact add_mem hu hv)
          (fun r u _ hu ↦ by rw [map_smul,
            LinearMap.smul_apply]; exact Submodule.smul_mem _ r hu) hb'
        rintro _ ⟨s', hs', xs', rfl⟩
        exact Submodule.subset_span ⟨s', hs', Fin.snoc xs' a, by
          simp [Fin.init_snoc, Fin.snoc_last]⟩
      have hrel : iterBracket ℱ c s xs ∈ relativeLowerCentralSeries ℱ I c :=
        iterBracket_mem_relativeLowerCentralSeries hI c hs xs
      have hb0 := isGradedSubmodule_relativeLowerCentralSeries ℱ hI c 0 _ hrel
      have hb1 := isGradedSubmodule_relativeLowerCentralSeries ℱ hI c 1 _ hrel
      rw [← proj_zero_add_proj_one ℱ x, ← proj_zero_add_proj_one ℱ (iterBracket ℱ c s xs)]
      simp only [map_add, LinearMap.add_apply]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
        exact hhom (proj_mem ℱ _ _) (proj_mem ℱ _ _) (by first | exact hb0 | exact hb1)

/-- Exactness at `cNilpotentMultiplier P c` in Lemma `\label{p11}`(2):
`range (cCentralExtensionMap P hM hnc) = ker (cQuotientMultiplierMap P hM.isGradedIdeal c)`. -/
theorem range_cCentralExtensionMap_eq_ker_cQuotientMultiplierMap
    (P : FreePresentation ℒ ℱ) {M : Submodule F L} {n c : ℕ}
    (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedIdeal.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM.isGradedIdeal
    LinearMap.range (cCentralExtensionMap P hM hnc) =
      LinearMap.ker (cQuotientMultiplierMap P hM.isGradedIdeal c) := by
  intro _ _
  have hS : (P.quotient hM.isGradedIdeal).π.kerSubmodule = M.comap P.π.toLinearMap :=
    quotient_ker_eq_comap P hM.isGradedIdeal
  have hS_ideal : IsGradedIdeal ℱ (M.comap P.π.toLinearMap) :=
    isGradedIdeal_comap P.π hM.isGradedIdeal
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    refine TensorProduct.inductionOn t (fun m z ↦ ?_) (fun u v hu hv ↦ by
      rw [map_add, map_add, hu, hv, add_zero])
    rcases P.surjective m.1 with ⟨s, hs⟩
    have hm : m = ⟨P.π s, hs ▸ m.2⟩ := Subtype.ext hs.symm
    rw [hm]
    refine PiTensorProduct.induction_on z (fun r qs ↦ ?_) (fun u v hu hv ↦ by
      rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, add_zero])
    have hqs : ∀ i : Fin c, ∃ x : F', (lowerCentralSeries ℒ n).mkQ (P.π x) = qs i := fun i ↦ by
      rcases Submodule.Quotient.mk_surjective _ (qs i) with ⟨l, hl⟩
      rcases P.surjective l with ⟨x, rfl⟩
      exact ⟨x, hl⟩
    choose xs hxs using hqs
    have hqs_eq : qs = fun i ↦ (Submodule.Quotient.mk (P.π (xs i)) : L ⧸ lowerCentralSeries ℒ n) :=
      funext fun i ↦ (hxs i).symm
    let elt : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c) :=
      ⟨iterBracket ℱ c s xs, iterBracket_mem_mul_domain P hM hnc (hs ▸ m.2) xs⟩
    rw [hqs_eq, TensorProduct.tmul_smul, map_smul, map_smul, cCentralExtensionMap_tmul P hM hnc,
      cQuotientMultiplierMap_mk P hM.isGradedIdeal c elt, ← cNilpotentMultiplier.mk_smul,
      cNilpotentMultiplier.mk_eq_zero_iff]
    change r • iterBracket ℱ c s xs ∈
      relativeLowerCentralSeries ℱ (P.quotient hM.isGradedIdeal).π.kerSubmodule c
    rw [hS]
    exact Submodule.smul_mem _ r
      (iterBracket_mem_relativeLowerCentralSeries hS_ideal.isGradedSubmodule c
        (show P.π s ∈ M by rw [hs]; exact m.2) xs)
  · intro q hq
    rcases cNilpotentMultiplier.mk_surjective P c q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, cQuotientMultiplierMap_mk P hM.isGradedIdeal c x,
      cNilpotentMultiplier.mk_eq_zero_iff] at hq
    have hxS : x.1 ∈ relativeLowerCentralSeries ℱ (M.comap P.π.toLinearMap) c := hS ▸ hq
    rw [← span_iterBracket_eq_relativeLowerCentralSeries _ hS_ideal.isGradedSubmodule c] at hxS
    have hsub : ∀ w ∈ Submodule.span F
        {z | ∃ s ∈ M.comap P.π.toLinearMap, ∃ xs : Fin c → F', iterBracket ℱ c s xs = z},
        ∀ hw : w ∈ P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c,
          cNilpotentMultiplier.mk P c ⟨w, hw⟩ ∈
            LinearMap.range (cCentralExtensionMap P hM hnc) := by
      intro w hw
      refine Submodule.span_induction
        (p := fun w _ ↦ ∀ hw : w ∈ P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c,
          cNilpotentMultiplier.mk P c ⟨w, hw⟩ ∈ LinearMap.range (cCentralExtensionMap P hM hnc))
        ?_
        (fun hw₀ ↦ ⟨0, by rw [map_zero]; exact (cNilpotentMultiplier.mk_zero P c).symm⟩)
        (fun u v hu_sp hv_sp hu hv hwuv ↦ by
          rw [span_iterBracket_eq_relativeLowerCentralSeries _ hS_ideal.isGradedSubmodule c]
            at hu_sp hv_sp
          have hu' := mem_mul_domain_of_mem_rel_comap P hM hnc hu_sp
          have hv' := mem_mul_domain_of_mem_rel_comap P hM hnc hv_sp
          have heq : (⟨u + v, hwuv⟩ : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) =
              ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
          rw [heq, cNilpotentMultiplier.mk_add]
          exact add_mem (hu hu') (hv hv'))
        (fun r u hu_sp hu hwru ↦ by
          rw [span_iterBracket_eq_relativeLowerCentralSeries _ hS_ideal.isGradedSubmodule c]
            at hu_sp
          have hu' := mem_mul_domain_of_mem_rel_comap P hM hnc hu_sp
          have heq : (⟨r • u, hwru⟩ : ↥(P.π.kerSubmodule ⊓ lowerCentralSeries ℱ c)) =
              r • ⟨u, hu'⟩ := rfl
          rw [heq, cNilpotentMultiplier.mk_smul]
          exact Submodule.smul_mem _ r (hu hu')) hw
      rintro _ ⟨s, hs, xs, rfl⟩ _
      refine ⟨⟨P.π s, hs⟩ ⊗ₜ[F] PiTensorProduct.tprod F
        (fun i ↦ (Submodule.Quotient.mk (P.π (xs i)) : L ⧸ lowerCentralSeries ℒ n)), ?_⟩
      rw [cCentralExtensionMap_tmul P hM hnc]
    exact hsub x.1 hxS x.2

/-- The transgression map
`cNilpotentMultiplier (P.quotient hM.isGradedIdeal) c →ₗ[F] ↥(M ⊓ lowerCentralSeries ℒ c)`
when `M` is an `n`-central ideal with `n ≤ c` (`\label{p11}`(2)). -/
def cNCentralTransgressionMap (P : FreePresentation ℒ ℱ)
    {M : Submodule F L} {n c : ℕ} (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedIdeal.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM.isGradedIdeal
    cNilpotentMultiplier (P.quotient hM.isGradedIdeal) c →ₗ[F]
      ↥(M ⊓ lowerCentralSeries ℒ c) :=
  let _ := decompositionQuotientGrading ℒ hM.isGradedIdeal.isGradedSubmodule
  let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM.isGradedIdeal
  have hMc_bot : relativeLowerCentralSeries ℒ M c = ⊥ :=
    le_bot_iff.mp ((relativeLowerCentralSeries_antitone ℒ hM.isGradedIdeal hnc).trans_eq
      hM.relativeLowerCentralSeries_eq_bot)
  have hcomap_bot :
      (relativeLowerCentralSeries ℒ M c).comap (M ⊓ lowerCentralSeries ℒ c).subtype = ⊥ := by
    rw [hMc_bot, Submodule.comap_bot, Submodule.ker_subtype]
  (Submodule.quotEquivOfEqBot _ hcomap_bot).toLinearMap.comp
    (cTransgressionMap P hM.isGradedIdeal c)

/-- **Lemma 1.5(2) (`\label{p11}`, `main.tex:214`)**: For an `n`-central ideal `M` of `(L, ℒ)`
with `n ≤ c`, the sequence `↥M ⊗[F] (⨂[F] _ : Fin c, (L ⧸ lowerCentralSeries ℒ n)) →
M^{(c)}(L) → M^{(c)}(L ⧸ M) → M ⊓ lowerCentralSeries ℒ c → 0` is exact. -/
theorem cNilpotentMultiplier_exact_seq_two
    (P : FreePresentation ℒ ℱ) {M : Submodule F L} {n c : ℕ}
    (hM : IsNCentralIdeal ℒ n M) (hnc : n ≤ c) :
    let _ := decompositionQuotientGrading ℒ hM.isGradedIdeal.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hM.isGradedIdeal
    LinearMap.range (cCentralExtensionMap P hM hnc) =
      LinearMap.ker (cQuotientMultiplierMap P hM.isGradedIdeal c) ∧
    LinearMap.range (cQuotientMultiplierMap P hM.isGradedIdeal c) =
      LinearMap.ker (cNCentralTransgressionMap P hM hnc) ∧
    Function.Surjective (cNCentralTransgressionMap P hM hnc) := by
  intro _ _
  have hMc_bot : relativeLowerCentralSeries ℒ M c = ⊥ :=
    le_bot_iff.mp ((relativeLowerCentralSeries_antitone ℒ hM.isGradedIdeal hnc).trans_eq
      hM.relativeLowerCentralSeries_eq_bot)
  have hcomap_bot :
      (relativeLowerCentralSeries ℒ M c).comap (M ⊓ lowerCentralSeries ℒ c).subtype = ⊥ := by
    rw [hMc_bot, Submodule.comap_bot, Submodule.ker_subtype]
  let e := Submodule.quotEquivOfEqBot _ hcomap_bot
  refine ⟨range_cCentralExtensionMap_eq_ker_cQuotientMultiplierMap P hM hnc, ?_, ?_⟩
  · rw [range_cQuotientMultiplierMap_eq_ker_cTransgressionMap P hM.isGradedIdeal c]
    ext q
    simp only [cNCentralTransgressionMap, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  · exact e.surjective.comp (cTransgressionMap_surjective P hM.isGradedIdeal c)

end IteratedBracket

end ExactSequenceTwo

end Papers.arxiv_2303_15088
