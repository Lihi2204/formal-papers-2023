module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarmo Hietarinta, Paul Martin, Eric C.
   Rowell, "Solutions to the constant Yang-Baxter equation: additive charge conservation in
   three dimensions", arXiv:2310.03816, https://arxiv.org/abs/2310.03816, DOI:
   https://doi.org/10.1098/rspa.2023.0810. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03816.Basic
public import Papers.arxiv_2310_03816.CasesOneTwoThreeFour
public import Papers.arxiv_2310_03816.GenericSpectrumAndHecke
public import Papers.arxiv_2310_03816.CaseSixAndClassification
public import PaperLib.Algebra.TemperleyLieb.CellModule
public import PaperLib.Algebra.TemperleyLieb.CornerIdempotent
public import PaperLib.Algebra.TemperleyLieb.Semisimple
public import Mathlib.Data.Nat.Fib.Basic
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irreducible Representation Content, Stability Lemma, and `A001906` Multiplicity

Formalization of the multiplicity and faithfulness analysis of Section 4.2 (`maincleanYB3.tex`,
lines 1783–1950) of Hietarinta–Martin–Rowell (*Solutions to the constant Yang-Baxter equation:
additive charge conservation in three dimensions*, `arXiv:2310.03816`) over an arbitrary field
`K`:

1. **Tensor Temperley–Lieb Module & Partition Dictionary**:
   - `TensorTLModule ha hb hx₁ hx₃ hpoly n`: the `3 ^ n`-dimensional tensor module
     `(Fin n → Fin 3) → K` equipped with the `TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n`
     action via `case1TLRep`.
   - `twoRowPart1`, `twoRowPart2`, and `cellMult`: the canonical bijection between two-row
     partitions `λ = (λ₁, λ₂) ⊢ n` and defect numbers `k = λ₁ - λ₂`, together with cell-module
     multiplicities `cellMult`.
2. **Rank-1 Corner Localization & Stability Lemma**:
   - `tensorEmbed`, `tensorProj`, and `localizedLastTensorEquiv`: explicit
     `TemperleyLieb K δ m`-linear equivalence
     `LocalizedLast K δ m (TensorTLModule ... (m + 2)) ≃ₗ[...] TensorTLModule ... m`.
   - `stability_cellMult`: invariance of `cellMult ... (m + 2) k = cellMult ... m k` for `k ≤ m`
     with `Even (m - k)` (`μ ⊢ m ↦ μ + (1, 1) ⊢ m + 2`) when `[1]_δ, …, [m + 2]_δ ≠ 0`.
3. **Bisected Fibonacci (`OEIS A001906`) Combinatorics & All-Ranks Theorem**:
   - `oeisA001906 n = Nat.fib (2 * n + 2)`, its three-term recurrence `oeisA001906_add_two`, and
     the identity `sum_oeisA001906_mul_halfCount`.
   - `cellMult_eq_oeisA001906` and `cellMult_self_eq_oeisA001906`: `cellMult ... n k =
     oeisA001906 k` for all admissible `k ≤ n` when `[1]_δ, …, [n]_δ ≠ 0`.
4. **Low-Rank Tables (`n = 2, 3, 4, 5`), Faithfulness, Double Centralizer, and `ℂ` Witness**:
   - Explicit tables (`cellMult_two_eq`, `cellMult_three_eq`, `cellMult_four_eq`,
     `cellMult_five_eq`), faithfulness `case1TLRep_injective`, double centralizer
     `centralizer_centralizer_case1TLRep`, and a concrete `ℂ` witness
     `complex_case1_all_ranks_witness` at `deltaParam = 2` valid simultaneously for all `n : ℕ`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

open scoped Matrix TemperleyLiebRep

universe u

/-! ### Section 1: Tensor Temperley–Lieb Module `TensorTLModule` and Partition Dictionary -/

section TensorModule

/-- The `n`-fold tensor product space `V^{⊗ n} = (Fin n → Fin 3) → K` endowed with the
`TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n`-module structure induced by `case1TLRep`. -/
structure TensorTLModule {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) : Type u where
  /-- Coordinate function on basis tuples `Fin n → Fin 3`. -/
  toFun : (Fin n → Fin 3) → K

/-- Extensionality for `TensorTLModule`. -/
@[ext] theorem TensorTLModule.ext {K : Type u} [Field K] {a b x₁ x₃ : K}
    {ha : a ≠ 0} {hb : b ≠ 0} {hx₁ : x₁ ≠ 0} {hx₃ : x₃ ≠ 0}
    {hpoly : case1Poly a b x₁ x₃ = 0} {n : ℕ}
    {x y : TensorTLModule ha hb hx₁ hx₃ hpoly n} (h : ∀ f, x.toFun f = y.toFun f) : x = y := by
  cases x; cases y; congr 1; exact funext h

section Instances

variable {K : Type u} [Field K] {a b x₁ x₃ : K}
variable {ha : a ≠ 0} {hb : b ≠ 0} {hx₁ : x₁ ≠ 0} {hx₃ : x₃ ≠ 0}
variable {hpoly : case1Poly a b x₁ x₃ = 0} {n : ℕ}

instance instZeroTensorTLModule : Zero (TensorTLModule ha hb hx₁ hx₃ hpoly n) := ⟨⟨0⟩⟩
instance instInhabitedTensorTLModule : Inhabited (TensorTLModule ha hb hx₁ hx₃ hpoly n) := ⟨0⟩
instance instAddTensorTLModule : Add (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance instSMulNatTensorTLModule : SMul ℕ (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun c x ↦ ⟨c • x.toFun⟩⟩
instance instNegTensorTLModule : Neg (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance instSubTensorTLModule : Sub (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance instSMulIntTensorTLModule : SMul ℤ (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun c x ↦ ⟨c • x.toFun⟩⟩
instance instSMulKTensorTLModule : SMul K (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

/-- Coordinate formula for `0` in `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_zero :
    (0 : TensorTLModule ha hb hx₁ hx₃ hpoly n).toFun = 0 := by rfl
/-- Coordinate formula for `+` in `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_add (x y : TensorTLModule ha hb hx₁ hx₃ hpoly n) :
    (x + y).toFun = x.toFun + y.toFun := by rfl
/-- Coordinate formula for `-` (negation) in `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_neg (x : TensorTLModule ha hb hx₁ hx₃ hpoly n) :
    (-x).toFun = -x.toFun := by rfl
/-- Coordinate formula for `-` (subtraction) in `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_sub (x y : TensorTLModule ha hb hx₁ hx₃ hpoly n) :
    (x - y).toFun = x.toFun - y.toFun := by rfl
/-- Coordinate formula for `K`-scalar multiplication in `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_smul (c : K) (x : TensorTLModule ha hb hx₁ hx₃ hpoly n) :
    (c • x).toFun = c • x.toFun := by rfl

instance instAddCommGroupTensorTLModule : AddCommGroup (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  Function.Injective.addCommGroup TensorTLModule.toFun
    (fun _ _ h ↦ TensorTLModule.ext (congrFun h)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleKTensorTLModule : Module K (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  Function.Injective.module K
    { toFun := TensorTLModule.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ TensorTLModule.ext (congrFun h)) (fun _ _ ↦ rfl)

noncomputable instance instSMulTemperleyLiebTensorTLModule :
    SMul (TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n)
      (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  ⟨fun x v ↦ ⟨case1TLRep ha hb hx₁ hx₃ hpoly n x *ᵥ v.toFun⟩⟩

/-- Coordinate formula for the `TemperleyLieb` action on `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_tl_smul
    (x : TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n)
    (v : TensorTLModule ha hb hx₁ hx₃ hpoly n) :
    (x • v).toFun = case1TLRep ha hb hx₁ hx₃ hpoly n x *ᵥ v.toFun := by rfl

noncomputable instance instModuleTemperleyLiebTensorTLModule :
    Module (TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n)
      (TensorTLModule ha hb hx₁ hx₃ hpoly n) where
  one_smul _ := TensorTLModule.ext fun _ ↦ by simp
  mul_smul _ _ _ := TensorTLModule.ext fun _ ↦ by simp [Matrix.mulVec_mulVec]
  smul_zero _ := TensorTLModule.ext fun _ ↦ by simp
  smul_add _ _ _ := TensorTLModule.ext fun _ ↦ by simp [Matrix.mulVec_add]
  add_smul _ _ _ := TensorTLModule.ext fun _ ↦ by simp [Matrix.add_mulVec]
  zero_smul _ := TensorTLModule.ext fun _ ↦ by simp

instance instIsScalarTowerTensorTLModule :
    IsScalarTower K (TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n)
      (TensorTLModule ha hb hx₁ hx₃ hpoly n) where
  smul_assoc _ _ _ := TensorTLModule.ext fun _ ↦ by simp [Matrix.smul_mulVec]

instance instSMulCommClassTensorTLModule :
    SMulCommClass K (TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n)
      (TensorTLModule ha hb hx₁ hx₃ hpoly n) where
  smul_comm _ _ _ := TensorTLModule.ext fun _ ↦ by simp [Matrix.mulVec_smul]

/-- Coordinate formula for finite sums in `TensorTLModule`. -/
@[simp] theorem TensorTLModule.toFun_sum {ι : Type*}
    (f : ι → TensorTLModule ha hb hx₁ hx₃ hpoly n) (s : Finset ι) :
    (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun :=
  map_sum ({ toFun := TensorTLModule.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    TensorTLModule ha hb hx₁ hx₃ hpoly n →+ ((Fin n → Fin 3) → K)) f s

end Instances

/-- Canonical `K`-linear equivalence `TensorTLModule ... n ≃ₗ[K] ((Fin n → Fin 3) → K)`. -/
def tensorTLModuleEquiv {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    TensorTLModule ha hb hx₁ hx₃ hpoly n ≃ₗ[K] ((Fin n → Fin 3) → K) where
  toFun := TensorTLModule.toFun
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `tensorTLModuleEquiv`. -/
theorem tensorTLModuleEquiv_def {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    tensorTLModuleEquiv ha hb hx₁ hx₃ hpoly n =
      { toFun := TensorTLModule.toFun, invFun := fun f ↦ ⟨f⟩,
        left_inv := fun x ↦ by cases x; rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Evaluation of `tensorTLModuleEquiv` returns `v.toFun`. -/
@[simp] theorem tensorTLModuleEquiv_apply {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ)
    (v : TensorTLModule ha hb hx₁ hx₃ hpoly n) :
    tensorTLModuleEquiv ha hb hx₁ hx₃ hpoly n v = v.toFun := by rfl

/-- Coordinate function of `(tensorTLModuleEquiv ...).symm f` is `f`. -/
@[simp] theorem tensorTLModuleEquiv_symm_apply_toFun {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (f : (Fin n → Fin 3) → K) :
    ((tensorTLModuleEquiv ha hb hx₁ hx₃ hpoly n).symm f).toFun = f := by rfl

instance instModuleFiniteTensorTLModule {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    Module.Finite K (TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
  Module.Finite.equiv (tensorTLModuleEquiv ha hb hx₁ hx₃ hpoly n).symm

/-- Dimension `Module.finrank K (TensorTLModule ... n) = 3 ^ n`. -/
theorem finrank_tensorTLModule {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    Module.finrank K (TensorTLModule ha hb hx₁ hx₃ hpoly n) = 3 ^ n := by
  rw [(tensorTLModuleEquiv ha hb hx₁ hx₃ hpoly n).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    Module.finrank_self, mul_one]

/-- First part `λ₁ = (n + k) / 2` of the two-row partition `λ = (λ₁, λ₂) ⊢ n` corresponding to
defect count `k`. -/
def twoRowPart1 (n k : ℕ) : ℕ := (n + k) / 2

/-- Definitional formula for `twoRowPart1`. -/
theorem twoRowPart1_def (n k : ℕ) : twoRowPart1 n k = (n + k) / 2 := by rfl

/-- Second part `λ₂ = (n - k) / 2` of the two-row partition `λ = (λ₁, λ₂) ⊢ n` corresponding to
defect count `k`. -/
def twoRowPart2 (n k : ℕ) : ℕ := (n - k) / 2

/-- Definitional formula for `twoRowPart2`. -/
theorem twoRowPart2_def (n k : ℕ) : twoRowPart2 n k = (n - k) / 2 := by rfl

/-- Two-row partition parts `(λ₁, λ₂)` sum to `n` for admissible defect counts (`k ≤ n`,
`Even (n - k)`). -/
theorem twoRowPart1_add_twoRowPart2 {n k : ℕ} (hk : k ≤ n) (heven : Even (n - k)) :
    twoRowPart1 n k + twoRowPart2 n k = n := by
  rw [twoRowPart1_def, twoRowPart2_def]
  obtain ⟨r, hr⟩ := heven
  omega

/-- Second part `twoRowPart2 n k` never exceeds `twoRowPart1 n k`. -/
theorem twoRowPart2_le_twoRowPart1 (n k : ℕ) : twoRowPart2 n k ≤ twoRowPart1 n k := by
  rw [twoRowPart1_def, twoRowPart2_def]; omega

/-- Defect count `k` equals `λ₁ - λ₂` for admissible two-row partitions. -/
theorem twoRowPart1_sub_twoRowPart2 {n k : ℕ} (hk : k ≤ n) (heven : Even (n - k)) :
    twoRowPart1 n k - twoRowPart2 n k = k := by
  rw [twoRowPart1_def, twoRowPart2_def]
  obtain ⟨r, hr⟩ := heven
  omega

/-- Adding `(1, 1)` to a two-row partition `μ ⊢ m` advances `twoRowPart1` by `1`. -/
theorem twoRowPart1_add_two (m k : ℕ) : twoRowPart1 (m + 2) k = twoRowPart1 m k + 1 := by
  rw [twoRowPart1_def, twoRowPart1_def]; omega

/-- Adding `(1, 1)` to a two-row partition `μ ⊢ m` (`k ≤ m`) advances `twoRowPart2` by `1`,
preserving the defect count `k`. -/
theorem twoRowPart2_add_two {m k : ℕ} (hk : k ≤ m) :
    twoRowPart2 (m + 2) k = twoRowPart2 m k + 1 := by
  rw [twoRowPart2_def, twoRowPart2_def]; omega

/-- Multiplicity `m_λ` of `TemperleyLiebRep.CellModule K (deltaParam b x₁ x₃) n k` in
`TensorTLModule ha hb hx₁ hx₃ hpoly n`. -/
noncomputable def cellMult {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n k : ℕ) : ℕ :=
  Module.finrank K
    (TemperleyLiebRep.CellModule K (deltaParam b x₁ x₃) n k →ₗ[
      TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n]
      TensorTLModule ha hb hx₁ hx₃ hpoly n)

/-- Definitional formula for `cellMult`. -/
theorem cellMult_def {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n k : ℕ) :
    cellMult ha hb hx₁ hx₃ hpoly n k =
      Module.finrank K
        (TemperleyLiebRep.CellModule K (deltaParam b x₁ x₃) n k →ₗ[
          TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n]
          TensorTLModule ha hb hx₁ hx₃ hpoly n) := by rfl

end TensorModule

/-! ### Section 2: Rank-1 Corner Localization and Stability Lemma (`lines 1853–1885`) -/

section Stability

/-- Explicit `K`-linear embedding `TensorTLModule ... m →ₗ[K] TensorTLModule ... (m + 2)`
tensoring with the rank-1 vector `case1U a b x₁ x₃` on the last two tensor factors. -/
def tensorEmbed {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ) :
    TensorTLModule ha hb hx₁ hx₃ hpoly m →ₗ[K]
      TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2) where
  toFun g := ⟨fun w ↦ g.toFun (fun k ↦ w k.castSucc.castSucc) *
    case1U a b x₁ x₃ (w (Fin.last m).castSucc, w (Fin.last (m + 1)))⟩
  map_add' _ _ := TensorTLModule.ext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := TensorTLModule.ext fun _ ↦ by simp [mul_assoc]

/-- Definitional expansion of `tensorEmbed`. -/
theorem tensorEmbed_def {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) :
    tensorEmbed ha hb hx₁ hx₃ hpoly m g =
      ⟨fun w ↦ g.toFun (fun k ↦ w k.castSucc.castSucc) *
        case1U a b x₁ x₃ (w (Fin.last m).castSucc, w (Fin.last (m + 1)))⟩ := by rfl

/-- Evaluation of `tensorEmbed` on arbitrary basis tuples `Fin (m + 2) → Fin 3`. -/
@[simp] theorem toFun_tensorEmbed {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) (w : Fin (m + 2) → Fin 3) :
    (tensorEmbed ha hb hx₁ hx₃ hpoly m g).toFun w =
      g.toFun (fun k ↦ w k.castSucc.castSucc) *
        case1U a b x₁ x₃ (w (Fin.last m).castSucc, w (Fin.last (m + 1))) := by rfl

/-- Evaluation of `tensorEmbed` on `Fin.snoc (Fin.snoc f a₁) b₁`. -/
theorem toFun_tensorEmbed_snoc_snoc {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) (f : Fin m → Fin 3) (a₁ b₁ : Fin 3) :
    (tensorEmbed ha hb hx₁ hx₃ hpoly m g).toFun (Fin.snoc (Fin.snoc f a₁) b₁) =
      g.toFun f * case1U a b x₁ x₃ (a₁, b₁) := by
  simp [toFun_tensorEmbed]

/-- Explicit `K`-linear projection `TensorTLModule ... (m + 2) →ₗ[K] TensorTLModule ... m`
contracting the last two tensor factors against `(s * δ)⁻¹ • case1V a b x₁`. -/
noncomputable def tensorProj {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ) :
    TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2) →ₗ[K]
      TensorTLModule ha hb hx₁ hx₃ hpoly m where
  toFun F := ⟨fun f ↦ (sParam b x₁ x₃ * deltaParam b x₁ x₃)⁻¹ *
    ∑ p : Fin 3 × Fin 3, case1V a b x₁ p * F.toFun (Fin.snoc (Fin.snoc f p.1) p.2)⟩
  map_add' _ _ := TensorTLModule.ext fun _ ↦ by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c _ := TensorTLModule.ext fun _ ↦ by
    simp only [TensorTLModule.toFun_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c]
    rw [← Finset.mul_sum]; ring

/-- Definitional expansion of `tensorProj`. -/
theorem tensorProj_def {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (F : TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) :
    tensorProj ha hb hx₁ hx₃ hpoly m F =
      ⟨fun f ↦ (sParam b x₁ x₃ * deltaParam b x₁ x₃)⁻¹ *
        ∑ p : Fin 3 × Fin 3, case1V a b x₁ p * F.toFun (Fin.snoc (Fin.snoc f p.1) p.2)⟩ := by rfl

/-- Evaluation of `tensorProj` on prefix tuples `Fin m → Fin 3`. -/
@[simp] theorem toFun_tensorProj {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (F : TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) (f : Fin m → Fin 3) :
    (tensorProj ha hb hx₁ hx₃ hpoly m F).toFun f =
      (sParam b x₁ x₃ * deltaParam b x₁ x₃)⁻¹ *
        ∑ p : Fin 3 × Fin 3, case1V a b x₁ p * F.toFun (Fin.snoc (Fin.snoc f p.1) p.2) := by rfl

/-- The rank-1 action formula `pLast K δ m • F = tensorEmbed (tensorProj F)`. -/
theorem pLast_smul_tensorTLModule_eq {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (F : TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) :
    TemperleyLiebRep.pLast K (deltaParam b x₁ x₃) m • F =
      tensorEmbed ha hb hx₁ hx₃ hpoly m (tensorProj ha hb hx₁ hx₃ hpoly m F) := by
  refine TensorTLModule.ext fun w ↦ ?_
  obtain ⟨⟨f, a₁, b₁⟩, rfl⟩ := (snocSnocEquiv m).surjective w
  rw [snocSnocEquiv_apply, TemperleyLiebRep.pLast_field, IsScalarTower.smul_assoc,
    TensorTLModule.toFun_smul, Pi.smul_apply, smul_eq_mul, TensorTLModule.toFun_tl_smul,
    case1TLRep_e, toFun_tensorEmbed_snoc_snoc, toFun_tensorProj]
  rw [Matrix.mulVec, dotProduct, ← (snocSnocEquiv m).sum_comp]
  simp only [snocSnocEquiv_apply, Fintype.sum_prod_type]
  have hsum : (∑ f' : Fin m → Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
      tensorAct (case1EGen a b x₁ x₃) (m + 2) (Fin.last m)
        (Fin.snoc (Fin.snoc f a₁) b₁) (Fin.snoc (Fin.snoc f' a₂) b₂) *
        F.toFun (Fin.snoc (Fin.snoc f' a₂) b₂)) =
      (sParam b x₁ x₃)⁻¹ * case1U a b x₁ x₃ (a₁, b₁) *
        ∑ p : Fin 3 × Fin 3, case1V a b x₁ p * F.toFun (Fin.snoc (Fin.snoc f p.1) p.2) := by
    rw [Finset.sum_eq_single f]
    · simp only [tensorAct_last_snoc_snoc, ite_true,
        case1EGen_apply_eq_mul ha hb hpoly]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ by ring
    · intro f' _ hne
      simp only [tensorAct_last_snoc_snoc,
        ite_eq_right_iff.mpr fun (h : f = f') ↦ absurd h.symm hne, zero_mul,
        Finset.sum_const_zero]
    · intro hf; exact absurd (Finset.mem_univ f) hf
  rw [hsum, Fintype.sum_prod_type, mul_inv_rev]; ring

/-- Left-inverse identity `tensorProj (tensorEmbed g) = g` whenever `deltaParam b x₁ x₃ ≠ 0`. -/
theorem tensorProj_tensorEmbed {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (hδ : deltaParam b x₁ x₃ ≠ 0) (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) :
    tensorProj ha hb hx₁ hx₃ hpoly m (tensorEmbed ha hb hx₁ hx₃ hpoly m g) = g := by
  refine TensorTLModule.ext fun f ↦ ?_
  rw [toFun_tensorProj]
  simp only [toFun_tensorEmbed_snoc_snoc]
  have hsum : (∑ p : Fin 3 × Fin 3, case1V a b x₁ p * (g.toFun f * case1U a b x₁ x₃ p)) =
      (dotProduct (case1V a b x₁) (case1U a b x₁ x₃)) * g.toFun f := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum, dotProduct_case1V_case1U_eq_mul_deltaParam ha hb hx₁ hx₃ hpoly]
  have hsd : sParam b x₁ x₃ * deltaParam b x₁ x₃ ≠ 0 :=
    mul_ne_zero (sParam_ne_zero hb hx₁ hx₃) hδ
  rw [← mul_assoc, inv_mul_cancel₀ hsd, one_mul]

/-- Every element in the image of `tensorEmbed` is fixed by `pLast`. -/
theorem pLast_smul_tensorEmbed {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (hδ : deltaParam b x₁ x₃ ≠ 0) (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) :
    TemperleyLiebRep.pLast K (deltaParam b x₁ x₃) m •
        tensorEmbed ha hb hx₁ hx₃ hpoly m g =
      tensorEmbed ha hb hx₁ hx₃ hpoly m g := by
  rw [pLast_smul_tensorTLModule_eq, tensorProj_tensorEmbed ha hb hx₁ hx₃ hpoly m hδ g]

/-- Every element in the image of `tensorEmbed` lies in `localizedLastSubmodule`. -/
theorem tensorEmbed_mem_localizedLast {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (hδ : deltaParam b x₁ x₃ ≠ 0) (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) :
    tensorEmbed ha hb hx₁ hx₃ hpoly m g ∈
      TemperleyLiebRep.localizedLastSubmodule K (deltaParam b x₁ x₃) m
        (TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) :=
  (TemperleyLiebRep.mem_localizedLastSubmodule_iff _).mpr
    ⟨tensorEmbed ha hb hx₁ hx₃ hpoly m g,
      pLast_smul_tensorEmbed ha hb hx₁ hx₃ hpoly m hδ g⟩

/-- `tensorEmbed` intertwines `TemperleyLieb` multiplication along `strandInclTwo`. -/
theorem tensorEmbed_tl_smul {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (x : TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) m)
    (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) :
    tensorEmbed ha hb hx₁ hx₃ hpoly m (x • g) =
      TemperleyLiebRep.strandInclTwo K (deltaParam b x₁ x₃) m x •
        tensorEmbed ha hb hx₁ hx₃ hpoly m g := by
  cases m with
  | zero =>
    have hx : x = algebraMap K (TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) 0)
        (TauCeti.TemperleyLieb.aug x) := by
      have h := (TauCeti.TemperleyLieb.algEquivOfLeOne (R := K)
        (deltaParam b x₁ x₃) (n := 0) (by omega)).symm_apply_apply x
      rw [TauCeti.TemperleyLieb.algEquivOfLeOne_apply,
        TauCeti.TemperleyLieb.algEquivOfLeOne_symm_apply] at h
      exact h.symm
    conv_lhs => rw [hx, algebraMap_smul, map_smul]
    rw [TemperleyLiebRep.strandInclTwo_zero, algebraMap_smul]
  | succ d =>
    rw [TemperleyLiebRep.strandInclTwo_succ]
    refine TensorTLModule.ext fun w ↦ ?_
    obtain ⟨⟨f₁, a₁, b₁⟩, rfl⟩ := (snocSnocEquiv (d + 1)).surjective w
    rw [snocSnocEquiv_apply, toFun_tensorEmbed_snoc_snoc, TensorTLModule.toFun_tl_smul,
      TensorTLModule.toFun_tl_smul, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← (snocSnocEquiv (d + 1)).sum_comp, Finset.sum_mul]
    simp only [snocSnocEquiv_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₁]
      · simp [mul_assoc]
      · intro b₂ _ hb₂; simp [hb₂.symm]
      · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
      simp [ha₂.symm]
    · intro ha₁; exact absurd (Finset.mem_univ a₁) ha₁

/-- Explicit `TemperleyLieb K (deltaParam b x₁ x₃) m`-linear isomorphism between the corner
localization `LocalizedLast K δ m (TensorTLModule ... (m + 2))` and `TensorTLModule ... m`. -/
noncomputable def localizedLastTensorEquiv {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ) (hδ : deltaParam b x₁ x₃ ≠ 0) :
    TemperleyLiebRep.LocalizedLast K (deltaParam b x₁ x₃) m
        (TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) ≃ₗ[
      TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) m]
      TensorTLModule ha hb hx₁ hx₃ hpoly m := by
  have hidem : ∀ v : TemperleyLiebRep.LocalizedLast K (deltaParam b x₁ x₃) m
        (TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)),
      TemperleyLiebRep.pLast K (deltaParam b x₁ x₃) m • v.1 = v.1 := fun v ↦ by
    obtain ⟨w, hw⟩ := (TemperleyLiebRep.mem_localizedLastSubmodule_iff _).mp v.2
    rw [← hw, ← mul_smul, (TemperleyLiebRep.isIdempotentElem_pLast hδ.isUnit m).eq]
  have hemb_inj : Function.Injective (tensorEmbed ha hb hx₁ hx₃ hpoly m) :=
    Function.LeftInverse.injective (tensorProj_tensorEmbed ha hb hx₁ hx₃ hpoly m hδ)
  exact
    { toFun := fun v ↦ tensorProj ha hb hx₁ hx₃ hpoly m v.1
      invFun := fun g ↦ ⟨tensorEmbed ha hb hx₁ hx₃ hpoly m g,
        tensorEmbed_mem_localizedLast ha hb hx₁ hx₃ hpoly m hδ g⟩
      left_inv := fun v ↦ Subtype.ext <| by
        dsimp only
        rw [← pLast_smul_tensorTLModule_eq ha hb hx₁ hx₃ hpoly m v.1, hidem v]
      right_inv := fun g ↦ tensorProj_tensorEmbed ha hb hx₁ hx₃ hpoly m hδ g
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun x v ↦ hemb_inj <| by
        rw [RingHom.id_apply, tensorEmbed_tl_smul,
          ← pLast_smul_tensorTLModule_eq, ← pLast_smul_tensorTLModule_eq,
          TemperleyLiebRep.coe_smul_localizedLast, ← mul_smul,
          (TemperleyLiebRep.commute_pLast_strandInclTwo K (deltaParam b x₁ x₃) m x).eq,
          mul_smul, hidem v] }

/-- Evaluation of `localizedLastTensorEquiv` agrees with `tensorProj`. -/
@[simp] theorem localizedLastTensorEquiv_apply {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ) (hδ : deltaParam b x₁ x₃ ≠ 0)
    (v : TemperleyLiebRep.LocalizedLast K (deltaParam b x₁ x₃) m
      (TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2))) :
    localizedLastTensorEquiv ha hb hx₁ hx₃ hpoly m hδ v =
      tensorProj ha hb hx₁ hx₃ hpoly m v.1 := by rfl

/-- Underlying `TensorTLModule ... (m + 2)` vector of `(localizedLastTensorEquiv ...).symm g`
agrees with `tensorEmbed ... g`. -/
@[simp] theorem coe_localizedLastTensorEquiv_symm_apply {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ) (hδ : deltaParam b x₁ x₃ ≠ 0)
    (g : TensorTLModule ha hb hx₁ hx₃ hpoly m) :
    ((localizedLastTensorEquiv ha hb hx₁ hx₃ hpoly m hδ).symm g :
      TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) =
      tensorEmbed ha hb hx₁ hx₃ hpoly m g := by rfl

private def homCongrRight {K : Type u} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S N₁ N₂ : Type*} [AddCommGroup S] [Module A S]
    [AddCommGroup N₁] [Module K N₁] [Module A N₁] [IsScalarTower K A N₁]
    [AddCommGroup N₂] [Module K N₂] [Module A N₂] [IsScalarTower K A N₂]
    (e : N₁ ≃ₗ[A] N₂) : (S →ₗ[A] N₁) ≃ₗ[K] (S →ₗ[A] N₂) where
  toFun f := e.toLinearMap.comp f
  invFun g := e.symm.toLinearMap.comp g
  left_inv f := LinearMap.ext fun v ↦ e.symm_apply_apply (f v)
  right_inv g := LinearMap.ext fun v ↦ e.apply_symm_apply (g v)
  map_add' _ _ := LinearMap.ext fun _ ↦ map_add e _ _
  map_smul' c f := LinearMap.ext fun v ↦ by
    change e (c • f v) = c • e (f v)
    rw [← algebraMap_smul A c (f v), e.map_smul, algebraMap_smul]

/-- **Stability Lemma** (`maincleanYB3.tex`, line 1854): whenever `[1]_δ, …, [m + 2]_δ` are
nonzero in `K`, the multiplicity of `CellModule K δ (m + 2) k` (`μ + (1, 1) ⊢ m + 2`) in
`TensorTLModule ... (m + 2)` equals the multiplicity of `CellModule K δ m k` (`μ ⊢ m`) in
`TensorTLModule ... m` for every `k ≤ m` with `Even (m - k)`. -/
theorem stability_cellMult {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) {m k : ℕ}
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0)
    (hk : k ≤ m) (heven : Even (m - k)) :
    cellMult ha hb hx₁ hx₃ hpoly (m + 2) k = cellMult ha hb hx₁ hx₃ hpoly m k := by
  have hδ2 : deltaParam b x₁ x₃ ≠ 0 :=
    (TemperleyLiebRep.isUnit_delta_of_hδ hδ).ne_zero
  rw [cellMult_def, cellMult_def,
    TemperleyLiebRep.finrank_hom_cellModule_eq_localizedLast hδ
      (TensorTLModule ha hb hx₁ hx₃ hpoly (m + 2)) hk heven]
  exact (homCongrRight (localizedLastTensorEquiv ha hb hx₁ hx₃ hpoly m hδ2)).finrank_eq

end Stability

/-! ### Section 3: Bisected Fibonacci (`OEIS A001906`) Combinatorics and All-Ranks Theorem -/

section BisectedFibonacci

/-- Bisected Fibonacci sequence `F_{2n + 2}` (`OEIS A001906`: `1, 3, 8, 21, 55, 144, ...`). -/
def oeisA001906 (n : ℕ) : ℕ := Nat.fib (2 * n + 2)

/-- Definitional formula for `oeisA001906`. -/
theorem oeisA001906_def (n : ℕ) : oeisA001906 n = Nat.fib (2 * n + 2) := by rfl

/-- `oeisA001906 0 = 1`. -/
theorem oeisA001906_zero : oeisA001906 0 = 1 := by decide
/-- `oeisA001906 1 = 3`. -/
theorem oeisA001906_one : oeisA001906 1 = 3 := by decide
/-- `oeisA001906 2 = 8`. -/
theorem oeisA001906_two : oeisA001906 2 = 8 := by decide
/-- `oeisA001906 3 = 21`. -/
theorem oeisA001906_three : oeisA001906 3 = 21 := by decide
/-- `oeisA001906 4 = 55`. -/
theorem oeisA001906_four : oeisA001906 4 = 55 := by decide
/-- `oeisA001906 5 = 144`. -/
theorem oeisA001906_five : oeisA001906 5 = 144 := by decide

/-- Positivity of `oeisA001906 n` for all `n : ℕ`. -/
theorem oeisA001906_pos (n : ℕ) : 0 < oeisA001906 n := by
  rw [oeisA001906_def]; exact Nat.fib_pos.mpr (by omega)

/-- Three-term recurrence `a_{k + 2} + a_k = 3 a_{k + 1}` for `oeisA001906`. -/
theorem oeisA001906_add_two (k : ℕ) :
    oeisA001906 (k + 2) + oeisA001906 k = 3 * oeisA001906 (k + 1) := by
  have h1 : Nat.fib (2 * (k + 2) + 2) = Nat.fib (2 * k + 4) + Nat.fib (2 * k + 5) := by
    simpa [Nat.mul_add, Nat.add_assoc] using Nat.fib_add_two (n := 2 * k + 4)
  have h2 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * k + 3)
  have h3 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
    simpa [Nat.mul_add, Nat.add_assoc] using Nat.fib_add_two (n := 2 * k + 2)
  have h4 : 2 * k + 4 = 2 * (k + 1) + 2 := by omega
  rw [oeisA001906_def, oeisA001906_def, oeisA001906_def, h1, h2, h4, h3]
  omega

/-- Pure-`ℕ` combinatorial identity `∑_{k=0}^n F_{2k+2} * halfCount n k = 3 ^ n`. -/
theorem sum_oeisA001906_mul_halfCount (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), oeisA001906 k * TauCeti.halfCount n k) = 3 ^ n := by
  induction n with
  | zero =>
    simp [oeisA001906_zero]
  | succ n ih =>
    let c : ℕ → ℕ := fun j ↦ if j = 0 then 0 else oeisA001906 (j - 1)
    have hcoeff : ∀ j : ℕ, oeisA001906 (j + 1) + c j = 3 * oeisA001906 j := fun j ↦ by
      cases j with
      | zero => simp [c, oeisA001906_zero, oeisA001906_one]
      | succ m => simpa [c] using oeisA001906_add_two m
    have hsplit : (∑ k ∈ Finset.range (n + 2), oeisA001906 k * TauCeti.halfCount (n + 1) k) =
        (∑ k ∈ Finset.range (n + 1), oeisA001906 (k + 1) * TauCeti.halfCount n k) +
          ((∑ k ∈ Finset.range (n + 1), oeisA001906 (k + 1) * TauCeti.halfCount n (k + 2)) +
            TauCeti.halfCount n 1) := by
      rw [Finset.sum_range_succ']
      simp only [TauCeti.halfCount_succ_zero, TauCeti.halfCount_succ_succ,
        oeisA001906_zero, one_mul, mul_add, Finset.sum_add_distrib]
      omega
    have hS1 : (∑ k ∈ Finset.range (n + 1), oeisA001906 (k + 1) * TauCeti.halfCount n k) =
        ∑ j ∈ Finset.range (n + 3), oeisA001906 (j + 1) * TauCeti.halfCount n j := by
      conv_rhs =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          TauCeti.halfCount_eq_zero_of_lt (by omega),
          TauCeti.halfCount_eq_zero_of_lt (by omega), mul_zero, mul_zero, add_zero, add_zero]
    have hS2 : (∑ k ∈ Finset.range (n + 1), oeisA001906 (k + 1) * TauCeti.halfCount n (k + 2)) +
          TauCeti.halfCount n 1 =
        ∑ j ∈ Finset.range (n + 3), c j * TauCeti.halfCount n j := by
      conv_rhs =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [c, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_mul, add_zero,
        oeisA001906_zero, one_mul]
    have hR : (∑ j ∈ Finset.range (n + 3), 3 * oeisA001906 j * TauCeti.halfCount n j) =
        3 * ∑ j ∈ Finset.range (n + 1), oeisA001906 j * TauCeti.halfCount n j := by
      conv_lhs =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          TauCeti.halfCount_eq_zero_of_lt (by omega),
          TauCeti.halfCount_eq_zero_of_lt (by omega), mul_zero, mul_zero, add_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hS1, hS2, ← Finset.sum_add_distrib]
    calc (∑ j ∈ Finset.range (n + 3),
            (oeisA001906 (j + 1) * TauCeti.halfCount n j + c j * TauCeti.halfCount n j))
        = ∑ j ∈ Finset.range (n + 3), (oeisA001906 (j + 1) + c j) * TauCeti.halfCount n j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul]
      _ = ∑ j ∈ Finset.range (n + 3), 3 * oeisA001906 j * TauCeti.halfCount n j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
      _ = 3 * ∑ j ∈ Finset.range (n + 1), oeisA001906 j * TauCeti.halfCount n j := hR
      _ = 3 * 3 ^ n := by rw [ih]
      _ = 3 ^ (n + 1) := by ring

/-- **Theorem (`maincleanYB3.tex`, line 1944)**: whenever `[1]_δ, …, [n]_δ` are nonzero in `K`,
every admissible cell module `CellModule K (deltaParam b x₁ x₃) n k` (`k ≤ n`, `Even (n - k)`)
occurs in `TensorTLModule ha hb hx₁ hx₃ hpoly n` with multiplicity
`oeisA001906 k = Nat.fib (2 * k + 2)`. -/
theorem cellMult_eq_oeisA001906 {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) :
    ∀ (n : ℕ), (∀ j ∈ Finset.Icc 1 n, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) →
      ∀ {k : ℕ}, k ≤ n → Even (n - k) →
        cellMult ha hb hx₁ hx₃ hpoly n k = oeisA001906 k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hδ k hk heven
    have hlt : ∀ k' < n, Even (n - k') →
        cellMult ha hb hx₁ hx₃ hpoly n k' = oeisA001906 k' := by
      intro k' hk' heven'
      obtain ⟨r, hr⟩ := heven'
      have hr1 : 1 ≤ r := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hδ_m : ∀ j ∈ Finset.Icc 1 m, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0 :=
        fun j hj ↦ hδ j (Finset.Icc_subset_Icc le_rfl (by omega) hj)
      rw [stability_cellMult ha hb hx₁ hx₃ hpoly hδ (by omega) ⟨r - 1, by omega⟩]
      exact ih m (by omega) hδ_m (by omega) ⟨r - 1, by omega⟩
    rcases lt_or_eq_of_le hk with hk_lt | h_eq
    · exact hlt k hk_lt heven
    · subst k
      have hdim := TemperleyLiebRep.finrank_eq_sum_finrank_hom_cellModule_mul hδ
        (TensorTLModule ha hb hx₁ hx₃ hpoly n)
      rw [finrank_tensorTLModule] at hdim
      change 3 ^ n = ∑ j : TemperleyLiebRep.AdmissibleDefects n,
        cellMult ha hb hx₁ hx₃ hpoly n j.1 * TauCeti.halfCount n j.1 at hdim
      rw [TemperleyLiebRep.sum_admissibleDefects_eq_sum_range n
        (fun j ↦ cellMult ha hb hx₁ hx₃ hpoly n j * TauCeti.halfCount n j)
        (fun j hj hodd ↦ by
          have hodd' : Odd (n + j) := by
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hodd
            exact ⟨r + j, by omega⟩
          rw [TauCeti.halfCount_eq_zero_of_odd hodd', mul_zero]),
        Finset.sum_range_succ, TauCeti.halfCount_self, mul_one] at hdim
      have hprefix : (∑ j ∈ Finset.range n,
          cellMult ha hb hx₁ hx₃ hpoly n j * TauCeti.halfCount n j) =
          ∑ j ∈ Finset.range n, oeisA001906 j * TauCeti.halfCount n j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        by_cases hevj : Even (n - j)
        · rw [hlt j hjn hevj]
        · have hodd' : Odd (n + j) := by
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hevj
            exact ⟨r + j, by omega⟩
          rw [TauCeti.halfCount_eq_zero_of_odd hodd', mul_zero, mul_zero]
      have hcomb := sum_oeisA001906_mul_halfCount n
      rw [Finset.sum_range_succ, TauCeti.halfCount_self, mul_one] at hcomb
      rw [hprefix] at hdim
      omega

/-- Top cell-module multiplicity `m_n = cellMult ... n n = Nat.fib (2 * n + 2)` (`OEIS A001906`).
-/
theorem cellMult_self_eq_oeisA001906 {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 n, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    cellMult ha hb hx₁ hx₃ hpoly n n = Nat.fib (2 * n + 2) := by
  simpa only [oeisA001906_def] using
    cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly n hδ le_rfl (by simp)

end BisectedFibonacci

/-! ### Section 4: Low-Rank Tables, Faithfulness, Double Centralizer, and `ℂ` Witness -/

section LowRankAndFaithfulness

/-- Rank `n = 2` irreducible multiplicities: `m_2 = 8`, `m_{1,1} = 1` (`8 * 1 + 1 * 1 = 9`). -/
theorem cellMult_two_eq {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0)
    (hδ : ∀ j ∈ Finset.Icc 1 2, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    cellMult ha hb hx₁ hx₃ hpoly 2 2 = 8 ∧
      cellMult ha hb hx₁ hx₃ hpoly 2 0 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 2 hδ le_rfl (by decide), oeisA001906_two]
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 2 hδ (by omega) (by decide), oeisA001906_zero]

/-- Rank `n = 3` irreducible multiplicities (`maincleanYB3.tex`, line 1812): `m_3 = 21`,
`m_{2,1} = 3` (`21 * 1 + 3 * 2 = 27`, with `L_{1^3}` absent). -/
theorem cellMult_three_eq {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0)
    (hδ : ∀ j ∈ Finset.Icc 1 3, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    cellMult ha hb hx₁ hx₃ hpoly 3 3 = 21 ∧
      cellMult ha hb hx₁ hx₃ hpoly 3 1 = 3 := by
  refine ⟨?_, ?_⟩
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 3 hδ le_rfl (by decide), oeisA001906_three]
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 3 hδ (by omega) (by decide), oeisA001906_one]

/-- Character decomposition on `V^{⊗ 3}` (`maincleanYB3.tex`, line 1803):
`tr(R_i) = 24 - 3 q = 21 * 1 + 3 * (1 - q)`, matching `21 L_3 + 3 L_{2,1}`. -/
theorem trace_tensorAct_case1Matrix_three_character {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) (i : Fin 2) :
    (tensorAct (case1Matrix a b x₁ x₃) 3 i).trace = 21 * 1 + 3 * (1 - qParam b x₁ x₃) := by
  rw [trace_tensorAct_case1Matrix_three ha hb hpoly i]; ring

/-- Rank `n = 4` irreducible multiplicities (`maincleanYB3.tex`, lines 1892–1906): `m_4 = 55`,
`m_{3,1} = 8`, `m_{2,2} = 1` (`55 * 1 + 8 * 3 + 1 * 2 = 81`). -/
theorem cellMult_four_eq {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0)
    (hδ : ∀ j ∈ Finset.Icc 1 4, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    cellMult ha hb hx₁ hx₃ hpoly 4 4 = 55 ∧
      cellMult ha hb hx₁ hx₃ hpoly 4 2 = 8 ∧
      cellMult ha hb hx₁ hx₃ hpoly 4 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 4 hδ le_rfl (by decide), oeisA001906_four]
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 4 hδ (by omega) (by decide), oeisA001906_two]
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 4 hδ (by omega) (by decide), oeisA001906_zero]

/-- Rank `n = 5` irreducible multiplicities (`maincleanYB3.tex`, lines 1909–1923): `m_5 = 144`,
`m_{4,1} = 21`, `m_{3,2} = 3` (`144 * 1 + 21 * 4 + 3 * 5 = 243`). -/
theorem cellMult_five_eq {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0)
    (hδ : ∀ j ∈ Finset.Icc 1 5, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    cellMult ha hb hx₁ hx₃ hpoly 5 5 = 144 ∧
      cellMult ha hb hx₁ hx₃ hpoly 5 3 = 21 ∧
      cellMult ha hb hx₁ hx₃ hpoly 5 1 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 5 hδ le_rfl (by decide), oeisA001906_five]
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 5 hδ (by omega) (by decide),
      oeisA001906_three]
  · rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly 5 hδ (by omega) (by decide), oeisA001906_one]

/-- **Faithfulness of `case1TLRep` for all `n`** (`maincleanYB3.tex`, line 1828): whenever
`[1]_δ, …, [n]_δ` are nonzero in `K`, every simple cell module `CellModule K δ n k` appears with
positive multiplicity `oeisA001906 k ≥ 1` in `TensorTLModule ... n`, so `case1TLRep ... n` is
injective. -/
theorem case1TLRep_injective {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 n, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    Function.Injective (case1TLRep ha hb hx₁ hx₃ hpoly n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (TemperleyLiebRep.wedderburnEquiv K (deltaParam b x₁ x₃) hδ).injective
  rw [map_zero]
  ext k D' D
  rw [TemperleyLiebRep.wedderburnEquiv_apply, TemperleyLiebRep.wedderburnHom_apply,
    Pi.zero_apply, Matrix.zero_apply]
  have hmult_pos : 0 < cellMult ha hb hx₁ hx₃ hpoly n k.1 := by
    rw [cellMult_eq_oeisA001906 ha hb hx₁ hx₃ hpoly n hδ k.2.1 k.2.2]
    exact oeisA001906_pos k.1
  have : Nontrivial (TemperleyLiebRep.CellModule K (deltaParam b x₁ x₃) n k.1 →ₗ[
      TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n]
      TensorTLModule ha hb hx₁ hx₃ hpoly n) :=
    Module.nontrivial_of_finrank_pos hmult_pos
  obtain ⟨φ, hφ⟩ := exists_ne
    (0 : TemperleyLiebRep.CellModule K (deltaParam b x₁ x₃) n k.1 →ₗ[
      TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n]
      TensorTLModule ha hb hx₁ hx₃ hpoly n)
  have hsimp := TemperleyLiebRep.isSimpleModule_cellModule hδ k.2.1 k.2.2
  have hker_ne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ hφ <| LinearMap.ext fun v ↦ by
    have hv : v ∈ LinearMap.ker φ := htop ▸ trivial
    exact LinearMap.mem_ker.mp hv
  have hker : LinearMap.ker φ = ⊥ := (eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right hker_ne
  have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
  have hx_smul_all : ∀ w : TensorTLModule ha hb hx₁ hx₃ hpoly n, x • w = 0 := fun w ↦
    TensorTLModule.ext fun _ ↦ by simp [hx]
  have hcell_smul : x • TemperleyLiebRep.cellBasis K (deltaParam b x₁ x₃) n k.1 D = 0 :=
    hφ_inj (by rw [φ.map_smul, hx_smul_all, map_zero])
  have hentry := congrArg (fun u : TemperleyLiebRep.CellModule K (deltaParam b x₁ x₃) n k.1 ↦
    u.toFun D') hcell_smul
  simpa [Matrix.mulVec_single_one] using hentry

/-- Dimension of the image `(case1TLRep ... n).range` equals `catalan n` when
`[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem finrank_range_case1TLRep {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 n, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    Module.finrank K (case1TLRep ha hb hx₁ hx₃ hpoly n).range = catalan n := by
  let f := (case1TLRep ha hb hx₁ hx₃ hpoly n).rangeRestrict
  have hinj : Function.Injective f := fun x y hxy ↦
    case1TLRep_injective ha hb hx₁ hx₃ hpoly n hδ (congrArg Subtype.val hxy)
  have hbij : Function.Bijective f := ⟨hinj, AlgHom.rangeRestrict_surjective _⟩
  rw [← (AlgEquiv.ofBijective f hbij).toLinearEquiv.finrank_eq,
    TemperleyLiebRep.finrank_temperleyLieb_eq_catalan K (deltaParam b x₁ x₃) hδ]

private lemma mem_centralizer_map_iff {K A B : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (S : Subalgebra K A) (x : A) :
    e x ∈ Subalgebra.centralizer K ((S.map e.toAlgHom : Subalgebra K B) : Set B) ↔
      x ∈ Subalgebra.centralizer K (S : Set A) := by
  simp only [Subalgebra.mem_centralizer_iff, SetLike.mem_coe, Subalgebra.mem_map]
  refine ⟨fun h a ha ↦ e.injective ?_, fun h b ⟨a, ha, hab⟩ ↦ ?_⟩
  · simpa only [map_mul] using h (e a) ⟨a, ha, rfl⟩
  · rw [← hab]; exact (by simpa only [map_mul] using congrArg e (h a ha) : e a * e x = e x * e a)

/-- **Double centralizer theorem for `case1TLRep`** (`maincleanYB3.tex`, lines 1828–1830):
whenever `[1]_δ, …, [n]_δ` are nonzero in `K`, the double centralizer of the image of `case1TLRep`
in `Matrix (Fin n → Fin 3) (Fin n → Fin 3) K` coincides with `(case1TLRep ... n).range`. -/
theorem centralizer_centralizer_case1TLRep {K : Type u} [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 n, TauCeti.qInt K (deltaParam b x₁ x₃) j ≠ 0) :
    Subalgebra.centralizer K
        (Subalgebra.centralizer K
          ((case1TLRep ha hb hx₁ hx₃ hpoly n).range :
            Set (Matrix (Fin n → Fin 3) (Fin n → Fin 3) K)) :
          Set (Matrix (Fin n → Fin 3) (Fin n → Fin 3) K)) =
      (case1TLRep ha hb hx₁ hx₃ hpoly n).range := by
  have : IsSemisimpleRing (TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n) :=
    TemperleyLiebRep.isSemisimpleRing_temperleyLieb K (deltaParam b x₁ x₃) hδ
  let eMat : Matrix (Fin n → Fin 3) (Fin n → Fin 3) K ≃ₐ[K]
      Module.End K ((Fin n → Fin 3) → K) := Matrix.toLinAlgEquiv'
  let ρ : TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n →ₐ[K]
      Module.End K ((Fin n → Fin 3) → K) :=
    eMat.toAlgHom.comp (case1TLRep ha hb hx₁ hx₃ hpoly n)
  have hfin : Module.Finite K ((Fin n → Fin 3) → K) := inferInstance
  have : Module.Finite (Module.End ρ.range ((Fin n → Fin 3) → K)) ((Fin n → Fin 3) → K) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have hdc := AlgHom.centralizer_centralizer_range ρ
  have hrange : ρ.range = (case1TLRep ha hb hx₁ hx₃ hpoly n).range.map eMat.toAlgHom := by
    ext T
    simp [ρ, Subalgebra.mem_map, AlgHom.mem_range]
  have hcent_map : Subalgebra.centralizer K (ρ.range : Set (Module.End K ((Fin n → Fin 3) → K))) =
      (Subalgebra.centralizer K ((case1TLRep ha hb hx₁ hx₃ hpoly n).range :
        Set (Matrix (Fin n → Fin 3) (Fin n → Fin 3) K))).map eMat.toAlgHom := by
    ext T
    rw [Subalgebra.mem_map]
    constructor
    · intro hT
      refine ⟨eMat.symm T, ?_, eMat.apply_symm_apply T⟩
      rw [← mem_centralizer_map_iff eMat, eMat.apply_symm_apply, ← hrange]
      exact hT
    · rintro ⟨M, hM, rfl⟩
      rw [hrange]
      exact (mem_centralizer_map_iff eMat _ _).mpr hM
  ext M
  rw [← mem_centralizer_map_iff eMat, ← hcent_map, hdc, hrange, Subalgebra.mem_map]
  simp

/-- Nonvanishing of `-omegaComplex` in `ℂ`. -/
theorem complex_case1_a_ne_zero : (-omegaComplex : ℂ) ≠ 0 :=
  neg_ne_zero.mpr omegaComplex_ne_zero

/-- Nonvanishing of `-1` in `ℂ`. -/
theorem complex_case1_b_ne_zero : (-1 : ℂ) ≠ 0 := by norm_num

/-- The concrete `ℂ` parameters `a = -omegaComplex, b = -1, x₁ = 1, x₃ = 1` solve
`case1Poly a b x₁ x₃ = 0`. -/
theorem complex_case1_poly : case1Poly (-omegaComplex) (-1) 1 1 = 0 := by
  rw [case1Poly_def]; linear_combination omegaComplex_sq_add_add_one

/-- The concrete `ℂ` parameters `b = -1, x₁ = 1, x₃ = 1` have loop parameter `δ = 2`. -/
theorem complex_case1_deltaParam : deltaParam (-1 : ℂ) 1 1 = 2 := by
  rw [deltaParam_def, sParam_def]; norm_num

/-- All quantum integers `[j]_2 = j` (`1 ≤ j ≤ n`) are nonzero over `ℂ` at
`case1Matrix (-omegaComplex) (-1) 1 1` simultaneously for every `n : ℕ`. -/
theorem complex_case1_qInt_ne_zero (n : ℕ) :
    ∀ j ∈ Finset.Icc 1 n, TauCeti.qInt ℂ (deltaParam (-1 : ℂ) 1 1) j ≠ 0 := by
  intro j hj
  rw [complex_case1_deltaParam, TauCeti.qInt_two_left]
  exact Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)

/-- **Concrete `ℂ` non-vacuity witness across all ranks `n : ℕ`**: the concrete solution
`M = case1Matrix (-omegaComplex) (-1) 1 1` is an invertible non-SCC ACC Yang–Baxter solution with
`deltaParam = 2` and `[j]_2 = j ≠ 0` for all `j ≥ 1`, simultaneously yielding
`cellMult ... n k = oeisA001906 k` (in particular `cellMult ... n n = Nat.fib (2 * n + 2)`),
injectivity of `case1TLRep ... n`, and the double centralizer equality for every `n : ℕ`. -/
theorem complex_case1_all_ranks_witness :
    let M := case1Matrix (-omegaComplex) (-1) 1 1
    IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0 ∧
      deltaParam (-1 : ℂ) 1 1 = 2 ∧
      (∀ n : ℕ, ∀ j ∈ Finset.Icc 1 n, TauCeti.qInt ℂ (deltaParam (-1 : ℂ) 1 1) j ≠ 0) ∧
      (∀ n : ℕ, ∀ k ≤ n, Even (n - k) →
        cellMult complex_case1_a_ne_zero complex_case1_b_ne_zero one_ne_zero one_ne_zero
          complex_case1_poly n k = oeisA001906 k) ∧
      (∀ n : ℕ,
        cellMult complex_case1_a_ne_zero complex_case1_b_ne_zero one_ne_zero one_ne_zero
          complex_case1_poly n n = Nat.fib (2 * n + 2)) ∧
      (∀ n : ℕ, Function.Injective (case1TLRep complex_case1_a_ne_zero
        complex_case1_b_ne_zero one_ne_zero one_ne_zero complex_case1_poly n)) ∧
      (∀ n : ℕ, Subalgebra.centralizer ℂ
          (Subalgebra.centralizer ℂ
            ((case1TLRep complex_case1_a_ne_zero complex_case1_b_ne_zero one_ne_zero one_ne_zero
              complex_case1_poly n).range :
              Set (Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ)) :
            Set (Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ)) =
          (case1TLRep complex_case1_a_ne_zero complex_case1_b_ne_zero one_ne_zero one_ne_zero
            complex_case1_poly n).range) := by
  have ha1 : (-omegaComplex : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, omegaComplex_re, Complex.one_re] at hre
    norm_num at hre
  obtain ⟨hACC, hNSCC, hU, hYB⟩ := inTable1Families_sound ((inTable1Families_iff _).mpr
    (Or.inl ⟨-omegaComplex, -1, 1, 1, complex_case1_a_ne_zero, ha1, complex_case1_b_ne_zero,
      one_ne_zero, one_ne_zero, complex_case1_poly, rfl⟩))
  exact ⟨hACC, hNSCC, hU, hYB, complex_case1_deltaParam, complex_case1_qInt_ne_zero,
    fun n _ hk hev ↦ cellMult_eq_oeisA001906 complex_case1_a_ne_zero complex_case1_b_ne_zero
      one_ne_zero one_ne_zero complex_case1_poly n (complex_case1_qInt_ne_zero n) hk hev,
    fun n ↦ cellMult_self_eq_oeisA001906 complex_case1_a_ne_zero complex_case1_b_ne_zero
      one_ne_zero one_ne_zero complex_case1_poly n (complex_case1_qInt_ne_zero n),
    fun n ↦ case1TLRep_injective complex_case1_a_ne_zero complex_case1_b_ne_zero one_ne_zero
      one_ne_zero complex_case1_poly n (complex_case1_qInt_ne_zero n),
    fun n ↦ centralizer_centralizer_case1TLRep complex_case1_a_ne_zero complex_case1_b_ne_zero
      one_ne_zero one_ne_zero complex_case1_poly n (complex_case1_qInt_ne_zero n)⟩

end LowRankAndFaithfulness

end Papers.arxiv_2310_03816
