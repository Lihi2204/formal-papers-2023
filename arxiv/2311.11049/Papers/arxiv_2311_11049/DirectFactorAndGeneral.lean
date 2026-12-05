module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.AbelianConstruction
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.OuterTensor

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Monomial-Support Outer Tensor Products and General Abelian `p`-Groups (§§3.2–3.3)

This module formalizes Sections 3.2 and 3.3 of Sumana Hatui, *On Projective representations of
direct product of groups* (`arXiv:2311.11049`, `lines 550–821`), including:

1. **Monomial-support decomposition and Theorem `\label{alternate}` (§3.2)**: explicit `p × p`
   factor representations `gammaFactorRep`, Mackey induction equivalence from `⟨x_i⟩`,
   irreducibility, recursive `t`-fold outer tensor product `permOuterTensorRep` of dimension
   `p ^ t`, and explicit generator actions on tensor factors.
2. **Example `(ℤ/4)^2 × (ℤ/2)^2`**: radical `G₀ = ⟨x₁^2, x₂^2⟩` and explicit `4`-dimensional
   irreducible representation `example4DimRep` on `(Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)`.
3. **General abelian `p`-group setup (§3.3)**: quotient projection `generalQuotProj` from
   `G₁ p m` onto `G₂ p s` with kernel `pPowSubgroupG₁ p m`, bilinear cohomology inflation for
   `p • [α] = 0`, and realization of irreducible `α`-projective representations of dimension
   `p ^ C.rank`.
4. **Example `(ℤ/p²ℤ)^4`**: inflation of `example1Rep1` and `example1Rep2` for `(1)` and `(2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_11049.permDiagMatrix`, `Papers.arxiv_2311_11049.HFactor`,
  `Papers.arxiv_2311_11049.abelianPProdPermEquiv`,
  `Papers.arxiv_2311_11049.gammaFactorCocycle`, `Papers.arxiv_2311_11049.gammaFactorRep`,
  `Papers.arxiv_2311_11049.finrank_gammaFactorRep`,
  `Papers.arxiv_2311_11049.isIrreducibleProjectiveRep_gammaFactorRep`,
  `Papers.arxiv_2311_11049.TensorPowerSpace`, `Papers.arxiv_2311_11049.pureTensorPower`,
  `Papers.arxiv_2311_11049.piOuterTensorRep`,
  `Papers.arxiv_2311_11049.permOuterTensorRep`,
  `Papers.arxiv_2311_11049.isIrreducibleProjectiveRep_permOuterTensorRep`.
* `Papers.arxiv_2311_11049.example4DimRep`,
  `Papers.arxiv_2311_11049.finrank_example4DimRep`,
  `Papers.arxiv_2311_11049.isIrreducibleProjectiveRep_example4DimRep`,
  `Papers.arxiv_2311_11049.skewPairingRadical_example4Dim`.
* `Papers.arxiv_2311_11049.generalQuotProj`, `Papers.arxiv_2311_11049.generalQuotEquiv`,
  `Papers.arxiv_2311_11049.exists_bilinear_inflation_of_order_dvd_p`,
  `Papers.arxiv_2311_11049.exists_irreducible_of_general_order_dvd_p`.
* `Papers.arxiv_2311_11049.generalExample1Rep1`,
  `Papers.arxiv_2311_11049.generalExample1Rep2`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 3.2 (`\label{s=t}`, `lines 550–629`): monomial-support case, Theorem
    `\label{alternate}`, and outer tensor product `γ`.
  - Section 3.2 (`lines 749–772`): `4`-dimensional example on `(ℤ/4)^2 × (ℤ/2)^2`.
  - Section 3.3 (`\label{general}`, `lines 776–791`): general abelian `p`-group inflation.
  - Section 3.3 (`lines 802–821`): example on `(ℤ/p²ℤ)^4` `(1)–(2)`.

## Formalization Notes

None in Sections 3.2–3.3 (`lines 550–821`).
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped Matrix TensorProduct

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. Monomial-Support Case `s = t` and Theorem `\label{alternate}` (§3.2) -/

section MonomialSupportSetup

/-- `t × t` matrix over `ZMod p` with a single entry `c i` at column `j i` in row `i`
(`Proj_Abelian.tex`, `lines 554–571`). -/
def permDiagMatrix {p t : ℕ} (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) :
    Matrix (Fin t) (Fin t) (ZMod p) :=
  Matrix.of fun i k ↦ if k = j i then c i else 0

/-- Definitional unfolding of `permDiagMatrix`. -/
theorem permDiagMatrix_def {p t : ℕ} (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) :
    permDiagMatrix j c = Matrix.of fun i k ↦ if k = j i then c i else 0 := by rfl

/-- Entry evaluation of `permDiagMatrix`. -/
@[simp] theorem permDiagMatrix_apply {p t : ℕ} (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p)
    (i k : Fin t) :
    permDiagMatrix j c i k = if k = j i then c i else 0 := by rfl

/-- Rank of `permDiagMatrix j c` over `ZMod p` equals `t` whenever every `c i ≠ 0`. -/
theorem rank_permDiagMatrix {p t : ℕ} [Fact p.Prime] (j : Equiv.Perm (Fin t))
    (c : Fin t → ZMod p) (hc : ∀ i, c i ≠ 0) :
    (permDiagMatrix j c).rank = t := by
  have hker : LinearMap.ker (permDiagMatrix j c).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    ext k; have hi := congrFun hv (j.symm k)
    simp only [Matrix.mulVec, dotProduct, permDiagMatrix_apply, Equiv.apply_symm_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hc (j.symm k))
  have hrk := (permDiagMatrix j c).mulVecLin.finrank_range_add_finrank_ker
  rwa [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk

/-- Every irreducible projective representation for `bilinearCocycleOfMatrix p hr (permDiagMatrix
j c)` with `hc : ∀ i, c i ≠ 0` has dimension `p ^ t` (`Proj_Abelian.tex`, line 573). -/
theorem finrank_eq_pow_of_permDiagMatrix {V : Type*} (p : ℕ) [Fact p.Prime] {t : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p)
    (hc : ∀ i, c i ≠ 0) [AddCommGroup V] [Module ℂ V]
    {ρ : AbelianPProd p r t → V ≃ₗ[ℂ] V}
    (hρ : IsProjectiveRep ρ (bilinearCocycleOfMatrix p hr (permDiagMatrix j c)))
    (hirr : IsIrreducibleProjectiveRep ρ) :
    Module.finrank ℂ V = p ^ t := by
  rw [finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr
    (permDiagMatrix j c) hρ hirr, rank_permDiagMatrix j c hc]

/-- Component factor group `H_i = ⟨x_i⟩ × ⟨y_{j_i}⟩ ≅ ℤ/p^{r_i}ℤ × ℤ/pℤ`
(`Proj_Abelian.tex`, lines 558–576). -/
abbrev HFactor (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (i : Fin t) : Type :=
  AbelianPProd p (fun _ : Fin 1 ↦ r i) 1

/-- Canonical isomorphism `AbelianPProd p r t ≃* ∀ i : Fin t, HFactor p r i` sending
`(a, b) ↦ fun i ↦ (fun _ ↦ a i, fun _ ↦ b (j i))` (`Proj_Abelian.tex`, lines 557–565). -/
def abelianPProdPermEquiv (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (j : Equiv.Perm (Fin t)) :
    AbelianPProd p r t ≃* ∀ i : Fin t, HFactor p r i where
  toFun g i := (fun _ ↦ g.1 i, fun _ ↦ g.2 (j i))
  invFun h := (fun i ↦ (h i).1 0, fun k ↦ (h (j.symm k)).2 0)
  left_inv g := Prod.ext rfl (funext fun k ↦ by dsimp only; rw [j.apply_symm_apply])
  right_inv h := funext fun i ↦ Prod.ext
    (funext fun l ↦ by dsimp only; rw [Fin.eq_zero l])
    (funext fun l ↦ by dsimp only; rw [Fin.eq_zero l, j.symm_apply_apply])
  map_mul' _ _ := funext fun _ ↦ Prod.ext rfl rfl

/-- Definitional unfolding of `abelianPProdPermEquiv`. -/
theorem abelianPProdPermEquiv_def (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (j : Equiv.Perm (Fin t))
    (g : AbelianPProd p r t) :
    abelianPProdPermEquiv p r j g = fun i ↦ (fun _ ↦ g.1 i, fun _ ↦ g.2 (j i)) := by rfl

/-- Coordinatewise evaluation of `abelianPProdPermEquiv`. -/
@[simp] theorem abelianPProdPermEquiv_apply (p : ℕ) {t : ℕ} (r : Fin t → ℕ)
    (j : Equiv.Perm (Fin t)) (a : G₁ p r) (b : G₂ p t) (i : Fin t) :
    abelianPProdPermEquiv p r j (a, b) i = (fun _ ↦ a i, fun _ ↦ b (j i)) := by rfl

/-- Inclusion `HFactor p r i →* AbelianPProd p r t` sending `(x_i, y_{j_i})` into `G`. -/
def hFactorEmb (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (j : Equiv.Perm (Fin t)) (i : Fin t) :
    HFactor p r i →* AbelianPProd p r t where
  toFun h := (Pi.mulSingle i (h.1 0), Pi.mulSingle (j i) (h.2 0))
  map_one' := by ext <;> simp
  map_mul' _ _ := Prod.ext
    (funext fun k ↦ by
      by_cases h : k = i
      · subst h; simp
      · simp [h])
    (funext fun k ↦ by
      by_cases h : k = j i
      · subst h; simp
      · simp [h])

/-- Definitional unfolding of `hFactorEmb`. -/
theorem hFactorEmb_def (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (j : Equiv.Perm (Fin t)) (i : Fin t)
    (h : HFactor p r i) :
    hFactorEmb p r j i h = (Pi.mulSingle i (h.1 0), Pi.mulSingle (j i) (h.2 0)) := by rfl

/-- Evaluation of `hFactorEmb` on a pair `(a₁, b₁)`. -/
@[simp] theorem hFactorEmb_apply (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (j : Equiv.Perm (Fin t))
    (i : Fin t) (a₁ : G₁ p (fun _ : Fin 1 ↦ r i)) (b₁ : G₂ p 1) :
    hFactorEmb p r j i (a₁, b₁) = (Pi.mulSingle i (a₁ 0), Pi.mulSingle (j i) (b₁ 0)) := by rfl

/-- `abelianPProdPermEquiv` maps `hFactorEmb p r j i h` to `Pi.mulSingle i h`. -/
theorem abelianPProdPermEquiv_hFactorEmb (p : ℕ) {t : ℕ} (r : Fin t → ℕ)
    (j : Equiv.Perm (Fin t)) (i : Fin t) (h : HFactor p r i) :
    abelianPProdPermEquiv p r j (hFactorEmb p r j i h) = Pi.mulSingle i h := by
  refine funext fun k ↦ Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · rw [abelianPProdPermEquiv_def, hFactorEmb_def]
    by_cases hki : k = i
    · subst hki; rw [Fin.eq_zero l]; simp
    · simp [hki]
  · rw [abelianPProdPermEquiv_def, hFactorEmb_def]
    by_cases hki : k = i
    · subst hki; rw [Fin.eq_zero l]; simp
    · simp [hki, j.injective.ne hki]

/-- Image of `(xGen p r i, 1)` under `abelianPProdPermEquiv p r j`. -/
@[simp] theorem abelianPProdPermEquiv_xGen (p : ℕ) {t : ℕ} (r : Fin t → ℕ)
    (j : Equiv.Perm (Fin t)) (i : Fin t) :
    abelianPProdPermEquiv p r j (xGen p r i, 1) =
      Pi.mulSingle i (xGen p (fun _ : Fin 1 ↦ r i) 0, (1 : G₂ p 1)) := by
  have h : hFactorEmb p r j i (xGen p (fun _ : Fin 1 ↦ r i) 0, (1 : G₂ p 1)) = (xGen p r i, 1) :=
    Prod.ext (funext fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp [xGen_apply]
      · simp [xGen_apply, hk]) (funext fun _ ↦ by simp)
  rw [← h, abelianPProdPermEquiv_hFactorEmb]

/-- Image of `(1, yGen p t (j i))` under `abelianPProdPermEquiv p r j`. -/
@[simp] theorem abelianPProdPermEquiv_yGen (p : ℕ) {t : ℕ} (r : Fin t → ℕ)
    (j : Equiv.Perm (Fin t)) (i : Fin t) :
    abelianPProdPermEquiv p r j (1, yGen p t (j i)) =
      Pi.mulSingle i ((1 : G₁ p (fun _ : Fin 1 ↦ r i)), yGen p 1 0) := by
  have h : hFactorEmb p r j i ((1 : G₁ p (fun _ : Fin 1 ↦ r i)), yGen p 1 0) =
      (1, yGen p t (j i)) :=
    Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ by
      by_cases hk : k = j i
      · subst hk; simp [yGen_apply]
      · simp [yGen_apply, hk])
  rw [← h, abelianPProdPermEquiv_hFactorEmb]

/-- Canonical factor `2`-cocycle `β` on `AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1` associated to
`c₀ : ZMod p` (`Proj_Abelian.tex`, lines 578–579). -/
noncomputable def gammaFactorCocycle (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p) :
    AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 → AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 → ℂˣ :=
  bilinearCocycleOfMatrix p (fun _ : Fin 1 ↦ hr₀) (Matrix.of fun _ _ ↦ c₀)

/-- Definitional unfolding of `gammaFactorCocycle`. -/
theorem gammaFactorCocycle_def (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p)
    (g h : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) :
    gammaFactorCocycle p hr₀ c₀ g h =
      bilinearCocycleOfMatrix p (fun _ : Fin 1 ↦ hr₀) (Matrix.of fun _ _ ↦ c₀) g h := by rfl

/-- Evaluation of `gammaFactorCocycle` matching `ξ^{c(i,j_i) l' q}` (`Proj_Abelian.tex`,
line 578). -/
@[simp] theorem gammaFactorCocycle_apply (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p)
    (a a' : G₁ p (fun _ : Fin 1 ↦ r₀)) (b b' : G₂ p 1) :
    gammaFactorCocycle p hr₀ c₀ (a, b) (a', b') =
      zmodUnitHom p (Multiplicative.ofAdd
        (castToZModP p hr₀ (a' 0).toAdd * c₀ * (b 0).toAdd)) := by
  rw [gammaFactorCocycle_def, bilinearCocycleOfMatrix_def, bilinearPairingOfMatrix_def]; simp

/-- Restricting `bilinearCocycleOfMatrix p hr (permDiagMatrix j c)` to `HFactor p r i` gives
`gammaFactorCocycle p (hr i) (c i)` (`Proj_Abelian.tex`, lines 578–579). -/
theorem bilinearCocycleOfMatrix_permDiagMatrix_hFactorEmb (p : ℕ) [NeZero p] {t : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p)
    (i : Fin t) (g h : HFactor p r i) :
    bilinearCocycleOfMatrix p hr (permDiagMatrix j c)
        (hFactorEmb p r j i g) (hFactorEmb p r j i h) =
      gammaFactorCocycle p (hr i) (c i) g h := by
  rcases g with ⟨a, b⟩; rcases h with ⟨a', b'⟩
  rw [gammaFactorCocycle_apply, bilinearCocycleOfMatrix_def, bilinearPairingOfMatrix_def]
  congr 2
  simp only [hFactorEmb_apply, Pi.mulSingle_apply]
  rw [Finset.sum_eq_single i (fun i' _ hii' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hii'])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    Finset.sum_eq_single (j i) (fun _ _ hkj ↦ by simp [permDiagMatrix_apply, hkj])
      (fun hj ↦ (hj (Finset.mem_univ (j i))).elim)]
  simp

/-- Factorization of `bilinearCocycleOfMatrix p hr (permDiagMatrix j c)` as a product of
`gammaFactorCocycle p (hr i) (c i)` across `i : Fin t` (`Proj_Abelian.tex`, line 570). -/
theorem bilinearCocycleOfMatrix_permDiagMatrix_eq_prod (p : ℕ) [NeZero p] {t : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p)
    (g g' : AbelianPProd p r t) :
    bilinearCocycleOfMatrix p hr (permDiagMatrix j c) g g' =
      ∏ i : Fin t, gammaFactorCocycle p (hr i) (c i)
        (abelianPProdPermEquiv p r j g i) (abelianPProdPermEquiv p r j g' i) := by
  rcases g with ⟨a, b⟩; rcases g' with ⟨a', b'⟩
  rw [bilinearCocycleOfMatrix_def, bilinearPairingOfMatrix_def]
  simp_rw [abelianPProdPermEquiv_apply, gammaFactorCocycle_apply]
  rw [← map_prod, ← ofAdd_sum]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [permDiagMatrix_apply]

end MonomialSupportSetup

section AlternateTheorem

private theorem zmodUnitHom_ofAdd_neg_natCast_eq_xi_zpow (p : ℕ) [NeZero p] (k : ℕ) :
    ((zmodUnitHom p (Multiplicative.ofAdd (-(k : ZMod p))) : ℂˣ) : ℂ) =
      (xi p : ℂ) ^ (-(k : ℤ)) := by
  have hpos : zmodUnitHom p (Multiplicative.ofAdd (k : ZMod p)) = xi p ^ k := by
    rw [zmodUnitHom_apply, ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, xi_pow_prime, one_pow, one_mul]
  have hmul : zmodUnitHom p (Multiplicative.ofAdd (-(k : ZMod p))) *
      zmodUnitHom p (Multiplicative.ofAdd (k : ZMod p)) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  rw [eq_inv_of_mul_eq_one_left hmul, hpos, ← zpow_natCast, ← zpow_neg]
  exact Units.val_zpow_eq_zpow_val _ _

private theorem fin_sub_one_eq_iff (p : ℕ) [NeZero p] (m n : Fin p) :
    (⟨((m : ZMod p) - 1).val, ZMod.val_lt _⟩ : Fin p) = n ↔
      (m : ZMod p) - (n : ZMod p) = 1 := by
  rw [Fin.ext_iff]; dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast : (((m : ZMod p) - 1).val : ZMod p) = (n : ZMod p) := by rw [h]
    rw [ZMod.natCast_zmod_val] at hcast; linear_combination hcast
  · have hm1 : (m : ZMod p) - 1 = (n : ZMod p) := by linear_combination h
    rw [hm1, ZMod.val_natCast_of_lt n.isLt]

private noncomputable def clockShiftOp (p : ℕ) [NeZero p] (m k : ZMod p) :
    (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) where
  toFun v j := ((zmodUnitHom p (Multiplicative.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
    v ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun v j := ((zmodUnitHom p (Multiplicative.ofAdd (((j : ZMod p) + k) * m)) : ℂˣ) : ℂ) *
    v ⟨((j : ZMod p) + k).val, ZMod.val_lt _⟩
  left_inv v := funext fun j ↦ by
    let j' : Fin p := ⟨((j : ZMod p) + k).val, ZMod.val_lt _⟩
    have hj' : (j' : ZMod p) = (j : ZMod p) + k := ZMod.natCast_zmod_val _
    have hidx : (⟨((j' : ZMod p) - k).val, ZMod.val_lt _⟩ : Fin p) = j :=
      Fin.ext (by dsimp only; rw [hj', add_sub_cancel_right, ZMod.val_natCast_of_lt j.isLt])
    change ((zmodUnitHom p (.ofAdd (((j : ZMod p) + k) * m)) : ℂˣ) : ℂ) *
        (((zmodUnitHom p (.ofAdd (-((j' : ZMod p) * m))) : ℂˣ) : ℂ) *
          v ⟨((j' : ZMod p) - k).val, ZMod.val_lt _⟩) = v j
    rw [hidx, ← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add, hj',
      show ((j : ZMod p) + k) * m + -(((j : ZMod p) + k) * m) = 0 by ring]
    simp
  right_inv v := funext fun j ↦ by
    let j' : Fin p := ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩
    have hj' : (j' : ZMod p) = (j : ZMod p) - k := ZMod.natCast_zmod_val _
    have hidx : (⟨((j' : ZMod p) + k).val, ZMod.val_lt _⟩ : Fin p) = j :=
      Fin.ext (by dsimp only; rw [hj', sub_add_cancel, ZMod.val_natCast_of_lt j.isLt])
    change ((zmodUnitHom p (.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
        (((zmodUnitHom p (.ofAdd (((j' : ZMod p) + k) * m)) : ℂˣ) : ℂ) *
          v ⟨((j' : ZMod p) + k).val, ZMod.val_lt _⟩) = v j
    rw [hidx, ← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add, hj',
      show -((j : ZMod p) * m) + ((j : ZMod p) - k + k) * m = 0 by ring]
    simp

private theorem clockShiftOp_apply (p : ℕ) [NeZero p] (m k : ZMod p) (v : Fin p → ℂ) (j : Fin p) :
    clockShiftOp p m k v j =
      ((zmodUnitHom p (Multiplicative.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
        v ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩ := by rfl

private theorem clockShiftOp_comp (p : ℕ) [NeZero p] (m m' k k' : ZMod p) (v : Fin p → ℂ) :
    clockShiftOp p m k (clockShiftOp p m' k' v) =
      ((zmodUnitHom p (Multiplicative.ofAdd (m' * k)) : ℂˣ) : ℂ) •
        clockShiftOp p (m + m') (k + k') v := by
  ext j; simp only [clockShiftOp_apply, Pi.smul_apply, smul_eq_mul]
  let j' : Fin p := ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩
  have hj' : (j' : ZMod p) = (j : ZMod p) - k := ZMod.natCast_zmod_val _
  change ((zmodUnitHom p (.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
      (((zmodUnitHom p (.ofAdd (-((j' : ZMod p) * m'))) : ℂˣ) : ℂ) *
        v ⟨((j' : ZMod p) - k').val, ZMod.val_lt _⟩) = _
  rw [hj', sub_sub, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add]
  conv_rhs => rw [← Units.val_mul, ← map_mul, ← ofAdd_add]
  congr 4; ring

/-- Explicit `p × p` representation `Γ_i` of `H_i` from **Theorem `\label{alternate}`**
(`Proj_Abelian.tex`, lines 582–596). -/
noncomputable def gammaFactorRep (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p) :
    AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  fun ⟨a, b⟩ ↦ clockShiftOp p (castToZModP p hr₀ (a 0).toAdd * c₀) (b 0).toAdd

/-- Definitional unfolding of `gammaFactorRep`. -/
theorem gammaFactorRep_def (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p)
    (g : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) (v : Fin p → ℂ) :
    gammaFactorRep p hr₀ c₀ g v = fun m : Fin p ↦
      ((zmodUnitHom p (Multiplicative.ofAdd
        (-((m : ZMod p) * (castToZModP p hr₀ (g.1 0).toAdd * c₀)))) : ℂˣ) : ℂ) *
        v ⟨((m : ZMod p) - (g.2 0).toAdd).val, ZMod.val_lt _⟩ := by rfl

/-- Evaluation of `gammaFactorRep` on `(a, b)` and `v : Fin p → ℂ`. -/
@[simp] theorem gammaFactorRep_apply (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p)
    (a : G₁ p (fun _ : Fin 1 ↦ r₀)) (b : G₂ p 1) (v : Fin p → ℂ) (m : Fin p) :
    gammaFactorRep p hr₀ c₀ (a, b) v m =
      ((zmodUnitHom p (Multiplicative.ofAdd
        (-((m : ZMod p) * (castToZModP p hr₀ (a 0).toAdd * c₀)))) : ℂˣ) : ℂ) *
        v ⟨((m : ZMod p) - (b 0).toAdd).val, ZMod.val_lt _⟩ := by rfl

/-- Root-of-unity conversion for `Γ_i(x_i)` diagonal entries:
`zmodUnitHom p (.ofAdd (-((m : ZMod p) * c₀))) = (xi p : ℂ) ^ (-((m : ℕ) * c₀.val : ℤ))`. -/
theorem zmodUnitHom_mul_eq_xi_zpow (p : ℕ) [NeZero p] (m : Fin p) (c₀ : ZMod p) :
    ((zmodUnitHom p (Multiplicative.ofAdd (-((m : ZMod p) * c₀))) : ℂˣ) : ℂ) =
      (xi p : ℂ) ^ (-((m : ℕ) * c₀.val : ℤ)) := by
  have hm : (m : ZMod p) * c₀ = (((m : ℕ) * c₀.val : ℕ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hm, zmodUnitHom_ofAdd_neg_natCast_eq_xi_zpow]; rfl

/-- Generator action `Γ_i(x_i)` in **Theorem `\label{alternate}`** (`Proj_Abelian.tex`,
lines 584–589): diagonal matrix with `(m, m)` entry `ξ^{-m c_i}` (`0 ≤ m < p`). -/
theorem gammaFactorRep_x_single (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p)
    (m n : Fin p) :
    gammaFactorRep p hr₀ c₀ (xGen p (fun _ : Fin 1 ↦ r₀) 0, 1) (Pi.single n 1) m =
      if m = n then (xi p : ℂ) ^ (-((m : ℕ) * c₀.val : ℤ)) else 0 := by
  rw [gammaFactorRep_apply]
  simp only [xGen_apply, ↓reduceIte, toAdd_ofAdd, map_one, one_mul, Pi.one_apply, toAdd_one,
    sub_zero, ZMod.val_natCast_of_lt m.isLt, Fin.eta, Pi.single_apply, zmodUnitHom_mul_eq_xi_zpow]
  split_ifs <;> simp

/-- Generator action `Γ_i(y_{j_i})` in **Theorem `\label{alternate}`** (`Proj_Abelian.tex`,
lines 590–595): `(m, n)` entry is `1` if `m - n ≡ 1 (mod p)` and `0` otherwise. -/
theorem gammaFactorRep_y_single (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p)
    (m n : Fin p) :
    gammaFactorRep p hr₀ c₀ (1, yGen p 1 0) (Pi.single n 1) m =
      if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0 := by
  rw [gammaFactorRep_apply]
  simp only [Pi.one_apply, toAdd_one, map_zero, zero_mul, mul_zero, neg_zero, ofAdd_zero,
    map_one, Units.val_one, one_mul, yGen_apply, ↓reduceIte, toAdd_ofAdd, Pi.single_apply,
    fin_sub_one_eq_iff]

/-- `gammaFactorRep p hr₀ c₀` is a `gammaFactorCocycle p hr₀ c₀`-projective representation. -/
theorem isProjectiveRep_gammaFactorRep (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p) :
    IsProjectiveRep (gammaFactorRep p hr₀ c₀) (gammaFactorCocycle p hr₀ c₀) := by
  refine IsProjectiveRep.of_map_one_mul_apply ?_ ?_
  · ext v j; change gammaFactorRep p hr₀ c₀ (1, 1) v j = v j
    simp [ZMod.val_natCast_of_lt j.isLt]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ v
    have hcomp := clockShiftOp_comp p (castToZModP p hr₀ (a 0).toAdd * c₀)
      (castToZModP p hr₀ (a' 0).toAdd * c₀) (b 0).toAdd (b' 0).toAdd v
    change clockShiftOp p (castToZModP p hr₀ (a 0).toAdd * c₀) (b 0).toAdd
        (clockShiftOp p (castToZModP p hr₀ (a' 0).toAdd * c₀) (b' 0).toAdd v) = _
    rw [hcomp]; congr 1
    · rw [gammaFactorCocycle_apply]
    · simp only [gammaFactorRep, Pi.mul_apply, toAdd_mul, map_add, add_mul]

/-- Complex dimension of the representation space of `gammaFactorRep`. -/
theorem finrank_gammaFactorRep (p : ℕ) : Module.finrank ℂ (Fin p → ℂ) = p := by simp

/-- Subgroup `⟨x_i⟩` inside `AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1` (`Proj_Abelian.tex`,
line 603). -/
def xFactorSubgroup (p r₀ : ℕ) : Subgroup (AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) :=
  Subgroup.closure {(xGen p (fun _ : Fin 1 ↦ r₀) 0, (1 : G₂ p 1))}

/-- Definitional unfolding of `xFactorSubgroup`. -/
theorem xFactorSubgroup_def (p r₀ : ℕ) :
    xFactorSubgroup p r₀ =
      Subgroup.closure {(xGen p (fun _ : Fin 1 ↦ r₀) 0, (1 : G₂ p 1))} := by rfl

/-- `xFactorSubgroup p r₀` coincides with `⊤ × ⊥`. -/
theorem xFactorSubgroup_eq_prod (p r₀ : ℕ) [NeZero p] :
    xFactorSubgroup p r₀ =
      Subgroup.prod (⊤ : Subgroup (G₁ p (fun _ : Fin 1 ↦ r₀))) (⊥ : Subgroup (G₂ p 1)) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro g rfl; exact ⟨trivial, rfl⟩
  · rintro ⟨a, b⟩ ⟨_, hb⟩
    have ha : a = xGen p (fun _ : Fin 1 ↦ r₀) 0 ^ (a 0).toAdd.val := by
      simpa using (prod_xGen_pow p (fun _ : Fin 1 ↦ r₀) a).symm
    have heq : (a, b) = (xGen p (fun _ : Fin 1 ↦ r₀) 0, (1 : G₂ p 1)) ^ (a 0).toAdd.val :=
      Prod.ext ha (by simp [show b = 1 from hb])
    exact heq ▸ Subgroup.pow_mem _ (Subgroup.subset_closure rfl) _

/-- Transversal `T = {y_{j_i}^k | 0 ≤ k < p}` of `⟨x_i⟩` in `H_i` (`Proj_Abelian.tex`,
line 603). -/
def xFactorTransversal (p r₀ : ℕ) : Set (AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) :=
  {g | ∃ k : Fin p, g = (1, yGen p 1 0 ^ (k : ℕ))}

/-- Definitional unfolding of `xFactorTransversal`. -/
theorem xFactorTransversal_def (p r₀ : ℕ) :
    xFactorTransversal p r₀ = {g | ∃ k : Fin p, g = (1, yGen p 1 0 ^ (k : ℕ))} := by rfl

/-- `1 ∈ xFactorTransversal p r₀` whenever `p ≠ 0`. -/
theorem one_mem_xFactorTransversal (p r₀ : ℕ) [NeZero p] :
    (1 : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) ∈ xFactorTransversal p r₀ :=
  ⟨⟨0, NeZero.pos p⟩, Prod.ext rfl (by simp)⟩

/-- `xFactorTransversal p r₀` is a transversal of `xFactorSubgroup p r₀` in `H_i`. -/
theorem bijective_quotient_mk_xFactorTransversal (p r₀ : ℕ) [NeZero p] :
    Function.Bijective
      (fun t : xFactorTransversal p r₀ ↦ QuotientGroup.mk (s := xFactorSubgroup p r₀) t.1) := by
  refine ⟨?_, fun q ↦ ?_⟩
  · rintro ⟨g₁, k₁, rfl⟩ ⟨g₂, k₂, rfl⟩ hq
    rw [QuotientGroup.eq, xFactorSubgroup_eq_prod, Subgroup.mem_prod, Subgroup.mem_bot] at hq
    have h1 : (yGen p 1 0 ^ (k₁ : ℕ))⁻¹ * yGen p 1 0 ^ (k₂ : ℕ) = 1 := hq.2
    have hk : (yGen p 1 0 ^ (k₁ : ℕ)) 0 = (yGen p 1 0 ^ (k₂ : ℕ)) 0 :=
      (inv_mul_eq_one.mp h1).symm ▸ rfl
    simp only [Pi.pow_apply, yGen_apply, ↓reduceIte, ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hk
    have hk' := congrArg (fun x ↦ ZMod.val (Multiplicative.toAdd x)) hk
    simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt k₁.isLt,
      ZMod.val_natCast_of_lt k₂.isLt] at hk'
    exact Subtype.ext (Prod.ext rfl (by rw [Fin.ext hk']))
  · induction q using QuotientGroup.induction_on with | H x =>
      rcases x with ⟨a, b⟩
      let k : Fin p := ⟨(b 0).toAdd.val, ZMod.val_lt _⟩
      refine ⟨⟨(1, yGen p 1 0 ^ (k : ℕ)), k, rfl⟩, QuotientGroup.eq.mpr ?_⟩
      rw [xFactorSubgroup_eq_prod, Subgroup.mem_prod, Subgroup.mem_bot]
      refine ⟨trivial, funext fun c ↦ ?_⟩
      rw [Fin.eq_zero c]; simp [k, yGen_apply, ← ofAdd_nsmul]

private theorem isProjectiveRep_trivRep_xFactor (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (c₀ : ZMod p) :
    IsProjectiveRep (trivRep (xFactorSubgroup p r₀))
      (fun x y : xFactorSubgroup p r₀ ↦ gammaFactorCocycle p hr₀ c₀ x y) := by
  refine IsProjectiveRep.of_map_one_mul_apply (LinearEquiv.ext fun _ ↦ by simp [trivRep_apply])
    fun x y v ↦ ?_
  have hx' : (x : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) ∈
      Subgroup.prod (⊤ : Subgroup (G₁ p (fun _ : Fin 1 ↦ r₀))) (⊥ : Subgroup (G₂ p 1)) := by
    simpa only [← xFactorSubgroup_eq_prod p r₀] using x.2
  have hx : x.1.2 = 1 := hx'.2
  simp [gammaFactorCocycle_def, bilinearCocycleOfMatrix_def, hx]

private theorem not_isLinearlyProjectiveEquiv_conj_trivRep_xFactor (p : ℕ) [Fact p.Prime]
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0)
    {z : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1} (hz : z ∈ xFactorTransversal p r₀)
    (hz1 : z ≠ 1) :
    ¬ IsLinearlyProjectiveEquiv (trivRep (xFactorSubgroup p r₀))
      (conjProjectiveRep (gammaFactorCocycle p hr₀ c₀) (trivRep (xFactorSubgroup p r₀)) z) := by
  let _ := (isProjectiveRep_gammaFactorRep p hr₀ c₀).isFactorSet
  obtain ⟨k, rfl⟩ := hz
  have hk0 : (k : ZMod p) ≠ 0 := fun h0 ↦ hz1 <| by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt k.isLt, ZMod.val_zero] at hv; rw [hv, pow_zero]; rfl
  intro heq; obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heq
  let x : xFactorSubgroup p r₀ := ⟨(xGen p (fun _ : Fin 1 ↦ r₀) 0, 1),
    Subgroup.subset_closure rfl⟩
  have hm := e.map_apply x 1
  have hconj : conjProjectiveRep (gammaFactorCocycle p hr₀ c₀)
      (trivRep (xFactorSubgroup p r₀)) (1, yGen p 1 0 ^ (k : ℕ)) x (e 1) =
      (((gammaFactorCocycle p hr₀ c₀ (1, yGen p 1 0 ^ (k : ℕ)) x.1)⁻¹ : ℂˣ) : ℂ) • e 1 := by
    rw [conjProjectiveRep_apply, conjProjectiveScalar_eq_mul_inv, trivRep_apply]
    have hcomm : (1, yGen p 1 0 ^ (k : ℕ))⁻¹ * (x.1 : AbelianPProd p _ 1) *
        (1, yGen p 1 0 ^ (k : ℕ)) = x.1 := by
      rw [mul_comm _ x.1, mul_assoc, inv_mul_cancel, mul_one]
    rw [hcomm, show gammaFactorCocycle p hr₀ c₀ x.1 (1, yGen p 1 0 ^ (k : ℕ)) = 1 by simp [x],
      one_mul]
  rw [trivRep_apply, hconj] at hm
  have he1 : e 1 ≠ 0 := fun h0 ↦ one_ne_zero (e.injective (h0.trans e.map_zero.symm))
  have hscal := smul_left_injective ℂ he1 (hm.symm.trans (one_smul ℂ (e 1)).symm)
  have hval : gammaFactorCocycle p hr₀ c₀ (1, yGen p 1 0 ^ (k : ℕ)) x.1 = 1 :=
    inv_injective (Units.ext hscal)
  rw [gammaFactorCocycle_apply] at hval
  simp only [xGen_apply, ↓reduceIte, toAdd_ofAdd, map_one, one_mul, Pi.pow_apply, yGen_apply,
    ← ofAdd_nsmul, nsmul_eq_mul, mul_one, zmodUnitHom_eq_one_iff, ofAdd_eq_one,
    mul_eq_zero] at hval
  exact hval.elim hc₀ hk0

/-- Induced representation `Ind_{⟨x_i⟩}^{H_i}(1)` from the proof of **Theorem
`\label{alternate}`** (`Proj_Abelian.tex`, lines 603–604). -/
noncomputable def gammaFactorIndRep (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c₀ : ZMod p) :
    AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 →
      ((AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 ⧸ xFactorSubgroup p r₀) →₀ ℂ) ≃ₗ[ℂ]
        ((AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 ⧸ xFactorSubgroup p r₀) →₀ ℂ) :=
  indProjectiveRep
    (transversalSection (xFactorTransversal p r₀) (bijective_quotient_mk_xFactorTransversal p r₀))
    (quotientGroup_mk_transversalSection (xFactorTransversal p r₀)
      (bijective_quotient_mk_xFactorTransversal p r₀))
    (gammaFactorCocycle p hr₀ c₀) (trivRep (xFactorSubgroup p r₀))

/-- Irreducibility of `Ind_{⟨x_i⟩}^{H_i}(1)` via Theorem `\label{Mackey}` (`Proj_Abelian.tex`,
lines 603–604). -/
theorem isIrreducibleProjectiveRep_gammaFactorIndRep (p : ℕ) [Fact p.Prime] {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) :
    IsIrreducibleProjectiveRep (gammaFactorIndRep p hr₀ c₀) := by
  let _ := (isProjectiveRep_gammaFactorRep p hr₀ c₀).isFactorSet
  have (_ : Fin 1) : NeZero (p ^ r₀) := ⟨pow_ne_zero r₀ (Fact.out : p.Prime).ne_zero⟩
  rw [gammaFactorIndRep]
  exact (mackey_irreducibility_criterion (xFactorTransversal p r₀)
    (one_mem_xFactorTransversal p r₀) (bijective_quotient_mk_xFactorTransversal p r₀)
    (isProjectiveRep_trivRep_xFactor p hr₀ c₀)
    (isIrreducibleProjectiveRep_trivRep (xFactorSubgroup p r₀))).mpr
    fun _ hz hz1 ↦ not_isLinearlyProjectiveEquiv_conj_trivRep_xFactor p hr₀ hc₀ hz hz1

/-- Explicit `ProjectiveLinearEquiv` identifying `gammaFactorRep p hr₀ c₀` with
`gammaFactorIndRep p hr₀ c₀ = Ind_{⟨x_i⟩}^{H_i}(1)` (`Proj_Abelian.tex`, lines 583–605). -/
theorem isLinearlyProjectiveEquiv_gammaFactorRep_ind (p : ℕ) [NeZero p] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (c₀ : ZMod p) :
    IsLinearlyProjectiveEquiv (gammaFactorRep p hr₀ c₀) (gammaFactorIndRep p hr₀ c₀) := by
  let gRep : Fin p → AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 := fun n ↦ (1, yGen p 1 0 ^ (n : ℕ))
  have hbij := bijective_quotient_mk_xFactorTransversal p r₀
  let s := transversalSection (xFactorTransversal p r₀) hbij
  have hs_gRep (n : Fin p) : s (QuotientGroup.mk (gRep n)) = gRep n :=
    congrArg Subtype.val <| @hbij.1
      ⟨s (QuotientGroup.mk (gRep n)), mem_transversalSection _ hbij _⟩
      ⟨gRep n, ⟨n, rfl⟩⟩ (quotientGroup_mk_transversalSection _ hbij _)
  let qEquiv : Fin p ≃ (AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 ⧸ xFactorSubgroup p r₀) :=
    { toFun := fun n ↦ QuotientGroup.mk (gRep n)
      invFun := fun q ↦ ⟨((s q).2 0).toAdd.val, ZMod.val_lt _⟩
      left_inv := fun n ↦ by
        change ⟨((s (QuotientGroup.mk (gRep n))).2 0).toAdd.val, ZMod.val_lt _⟩ = n
        rw [hs_gRep]; ext; simp [gRep, yGen_apply, ← ofAdd_nsmul, ZMod.val_natCast_of_lt n.isLt]
      right_inv := fun q ↦ by
        obtain ⟨k, hks⟩ := mem_transversalSection (xFactorTransversal p r₀) hbij q
        have hs_eq : s q = gRep k := hks
        have hidx : (⟨((s q).2 0).toAdd.val, ZMod.val_lt _⟩ : Fin p) = k := by
          ext; dsimp only; rw [hs_eq]
          simp [gRep, yGen_apply, ← ofAdd_nsmul, ZMod.val_natCast_of_lt k.isLt]
        change QuotientGroup.mk (gRep ⟨((s q).2 0).toAdd.val, ZMod.val_lt _⟩) = q
        rw [hidx, ← hs_eq]; exact quotientGroup_mk_transversalSection _ hbij q }
  let e : (Fin p → ℂ) ≃ₗ[ℂ]
      ((AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1 ⧸ xFactorSubgroup p r₀) →₀ ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ qEquiv.symm).trans
      (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm
  have he_apply (u : Fin p → ℂ) (m : Fin p) : e u (qEquiv m) = u m := by
    change u (qEquiv.symm (qEquiv m)) = u m; rw [qEquiv.symm_apply_apply]
  refine isLinearlyProjectiveEquiv_iff.mpr
    ⟨ProjectiveLinearEquiv.ofBijective e.toLinearMap ?_ e.bijective⟩
  rw [isProjectiveIntertwining_iff]; intro ⟨a, b⟩ v; refine Finsupp.ext fun q ↦ ?_
  obtain ⟨m, rfl⟩ := qEquiv.surjective q
  let m' : Fin p := ⟨((m : ZMod p) - (b 0).toAdd).val, ZMod.val_lt _⟩
  have hm' : (m' : ZMod p) = (m : ZMod p) - (b 0).toAdd := ZMod.natCast_zmod_val _
  have hsmul : ((a, b) : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1)⁻¹ • qEquiv m = qEquiv m' := by
    change QuotientGroup.mk (s := xFactorSubgroup p r₀) ((a, b)⁻¹ * gRep m) =
      QuotientGroup.mk (gRep m')
    rw [QuotientGroup.eq, xFactorSubgroup_eq_prod, Subgroup.mem_prod, Subgroup.mem_bot]
    refine ⟨trivial, funext fun j ↦ ?_⟩
    rw [Fin.eq_zero j]; simp [gRep, yGen_apply, ← ofAdd_nsmul, hm']
  change e (gammaFactorRep p hr₀ c₀ (a, b) v) (qEquiv m) =
    gammaFactorIndRep p hr₀ c₀ (a, b) (e v) (qEquiv m)
  rw [he_apply, gammaFactorRep_apply, gammaFactorIndRep, indProjectiveRep_apply_eval,
    trivRep_apply, hsmul, he_apply, smul_eq_mul]
  congr 1
  rw [indProjectiveScalar_def, show ((a, b) : AbelianPProd p (fun _ : Fin 1 ↦ r₀) 1) •
      qEquiv m' = qEquiv m from hsmul ▸ smul_inv_smul _ (qEquiv m)]
  change _ = ((gammaFactorCocycle p hr₀ c₀ (a, b) (s (QuotientGroup.mk (gRep m'))) *
    (gammaFactorCocycle p hr₀ c₀ (s (QuotientGroup.mk (gRep m)))
      ((s (QuotientGroup.mk (gRep m)))⁻¹ * (a, b) *
        s (QuotientGroup.mk (gRep m'))))⁻¹ : ℂˣ) : ℂ)
  rw [hs_gRep m, hs_gRep m', gammaFactorCocycle_apply, gammaFactorCocycle_apply]
  simp [gRep, yGen_apply, ← ofAdd_nsmul, mul_comm (m : ZMod p)]

/-- **Theorem `\label{alternate}`** (`Proj_Abelian.tex`, lines 582–605): for `c₀ ≠ 0`,
`gammaFactorRep p hr₀ c₀` is an irreducible `p`-dimensional `gammaFactorCocycle p hr₀ c₀`-
projective representation of `H_i`. -/
theorem isIrreducibleProjectiveRep_gammaFactorRep (p : ℕ) [Fact p.Prime] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) :
    IsIrreducibleProjectiveRep (gammaFactorRep p hr₀ c₀) :=
  (isLinearlyProjectiveEquiv_gammaFactorRep_ind p hr₀ c₀).isIrreducibleProjectiveRep_iff.mpr
    (isIrreducibleProjectiveRep_gammaFactorIndRep p hr₀ hc₀)

end AlternateTheorem

section OuterTensorConstruction

/-- Bundled recursive data `(V, AddCommGroup V, Module ℂ V)` for the `n`-fold tensor power. -/
@[expose] def tensorPowerTuple (p : ℕ) :
    ℕ → Σ (V : Type) (_ : AddCommGroup V), Module ℂ V
  | 0 => ⟨ℂ, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := tensorPowerTuple p n
    let _ := prev.2.1; let _ := prev.2.2
    ⟨prev.1 ⊗[ℂ] (Fin p → ℂ), inferInstance, inferInstance⟩

/-- Recursive `n`-fold complex tensor power `(⋯ ((ℂ ⊗[ℂ] V_p) ⊗[ℂ] V_p) ⋯ ⊗[ℂ] V_p)` for
`V_p = Fin p → ℂ` (`Proj_Abelian.tex`, lines 622–628). -/
@[expose] def TensorPowerSpace (p n : ℕ) : Type := (tensorPowerTuple p n).1

instance instAddCommGroupTensorPowerSpace (p n : ℕ) : AddCommGroup (TensorPowerSpace p n) :=
  (tensorPowerTuple p n).2.1

instance instModuleComplexTensorPowerSpace (p n : ℕ) : Module ℂ (TensorPowerSpace p n) :=
  (tensorPowerTuple p n).2.2

private def tensorPowerSuccEquiv (p n : ℕ) :
    TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ) ≃ₗ[ℂ] TensorPowerSpace p (n + 1) where
  toFun x := by change TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ); exact x
  invFun x := by change TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ) at x; exact x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFiniteComplexTensorPowerSpace (p : ℕ) :
    ∀ n, Module.Finite ℂ (TensorPowerSpace p n)
  | 0 => (inferInstance : Module.Finite ℂ ℂ)
  | n + 1 =>
    let _ := instModuleFiniteComplexTensorPowerSpace p n
    Module.Finite.equiv (tensorPowerSuccEquiv p n)

/-- Complex dimension of `TensorPowerSpace p n` equals `p ^ n`. -/
theorem finrank_tensorPowerSpace (p : ℕ) :
    ∀ n : ℕ, Module.finrank ℂ (TensorPowerSpace p n) = p ^ n
  | 0 => by change Module.finrank ℂ ℂ = 1; simp
  | n + 1 => by
    change Module.finrank ℂ (TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ)) = p ^ (n + 1)
    rw [Module.finrank_tensorProduct, finrank_tensorPowerSpace p n,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, pow_succ]

/-- Pure tensor constructor `Fin n → (Fin p → ℂ) → TensorPowerSpace p n`. -/
def pureTensorPower (p : ℕ) : ∀ {n : ℕ}, (Fin n → (Fin p → ℂ)) → TensorPowerSpace p n
  | 0, _ => by change ℂ; exact (1 : ℂ)
  | n + 1, f => by
    change TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ)
    exact pureTensorPower p (fun i ↦ f i.castSucc) ⊗ₜ[ℂ] f (Fin.last n)

/-- Definitional unfolding of `pureTensorPower` at `0`. -/
theorem pureTensorPower_zero (p : ℕ) (f : Fin 0 → (Fin p → ℂ)) :
    pureTensorPower p f = (1 : ℂ) := by rfl

/-- Definitional unfolding of `pureTensorPower` at `n + 1`. -/
theorem pureTensorPower_succ (p : ℕ) {n : ℕ} (f : Fin (n + 1) → (Fin p → ℂ)) :
    pureTensorPower p f =
      pureTensorPower p (fun i ↦ f i.castSucc) ⊗ₜ[ℂ] f (Fin.last n) := by rfl

/-- Pure tensors `pureTensorPower p f` span `TensorPowerSpace p n` over `ℂ`. -/
theorem span_range_pureTensorPower (p : ℕ) :
    ∀ n : ℕ, Submodule.span ℂ (Set.range (pureTensorPower p (n := n))) = ⊤
  | 0 => by
    rw [Submodule.eq_top_iff']; intro z
    have hz : ∀ z : TensorPowerSpace p 0, ∃ c : ℂ, z = c • pureTensorPower p Fin.elim0 := by
      change ∀ z : ℂ, ∃ c : ℂ, z = c • (1 : ℂ); exact fun z ↦ ⟨z, by simp⟩
    obtain ⟨c, rfl⟩ := hz z
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
  | n + 1 => by
    rw [Submodule.eq_top_iff']; intro w
    obtain ⟨w', rfl⟩ := (tensorPowerSuccEquiv p n).surjective w
    induction w' using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul u v =>
      have hu : u ∈ Submodule.span ℂ (Set.range (pureTensorPower p (n := n))) := by
        rw [span_range_pureTensorPower p n]; exact Submodule.mem_top
      induction hu using Submodule.span_induction with
      | zero => rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hx hy
      | smul c _ _ hx =>
        rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c hx
      | mem _ h =>
        obtain ⟨g, rfl⟩ := h
        have hsnoc : tensorPowerSuccEquiv p n (pureTensorPower p g ⊗ₜ[ℂ] v) =
            pureTensorPower p (Fin.snoc g v) := by
          have h1 : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ (Fin p → ℂ)) g v i.castSucc) = g :=
            funext fun _ ↦ by simp
          have h2 : Fin.snoc (α := fun _ ↦ (Fin p → ℂ)) g v (Fin.last n) = v := by simp
          rw [pureTensorPower_succ, h1, h2]; rfl
        exact hsnoc ▸ Submodule.subset_span ⟨Fin.snoc g v, rfl⟩

/-- Product of `n` factor sets `∏ i : Fin n, α i (x i) (y i)` on `∀ i : Fin n, G i`. -/
def piFactorSet {n : ℕ} {G : Fin n → Type*} (α : ∀ i : Fin n, G i → G i → ℂˣ)
    (x y : ∀ i : Fin n, G i) : ℂˣ :=
  ∏ i : Fin n, α i (x i) (y i)

/-- Definitional unfolding of `piFactorSet`. -/
theorem piFactorSet_def {n : ℕ} {G : Fin n → Type*} (α : ∀ i : Fin n, G i → G i → ℂˣ)
    (x y : ∀ i : Fin n, G i) :
    piFactorSet α x y = ∏ i : Fin n, α i (x i) (y i) := by rfl

private def snocMulEquiv {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Monoid (G i)] :
    (∀ i : Fin (n + 1), G i) ≃* (∀ i : Fin n, G i.castSucc) × G (Fin.last n) where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by simp [Fin.snoc_castSucc, Fin.snoc_last]
  map_mul' _ _ := Prod.ext rfl rfl

/-- Recursive `n`-fold outer tensor product `⊠_{i : Fin n} ρ_i` on `TensorPowerSpace p n`
built via `ProjectiveRep.outerTensorProjectiveRep` (`Proj_Abelian.tex`, lines 622–628). -/
def piOuterTensorRep (p : ℕ) : ∀ (n : ℕ) {G : Fin n → Type*},
    (∀ i : Fin n, G i → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)) →
    (∀ i : Fin n, G i) → TensorPowerSpace p n ≃ₗ[ℂ] TensorPowerSpace p n
  | 0, _, _, _ => LinearEquiv.refl ℂ ℂ
  | n + 1, _, ρ, x => by
    change TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ) ≃ₗ[ℂ] TensorPowerSpace p n ⊗[ℂ] (Fin p → ℂ)
    exact outerTensorProjectiveRep (piOuterTensorRep p n fun i ↦ ρ i.castSucc) (ρ (Fin.last n))
      (fun i ↦ x i.castSucc, x (Fin.last n))

/-- Definitional unfolding of `piOuterTensorRep` at `n + 1`. -/
theorem piOuterTensorRep_succ (p n : ℕ) {G : Fin (n + 1) → Type*}
    (ρ : ∀ i : Fin (n + 1), G i → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ))
    (x : ∀ i : Fin (n + 1), G i) :
    piOuterTensorRep p (n + 1) ρ x =
      outerTensorProjectiveRep (piOuterTensorRep p n (fun i ↦ ρ i.castSucc)) (ρ (Fin.last n))
        (fun i ↦ x i.castSucc, x (Fin.last n)) := by rfl

/-- `piOuterTensorRep` is a projective representation with factor set `piFactorSet α`. -/
theorem isProjectiveRep_piOuterTensorRep (p : ℕ) : ∀ (n : ℕ) {G : Fin n → Type*}
    [∀ i, Monoid (G i)] {ρ : ∀ i : Fin n, G i → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)}
    {α : ∀ i : Fin n, G i → G i → ℂˣ}, (∀ i, IsProjectiveRep (ρ i) (α i)) →
    IsProjectiveRep (piOuterTensorRep p n ρ) (piFactorSet α)
  | 0, G, _, ρ, α, _ => by
    have h1 : piFactorSet α = (1 : (∀ i : Fin 0, G i) → (∀ i : Fin 0, G i) → ℂˣ) :=
      funext fun _ ↦ funext fun _ ↦ by simp [piFactorSet_def]
    exact h1 ▸ IsProjectiveRep.of_monoidHom 1
  | n + 1, G, _, ρ, α, hρ => by
    have ih := isProjectiveRep_piOuterTensorRep p n (fun i ↦ hρ i.castSucc)
    have hcomp := (ih.outerTensor (hρ (Fin.last n))).comp (snocMulEquiv G).toMonoidHom
    have hfac : (fun x y : ∀ i : Fin (n + 1), G i ↦
        outerTensorFactorSet (piFactorSet (fun i ↦ α i.castSucc)) (α (Fin.last n))
          (snocMulEquiv G x) (snocMulEquiv G y)) = piFactorSet α := by
      funext x y
      change outerTensorFactorSet (piFactorSet (fun i ↦ α i.castSucc)) (α (Fin.last n))
        (fun i ↦ x i.castSucc, x (Fin.last n)) (fun i ↦ y i.castSucc, y (Fin.last n)) =
        piFactorSet α x y
      rw [outerTensorFactorSet_apply, piFactorSet_def, piFactorSet_def, Fin.prod_univ_castSucc]
    have heq : (fun g : ∀ i : Fin (n + 1), G i ↦
        outerTensorProjectiveRep (piOuterTensorRep p n (fun i ↦ ρ i.castSucc)) (ρ (Fin.last n))
          ((snocMulEquiv G).toMonoidHom g)) = piOuterTensorRep p (n + 1) ρ :=
      funext fun g ↦ (piOuterTensorRep_succ p n ρ g).symm
    exact heq ▸ hfac ▸ hcomp

/-- `piOuterTensorRep` is irreducible whenever each factor `ρ i` is irreducible. -/
theorem isIrreducibleProjectiveRep_piOuterTensorRep (p : ℕ) : ∀ (n : ℕ) {G : Fin n → Type*}
    [∀ i, Monoid (G i)] {ρ : ∀ i : Fin n, G i → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)}
    {α : ∀ i : Fin n, G i → G i → ℂˣ}, (∀ i, IsProjectiveRep (ρ i) (α i)) →
    (∀ i, IsIrreducibleProjectiveRep (ρ i)) →
    IsIrreducibleProjectiveRep (piOuterTensorRep p n ρ)
  | 0, G, _, _, _, _, _ => by
    have h0 : IsIrreducibleProjectiveRep (fun _ : ∀ i : Fin 0, G i ↦ LinearEquiv.refl ℂ ℂ) := by
      refine isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W _ ↦ ?_⟩
      by_cases hW : W = ⊥
      · exact Or.inl hW
      · right; obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
        rw [eq_top_iff]; intro z _
        have hsmul : z = (z * w⁻¹ : ℂ) • w := by
          change z = (z * w⁻¹) * w; rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one]
        exact hsmul ▸ W.smul_mem _ hw
    exact h0
  | n + 1, G, _, ρ, α, hρ, hirr => by
    have ih_proj := isProjectiveRep_piOuterTensorRep p n (fun i ↦ hρ i.castSucc)
    have ih_irr := isIrreducibleProjectiveRep_piOuterTensorRep p n
      (fun i ↦ hρ i.castSucc) (fun i ↦ hirr i.castSucc)
    have hot := isIrreducibleProjectiveRep_outerTensorProjectiveRep
      ih_proj (hρ (Fin.last n)) ih_irr (hirr (Fin.last n))
    have hirr_comp := (isIrreducibleProjectiveRep_comp_iff (snocMulEquiv G).toMonoidHom
      (snocMulEquiv G).surjective _).mpr hot
    have heq : (fun g : ∀ i : Fin (n + 1), G i ↦
        outerTensorProjectiveRep (piOuterTensorRep p n (fun i ↦ ρ i.castSucc)) (ρ (Fin.last n))
          ((snocMulEquiv G).toMonoidHom g)) = piOuterTensorRep p (n + 1) ρ :=
      funext fun g ↦ (piOuterTensorRep_succ p n ρ g).symm
    exact heq ▸ hirr_comp

/-- Factorwise evaluation of `piOuterTensorRep` on pure tensors `pureTensorPower p f`. -/
theorem piOuterTensorRep_pureTensorPower (p : ℕ) : ∀ (n : ℕ) {G : Fin n → Type*}
    (ρ : ∀ i : Fin n, G i → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ))
    (x : ∀ i : Fin n, G i) (f : Fin n → (Fin p → ℂ)),
    piOuterTensorRep p n ρ x (pureTensorPower p f) =
      pureTensorPower p (fun i ↦ ρ i (x i) (f i))
  | 0, _, _, _, _ => rfl
  | n + 1, _, ρ, x, f => by
    have hs : piOuterTensorRep p (n + 1) ρ x (pureTensorPower p f) =
        outerTensorProjectiveRep (piOuterTensorRep p n fun i ↦ ρ i.castSucc) (ρ (Fin.last n))
          (fun i ↦ x i.castSucc, x (Fin.last n))
          ((pureTensorPower p fun i ↦ f i.castSucc) ⊗ₜ[ℂ] f (Fin.last n)) := rfl
    rw [hs, outerTensorProjectiveRep_tmul,
      piOuterTensorRep_pureTensorPower p n (fun i ↦ ρ i.castSucc)]
    rfl

/-- Evaluation of `piOuterTensorRep` on `Pi.mulSingle i g`: acts on tensor factor `i` by
`ρ i g` and trivially on all other factors. -/
theorem piOuterTensorRep_mulSingle_pureTensorPower (p n : ℕ) {G : Fin n → Type*}
    [∀ i, Monoid (G i)] {ρ : ∀ i : Fin n, G i → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)}
    (hone : ∀ i, ρ i 1 = 1) (i : Fin n) (g : G i) (f : Fin n → (Fin p → ℂ)) :
    piOuterTensorRep p n ρ (Pi.mulSingle i g) (pureTensorPower p f) =
      pureTensorPower p (Function.update f i (ρ i g (f i))) := by
  rw [piOuterTensorRep_pureTensorPower]; congr 1; ext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, hone k]

/-- Explicit `p ^ t`-dimensional outer tensor product projective representation `γ` for the
monomial-support case `s = t` (`Proj_Abelian.tex`, lines 622–628). -/
noncomputable def permOuterTensorRep (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) :
    AbelianPProd p r t → TensorPowerSpace p t ≃ₗ[ℂ] TensorPowerSpace p t :=
  fun g ↦ piOuterTensorRep p t (fun i ↦ gammaFactorRep p (hr i) (c i))
    (abelianPProdPermEquiv p r j g)

/-- Definitional unfolding of `permOuterTensorRep`. -/
theorem permOuterTensorRep_def (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) (g : AbelianPProd p r t) :
    permOuterTensorRep p hr j c g =
      piOuterTensorRep p t (fun i ↦ gammaFactorRep p (hr i) (c i))
        (abelianPProdPermEquiv p r j g) := by rfl

/-- `permOuterTensorRep` is a projective representation for
`bilinearCocycleOfMatrix p hr (permDiagMatrix j c)`. -/
theorem isProjectiveRep_permOuterTensorRep (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) :
    IsProjectiveRep (permOuterTensorRep p hr j c)
      (bilinearCocycleOfMatrix p hr (permDiagMatrix j c)) := by
  have hpi := isProjectiveRep_piOuterTensorRep p t
    (fun i ↦ isProjectiveRep_gammaFactorRep p (hr i) (c i))
  have hcomp := hpi.comp (abelianPProdPermEquiv p r j).toMonoidHom
  have hfac : (fun g g' : AbelianPProd p r t ↦
      piFactorSet (fun i ↦ gammaFactorCocycle p (hr i) (c i))
        (abelianPProdPermEquiv p r j g) (abelianPProdPermEquiv p r j g')) =
      bilinearCocycleOfMatrix p hr (permDiagMatrix j c) :=
    funext fun g ↦ funext fun g' ↦
      (bilinearCocycleOfMatrix_permDiagMatrix_eq_prod p hr j c g g').symm
  exact hfac ▸ hcomp

/-- `permOuterTensorRep` is irreducible of complex dimension `p ^ t` whenever every `c i ≠ 0`
(`Proj_Abelian.tex`, lines 622–628). -/
theorem isIrreducibleProjectiveRep_permOuterTensorRep (p : ℕ) [Fact p.Prime] {t : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) {c : Fin t → ZMod p}
    (hc : ∀ i, c i ≠ 0) :
    IsIrreducibleProjectiveRep (permOuterTensorRep p hr j c) :=
  (isIrreducibleProjectiveRep_comp_iff (abelianPProdPermEquiv p r j).toMonoidHom
    (abelianPProdPermEquiv p r j).surjective _).mpr <|
    isIrreducibleProjectiveRep_piOuterTensorRep p t
      (fun i ↦ isProjectiveRep_gammaFactorRep p (hr i) (c i))
      (fun i ↦ isIrreducibleProjectiveRep_gammaFactorRep p (hr i) (hc i))

/-- `γ(x_i)` acts on factor `i` as `Γ_i(x_i)` and trivially on all other tensor factors
(`Proj_Abelian.tex`, line 624). -/
theorem permOuterTensorRep_xGen_pureTensorPower (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) (i : Fin t)
    (f : Fin t → (Fin p → ℂ)) :
    permOuterTensorRep p hr j c (xGen p r i, 1) (pureTensorPower p f) =
      pureTensorPower p (Function.update f i
        (gammaFactorRep p (hr i) (c i) (xGen p (fun _ : Fin 1 ↦ r i) 0, 1) (f i))) := by
  rw [permOuterTensorRep_def, abelianPProdPermEquiv_xGen]
  exact piOuterTensorRep_mulSingle_pureTensorPower p t
    (fun k ↦ (isProjectiveRep_gammaFactorRep p (hr k) (c k)).map_one) i _ f

/-- `γ(y_{j_i})` acts on factor `i` as `Γ_i(y_{j_i})` and trivially on all other tensor factors
(`Proj_Abelian.tex`, line 627). -/
theorem permOuterTensorRep_yGen_pureTensorPower (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (j : Equiv.Perm (Fin t)) (c : Fin t → ZMod p) (i : Fin t)
    (f : Fin t → (Fin p → ℂ)) :
    permOuterTensorRep p hr j c (1, yGen p t (j i)) (pureTensorPower p f) =
      pureTensorPower p (Function.update f i
        (gammaFactorRep p (hr i) (c i) (1, yGen p 1 0) (f i))) := by
  rw [permOuterTensorRep_def, abelianPProdPermEquiv_yGen]
  exact piOuterTensorRep_mulSingle_pureTensorPower p t
    (fun k ↦ (isProjectiveRep_gammaFactorRep p (hr k) (c k)).map_one) i _ f

end OuterTensorConstruction

/-! ### 2. Four-Dimensional Example on `(ℤ/4)^2 × (ℤ/2)^2` (`Proj_Abelian.tex`, lines 749–772) -/

section ExampleFourDim

/-- Positivity of exponents `![2, 2]`. -/
theorem hr_two_two : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := by
  intro i; fin_cases i <;> decide

private theorem hc_one_one : ∀ i : Fin 2, (![1, 1] : Fin 2 → ZMod 2) i ≠ 0 := by
  intro i; fin_cases i <;> decide

private theorem xi_two_eq_neg_one : xi 2 = (-1 : ℂˣ) := Units.ext <| by
  rw [coe_xi]; push_cast
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I / 2 = ↑Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

/-- The bilinear cocycle `α((a, b), (a', b')) = (-1)^{m_1' k_2 + m_2' k_1}` on
`(ℤ/4)^2 × (ℤ/2)^2` (`Proj_Abelian.tex`, line 752). -/
theorem bilinearCocycle_example4Dim_apply (a a' : G₁ 2 ![2, 2]) (b b' : G₂ 2 2) :
    bilinearCocycleOfMatrix 2 hr_two_two (permDiagMatrix (Equiv.swap 0 1) ![1, 1])
        (a, b) (a', b') =
      (-1 : ℂˣ) ^ ((castToZModP 2 (hr_two_two 0) (a' 0).toAdd * (b 1).toAdd +
        castToZModP 2 (hr_two_two 1) (a' 1).toAdd * (b 0).toAdd).val) := by
  rw [bilinearCocycleOfMatrix_apply, xi_two_eq_neg_one]
  congr 2; simp [Fin.sum_univ_two, permDiagMatrix_apply]

/-- Radical `G₀ = ⟨x₁^2, x₂^2⟩` for the `(ℤ/4)^2 × (ℤ/2)^2` example (`Proj_Abelian.tex`,
line 756). -/
theorem skewPairingRadical_example4Dim :
    skewPairingRadical
        (bilinearCocycleOfMatrix 2 hr_two_two (permDiagMatrix (Equiv.swap 0 1) ![1, 1])) =
      Subgroup.closure
        {(xGen 2 ![2, 2] 0 ^ 2, (1 : G₂ 2 2)), (xGen 2 ![2, 2] 1 ^ 2, (1 : G₂ 2 2))} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro ⟨a, b⟩ hab
    rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff] at hab
    have hmod (k : Fin 2) : castToZModP 2 (hr_two_two k) (a k).toAdd = 0 := by
      have h := congrFun hab (Sum.inr (Equiv.swap 0 1 k))
      fin_cases k <;>
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          permDiagMatrix_apply] using h
    have hb (k : Fin 2) : (b k).toAdd = 0 := by
      have h := congrFun hab (Sum.inl (Equiv.swap 0 1 k))
      fin_cases k <;>
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          permDiagMatrix_apply] using h
    have hdvd (k : Fin 2) : ∃ q : ℕ, (a k).toAdd.val = 2 * q :=
      (ZMod.natCast_eq_zero_iff (a k).toAdd.val 2).mp <| by
        have h := hmod k; rwa [← ZMod.natCast_zmod_val (a k).toAdd, castToZModP_natCast] at h
    obtain ⟨q₀, hq₀⟩ := hdvd 0; obtain ⟨q₁, hq₁⟩ := hdvd 1
    have heq : (a, b) = (xGen 2 ![2, 2] 0 ^ 2, (1 : G₂ 2 2)) ^ q₀ *
        (xGen 2 ![2, 2] 1 ^ 2, (1 : G₂ 2 2)) ^ q₁ := by
      refine Prod.ext (funext fun i ↦ Multiplicative.toAdd.injective ?_)
        (funext fun k ↦ Multiplicative.toAdd.injective (by simp [hb k]))
      fin_cases i
      · have h0 : (a 0).toAdd = ((2 * q₀ : ℕ) : ZMod (2 ^ (![2, 2] : Fin 2 → ℕ) 0)) := by
          rw [← hq₀, ZMod.natCast_zmod_val]
        change (a 0).toAdd = Multiplicative.toAdd (((xGen 2 ![2, 2] 0 ^ 2) ^ q₀ *
          (xGen 2 ![2, 2] 1 ^ 2) ^ q₁) 0)
        rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, toAdd_mul, toAdd_pow, toAdd_pow,
          Pi.pow_apply, Pi.pow_apply, toAdd_pow, toAdd_pow, xGen_apply, xGen_apply,
          ite_eq_left_of_eq_true _ _ (eq_true rfl),
          ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
          toAdd_ofAdd, toAdd_one, smul_zero, smul_zero, add_zero, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, h0, Nat.cast_mul]
        exact mul_comm _ _
      · have h1 : (a 1).toAdd = ((2 * q₁ : ℕ) : ZMod (2 ^ (![2, 2] : Fin 2 → ℕ) 1)) := by
          rw [← hq₁, ZMod.natCast_zmod_val]
        change (a 1).toAdd = Multiplicative.toAdd (((xGen 2 ![2, 2] 0 ^ 2) ^ q₀ *
          (xGen 2 ![2, 2] 1 ^ 2) ^ q₁) 1)
        rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, toAdd_mul, toAdd_pow, toAdd_pow,
          Pi.pow_apply, Pi.pow_apply, toAdd_pow, toAdd_pow, xGen_apply, xGen_apply,
          ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
          ite_eq_left_of_eq_true _ _ (eq_true rfl),
          toAdd_one, toAdd_ofAdd, smul_zero, smul_zero, zero_add, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, h1, Nat.cast_mul]
        exact mul_comm _ _
    exact heq ▸ Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl rfl)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr rfl)) _)
  · rintro g (rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff] <;>
      · have hker (i : Fin 2) : coordHom 2 hr_two_two (xGen 2 ![2, 2] i ^ 2, (1 : G₂ 2 2)) = 1 :=
          Multiplicative.toAdd.injective <| funext fun x ↦ by
            rcases x with k | k
            · simp only [coordHom_apply, toAdd_ofAdd, Sum.elim_inl, Pi.pow_apply, xGen_apply,
                toAdd_one, Pi.zero_apply]
              split_ifs
              · rw [← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, mul_one]
                change castToZModP 2 (hr_two_two k) ((2 : ℕ) : ZMod (2 ^ (![2, 2] : Fin 2 → ℕ) k))
                  = 0
                rw [castToZModP_natCast]; decide
              · simp
            · simp
        rw [hker _, toAdd_one, Matrix.mulVec_zero]

/-- Explicit `4`-dimensional projective representation `γ` on `(Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)`
for `(ℤ/4)^2 × (ℤ/2)^2` (`Proj_Abelian.tex`, lines 758–770). -/
noncomputable def example4DimRep :
    AbelianPProd 2 ![2, 2] 2 →
      ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  fun g ↦ outerTensorProjectiveRep
    (gammaFactorRep 2 (hr_two_two 0) 1) (gammaFactorRep 2 (hr_two_two 1) 1)
    (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1) g 0,
      abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1) g 1)

/-- Definitional unfolding of `example4DimRep`. -/
theorem example4DimRep_def (g : AbelianPProd 2 ![2, 2] 2) :
    example4DimRep g = outerTensorProjectiveRep
      (gammaFactorRep 2 (hr_two_two 0) 1) (gammaFactorRep 2 (hr_two_two 1) 1)
      (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1) g 0,
        abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1) g 1) := by rfl

private def example4DimPermHom :
    AbelianPProd 2 ![2, 2] 2 →* HFactor 2 ![2, 2] 0 × HFactor 2 ![2, 2] 1 where
  toFun g := (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1) g 0,
    abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1) g 1)
  map_one' := Prod.ext (congrFun (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1)).map_one 0)
    (congrFun (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1)).map_one 1)
  map_mul' g h := Prod.ext
    (congrFun (map_mul (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1)) g h) 0)
    (congrFun (map_mul (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1)) g h) 1)

/-- `example4DimRep` is a projective representation for
`bilinearCocycleOfMatrix 2 hr_two_two (permDiagMatrix (Equiv.swap 0 1) ![1, 1])`. -/
theorem isProjectiveRep_example4DimRep :
    IsProjectiveRep example4DimRep
      (bilinearCocycleOfMatrix 2 hr_two_two (permDiagMatrix (Equiv.swap 0 1) ![1, 1])) := by
  have hcomp := ((isProjectiveRep_gammaFactorRep 2 (hr_two_two 0) 1).outerTensor
    (isProjectiveRep_gammaFactorRep 2 (hr_two_two 1) 1)).comp example4DimPermHom
  have hfac : (fun g g' : AbelianPProd 2 ![2, 2] 2 ↦
      outerTensorFactorSet (gammaFactorCocycle 2 (hr_two_two 0) 1)
        (gammaFactorCocycle 2 (hr_two_two 1) 1) (example4DimPermHom g)
        (example4DimPermHom g')) =
      bilinearCocycleOfMatrix 2 hr_two_two (permDiagMatrix (Equiv.swap 0 1) ![1, 1]) := by
    funext g g'
    rw [bilinearCocycleOfMatrix_permDiagMatrix_eq_prod, Fin.prod_univ_two,
      outerTensorFactorSet_apply]; rfl
  exact hfac ▸ hcomp

/-- `example4DimRep` is irreducible (`Proj_Abelian.tex`, line 758). -/
theorem isIrreducibleProjectiveRep_example4DimRep :
    IsIrreducibleProjectiveRep example4DimRep := by
  have hsurj : Function.Surjective example4DimPermHom := fun ⟨h₀, h₁⟩ ↦ by
    obtain ⟨g, hg⟩ := (abelianPProdPermEquiv 2 ![2, 2] (Equiv.swap 0 1)).surjective
      fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁
    exact ⟨g, Prod.ext (congrFun hg 0) (congrFun hg 1)⟩
  exact (isIrreducibleProjectiveRep_comp_iff example4DimPermHom hsurj _).mpr <|
    isIrreducibleProjectiveRep_outerTensorProjectiveRep
      (isProjectiveRep_gammaFactorRep 2 (hr_two_two 0) 1)
      (isProjectiveRep_gammaFactorRep 2 (hr_two_two 1) 1)
      (isIrreducibleProjectiveRep_gammaFactorRep 2 (hr_two_two 0) (hc_one_one 0))
      (isIrreducibleProjectiveRep_gammaFactorRep 2 (hr_two_two 1) (hc_one_one 1))

/-- Representation space dimension for `example4DimRep` equals `4`. -/
theorem finrank_example4DimRep : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) = 4 := by
  rw [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Diagonal linear equivalence `diag(1, -1)` on `Fin 2 → ℂ`. -/
noncomputable def pauliDiag2 : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  gammaFactorRep 2 (hr_two_two 0) 1 (xGen 2 (fun _ : Fin 1 ↦ ![2, 2] 0) 0, 1)

/-- Shift linear equivalence `[[0, 1], [1, 0]]` on `Fin 2 → ℂ`. -/
noncomputable def pauliSwap2 : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  gammaFactorRep 2 (hr_two_two 0) 1 (1, yGen 2 1 0)

/-- Entrywise check that `pauliDiag2` acts as `diag(1, -1)`. -/
@[simp] theorem pauliDiag2_apply (v : Fin 2 → ℂ) (m : Fin 2) :
    pauliDiag2 v m = if m = 0 then v 0 else -v 1 := by
  rw [pauliDiag2, gammaFactorRep_apply]
  have hx0 : castToZModP 2 (hr_two_two 0)
      (xGen 2 (fun _ : Fin 1 ↦ ![2, 2] 0) 0 0).toAdd = 1 := by
    simp only [xGen_apply, ↓reduceIte, toAdd_ofAdd, map_one]
  rw [hx0, mul_one, Pi.one_apply, toAdd_one, sub_zero]
  fin_cases m
  · simp
  · have hxi : ((zmodUnitHom 2 (.ofAdd (-(1 : ZMod 2))) : ℂˣ) : ℂ) = -1 := by
      rw [show -(1 : ZMod 2) = 1 by decide, zmodUnitHom_apply, ZMod.val_one, pow_one,
        xi_two_eq_neg_one]; simp
    change ((zmodUnitHom 2 (.ofAdd (-(1 : ZMod 2))) : ℂˣ) : ℂ) * v 1 =
      if (1 : Fin 2) = 0 then v 0 else -v 1
    rw [hxi]; simp

/-- Entrywise check that `pauliSwap2` acts as `[[0, 1], [1, 0]]`. -/
@[simp] theorem pauliSwap2_apply (v : Fin 2 → ℂ) (m : Fin 2) :
    pauliSwap2 v m = if m = 0 then v 1 else v 0 := by
  rw [pauliSwap2, gammaFactorRep_apply]
  have h1 : (1 : G₁ 2 (fun _ : Fin 1 ↦ ![2, 2] 0)) 0 = 1 := rfl
  have hy : (yGen 2 1 0 0).toAdd = 1 := by simp [yGen_apply]
  rw [h1, toAdd_one, map_zero, zero_mul, mul_zero, neg_zero, ofAdd_zero, map_one,
    Units.val_one, one_mul, hy]
  fin_cases m
  · simp [show -(1 : ZMod 2) = 1 by decide, ZMod.val_one]
  · simp

/-- Explicit matrix actions on the generators `x₁, x₂, y₁, y₂` matching lines 760–769 of
`Proj_Abelian.tex`. -/
theorem example4DimRep_generators :
    example4DimRep (xGen 2 ![2, 2] 0, 1) = TensorProduct.congr pauliDiag2 (LinearEquiv.refl ℂ _) ∧
    example4DimRep (xGen 2 ![2, 2] 1, 1) = TensorProduct.congr (LinearEquiv.refl ℂ _) pauliDiag2 ∧
    example4DimRep (1, yGen 2 2 0) = TensorProduct.congr (LinearEquiv.refl ℂ _) pauliSwap2 ∧
    example4DimRep (1, yGen 2 2 1) = TensorProduct.congr pauliSwap2 (LinearEquiv.refl ℂ _) := by
  have h1₀ := (isProjectiveRep_gammaFactorRep 2 (hr_two_two 0) 1).map_one
  have h1₁ := (isProjectiveRep_gammaFactorRep 2 (hr_two_two 1) 1).map_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [example4DimRep_def, abelianPProdPermEquiv_xGen, outerTensorProjectiveRep_apply]
    simp only [Pi.mulSingle_eq_same, ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true,
      Pi.mulSingle_eq_of_ne, h1₁, LinearEquiv.one_eq_refl]; rfl
  · rw [example4DimRep_def, abelianPProdPermEquiv_xGen, outerTensorProjectiveRep_apply]
    simp only [Pi.mulSingle_eq_same, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
      Pi.mulSingle_eq_of_ne, h1₀, LinearEquiv.one_eq_refl]; rfl
  · have hy0 : yGen 2 2 0 = yGen 2 2 (Equiv.swap 0 1 1) := by simp
    rw [example4DimRep_def, hy0, abelianPProdPermEquiv_yGen, outerTensorProjectiveRep_apply]
    simp only [Pi.mulSingle_eq_same, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
      Pi.mulSingle_eq_of_ne, h1₀, LinearEquiv.one_eq_refl]; rfl
  · have hy1 : yGen 2 2 1 = yGen 2 2 (Equiv.swap 0 1 0) := by simp
    rw [example4DimRep_def, hy1, abelianPProdPermEquiv_yGen, outerTensorProjectiveRep_apply]
    simp only [Pi.mulSingle_eq_same, ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true,
      Pi.mulSingle_eq_of_ne, h1₁, LinearEquiv.one_eq_refl]; rfl

end ExampleFourDim

/-! ### 3. General Abelian `p`-Group Setup (§3.3, lines 776–791) -/

section GeneralAbelianSetup

/-- Canonical quotient homomorphism `G₁ p m →* G₂ p s` reducing each coordinate modulo `p`
(`Proj_Abelian.tex`, line 785). -/
def generalQuotProj (p : ℕ) {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    G₁ p m →* G₂ p s where
  toFun b j := Multiplicative.ofAdd (castToZModP p (hm j) (b j).toAdd)
  map_one' := by ext j; simp
  map_mul' _ _ := by ext j; simp

/-- Definitional unfolding of `generalQuotProj`. -/
theorem generalQuotProj_def (p : ℕ) {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) (b : G₁ p m) :
    generalQuotProj p hm b =
      fun j ↦ Multiplicative.ofAdd (castToZModP p (hm j) (b j).toAdd) := by rfl

/-- Coordinatewise evaluation of `generalQuotProj`. -/
@[simp] theorem generalQuotProj_apply (p : ℕ) {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j)
    (b : G₁ p m) (j : Fin s) :
    generalQuotProj p hm b j = Multiplicative.ofAdd (castToZModP p (hm j) (b j).toAdd) := by rfl

/-- `generalQuotProj` sends each generator `xGen p m j` to `yGen p s j`. -/
@[simp] theorem generalQuotProj_xGen (p : ℕ) {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j)
    (j : Fin s) :
    generalQuotProj p hm (xGen p m j) = yGen p s j := by
  ext k; simp only [generalQuotProj_apply, xGen_apply, yGen_apply]; split_ifs <;> simp

/-- `generalQuotProj` is surjective whenever `p ≠ 0`. -/
theorem generalQuotProj_surjective (p : ℕ) [NeZero p] {s : ℕ} {m : Fin s → ℕ}
    (hm : ∀ j, 1 ≤ m j) : Function.Surjective (generalQuotProj p hm) := fun y ↦
  ⟨fun j ↦ Multiplicative.ofAdd ((y j).toAdd.val : ZMod (p ^ m j)), funext fun j ↦ by simp⟩

/-- The kernel of `generalQuotProj p hm` equals `pPowSubgroupG₁ p m`. -/
theorem ker_generalQuotProj (p : ℕ) [NeZero p] {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    (generalQuotProj p hm).ker = pPowSubgroupG₁ p m := by
  ext b; rw [MonoidHom.mem_ker, mem_pPowSubgroupG₁_iff p hm]; simp [funext_iff]

/-- Canonical isomorphism `G₁ p m ⧸ pPowSubgroupG₁ p m ≃* G₂ p s` (`Proj_Abelian.tex`,
line 785). -/
noncomputable def generalQuotEquiv (p : ℕ) [NeZero p] {s : ℕ} {m : Fin s → ℕ}
    (hm : ∀ j, 1 ≤ m j) : G₁ p m ⧸ pPowSubgroupG₁ p m ≃* G₂ p s :=
  (QuotientGroup.quotientMulEquivOfEq (ker_generalQuotProj p hm).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (generalQuotProj p hm)
      (generalQuotProj_surjective p hm))

/-- Evaluation of `generalQuotEquiv` on a coset `QuotientGroup.mk b`. -/
@[simp] theorem generalQuotEquiv_mk (p : ℕ) [NeZero p] {s : ℕ} {m : Fin s → ℕ}
    (hm : ∀ j, 1 ≤ m j) (b : G₁ p m) :
    generalQuotEquiv p hm (QuotientGroup.mk b) = generalQuotProj p hm b := by rfl

private theorem ker_generalQuotProj_le_normalClosure_pow (p : ℕ) [NeZero p] {s : ℕ}
    {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    (generalQuotProj p hm).ker ≤
      Subgroup.normalClosure {x : G₁ p m | ∃ g : G₁ p m, g ^ p = x} := by
  intro b hb
  rw [ker_generalQuotProj p hm, mem_pPowSubgroupG₁_iff p hm] at hb
  refine Subgroup.subset_normalClosure
    ⟨fun j ↦ Multiplicative.ofAdd (((b j).toAdd.val / p : ℕ) : ZMod (p ^ m j)), funext fun j ↦ ?_⟩
  have hval : ((b j).toAdd.val : ZMod p) = 0 := by
    have hj := hb j; rwa [← ZMod.natCast_zmod_val (b j).toAdd, castToZModP_natCast] at hj
  have hdvd : p ∣ (b j).toAdd.val := (ZMod.natCast_eq_zero_iff (b j).toAdd.val p).mp hval
  apply Multiplicative.toAdd.injective
  simp only [Pi.pow_apply, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul]
  have hnat : ((p * ((b j).toAdd.val / p) : ℕ) : ZMod (p ^ m j)) = (b j).toAdd := by
    rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  rwa [Nat.cast_mul] at hnat

/-- Canonical projection `(G₁ p r × G₁ p m) →* AbelianPProd p r s` (`Proj_Abelian.tex`,
line 785). -/
def generalProdProj (p : ℕ) {t s : ℕ} (r : Fin t → ℕ) {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    G₁ p r × G₁ p m →* AbelianPProd p r s :=
  (MonoidHom.id (G₁ p r)).prodMap (generalQuotProj p hm)

/-- Definitional unfolding of `generalProdProj`. -/
theorem generalProdProj_def (p : ℕ) {t s : ℕ} (r : Fin t → ℕ) {m : Fin s → ℕ}
    (hm : ∀ j, 1 ≤ m j) (g : G₁ p r × G₁ p m) :
    generalProdProj p r hm g = (g.1, generalQuotProj p hm g.2) := by rfl

/-- Evaluation of `generalProdProj p r hm` on `(a, b)`. -/
@[simp] theorem generalProdProj_apply (p : ℕ) {t s : ℕ} (r : Fin t → ℕ) {m : Fin s → ℕ}
    (hm : ∀ j, 1 ≤ m j) (a : G₁ p r) (b : G₁ p m) :
    generalProdProj p r hm (a, b) = (a, generalQuotProj p hm b) := by rfl

/-- `generalProdProj` is surjective whenever `p ≠ 0`. -/
theorem generalProdProj_surjective (p : ℕ) [NeZero p] {t s : ℕ} (r : Fin t → ℕ)
    {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    Function.Surjective (generalProdProj p r hm) :=
  Function.surjective_id.prodMap (generalQuotProj_surjective p hm)

/-- **§3.3 Bilinear cohomology inflation** (`Proj_Abelian.tex`, lines 786–790): every bilinear
`2`-cocycle `α` on `G₁ p r × G₁ p m` whose class has order dividing `p` is the inflation along
`generalProdProj p r hm` of `bilinearCocycleOfMatrix p hr C` for some `C : Matrix (Fin t) (Fin s)
(ZMod p)`. -/
theorem exists_bilinear_inflation_of_order_dvd_p (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} {m : Fin s → ℕ} (hr : ∀ i, 1 ≤ r i) (hm : ∀ j, 1 ≤ m j)
    (α : (G₁ p r × G₁ p m) → (G₁ p r × G₁ p m) → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₁ p m) α)
    (hp : p • (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass = 0) :
    ∃ C : Matrix (Fin t) (Fin s) (ZMod p),
      (groupCohomology.map (generalProdProj p r hm)
        (Rep.resOfMulDistribMulActionHom (generalProdProj p r hm) (fun _ _ ↦ rfl)) 2).hom
        (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
          (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (IsFactorSet.toFactorSet α
        (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass := by
  have hc : (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass ∈
      schurMultiplierBilinear ℂ (G₁ p r) (G₁ p m) :=
    (isBilinearCocycle_def (G₁ p r) (G₁ p m) α).mp hα
  have hc' : (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass ∈
      bilinearH2 (G₁ := G₁ p r) (G₂ := G₁ p m) (M := ℂˣ) (fun _ _ ↦ rfl) :=
    (mem_bilinearH2_iff _).mpr ((mem_schurMultiplierBilinear_iff ℂ (G₁ p r) (G₁ p m)).mp hc)
  obtain ⟨cQ, hcQ, hinf⟩ := exists_bilinear_map_quotient
    (M := ℂˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (MonoidHom.id (G₁ p r)) Function.surjective_id
    (generalQuotProj p hm) (generalQuotProj_surjective p hm)
    hc' hp (by simp) (ker_generalQuotProj_le_normalClosure_pow p hm)
  have hcQ' : cQ ∈ schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) :=
    (mem_schurMultiplierBilinear_iff ℂ (G₁ p r) (G₂ p s)).mpr ((mem_bilinearH2_iff _).mp hcQ)
  let C := schurMultiplierBilinearMatrixEquiv p hr ⟨cQ, hcQ'⟩
  refine ⟨C, ?_⟩
  have hsymm : (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      cQ :=
    (coe_schurMultiplierBilinearMatrixEquiv_symm p hr C).symm.trans
      (congrArg Subtype.val ((schurMultiplierBilinearMatrixEquiv p hr).symm_apply_apply
        ⟨cQ, hcQ'⟩))
  rwa [hsymm]

/-- Direct pullback of an irreducible projective representation of `AbelianPProd p r s` along
`generalProdProj p r hm` remains irreducible (`Proj_Abelian.tex`, line 791). -/
theorem isIrreducibleProjectiveRep_comp_generalProdProj (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : AbelianPProd p r s → V ≃ₗ[ℂ] V} {β : AbelianPProd p r s → AbelianPProd p r s → ℂˣ}
    (hβ : IsProjectiveRep τ β) (hirr : IsIrreducibleProjectiveRep τ) :
    IsProjectiveRep (fun g ↦ τ (generalProdProj p r hm g))
        (fun g₁ g₂ ↦ β (generalProdProj p r hm g₁) (generalProdProj p r hm g₂)) ∧
      IsIrreducibleProjectiveRep (fun g ↦ τ (generalProdProj p r hm g)) :=
  ⟨hβ.comp (generalProdProj p r hm),
    (isIrreducibleProjectiveRep_comp_iff (generalProdProj p r hm)
      (generalProdProj_surjective p r hm) τ).mpr hirr⟩

/-- **§3.3 General existence theorem** (`Proj_Abelian.tex`, lines 787–791): every bilinear
`2`-cocycle `α` on `G₁ p r × G₁ p m` with `p • [α] = 0` admits a finite-dimensional irreducible
`α`-projective representation of dimension `p ^ C.rank`, constructed by inflating `rrefIndRep`
along `generalProdProj p r hm`. -/
theorem exists_irreducible_of_general_order_dvd_p (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} {m : Fin s → ℕ} (hr : ∀ i, 1 ≤ r i) (hm : ∀ j, 1 ≤ m j)
    (α : (G₁ p r × G₁ p m) → (G₁ p r × G₁ p m) → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₁ p m) α)
    (hp : p • (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass = 0) :
    ∃ (C : Matrix (Fin t) (Fin s) (ZMod p)) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module.Finite ℂ V) (ρ : (G₁ p r × G₁ p m) → V ≃ₗ[ℂ] V),
      IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ ∧ Module.finrank ℂ V = p ^ C.rank := by
  have (i : Fin t) : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨C, hinf⟩ := exists_bilinear_inflation_of_order_dvd_p p hr hm α hα hp
  have hβ := isProjectiveRep_rrefIndRep p hr C
  have hirr := isIrreducibleProjectiveRep_rrefIndRep p hr C
  let π := generalProdProj p r hm
  have heq : (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass =
      (hβ.comp π).cohomologyClass := by
    rw [(hβ.comp π).cohomologyClass_def, ← hinf]
    have hcom : (hβ.comp π).factorSet =
        (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
          (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).comap
          π (fun _ _ ↦ rfl) := by
      ext ⟨_, _⟩
      rw [IsProjectiveRep.factorSet_apply, FactorSet.comap_apply, IsFactorSet.toFactorSet_apply]
    rw [hcom, ← FactorSet.cohomologyClass_comap]
  obtain ⟨_, -, hρ, hirrρ⟩ := exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap
    π (generalProdProj_surjective p r hm) hβ hirr heq
  exact ⟨C, _, inferInstance, inferInstance, inferInstance, _,
    hρ, hirrρ, finrank_rrefIndRep p r C⟩

end GeneralAbelianSetup

/-! ### 4. Example `(ℤ/p²ℤ)^4` (`Proj_Abelian.tex`, lines 802–821) -/

section GeneralExample

/-- Explicit inflated `p`-dimensional representation `τ₁ = example1Rep1 ∘ (id × generalQuotProj)`
for `(ℤ/p²ℤ)^4` case `(1)` (`Proj_Abelian.tex`, lines 805–810). -/
noncomputable def generalExample1Rep1 (p : ℕ) [NeZero p] :
    (G₁ p ![2, 2] × G₁ p ![2, 2]) → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  fun g ↦ example1Rep1 p hr_two_two (generalProdProj p ![2, 2] hr_two_two g)

/-- Definitional unfolding of `generalExample1Rep1`. -/
theorem generalExample1Rep1_def (p : ℕ) [NeZero p] (g : G₁ p ![2, 2] × G₁ p ![2, 2]) :
    generalExample1Rep1 p g =
      example1Rep1 p hr_two_two (generalProdProj p ![2, 2] hr_two_two g) := by rfl

/-- Explicit inflated `p`-dimensional representation `τ₂ = example1Rep2 ∘ (id × generalQuotProj)`
for `(ℤ/p²ℤ)^4` case `(2)` (`Proj_Abelian.tex`, lines 814–819). -/
noncomputable def generalExample1Rep2 (p : ℕ) [NeZero p] :
    (G₁ p ![2, 2] × G₁ p ![2, 2]) → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  fun g ↦ example1Rep2 p hr_two_two (generalProdProj p ![2, 2] hr_two_two g)

/-- Definitional unfolding of `generalExample1Rep2`. -/
theorem generalExample1Rep2_def (p : ℕ) [NeZero p] (g : G₁ p ![2, 2] × G₁ p ![2, 2]) :
    generalExample1Rep2 p g =
      example1Rep2 p hr_two_two (generalProdProj p ![2, 2] hr_two_two g) := by rfl

/-- Cocycle formula for `(ℤ/p²ℤ)^4` case `(1)`: `α((a, b), (a', b')) = ξ^{m₁'(k₁ + k₂)}`
(`Proj_Abelian.tex`, line 807). -/
theorem generalExample1Cocycle1_apply (p : ℕ) [NeZero p] (a a' b b' : G₁ p ![2, 2]) :
    bilinearCocycleOfMatrix p hr_two_two (example1Matrix1 p)
        (generalProdProj p ![2, 2] hr_two_two (a, b))
        (generalProdProj p ![2, 2] hr_two_two (a', b')) =
      xi p ^ (castToZModP p (hr_two_two 0) (a' 0).toAdd *
        (castToZModP p (hr_two_two 0) (b 0).toAdd +
          castToZModP p (hr_two_two 1) (b 1).toAdd)).val := by
  rw [generalProdProj_apply, generalProdProj_apply, bilinearCocycleOfMatrix_apply,
    example1Matrix1_def]
  simp [Fin.sum_univ_two, mul_add]

/-- `generalExample1Rep1` is an irreducible `p`-dimensional projective representation for `(1)`
matching the generator actions of Example `\ref{example1}` `(1)` (`Proj_Abelian.tex`,
lines 805–810). -/
theorem generalExample1Rep1_spec (p : ℕ) [Fact p.Prime] :
    let π := generalProdProj p ![2, 2] hr_two_two
    IsProjectiveRep (generalExample1Rep1 p)
        (fun g₁ g₂ ↦ bilinearCocycleOfMatrix p hr_two_two (example1Matrix1 p) (π g₁) (π g₂)) ∧
      IsIrreducibleProjectiveRep (generalExample1Rep1 p) ∧
      Module.finrank ℂ (Fin p → ℂ) = p ∧
      (∀ m n : Fin p, generalExample1Rep1 p (xGen p ![2, 2] 0, 1) (Pi.single n 1) m =
        if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0) ∧
      generalExample1Rep1 p (xGen p ![2, 2] 1, 1) = 1 ∧
      (∀ (j : Fin 2) (m n : Fin p),
        generalExample1Rep1 p (1, xGen p ![2, 2] j) (Pi.single n 1) m =
          if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0) := by
  intro π
  obtain ⟨hproj, hirr⟩ := isIrreducibleProjectiveRep_comp_generalProdProj p hr_two_two
    (isProjectiveRep_example1Rep1 p hr_two_two)
    (isIrreducibleProjectiveRep_example1Rep1 p hr_two_two)
  refine ⟨hproj, hirr, finrank_example1Rep1 p,
    fun m n ↦ ?_, ?_, fun j m n ↦ ?_⟩
  · rw [generalExample1Rep1_def, generalProdProj_apply, map_one]
    exact example1Rep1_x1_single p hr_two_two m n
  · rw [generalExample1Rep1_def, generalProdProj_apply, map_one]
    exact example1Rep1_x2 p hr_two_two
  · rw [generalExample1Rep1_def, generalProdProj_apply, generalQuotProj_xGen]
    exact example1Rep1_y_single p hr_two_two j m n

/-- Cocycle formula for `(ℤ/p²ℤ)^4` case `(2)`: `α((a, b), (a', b')) = ξ^{k₁(m₁' + m₂')}`
(`Proj_Abelian.tex`, line 816). -/
theorem generalExample1Cocycle2_apply (p : ℕ) [NeZero p] (a a' b b' : G₁ p ![2, 2]) :
    bilinearCocycleOfMatrix p hr_two_two (example1Matrix2 p)
        (generalProdProj p ![2, 2] hr_two_two (a, b))
        (generalProdProj p ![2, 2] hr_two_two (a', b')) =
      xi p ^ (castToZModP p (hr_two_two 0) (b 0).toAdd *
        (castToZModP p (hr_two_two 0) (a' 0).toAdd +
          castToZModP p (hr_two_two 1) (a' 1).toAdd)).val := by
  rw [generalProdProj_apply, generalProdProj_apply, bilinearCocycleOfMatrix_apply,
    example1Matrix2_def]
  simp only [generalQuotProj_apply, toAdd_ofAdd, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one]
  congr 2; ring

/-- `generalExample1Rep2` is an irreducible `p`-dimensional projective representation for `(2)`
matching the generator actions of Example `\ref{example1}` `(2)` (`Proj_Abelian.tex`,
lines 814–819). -/
theorem generalExample1Rep2_spec (p : ℕ) [Fact p.Prime] :
    let π := generalProdProj p ![2, 2] hr_two_two
    IsProjectiveRep (generalExample1Rep2 p)
        (fun g₁ g₂ ↦ bilinearCocycleOfMatrix p hr_two_two (example1Matrix2 p) (π g₁) (π g₂)) ∧
      IsIrreducibleProjectiveRep (generalExample1Rep2 p) ∧
      Module.finrank ℂ (Fin p → ℂ) = p ∧
      (∀ (i : Fin 2) (m n : Fin p),
        generalExample1Rep2 p (xGen p ![2, 2] i, 1) (Pi.single n 1) m =
          if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0) ∧
      generalExample1Rep2 p (1, xGen p ![2, 2] 1) = 1 ∧
      (∀ m n : Fin p, generalExample1Rep2 p (1, xGen p ![2, 2] 0) (Pi.single n 1) m =
        if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0) := by
  intro π
  obtain ⟨hproj, hirr⟩ := isIrreducibleProjectiveRep_comp_generalProdProj p hr_two_two
    (isProjectiveRep_example1Rep2 p hr_two_two)
    (isIrreducibleProjectiveRep_example1Rep2 p hr_two_two)
  refine ⟨hproj, hirr, finrank_example1Rep2 p, fun i m n ↦ ?_, ?_, fun m n ↦ ?_⟩
  · rw [generalExample1Rep2_def, generalProdProj_apply, map_one]
    exact example1Rep2_x_single p hr_two_two i m n
  · rw [generalExample1Rep2_def, generalProdProj_apply, generalQuotProj_xGen]
    exact example1Rep2_y2 p hr_two_two
  · rw [generalExample1Rep2_def, generalProdProj_apply, generalQuotProj_xGen]
    exact example1Rep2_y1_single p hr_two_two m n

end GeneralExample

end Papers.arxiv_2311_11049
