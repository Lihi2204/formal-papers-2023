module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.Codespace
public import Papers.arxiv_2307_06241.ThreeDimLattice
public import Mathlib.Data.ZMod.Basic

import PaperLib.InformationTheory.Coding.LeeMetric.Sphere
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Quotient Toric Quantum Code (`[[21, 3, 3]]`, $q = 7$)

This module formalizes the three-dimensional quotient torus and CSS quantum code construction of
Section 4 of Trinca, Palazzo, Watanabe, de Albuquerque, Interlando, and de
Andrade, *New Three and Four-Dimensional Toric and Burst-Error-Correcting Quantum Codes*
(`arXiv:2307.06241v1`), building on `Papers.arxiv_2307_06241.ThreeDimLattice` under standard
Lean axioms (see `Papers.arxiv_2307_06241.ThreeDimDistance` for the CSS distance bounds):

1. **Quotient torus `QuotientTorus3` and heptacube parameterization**:
   The order-`7` quotient group `(Fin 3 → ZMod 7) ⧸ classicalCode3`, its additive group
   isomorphism `quotientTorus3AddEquiv : QuotientTorus3 ≃+ ZMod 7`, the fundamental-region
   bijection `heptacubeQuotientEquiv : heptacube ≃ QuotientTorus3`, and elementary step
   translations `torusStep3`.
2. **Three-dimensional quotient toric CSS code `[[21, 3, 3]]`**:
   The 21-qubit CSS code `quotientToricCode3D` with faces as qubits, edges as `X`-checks, and
   cubes as `Z`-checks, proofs of `commutes_quotientToricCode3D`,
   `card_quotientToricCode3D_qubits : Fintype.card (Fin 3 × QuotientTorus3) = 21`,
   `logicalDim_quotientToricCode3D : quotientToricCode3D.logicalDim = 3`, the `Fin 21` reindexing
   `quotientToricCode3DReindexed` with `logicalDim = 3`, and nontrivial stabilizer codespace
   `cssCodespace_quotientToricCode3D_ne_bot`.

## Main declarations

* `QuotientTorus3`, `quotientTorus3Map`, `quotientTorus3Map_def`, `quotientTorus3Map_surjective`,
  `quotientTorus3AddEquiv`, `card_quotientTorus3`, `heptacubeQuotientEquiv`,
  `heptacubeQuotientEquiv_apply`, `torusStep3`, `torusStep3_def`,
  `quotientTorus3AddEquiv_torusStep3`, `forall_eq_of_eq_sub_torusStep3`: order-`7` quotient torus
  and heptacube fundamental-region bijection.
* `quotientToricCode3D`, `quotientToricCode3D_def`, `quotientToricCode3D_hX_apply`,
  `quotientToricCode3D_hZ_apply`, `quotientToricCode3D_hX_mulVec_apply`,
  `quotientToricCode3D_hZ_mulVec_apply`, `commutes_quotientToricCode3D`,
  `card_quotientToricCode3D_qubits`, `logicalDim_quotientToricCode3D`, `qubitEquiv21`,
  `quotientToricCode3DReindexed`, `quotientToricCode3DReindexed_def`,
  `commutes_quotientToricCode3DReindexed`, `logicalDim_quotientToricCode3DReindexed`,
  `cssCodespace_quotientToricCode3D_ne_bot`: `[[21, 3, 3]]` quotient toric CSS code and codespace.

## Source correspondence

* `Artigo_Quantum_Preprint.tex` (`arXiv:2307.06241v1`):
  * Section 4, three-dimensional `[[21, 3, 3]]` quotient toric code:
    `QuotientTorus3`, `heptacubeQuotientEquiv`, `quotientToricCode3D`,
    `commutes_quotientToricCode3D`, `card_quotientToricCode3D_qubits`,
    `logicalDim_quotientToricCode3D`, `quotientToricCode3DReindexed`,
    `logicalDim_quotientToricCode3DReindexed`, `cssCodespace_quotientToricCode3D_ne_bot`.
-/

public section

open Finset Matrix
open scoped Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

/-! ### Three-Dimensional Quotient Toric Quantum Code `[[21, 3, 3]]` -/

section QuotientTorus3

/-- The quotient torus index group $\mathbb{Z}_7^3 / \mathcal{C} \cong \mathbb{Z}^3 /
A_3^T \mathbb{Z}^3$ of order `7`. -/
abbrev QuotientTorus3 := (Fin 3 → ZMod 7) ⧸ classicalCode3

/-- Canonical quotient homomorphism `(Fin 3 → ZMod 7) →+ QuotientTorus3`. -/
def quotientTorus3Map : (Fin 3 → ZMod 7) →+ QuotientTorus3 :=
  QuotientAddGroup.mk' classicalCode3

/-- Definitional expansion of `quotientTorus3Map`. -/
theorem quotientTorus3Map_def :
    quotientTorus3Map = QuotientAddGroup.mk' classicalCode3 := by
  rfl

/-- Pointwise evaluation of `quotientTorus3Map`. -/
theorem quotientTorus3Map_apply (x : Fin 3 → ZMod 7) :
    quotientTorus3Map x = QuotientAddGroup.mk' classicalCode3 x := by
  rfl

/-- `quotientTorus3Map` is surjective. -/
theorem quotientTorus3Map_surjective : Function.Surjective quotientTorus3Map := by
  rw [quotientTorus3Map_def]
  exact QuotientAddGroup.mk'_surjective classicalCode3

/-- Kernel characterization for `quotientTorus3Map`. -/
@[simp]
theorem quotientTorus3Map_eq_zero_iff (x : Fin 3 → ZMod 7) :
    quotientTorus3Map x = 0 ↔ x ∈ classicalCode3 := by
  rw [quotientTorus3Map_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

/-- Equality characterization for `quotientTorus3Map`. -/
theorem quotientTorus3Map_eq_iff (x y : Fin 3 → ZMod 7) :
    quotientTorus3Map x = quotientTorus3Map y ↔ x - y ∈ classicalCode3 := by
  rw [← sub_eq_zero, ← map_sub, quotientTorus3Map_eq_zero_iff]

/-- Linear functional `(x₀, x₁, x₂) ↦ 5 x₀ + 3 x₁ + x₂` on `Fin 3 → ZMod 7` with kernel
`classicalCode3`. -/
private def torusProjHom : (Fin 3 → ZMod 7) →+ ZMod 7 where
  toFun x := 5 * x 0 + 3 * x 1 + x 2
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

private lemma torusProjHom_surjective : Function.Surjective torusProjHom := by
  intro c
  refine ⟨![0, 0, c], ?_⟩
  simp [torusProjHom]

private lemma torusProjHom_ker_eq_classicalCode3 : torusProjHom.ker = classicalCode3 := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_classicalCode3_iff]
  rfl

/-- Explicit additive group isomorphism `QuotientTorus3 ≃+ ZMod 7`. -/
noncomputable def quotientTorus3AddEquiv : QuotientTorus3 ≃+ ZMod 7 :=
  (QuotientAddGroup.quotientAddEquivOfEq torusProjHom_ker_eq_classicalCode3.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective torusProjHom torusProjHom_surjective)

/-- Evaluation of `quotientTorus3AddEquiv` on `quotientTorus3Map x`. -/
@[simp]
theorem quotientTorus3AddEquiv_quotientTorus3Map (x : Fin 3 → ZMod 7) :
    quotientTorus3AddEquiv (quotientTorus3Map x) = 5 * x 0 + 3 * x 1 + x 2 := by
  rw [quotientTorus3Map_def]
  rfl

/-- Inverse evaluation of `quotientTorus3AddEquiv`. -/
theorem quotientTorus3AddEquiv_symm_apply (c : ZMod 7) :
    quotientTorus3AddEquiv.symm c = quotientTorus3Map ![0, 0, c] := by
  apply quotientTorus3AddEquiv.injective
  simp

/-- `QuotientTorus3` has cardinality `7`. -/
theorem card_quotientTorus3 : Fintype.card QuotientTorus3 = 7 := by
  rw [Fintype.card_congr quotientTorus3AddEquiv.toEquiv, ZMod.card]

private lemma heptacubeQuotient_injective :
    Function.Injective (fun s : heptacube ↦ quotientTorus3Map s.1) := by
  rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
  dsimp only at heq
  have hdiff_mem : s₁ - s₂ ∈ classicalCode3 :=
    (quotientTorus3Map_eq_iff s₁ s₂).mp heq
  rw [heptacube_def] at hs₁ hs₂
  have hw1 : InformationTheory.Coding.leeNorm s₁ ≤ 1 :=
    (PaperLib.InformationTheory.Coding.mem_leeSphereOne_iff_leeNorm_le_one
      (by decide : 2 ≤ 7) s₁).mp hs₁
  have hw2 : InformationTheory.Coding.leeNorm s₂ ≤ 1 :=
    (PaperLib.InformationTheory.Coding.mem_leeSphereOne_iff_leeNorm_le_one
      (by decide : 2 ≤ 7) s₂).mp hs₂
  have hw_le : modMannheimWeight3 (s₁ - s₂) ≤ 2 := by
    rw [modMannheimWeight3_def, sub_eq_add_neg]
    calc
      InformationTheory.Coding.leeNorm (s₁ + -s₂) ≤
          InformationTheory.Coding.leeNorm s₁ + InformationTheory.Coding.leeNorm (-s₂) :=
        InformationTheory.Coding.leeNorm_add_le s₁ (-s₂)
      _ = InformationTheory.Coding.leeNorm s₁ + InformationTheory.Coding.leeNorm s₂ := by
        rw [InformationTheory.Coding.leeNorm_neg]
      _ ≤ 1 + 1 := Nat.add_le_add hw1 hw2
      _ = 2 := rfl
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have hge := three_le_modMannheimWeight3_of_mem_classicalCode3 hdiff_mem (sub_ne_zero.mpr hne)
    omega
  ext i
  exact congrFun hs_eq i

/-- Bijection `heptacube ≃ QuotientTorus3` identifying the seven cubes of the heptacube
fundamental region with the elements of `QuotientTorus3`. -/
noncomputable def heptacubeQuotientEquiv : heptacube ≃ QuotientTorus3 :=
  Equiv.ofBijective (fun s : heptacube ↦ quotientTorus3Map s.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨heptacubeQuotient_injective, by
      rw [Fintype.card_coe, card_heptacube, card_quotientTorus3]⟩)

/-- Evaluation of `heptacubeQuotientEquiv`. -/
@[simp, grind =]
theorem heptacubeQuotientEquiv_apply (s : heptacube) :
    heptacubeQuotientEquiv s = quotientTorus3Map s.1 := by
  rw [heptacubeQuotientEquiv, Equiv.ofBijective_apply]

/-- `heptacubeQuotientEquiv` is surjective. -/
theorem heptacubeQuotientEquiv_surjective : Function.Surjective heptacubeQuotientEquiv :=
  heptacubeQuotientEquiv.surjective

/-- Right-inverse cancellation for `quotientTorus3Map` composed with
`heptacubeQuotientEquiv.symm`. -/
@[simp]
theorem quotientTorus3Map_heptacubeQuotientEquiv_symm (q : QuotientTorus3) :
    quotientTorus3Map (heptacubeQuotientEquiv.symm q).1 = q := by
  rw [← heptacubeQuotientEquiv_apply, Equiv.apply_symm_apply]

/-- Left-inverse cancellation for `heptacubeQuotientEquiv.symm` composed with
`quotientTorus3Map`. -/
@[simp]
theorem heptacubeQuotientEquiv_symm_quotientTorus3Map (s : heptacube) :
    heptacubeQuotientEquiv.symm (quotientTorus3Map s.1) = s := by
  rw [← heptacubeQuotientEquiv_apply, Equiv.symm_apply_apply]

/-- Elementary step translation in `QuotientTorus3` along coordinate axis `i : Fin 3`. -/
def torusStep3 (i : Fin 3) : QuotientTorus3 :=
  quotientTorus3Map (Pi.single i 1)

/-- Definitional expansion of `torusStep3`. -/
theorem torusStep3_def (i : Fin 3) :
    torusStep3 i = quotientTorus3Map (Pi.single i 1) := by
  rfl

private def concreteStep3 : Fin 3 → ZMod 7
  | 0 => 5
  | 1 => 3
  | 2 => 1

/-- Image of `torusStep3 i` under `quotientTorus3AddEquiv`. -/
@[simp]
theorem quotientTorus3AddEquiv_torusStep3 (i : Fin 3) :
    quotientTorus3AddEquiv (torusStep3 i) = (![5, 3, 1] : Fin 3 → ZMod 7) i := by
  rw [torusStep3_def, quotientTorus3AddEquiv_quotientTorus3Map]
  fin_cases i <;> decide

/-- Each elementary step `torusStep3 i` is nonzero in `QuotientTorus3`. -/
theorem torusStep3_ne_zero (i : Fin 3) : torusStep3 i ≠ 0 := by
  intro h
  have h1 := congrArg quotientTorus3AddEquiv h
  rw [quotientTorus3AddEquiv_torusStep3, map_zero] at h1
  have hne : ∀ k : Fin 3, (![5, 3, 1] : Fin 3 → ZMod 7) k ≠ 0 := by decide
  exact hne i h1

/-- The three elementary steps `torusStep3 0`, `torusStep3 1`, `torusStep3 2` are distinct. -/
theorem torusStep3_injective : Function.Injective torusStep3 := by
  intro i j hij
  have h1 := congrArg quotientTorus3AddEquiv hij
  simp only [quotientTorus3AddEquiv_torusStep3] at h1
  have hinj : ∀ a b : Fin 3,
      (![5, 3, 1] : Fin 3 → ZMod 7) a = (![5, 3, 1] : Fin 3 → ZMod 7) b → a = b := by decide
  exact hinj i j h1

/-- The sum of any two elementary steps `torusStep3 i + torusStep3 j` is nonzero. -/
theorem torusStep3_add_ne_zero (i j : Fin 3) : torusStep3 i + torusStep3 j ≠ 0 := by
  intro h
  have h1 := congrArg quotientTorus3AddEquiv h
  rw [map_add, quotientTorus3AddEquiv_torusStep3, quotientTorus3AddEquiv_torusStep3,
    map_zero] at h1
  have hne : ∀ a b : Fin 3,
      (![5, 3, 1] : Fin 3 → ZMod 7) a + (![5, 3, 1] : Fin 3 → ZMod 7) b ≠ 0 := by decide
  exact hne i j h1

/-- Relation `torusStep3 0 + torusStep3 1 = torusStep3 2` in `QuotientTorus3`. -/
theorem torusStep3_zero_add_one : torusStep3 0 + torusStep3 1 = torusStep3 2 := by
  apply quotientTorus3AddEquiv.injective
  rw [map_add, quotientTorus3AddEquiv_torusStep3, quotientTorus3AddEquiv_torusStep3,
    quotientTorus3AddEquiv_torusStep3]
  decide

/-- Because every `torusStep3 i` generates `QuotientTorus3 ≃+ ZMod 7`, any `torusStep3 i`-periodic
function on `QuotientTorus3` is constant. -/
theorem forall_eq_of_eq_sub_torusStep3 (i : Fin 3) (f : QuotientTorus3 → ZMod 2)
    (hf : ∀ x, f x = f (x - torusStep3 i)) (y : QuotientTorus3) :
    f y = f 0 := by
  have h7 : ∀ m : ℕ, ∀ u : ZMod 7,
      f (quotientTorus3AddEquiv.symm (u + (m : ℕ) • concreteStep3 i)) =
        f (quotientTorus3AddEquiv.symm u) := by
    intro m
    induction m with
    | zero => intro u; simp
    | succ m ihm =>
      intro u
      have h1 := hf (quotientTorus3AddEquiv.symm (u + ((m + 1 : ℕ) • concreteStep3 i)))
      have hc : (![5, 3, 1] : Fin 3 → ZMod 7) i = concreteStep3 i := by
        fin_cases i <;> decide
      have h2 : quotientTorus3AddEquiv.symm (u + ((m + 1 : ℕ) • concreteStep3 i)) -
          torusStep3 i =
          quotientTorus3AddEquiv.symm (u + (m : ℕ) • concreteStep3 i) := by
        apply quotientTorus3AddEquiv.injective
        simp only [map_sub, AddEquiv.apply_symm_apply, quotientTorus3AddEquiv_torusStep3,
          hc, add_nsmul, one_nsmul]
        ring
      rw [h1, h2, ihm u]
  have hex_m : ∃ m : ℕ, (m : ℕ) • concreteStep3 i = 1 := by
    fin_cases i
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨1, by decide⟩
  obtain ⟨m, hm⟩ := hex_m
  have hnat : ∀ n : ℕ, f (quotientTorus3AddEquiv.symm (n : ZMod 7)) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hrew : ((n + 1 : ℕ) : ZMod 7) = (n : ZMod 7) + (m : ℕ) • concreteStep3 i := by
        rw [hm]
        push_cast
        ring
      rw [hrew, h7 m (n : ZMod 7), ih]
  rw [← quotientTorus3AddEquiv.symm_apply_apply y,
    ← ZMod.natCast_zmod_val (quotientTorus3AddEquiv y)]
  exact hnat (quotientTorus3AddEquiv y).val

end QuotientTorus3

section QuotientToricCode3D

/-- The three-dimensional quotient toric CSS quantum code `[[21, 3, 3]]` on `QuotientTorus3`:
* qubits (`21`) are indexed by faces `(i, y) : Fin 3 × QuotientTorus3` (normal axis `i` at `y`);
* `X`-checks (`21`) are indexed by edges `(a, x) : Fin 3 × QuotientTorus3`, each cobounding its
  `4` incident faces `(i, x)` and `(i, x - torusStep3 b)` (`{a, i, b} = {0, 1, 2}`);
* `Z`-checks (`7`) are indexed by cubes `z : QuotientTorus3`, each bounding its `6` faces
  `(i, z)` and `(i, z + torusStep3 i)`. -/
def quotientToricCode3D :
    QuantumCoding.CSSCode (Fin 3 × QuotientTorus3) (Fin 3 × QuotientTorus3) QuotientTorus3 where
  hX := Matrix.of fun (a, x) (i, y) ↦
    ∑ b : Fin 3, if i ≠ a ∧ b ≠ a ∧ b ≠ i then
      (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 b then 1 else 0)
    else 0
  hZ := Matrix.of fun z (i, y) ↦
    (if y = z then (1 : ZMod 2) else 0) + (if y = z + torusStep3 i then 1 else 0)

/-- Definitional expansion of `quotientToricCode3D`. -/
theorem quotientToricCode3D_def :
    quotientToricCode3D =
      { hX := Matrix.of fun (a, x) (i, y) ↦
          ∑ b : Fin 3, if i ≠ a ∧ b ≠ a ∧ b ≠ i then
            (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 b then 1 else 0)
          else 0
        hZ := Matrix.of fun z (i, y) ↦
          (if y = z then (1 : ZMod 2) else 0) + (if y = z + torusStep3 i then 1 else 0) } := by
  rfl

/-- Entrywise evaluation of `quotientToricCode3D.hX`. -/
theorem quotientToricCode3D_hX_apply (a i : Fin 3) (x y : QuotientTorus3) :
    quotientToricCode3D.hX (a, x) (i, y) =
      ∑ b : Fin 3, if i ≠ a ∧ b ≠ a ∧ b ≠ i then
        (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 b then 1 else 0)
      else 0 := by
  rfl

/-- Entrywise evaluation of `quotientToricCode3D.hZ`. -/
theorem quotientToricCode3D_hZ_apply (z : QuotientTorus3) (i : Fin 3) (y : QuotientTorus3) :
    quotientToricCode3D.hZ z (i, y) =
      (if y = z then (1 : ZMod 2) else 0) + (if y = z + torusStep3 i then 1 else 0) := by
  rfl

/-- Matrix-vector multiplication formula for `quotientToricCode3D.hX`. -/
theorem quotientToricCode3D_hX_mulVec_apply (w : Fin 3 × QuotientTorus3 → ZMod 2)
    (a : Fin 3) (x : QuotientTorus3) :
    (quotientToricCode3D.hX *ᵥ w) (a, x) =
      ∑ i : Fin 3, ∑ b : Fin 3, if i ≠ a ∧ b ≠ a ∧ b ≠ i then
        w (i, x) + w (i, x - torusStep3 b) else 0 := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
    quotientToricCode3D_hX_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_mul, ite_mul, zero_mul, add_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hbi : i ≠ a ∧ b ≠ a ∧ b ≠ i
  · simp [hbi, Finset.sum_add_distrib]
  · simp [hbi]

/-- Matrix-vector multiplication formula for `quotientToricCode3D.hZ`. -/
theorem quotientToricCode3D_hZ_mulVec_apply (v : Fin 3 × QuotientTorus3 → ZMod 2)
    (z : QuotientTorus3) :
    (quotientToricCode3D.hZ *ᵥ v) z =
      ∑ i : Fin 3, (v (i, z) + v (i, z + torusStep3 i)) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
    quotientToricCode3D_hZ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [add_mul, Finset.sum_add_distrib]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma torus_term_commutes (x z u v : QuotientTorus3) :
    ((if x = z then (1 : ZMod 2) else 0) + (if x = z + u then 1 else 0) +
      ((if x - v = z then 1 else 0) + (if x - v = z + u then 1 else 0))) +
    ((if x = z then (1 : ZMod 2) else 0) + (if x = z + v then 1 else 0) +
      ((if x - u = z then 1 else 0) + (if x - u = z + v then 1 else 0))) = 0 := by
  have h1 : (x = z + u) ↔ (x - u = z) := sub_eq_iff_eq_add.symm
  have h2 : (x - v = z) ↔ (x = z + v) := sub_eq_iff_eq_add
  have h3 : (x - v = z + u) ↔ (x - u = z + v) := by
    constructor <;> intro h <;> rw [sub_eq_iff_eq_add] at h ⊢
    · calc
        x = z + u + v := h
        _ = z + v + u := by abel
    · calc
        x = z + v + u := h
        _ = z + u + v := by abel
  simp only [h1, h2, h3]
  set t1 : ZMod 2 := (if x = z then 1 else 0) + (if x - u = z then 1 else 0) +
    ((if x = z + v then 1 else 0) + (if x - u = z + v then 1 else 0))
  have hrearr :
      ((if x = z then (1 : ZMod 2) else 0) + (if x - u = z then 1 else 0) +
        ((if x = z + v then 1 else 0) + (if x - u = z + v then 1 else 0))) +
      ((if x = z then (1 : ZMod 2) else 0) + (if x = z + v then 1 else 0) +
        ((if x - u = z then 1 else 0) + (if x - u = z + v then 1 else 0))) =
      t1 + t1 := by
    dsimp [t1]
    abel
  rw [hrearr]
  exact zmod2_add_self t1

/-- `quotientToricCode3D` satisfies CSS commutativity (`hX * hZᵀ = 0`). -/
theorem commutes_quotientToricCode3D : quotientToricCode3D.Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  rintro ⟨a, x⟩ z
  simp only [dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
    quotientToricCode3D_hX_apply, quotientToricCode3D_hZ_apply, Fin.sum_univ_three]
  have haxis : ∀ i b : Fin 3,
      (∑ y : QuotientTorus3,
        ((if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 b then 1 else 0)) *
        ((if y = z then 1 else 0) + (if y = z + torusStep3 i then 1 else 0))) =
      ((if x = z then (1 : ZMod 2) else 0) + (if x = z + torusStep3 i then 1 else 0)) +
      ((if x - torusStep3 b = z then 1 else 0) +
        (if x - torusStep3 b = z + torusStep3 i then 1 else 0)) := by
    intro i b
    simp only [add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ y : QuotientTorus3,
        (if y = x then (1 : ZMod 2) else 0) *
          ((if y = z then 1 else 0) + (if y = z + torusStep3 i then 1 else 0))) =
        (if x = z then 1 else 0) + (if x = z + torusStep3 i then 1 else 0) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro hm; exact absurd (Finset.mem_univ x) hm
    have hs2 : (∑ y : QuotientTorus3,
        (if y = x - torusStep3 b then (1 : ZMod 2) else 0) *
          ((if y = z then 1 else 0) + (if y = z + torusStep3 i then 1 else 0))) =
        (if x - torusStep3 b = z then 1 else 0) +
          (if x - torusStep3 b = z + torusStep3 i then 1 else 0) := by
      rw [Finset.sum_eq_single (x - torusStep3 b)]
      · simp
      · intro y _ hy; simp [hy]
      · intro hm; exact absurd (Finset.mem_univ (x - torusStep3 b)) hm
    rw [hs1, hs2]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
  rcases ha with rfl | rfl | rfl <;>
    · simp only [ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_true,
        and_false, ↓reduceIte, add_zero, zero_add, zero_mul, Finset.sum_const_zero]
      rw [haxis, haxis]
      first
        | exact torus_term_commutes x z (torusStep3 1) (torusStep3 2)
        | exact torus_term_commutes x z (torusStep3 0) (torusStep3 2)
        | exact torus_term_commutes x z (torusStep3 0) (torusStep3 1)

/-- The physical blocklength of `quotientToricCode3D` is `21`. -/
theorem card_quotientToricCode3D_qubits : Fintype.card (Fin 3 × QuotientTorus3) = 21 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_quotientTorus3]

/-- Computable `ZMod 7` coordinate version of `quotientToricCode3D`. -/
private def concreteCode21 :
    QuantumCoding.CSSCode (Fin 3 × ZMod 7) (Fin 3 × ZMod 7) (ZMod 7) where
  hX := Matrix.of fun (a, x) (i, y) ↦
    ∑ b : Fin 3, if i ≠ a ∧ b ≠ a ∧ b ≠ i then
      (if y = x then (1 : ZMod 2) else 0) + (if y = x - concreteStep3 b then 1 else 0)
    else 0
  hZ := Matrix.of fun z (i, y) ↦
    (if y = z then (1 : ZMod 2) else 0) + (if y = z + concreteStep3 i then 1 else 0)

private lemma quotientToricCode3D_hX_submatrix :
    quotientToricCode3D.hX.submatrix
      (Equiv.prodCongr (Equiv.refl (Fin 3)) quotientTorus3AddEquiv.symm.toEquiv)
      (Equiv.prodCongr (Equiv.refl (Fin 3)) quotientTorus3AddEquiv.symm.toEquiv) =
    concreteCode21.hX := by
  ext ⟨a, x⟩ ⟨i, y⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    concreteCode21, Matrix.of_apply]
  rw [quotientToricCode3D_hX_apply]
  refine Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) ↦ ?_
  by_cases hbi : i ≠ a ∧ b ≠ a ∧ b ≠ i
  · simp only [eq_true hbi, ↓reduceIte]
    have h1 : (quotientTorus3AddEquiv.symm y = quotientTorus3AddEquiv.symm x) ↔ (y = x) :=
      quotientTorus3AddEquiv.symm.injective.eq_iff
    have hc : (![5, 3, 1] : Fin 3 → ZMod 7) b = concreteStep3 b := by
      fin_cases b <;> decide
    have h2 : (quotientTorus3AddEquiv.symm y =
        quotientTorus3AddEquiv.symm x - torusStep3 b) ↔ (y = x - concreteStep3 b) := by
      constructor <;> intro h
      · have := congrArg quotientTorus3AddEquiv h
        simpa [quotientTorus3AddEquiv_torusStep3, hc] using this
      · apply quotientTorus3AddEquiv.injective
        simpa [quotientTorus3AddEquiv_torusStep3, hc] using h
    simp [h1, h2]
  · simp only [eq_false hbi, ↓reduceIte]

private lemma quotientToricCode3D_hZ_submatrix :
    quotientToricCode3D.hZ.submatrix
      quotientTorus3AddEquiv.symm.toEquiv
      (Equiv.prodCongr (Equiv.refl (Fin 3)) quotientTorus3AddEquiv.symm.toEquiv) =
    concreteCode21.hZ := by
  ext z ⟨i, y⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    concreteCode21, Matrix.of_apply]
  rw [quotientToricCode3D_hZ_apply]
  have h1 : (quotientTorus3AddEquiv.symm y = quotientTorus3AddEquiv.symm z) ↔ (y = z) :=
    quotientTorus3AddEquiv.symm.injective.eq_iff
  have hc : (![5, 3, 1] : Fin 3 → ZMod 7) i = concreteStep3 i := by
    fin_cases i <;> decide
  have h2 : (quotientTorus3AddEquiv.symm y =
      quotientTorus3AddEquiv.symm z + torusStep3 i) ↔ (y = z + concreteStep3 i) := by
    constructor <;> intro h
    · have := congrArg quotientTorus3AddEquiv h
      simpa [quotientTorus3AddEquiv_torusStep3, hc] using this
    · apply quotientTorus3AddEquiv.injective
      simpa [quotientTorus3AddEquiv_torusStep3, hc] using h
  simp [h1, h2]

private lemma rank_hX_eq_concrete : quotientToricCode3D.hX.rank = concreteCode21.hX.rank := by
  rw [← quotientToricCode3D_hX_submatrix, Matrix.rank_submatrix]

private lemma rank_hZ_eq_concrete : quotientToricCode3D.hZ.rank = concreteCode21.hZ.rank := by
  rw [← quotientToricCode3D_hZ_submatrix, Matrix.rank_submatrix]

private lemma rank_concreteCode21_hZ : concreteCode21.hZ.rank = 6 := by
  have hle : concreteCode21.hZ.rank ≤ 6 := by
    let rows6 : Fin 6 → (Fin 3 × ZMod 7 → ZMod 2) :=
      fun r ↦ concreteCode21.hZ.row (r.1 : ZMod 7)
    have hspan : LinearMap.range concreteCode21.hZ.vecMulLinear ≤
        Submodule.span (ZMod 2) (Set.range rows6) := by
      rintro _ ⟨a, rfl⟩
      rw [Matrix.vecMulLinear_apply]
      have hvec : a ᵥ* concreteCode21.hZ = ∑ z : ZMod 7, a z • concreteCode21.hZ.row z := by
        ext p; simp [Matrix.vecMul, dotProduct]
      rw [hvec]
      refine sum_mem fun z _ ↦ Submodule.smul_mem _ _ ?_
      by_cases hz6 : z = 6
      · subst hz6
        have hrow6 : concreteCode21.hZ.row (6 : ZMod 7) = ∑ r : Fin 6, rows6 r := by
          ext ⟨i, y⟩
          revert i y
          decide
        rw [hrow6]
        exact sum_mem fun r _ ↦ Submodule.subset_span ⟨r, rfl⟩
      · have hzlt : z.val < 6 := by
          have h7 : z.val < 7 := ZMod.val_lt z
          have hne6 : z.val ≠ 6 := fun h ↦ hz6 (by rw [← ZMod.natCast_zmod_val z, h]; decide)
          omega
        have hcast : ((⟨z.val, hzlt⟩ : Fin 6).1 : ZMod 7) = z := ZMod.natCast_zmod_val z
        exact Submodule.subset_span ⟨⟨z.val, hzlt⟩, by simp [rows6, hcast]⟩
    calc
      concreteCode21.hZ.rank = concreteCode21.hZ.transpose.rank :=
        (Matrix.rank_transpose _).symm
      _ = Module.finrank (ZMod 2) (LinearMap.range concreteCode21.hZ.vecMulLinear) := by
        rw [Matrix.rank, Matrix.mulVecLin_transpose]
      _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range rows6)) :=
        Submodule.finrank_mono hspan
      _ ≤ Fintype.card (Fin 6) := finrank_range_le_card rows6
      _ = 6 := Fintype.card_fin 6
  have hge : 6 ≤ concreteCode21.hZ.rank := by
    let subZ : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
      concreteCode21.hZ.submatrix (fun r : Fin 6 ↦ (r.1 : ZMod 7))
        (fun c : Fin 6 ↦ (2, (c.1 : ZMod 7)))
    have htri : subZ.IsUpperTriangular := by
      decide
    have hdet : subZ.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      decide
    have hunit : IsUnit subZ :=
      (Matrix.isUnit_iff_isUnit_det subZ).mpr (by rw [hdet]; exact isUnit_one)
    have hsub_rk : subZ.rank = 6 := by
      rw [Matrix.rank_of_isUnit subZ hunit, Fintype.card_fin]
    have hle_rk : subZ.rank ≤ concreteCode21.hZ.rank := Matrix.rank_submatrix_le _ _ _
    omega
  exact le_antisymm hle hge

private lemma concreteCode21_hX_row_two (x : ZMod 7) :
    concreteCode21.hX.row (2, x) =
      (concreteCode21.hX.row (0, x + 1) + concreteCode21.hX.row (0, x + 2)) +
      (concreteCode21.hX.row (1, x + 1) + concreteCode21.hX.row (1, x + 2) +
        concreteCode21.hX.row (1, x + 3) + concreteCode21.hX.row (1, x + 4)) := by
  ext ⟨i, y⟩
  revert x i y
  decide

private lemma rank_concreteCode21_hX : concreteCode21.hX.rank = 12 := by
  let rows12 : Fin 12 → Fin 3 × ZMod 7 := fun k ↦
    if h : k.1 < 6 then (0, (k.1 : ZMod 7)) else (1, ((k.1 - 6 : ℕ) : ZMod 7))
  have hle : concreteCode21.hX.rank ≤ 12 := by
    let rowFam : Fin 12 → (Fin 3 × ZMod 7 → ZMod 2) :=
      fun k ↦ concreteCode21.hX.row (rows12 k)
    have hrow01 : ∀ (a : Fin 3), a = 0 ∨ a = 1 → ∀ (x : ZMod 7),
        concreteCode21.hX.row (a, x) ∈ Submodule.span (ZMod 2) (Set.range rowFam) := by
      intro a ha x
      let base : ℕ := if a = 0 then 0 else 6
      by_cases hx6 : x = 6
      · subst hx6
        have hrow6 : concreteCode21.hX.row (a, (6 : ZMod 7)) =
            ∑ k : Fin 6, concreteCode21.hX.row (a, (k.1 : ZMod 7)) := by
          rcases ha with rfl | rfl <;> (ext ⟨i, y⟩; revert i y; decide)
        rw [hrow6]
        refine sum_mem fun k _ ↦ Submodule.subset_span ?_
        refine ⟨⟨base + k.1, by dsimp [base]; split_ifs <;> omega⟩, ?_⟩
        rcases ha with rfl | rfl <;> simp [rowFam, rows12, base, show k.1 < 6 from k.2]
      · have hxlt : x.val < 6 := by
          have h7 : x.val < 7 := ZMod.val_lt x
          have hne6 : x.val ≠ 6 := fun h ↦ hx6 (by rw [← ZMod.natCast_zmod_val x, h]; decide)
          omega
        refine Submodule.subset_span ?_
        refine ⟨⟨base + x.val, by dsimp [base]; split_ifs <;> omega⟩, ?_⟩
        rcases ha with rfl | rfl
        · simp [rowFam, rows12, base, hxlt]
        · have hnotlt : ¬ (6 + x.val < 6) := by omega
          simp [rowFam, rows12, base, hnotlt]
    have hspan : LinearMap.range concreteCode21.hX.vecMulLinear ≤
        Submodule.span (ZMod 2) (Set.range rowFam) := by
      rintro _ ⟨c, rfl⟩
      rw [Matrix.vecMulLinear_apply]
      have hvec : c ᵥ* concreteCode21.hX =
          ∑ e : Fin 3 × ZMod 7, c e • concreteCode21.hX.row e := by
        ext p; simp [Matrix.vecMul, dotProduct]
      rw [hvec]
      refine sum_mem fun ⟨a, x⟩ _ ↦ Submodule.smul_mem _ _ ?_
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
      rcases ha with rfl | rfl | rfl
      · exact hrow01 0 (Or.inl rfl) x
      · exact hrow01 1 (Or.inr rfl) x
      · rw [concreteCode21_hX_row_two x]
        exact Submodule.add_mem _
          (Submodule.add_mem _ (hrow01 0 (Or.inl rfl) _) (hrow01 0 (Or.inl rfl) _))
          (Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.add_mem _ (hrow01 1 (Or.inr rfl) _) (hrow01 1 (Or.inr rfl) _))
              (hrow01 1 (Or.inr rfl) _))
            (hrow01 1 (Or.inr rfl) _))
    calc
      concreteCode21.hX.rank = concreteCode21.hX.transpose.rank :=
        (Matrix.rank_transpose _).symm
      _ = Module.finrank (ZMod 2) (LinearMap.range concreteCode21.hX.vecMulLinear) := by
        rw [Matrix.rank, Matrix.mulVecLin_transpose]
      _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range rowFam)) :=
        Submodule.finrank_mono hspan
      _ ≤ Fintype.card (Fin 12) := finrank_range_le_card rowFam
      _ = 12 := Fintype.card_fin 12
  have hge : 12 ≤ concreteCode21.hX.rank := by
    let cols12 : Fin 12 → Fin 3 × ZMod 7 := fun k ↦
      if h : k.1 < 6 then (1, (k.1 : ZMod 7)) else (0, ((k.1 - 6 : ℕ) : ZMod 7))
    let subX : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
      concreteCode21.hX.submatrix rows12 cols12
    have htri : subX.IsLowerTriangular := by
      intro r c hrc
      fin_cases r <;> (revert c hrc; decide)
    have hdet : subX.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular subX htri]
      decide
    have hunit : IsUnit subX :=
      (Matrix.isUnit_iff_isUnit_det subX).mpr (by rw [hdet]; exact isUnit_one)
    have hsub_rk : subX.rank = 12 := by
      rw [Matrix.rank_of_isUnit subX hunit, Fintype.card_fin]
    have hle_rk : subX.rank ≤ concreteCode21.hX.rank := Matrix.rank_submatrix_le _ _ _
    omega
  exact le_antisymm hle hge

/-- `quotientToricCode3D` encodes `logicalDim = 3` logical qubits. -/
theorem logicalDim_quotientToricCode3D : quotientToricCode3D.logicalDim = 3 := by
  rw [QuantumCoding.CSSCode.logicalDim_def, card_quotientToricCode3D_qubits,
    rank_hX_eq_concrete, rank_hZ_eq_concrete, rank_concreteCode21_hX, rank_concreteCode21_hZ]

/-- Equivalence indexing the `21` physical qubits of `quotientToricCode3D` by `Fin 21`. -/
noncomputable def qubitEquiv21 : Fin 21 ≃ Fin 3 × QuotientTorus3 :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 3)) quotientTorus3AddEquiv.symm.toEquiv)

/-- Definitional expansion of `qubitEquiv21`. -/
theorem qubitEquiv21_def :
    qubitEquiv21 =
      finProdFinEquiv.symm.trans
        (Equiv.prodCongr (Equiv.refl (Fin 3)) quotientTorus3AddEquiv.symm.toEquiv) := by
  rfl

/-- `quotientToricCode3D` reindexed onto `Fin 21` so that its stabilizer codespace lives in
`QuantumInformation.QubitSpace 21`. -/
noncomputable def quotientToricCode3DReindexed :
    QuantumCoding.CSSCode (Fin 21) (Fin 3 × QuotientTorus3) QuotientTorus3 where
  hX := quotientToricCode3D.hX.submatrix id qubitEquiv21
  hZ := quotientToricCode3D.hZ.submatrix id qubitEquiv21

/-- Definitional expansion of `quotientToricCode3DReindexed`. -/
theorem quotientToricCode3DReindexed_def :
    quotientToricCode3DReindexed =
      { hX := quotientToricCode3D.hX.submatrix id qubitEquiv21
        hZ := quotientToricCode3D.hZ.submatrix id qubitEquiv21 } := by
  rfl

/-- Entrywise evaluation of `quotientToricCode3DReindexed.hX`. -/
@[simp, grind =]
theorem quotientToricCode3DReindexed_hX_apply (e : Fin 3 × QuotientTorus3) (q : Fin 21) :
    quotientToricCode3DReindexed.hX e q = quotientToricCode3D.hX e (qubitEquiv21 q) := by
  rfl

/-- Entrywise evaluation of `quotientToricCode3DReindexed.hZ`. -/
@[simp, grind =]
theorem quotientToricCode3DReindexed_hZ_apply (z : QuotientTorus3) (q : Fin 21) :
    quotientToricCode3DReindexed.hZ z q = quotientToricCode3D.hZ z (qubitEquiv21 q) := by
  rfl

/-- The reindexed 21-qubit code `quotientToricCode3DReindexed` satisfies CSS commutativity. -/
theorem commutes_quotientToricCode3DReindexed : quotientToricCode3DReindexed.Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  intro cx cz
  have h := commutes_quotientToricCode3D.dotProduct_row_eq_zero cx cz
  have hsum : quotientToricCode3DReindexed.hX.row cx ⬝ᵥ quotientToricCode3DReindexed.hZ.row cz =
      quotientToricCode3D.hX.row cx ⬝ᵥ quotientToricCode3D.hZ.row cz := by
    simp only [dotProduct, Matrix.row_apply, quotientToricCode3DReindexed_hX_apply,
      quotientToricCode3DReindexed_hZ_apply]
    exact Equiv.sum_comp qubitEquiv21
      (fun q ↦ quotientToricCode3D.hX cx q * quotientToricCode3D.hZ cz q)
  rw [hsum, h]

/-- The reindexed 21-qubit code `quotientToricCode3DReindexed` encodes `logicalDim = 3` logical
qubits. -/
theorem logicalDim_quotientToricCode3DReindexed :
    quotientToricCode3DReindexed.logicalDim = 3 := by
  have hcard : Fintype.card (Fin 21) = Fintype.card (Fin 3 × QuotientTorus3) :=
    Fintype.card_congr qubitEquiv21
  have hrX : quotientToricCode3DReindexed.hX.rank = quotientToricCode3D.hX.rank := by
    rw [quotientToricCode3DReindexed_def]
    exact Matrix.rank_submatrix quotientToricCode3D.hX (Equiv.refl _) qubitEquiv21
  have hrZ : quotientToricCode3DReindexed.hZ.rank = quotientToricCode3D.hZ.rank := by
    rw [quotientToricCode3DReindexed_def]
    exact Matrix.rank_submatrix quotientToricCode3D.hZ (Equiv.refl _) qubitEquiv21
  rw [QuantumCoding.CSSCode.logicalDim_def, hcard, hrX, hrZ,
    ← QuantumCoding.CSSCode.logicalDim_def, logicalDim_quotientToricCode3D]

/-- The stabilizer codespace of the `[[21, 3, 3]]` three-dimensional quotient toric code in
`QuantumInformation.QubitSpace 21` is nontrivial (`≠ ⊥`). -/
theorem cssCodespace_quotientToricCode3D_ne_bot :
    quotientToricCode3DReindexed.cssCodespace ≠ ⊥ :=
  commutes_quotientToricCode3DReindexed.cssCodespace_ne_bot

end QuotientToricCode3D

end Papers.arxiv_2307_06241

end
