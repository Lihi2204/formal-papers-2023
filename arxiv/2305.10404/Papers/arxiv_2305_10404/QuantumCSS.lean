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

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.FieldTheory.Finite.Trace

/-!
# Quantum Codes, Pauli Error Detection, and the CSS Construction

Formalization of Section 5 quantum code preliminaries and the CSS construction (`\label{lemma css}`)
from Om Prakash, Shikha Patel, and Habibul Islam, *"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and
their application to quantum codes"* (`arXiv:2305.10404v1`), under standard Lean axioms.

## Main declarations

* Quantum preliminaries: `finrank_quditHilbert`, `pauliWeight`, `DetectsPauliError`,
  `quantumMinDist`, `HasQuantumParameters`, `SatisfiesQuantumSingletonBound`, `IsQuantumMDS`,
  `IsBetterQuantumCode` (all in `Papers.arxiv_2305_10404`).
* CSS construction: `basisKet`, `cssCosetState`, `cssCode`, `finrank_cssCode`,
  `detectsPauliError_cssCode_iff`, `cssMinDist`, `quantumMinDist_cssCode`,
  `min_hammingMinDist_le_cssMinDist`, `hasQuantumParameters_cssCode`, `css_code_existence`,
  `css_code_existence_self`.

## Source correspondence & formalization notes

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`: Section 5,
  lines 362–366 and lines 369–371 (`\label{lemma css}`).
* Note: When `C₁ = C₂⊥`, `(C₁ \ C₂⊥) ∪ (C₂ \ C₁⊥) = ∅` so
  `quantumMinDist` and `cssMinDist` equal `0` (`sInf ∅ = 0`); `css_code_existence` takes
  `n < finrank C₁ + finrank C₂` for `min d₁ d₂ ≤ cssMinDist C₁ C₂`, whereas
  `hasQuantumParameters_cssCode` holds without it.
-/

@[expose] public section

open Matrix TauCeti

namespace Papers.arxiv_2305_10404

/-! ### 1. Ambient qudit Hilbert space, Pauli weight, error detection, and code parameters -/

/-- The `n`-qudit complex Hilbert space over `F / ZMod p` has dimension `(Fintype.card F) ^ n`. -/
theorem finrank_quditHilbert {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (α : Module.Basis I (ZMod p) F) (n : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)) = Fintype.card F ^ n := by
  classical
  have _ : Finite I := Finite.of_injective α α.injective; let _ := Fintype.ofFinite I
  have hcard : p ^ Fintype.card I = Fintype.card F := by
    rw [← ZMod.card p, ← Fintype.card_fun]; exact Fintype.card_congr α.equivFun.symm.toEquiv
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fun, ZMod.card p, Fintype.card_fin,
    hcard]

/-- Symplectic Pauli weight of `(a, b)` in `ι → F`. -/
def pauliWeight {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] (a b : ι → F) : ℕ :=
  Finset.card (Finset.univ.filter fun j : ι ↦ a j ≠ 0 ∨ b j ≠ 0)

/-- Definitional expansion of `pauliWeight`. -/
theorem pauliWeight_def {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] (a b : ι → F) :
    pauliWeight a b = Finset.card (Finset.univ.filter fun j : ι ↦ a j ≠ 0 ∨ b j ≠ 0) := rfl

section PauliWeightAPI
variable {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]

@[simp, grind =] theorem pauliWeight_zero_right (a : ι → F) :
    pauliWeight a 0 = hammingNorm a := by simp [pauliWeight, hammingNorm]

@[simp, grind =] theorem pauliWeight_zero_left (b : ι → F) :
    pauliWeight 0 b = hammingNorm b := by simp [pauliWeight, hammingNorm]

/-- The zero Pauli pair `(0, 0)` has Pauli weight `0`. -/
theorem pauliWeight_zero_zero : pauliWeight (0 : ι → F) 0 = 0 := by simp

@[simp] theorem pauliWeight_eq_zero_iff (a b : ι → F) : pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  simp only [pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_or, not_ne_iff, funext_iff, Pi.zero_apply, forall_and]

/-- The Hamming weight of `a` is at most `pauliWeight a b`. -/
theorem hammingNorm_le_pauliWeight_left (a b : ι → F) : hammingNorm a ≤ pauliWeight a b :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inl hi

/-- The Hamming weight of `b` is at most `pauliWeight a b`. -/
theorem hammingNorm_le_pauliWeight_right (a b : ι → F) : hammingNorm b ≤ pauliWeight a b :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inr hi

/-- The Pauli weight on `Fin n` is at most `n`. -/
theorem pauliWeight_le {n : ℕ} (a b : Fin n → F) : pauliWeight a b ≤ n := by
  simpa [pauliWeight_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun j ↦ a j ≠ 0 ∨ b j ≠ 0

end PauliWeightAPI

section QuantumDetection
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {n : ℕ}

/-- Knill–Laflamme detection criterion for `Matrix.quditPauli α β a b` on a quantum code `Q`. -/
def DetectsPauliError (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (a b : Fin n → F) : Prop :=
  ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
    inner ℂ u (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) v) = c * inner ℂ u v

/-- Definitional expansion of `DetectsPauliError`. -/
theorem detectsPauliError_def (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (a b : Fin n → F) :
    DetectsPauliError α β Q a b ↔ ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
      inner ℂ u (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) v) = c * inner ℂ u v := Iff.rfl

@[simp] theorem detectsPauliError_zero_zero (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) :
    DetectsPauliError α β Q 0 0 := ⟨1, fun _ _ _ _ ↦ by simp⟩

/-- Checking `DetectsPauliError` on `Submodule.span ℂ s` reduces to pairs of generators in `s`. -/
theorem detectsPauliError_span_iff (α β : Module.Basis I (ZMod p) F)
    (s : Set (EuclideanSpace ℂ (Fin n → I → ZMod p))) (a b : Fin n → F) :
    DetectsPauliError α β (Submodule.span ℂ s) a b ↔ ∃ c : ℂ, ∀ u ∈ s, ∀ v ∈ s,
      inner ℂ u (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) v) = c * inner ℂ u v := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun u hu v hv ↦ hc u (Submodule.subset_span hu) v
      (Submodule.subset_span hv)⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun u hu v hv ↦ ?_⟩⟩
  let E := Matrix.toEuclideanLin (Matrix.quditPauli α β a b)
  have hright : ∀ u₀ ∈ s, ∀ w ∈ Submodule.span ℂ s, inner ℂ u₀ (E w) = c * inner ℂ u₀ w :=
    fun u₀ hu₀ _ hw ↦ Submodule.span_induction (fun w hw ↦ hc u₀ hu₀ w hw) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, inner_add_right, inner_add_right, hx, hy, mul_add])
      (fun _ _ _ hx ↦ by rw [map_smul, inner_smul_right, inner_smul_right, hx]; ring) hw
  exact Submodule.span_induction (fun u hu ↦ hright u hu v hv) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, inner_add_left, hx, hy, mul_add])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, inner_smul_left, hx]; ring) hu

/-- Quantum minimum distance of `Q` (`0` if every nonzero Pauli error is detected). -/
noncomputable def quantumMinDist [DecidableEq F] (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) : ℕ :=
  sInf {w : ℕ | ∃ a b : Fin n → F,
    (a ≠ 0 ∨ b ≠ 0) ∧ pauliWeight a b = w ∧ ¬ DetectsPauliError α β Q a b}

/-- Definitional expansion of `quantumMinDist`. -/
theorem quantumMinDist_def [DecidableEq F] (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) :
    quantumMinDist α β Q = sInf {w : ℕ | ∃ a b : Fin n → F,
      (a ≠ 0 ∨ b ≠ 0) ∧ pauliWeight a b = w ∧ ¬ DetectsPauliError α β Q a b} := rfl

/-- Every Pauli error `(a, b)` of weight strictly below `quantumMinDist α β Q` is detected. -/
theorem detectsPauliError_of_pauliWeight_lt [DecidableEq F] {α β : Module.Basis I (ZMod p) F}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {a b : Fin n → F}
    (hw : pauliWeight a b < quantumMinDist α β Q) : DetectsPauliError α β Q a b := by
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩; exact detectsPauliError_zero_zero α β Q
  · by_contra hnd; exact not_le_of_gt hw (Nat.sInf_le ⟨a, b, not_and_or.mp h0, rfl, hnd⟩)

/-- The quantum minimum distance is at most the code length `n`. -/
theorem quantumMinDist_le [DecidableEq F] (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) : quantumMinDist α β Q ≤ n := by
  rw [quantumMinDist_def]
  by_cases hne : {w : ℕ | ∃ a b : Fin n → F,
      (a ≠ 0 ∨ b ≠ 0) ∧ pauliWeight a b = w ∧ ¬ DetectsPauliError α β Q a b}.Nonempty
  · obtain ⟨a, b, _, hw, _⟩ := Nat.sInf_mem hne; exact hw ▸ pauliWeight_le a b
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]; exact Nat.zero_le n

end QuantumDetection

/-- Subspace `Q` has quantum parameters `[[n, k, d]]_q` (`q = Fintype.card F`). -/
def HasQuantumParameters {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F] {n : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)))
    (α β : Module.Basis I (ZMod p) F) (k d : ℕ) : Prop :=
  Module.finrank ℂ Q = Fintype.card F ^ k ∧ quantumMinDist α β Q = d

/-- Definitional unfolding of `HasQuantumParameters`. -/
theorem hasQuantumParameters_def {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F] {n : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)))
    (α β : Module.Basis I (ZMod p) F) (k d : ℕ) :
    HasQuantumParameters Q α β k d ↔
      Module.finrank ℂ Q = Fintype.card F ^ k ∧ quantumMinDist α β Q = d := Iff.rfl

/-- Quantum Singleton bound `k + 2 * d ≤ n + 2`. -/
def SatisfiesQuantumSingletonBound (n k d : ℕ) : Prop := k + 2 * d ≤ n + 2

/-- Definitional unfolding of `SatisfiesQuantumSingletonBound`. -/
theorem satisfiesQuantumSingletonBound_def (n k d : ℕ) :
    SatisfiesQuantumSingletonBound n k d ↔ k + 2 * d ≤ n + 2 := Iff.rfl

/-- Quantum MDS condition `k + 2 * d = n + 2`. -/
def IsQuantumMDS (n k d : ℕ) : Prop := k + 2 * d = n + 2

/-- Definitional unfolding of `IsQuantumMDS`. -/
theorem isQuantumMDS_def (n k d : ℕ) : IsQuantumMDS n k d ↔ k + 2 * d = n + 2 := Iff.rfl

/-- Every quantum MDS triple satisfies the quantum Singleton bound. -/
theorem IsQuantumMDS.satisfiesQuantumSingletonBound {n k d : ℕ} (h : IsQuantumMDS n k d) :
    SatisfiesQuantumSingletonBound n k d := h.le

/-- `[[n, k, d]]` is better than `[[n', k', d']]` when `0 < n`, `0 < n'`, and either `d > d'` at
equal rate or higher rate at equal distance. -/
def IsBetterQuantumCode (n k d n' k' d' : ℕ) : Prop :=
  0 < n ∧ 0 < n' ∧ ((k * n' = k' * n ∧ d' < d) ∨ (d = d' ∧ k' * n < k * n'))

/-- Definitional unfolding of `IsBetterQuantumCode`. -/
theorem isBetterQuantumCode_def (n k d n' k' d' : ℕ) :
    IsBetterQuantumCode n k d n' k' d' ↔
      0 < n ∧ 0 < n' ∧ ((k * n' = k' * n ∧ d' < d) ∨ (d = d' ∧ k' * n < k * n')) := Iff.rfl

/-- Rational-rate characterization of `IsBetterQuantumCode` for positive lengths `n, n'`. -/
theorem isBetterQuantumCode_iff_div {n k d n' k' d' : ℕ} (hn : 0 < n) (hn' : 0 < n') :
    IsBetterQuantumCode n k d n' k' d' ↔
      ((k : ℚ) / n = (k' : ℚ) / n' ∧ d' < d) ∨ (d = d' ∧ (k' : ℚ) / n' < (k : ℚ) / n) := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn; have hn'Q : (0 : ℚ) < n' := Nat.cast_pos.mpr hn'
  simp only [IsBetterQuantumCode, hn, hn', true_and, div_eq_div_iff hnQ.ne' hn'Q.ne',
    div_lt_div_iff₀ hn'Q hnQ]; norm_cast

/-- A length-`0` tuple is never better than any quantum code. -/
theorem not_isBetterQuantumCode_of_eq_zero_left {n k d n' k' d' : ℕ} (hn : n = 0) :
    ¬ IsBetterQuantumCode n k d n' k' d' := by subst hn; exact fun h ↦ Nat.lt_irrefl 0 h.1

/-- No code is better than a length-`0` tuple. -/
theorem not_isBetterQuantumCode_of_eq_zero_right {n k d n' k' d' : ℕ} (hn' : n' = 0) :
    ¬ IsBetterQuantumCode n k d n' k' d' := by subst hn'; exact fun h ↦ Nat.lt_irrefl 0 h.2.1

/-- `IsBetterQuantumCode` is irreflexive. -/
theorem isBetterQuantumCode_irrefl (n k d : ℕ) : ¬ IsBetterQuantumCode n k d n k d := by
  rintro ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact Nat.lt_irrefl _ h

/-- `IsBetterQuantumCode` is asymmetric. -/
theorem isBetterQuantumCode_asymm {n k d n' k' d' : ℕ}
    (h : IsBetterQuantumCode n k d n' k' d') : ¬ IsBetterQuantumCode n' k' d' n k d := by
  rintro ⟨_, _, h2⟩; rcases h with ⟨_, _, ⟨_, hd1⟩ | ⟨rfl, hr1⟩⟩ <;>
    rcases h2 with ⟨_, hd2⟩ | ⟨heq, hr2⟩ <;> omega

/-! ### 2. Computational basis kets, qudit Pauli action, and CSS coset states -/

section BasisKetDefs
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F] {n : ℕ}

/-- Computational basis ket `|x⟩` in `EuclideanSpace ℂ (Fin n → I → ZMod p)`. -/
noncomputable def basisKet (α : Module.Basis I (ZMod p) F) (x : Fin n → F) :
    EuclideanSpace ℂ (Fin n → I → ZMod p) :=
  WithLp.toLp 2 fun σ ↦
    @ite ℂ (σ = fun j ↦ (α.repr (x j) : I → ZMod p)) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `basisKet`. -/
theorem basisKet_def (α : Module.Basis I (ZMod p) F) (x : Fin n → F) :
    basisKet α x = WithLp.toLp 2 fun σ ↦
      @ite ℂ (σ = fun j ↦ (α.repr (x j) : I → ZMod p)) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem basisKet_apply (α : Module.Basis I (ZMod p) F) (x : Fin n → F)
    (σ : Fin n → I → ZMod p) [Decidable (σ = fun j ↦ (α.repr (x j) : I → ZMod p))] :
    basisKet α x σ = if σ = (fun j ↦ (α.repr (x j) : I → ZMod p)) then 1 else 0 := by
  rw [basisKet_def, PiLp.toLp_apply]; congr

private lemma repr_pi_injective (α : Module.Basis I (ZMod p) F) :
    Function.Injective (fun x : Fin n → F ↦ fun j ↦ (α.repr (x j) : I → ZMod p)) :=
  fun _ _ h ↦ funext fun j ↦ α.repr.injective (DFunLike.coe_injective (congrFun h j))

private lemma card_toFinset_eq_natCard {α : Type*} (s : Set α) (hs : s.Finite) :
    hs.toFinset.card = Nat.card s := by
  rw [← Set.ncard_eq_toFinset_card s hs, Nat.card_coe_set_eq]

/-- CSS coset state `|x + C₂⊥⟩ = ∑_{y ∈ C₂⊥} |x + y⟩`. -/
noncomputable def cssCosetState [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) (x : Fin n → F) : EuclideanSpace ℂ (Fin n → I → ZMod p) :=
  ∑ y ∈ (Set.toFinite (C₂.euclideanDual : Set (Fin n → F))).toFinset, basisKet α (x + y)

/-- Definitional expansion of `cssCosetState`. -/
theorem cssCosetState_def [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) (x : Fin n → F) : cssCosetState α C₂ x =
      ∑ y ∈ (Set.toFinite (C₂.euclideanDual : Set (Fin n → F))).toFinset,
        basisKet α (x + y) := rfl

/-- Filtered-finset form of `cssCosetState`. -/
theorem cssCosetState_eq_sum [Fintype F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) [DecidablePred (· ∈ C₂.euclideanDual)] (x : Fin n → F) :
    cssCosetState α C₂ x =
      ∑ y ∈ (Finset.univ (α := Fin n → F)).filter (· ∈ C₂.euclideanDual), basisKet α (x + y) := by
  rw [cssCosetState_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext y; simp

/-- Coset states depend only on the coset of `x` modulo `C₂.euclideanDual`. -/
theorem cssCosetState_eq_of_sub_mem [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) {x x' : Fin n → F} (h : x - x' ∈ C₂.euclideanDual) :
    cssCosetState α C₂ x = cssCosetState α C₂ x' := by
  rw [cssCosetState_def, cssCosetState_def]
  refine Finset.sum_equiv (Equiv.addRight (x - x')) (fun y ↦ ?_) fun y _ ↦ ?_
  · simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Equiv.coe_addRight]
    exact ⟨fun hy ↦ C₂.euclideanDual.add_mem hy h,
      fun hy ↦ by simpa using C₂.euclideanDual.sub_mem hy h⟩
  · congr 1; simp only [Equiv.coe_addRight]; abel

end BasisKetDefs

private lemma sum_ite_eq_add_mem_dual {F : Type*} [Field F] [Finite F] [DecidableEq F] {n : ℕ}
    (C₂ : LinearCode F (Fin n)) {u w : Fin n → F} (huw : w - u ∈ C₂.euclideanDual)
    {y : Fin n → F} (hy : y ∈ C₂.euclideanDual) :
    ∑ y' ∈ (Set.toFinite (C₂.euclideanDual : Set (Fin n → F))).toFinset,
      (if u + y' = w + y then (1 : ℂ) else 0) = 1 := by
  have hy0 : y + (w - u) ∈ C₂.euclideanDual := C₂.euclideanDual.add_mem hy huw
  rw [Finset.sum_eq_single (y + (w - u))]
  · simp [show u + (y + (w - u)) = w + y by abel]
  · intro y' _ hne; split_ifs with heq
    · exact absurd (by calc y' = (u + y') - u := (add_sub_cancel_left u y').symm
        _ = (w + y) - u := by rw [heq]
        _ = y + (w - u) := by abel) hne
    · rfl
  · intro hnot; exact (hnot ((Set.Finite.mem_toFinset _).mpr hy0)).elim

private lemma sum_ite_eq_add_not_mem_dual {F : Type*} [Field F] [Finite F] [DecidableEq F] {n : ℕ}
    (C₂ : LinearCode F (Fin n)) {u w : Fin n → F} (huw : w - u ∉ C₂.euclideanDual)
    {y : Fin n → F} (hy : y ∈ C₂.euclideanDual) :
    ∑ y' ∈ (Set.toFinite (C₂.euclideanDual : Set (Fin n → F))).toFinset,
      (if u + y' = w + y then (1 : ℂ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun y' hy' ↦ ?_; split_ifs with heq
  · have hsub : w - u = y' - y := by
      calc w - u = (w + y) - (u + y) := by abel
        _ = (u + y') - (u + y) := by rw [← heq]
        _ = y' - y := by abel
    exact absurd (hsub ▸ C₂.euclideanDual.sub_mem ((Set.Finite.mem_toFinset _).mp hy') hy) huw
  · rfl

section BasisKetInner
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {n : ℕ}

/-- Orthonormality of computational basis kets: `⟪|x⟩, |y⟩⟫ = δ_{x, y}`. -/
theorem inner_basisKet_eq_ite (α : Module.Basis I (ZMod p) F) (x y : Fin n → F)
    [Decidable (x = y)] : inner ℂ (basisKet α x) (basisKet α y) = if x = y then 1 else 0 := by
  classical
  rw [basisKet_def, basisKet_def, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Finset.sum_eq_single (fun j ↦ (α.repr (x j) : I → ZMod p))]
  · by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, show (fun j ↦ (α.repr (x j) : I → ZMod p)) ≠ fun j ↦ (α.repr (y j) : I → ZMod p)
        from fun h ↦ hxy (repr_pi_injective α h)]
  · intro σ _ hσ; simp [hσ]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Computational basis kets have unit norm squared: `⟪|x⟩, |x⟩⟫ = 1`. -/
theorem inner_basisKet_self (α : Module.Basis I (ZMod p) F) (x : Fin n → F) :
    inner ℂ (basisKet α x) (basisKet α x) = 1 := by classical rw [inner_basisKet_eq_ite]; simp

/-- Distinct vectors yield orthogonal computational basis kets. -/
theorem inner_basisKet_of_ne (α : Module.Basis I (ZMod p) F) {x y : Fin n → F} (h : x ≠ y) :
    inner ℂ (basisKet α x) (basisKet α y) = 0 := by classical rw [inner_basisKet_eq_ite]; simp [h]

/-- Action of `quditPauli α β a b` on a basis ket: `E_{a, b} |x⟩ = ω_p^{⟨b, x⟩} |x + a⟩`. -/
theorem toEuclideanLin_quditPauli_basisKet [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b x : Fin n → F) : Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (basisKet α x) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) • basisKet α (x + a) := by
  classical
  ext σ; rw [Matrix.toLpLin_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun j ↦ (α.repr (x j) : I → ZMod p))]
  · rw [basisKet_apply, basisKet_apply]
    let y : Fin n → F := fun j ↦ α.repr.symm (Finsupp.equivFunOnFinite.symm (σ j))
    have hσ : σ = fun j ↦ (α.repr (y j) : I → ZMod p) := funext fun j ↦ by
      change σ j = ⇑(α.repr (α.repr.symm (Finsupp.equivFunOnFinite.symm (σ j))))
      rw [α.repr.apply_symm_apply]; rfl
    simp only [↓reduceIte, mul_one]; rw [hσ, Matrix.quditPauli_repr_apply hαβ a b y x]
    have hy_iff : y = x + a ↔
        (fun j ↦ (α.repr (y j) : I → ZMod p)) = (fun j ↦ (α.repr ((x + a) j) : I → ZMod p)) :=
      (repr_pi_injective α).eq_iff.symm
    split_ifs with h1 h2 h2 <;> [simp; exact absurd (hy_iff.mp h1) h2;
      exact absurd (hy_iff.mpr h2) h1; simp]
  · intro τ _ hτ; have h0 : basisKet α x τ = 0 := by rw [basisKet_apply]; simp [hτ]
    change Matrix.quditPauli α β a b σ τ * basisKet α x τ = 0; rw [h0, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Inner product of two CSS coset states: `|C₂⊥|` if `x - x' ∈ C₂⊥` and `0` otherwise. -/
theorem inner_cssCosetState [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) [DecidablePred (· ∈ C₂.euclideanDual)] (x' x : Fin n → F) :
    inner ℂ (cssCosetState α C₂ x') (cssCosetState α C₂ x) =
      if x - x' ∈ C₂.euclideanDual then (Nat.card C₂.euclideanDual : ℂ) else 0 := by
  classical
  rw [cssCosetState_def, cssCosetState_def, inner_sum]; simp_rw [sum_inner, inner_basisKet_eq_ite]
  split_ifs with hmem
  · rw [Finset.sum_congr rfl fun y hy ↦ sum_ite_eq_add_mem_dual C₂ hmem
      ((Set.Finite.mem_toFinset _).mp hy), Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; exact card_toFinset_eq_natCard (C₂.euclideanDual : Set (Fin n → F)) (Set.toFinite _)
  · exact Finset.sum_eq_zero fun y hy ↦
      sum_ite_eq_add_not_mem_dual C₂ hmem ((Set.Finite.mem_toFinset _).mp hy)

/-- Self inner product of a CSS coset state: `⟪|x + C₂⊥⟩, |x + C₂⊥⟩⟫ = |C₂⊥|`. -/
theorem inner_cssCosetState_self [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) (x : Fin n → F) :
    inner ℂ (cssCosetState α C₂ x) (cssCosetState α C₂ x) = (Nat.card C₂.euclideanDual : ℂ) := by
  classical rw [inner_cssCosetState α C₂]; simp

end BasisKetInner

section CosetStateAndDimension
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F] {n : ℕ}

/-- Every CSS coset state is nonzero. -/
theorem cssCosetState_ne_zero [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) (x : Fin n → F) : cssCosetState α C₂ x ≠ 0 := by
  classical
  have _ : Finite I := Finite.of_injective α α.injective; let _ := Fintype.ofFinite I
  intro h0; have hinner : inner ℂ (cssCosetState α C₂ x) (cssCosetState α C₂ x) = 0 := by
    rw [h0, inner_zero_left]
  rw [inner_cssCosetState_self] at hinner
  exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := C₂.euclideanDual)).ne' hinner

/-- Two CSS coset states coincide iff their representatives differ by an element of `C₂⊥`. -/
theorem cssCosetState_eq_iff [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₂ : LinearCode F (Fin n)) (x x' : Fin n → F) :
    cssCosetState α C₂ x = cssCosetState α C₂ x' ↔ x - x' ∈ C₂.euclideanDual := by
  classical
  have _ : Finite I := Finite.of_injective α α.injective; let _ := Fintype.ofFinite I
  refine ⟨fun heq ↦ ?_, cssCosetState_eq_of_sub_mem α C₂⟩; by_contra hnot
  have hinner := inner_cssCosetState α C₂ x' x
  rw [heq, inner_cssCosetState_self] at hinner; simp only [hnot, ↓reduceIte] at hinner
  exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := C₂.euclideanDual)).ne' hinner

/-! ### 3. The CSS code subspace, exact dimension, and symplectic character sums -/

/-- The CSS code subspace spanned by coset states `cssCosetState α C₂ x` for `x ∈ C₁`. -/
noncomputable def cssCode [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F (Fin n)) : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)) :=
  Submodule.span ℂ ((cssCosetState α C₂) '' (C₁ : Set (Fin n → F)))

/-- Definitional expansion of `cssCode`. -/
theorem cssCode_def [Finite F] (α : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F (Fin n)) :
    cssCode α C₁ C₂ = Submodule.span ℂ ((cssCosetState α C₂) '' (C₁ : Set (Fin n → F))) := rfl

/-- Every coset state `cssCosetState α C₂ x` with `x ∈ C₁` belongs to `cssCode α C₁ C₂`. -/
theorem cssCosetState_mem_cssCode [Finite F] (α : Module.Basis I (ZMod p) F)
    {C₁ : LinearCode F (Fin n)} (C₂ : LinearCode F (Fin n)) {x : Fin n → F} (hx : x ∈ C₁) :
    cssCosetState α C₂ x ∈ cssCode α C₁ C₂ := Submodule.subset_span (Set.mem_image_of_mem _ hx)

private lemma linearIndependent_of_pairwise_inner_eq_zero {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : ι → E} (hne : ∀ i, ψ i ≠ 0)
    (horth : ∀ i j, i ≠ j → inner ℂ (ψ i) (ψ j) = 0) : LinearIndependent ℂ ψ := by
  classical
  let _ := Fintype.ofFinite ι; rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 : inner ℂ (ψ i) (∑ j, c j • ψ j) = 0 := by rw [hc, inner_zero_right]
  rw [inner_sum] at h0; simp only [inner_smul_right] at h0; rw [Finset.sum_eq_single i] at h0
  · exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr (hne i))
  · intro j _ hji; rw [horth i j hji.symm, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

private noncomputable def cssQuotientBasisKet [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F (Fin n)) :
    (C₁ ⧸ C₂.euclideanDual.comap C₁.subtype) → EuclideanSpace ℂ (Fin n → I → ZMod p) :=
  Quotient.lift (fun x : C₁ ↦ cssCosetState α C₂ x.1) fun _ _ hxy ↦ cssCosetState_eq_of_sub_mem
    α C₂ (Submodule.mem_comap.mp ((Submodule.quotientRel_def _).mp hxy))

private lemma cssQuotientBasisKet_mk [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F (Fin n)) (x : C₁) :
    cssQuotientBasisKet α C₁ C₂ (Submodule.Quotient.mk x) = cssCosetState α C₂ x.1 := rfl

/-- Exact complex dimension of `cssCode α C₁ C₂` when `C₂.euclideanDual ≤ C₁`. -/
theorem finrank_cssCode [Fintype F] (α : Module.Basis I (ZMod p) F)
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁) :
    Module.finrank ℂ (cssCode α C₁ C₂) =
      Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n) := by
  classical
  have _ : Finite I := Finite.of_injective α α.injective; let _ := Fintype.ofFinite I
  have hli : LinearIndependent ℂ (cssQuotientBasisKet α C₁ C₂) :=
    linearIndependent_of_pairwise_inner_eq_zero
      (fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ cssCosetState_ne_zero α C₂ x.1)
      fun q₁ q₂ ↦ Submodule.Quotient.induction_on _ q₁ fun x₁ ↦
        Submodule.Quotient.induction_on _ q₂ fun x₂ hq ↦ by
          rw [cssQuotientBasisKet_mk, cssQuotientBasisKet_mk, inner_cssCosetState α C₂]
          split_ifs with hsub
          · exact (hq ((Submodule.Quotient.eq _).mpr (Submodule.mem_comap.mpr hsub)).symm).elim
          · rfl
  have hspan : Submodule.span ℂ (Set.range (cssQuotientBasisKet α C₁ C₂)) = cssCode α C₁ C₂ :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨q, hq⟩ ↦ hq ▸ Submodule.Quotient.induction_on _ q
        fun x ↦ cssCosetState_mem_cssCode α C₂ x.2)
      (cssCode_def α C₁ C₂ ▸ Submodule.span_le.mpr fun _ ⟨x, hx, h⟩ ↦ h ▸ Submodule.subset_span
        ⟨Submodule.Quotient.mk (p := C₂.euclideanDual.comap C₁.subtype) ⟨x, hx⟩, rfl⟩)
  have hcardQ : Fintype.card (C₁ ⧸ C₂.euclideanDual.comap C₁.subtype) =
      Fintype.card F ^ Module.finrank F (C₁ ⧸ C₂.euclideanDual.comap C₁.subtype) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card]
  have hfinD : Module.finrank F (C₂.euclideanDual.comap C₁.subtype) =
      Module.finrank F C₂.euclideanDual :=
    ((C₂.euclideanDual.comap C₁.subtype).equivMapOfInjective C₁.subtype
      (Submodule.subtype_injective C₁)).finrank_eq.trans
      (congrArg (fun S : LinearCode F (Fin n) ↦ Module.finrank F S)
        (by rw [Submodule.map_comap_subtype, inf_of_le_right hCSS]))
  have hquot := Submodule.finrank_quotient_add_finrank (C₂.euclideanDual.comap C₁.subtype)
  have hdual := Submodule.finrank_add_finrank_euclideanDual C₂; rw [Fintype.card_fin] at hdual
  have hleC1 : Module.finrank F C₁ ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₁
  rw [← hspan, finrank_span_eq_card hli, hcardQ, show
    Module.finrank F (C₁ ⧸ C₂.euclideanDual.comap C₁.subtype) =
      Module.finrank F C₁ + Module.finrank F C₂ - n by omega]

end CosetStateAndDimension

section SymplecticAndCSSDist
variable {F : Type*} [Field F] {n : ℕ}

/-- Under `C₂.euclideanDual ≤ C₁`, `n ≤ Module.finrank F C₁ + Module.finrank F C₂`. -/
theorem card_le_finrank_add_finrank_of_euclideanDual_le {C₁ C₂ : LinearCode F (Fin n)}
    (hCSS : C₂.euclideanDual ≤ C₁) : n ≤ Module.finrank F C₁ + Module.finrank F C₂ := by
  have h1 := Submodule.finrank_mono hCSS
  have h2 := Submodule.finrank_add_finrank_euclideanDual C₂; rw [Fintype.card_fin] at h2; omega

/-- Membership in `D.euclideanDual` iff `quditSymplecticTrace p b y = 0` for all `y ∈ D`. -/
theorem mem_euclideanDual_iff_quditSymplecticTrace_eq_zero (p : ℕ) [Fact p.Prime]
    [Finite F] [Algebra (ZMod p) F] {D : LinearCode F (Fin n)} {b : Fin n → F} :
    b ∈ D.euclideanDual ↔ ∀ y ∈ D, Matrix.quditSymplecticTrace p b y = 0 := by
  refine ⟨fun hb y hy ↦ ?_, fun htr ↦ Submodule.mem_euclideanDual.mpr fun y hy ↦ ?_⟩
  · rw [Matrix.quditSymplecticTrace_def]; simp_rw [mul_comm (b _)]; rw [← map_sum]
    change Algebra.trace (ZMod p) F (y ⬝ᵥ b) = 0
    rw [Submodule.mem_euclideanDual.mp hb y hy, map_zero]
  · refine (traceForm_nondegenerate (ZMod p) F).2 (y ⬝ᵥ b) fun c ↦ ?_
    have h0 := htr (c • y) (D.smul_mem c hy); rw [Matrix.quditSymplecticTrace_def] at h0
    have hsum : ∑ j : Fin n, Algebra.trace (ZMod p) F (b j * (c • y) j) =
        Algebra.trace (ZMod p) F (c * (y ⬝ᵥ b)) := by
      rw [← map_sum]; congr 1; simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum] at h0; simpa [Algebra.traceForm_apply] using h0

/-- Character sum over `D`: `∑ y ∈ D, ω_p^{⟨b, y⟩} = |D|` if `b ∈ D⊥`, else `0`. -/
theorem sum_rootOfUnity_quditSymplecticTrace_mem (p : ℕ) [Fact p.Prime]
    [Finite F] [Algebra (ZMod p) F] (D : LinearCode F (Fin n))
    [DecidablePred (· ∈ D.euclideanDual)] (b : Fin n → F) :
    ∑ y ∈ (Set.toFinite (D : Set (Fin n → F))).toFinset,
        WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b y) =
      if b ∈ D.euclideanDual then (Nat.card D : ℂ) else 0 := by
  by_cases hb : b ∈ D.euclideanDual
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_congr rfl fun y hy ↦ by
      rw [(mem_euclideanDual_iff_quditSymplecticTrace_eq_zero p).mp hb y
        ((Set.Finite.mem_toFinset _).mp hy), WeylHeisenberg.rootOfUnity_zero],
      Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; exact card_toFinset_eq_natCard (D : Set (Fin n → F)) (Set.toFinite _)
  · simp only [hb, ↓reduceIte]
    have hne := mt (mem_euclideanDual_iff_quditSymplecticTrace_eq_zero p).mpr hb
    push Not at hne; obtain ⟨y₀, hy₀D, hy₀ne⟩ := hne
    let S := (Set.toFinite (D : Set (Fin n → F))).toFinset
    let Ssum : ℂ := ∑ y ∈ S, WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b y)
    have hshift : WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b y₀) * Ssum = Ssum :=
      (Finset.mul_sum _ _ _).trans <| (Finset.sum_congr rfl fun y _ ↦ by
        rw [← WeylHeisenberg.rootOfUnity_add, ← Matrix.quditSymplecticTrace_add_right,
          add_comm y₀ y]).trans <| by
        classical
        exact Finset.sum_equiv (Equiv.addRight y₀) (fun y ↦ by
          simp only [S, Set.Finite.mem_toFinset, SetLike.mem_coe, Equiv.coe_addRight]
          exact ⟨fun hy ↦ D.add_mem hy hy₀D, fun hy ↦ by simpa using D.sub_mem hy hy₀D⟩)
          fun _ _ ↦ rfl
    have hzero_mul : (WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b y₀) - 1) *
        Ssum = 0 := (sub_mul _ 1 Ssum).trans (by rw [one_mul, hshift, sub_self])
    exact (mul_eq_zero.mp hzero_mul).resolve_left
      (sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hy₀ne))

/-! ### 4. Knill–Laflamme Pauli error detection, CSS distance, and CSS code existence -/

/-- CSS minimum distance of `(C₁, C₂)` (`0` when `(C₁ \ C₂⊥) ∪ (C₂ \ C₁⊥) = ∅`). -/
noncomputable def cssMinDist [DecidableEq F] (C₁ C₂ : LinearCode F (Fin n)) : ℕ :=
  sInf {w : ℕ | ∃ v : Fin n → F,
    ((v ∈ C₁ ∧ v ∉ C₂.euclideanDual) ∨ (v ∈ C₂ ∧ v ∉ C₁.euclideanDual)) ∧ hammingNorm v = w}

/-- Definitional expansion of `cssMinDist`. -/
theorem cssMinDist_def [DecidableEq F] (C₁ C₂ : LinearCode F (Fin n)) :
    cssMinDist C₁ C₂ = sInf {w : ℕ | ∃ v : Fin n → F,
      ((v ∈ C₁ ∧ v ∉ C₂.euclideanDual) ∨ (v ∈ C₂ ∧ v ∉ C₁.euclideanDual)) ∧
        hammingNorm v = w} := rfl

/-- Symmetric CSS minimum distance specialization `cssMinDist C C`. -/
theorem cssMinDist_self [DecidableEq F] (C : LinearCode F (Fin n)) : cssMinDist C C =
    sInf {w : ℕ | ∃ v : Fin n → F, v ∈ C ∧ v ∉ C.euclideanDual ∧ hammingNorm v = w} := by
  rw [cssMinDist_def]; congr 1; ext w; simp [or_self, and_assoc]

/-- When `C₁ = C₂.euclideanDual`, `(C₁ \ C₂⊥) ∪ (C₂ \ C₁⊥) = ∅` and `cssMinDist C₁ C₂ = 0`. -/
theorem cssMinDist_eq_zero_of_eq_euclideanDual [DecidableEq F]
    {C₁ C₂ : LinearCode F (Fin n)} (heq : C₁ = C₂.euclideanDual) : cssMinDist C₁ C₂ = 0 := by
  have heq2 : C₂ = C₁.euclideanDual := by rw [heq, Submodule.euclideanDual_euclideanDual]
  rw [cssMinDist_def, Nat.sInf_eq_zero]; right; ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro v (⟨h1, h2⟩ | ⟨h1, h2⟩) _ <;> [exact h2 (heq ▸ h1); exact h2 (heq2 ▸ h1)]

/-- If `C₂.euclideanDual ≤ C₁` and `n < finrank C₁ + finrank C₂`, `C₁ \ C₂⊥` is nonempty. -/
theorem exists_mem_not_mem_euclideanDual_of_lt_finrank_add
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁)
    (hlt : n < Module.finrank F C₁ + Module.finrank F C₂) : ∃ v ∈ C₁, v ∉ C₂.euclideanDual := by
  have hdual := Submodule.finrank_add_finrank_euclideanDual C₂; rw [Fintype.card_fin] at hdual
  have hlt_fin : Module.finrank F C₂.euclideanDual < Module.finrank F C₁ := by omega
  exact IsConcreteLE.exists_of_lt (lt_of_le_of_ne hCSS fun heq ↦ lt_irrefl _ (heq ▸ hlt_fin))

/-- When `(C₁ \ C₂⊥) ∪ (C₂ \ C₁⊥)` is nonempty, `min d₁ d₂ ≤ cssMinDist C₁ C₂`. -/
theorem min_hammingMinDist_le_cssMinDist [DecidableEq F] {C₁ C₂ : LinearCode F (Fin n)}
    (hne : ∃ v : Fin n → F,
      (v ∈ C₁ ∧ v ∉ C₂.euclideanDual) ∨ (v ∈ C₂ ∧ v ∉ C₁.euclideanDual)) :
    min (C₁ : Set (Fin n → F)).hammingMinDist (C₂ : Set (Fin n → F)).hammingMinDist ≤
      cssMinDist C₁ C₂ := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hset_ne : {w : ℕ | ∃ v : Fin n → F,
      ((v ∈ C₁ ∧ v ∉ C₂.euclideanDual) ∨ (v ∈ C₂ ∧ v ∉ C₁.euclideanDual)) ∧
        hammingNorm v = w}.Nonempty := ⟨hammingNorm v₀, v₀, hv₀, rfl⟩
  obtain ⟨v, hv, hw⟩ := Nat.sInf_mem hset_ne; rw [← cssMinDist_def] at hw; rw [← hw]
  rcases hv with ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩
  · exact (min_le_left _ _).trans (Set.hammingMinDist_le_hammingNorm C₁.zero_mem hv1
      fun h0 ↦ hv2 (h0 ▸ C₂.euclideanDual.zero_mem))
  · exact (min_le_right _ _).trans (Set.hammingMinDist_le_hammingNorm C₂.zero_mem hv2
      fun h0 ↦ hv1 (h0 ▸ C₁.euclideanDual.zero_mem))

/-- Under `C₂⊥ ≤ C₁` and `n < finrank C₁ + finrank C₂`, `min d₁ d₂ ≤ cssMinDist C₁ C₂`. -/
theorem min_hammingMinDist_le_cssMinDist_of_lt [DecidableEq F]
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁)
    (hlt : n < Module.finrank F C₁ + Module.finrank F C₂) :
    min (C₁ : Set (Fin n → F)).hammingMinDist (C₂ : Set (Fin n → F)).hammingMinDist ≤
      cssMinDist C₁ C₂ := by
  obtain ⟨v, hv1, hv2⟩ := exists_mem_not_mem_euclideanDual_of_lt_finrank_add hCSS hlt
  exact min_hammingMinDist_le_cssMinDist ⟨v, Or.inl ⟨hv1, hv2⟩⟩

/-- Under `C⊥ ≤ C` and `n < 2 * finrank C`, `hammingMinDist C ≤ cssMinDist C C`. -/
theorem le_cssMinDist_self_of_lt [DecidableEq F] {C : LinearCode F (Fin n)}
    (hCSS : C.euclideanDual ≤ C) (hlt : n < 2 * Module.finrank F C) :
    (C : Set (Fin n → F)).hammingMinDist ≤ cssMinDist C C := by
  simpa using min_hammingMinDist_le_cssMinDist_of_lt hCSS (by omega)

end SymplecticAndCSSDist

section CSSMainTheorems
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {n : ℕ}

/-- Action of `Matrix.quditPauli α β a b` on a CSS coset state. -/
theorem toEuclideanLin_quditPauli_cssCosetState [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (C₂ : LinearCode F (Fin n)) (a b x : Fin n → F) :
    Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetState α C₂ x) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) •
        ∑ y ∈ (Set.toFinite (C₂.euclideanDual : Set (Fin n → F))).toFinset,
          WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b y) •
            basisKet α (x + a + y) := by
  rw [cssCosetState_def, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toEuclideanLin_quditPauli_basisKet hαβ, smul_smul, ← WeylHeisenberg.rootOfUnity_add,
    ← Matrix.quditSymplecticTrace_add_right, add_right_comm x y a]

/-- Matrix element of `Matrix.quditPauli α β a b` between CSS coset states. -/
theorem inner_cssCosetState_toEuclideanLin_quditPauli [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (C₂ : LinearCode F (Fin n)) [DecidablePred (· ∈ C₂.euclideanDual)]
    [DecidablePred (· ∈ C₂)] (a b x' x : Fin n → F) :
    inner ℂ (cssCosetState α C₂ x')
        (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetState α C₂ x)) =
      if (x + a) - x' ∈ C₂.euclideanDual ∧ b ∈ C₂ then
        WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) *
          (Nat.card C₂.euclideanDual : ℂ) else 0 := by
  classical
  rw [toEuclideanLin_quditPauli_cssCosetState hαβ, inner_smul_right, inner_sum, cssCosetState_def]
  simp_rw [inner_smul_right, sum_inner, inner_basisKet_eq_ite]
  by_cases hdiff : (x + a) - x' ∈ C₂.euclideanDual
  · rw [(Finset.sum_congr rfl fun y hy ↦ by
      rw [sum_ite_eq_add_mem_dual C₂ hdiff ((Set.Finite.mem_toFinset _).mp hy), mul_one]).trans <|
      (sum_rootOfUnity_quditSymplecticTrace_mem p C₂.euclideanDual b).trans <|
        if_congr (by rw [Submodule.euclideanDual_euclideanDual]) rfl rfl]; simp [hdiff]
  · rw [Finset.sum_eq_zero fun y hy ↦ mul_eq_zero_of_right _
      (sum_ite_eq_add_not_mem_dual C₂ hdiff ((Set.Finite.mem_toFinset _).mp hy)), mul_zero]
    simp [hdiff]

/-- Knill–Laflamme characterization of Pauli error detection on `cssCode α C₁ C₂`:
when `C₂.euclideanDual ≤ C₁`, `quditPauli α β a b` is detected iff
`a ∉ C₁ ∨ b ∉ C₂ ∨ (a ∈ C₂.euclideanDual ∧ b ∈ C₁.euclideanDual)`. -/
theorem detectsPauliError_cssCode_iff [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁) (a b : Fin n → F) :
    DetectsPauliError α β (cssCode α C₁ C₂) a b ↔
      a ∉ C₁ ∨ b ∉ C₂ ∨ (a ∈ C₂.euclideanDual ∧ b ∈ C₁.euclideanDual) := by
  classical
  rw [cssCode_def, detectsPauliError_span_iff]
  have hdual_pos : (Nat.card C₂.euclideanDual : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := C₂.euclideanDual)).ne'
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · have hc_coset : ∀ x' ∈ C₁, ∀ x ∈ C₁, inner ℂ (cssCosetState α C₂ x')
        (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetState α C₂ x)) =
        c * inner ℂ (cssCosetState α C₂ x') (cssCosetState α C₂ x) := fun _ hx' _ hx ↦
      hc _ (Set.mem_image_of_mem _ hx') _ (Set.mem_image_of_mem _ hx)
    by_contra hnot; simp only [not_or, not_not, not_and] at hnot
    rcases hnot with ⟨haC1, hbC2, hnot_both⟩
    have h00 := hc_coset 0 C₁.zero_mem 0 C₁.zero_mem
    rw [inner_cssCosetState_toEuclideanLin_quditPauli hαβ, inner_cssCosetState_self] at h00
    by_cases ha_dual : a ∈ C₂.euclideanDual
    · have ha0 : (0 + a) - 0 ∈ C₂.euclideanDual := by simpa using ha_dual
      simp only [ha0, hbC2, and_self, ↓reduceIte, Matrix.quditSymplecticTrace_zero_right,
        WeylHeisenberg.rootOfUnity_zero, one_mul] at h00
      have hc1 : c = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination h00 : (1 - c) * (Nat.card C₂.euclideanDual : ℂ) = 0)).resolve_right
          hdual_pos)).symm
      have htr :=
        mt (mem_euclideanDual_iff_quditSymplecticTrace_eq_zero p).mpr (hnot_both ha_dual)
      push Not at htr; obtain ⟨x, hxC1, hbx⟩ := htr
      have hxx := hc_coset x hxC1 x hxC1
      rw [inner_cssCosetState_toEuclideanLin_quditPauli hαβ, inner_cssCosetState_self, hc1,
        one_mul] at hxx
      have hxa : (x + a) - x ∈ C₂.euclideanDual := by simpa using ha_dual
      simp only [hxa, hbC2, and_self, ↓reduceIte] at hxx
      exact hbx ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp <| sub_eq_zero.mp <|
        (mul_eq_zero.mp (by linear_combination hxx :
          (WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) - 1) *
            (Nat.card C₂.euclideanDual : ℂ) = 0)).resolve_right hdual_pos)
    · have ha0 : (0 + a) - 0 ∉ C₂.euclideanDual := by simpa using ha_dual
      simp only [ha0, false_and, ↓reduceIte] at h00
      have hc0 : c = 0 := (mul_eq_zero.mp h00.symm).resolve_right hdual_pos
      have ha0_pair := hc_coset a haC1 0 C₁.zero_mem
      rw [inner_cssCosetState_toEuclideanLin_quditPauli hαβ, hc0, zero_mul] at ha0_pair
      have ha_eq : (0 + a) - a ∈ C₂.euclideanDual := by simp
      simp only [ha_eq, hbC2, and_self, ↓reduceIte, Matrix.quditSymplecticTrace_zero_right,
        WeylHeisenberg.rootOfUnity_zero, one_mul] at ha0_pair
      exact hdual_pos ha0_pair
  · rintro (ha_not_C1 | hb_not_C2 | ⟨ha_dual, hb_dual⟩)
    · refine ⟨0, ?_⟩; rintro _ ⟨x', hx', rfl⟩ _ ⟨x, hx, rfl⟩
      rw [inner_cssCosetState_toEuclideanLin_quditPauli hαβ, zero_mul]
      split_ifs with hcond
      · exact absurd ((show a = ((x + a) - x') + x' - x by abel) ▸
          C₁.sub_mem (C₁.add_mem (hCSS hcond.1) hx') hx) ha_not_C1
      · rfl
    · refine ⟨0, ?_⟩; rintro _ ⟨x', _, rfl⟩ _ ⟨x, _, rfl⟩
      rw [inner_cssCosetState_toEuclideanLin_quditPauli hαβ, zero_mul]; simp [hb_not_C2]
    · have hbC2 : b ∈ C₂ := (by simpa [Submodule.euclideanDual_euclideanDual] using
        Submodule.euclideanDual_antitone hCSS : C₁.euclideanDual ≤ C₂) hb_dual
      refine ⟨1, ?_⟩; rintro _ ⟨x', _, rfl⟩ _ ⟨x, hx, rfl⟩
      rw [inner_cssCosetState_toEuclideanLin_quditPauli hαβ, inner_cssCosetState α C₂, one_mul]
      have hdiff_iff : (x + a) - x' ∈ C₂.euclideanDual ↔ x - x' ∈ C₂.euclideanDual := by
        rw [show (x + a) - x' = (x - x') + a by abel]
        exact ⟨fun h ↦ by simpa using C₂.euclideanDual.sub_mem h ha_dual,
          fun h ↦ C₂.euclideanDual.add_mem h ha_dual⟩
      simp [hdiff_iff, hbC2,
        (mem_euclideanDual_iff_quditSymplecticTrace_eq_zero p).mp hb_dual x hx]

/-- Exact quantum minimum distance of `cssCode α C₁ C₂` under `C₂.euclideanDual ≤ C₁`. -/
theorem quantumMinDist_cssCode [Finite F] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁) :
    quantumMinDist α β (cssCode α C₁ C₂) = cssMinDist C₁ C₂ := by
  let S_Q : Set ℕ := {w : ℕ | ∃ a b : Fin n → F,
    (a ≠ 0 ∨ b ≠ 0) ∧ pauliWeight a b = w ∧ ¬ DetectsPauliError α β (cssCode α C₁ C₂) a b}
  let S_C : Set ℕ := {w : ℕ | ∃ v : Fin n → F,
    ((v ∈ C₁ ∧ v ∉ C₂.euclideanDual) ∨ (v ∈ C₂ ∧ v ∉ C₁.euclideanDual)) ∧ hammingNorm v = w}
  change sInf S_Q = sInf S_C
  by_cases hne : S_C.Nonempty
  · have hsub : S_C ⊆ S_Q := by
      rintro w ⟨v, (⟨hv1, hv2⟩ | ⟨hv2, hv1⟩), rfl⟩
      · refine ⟨v, 0, Or.inl fun h0 ↦ hv2 (h0 ▸ C₂.euclideanDual.zero_mem),
          pauliWeight_zero_right v, by rw [detectsPauliError_cssCode_iff hαβ hCSS]; simp [hv1, hv2]⟩
      · refine ⟨0, v, Or.inr fun h0 ↦ hv1 (h0 ▸ C₁.euclideanDual.zero_mem),
          pauliWeight_zero_left v, by rw [detectsPauliError_cssCode_iff hαβ hCSS]; simp [hv1, hv2]⟩
    refine le_antisymm (Nat.sInf_le (hsub (Nat.sInf_mem hne))) ?_
    obtain ⟨a, b, _, hw, hnd⟩ := Nat.sInf_mem (hne.mono hsub)
    rw [detectsPauliError_cssCode_iff hαβ hCSS] at hnd
    simp only [not_or, not_not, not_and] at hnd; rw [← hw]
    by_cases ha : a ∈ C₂.euclideanDual
    · exact (Nat.sInf_le (show hammingNorm b ∈ S_C from
        ⟨b, Or.inr ⟨hnd.2.1, hnd.2.2 ha⟩, rfl⟩)).trans (hammingNorm_le_pauliWeight_right a b)
    · exact (Nat.sInf_le (show hammingNorm a ∈ S_C from
        ⟨a, Or.inl ⟨hnd.1, ha⟩, rfl⟩)).trans (hammingNorm_le_pauliWeight_left a b)
  · have hQ_empty : S_Q = ∅ := by
      ext w; simp only [S_Q, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro a b _ _ hnd; rw [detectsPauliError_cssCode_iff hαβ hCSS] at hnd
      simp only [not_or, not_not, not_and] at hnd; apply hne
      by_cases ha : a ∈ C₂.euclideanDual
      · exact ⟨hammingNorm b, b, Or.inr ⟨hnd.2.1, hnd.2.2 ha⟩, rfl⟩
      · exact ⟨hammingNorm a, a, Or.inl ⟨hnd.1, ha⟩, rfl⟩
    rw [hQ_empty, Set.not_nonempty_iff_eq_empty.mp hne]

/-- Quantum parameters `[[n, k₁ + k₂ - n, cssMinDist C₁ C₂]]_q` for `cssCode α C₁ C₂`. -/
theorem hasQuantumParameters_cssCode [Fintype F] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁) :
    HasQuantumParameters (cssCode α C₁ C₂) α β
      (Module.finrank F C₁ + Module.finrank F C₂ - n) (cssMinDist C₁ C₂) :=
  ⟨finrank_cssCode α hCSS, quantumMinDist_cssCode hαβ hCSS⟩

/-- Asymmetric CSS code construction: for `C₂⊥ ≤ C₁` and `n < finrank C₁ + finrank C₂`, there
exists `Q` with parameters `[[n, k₁ + k₂ - n, cssMinDist C₁ C₂]]_q` and `min d₁ d₂ ≤ d`. -/
theorem css_code_existence [Fintype F] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} (hCSS : C₂.euclideanDual ≤ C₁)
    (hlt : n < Module.finrank F C₁ + Module.finrank F C₂) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      HasQuantumParameters Q α β (Module.finrank F C₁ + Module.finrank F C₂ - n)
        (cssMinDist C₁ C₂) ∧
        min (C₁ : Set (Fin n → F)).hammingMinDist (C₂ : Set (Fin n → F)).hammingMinDist ≤
          cssMinDist C₁ C₂ :=
  ⟨cssCode α C₁ C₂, hasQuantumParameters_cssCode hαβ hCSS,
    min_hammingMinDist_le_cssMinDist_of_lt hCSS hlt⟩

/-- Symmetric CSS code construction: for `C⊥ ≤ C`, there exists `Q` with parameters
`[[n, 2 * k₁ - n, cssMinDist C C]]_q`. -/
theorem css_code_existence_self [Fintype F] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C : LinearCode F (Fin n)} (hCSS : C.euclideanDual ≤ C) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      HasQuantumParameters Q α β (2 * Module.finrank F C - n) (cssMinDist C C) :=
  ⟨cssCode α C C, by simpa [two_mul] using hasQuantumParameters_cssCode hαβ hCSS⟩

end CSSMainTheorems

/-! ### 5. Non-vacuity and boundary sanity checks -/

private lemma isTraceDualBasis_singleton (p : ℕ) [Fact p.Prime] :
    FiniteField.IsTraceDualBasis p (Module.Basis.singleton (Fin 1) (ZMod p))
      (Module.Basis.singleton (Fin 1) (ZMod p)) := by
  rw [FiniteField.isTraceDualBasis_def]; intro i j; cases Subsingleton.elim i j; simp

/-- Positive and negative sanity checks for `IsBetterQuantumCode`. -/
theorem isBetterQuantumCode_examples :
    IsBetterQuantumCode 121 107 4 121 106 4 ∧
      ¬ IsBetterQuantumCode 121 106 4 121 107 4 ∧ ¬ IsBetterQuantumCode 0 1 2 5 0 2 := by
  refine ⟨⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩, ?_,
    not_isBetterQuantumCode_of_eq_zero_left rfl⟩
  rintro ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega

/-- Non-degenerate intended-domain witness: explicit `[[3, 1, 2]]_3` quantum MDS CSS code. -/
theorem ternarySelfOrthogonalMDS_hasQuantumParameters :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let α := Module.Basis.singleton (Fin 1) (ZMod 3)
    let C := TauCeti.singleParityCheckCode (ZMod 3) (Fin 3)
    FiniteField.IsTraceDualBasis 3 α α ∧ C.euclideanDual ≤ C ∧
      3 < 2 * Module.finrank (ZMod 3) C ∧
      HasQuantumParameters (cssCode α C C) α α 1 2 ∧ IsQuantumMDS 3 1 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; let α := Module.Basis.singleton (Fin 1) (ZMod 3)
  let C := TauCeti.singleParityCheckCode (ZMod 3) (Fin 3)
  have hαα := isTraceDualBasis_singleton 3
  have hCSS : C.euclideanDual ≤ C := by
    rw [TauCeti.euclideanDual_singleParityCheckCode]; intro x hx
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 3) (Fin 3)).mp hx
    rw [TauCeti.mem_singleParityCheckCode]; change ∑ _ : Fin 3, a = 0; clear hx; revert a; decide
  have hfin : Module.finrank (ZMod 3) C = 2 := by
    rw [show C = TauCeti.singleParityCheckCode (ZMod 3) (Fin 3) from rfl,
      TauCeti.finrank_singleParityCheckCode, Fintype.card_fin]
  have hdist : cssMinDist C C = 2 := by
    have hge : 2 ≤ cssMinDist C C :=
      (TauCeti.hammingMinDist_singleParityCheckCode (F := ZMod 3) (ι := Fin 3) (by simp)) ▸
        le_cssMinDist_self_of_lt hCSS (by rw [hfin]; omega)
    let v : Fin 3 → ZMod 3 := ![1, 2, 0]
    have hvC : v ∈ C := by rw [TauCeti.mem_singleParityCheckCode]; decide
    have hvnot : v ∉ C.euclideanDual := by
      rw [TauCeti.euclideanDual_singleParityCheckCode, TauCeti.mem_repetitionCode]
      rintro ⟨a, ha⟩; exact absurd ((congrFun ha 0).symm.trans (congrFun ha 2)) (by decide)
    have hle : cssMinDist C C ≤ 2 := by
      rw [cssMinDist_self]; exact Nat.sInf_le ⟨v, hvC, hvnot, by decide⟩
    omega
  have hbase := hasQuantumParameters_cssCode hαα hCSS
  change HasQuantumParameters (cssCode α C C) α α
    (Module.finrank (ZMod 3) C + Module.finrank (ZMod 3) C - 3) (cssMinDist C C) at hbase
  exact ⟨hαα, hCSS, by rw [hfin]; omega, by simpa [hfin, hdist] using hbase, rfl⟩

/-- Self-dual boundary witness (`C = C⊥`): `[[2, 0, 0]]_2` with `cssMinDist C C = 0`. -/
theorem binarySelfDualBoundary_hasQuantumParameters :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let α := Module.Basis.singleton (Fin 1) (ZMod 2)
    let C := TauCeti.singleParityCheckCode (ZMod 2) (Fin 2)
    C.euclideanDual = C ∧ HasQuantumParameters (cssCode α C C) α α 0 0 ∧
      cssMinDist C C = 0 ∧ (C : Set (Fin 2 → ZMod 2)).hammingMinDist = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩; let α := Module.Basis.singleton (Fin 1) (ZMod 2)
  let C := TauCeti.singleParityCheckCode (ZMod 2) (Fin 2)
  have hαα := isTraceDualBasis_singleton 2
  have hsd : C.euclideanDual = C := by
    rw [TauCeti.euclideanDual_singleParityCheckCode]; ext x
    rw [TauCeti.mem_repetitionCode, TauCeti.mem_singleParityCheckCode, Fin.sum_univ_two]
    refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; change a + a = 0; revert a; decide, fun hx ↦ ?_⟩
    have h01 : x 0 = x 1 := (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (x 0) (x 1) hx
    exact ⟨x 0, funext fun i ↦ by fin_cases i <;> [rfl; exact h01]⟩
  have hfin : Module.finrank (ZMod 2) C = 1 := by
    rw [show C = TauCeti.singleParityCheckCode (ZMod 2) (Fin 2) from rfl,
      TauCeti.finrank_singleParityCheckCode, Fintype.card_fin]
  have hbase := hasQuantumParameters_cssCode hαα hsd.le
  change HasQuantumParameters (cssCode α C C) α α
    (Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) C - 2) (cssMinDist C C) at hbase
  exact ⟨hsd, by simpa [hfin, cssMinDist_eq_zero_of_eq_euclideanDual hsd.symm] using hbase,
    cssMinDist_eq_zero_of_eq_euclideanDual hsd.symm,
    TauCeti.hammingMinDist_singleParityCheckCode (F := ZMod 2) (ι := Fin 2) (by simp)⟩

end Papers.arxiv_2305_10404
