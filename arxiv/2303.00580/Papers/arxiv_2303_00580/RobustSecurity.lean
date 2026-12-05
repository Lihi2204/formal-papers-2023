module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.StringDiagrams
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-!
# Glitch-Robust Probing Security: Soundness vs. Incompleteness (`FinProbVect_RG`)

This module formalizes Section 3.5 (`main.tex:506-511`) of Vittorio Zaccaria,
*The propagation game: on simulatability, correlation matrices, and probing security*
(`arXiv:2303.00580`).

Extending `FinProbVect_R` with a register morphism `reg : 1 → 1` whose timeless correlation
matrix is the identity `𝟙 ⟨1⟩`, and restricting the cut rule to require registers, preserves
**soundness** (`rgDiagramEq_timeless_sound`) with respect to timeless probability distributions /
correlation matrices, while breaking **completeness** (`rgDiagramEq_timeless_not_complete`).
The incompleteness proof constructs an explicit two-track glitch Markov-kernel model over
`BitString n × BitString n` separating unguarded masked XOR from `erase ≫ random` and
separating `reg` from `id 1`. See `Papers/arxiv_2303_00580/README.md` (`## Formalization Notes`)
regarding the soundness/completeness terminology at `main.tex:510`.

## Main definitions

* `Papers.arxiv_2303_00580.RGDiagram`: syntactic PROP string diagrams extending `RDiagram`
  with the register generator `reg : RGDiagram 1 1` (`main.tex:509`).
* `Papers.arxiv_2303_00580.RGDiagram.evalTimeless`: timeless `FinProbVectR` semantics mapping
  `reg ↦ 𝟙 ⟨1⟩` (`main.tex:510`).
* `Papers.arxiv_2303_00580.RGDiagramEq`: equational theory with register-guarded cut rules
  (`cut_reg_post_left`, `cut_reg_pre_left`) and no unguarded cut rule (`main.tex:509`).
* `Papers.arxiv_2303_00580.RGDiagram.evalGlitch`: two-track `(value, glitch)` Markov-kernel
  semantics validating `RGDiagramEq`.

## Main results

* `rgDiagramEq_timeless_sound`: `RGDiagramEq` remains **sound** with respect to the timeless
  correlation-matrix semantics (`main.tex:510` clarification).
* `rgDiagramEq_glitch_sound`: `RGDiagramEq` is sound in the two-track glitch model.
* `unguarded_cut_same_timeless`, `not_rgDiagramEq_unguarded_cut`: unguarded masked XOR and
  `erase ≫ random` share the same timeless correlation matrix yet are not equivalent in
  `RGDiagramEq`.
* `reg_same_timeless_id`, `not_rgDiagramEq_reg_id`: `reg` and `id 1` share the same timeless
  correlation matrix yet are not equivalent in `RGDiagramEq`.
* `rgDiagramEq_timeless_not_complete`: the timeless semantics of `RGDiagramEq` is **incomplete**
  (`main.tex:510`).
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  Cslib Cslib.BitString Cslib.Probability.PMF

/-! ### Syntactic Register-Extended Diagrams (`RGDiagram`, §3.5) -/

/-- Syntactic string diagrams for glitch-robust probing security (`FinProbVect_RG`), extending
`RDiagram` with a register morphism `reg : 1 → 1` (`main.tex:509`). -/
inductive RGDiagram : ℕ → ℕ → Type
  | id (n : ℕ) : RGDiagram n n
  | cast {n m : ℕ} (h : n = m) : RGDiagram n m
  | comp {n m k : ℕ} (d₁ : RGDiagram n m) (d₂ : RGDiagram m k) : RGDiagram n k
  | tensor {n₁ m₁ n₂ m₂ : ℕ} (d₁ : RGDiagram n₁ m₁) (d₂ : RGDiagram n₂ m₂) :
      RGDiagram (n₁ + n₂) (m₁ + m₂)
  | swap (n m : ℕ) : RGDiagram (n + m) (m + n)
  | xor : RGDiagram 2 1
  | and : RGDiagram 2 1
  | falseGate : RGDiagram 0 1
  | trueGate : RGDiagram 0 1
  | dup : RGDiagram 1 2
  | erase : RGDiagram 1 0
  | random : RGDiagram 0 1
  | reg : RGDiagram 1 1

/-- Canonical syntactic inclusion `Diagram n m → RGDiagram n m`. -/
def Diagram.toRGDiagram : {n m : ℕ} → Diagram n m → RGDiagram n m
  | _, _, .id n => .id n
  | _, _, .cast h => .cast h
  | _, _, .comp d₁ d₂ => .comp d₁.toRGDiagram d₂.toRGDiagram
  | _, _, .tensor d₁ d₂ => .tensor d₁.toRGDiagram d₂.toRGDiagram
  | _, _, .swap n m => .swap n m
  | _, _, .xor => .xor
  | _, _, .and => .and
  | _, _, .falseGate => .falseGate
  | _, _, .trueGate => .trueGate
  | _, _, .dup => .dup
  | _, _, .erase => .erase

/-- Timeless `FinProbVectR` semantics of `RGDiagram`, interpreting `reg` as the identity
correlation matrix `𝟙 ⟨1⟩` (`main.tex:510`). -/
noncomputable def RGDiagram.evalTimeless :
    {n m : ℕ} → RGDiagram n m → ((⟨n⟩ : FinProbVectR) ⟶ ⟨m⟩)
  | _, _, .id n => 𝟙 (⟨n⟩ : FinProbVectR)
  | _, _, .cast h => (FinProbVectR.castIso h).hom
  | _, _, .comp d₁ d₂ => d₁.evalTimeless ≫ d₂.evalTimeless
  | _, _, .tensor d₁ d₂ => d₁.evalTimeless ⊗ₘ d₂.evalTimeless
  | _, _, .swap n m => (β_ (⟨n⟩ : FinProbVectR) ⟨m⟩).hom
  | _, _, .xor => FinProbVectR.ofDet xorGate
  | _, _, .and => FinProbVectR.ofDet andGate
  | _, _, .falseGate => FinProbVectR.ofDet Papers.arxiv_2303_00580.falseGate
  | _, _, .trueGate => FinProbVectR.ofDet Papers.arxiv_2303_00580.trueGate
  | _, _, .dup => FinProbVectR.ofDet dupGate
  | _, _, .erase => FinProbVectR.ofDet eraseGate
  | _, _, .random => randomGate
  | _, _, .reg => 𝟙 (⟨1⟩ : FinProbVectR)

theorem Diagram.toRGDiagram_evalTimeless {n m : ℕ} (d : Diagram n m) :
    d.toRGDiagram.evalTimeless = FinProbVectR.ofDet d.eval := by
  induction d with
  | id n =>
    apply FinProbVectR.hom_ext_toKernel
    rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_id, FinProbVectR.id_toKernel,
      FinProbVectR.ofDet_toKernel, FinProbVect.id_toFun]
    rfl
  | cast h =>
    apply FinProbVectR.hom_ext_toKernel
    rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_cast,
      FinProbVectR.castIso_hom_toKernel, FinProbVectR.ofDet_toKernel, FinProbVect.castIso_hom_toFun]
  | comp d₁ d₂ ih₁ ih₂ =>
    apply FinProbVectR.hom_ext_toKernel
    rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_comp, ih₁, ih₂,
      FinProbVectR.comp_toKernel, FinProbVectR.ofDet_toKernel, FinProbVectR.ofDet_toKernel,
      FinProbVectR.ofDet_toKernel, FinProbVect.comp_toFun]
    funext x; simp
  | tensor d₁ d₂ ih₁ ih₂ =>
    apply FinProbVectR.hom_ext_toKernel
    rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_tensor, ih₁, ih₂,
      FinProbVectR.tensorHom_eq_toKernel, FinProbVectR.ofDet_toKernel, FinProbVectR.ofDet_toKernel,
      FinProbVectR.ofDet_toKernel, FinProbVect.tensorHom_eq_toFun]
    funext x
    simp [kernelTensor_apply, indepProdPMF_eq_bind, bitProdMap_apply]
  | swap n m =>
    apply FinProbVectR.hom_ext_toKernel
    rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_swap,
      FinProbVectR.braiding_hom_toKernel, FinProbVectR.ofDet_toKernel,
      FinProbVect.braiding_hom_toFun]
  | xor => rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_xor]
  | and => rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_and]
  | falseGate => rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_falseGate]
  | trueGate => rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_trueGate]
  | dup => rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_dup]
  | erase => rw [Diagram.toRGDiagram, RGDiagram.evalTimeless, Diagram.eval_erase]

/-- Glitch-robust equational theory `RGDiagramEq`: retains all strict SMC laws, deterministic
`DiagramEq` laws, `random ≫ erase = id 0`, register laws `reg ≫ erase = erase` and
`reg ≫ reg = reg`, and **register-guarded** cut rules (`main.tex:509`), omitting the unguarded
cut rule and `reg = id`. -/
inductive RGDiagramEq : {n m : ℕ} → RGDiagram n m → RGDiagram n m → Prop
  | refl {n m : ℕ} (d : RGDiagram n m) : RGDiagramEq d d
  | symm {n m : ℕ} {d₁ d₂ : RGDiagram n m} : RGDiagramEq d₁ d₂ → RGDiagramEq d₂ d₁
  | trans {n m : ℕ} {d₁ d₂ d₃ : RGDiagram n m} :
      RGDiagramEq d₁ d₂ → RGDiagramEq d₂ d₃ → RGDiagramEq d₁ d₃
  | comp_congr {n m k : ℕ} {d₁ d₁' : RGDiagram n m} {d₂ d₂' : RGDiagram m k} :
      RGDiagramEq d₁ d₁' → RGDiagramEq d₂ d₂' → RGDiagramEq (d₁.comp d₂) (d₁'.comp d₂')
  | tensor_congr {n₁ m₁ n₂ m₂ : ℕ} {d₁ d₁' : RGDiagram n₁ m₁} {d₂ d₂' : RGDiagram n₂ m₂} :
      RGDiagramEq d₁ d₁' → RGDiagramEq d₂ d₂' → RGDiagramEq (d₁.tensor d₂) (d₁'.tensor d₂')
  | id_comp {n m : ℕ} (d : RGDiagram n m) : RGDiagramEq ((RGDiagram.id n).comp d) d
  | comp_id {n m : ℕ} (d : RGDiagram n m) : RGDiagramEq (d.comp (RGDiagram.id m)) d
  | assoc {n m k l : ℕ} (d₁ : RGDiagram n m) (d₂ : RGDiagram m k) (d₃ : RGDiagram k l) :
      RGDiagramEq ((d₁.comp d₂).comp d₃) (d₁.comp (d₂.comp d₃))
  | id_tensor_id (n m : ℕ) :
      RGDiagramEq ((RGDiagram.id n).tensor (RGDiagram.id m)) (RGDiagram.id (n + m))
  | tensor_comp {n₁ m₁ k₁ n₂ m₂ k₂ : ℕ}
      (f₁ : RGDiagram n₁ m₁) (g₁ : RGDiagram m₁ k₁)
      (f₂ : RGDiagram n₂ m₂) (g₂ : RGDiagram m₂ k₂) :
      RGDiagramEq ((f₁.tensor f₂).comp (g₁.tensor g₂)) ((f₁.comp g₁).tensor (f₂.comp g₂))
  | cast_rfl (n : ℕ) : RGDiagramEq (RGDiagram.cast (rfl : n = n)) (RGDiagram.id n)
  | cast_trans {n m k : ℕ} (h₁ : n = m) (h₂ : m = k) :
      RGDiagramEq ((RGDiagram.cast h₁).comp (RGDiagram.cast h₂)) (RGDiagram.cast (h₁.trans h₂))
  | tensor_assoc {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
      (d₁ : RGDiagram n₁ m₁) (d₂ : RGDiagram n₂ m₂) (d₃ : RGDiagram n₃ m₃) :
      RGDiagramEq (((d₁.tensor d₂).tensor d₃).comp (RGDiagram.cast (Nat.add_assoc m₁ m₂ m₃)))
        ((RGDiagram.cast (Nat.add_assoc n₁ n₂ n₃)).comp (d₁.tensor (d₂.tensor d₃)))
  | tensor_left_unit {n m : ℕ} (d : RGDiagram n m) :
      RGDiagramEq (((RGDiagram.id 0).tensor d).comp (RGDiagram.cast (Nat.zero_add m)))
        ((RGDiagram.cast (Nat.zero_add n)).comp d)
  | tensor_right_unit {n m : ℕ} (d : RGDiagram n m) :
      RGDiagramEq ((d.tensor (RGDiagram.id 0)).comp (RGDiagram.cast (Nat.add_zero m)))
        ((RGDiagram.cast (Nat.add_zero n)).comp d)
  | swap_swap (n m : ℕ) :
      RGDiagramEq ((RGDiagram.swap n m).comp (RGDiagram.swap m n)) (RGDiagram.id (n + m))
  | swap_natural {n₁ m₁ n₂ m₂ : ℕ} (d₁ : RGDiagram n₁ m₁) (d₂ : RGDiagram n₂ m₂) :
      RGDiagramEq ((d₁.tensor d₂).comp (RGDiagram.swap m₁ m₂))
        ((RGDiagram.swap n₁ n₂).comp (d₂.tensor d₁))
  | ofDiagramEq {n m : ℕ} {d₁ d₂ : Diagram n m} :
      DiagramEq d₁ d₂ → RGDiagramEq d₁.toRGDiagram d₂.toRGDiagram
  | random_erase : RGDiagramEq (RGDiagram.random.comp RGDiagram.erase) (RGDiagram.id 0)
  | reg_erase : RGDiagramEq (RGDiagram.reg.comp RGDiagram.erase) RGDiagram.erase
  | reg_idemp : RGDiagramEq (RGDiagram.reg.comp RGDiagram.reg) RGDiagram.reg
  -- Register-guarded cut rule (post-XOR register):
  | cut_reg_post_left :
      RGDiagramEq
        ((RGDiagram.cast (Nat.zero_add 1).symm).comp
          (((RGDiagram.random.tensor (RGDiagram.id 1)).comp RGDiagram.xor).comp RGDiagram.reg))
        ((RGDiagram.erase.comp RGDiagram.random).comp RGDiagram.reg)
  -- Register-guarded cut rule (pre-XOR registers):
  | cut_reg_pre_left :
      RGDiagramEq
        ((RGDiagram.cast (Nat.zero_add 1).symm).comp
          (((RGDiagram.random.tensor (RGDiagram.id 1)).comp
            (RGDiagram.reg.tensor RGDiagram.reg)).comp RGDiagram.xor))
        ((RGDiagram.erase.comp RGDiagram.random).comp RGDiagram.reg)

/-! ### Timeless Soundness Holds (`main.tex:510` Clarification) -/

/-- **Timeless soundness of `RGDiagramEq`** (`main.tex:510` clarification):
contrary to the wording *"no longer sound"* at `main.tex:510`, every derivation in the
register-restricted equational theory `RGDiagramEq` still preserves the timeless correlation
matrix (and hence probability distribution). It is **completeness** that fails (see
`rgDiagramEq_timeless_not_complete`). -/
theorem rgDiagramEq_timeless_sound {n m : ℕ} {d₁ d₂ : RGDiagram n m} (h : RGDiagramEq d₁ d₂) :
    d₁.evalTimeless = d₂.evalTimeless := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => simp [RGDiagram.evalTimeless, ih₁, ih₂]
  | tensor_congr _ _ ih₁ ih₂ => simp [RGDiagram.evalTimeless, ih₁, ih₂]
  | id_comp d => exact Category.id_comp d.evalTimeless
  | comp_id d => exact Category.comp_id d.evalTimeless
  | assoc d₁ d₂ d₃ => exact Category.assoc d₁.evalTimeless d₂.evalTimeless d₃.evalTimeless
  | id_tensor_id n m => exact MonoidalCategory.id_tensorHom_id (⟨n⟩ : FinProbVectR) ⟨m⟩
  | tensor_comp f₁ g₁ f₂ g₂ =>
    exact MonoidalCategory.tensorHom_comp_tensorHom
      f₁.evalTimeless f₂.evalTimeless g₁.evalTimeless g₂.evalTimeless
  | cast_rfl n =>
    apply FinProbVectR.hom_ext_toKernel
    simp only [RGDiagram.evalTimeless, FinProbVectR.castIso_hom_toKernel, FinProbVectR.id_toKernel]
    funext x; simp
  | cast_trans h₁ h₂ =>
    apply FinProbVectR.hom_ext_toKernel
    simp only [RGDiagram.evalTimeless, FinProbVectR.comp_toKernel,
      FinProbVectR.castIso_hom_toKernel]
    funext x; simp
  | tensor_assoc d₁ d₂ d₃ =>
    simp only [RGDiagram.evalTimeless]
    rw [← FinProbVectR.associator_hom_eq_castIso, ← FinProbVectR.associator_hom_eq_castIso]
    exact MonoidalCategory.associator_naturality
      d₁.evalTimeless d₂.evalTimeless d₃.evalTimeless
  | tensor_left_unit d =>
    simp only [RGDiagram.evalTimeless]
    rw [← FinProbVectR.leftUnitor_hom_eq_castIso, ← FinProbVectR.leftUnitor_hom_eq_castIso]
    change (𝟙 (𝟙_ FinProbVectR) ⊗ₘ d.evalTimeless) ≫ (λ_ _).hom = (λ_ _).hom ≫ d.evalTimeless
    rw [MonoidalCategory.id_tensorHom]
    exact MonoidalCategory.leftUnitor_naturality d.evalTimeless
  | tensor_right_unit d =>
    simp only [RGDiagram.evalTimeless]
    rw [← FinProbVectR.rightUnitor_hom_eq_castIso, ← FinProbVectR.rightUnitor_hom_eq_castIso]
    change (d.evalTimeless ⊗ₘ 𝟙 (𝟙_ FinProbVectR)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ d.evalTimeless
    rw [MonoidalCategory.tensorHom_id]
    exact MonoidalCategory.rightUnitor_naturality d.evalTimeless
  | swap_swap n m =>
    exact SymmetricCategory.symmetry (⟨n⟩ : FinProbVectR) ⟨m⟩
  | swap_natural d₁ d₂ =>
    simp only [RGDiagram.evalTimeless]
    calc
      (d₁.evalTimeless ⊗ₘ d₂.evalTimeless) ≫ (β_ _ _).hom
        = (d₁.evalTimeless ▷ _ ≫ _ ◁ d₂.evalTimeless) ≫ (β_ _ _).hom := by
          rw [MonoidalCategory.tensorHom_def]
      _ = d₁.evalTimeless ▷ _ ≫ (_ ◁ d₂.evalTimeless ≫ (β_ _ _).hom) := Category.assoc _ _ _
      _ = d₁.evalTimeless ▷ _ ≫ ((β_ _ _).hom ≫ d₂.evalTimeless ▷ _) := by
          rw [BraidedCategory.braiding_naturality_right]
      _ = (d₁.evalTimeless ▷ _ ≫ (β_ _ _).hom) ≫ d₂.evalTimeless ▷ _ := (Category.assoc _ _ _).symm
      _ = ((β_ _ _).hom ≫ _ ◁ d₁.evalTimeless) ≫ d₂.evalTimeless ▷ _ := by
          rw [BraidedCategory.braiding_naturality_left]
      _ = (β_ _ _).hom ≫ (_ ◁ d₁.evalTimeless ≫ d₂.evalTimeless ▷ _) := Category.assoc _ _ _
      _ = (β_ _ _).hom ≫ (d₂.evalTimeless ⊗ₘ d₁.evalTimeless) := by
          rw [MonoidalCategory.tensorHom_def']
  | ofDiagramEq h =>
    rw [Diagram.toRGDiagram_evalTimeless, Diagram.toRGDiagram_evalTimeless, diagramEq_sound h]
  | random_erase =>
    apply FinProbVectR.Hom.ext
    ext ω α
    simp only [RGDiagram.evalTimeless]
    rw [FinProbVectR.comp_mat, Matrix.mul_apply, FinProbVectR.ofDet_mat,
      FinProbVectR.id_mat, Matrix.one_apply]
    have hω : ω = α := funext fun i ↦ Fin.elim0 i
    simp only [hω, ↓reduceIte]
    rw [Finset.sum_eq_single (0 : BitString 1)]
    · simp [eraseGate_mat, randomGate_mat, Bool.zero_eq_false]
    · intro β _ hβ
      have hne : β 0 ≠ false := fun h0 ↦ hβ (funext fun i ↦ by fin_cases i; exact h0)
      simp [randomGate_mat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | reg_erase =>
    simp only [RGDiagram.evalTimeless, Category.id_comp]
  | reg_idemp =>
    simp only [RGDiagram.evalTimeless, Category.id_comp]
  | cut_reg_post_left =>
    simp only [RGDiagram.evalTimeless, Category.comp_id]
    rw [← FinProbVectR.leftUnitor_inv_eq_castIso]
    exact cut_rule_left
  | cut_reg_pre_left =>
    simp only [RGDiagram.evalTimeless, MonoidalCategory.id_tensorHom_id]
    have h1 : (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        𝟙 ((⟨1⟩ : FinProbVectR) ⊗ ⟨1⟩) =
        randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR) := Category.comp_id _
    rw [h1, Category.comp_id, ← FinProbVectR.leftUnitor_inv_eq_castIso]
    exact cut_rule_left

/-! ### Two-Track Glitch Semantics & Incompleteness Proof (§3.5) -/

/-- Two-track state on `n` wires: `(value, glitch) ∈ BitString n × BitString n`. -/
abbrev GlitchState (n : ℕ) : Type := BitString n × BitString n

/-- Tensor product of two-track Markov kernels. -/
noncomputable def glitchTensor {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : GlitchState n₁ → PMF (GlitchState m₁))
    (K₂ : GlitchState n₂ → PMF (GlitchState m₂)) :
    GlitchState (n₁ + n₂) → PMF (GlitchState (m₁ + m₂)) :=
  fun s ↦
    (K₁ (bitLeft s.1, bitLeft s.2)).bind fun a ↦
      (K₂ (bitRight s.1, bitRight s.2)).map fun b ↦
        (bitAppend a.1 b.1, bitAppend a.2 b.2)

/-- Lift a deterministic Boolean map `f` componentwise to both tracks `(v, g) ↦ (f v, f g)`. -/
noncomputable def glitchPure {n m : ℕ} (f : BitString n → BitString m) :
    GlitchState n → PMF (GlitchState m) :=
  fun s ↦ PMF.pure (f s.1, f s.2)

/-- Two-track random bit generator: produces `(r, 0)` where `r` is uniformly random and the
glitch track is fixed `0`. -/
noncomputable def glitchRandom : GlitchState 0 → PMF (GlitchState 1) :=
  fun _ ↦ (uniformOfFintype (BitString 1)).map fun r ↦ (r, 0)

/-- Two-track register synchronization: copies the stable value onto the glitch track
`(v, g) ↦ (v, v)`. -/
noncomputable def glitchReg : GlitchState 1 → PMF (GlitchState 1) :=
  fun s ↦ PMF.pure (s.1, s.1)

/-- Two-track glitch semantics `RGDiagram n m → (GlitchState n → PMF (GlitchState m))`. -/
noncomputable def RGDiagram.evalGlitch :
    {n m : ℕ} → RGDiagram n m → (GlitchState n → PMF (GlitchState m))
  | _, _, .id _ => PMF.pure
  | _, _, .cast h => glitchPure (bitCast h)
  | _, _, .comp d₁ d₂ => fun s ↦ (d₁.evalGlitch s).bind d₂.evalGlitch
  | _, _, .tensor d₁ d₂ => glitchTensor d₁.evalGlitch d₂.evalGlitch
  | _, _, .swap n m => glitchPure (bitSwap n m)
  | _, _, .xor => glitchPure xorFun
  | _, _, .and => glitchPure andFun
  | _, _, .falseGate => glitchPure falseFun
  | _, _, .trueGate => glitchPure trueFun
  | _, _, .dup => glitchPure dupFun
  | _, _, .erase => glitchPure eraseFun
  | _, _, .random => glitchRandom
  | _, _, .reg => glitchReg

private theorem Diagram.toRGDiagram_evalGlitch {n m : ℕ} (d : Diagram n m) :
    d.toRGDiagram.evalGlitch = glitchPure d.eval.toFun := by
  induction d with
  | id n =>
    rw [Diagram.eval_id, FinProbVect.id_toFun]
    funext ⟨v, g⟩; rfl
  | cast h =>
    rw [Diagram.eval_cast, FinProbVect.castIso_hom_toFun]; rfl
  | comp d₁ d₂ ih₁ ih₂ =>
    rw [Diagram.eval_comp, FinProbVect.comp_toFun]
    funext ⟨v, g⟩
    simp [Diagram.toRGDiagram, RGDiagram.evalGlitch, ih₁, ih₂, glitchPure]
  | tensor d₁ d₂ ih₁ ih₂ =>
    rw [Diagram.eval_tensor, FinProbVect.tensorHom_eq_toFun]
    funext ⟨v, g⟩
    simp [Diagram.toRGDiagram, RGDiagram.evalGlitch, ih₁, ih₂, glitchTensor, glitchPure,
      PMF.map, bitProdMap_apply]
  | swap n m =>
    rw [Diagram.eval_swap, FinProbVect.braiding_hom_toFun]; rfl
  | xor => rw [Diagram.eval_xor, xorGate_toFun]; rfl
  | and => rw [Diagram.eval_and, andGate_toFun]; rfl
  | falseGate => rw [Diagram.eval_falseGate, falseGate_toFun]; rfl
  | trueGate => rw [Diagram.eval_trueGate, trueGate_toFun]; rfl
  | dup => rw [Diagram.eval_dup, dupGate_toFun]; rfl
  | erase => rw [Diagram.eval_erase, eraseGate_toFun]; rfl

private theorem uniform_xor_eq_uniform (v : BitString 1) :
    (uniformOfFintype (BitString 1)).map (fun r : BitString 1 ↦ fun _ : Fin 1 ↦ r 0 ^^ v 0) =
      uniformOfFintype (BitString 1) := by
  let e : BitString 1 ≃ BitString 1 :=
    { toFun := fun r _ ↦ r 0 ^^ v 0
      invFun := fun r _ ↦ r 0 ^^ v 0
      left_inv := fun r ↦ funext fun i ↦ by fin_cases i; simp
      right_inv := fun r ↦ funext fun i ↦ by fin_cases i; simp }
  exact uniformOfFintype_map_equiv e

/-- **Soundness of `RGDiagramEq` in the two-track glitch semantics**:
every derivation in `RGDiagramEq` preserves `evalGlitch`. -/
theorem rgDiagramEq_glitch_sound {n m : ℕ} {d₁ d₂ : RGDiagram n m} (h : RGDiagramEq d₁ d₂) :
    d₁.evalGlitch = d₂.evalGlitch := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => funext s; simp [RGDiagram.evalGlitch, ih₁, ih₂]
  | tensor_congr _ _ ih₁ ih₂ => funext s; simp [RGDiagram.evalGlitch, ih₁, ih₂]
  | id_comp d => funext s; simp [RGDiagram.evalGlitch]
  | comp_id d => funext s; simp [RGDiagram.evalGlitch]
  | assoc d₁ d₂ d₃ => funext s; simp [RGDiagram.evalGlitch, PMF.bind_bind]
  | id_tensor_id n m =>
    funext ⟨v, g⟩
    simp [RGDiagram.evalGlitch, glitchTensor, PMF.map]
  | tensor_comp f₁ g₁ f₂ g₂ =>
    funext s
    simp only [RGDiagram.evalGlitch, glitchTensor, PMF.map, PMF.bind_bind, Function.comp_def,
      PMF.pure_bind, bitLeft_bitAppend, bitRight_bitAppend]
    congr 1; funext a
    rw [PMF.bind_comm]
  | cast_rfl n =>
    funext ⟨v, g⟩
    simp [RGDiagram.evalGlitch, glitchPure]
  | cast_trans h₁ h₂ =>
    funext ⟨v, g⟩
    simp [RGDiagram.evalGlitch, glitchPure]
  | @tensor_assoc n₁ m₁ n₂ m₂ n₃ m₃ d₁ d₂ d₃ =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchTensor, glitchPure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    have hL : ∀ w : BitString ((n₁ + n₂) + n₃), bitLeft (bitLeft w) =
        bitLeft (bitCast (Nat.add_assoc n₁ n₂ n₃) w) := by
      intro w; funext i; simp only [bitLeft_apply, bitCast_apply]; apply congrArg w; ext
      simp only [Fin.val_cast, Fin.val_castAdd]
    have hM : ∀ w : BitString ((n₁ + n₂) + n₃), bitRight (bitLeft w) =
        bitLeft (bitRight (bitCast (Nat.add_assoc n₁ n₂ n₃) w)) := by
      intro w; funext i; simp only [bitLeft_apply, bitRight_apply, bitCast_apply]
      apply congrArg w; ext; simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    have hR : ∀ w : BitString ((n₁ + n₂) + n₃), bitRight w =
        bitRight (bitRight (bitCast (Nat.add_assoc n₁ n₂ n₃) w)) := by
      intro w; funext i; simp only [bitRight_apply, bitCast_apply]
      apply congrArg w; ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
    rw [hL v, hL g, hM v, hM g, hR v, hR g]
    congr 1; funext a
    congr 1; funext b
    congr 1; funext c
    have hA : ∀ (x : BitString m₁) (y : BitString m₂) (z : BitString m₃),
        bitCast (Nat.add_assoc m₁ m₂ m₃) (bitAppend (bitAppend x y) z) =
          bitAppend x (bitAppend y z) := by
      intro x y z; funext i
      simp only [bitCast_apply, bitAppend_apply, Fin.val_cast]
      by_cases h1 : i.val < m₁
      · have h12 : i.val < m₁ + m₂ := by omega
        simp only [h1, h12, ↓reduceDIte]
      · by_cases h12 : i.val < m₁ + m₂
        · have h2 : i.val - m₁ < m₂ := by omega
          simp only [h1, h12, h2, ↓reduceDIte]
        · have h2 : ¬ i.val - m₁ < m₂ := by omega
          simp only [h1, h12, h2, ↓reduceDIte]
          apply congrArg z; ext; dsimp only; omega
    congr 1; exact Prod.ext (hA a.1 b.1 c.1) (hA a.2 b.2 c.2)
  | @tensor_left_unit n₁ m₁ d =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchTensor, glitchPure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    have hR : ∀ w : BitString (0 + n₁), bitRight w = bitCast (Nat.zero_add n₁) w := by
      intro w; funext i; simp only [bitRight_apply, bitCast_apply]
      apply congrArg w; ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
    rw [hR v, hR g]
    conv_rhs => rw [← PMF.bind_pure (d.evalGlitch (bitCast (Nat.zero_add n₁) v,
      bitCast (Nat.zero_add n₁) g))]
    congr 1; funext a
    congr 1; ext i
    · simp only [bitCast_apply, bitAppend_apply, Fin.val_cast]
      split_ifs <;> first | omega | rfl
    · simp only [bitCast_apply, bitAppend_apply, Fin.val_cast]
      split_ifs <;> first | omega | rfl
  | @tensor_right_unit n₁ m₁ d =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchTensor, glitchPure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    have hL : ∀ w : BitString (n₁ + 0), bitLeft w = bitCast (Nat.add_zero n₁) w := by
      intro w; funext i; simp only [bitLeft_apply, bitCast_apply]
      apply congrArg w; ext; simp only [Fin.val_cast, Fin.val_castAdd]
    rw [hL v, hL g]
    conv_rhs => rw [← PMF.bind_pure (d.evalGlitch (bitCast (Nat.add_zero n₁) v,
      bitCast (Nat.add_zero n₁) g))]
    congr 1; funext a
    congr 1; ext i
    · simp only [bitCast_apply, bitAppend_apply, Fin.val_cast]
      split_ifs <;> first | omega | rfl
    · simp only [bitCast_apply, bitAppend_apply, Fin.val_cast]
      split_ifs <;> first | omega | rfl
  | swap_swap n m =>
    funext ⟨v, g⟩
    simp [RGDiagram.evalGlitch, glitchPure]
  | swap_natural d₁ d₂ =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchTensor, glitchPure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, bitSwap_apply, bitLeft_bitAppend, bitRight_bitAppend]
    rw [PMF.bind_comm]
  | ofDiagramEq h =>
    rw [Diagram.toRGDiagram_evalGlitch, Diagram.toRGDiagram_evalGlitch, diagramEq_sound h]
  | random_erase =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchRandom, glitchPure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    have hconst : (fun r : BitString 1 ↦
        PMF.pure (eraseFun r, eraseFun (0 : BitString 1))) =
        fun _ ↦ PMF.pure (v, g) := by
      funext r
      congr 1; ext i <;> exact Fin.elim0 i
    rw [hconst, PMF.bind_const]
  | reg_erase =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchReg, glitchPure, PMF.pure_bind]
    congr 1; ext i <;> exact Fin.elim0 i
  | reg_idemp =>
    funext ⟨v, g⟩
    simp [RGDiagram.evalGlitch, glitchReg]
  | cut_reg_post_left =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchTensor, glitchPure, glitchRandom, glitchReg,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    have hL : ∀ r : BitString 1,
        xorFun (bitAppend r (bitRight (bitCast (Nat.zero_add 1).symm v))) =
          fun _ ↦ r 0 ^^ v 0 := by
      intro r; funext i; fin_cases i
      simp [xorFun_apply, bitAppend_apply, bitRight_apply]
    simp_rw [hL]
    conv_rhs =>
      rw [← uniform_xor_eq_uniform v]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  | cut_reg_pre_left =>
    funext ⟨v, g⟩
    simp only [RGDiagram.evalGlitch, glitchTensor, glitchPure, glitchRandom, glitchReg,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    have hL : ∀ r : BitString 1,
        xorFun (bitAppend r (bitRight (bitCast (Nat.zero_add 1).symm v))) =
          fun _ ↦ r 0 ^^ v 0 := by
      intro r; funext i; fin_cases i
      simp [xorFun_apply, bitAppend_apply, bitRight_apply]
    simp_rw [bitLeft_bitAppend, bitRight_bitAppend, hL]
    conv_rhs =>
      rw [← uniform_xor_eq_uniform v]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-! ### Concrete Incompleteness Witnesses & Main Theorem (§3.5) -/

/-- Unguarded masked XOR diagram `(random ⊗ id 1) ≫ xor : 1 → 1` in `RGDiagram`. -/
def rgUnguardedCutLHS : RGDiagram 1 1 :=
  (RGDiagram.cast (Nat.zero_add 1).symm).comp
    ((RGDiagram.random.tensor (RGDiagram.id 1)).comp RGDiagram.xor)

/-- Cut target diagram `erase ≫ random : 1 → 1` in `RGDiagram`. -/
def rgUnguardedCutRHS : RGDiagram 1 1 :=
  RGDiagram.erase.comp RGDiagram.random

/-- `rgUnguardedCutLHS` and `rgUnguardedCutRHS` have the exact same timeless correlation matrix
(`main.tex:510`). -/
theorem unguarded_cut_same_timeless :
    rgUnguardedCutLHS.evalTimeless = rgUnguardedCutRHS.evalTimeless := by
  simp only [rgUnguardedCutLHS, rgUnguardedCutRHS, RGDiagram.evalTimeless]
  rw [← FinProbVectR.leftUnitor_inv_eq_castIso]
  exact cut_rule_left

/-- `rgUnguardedCutLHS` and `rgUnguardedCutRHS` are NOT provably equivalent in `RGDiagramEq`
(`main.tex:509-510`). -/
theorem not_rgDiagramEq_unguarded_cut :
    ¬ RGDiagramEq rgUnguardedCutLHS rgUnguardedCutRHS := by
  intro h
  have hg := congrFun (rgDiagramEq_glitch_sound h) (fun _ ↦ false, fun _ ↦ true)
  have hev := congrArg (fun p : PMF (GlitchState 1) ↦ p (fun _ ↦ false, fun _ ↦ true)) hg
  simp only [rgUnguardedCutLHS, rgUnguardedCutRHS, RGDiagram.evalGlitch, glitchTensor,
    glitchPure, glitchRandom, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hev
  have hLHS :
      ((uniformOfFintype (BitString 1)).bind fun r ↦
        PMF.pure
          (xorFun (bitAppend r (bitRight (bitCast (Nat.zero_add 1).symm (fun _ ↦ false)))),
            xorFun (bitAppend 0 (bitRight (bitCast (Nat.zero_add 1).symm (fun _ ↦ true))))))
        (fun _ ↦ false, fun _ ↦ true) = (2 : ENNReal)⁻¹ := by
    rw [PMF.bind_apply]
    rw [tsum_eq_single (0 : BitString 1)]
    · have hp :
          (xorFun (bitAppend (0 : BitString 1)
              (bitRight (bitCast (Nat.zero_add 1).symm (fun _ ↦ false)))),
            xorFun (bitAppend (0 : BitString 1)
              (bitRight (bitCast (Nat.zero_add 1).symm (fun _ ↦ true))))) =
          (fun _ ↦ false, fun _ ↦ true) := by
        ext i <;> fin_cases i <;>
          simp [xorFun_apply, bitAppend_apply, bitRight_apply, Bool.zero_eq_false]
      rw [hp, PMF.pure_apply_self, mul_one, uniformOfFintype_apply]
      simp
    · intro r hr
      have hr1 : r 0 = true := by
        cases h0 : r 0
        · exfalso; exact hr (funext fun i ↦ by fin_cases i; exact h0)
        · rfl
      have hne :
          (fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true) ≠
          (xorFun (bitAppend r (bitRight (bitCast (Nat.zero_add 1).symm (fun _ ↦ false)))),
            xorFun (bitAppend (0 : BitString 1)
              (bitRight (bitCast (Nat.zero_add 1).symm (fun _ ↦ true))))) := by
        intro heq
        have h0 := congrFun (congrArg Prod.fst heq) 0
        simp [xorFun_apply, bitAppend_apply, bitRight_apply, hr1] at h0
      rw [PMF.pure_apply_of_ne _ _ hne, mul_zero]
  have hRHS :
      ((uniformOfFintype (BitString 1)).bind fun r ↦ PMF.pure (r, (0 : BitString 1)))
        (fun _ ↦ false, fun _ ↦ true) = 0 := by
    rw [PMF.bind_apply]
    refine (tsum_congr fun r ↦ ?_).trans tsum_zero
    have hne : (fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true) ≠ (r, (0 : BitString 1)) := by
      intro heq
      have h0 := congrFun (congrArg Prod.snd heq) 0
      simp [Bool.zero_eq_false] at h0
    rw [PMF.pure_apply_of_ne _ _ hne, mul_zero]
  rw [hLHS, hRHS] at hev
  exact ENNReal.inv_ne_zero.mpr (by norm_num) hev

/-- `RGDiagram.reg` and `RGDiagram.id 1` share the same timeless correlation matrix (`𝟙 ⟨1⟩`)
(`main.tex:510`). -/
theorem reg_same_timeless_id :
    RGDiagram.reg.evalTimeless = (RGDiagram.id 1).evalTimeless := by
  rfl

/-- `RGDiagram.reg` and `RGDiagram.id 1` are NOT provably equivalent in `RGDiagramEq`. -/
theorem not_rgDiagramEq_reg_id :
    ¬ RGDiagramEq RGDiagram.reg (RGDiagram.id 1) := by
  intro h
  have hg := congrFun (rgDiagramEq_glitch_sound h) (fun _ ↦ false, fun _ ↦ true)
  have hev := congrArg (fun p : PMF (GlitchState 1) ↦ p (fun _ ↦ false, fun _ ↦ false)) hg
  simp only [RGDiagram.evalGlitch, glitchReg, PMF.pure_apply_self] at hev
  have hne : (fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ false) ≠
      (fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true) := by
    intro heq
    have h0 := congrFun (congrArg Prod.snd heq) 0
    simp at h0
  rw [PMF.pure_apply_of_ne _ _ hne] at hev
  exact one_ne_zero hev

/-- **Incompleteness of `RGDiagramEq` with respect to timeless correlation matrices**
(`main.tex:510`): there exist two diagrams with identical timeless correlation matrices
that cannot be proven equivalent in `RGDiagramEq`. -/
theorem rgDiagramEq_timeless_not_complete :
    ∃ (d₁ d₂ : RGDiagram 1 1),
      d₁.evalTimeless = d₂.evalTimeless ∧ ¬ RGDiagramEq d₁ d₂ :=
  ⟨rgUnguardedCutLHS, rgUnguardedCutRHS,
    unguarded_cut_same_timeless, not_rgDiagramEq_unguarded_cut⟩

end Papers.arxiv_2303_00580
