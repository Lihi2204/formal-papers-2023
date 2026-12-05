module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingsheng Ying, Zhicheng Zhang, "Quantum
   Recursive Programming with Quantum Case Statements", arXiv:2311.01725,
   https://arxiv.org/abs/2311.01725. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Papers.arxiv_2311_01725.QuantumArrays
import Mathlib.Tactic.Ring

/-!
# The Quantum Circuit Description Language `QC`

This module formalizes Section 3.1 ("Syntax") and Section 3.2 ("Operational semantics") of
Mingsheng Ying and Zhicheng Zhang, *Quantum Recursive Programming with Quantum Case Statements*
(`arXiv:2311.01725`).

## Main definitions

* `Papers.arxiv_2311_01725.QCircuit`, `QCircuit.qv`, `QCircuit.WellFormed`: syntax of
  quantum circuits `C ∈ QC` (basic gates `U[q̄]`, sequential composition `C₁; C₂`, and quantum
  case statements `qif[q̄] (□_{i=1}^d |ψ_i⟩ → C_i) fiq`), their quantum-variable sets `qv(C)`,
  and the coin-disjointness well-formedness condition `q̄ ∩ (⋃_i qv(C_i)) = ∅`
  (Definition 3.1, Equations (5)–(7)).
* `Papers.arxiv_2311_01725.QCConfig`, `QCStep`, `QCMultiStep`: configurations `(C, |ψ⟩)` and
  small-step operational semantics via rules `(GA)`, `(SC)`, and `(QC)`
  (Definition 3.2, Table 1).
* `Papers.arxiv_2311_01725.denoteQC`: unitary denotational semantics `⟦C⟧` over `ℋ_X`.
* `Papers.arxiv_2311_01725.QCircuitEquiv`, `QCircuitMultiEquiv`: one-step (Section 3.3,
  line 210) and multi-step operational equivalence of circuits.

## Main results

* `Papers.arxiv_2311_01725.qcMultiStep_iff_reflTransGen`,
  `qcMultiStep_iff_exists_relatesInSteps`: equivalence of `QCMultiStep` with
  `Relation.ReflTransGen (QCStep ...)` (`→*`) and step-indexed `Relation.RelatesInSteps` (`→^n`).
* `Papers.arxiv_2311_01725.qcMultiStep_iff_denoteQC`: operational adequacy and soundness,
  `(C, |φ⟩) →* (↓, |ψ⟩) ↔ |ψ⟩ = ⟦C⟧ |φ⟩` (Section 3.2).
* `Papers.arxiv_2311_01725.qcStep_deterministic`: determinism of the transition relation `→`
  on well-formed circuits.
* `Papers.arxiv_2311_01725.denoteQC_qif_eq_multiplexor`, `denoteQC_qif_blockDiag`:
  Equation (6) `⟦qif[q̄] (□_i |ψ_i⟩ → C_i) fiq⟧ = ∑_i |ψ_i⟩⟨ψ_i| ⊗ ⟦C_i⟧` and its
  block-diagonal matrix representation `diag(⟦C₁⟧, …, ⟦C_d⟧)` in the coin basis `{|ψ_i⟩}`.
* `Papers.arxiv_2311_01725.denoteQC_eq_liftSubUnitary`,
  `denoteQC_seq_comm_of_disjoint`, `denoteQC_seq_eq_tensor_of_disjoint`: locality and
  parallel-composition equivalence `C₁; C₂ ≡ C₁ ⊗ C₂ ≡ C₂; C₁` when `qv(C₁) ∩ qv(C₂) = ∅`
  (Section 3.1 (i)).
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Kronecker Matrix
open Cslib.Quantum

section QCSyntaxAndSemantics

variable {QVar QTy : Type} [DecidableEq QVar]
variable (tyOf : QVar → QTy) (B : QTy → Type)
variable [∀ τ, Fintype (B τ)] [∀ τ, DecidableEq (B τ)]

/-- Syntax of quantum circuits `C ∈ QC` (Definition 3.1, Equation (5)):
* `gate r hr U`: basic unitary gate `U[q̄]` on register `r` whose variable types match `τs`;
* `seq C₁ C₂`: sequential composition `C₁; C₂`;
* `qif r hr basis branches`: quantum case statement `qif[q̄] (□_{i=1}^d |ψ_i⟩ → C_i) fiq`
  indexed by an orthonormal basis `basis` of `ℋ_{q̄}`. -/
inductive QCircuit : Type where
  | gate {k : ℕ} {τs : Fin k → QTy} (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
      (U : Matrix.unitaryGroup (RegBasis B τs) ℂ)
  | seq (C₁ C₂ : QCircuit)
  | qif {k d : ℕ} {τs : Fin k → QTy} (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
      (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
      (branches : Fin d → QCircuit)

/-- The finite set `qv(C)` of quantum variables occurring in `C ∈ QC`
(Definition 3.1, clauses (1)–(3)). -/
@[expose] public def QCircuit.qv : QCircuit tyOf B → Finset QVar
  | .gate r _ _ => regFinset r
  | .seq C₁ C₂ => C₁.qv ∪ C₂.qv
  | .qif r _ _ branches => regFinset r ∪ Finset.univ.biUnion fun i ↦ (branches i).qv

@[simp] theorem QCircuit.qv_gate {k : ℕ} {τs : Fin k → QTy} (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (U : Matrix.unitaryGroup (RegBasis B τs) ℂ) :
    (QCircuit.gate (tyOf := tyOf) (B := B) r hr U).qv = regFinset r :=
  rfl

@[simp] theorem QCircuit.qv_seq (C₁ C₂ : QCircuit tyOf B) :
    (QCircuit.seq C₁ C₂).qv = C₁.qv ∪ C₂.qv :=
  rfl

@[simp] theorem QCircuit.qv_qif {k d : ℕ} {τs : Fin k → QTy} (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i)
    (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (branches : Fin d → QCircuit tyOf B) :
    (QCircuit.qif r hr basis branches).qv =
      regFinset r ∪ Finset.univ.biUnion fun i ↦ (branches i).qv :=
  rfl

/-- Well-formedness of a circuit `C ∈ QC`, enforcing the external-coin disjointness condition
`q̄ ∩ (⋃_{i=1}^d qv(C_i)) = ∅` at every `qif` statement (Definition 3.1, Equation (6)). -/
@[expose] public def QCircuit.WellFormed : QCircuit tyOf B → Prop
  | .gate _ _ _ => True
  | .seq C₁ C₂ => C₁.WellFormed ∧ C₂.WellFormed
  | .qif r _ _ branches =>
      (∀ i, Disjoint (regFinset r) (branches i).qv) ∧ ∀ i, (branches i).WellFormed

/-- A configuration `(C, |ψ⟩)` over variable set `X`, where `some C` is an active circuit and
`none` represents termination `↓` (Section 3.2). -/
public abbrev QCConfig (X : Finset QVar) : Type :=
  Option (QCircuit tyOf B) × QState tyOf B X

mutual

/-- One-step operational transition relation `→` for `QC` (Definition 3.2, Table 1),
mutually defined with its reflexive-transitive closure `QCMultiStep` (`→*`) used in `(QC)`. -/
inductive QCStep :
    (X : Finset QVar) → QCConfig tyOf B X → QCConfig tyOf B X → Prop where
  | ga {X : Finset QVar} {k : ℕ} {τs : Fin k → QTy}
      (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
      (U : Matrix.unitaryGroup (RegBasis B τs) ℂ) (ψ : QState tyOf B X) :
      QCStep X (some (.gate r hr U), ψ)
        (none, unitaryEquiv (liftUnitary tyOf B X r hr hsub U) ψ)
  | sc_step {X : Finset QVar} {C₁ C₁' C₂ : QCircuit tyOf B} {ψ ψ' : QState tyOf B X} :
      QCStep X (some C₁, ψ) (some C₁', ψ') →
      QCStep X (some (.seq C₁ C₂), ψ) (some (.seq C₁' C₂), ψ')
  | sc_term {X : Finset QVar} {C₁ C₂ : QCircuit tyOf B} {ψ ψ' : QState tyOf B X} :
      QCStep X (some C₁, ψ) (none, ψ') →
      QCStep X (some (.seq C₁ C₂), ψ) (some C₂, ψ')
  | qc {X : Finset QVar} {k d : ℕ} {τs : Fin k → QTy}
      (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
      (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
      (branches : Fin d → QCircuit tyOf B)
      (ψ : QState tyOf B X) (α : Fin d → ℂ)
      (θ θ' : Fin d → QState tyOf B (X \ regFinset r))
      (hdecomp : ψ = ∑ i : Fin d, α i • embedProd tyOf B X r hr hsub (basis i) (θ i))
      (hbranch : ∀ i : Fin d,
        QCMultiStep (X \ regFinset r) (some (branches i), θ i) (none, θ' i)) :
      QCStep X (some (.qif r hr basis branches), ψ)
        (none, ∑ i : Fin d, α i • embedProd tyOf B X r hr hsub (basis i) (θ' i))

/-- Reflexive-transitive closure `→*` of `QCStep` (Table 1 caption). -/
inductive QCMultiStep :
    (X : Finset QVar) → QCConfig tyOf B X → QCConfig tyOf B X → Prop where
  | refl {X : Finset QVar} (c : QCConfig tyOf B X) : QCMultiStep X c c
  | tail {X : Finset QVar} {c₁ c₂ c₃ : QCConfig tyOf B X} :
      QCMultiStep X c₁ c₂ → QCStep X c₂ c₃ → QCMultiStep X c₁ c₃

end

private theorem qcMultiStep_to_reflTransGen :
    ∀ {X : Finset QVar} {c₁ c₂ : QCConfig tyOf B X},
      QCMultiStep tyOf B X c₁ c₂ → Relation.ReflTransGen (QCStep tyOf B X) c₁ c₂
  | _, _, _, .refl _ => Relation.ReflTransGen.refl
  | _, _, _, .tail h hstep => Relation.ReflTransGen.tail (qcMultiStep_to_reflTransGen h) hstep

/-- `QCMultiStep` coincides with `Relation.ReflTransGen (QCStep ...)`. -/
theorem qcMultiStep_iff_reflTransGen (X : Finset QVar) (c₁ c₂ : QCConfig tyOf B X) :
    QCMultiStep tyOf B X c₁ c₂ ↔ Relation.ReflTransGen (QCStep tyOf B X) c₁ c₂ := by
  constructor
  · exact qcMultiStep_to_reflTransGen tyOf B
  · intro h
    induction h with
    | refl => exact QCMultiStep.refl _
    | tail _ hstep ih => exact QCMultiStep.tail ih hstep

/-- `QCMultiStep` coincides with existence of an `n`-step derivation `→^n`
(`Cslib.Foundations.Relation.RelatesInSteps`, Section 3.2 line 185). -/
theorem qcMultiStep_iff_exists_relatesInSteps (X : Finset QVar) (c₁ c₂ : QCConfig tyOf B X) :
    QCMultiStep tyOf B X c₁ c₂ ↔ ∃ n, Relation.RelatesInSteps (QCStep tyOf B X) c₁ c₂ n := by
  rw [qcMultiStep_iff_reflTransGen]
  exact ⟨Relation.ReflTransGen.relatesInSteps, fun ⟨_, hn⟩ ↦ hn.reflTransGen⟩

theorem qcMultiStep_single {X : Finset QVar} {c₁ c₂ : QCConfig tyOf B X}
    (h : QCStep tyOf B X c₁ c₂) : QCMultiStep tyOf B X c₁ c₂ :=
  QCMultiStep.tail (QCMultiStep.refl c₁) h

theorem qcMultiStep_trans {X : Finset QVar} {c₁ c₂ c₃ : QCConfig tyOf B X}
    (h₁ : QCMultiStep tyOf B X c₁ c₂) (h₂ : QCMultiStep tyOf B X c₂ c₃) :
    QCMultiStep tyOf B X c₁ c₃ := by
  rw [qcMultiStep_iff_reflTransGen] at h₁ h₂ ⊢
  exact h₁.trans h₂

theorem qcStep_none_false {X : Finset QVar} {ψ : QState tyOf B X} {c : QCConfig tyOf B X}
    (h : QCStep tyOf B X (none, ψ) c) : False := by
  cases h

theorem qcMultiStep_none_iff {X : Finset QVar} (ψ : QState tyOf B X) (c : QCConfig tyOf B X) :
    QCMultiStep tyOf B X (none, ψ) c ↔ c = (none, ψ) := by
  constructor
  · intro h
    rw [qcMultiStep_iff_reflTransGen] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact (qcStep_none_false tyOf B hstep).elim
  · rintro rfl
    exact QCMultiStep.refl _

/-- Lift a terminating multi-step execution of `C₁` into `C₁; C₂`. -/
theorem qcMultiStep_seq_of_left {X : Finset QVar} {C₁ C₂ : QCircuit tyOf B}
    {ψ ψ' : QState tyOf B X}
    (h : QCMultiStep tyOf B X (some C₁, ψ) (none, ψ')) :
    QCMultiStep tyOf B X (some (.seq C₁ C₂), ψ) (some C₂, ψ') := by
  rw [qcMultiStep_iff_reflTransGen] at h ⊢
  suffices ∀ (a b : QCConfig tyOf B X), Relation.ReflTransGen (QCStep tyOf B X) a b →
      ∀ (C₁ : QCircuit tyOf B) (ψ ψ' : QState tyOf B X),
        a = (some C₁, ψ) → b = (none, ψ') →
        Relation.ReflTransGen (QCStep tyOf B X) (some (.seq C₁ C₂), ψ) (some C₂, ψ') by
    exact this _ _ h C₁ ψ ψ' rfl rfl
  intro a b hab
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro C₁ ψ ψ' h1 h2
    have hcontra : (some C₁, ψ) = (none, ψ') := h1.symm.trans h2
    cases hcontra
  | @head a c hstep hrest ih =>
    intro C₁ ψ ψ' h1 h2
    subst h1
    rcases c with ⟨opt, ψmid⟩
    cases opt with
    | none =>
      have hmid_eq : b = (none, ψmid) :=
        (qcMultiStep_none_iff tyOf B ψmid b).mp
          ((qcMultiStep_iff_reflTransGen tyOf B X _ _).mpr hrest)
      rw [h2] at hmid_eq
      have hψ : ψ' = ψmid := congr_arg Prod.snd hmid_eq
      subst hψ
      exact Relation.ReflTransGen.single (QCStep.sc_term hstep)
    | some C₁' =>
      exact Relation.ReflTransGen.head (QCStep.sc_step hstep) (ih C₁' ψmid ψ' rfl h2)

/-- Decompose a terminating execution of `C₁; C₂` into executions of `C₁` and `C₂`. -/
theorem qcMultiStep_seq_inv {X : Finset QVar} {C₁ C₂ : QCircuit tyOf B}
    {ψ ψ' : QState tyOf B X}
    (h : QCMultiStep tyOf B X (some (.seq C₁ C₂), ψ) (none, ψ')) :
    ∃ ψ₁ : QState tyOf B X,
      QCMultiStep tyOf B X (some C₁, ψ) (none, ψ₁) ∧
      QCMultiStep tyOf B X (some C₂, ψ₁) (none, ψ') := by
  rw [qcMultiStep_iff_reflTransGen] at h
  suffices ∀ (a b : QCConfig tyOf B X), Relation.ReflTransGen (QCStep tyOf B X) a b →
      ∀ (C₁ : QCircuit tyOf B) (ψ ψ' : QState tyOf B X),
        a = (some (.seq C₁ C₂), ψ) → b = (none, ψ') →
        ∃ ψ₁ : QState tyOf B X,
          QCMultiStep tyOf B X (some C₁, ψ) (none, ψ₁) ∧
          QCMultiStep tyOf B X (some C₂, ψ₁) (none, ψ') by
    exact this _ _ h C₁ ψ ψ' rfl rfl
  intro a b hab
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro C₁ ψ ψ' h1 h2
    have hcontra : (some (QCircuit.seq C₁ C₂), ψ) = (none, ψ') := h1.symm.trans h2
    cases hcontra
  | head hstep hrest ih =>
    intro C₁ ψ ψ' h1 h2
    subst h1
    cases hstep with
    | sc_step h1step =>
      rcases ih _ _ ψ' rfl h2 with ⟨ψ₁, hC₁, hC₂⟩
      refine ⟨ψ₁, ?_, hC₂⟩
      rw [qcMultiStep_iff_reflTransGen] at hC₁ ⊢
      exact Relation.ReflTransGen.head h1step hC₁
    | sc_term h1step =>
      refine ⟨_, qcMultiStep_single tyOf B h1step, ?_⟩
      rw [h2] at hrest
      exact (qcMultiStep_iff_reflTransGen tyOf B X _ _).mpr hrest

/-- Unitary denotational semantics `⟦C⟧ ∈ unitaryGroup (QConfig X) ℂ` of a well-formed circuit
`C ∈ QC` over any variable set `X ⊇ qv(C)` (Section 3.2, Equation (6)). -/
noncomputable def denoteQC (X : Finset QVar) :
    (C : QCircuit tyOf B) → C.WellFormed → C.qv ⊆ X →
    Matrix.unitaryGroup (QConfig tyOf B X) ℂ
  | .gate r hr U, _, hsub => liftUnitary tyOf B X r hr hsub U
  | .seq C₁ C₂, ⟨h1, h2⟩, hsub =>
      denoteQC X C₂ h2 (Finset.union_subset_iff.mp hsub).2 *
        denoteQC X C₁ h1 (Finset.union_subset_iff.mp hsub).1
  | .qif r hr basis branches, ⟨hdisj, hwf⟩, hsub =>
      have hr_sub : regFinset r ⊆ X := (Finset.union_subset_iff.mp hsub).1
      have hbr_sub : ∀ i, (branches i).qv ⊆ X \ regFinset r := fun i ↦
        Finset.subset_sdiff.mpr
          ⟨Finset.Subset.trans
              (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
              (Finset.union_subset_iff.mp hsub).2,
           (hdisj i).symm⟩
      multiplexorUnitary tyOf B X r hr hr_sub basis
        (fun i ↦ denoteQC (X \ regFinset r) (branches i) (hwf i) (hbr_sub i))

/-- Denotational semantics of a basic gate `U[q̄]`. -/
theorem denoteQC_gate (X : Finset QVar) {k : ℕ} {τs : Fin k → QTy}
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
    (U : Matrix.unitaryGroup (RegBasis B τs) ℂ)
    (hC : (QCircuit.gate (tyOf := tyOf) (B := B) r hr U).WellFormed)
    (hsub : (QCircuit.gate (tyOf := tyOf) (B := B) r hr U).qv ⊆ X) :
    denoteQC tyOf B X (.gate r hr U) hC hsub =
      liftUnitary tyOf B X r hr (show regFinset r ⊆ X from hsub) U := by
  rfl

/-- Denotational semantics of sequential composition `C₁; C₂` (right-to-left unitary product). -/
theorem denoteQC_seq (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B)
    (hC : (QCircuit.seq C₁ C₂).WellFormed) (hsub : (QCircuit.seq C₁ C₂).qv ⊆ X) :
    denoteQC tyOf B X (.seq C₁ C₂) hC hsub =
      denoteQC tyOf B X C₂ hC.2 (Finset.union_subset_iff.mp hsub).2 *
        denoteQC tyOf B X C₁ hC.1 (Finset.union_subset_iff.mp hsub).1 := by
  rfl

/-- Equation (6): the denotational semantics of a quantum case statement is
the quantum multiplexor `∑_{i=1}^d |ψ_i⟩⟨ψ_i| ⊗ ⟦C_i⟧`. -/
theorem denoteQC_qif_eq_multiplexor (X : Finset QVar) {k d : ℕ} {τs : Fin k → QTy}
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
    (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (branches : Fin d → QCircuit tyOf B)
    (hC : (QCircuit.qif r hr basis branches).WellFormed)
    (hsub : (QCircuit.qif r hr basis branches).qv ⊆ X) :
    denoteQC tyOf B X (.qif r hr basis branches) hC hsub =
      multiplexorUnitary tyOf B X r hr (Finset.union_subset_iff.mp hsub).1 basis
        (fun i ↦ denoteQC tyOf B (X \ regFinset r) (branches i) (hC.2 i)
          (Finset.subset_sdiff.mpr
            ⟨Finset.Subset.trans
                (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
                (Finset.union_subset_iff.mp hsub).2,
             (hC.1 i).symm⟩)) := by
  rfl

/-- Block-diagonal matrix representation of `⟦qif[q̄] (□_i |ψ_i⟩ → C_i) fiq⟧` in the coin
orthonormal basis `{|ψ_i⟩}`: `(V_bᴴ ⊗ I) ⟦qif …⟧ (V_b ⊗ I) = diag(⟦C₁⟧, …, ⟦C_d⟧)`
(Section 3.2, line 186). -/
theorem denoteQC_qif_blockDiag (X : Finset QVar) {k d : ℕ} {τs : Fin k → QTy}
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
    (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (branches : Fin d → QCircuit tyOf B)
    (hC : (QCircuit.qif r hr basis branches).WellFormed)
    (hsub : (QCircuit.qif r hr basis branches).qv ⊆ X) :
    ((basisChangeMatrix basis)ᴴ ⊗ₖ
        (1 : Matrix (QConfig tyOf B (X \ regFinset r)) (QConfig tyOf B (X \ regFinset r)) ℂ)) *
      ((denoteQC tyOf B X (.qif r hr basis branches) hC hsub : Matrix _ _ ℂ).submatrix
        (splitConfig tyOf B X r hr (Finset.union_subset_iff.mp hsub).1).symm
        (splitConfig tyOf B X r hr (Finset.union_subset_iff.mp hsub).1).symm) *
      (basisChangeMatrix basis ⊗ₖ
        (1 : Matrix (QConfig tyOf B (X \ regFinset r)) (QConfig tyOf B (X \ regFinset r)) ℂ)) =
      blockDiagMatrix (fun i ↦
        (denoteQC tyOf B (X \ regFinset r) (branches i) (hC.2 i)
          (Finset.subset_sdiff.mpr
            ⟨Finset.Subset.trans
                (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
                (Finset.union_subset_iff.mp hsub).2,
             (hC.1 i).symm⟩) : Matrix _ _ ℂ)) := by
  have hsubmat :
      ((denoteQC tyOf B X (.qif r hr basis branches) hC hsub : Matrix _ _ ℂ).submatrix
        (splitConfig tyOf B X r hr (Finset.union_subset_iff.mp hsub).1).symm
        (splitConfig tyOf B X r hr (Finset.union_subset_iff.mp hsub).1).symm) =
      multiplexorRawMatrix tyOf B X r basis (fun i ↦
        (denoteQC tyOf B (X \ regFinset r) (branches i) (hC.2 i)
          (Finset.subset_sdiff.mpr
            ⟨Finset.Subset.trans
                (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
                (Finset.union_subset_iff.mp hsub).2,
             (hC.1 i).symm⟩) : Matrix _ _ ℂ)) := by
    ext p q
    simp [Matrix.submatrix_apply, denoteQC_qif_eq_multiplexor, multiplexorUnitary_apply]
  rw [hsubmat]
  exact multiplexorRawMatrix_blockDiag tyOf B X r basis _

/-- Operational completeness / termination: every well-formed circuit `C ∈ QC` over `X ⊇ qv(C)`
reduces `(C, |ψ⟩) →* (↓, ⟦C⟧ |ψ⟩)`. -/
theorem qcMultiStep_of_denoteQC :
    ∀ (C : QCircuit tyOf B) (X : Finset QVar) (hC : C.WellFormed) (hsub : C.qv ⊆ X)
      (ψ : QState tyOf B X),
      QCMultiStep tyOf B X (some C, ψ) (none, unitaryEquiv (denoteQC tyOf B X C hC hsub) ψ)
  | .gate r hr U, X, _, hsub, ψ =>
      qcMultiStep_single tyOf B (QCStep.ga r hr hsub U ψ)
  | .seq C₁ C₂, X, ⟨h1, h2⟩, hsub, ψ => by
      have hsub1 : C₁.qv ⊆ X := (Finset.union_subset_iff.mp hsub).1
      have hsub2 : C₂.qv ⊆ X := (Finset.union_subset_iff.mp hsub).2
      have hstep1 := qcMultiStep_of_denoteQC C₁ X h1 hsub1 ψ
      have hstep2 := qcMultiStep_of_denoteQC C₂ X h2 hsub2
        (unitaryEquiv (denoteQC tyOf B X C₁ h1 hsub1) ψ)
      have hseq := qcMultiStep_seq_of_left tyOf B (C₂ := C₂) hstep1
      have htot := qcMultiStep_trans tyOf B hseq hstep2
      simpa [denoteQC, unitaryEquiv_mul] using htot
  | .qif r hr basis branches, X, ⟨hdisj, hwf⟩, hsub, ψ => by
      have hr_sub : regFinset r ⊆ X := (Finset.union_subset_iff.mp hsub).1
      have hbr_sub : ∀ i, (branches i).qv ⊆ X \ regFinset r := fun i ↦
        Finset.subset_sdiff.mpr
          ⟨Finset.Subset.trans
              (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
              (Finset.union_subset_iff.mp hsub).2,
           (hdisj i).symm⟩
      let θ : Fin _ → QState tyOf B (X \ regFinset r) :=
        fun i ↦ sliceState tyOf B X r hr hr_sub basis ψ i
      let Us := fun i ↦ denoteQC tyOf B (X \ regFinset r) (branches i) (hwf i) (hbr_sub i)
      let θ' : Fin _ → QState tyOf B (X \ regFinset r) := fun i ↦ unitaryEquiv (Us i) (θ i)
      have hdecomp : ψ = ∑ i, (1 : ℂ) • embedProd tyOf B X r hr hr_sub (basis i) (θ i) := by
        simp only [one_smul]
        exact (sum_embedProd_sliceState tyOf B X r hr hr_sub basis ψ).symm
      have hbr : ∀ i, QCMultiStep tyOf B (X \ regFinset r)
          (some (branches i), θ i) (none, θ' i) :=
        fun i ↦ qcMultiStep_of_denoteQC (branches i) (X \ regFinset r) (hwf i) (hbr_sub i) (θ i)
      have hstep := QCStep.qc r hr hr_sub basis branches ψ (fun _ ↦ 1) θ θ' hdecomp hbr
      have hres :
          (∑ i, (1 : ℂ) • embedProd tyOf B X r hr hr_sub (basis i) (θ' i)) =
            unitaryEquiv (denoteQC tyOf B X (.qif r hr basis branches) ⟨hdisj, hwf⟩ hsub) ψ := by
        simp only [one_smul, θ', θ]
        exact (unitaryEquiv_multiplexorUnitary_apply tyOf B X r hr hr_sub basis Us ψ).symm
      rw [← hres]
      exact qcMultiStep_single tyOf B hstep

/-- Operational soundness: every terminating derivation `(C, |ψ⟩) →* (↓, |ψ'⟩)` of a well-formed
circuit produces the unique unitary image `|ψ'⟩ = ⟦C⟧ |ψ⟩`. -/
theorem denoteQC_of_qcMultiStep :
    ∀ (C : QCircuit tyOf B) (X : Finset QVar) (hC : C.WellFormed) (hsub : C.qv ⊆ X)
      (ψ ψ' : QState tyOf B X),
      QCMultiStep tyOf B X (some C, ψ) (none, ψ') →
      ψ' = unitaryEquiv (denoteQC tyOf B X C hC hsub) ψ
  | .gate r hr U, X, _, hsub, ψ, ψ', h => by
      rw [qcMultiStep_iff_reflTransGen] at h
      cases h using Relation.ReflTransGen.head_induction_on with
      | head hstep hrest _ =>
        cases hstep with
        | ga _ _ _ _ _ =>
          have hrest' := (qcMultiStep_none_iff tyOf B _ _).mp
            ((qcMultiStep_iff_reflTransGen tyOf B X _ _).mpr hrest)
          exact congr_arg Prod.snd hrest'
  | .seq C₁ C₂, X, ⟨h1, h2⟩, hsub, ψ, ψ', h => by
      have hsub1 : C₁.qv ⊆ X := (Finset.union_subset_iff.mp hsub).1
      have hsub2 : C₂.qv ⊆ X := (Finset.union_subset_iff.mp hsub).2
      rcases qcMultiStep_seq_inv tyOf B h with ⟨ψ₁, hC₁, hC₂⟩
      have hψ₁ := denoteQC_of_qcMultiStep C₁ X h1 hsub1 ψ ψ₁ hC₁
      have hψ' := denoteQC_of_qcMultiStep C₂ X h2 hsub2 ψ₁ ψ' hC₂
      rw [hψ', hψ₁]
      simp [denoteQC, unitaryEquiv_mul]
  | .qif r hr basis branches, X, ⟨hdisj, hwf⟩, hsub, ψ, ψ', h => by
      have hr_sub : regFinset r ⊆ X := (Finset.union_subset_iff.mp hsub).1
      have hbr_sub : ∀ i, (branches i).qv ⊆ X \ regFinset r := fun i ↦
        Finset.subset_sdiff.mpr
          ⟨Finset.Subset.trans
              (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
              (Finset.union_subset_iff.mp hsub).2,
           (hdisj i).symm⟩
      rw [qcMultiStep_iff_reflTransGen] at h
      cases h using Relation.ReflTransGen.head_induction_on with
      | head hstep hrest _ =>
        cases hstep with
        | qc _ _ _ _ _ _ α θ θ' hdecomp hbranch =>
          have hrest' := (qcMultiStep_none_iff tyOf B _ _).mp
            ((qcMultiStep_iff_reflTransGen tyOf B X _ _).mpr hrest)
          have hψ'_eq : ψ' = ∑ i, α i • embedProd tyOf B X r hr hr_sub (basis i) (θ' i) :=
            congr_arg Prod.snd hrest'
          let Us := fun i ↦ denoteQC tyOf B (X \ regFinset r) (branches i) (hwf i) (hbr_sub i)
          have hθ' : ∀ i, θ' i = unitaryEquiv (Us i) (θ i) :=
            fun i ↦ denoteQC_of_qcMultiStep (branches i) (X \ regFinset r) (hwf i) (hbr_sub i)
              (θ i) (θ' i) (hbranch i)
          rw [hψ'_eq, hdecomp, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, hθ' i]
          congr 1
          exact (unitaryEquiv_multiplexorUnitary_embedProd tyOf B X r hr hr_sub basis Us i
            (θ i)).symm

/-- Fundamental adequacy and soundness theorem for `QC` (Section 3.2, line 185):
`⟦C⟧ |φ⟩ = |ψ⟩ ↔ (C, |φ⟩) →* (↓, |ψ⟩)`. -/
theorem qcMultiStep_iff_denoteQC (X : Finset QVar) (C : QCircuit tyOf B)
    (hC : C.WellFormed) (hsub : C.qv ⊆ X) (φ ψ : QState tyOf B X) :
    QCMultiStep tyOf B X (some C, φ) (none, ψ) ↔
      ψ = unitaryEquiv (denoteQC tyOf B X C hC hsub) φ :=
  ⟨denoteQC_of_qcMultiStep tyOf B C X hC hsub φ ψ,
   fun h ↦ h ▸ qcMultiStep_of_denoteQC tyOf B C X hC hsub φ⟩

/-- One-step determinism of `QCStep` on well-formed circuits over `X ⊇ qv(C)`. -/
theorem qcStep_deterministic :
    ∀ (C : QCircuit tyOf B) (X : Finset QVar) (_hC : C.WellFormed) (_hsub : C.qv ⊆ X)
      (ψ : QState tyOf B X) (c₁ c₂ : QCConfig tyOf B X),
      QCStep tyOf B X (some C, ψ) c₁ →
      QCStep tyOf B X (some C, ψ) c₂ →
      c₁ = c₂
  | .gate r hr U, X, _, _, ψ, c₁, c₂, h1, h2 => by
      cases h1; cases h2; rfl
  | .seq C₁ C₂, X, ⟨h1wf, _⟩, hsub, ψ, c₁, c₂, h1, h2 => by
      have hsub1 : C₁.qv ⊆ X := (Finset.union_subset_iff.mp hsub).1
      cases h1 with
      | sc_step hs1 =>
        cases h2 with
        | sc_step hs2 =>
          have heq := qcStep_deterministic C₁ X h1wf hsub1 ψ _ _ hs1 hs2
          cases heq; rfl
        | sc_term hs2 =>
          have heq := qcStep_deterministic C₁ X h1wf hsub1 ψ _ _ hs1 hs2
          cases heq
      | sc_term hs1 =>
        cases h2 with
        | sc_step hs2 =>
          have heq := qcStep_deterministic C₁ X h1wf hsub1 ψ _ _ hs1 hs2
          cases heq
        | sc_term hs2 =>
          have heq := qcStep_deterministic C₁ X h1wf hsub1 ψ _ _ hs1 hs2
          cases heq; rfl
  | .qif r hr basis branches, X, hwf, hsub, ψ, c₁, c₂, h1, h2 => by
      have hm1 := denoteQC_of_qcMultiStep tyOf B (.qif r hr basis branches) X hwf hsub ψ
      cases h1 with
      | qc _ _ _ _ _ _ α₁ θ₁ θ₁' hd₁ hb₁ =>
        cases h2 with
        | qc _ _ _ _ _ _ α₂ θ₂ θ₂' hd₂ hb₂ =>
          have e1 := hm1 _ (qcMultiStep_single tyOf B (QCStep.qc r hr _ basis branches ψ α₁ θ₁ θ₁'
            hd₁ hb₁))
          have e2 := hm1 _ (qcMultiStep_single tyOf B (QCStep.qc r hr _ basis branches ψ α₂ θ₂ θ₂'
            hd₂ hb₂))
          rw [e1, e2]

/-- Multi-step determinism to termination for well-formed circuits. -/
theorem qcMultiStep_term_deterministic (X : Finset QVar) (C : QCircuit tyOf B)
    (hC : C.WellFormed) (hsub : C.qv ⊆ X) (ψ ψ₁ ψ₂ : QState tyOf B X)
    (h1 : QCMultiStep tyOf B X (some C, ψ) (none, ψ₁))
    (h2 : QCMultiStep tyOf B X (some C, ψ) (none, ψ₂)) :
    ψ₁ = ψ₂ := by
  rw [(qcMultiStep_iff_denoteQC tyOf B X C hC hsub ψ ψ₁).mp h1,
    (qcMultiStep_iff_denoteQC tyOf B X C hC hsub ψ ψ₂).mp h2]

/-! ### Locality and Parallel Composition Equivalence (Section 3.1 (i)) -/

/-- Denotational semantics is local: evaluating `C` over a larger variable set `X ⊇ Y ⊇ qv(C)`
equals `⟦C⟧_Y ⊗ I_{X \ Y}`. -/
theorem denoteQC_eq_liftSubUnitary :
    ∀ (C : QCircuit tyOf B) (X Y : Finset QVar) (hC : C.WellFormed)
      (hY : C.qv ⊆ Y) (hYX : Y ⊆ X),
      denoteQC tyOf B X C hC (hY.trans hYX) =
        liftSubUnitary tyOf B X Y hYX (denoteQC tyOf B Y C hC hY)
  | .gate r hr U, X, Y, hC, hY, hYX => by
      have hY' : regFinset r ⊆ Y := hY
      apply Subtype.ext
      ext y x
      change (liftUnitary tyOf B X r hr (hY'.trans hYX) U : Matrix _ _ ℂ) y x =
        (liftSubUnitary tyOf B X Y hYX (liftUnitary tyOf B Y r hr hY' U) : Matrix _ _ ℂ) y x
      rw [liftUnitary_apply, liftSubUnitary_apply, liftUnitary_apply]
      have hiff :
          (splitConfig tyOf B X r hr (hY'.trans hYX) y).2 =
              (splitConfig tyOf B X r hr (hY'.trans hYX) x).2 ↔
            (splitSubsetConfig tyOf B X Y hYX y).2 = (splitSubsetConfig tyOf B X Y hYX x).2 ∧
              (splitConfig tyOf B Y r hr hY' (splitSubsetConfig tyOf B X Y hYX y).1).2 =
                (splitConfig tyOf B Y r hr hY' (splitSubsetConfig tyOf B X Y hYX x).1).2 := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · funext q
            have hqnot : q.1 ∉ regFinset r :=
              fun hmem ↦ (Finset.mem_sdiff.mp q.2).2 (hY' hmem)
            have hmem : q.1 ∈ X \ regFinset r :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp q.2).1, hqnot⟩
            have hq := congr_fun h ⟨q.1, hmem⟩
            simpa only [splitConfig_apply_snd, splitSubsetConfig_apply_snd] using hq
          · funext q
            have hmem : q.1 ∈ X \ regFinset r :=
              Finset.mem_sdiff.mpr ⟨hYX (Finset.mem_sdiff.mp q.2).1, (Finset.mem_sdiff.mp q.2).2⟩
            have hq := congr_fun h ⟨q.1, hmem⟩
            simpa only [splitConfig_apply_snd, splitSubsetConfig_apply_fst] using hq
        · rintro ⟨h1, h2⟩
          funext q
          by_cases hqY : q.1 ∈ Y
          · have hmem : q.1 ∈ Y \ regFinset r :=
              Finset.mem_sdiff.mpr ⟨hqY, (Finset.mem_sdiff.mp q.2).2⟩
            have hq := congr_fun h2 ⟨q.1, hmem⟩
            simpa only [splitConfig_apply_snd, splitSubsetConfig_apply_fst] using hq
          · have hmem : q.1 ∈ X \ Y :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp q.2).1, hqY⟩
            have hq := congr_fun h1 ⟨q.1, hmem⟩
            simpa only [splitConfig_apply_snd, splitSubsetConfig_apply_snd] using hq
      have hfsteq :
          (splitConfig tyOf B X r hr (hY'.trans hYX) y).1 =
            (splitConfig tyOf B Y r hr hY' (splitSubsetConfig tyOf B X Y hYX y).1).1 ∧
          (splitConfig tyOf B X r hr (hY'.trans hYX) x).1 =
            (splitConfig tyOf B Y r hr hY' (splitSubsetConfig tyOf B X Y hYX x).1).1 := by
        constructor <;> funext i <;>
          simp only [splitConfig_apply_fst, splitSubsetConfig_apply_fst]
      by_cases hcond :
          (splitConfig tyOf B X r hr (hY'.trans hYX) y).2 =
            (splitConfig tyOf B X r hr (hY'.trans hYX) x).2
      · rcases hiff.mp hcond with ⟨hc1, hc2⟩
        simp only [hcond, hc1, hc2, ↓reduceIte, hfsteq.1, hfsteq.2]
      · simp only [hcond, ↓reduceIte]
        by_cases hc1 :
            (splitSubsetConfig tyOf B X Y hYX y).2 = (splitSubsetConfig tyOf B X Y hYX x).2
        · have hc2 :
              (splitConfig tyOf B Y r hr hY' (splitSubsetConfig tyOf B X Y hYX y).1).2 ≠
                (splitConfig tyOf B Y r hr hY' (splitSubsetConfig tyOf B X Y hYX x).1).2 :=
            fun h2 ↦ hcond (hiff.mpr ⟨hc1, h2⟩)
          simp [hc1, hc2]
        · simp [hc1]
  | .seq C₁ C₂, X, Y, hC, hY, hYX => by
      have h1 : C₁.WellFormed := hC.1
      have h2 : C₂.WellFormed := hC.2
      have hY1 : C₁.qv ⊆ Y := (Finset.union_subset_iff.mp hY).1
      have hY2 : C₂.qv ⊆ Y := (Finset.union_subset_iff.mp hY).2
      change denoteQC tyOf B X C₂ h2 (hY2.trans hYX) *
          denoteQC tyOf B X C₁ h1 (hY1.trans hYX) =
        liftSubUnitary tyOf B X Y hYX
          (denoteQC tyOf B Y C₂ h2 hY2 * denoteQC tyOf B Y C₁ h1 hY1)
      rw [liftSubUnitary_mul,
        denoteQC_eq_liftSubUnitary C₁ X Y h1 hY1 hYX,
        denoteQC_eq_liftSubUnitary C₂ X Y h2 hY2 hYX]
  | .qif r hr basis branches, X, Y, hC, hY, hYX => by
      have hdisj : ∀ i, Disjoint (regFinset r) (branches i).qv := hC.1
      have hwf : ∀ i, (branches i).WellFormed := hC.2
      have hrY : regFinset r ⊆ Y := (Finset.union_subset_iff.mp hY).1
      have hbrY : ∀ i, (branches i).qv ⊆ Y \ regFinset r := fun i ↦
        Finset.subset_sdiff.mpr
          ⟨Finset.Subset.trans
              (Finset.subset_biUnion_of_mem (fun i ↦ (branches i).qv) (Finset.mem_univ i))
              (Finset.union_subset_iff.mp hY).2,
           (hdisj i).symm⟩
      have hYX_sdiff : Y \ regFinset r ⊆ X \ regFinset r := Finset.sdiff_subset_sdiff hYX le_rfl
      have hbrIH : ∀ i,
          denoteQC tyOf B (X \ regFinset r) (branches i) (hwf i)
              ((hbrY i).trans hYX_sdiff) =
            liftSubUnitary tyOf B (X \ regFinset r) (Y \ regFinset r) hYX_sdiff
              (denoteQC tyOf B (Y \ regFinset r) (branches i) (hwf i) (hbrY i)) :=
        fun i ↦ denoteQC_eq_liftSubUnitary (branches i) (X \ regFinset r) (Y \ regFinset r)
          (hwf i) (hbrY i) hYX_sdiff
      apply Subtype.ext
      ext y x
      rw [denoteQC_qif_eq_multiplexor, multiplexorUnitary_apply, liftSubUnitary_apply,
        denoteQC_qif_eq_multiplexor, multiplexorUnitary_apply,
        multiplexorRawMatrix_apply, multiplexorRawMatrix_apply]
      have hrest_iff :
          (splitSubsetConfig tyOf B (X \ regFinset r) (Y \ regFinset r) hYX_sdiff
              (splitConfig tyOf B X r hr (hrY.trans hYX) y).2).2 =
            (splitSubsetConfig tyOf B (X \ regFinset r) (Y \ regFinset r) hYX_sdiff
              (splitConfig tyOf B X r hr (hrY.trans hYX) x).2).2 ↔
            (splitSubsetConfig tyOf B X Y hYX y).2 = (splitSubsetConfig tyOf B X Y hYX x).2 := by
        constructor
        · intro h
          funext q
          have hqnot : q.1 ∉ regFinset r := fun hmem ↦ (Finset.mem_sdiff.mp q.2).2 (hrY hmem)
          have hmem : q.1 ∈ (X \ regFinset r) \ (Y \ regFinset r) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp q.2).1, hqnot⟩,
              fun hm ↦ (Finset.mem_sdiff.mp q.2).2 (Finset.mem_sdiff.mp hm).1⟩
          have hq := congr_fun h ⟨q.1, hmem⟩
          simpa only [splitSubsetConfig_apply_snd, splitConfig_apply_snd] using hq
        · intro h
          funext q
          have hq1 : q.1 ∈ X := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp q.2).1).1
          have hqnotR : q.1 ∉ regFinset r := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp q.2).1).2
          have hqnotY : q.1 ∉ Y := fun hmem ↦
            (Finset.mem_sdiff.mp q.2).2 (Finset.mem_sdiff.mpr ⟨hmem, hqnotR⟩)
          have hq := congr_fun h ⟨q.1, Finset.mem_sdiff.mpr ⟨hq1, hqnotY⟩⟩
          simpa only [splitSubsetConfig_apply_snd, splitConfig_apply_snd] using hq
      have hfsteq :
          (splitConfig tyOf B X r hr (hrY.trans hYX) y).1 =
            (splitConfig tyOf B Y r hr hrY (splitSubsetConfig tyOf B X Y hYX y).1).1 ∧
          (splitConfig tyOf B X r hr (hrY.trans hYX) x).1 =
            (splitConfig tyOf B Y r hr hrY (splitSubsetConfig tyOf B X Y hYX x).1).1 := by
        constructor <;> funext i <;>
          simp only [splitConfig_apply_fst, splitSubsetConfig_apply_fst]
      have hsndeq :
          (splitSubsetConfig tyOf B (X \ regFinset r) (Y \ regFinset r) hYX_sdiff
              (splitConfig tyOf B X r hr (hrY.trans hYX) y).2).1 =
            (splitConfig tyOf B Y r hr hrY (splitSubsetConfig tyOf B X Y hYX y).1).2 ∧
          (splitSubsetConfig tyOf B (X \ regFinset r) (Y \ regFinset r) hYX_sdiff
              (splitConfig tyOf B X r hr (hrY.trans hYX) x).2).1 =
            (splitConfig tyOf B Y r hr hrY (splitSubsetConfig tyOf B X Y hYX x).1).2 := by
        constructor <;> funext q <;>
          simp only [splitSubsetConfig_apply_fst, splitConfig_apply_snd]
      by_cases hcond :
          (splitSubsetConfig tyOf B X Y hYX y).2 = (splitSubsetConfig tyOf B X Y hYX x).2
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmat := congr_arg Subtype.val (hbrIH i)
        rw [hmat, liftSubUnitary_apply,
          ite_eq_left_iff.mpr (fun h ↦ (h (hrest_iff.mpr hcond)).elim),
          hfsteq.1, hfsteq.2, hsndeq.1, hsndeq.2]
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmat := congr_arg Subtype.val (hbrIH i)
        rw [hmat, liftSubUnitary_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hcond (hrest_iff.mp h)).elim), mul_zero]

/-- Section 3.1 (i): if `C₁` and `C₂` use disjoint quantum variables (`qv(C₁) ∩ qv(C₂) = ∅`),
then `C₁; C₂` has the same unitary semantics as the parallel composition `⟦C₁⟧ ⊗ ⟦C₂⟧ ⊗ I`. -/
theorem denoteQC_seq_eq_tensor_of_disjoint (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B)
    (h1 : C₁.WellFormed) (h2 : C₂.WellFormed)
    (hsub1 : C₁.qv ⊆ X) (hsub2 : C₂.qv ⊆ X) (hdisj : Disjoint C₁.qv C₂.qv)
    (y x : QConfig tyOf B X) :
    (denoteQC tyOf B X (.seq C₁ C₂) ⟨h1, h2⟩ (Finset.union_subset hsub1 hsub2) : Matrix _ _ ℂ)
        y x =
      if ∀ q : X, q.1 ∉ C₁.qv → q.1 ∉ C₂.qv → y q = x q then
        (denoteQC tyOf B C₁.qv C₁ h1 le_rfl : Matrix _ _ ℂ)
            (fun q : C₁.qv ↦ y ⟨q.1, hsub1 q.2⟩) (fun q : C₁.qv ↦ x ⟨q.1, hsub1 q.2⟩) *
          (denoteQC tyOf B C₂.qv C₂ h2 le_rfl : Matrix _ _ ℂ)
            (fun q : C₂.qv ↦ y ⟨q.1, hsub2 q.2⟩) (fun q : C₂.qv ↦ x ⟨q.1, hsub2 q.2⟩)
      else 0 := by
  have heq : denoteQC tyOf B X (.seq C₁ C₂) ⟨h1, h2⟩ (Finset.union_subset hsub1 hsub2) =
      liftSubUnitary tyOf B X C₂.qv hsub2 (denoteQC tyOf B C₂.qv C₂ h2 le_rfl) *
        liftSubUnitary tyOf B X C₁.qv hsub1 (denoteQC tyOf B C₁.qv C₁ h1 le_rfl) := by
    have hseq : denoteQC tyOf B X (.seq C₁ C₂) ⟨h1, h2⟩ (Finset.union_subset hsub1 hsub2) =
        denoteQC tyOf B X C₂ h2 hsub2 * denoteQC tyOf B X C₁ h1 hsub1 := rfl
    rw [hseq,
      denoteQC_eq_liftSubUnitary tyOf B C₁ X C₁.qv h1 le_rfl hsub1,
      denoteQC_eq_liftSubUnitary tyOf B C₂ X C₂.qv h2 le_rfl hsub2]
  rw [heq]
  exact liftSubUnitary_mul_of_disjoint tyOf B X C₁.qv C₂.qv hsub1 hsub2 hdisj _ _ y x

/-- Section 3.1 (i): disjoint circuits commute under sequential composition:
`⟦C₁; C₂⟧ = ⟦C₂; C₁⟧` whenever `qv(C₁) ∩ qv(C₂) = ∅`. -/
theorem denoteQC_seq_comm_of_disjoint (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B)
    (h1 : C₁.WellFormed) (h2 : C₂.WellFormed)
    (hsub1 : C₁.qv ⊆ X) (hsub2 : C₂.qv ⊆ X) (hdisj : Disjoint C₁.qv C₂.qv) :
    denoteQC tyOf B X (.seq C₁ C₂) ⟨h1, h2⟩ (Finset.union_subset hsub1 hsub2) =
      denoteQC tyOf B X (.seq C₂ C₁) ⟨h2, h1⟩ (Finset.union_subset hsub2 hsub1) := by
  have h12 : denoteQC tyOf B X (.seq C₁ C₂) ⟨h1, h2⟩ (Finset.union_subset hsub1 hsub2) =
      denoteQC tyOf B X C₂ h2 hsub2 * denoteQC tyOf B X C₁ h1 hsub1 := rfl
  have h21 : denoteQC tyOf B X (.seq C₂ C₁) ⟨h2, h1⟩ (Finset.union_subset hsub2 hsub1) =
      denoteQC tyOf B X C₁ h1 hsub1 * denoteQC tyOf B X C₂ h2 hsub2 := rfl
  rw [h12, h21,
    denoteQC_eq_liftSubUnitary tyOf B C₁ X C₁.qv h1 le_rfl hsub1,
    denoteQC_eq_liftSubUnitary tyOf B C₂ X C₂.qv h2 le_rfl hsub2]
  exact liftSubUnitary_comm_of_disjoint tyOf B X C₁.qv C₂.qv hsub1 hsub2 hdisj _ _

/-! ### Circuit Equivalence (Section 3.3, line 210) -/

/-- One-step operational equivalence of `QC` circuits over `X` (Section 3.3, line 210):
`(C₁, |ψ⟩) → (↓, |ψ'⟩) ↔ (C₂, |ψ⟩) → (↓, |ψ'⟩)` for all `|ψ⟩, |ψ'⟩`. -/
def QCircuitEquiv (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B) : Prop :=
  ∀ ψ ψ' : QState tyOf B X,
    QCStep tyOf B X (some C₁, ψ) (none, ψ') ↔ QCStep tyOf B X (some C₂, ψ) (none, ψ')

theorem qCircuitEquiv_iff (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B) :
    QCircuitEquiv tyOf B X C₁ C₂ ↔
      ∀ ψ ψ' : QState tyOf B X,
        QCStep tyOf B X (some C₁, ψ) (none, ψ') ↔ QCStep tyOf B X (some C₂, ψ) (none, ψ') :=
  Iff.rfl

/-- Multi-step operational equivalence of `QC` circuits over `X`:
`(C₁, |ψ⟩) →* (↓, |ψ'⟩) ↔ (C₂, |ψ⟩) →* (↓, |ψ'⟩)` for all `|ψ⟩, |ψ'⟩`. -/
def QCircuitMultiEquiv (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B) : Prop :=
  ∀ ψ ψ' : QState tyOf B X,
    QCMultiStep tyOf B X (some C₁, ψ) (none, ψ') ↔
      QCMultiStep tyOf B X (some C₂, ψ) (none, ψ')

theorem qCircuitMultiEquiv_iff (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B) :
    QCircuitMultiEquiv tyOf B X C₁ C₂ ↔
      ∀ ψ ψ' : QState tyOf B X,
        QCMultiStep tyOf B X (some C₁, ψ) (none, ψ') ↔
          QCMultiStep tyOf B X (some C₂, ψ) (none, ψ') :=
  Iff.rfl

/-- Two well-formed circuits are multi-step equivalent iff they have the same unitary
denotational semantics. -/
theorem qCircuitMultiEquiv_iff_denoteQC (X : Finset QVar) (C₁ C₂ : QCircuit tyOf B)
    (h1 : C₁.WellFormed) (h2 : C₂.WellFormed) (hs1 : C₁.qv ⊆ X) (hs2 : C₂.qv ⊆ X) :
    QCircuitMultiEquiv tyOf B X C₁ C₂ ↔
      denoteQC tyOf B X C₁ h1 hs1 = denoteQC tyOf B X C₂ h2 hs2 := by
  constructor
  · intro heq
    apply Subtype.ext
    ext y x
    have hstep := (heq (ket x) (unitaryEquiv (denoteQC tyOf B X C₁ h1 hs1) (ket x))).mp
      (qcMultiStep_of_denoteQC tyOf B C₁ X h1 hs1 (ket x))
    have hval := denoteQC_of_qcMultiStep tyOf B C₂ X h2 hs2 (ket x) _ hstep
    have hcoord := congr_arg (fun v : QState tyOf B X ↦ v.ofLp y) hval
    simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using hcoord
  · intro heq ψ ψ'
    rw [qcMultiStep_iff_denoteQC tyOf B X C₁ h1 hs1,
      qcMultiStep_iff_denoteQC tyOf B X C₂ h2 hs2, heq]

/-- For quantum case statements, one-step operational termination coincides with multi-step
operational termination (so `QCircuitEquiv` and `QCircuitMultiEquiv` agree on `qif` circuits). -/
theorem qcStep_qif_iff_multiStep (X : Finset QVar) {k d : ℕ} {τs : Fin k → QTy}
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
    (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (branches : Fin d → QCircuit tyOf B) (ψ ψ' : QState tyOf B X) :
    QCStep tyOf B X (some (.qif r hr basis branches), ψ) (none, ψ') ↔
      QCMultiStep tyOf B X (some (.qif r hr basis branches), ψ) (none, ψ') := by
  constructor
  · exact qcMultiStep_single tyOf B
  · intro h
    rw [qcMultiStep_iff_reflTransGen] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest _ =>
      cases hstep with
      | qc _ _ hsub _ _ _ α θ θ' hdecomp hbranch =>
        have hrest' := (qcMultiStep_none_iff tyOf B _ _).mp
          ((qcMultiStep_iff_reflTransGen tyOf B X _ _).mpr hrest)
        have hψ' : ψ' = ∑ i, α i • embedProd tyOf B X r hr hsub (basis i) (θ' i) :=
          congr_arg Prod.snd hrest'
        rw [hψ']
        exact QCStep.qc r hr hsub basis branches ψ α θ θ' hdecomp hbranch

end QCSyntaxAndSemantics

end Papers.arxiv_2311_01725
