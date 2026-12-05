module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05461.HornBitvectorOperators
public import Papers.arxiv_2301_05461.RealizersAndGenerators

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Hypergraph Horn Functions: Implicate Core Computation

Correctness and polynomial-time computability of the iterative implicate core algorithm
`algCore` (`\label{alg:core}`, `\label{l-IS-computation}`) from Section 5.1 of *Hypergraph Horn
Functions* (`hypergraph_horn.tex`, `arXiv:2301.05461v1`), placed
strictly inside `Papers.arxiv_2301_05461`.

## Main declarations

- **Implicate core correctness (`\label{alg:core}`, `\label{l-IS-computation}`)**:
  `isDefiniteHorn_evalHornCNF`, `coreStep_subset`, `coreStep_mono`, `coreStep_eq_self_iff`,
  `algCore_subset`, `coreStep_algCore_eq`, `algCore_mem_implicateSets`,
  `subset_algCore_of_mem_implicateSets`, `algCore_eq_implicateCoreFun`,
  `algCore_eq_max_implicateSet_subset`, `algCore_eq_self_iff`.
- **Polynomial-time computation (`\label{l-IS-computation}`)**:
  `computableInPolyTime_algCore`, `computableInPolyTime_implicateCoreFun`.
- **Concrete non-vacuity witnesses (`Fin 4`)**:
  `coreWitnessCNF`, `coreWitnessCNF_def`, `algCore_coreWitnessCNF`,
  `exists_nontrivial_algCore_fin_four`.

## Source correspondence

- `hypergraph_horn.tex`:
  - Section 5.1, `\label{alg:core}` and `\label{l-IS-computation}` (ll.598–626):
    `isDefiniteHorn_evalHornCNF`, `coreStep_subset`, `coreStep_mono`, `coreStep_eq_self_iff`,
    `algCore_subset`, `coreStep_algCore_eq`, `algCore_mem_implicateSets`,
    `subset_algCore_of_mem_implicateSets`, `algCore_eq_implicateCoreFun`,
    `algCore_eq_max_implicateSet_subset`, `algCore_eq_self_iff`,
    `computableInPolyTime_algCore`, `computableInPolyTime_implicateCoreFun`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability Finset

/-! ### 1. Implicate Core Correctness (`l-IS-computation`) -/

section CoreDefinite

variable {V : Type*} [DecidableEq V]

/-- Every Horn CNF formula defines a definite Horn Boolean function (clauses whose head already
appears in the body are vacuously satisfied). -/
theorem isDefiniteHorn_evalHornCNF (Ψ : Finset (Finset V × V)) :
    IsDefiniteHorn (evalHornCNF Ψ) := by
  refine isDefiniteHorn_iff.mpr ⟨Ψ.filter fun c ↦ c.2 ∉ c.1, fun c hc ↦ ?_, ?_⟩
  · exact (Finset.mem_filter.mp hc).2
  · ext X
    rw [Bool.eq_iff_iff, evalHornCNF_eq_true_iff, evalHornCNF_eq_true_iff]
    refine ⟨fun h c hc hsub ↦ h c (Finset.mem_filter.mp hc).1 hsub, fun h c hc hsub ↦ ?_⟩
    by_cases hmem : c.2 ∈ c.1
    · exact hsub hmem
    · exact h c (Finset.mem_filter.mpr ⟨hc, hmem⟩) hsub

end CoreDefinite

section CoreCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of `coreStep Ψ` is always contained in its input set `S`. -/
theorem coreStep_subset (Ψ : Finset (Finset V × V)) (S : Finset V) :
    coreStep Ψ S ⊆ S := fun _ hv ↦ (mem_coreStep_iff.mp hv).1

/-- `coreStep Ψ` is monotone under set inclusion. -/
theorem coreStep_mono (Ψ : Finset (Finset V × V)) {S T : Finset V} (hST : S ⊆ T) :
    coreStep Ψ S ⊆ coreStep Ψ T := by
  intro v hv
  obtain ⟨hvS, hvFC⟩ := mem_coreStep_iff.mp hv
  rw [forwardChain_eq_hornClosure] at hvFC
  refine mem_coreStep_iff.mpr ⟨hST hvS, ?_⟩
  rw [forwardChain_eq_hornClosure]
  exact hornClosure_mono (evalHornCNF Ψ) (Finset.erase_subset_erase v hST) hvFC

/-- `S` is a fixed point of `coreStep Ψ` iff `S` is an implicate set of `evalHornCNF Ψ`. -/
theorem coreStep_eq_self_iff {Ψ : Finset (Finset V × V)} {S : Finset V} :
    coreStep Ψ S = S ↔ S ∈ implicateSets (evalHornCNF Ψ) := by
  rw [mem_implicateSets_iff_forall_mem_hornClosure (isDefiniteHorn_evalHornCNF Ψ)]
  constructor
  · intro hEq v hv
    have hv' : v ∈ coreStep Ψ S := hEq.symm ▸ hv
    simpa only [forwardChain_eq_hornClosure] using (mem_coreStep_iff.mp hv').2
  · intro hall
    refine Finset.Subset.antisymm (coreStep_subset Ψ S) fun v hv ↦ ?_
    refine mem_coreStep_iff.mpr ⟨hv, ?_⟩
    rw [forwardChain_eq_hornClosure]
    exact hall v hv

private lemma iterate_coreStep_subset (Ψ : Finset (Finset V × V)) (S : Finset V) (k : ℕ) :
    (coreStep Ψ)^[k] S ⊆ S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (coreStep_subset Ψ _).trans ih

/-- `algCore Ψ S` is always contained in `S`. -/
theorem algCore_subset (Ψ : Finset (Finset V × V)) (S : Finset V) :
    algCore Ψ S ⊆ S := by
  rw [algCore_def]
  exact iterate_coreStep_subset Ψ S S.card

private lemma iterate_eq_of_eq_at {α : Type*} {f : α → α} {x : α} {i : ℕ}
    (hfix : f (f^[i] x) = f^[i] x) : ∀ d : ℕ, f^[i + d] x = f^[i] x
  | 0 => rfl
  | d + 1 => by rw [Nat.add_succ, Function.iterate_succ_apply', iterate_eq_of_eq_at hfix d, hfix]

/-- `algCore Ψ S` is a fixed point of `coreStep Ψ`. -/
@[simp]
theorem coreStep_algCore_eq (Ψ : Finset (Finset V × V)) (S : Finset V) :
    coreStep Ψ (algCore Ψ S) = algCore Ψ S := by
  rw [algCore_def]
  by_cases hex : ∃ i ≤ S.card, coreStep Ψ ((coreStep Ψ)^[i] S) = (coreStep Ψ)^[i] S
  · obtain ⟨i, hi, hfix⟩ := hex
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, iterate_eq_of_eq_at hfix d, hfix]
  · push Not at hex
    have hcard_le : ∀ k ≤ S.card + 1, ((coreStep Ψ)^[k] S).card + k ≤ S.card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hssub : (coreStep Ψ)^[k + 1] S ⊂ (coreStep Ψ)^[k] S := by
          rw [Function.iterate_succ_apply']
          exact (coreStep_subset Ψ _).ssubset_of_ne (hex k (by omega))
        have hlt : ((coreStep Ψ)^[k + 1] S).card < ((coreStep Ψ)^[k] S).card :=
          Finset.card_lt_card hssub
        have hprev := ih (by omega)
        omega
    have h1 := hcard_le (S.card + 1) le_rfl
    omega

/-- `algCore Ψ S` belongs to `implicateSets (evalHornCNF Ψ)`. -/
theorem algCore_mem_implicateSets (Ψ : Finset (Finset V × V)) (S : Finset V) :
    algCore Ψ S ∈ implicateSets (evalHornCNF Ψ) :=
  coreStep_eq_self_iff.mp (coreStep_algCore_eq Ψ S)

/-- Every implicate set `I ∈ implicateSets (evalHornCNF Ψ)` with `I ⊆ S` is contained in
`algCore Ψ S`. -/
theorem subset_algCore_of_mem_implicateSets {Ψ : Finset (Finset V × V)} {I S : Finset V}
    (hI : I ∈ implicateSets (evalHornCNF Ψ)) (hIS : I ⊆ S) :
    I ⊆ algCore Ψ S := by
  have hIfix : coreStep Ψ I = I := coreStep_eq_self_iff.mpr hI
  have hiter : ∀ k : ℕ, I ⊆ (coreStep Ψ)^[k] S := by
    intro k
    induction k with
    | zero => exact hIS
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hIfix ▸ coreStep_mono Ψ ih
  rw [algCore_def]
  exact hiter S.card

/-- **Correctness of Algorithm 1 (`l-IS-computation`)**: `algCore Ψ S` equals the implicate core
`implicateCoreFun (evalHornCNF Ψ) S`. -/
theorem algCore_eq_implicateCoreFun (Ψ : Finset (Finset V × V)) (S : Finset V) :
    algCore Ψ S = implicateCoreFun (evalHornCNF Ψ) S :=
  Finset.Subset.antisymm
    (subset_implicateCoreFun_of_mem_implicateSets (algCore_mem_implicateSets Ψ S)
      (algCore_subset Ψ S))
    (subset_algCore_of_mem_implicateSets (implicateCoreFun_mem_implicateSets _ S)
      (implicateCoreFun_subset _ S))

/-- `algCore Ψ S` is the unique maximal implicate set of `evalHornCNF Ψ` contained in `S`
(`\label{l-IS-computation}`). -/
theorem algCore_eq_max_implicateSet_subset (Ψ : Finset (Finset V × V)) (S : Finset V) :
    algCore Ψ S ∈ implicateSets (evalHornCNF Ψ) ∧
      algCore Ψ S ⊆ S ∧
      ∀ I ∈ implicateSets (evalHornCNF Ψ), I ⊆ S → I ⊆ algCore Ψ S :=
  ⟨algCore_mem_implicateSets Ψ S, algCore_subset Ψ S,
    fun _ hI hIS ↦ subset_algCore_of_mem_implicateSets hI hIS⟩

/-- `algCore Ψ S = S` iff `S ∈ implicateSets (evalHornCNF Ψ)`. -/
theorem algCore_eq_self_iff {Ψ : Finset (Finset V × V)} {S : Finset V} :
    algCore Ψ S = S ↔ S ∈ implicateSets (evalHornCNF Ψ) := by
  rw [algCore_eq_implicateCoreFun, implicateCoreFun_eq_self_iff]

end CoreCorrectness

/-! ### 2. Polynomial-Time Computation of `algCore` (`l-IS-computation`) -/

/-- Computing `algCore` on `(Φ, S)` is in polynomial time under `encodeCoreQuery`. -/
theorem computableInPolyTime_algCore :
    ComputableInPolyTime encodeCoreQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.cnf.numVars (algCore q.cnf.toFinset q.subset)) :=
  ((computableInPolyTime_coreQuery_cnf.prodMk computableInPolyTime_coreQuery_subsetVec).comp
    computableInPolyTime_algCoreVec).of_eq fun q ↦ algCoreVec_bitVec q.cnf q.subset

/-- Computing the implicate core `\IS_Ψ(S)` of a Horn CNF is in polynomial time
(`\label{l-IS-computation}`). -/
theorem computableInPolyTime_implicateCoreFun :
    ComputableInPolyTime encodeCoreQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.cnf.numVars (implicateCoreFun (evalHornCNF q.cnf.toFinset) q.subset)) :=
  computableInPolyTime_algCore.of_eq fun q ↦ by rw [algCore_eq_implicateCoreFun]

/-! ### 3. Concrete Non-Vacuity Witnesses (`Fin 4`) -/

/-- Concrete 4-variable Horn CNF witnessing a nontrivial 2-step `algCore` reduction:
`{0} → 1`, `{1} → 0`, `{0, 1, 3} → 2`. -/
def coreWitnessCNF : Finset (Finset (Fin 4) × Fin 4) :=
  {({0}, 1), ({1}, 0), ({0, 1, 3}, 2)}

/-- Definitional unfolding of `coreWitnessCNF`. -/
lemma coreWitnessCNF_def :
    coreWitnessCNF = {({0}, 1), ({1}, 0), ({0, 1, 3}, 2)} := rfl

/-- Evaluating `algCore` on `coreWitnessCNF` and `{0, 1, 2, 3}` drops `3` and `2`, stabilizing at
`{0, 1}`. -/
theorem algCore_coreWitnessCNF :
    algCore coreWitnessCNF ({0, 1, 2, 3} : Finset (Fin 4)) =
      ({0, 1} : Finset (Fin 4)) := by
  have hc01 : (({0}, 1) : Finset (Fin 4) × Fin 4) ∈ coreWitnessCNF := by
    simp [coreWitnessCNF_def]
  have hc10 : (({1}, 0) : Finset (Fin 4) × Fin 4) ∈ coreWitnessCNF := by
    simp [coreWitnessCNF_def]
  have himp01 : ({0, 1} : Finset (Fin 4)) ∈ implicateSets (evalHornCNF coreWitnessCNF) := by
    rw [← coreStep_eq_self_iff]
    refine Finset.Subset.antisymm (coreStep_subset _ _) fun v hv ↦ ?_
    refine mem_coreStep_iff.mpr ⟨hv, ?_⟩
    have hmem := mem_trueFinset_iff.mp (forwardChain_mem_trueFinset coreWitnessCNF
      (({0, 1} : Finset (Fin 4)).erase v))
    have hsub := subset_forwardChain coreWitnessCNF (({0, 1} : Finset (Fin 4)).erase v)
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · refine (evalHornCNF_eq_true_iff.mp hmem) ({1}, 0) hc10 (Finset.singleton_subset_iff.mpr ?_)
      exact hsub (by simp)
    · obtain rfl : v = 1 := Finset.mem_singleton.mp hv1
      refine (evalHornCNF_eq_true_iff.mp hmem) ({0}, 1) hc01 (Finset.singleton_subset_iff.mpr ?_)
      exact hsub (by simp)
  have htrue012 : ({0, 1, 2} : Finset (Fin 4)) ∈ trueFinset (evalHornCNF coreWitnessCNF) := by
    rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff]
    intro c hc hsub
    simp only [coreWitnessCNF_def, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · decide
    · exfalso
      have h3 := hsub (by decide : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
      exact (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) h3
  have htrue01 : ({0, 1} : Finset (Fin 4)) ∈ trueFinset (evalHornCNF coreWitnessCNF) := by
    rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff]
    intro c hc hsub
    simp only [coreWitnessCNF_def, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · decide
    · exfalso
      have h3 := hsub (by decide : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
      exact (by decide : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) h3
  have hsub_of_imp :
      ∀ I ∈ implicateSets (evalHornCNF coreWitnessCNF), I ⊆ ({0, 1} : Finset (Fin 4)) := by
    intro I hI_imp
    have h3 : (3 : Fin 4) ∉ I := by
      intro h3I
      have hmem := (mem_implicateSets_iff_forall_mem_hornClosure
        (isDefiniteHorn_evalHornCNF coreWitnessCNF)).mp hI_imp 3 h3I
      have hsub3 : I.erase 3 ⊆ ({0, 1, 2} : Finset (Fin 4)) := fun x hx ↦ by
        obtain ⟨hxne, _⟩ := Finset.mem_erase.mp hx
        fin_cases x <;> dsimp <;> first | decide | exact absurd rfl hxne
      have hcl := hornClosure_minimal htrue012 hsub3 hmem
      exact (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) hcl
    have h2 : (2 : Fin 4) ∉ I := by
      intro h2I
      have hmem := (mem_implicateSets_iff_forall_mem_hornClosure
        (isDefiniteHorn_evalHornCNF coreWitnessCNF)).mp hI_imp 2 h2I
      have hsub2 : I.erase 2 ⊆ ({0, 1} : Finset (Fin 4)) := fun x hx ↦ by
        obtain ⟨hxne, hxI⟩ := Finset.mem_erase.mp hx
        fin_cases x <;> dsimp <;> first | decide | exact absurd rfl hxne | exact absurd hxI h3
      have hcl := hornClosure_minimal htrue01 hsub2 hmem
      exact (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) hcl
    intro x hx
    fin_cases x <;> dsimp <;> first | decide | exact absurd hx h2 | exact absurd hx h3
  exact Finset.Subset.antisymm
    (hsub_of_imp _ (algCore_mem_implicateSets coreWitnessCNF _))
    (subset_algCore_of_mem_implicateSets himp01 (by simp))

/-- Non-vacuity witness for `algCore`: there exist a Horn CNF `Φ` and a subset `S` such that
`algCore Φ.toFinset S` is nonempty, strictly contained in `S`, and belongs to
`implicateSets (evalHornCNF Φ.toFinset)`. -/
theorem exists_nontrivial_algCore_fin_four :
    ∃ (Φ : FinHornCNF) (S : Finset (Fin Φ.numVars)),
      algCore Φ.toFinset S ≠ ∅ ∧
      algCore Φ.toFinset S ≠ S ∧
      algCore Φ.toFinset S ∈ implicateSets (evalHornCNF Φ.toFinset) := by
  have hΦ : (⟨4, [({0}, 1), ({1}, 0), ({0, 1, 3}, 2)]⟩ : FinHornCNF).toFinset =
      coreWitnessCNF := by
    rw [FinHornCNF.toFinset_def]
    refine Finset.ext fun (c : Finset (Fin 4) × Fin 4) ↦ ?_
    simp [coreWitnessCNF_def]
  refine ⟨⟨4, [({0}, 1), ({1}, 0), ({0, 1, 3}, 2)]⟩, ({0, 1, 2, 3} : Finset (Fin 4)), ?_, ?_, ?_⟩
  · rw [hΦ, algCore_coreWitnessCNF]
    exact Finset.Nonempty.ne_empty ⟨0, by simp⟩
  · change algCore (⟨4, [({0}, 1), ({1}, 0), ({0, 1, 3}, 2)]⟩ :
        FinHornCNF).toFinset ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3}
    rw [hΦ, algCore_coreWitnessCNF]
    intro h
    have h2 : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := h ▸ by simp
    exact (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) h2
  · rw [hΦ]
    exact algCore_mem_implicateSets coreWitnessCNF ({0, 1, 2, 3} : Finset (Fin 4))

end Papers.arxiv_2301_05461
