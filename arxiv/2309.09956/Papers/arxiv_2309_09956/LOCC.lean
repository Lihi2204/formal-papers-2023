module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.GraphStates

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-round LOCC and CLOCC protocols on multi-qubit states

Formalizes finite-round single-qubit-per-party LOCC protocols (`LOCCProtocol`), Clifford+Pauli
LOCC protocols (`CLOCCProtocol`), density-matrix semantics, product Kraus decompositions, Pauli
measurements on graph states, vertex deletion via CLOCC, and CLOCC branch tracking through vertex-
minors for Nathan Claudet, Mehdi Mhalla, and Simon Perdrix, *Small $k$-pairable states*
(`arXiv:2309.09956`, Sections 2, 3, 4, 5, and 6).

## Main definitions

* `Papers.arxiv_2309_09956.LOCCProtocol`: inductive finite-round LOCC protocol tree with
  arbitrary finite-outcome single-qubit quantum instruments and adaptive classical broadcast
  (`main.tex:124`).
* `Papers.arxiv_2309_09956.CLOCCProtocol`: inductive finite-round CLOCC protocol tree using only
  single-qubit Clifford gates, single-qubit Pauli measurements, and adaptive classical broadcast
  (`main.tex:99, 124`).
* `Papers.arxiv_2309_09956.CanTransformLOCC`, `Papers.arxiv_2309_09956.CanTransformCLOCC`:
  exact deterministic transformability of a density matrix `ρ` to a pure state `|φ⟩`.
* `Papers.arxiv_2309_09956.deleteVertex`: vertex deletion `G \ u` realized by isolating `u`.

## Main results

* `Papers.arxiv_2309_09956.LOCCProtocol.exists_product_kraus_mulVec_eq_smul`: every LOCC
  protocol mapping `|ψ⟩⟨ψ|` to a normalized pure state `|φ⟩⟨φ|` admits a product Kraus operator
  `M = ⊗_v M_v` with `M |ψ⟩ = c |φ⟩` and `c ≠ 0` (`main.tex:241`).
* `Papers.arxiv_2309_09956.canTransformCLOCC_of_isVertexMinorOn`: if `H` is a vertex-minor of
  `G` on `K`, then `|G⟩` can be transformed into `|extendByIsolated K H⟩` by a CLOCC protocol
  (`main.tex:289`).
* `Papers.arxiv_2309_09956.exists_vertexMinor_branch_of_canTransformCLOCC_graphState`: any
  CLOCC protocol mapping `|G⟩` to a normalized pure state `|φ⟩` has a nonzero branch reaching
  `C |G'⟩` where `G'` is a vertex-minor of `G` (up to isolated vertices) and `C` is local
  Clifford.
-/

public section

namespace Papers.arxiv_2309_09956

open Matrix Finset Cslib.Quantum SimpleGraph
open scoped ComplexOrder

section LOCCDefinitions

/-- A finite-round single-qubit-per-party LOCC protocol on qubit register `V`: either halt
(`done`), or party `u : V` applies a finite-outcome single-qubit quantum instrument
`{E_i}_{i : Fin m}` satisfying `∑_i E_iᴴ E_i = 1`, broadcasts outcome `i`, and all parties
continue adaptively with `next i` (`main.tex:124`). -/
inductive LOCCProtocol (V : Type*) : Type _
  | done
  | step (u : V) (m : ℕ) (E : Fin m → Matrix Bool Bool ℂ)
      (hE : ∑ i : Fin m, (E i)ᴴ * E i = 1)
      (next : Fin m → LOCCProtocol V)

/-- A finite-round single-qubit-per-party CLOCC protocol on qubit register `V`: single-qubit
Clifford unitaries, single-qubit Pauli measurements with classical broadcast, and adaptive
continuation (`main.tex:99, 124`). -/
inductive CLOCCProtocol (V : Type*) : Type _
  | done
  | clifford (u : V) (U : Matrix Bool Bool ℂ) (hU : IsSingleQubitClifford U)
      (next : CLOCCProtocol V)
  | measure (u : V) (a : PauliAxis) (next : Bool → CLOCCProtocol V)

/-- Sequential composition of two `LOCCProtocol`s. -/
def LOCCProtocol.seq {V : Type*} : LOCCProtocol V → LOCCProtocol V → LOCCProtocol V
  | .done, Q => Q
  | .step u m E hE next, Q => .step u m E hE fun i => (next i).seq Q

/-- Sequential composition of two `CLOCCProtocol`s. -/
def CLOCCProtocol.seq {V : Type*} : CLOCCProtocol V → CLOCCProtocol V → CLOCCProtocol V
  | .done, Q => Q
  | .clifford u U hU next, Q => .clifford u U hU (next.seq Q)
  | .measure u a next, Q => .measure u a fun b => (next b).seq Q

/-- Embedding of a `CLOCCProtocol` as a `LOCCProtocol`. -/
noncomputable def CLOCCProtocol.toLOCC {V : Type*} : CLOCCProtocol V → LOCCProtocol V
  | .done => .done
  | .clifford u U hU next =>
      .step u 1 (fun _ => U) (by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup)
        (fun _ => next.toLOCC)
  | .measure u a next =>
      .step u 2 (fun i => a.proj (i == 1))
        (by
          rw [Fin.sum_univ_two]
          have h0 : (a.proj false)ᴴ * a.proj false = a.proj false := by
            rw [(a.proj_isHermitian false).eq, a.proj_mul_self]
          have h1 : (a.proj true)ᴴ * a.proj true = a.proj true := by
            rw [(a.proj_isHermitian true).eq, a.proj_mul_self]
          simpa [h0, h1] using a.proj_add_proj)
        (fun i => (next (i == 1)).toLOCC)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Density-matrix semantics of a `LOCCProtocol` acting on `Matrix (V → Bool) (V → Bool) ℂ`. -/
noncomputable def LOCCProtocol.eval :
    LOCCProtocol V → Matrix (V → Bool) (V → Bool) ℂ → Matrix (V → Bool) (V → Bool) ℂ
  | .done, ρ => ρ
  | .step u _ E _ next, ρ =>
      ∑ i, (next i).eval (localOp u (E i) * ρ * (localOp u (E i))ᴴ)

/-- Density-matrix semantics of a `CLOCCProtocol`. -/
noncomputable def CLOCCProtocol.eval (P : CLOCCProtocol V)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  P.toLOCC.eval ρ

theorem LOCCProtocol.eval_seq (P Q : LOCCProtocol V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (P.seq Q).eval ρ = Q.eval (P.eval ρ) := by
  induction P generalizing ρ with
  | done => rfl
  | step u m E hE next ih =>
    simp only [LOCCProtocol.seq, LOCCProtocol.eval]
    have hadd : ∀ (R : LOCCProtocol V) (s : Finset (Fin m))
        (f : Fin m → Matrix (V → Bool) (V → Bool) ℂ),
        R.eval (∑ i ∈ s, f i) = ∑ i ∈ s, R.eval (f i) := by
      intro R
      induction R with
      | done => intro s f; rfl
      | step v k F hF nextR ihR =>
        intro s f
        simp only [LOCCProtocol.eval]
        have hlin : ∀ j : Fin k,
            localOp v (F j) * (∑ i ∈ s, f i) * (localOp v (F j))ᴴ =
              ∑ i ∈ s, localOp v (F j) * f i * (localOp v (F j))ᴴ := fun j => by
          rw [Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [hlin, ihR]
        exact Finset.sum_comm
    rw [hadd]
    exact Finset.sum_congr rfl fun i _ => ih i _

omit [Fintype V] [DecidableEq V] in
theorem CLOCCProtocol.toLOCC_seq (P Q : CLOCCProtocol V) :
    (P.seq Q).toLOCC = P.toLOCC.seq Q.toLOCC := by
  induction P with
  | done => rfl
  | clifford u U hU next ih =>
    simp only [CLOCCProtocol.seq, CLOCCProtocol.toLOCC, LOCCProtocol.seq, ih]
  | measure u a next ih =>
    simp only [CLOCCProtocol.seq, CLOCCProtocol.toLOCC, LOCCProtocol.seq, ih]

theorem CLOCCProtocol.eval_done (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (CLOCCProtocol.done : CLOCCProtocol V).eval ρ = ρ := by rfl

theorem CLOCCProtocol.eval_seq (P Q : CLOCCProtocol V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (P.seq Q).eval ρ = Q.eval (P.eval ρ) := by
  rw [CLOCCProtocol.eval, CLOCCProtocol.toLOCC_seq, LOCCProtocol.eval_seq]; rfl

theorem CLOCCProtocol.eval_clifford (u : V) (U : Matrix Bool Bool ℂ)
    (hU : IsSingleQubitClifford U) (next : CLOCCProtocol V)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (CLOCCProtocol.clifford u U hU next).eval ρ =
      next.eval (localOp u U * ρ * (localOp u U)ᴴ) := by
  simp [CLOCCProtocol.eval, CLOCCProtocol.toLOCC, LOCCProtocol.eval]

theorem CLOCCProtocol.eval_measure (u : V) (a : PauliAxis) (next : Bool → CLOCCProtocol V)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (CLOCCProtocol.measure u a next).eval ρ =
      (next false).eval (localOp u (a.proj false) * ρ * (localOp u (a.proj false))ᴴ) +
      (next true).eval (localOp u (a.proj true) * ρ * (localOp u (a.proj true))ᴴ) := by
  simp [CLOCCProtocol.eval, CLOCCProtocol.toLOCC, LOCCProtocol.eval, Fin.sum_univ_two]

/-- Apply a local Clifford `U_v` on every qubit `v` listed in `l`. -/
def CLOCCProtocol.applyLocalCliffordList (U : V → Matrix Bool Bool ℂ)
    (hU : ∀ v, IsSingleQubitClifford (U v)) : List V → CLOCCProtocol V
  | [] => .done
  | u :: t => .clifford u (U u) (hU u) (CLOCCProtocol.applyLocalCliffordList U hU t)

/-- Apply a local Clifford `⊗_{v ∈ V} U_v` via a CLOCC protocol. -/
noncomputable def CLOCCProtocol.applyLocalClifford (U : V → Matrix Bool Bool ℂ)
    (hU : ∀ v, IsSingleQubitClifford (U v)) : CLOCCProtocol V :=
  CLOCCProtocol.applyLocalCliffordList U hU Finset.univ.toList

theorem CLOCCProtocol.eval_applyLocalClifford (U : V → Matrix Bool Bool ℂ)
    (hU : ∀ v, IsSingleQubitClifford (U v)) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (CLOCCProtocol.applyLocalClifford U hU).eval ρ = tensorOp U * ρ * (tensorOp U)ᴴ := by
  have hrec : ∀ (l : List V), l.Nodup →
      ∀ (σ : Matrix (V → Bool) (V → Bool) ℂ),
        (CLOCCProtocol.applyLocalCliffordList U hU l).eval σ =
          tensorOp (fun v => if v ∈ l then U v else 1) * σ *
            (tensorOp (fun v => if v ∈ l then U v else 1))ᴴ := by
    intro l
    induction l with
    | nil =>
      intro _ σ
      simp [CLOCCProtocol.applyLocalCliffordList, CLOCCProtocol.eval, CLOCCProtocol.toLOCC,
        LOCCProtocol.eval, tensorOp_one]
    | cons a t ih =>
      intro hnd σ
      rw [List.nodup_cons] at hnd
      obtain ⟨hat, hnd_t⟩ := hnd
      rw [CLOCCProtocol.applyLocalCliffordList, CLOCCProtocol.eval_clifford, ih hnd_t]
      have hmul : tensorOp (fun v => if v ∈ a :: t then U v else 1) =
          tensorOp (fun v => if v ∈ t then U v else 1) * localOp a (U a) := by
        rw [localOp_eq_tensorOp, tensorOp_mul]
        congr 1; funext v
        by_cases hva : v = a
        · subst hva; simp [hat]
        · simp [hva]
      rw [hmul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  rw [CLOCCProtocol.applyLocalClifford, hrec _ (Finset.nodup_toList _)]
  have hUeq : (fun v => if v ∈ Finset.univ.toList then U v else 1) = U := by
    funext v; simp
  rw [hUeq]

theorem CLOCCProtocol.eval_toLOCC (P : CLOCCProtocol V)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    P.toLOCC.eval ρ = P.eval ρ := by rfl

/-- A density matrix `ρ` can be transformed into a pure state `|φ⟩` by a LOCC protocol. -/
def CanTransformLOCC (ρ : Matrix (V → Bool) (V → Bool) ℂ)
    (φ : EuclideanSpace ℂ (V → Bool)) : Prop :=
  ∃ P : LOCCProtocol V, P.eval ρ = pureState φ

theorem CanTransformLOCC.mk {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    {φ : EuclideanSpace ℂ (V → Bool)} (P : LOCCProtocol V) (hP : P.eval ρ = pureState φ) :
    CanTransformLOCC ρ φ :=
  ⟨P, hP⟩

theorem CanTransformLOCC.exists_protocol {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    {φ : EuclideanSpace ℂ (V → Bool)} (h : CanTransformLOCC ρ φ) :
    ∃ P : LOCCProtocol V, P.eval ρ = pureState φ :=
  h

/-- A density matrix `ρ` can be transformed into a pure state `|φ⟩` by a CLOCC protocol. -/
def CanTransformCLOCC (ρ : Matrix (V → Bool) (V → Bool) ℂ)
    (φ : EuclideanSpace ℂ (V → Bool)) : Prop :=
  ∃ P : CLOCCProtocol V, P.eval ρ = pureState φ

theorem CanTransformCLOCC.toLOCC {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    {φ : EuclideanSpace ℂ (V → Bool)} (h : CanTransformCLOCC ρ φ) :
    CanTransformLOCC ρ φ :=
  let ⟨P, hP⟩ := h; ⟨P.toLOCC, hP⟩

theorem CanTransformCLOCC.refl (φ : EuclideanSpace ℂ (V → Bool)) :
    CanTransformCLOCC (pureState φ) φ :=
  ⟨.done, rfl⟩

theorem CanTransformCLOCC.trans {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    {ψ φ : EuclideanSpace ℂ (V → Bool)}
    (h₁ : CanTransformCLOCC ρ ψ) (h₂ : CanTransformCLOCC (pureState ψ) φ) :
    CanTransformCLOCC ρ φ := by
  obtain ⟨P, hP⟩ := h₁
  obtain ⟨Q, hQ⟩ := h₂
  exact ⟨P.seq Q, by rw [CLOCCProtocol.eval_seq, hP, hQ]⟩

theorem CanTransformLOCC.refl (φ : EuclideanSpace ℂ (V → Bool)) :
    CanTransformLOCC (pureState φ) φ :=
  ⟨.done, rfl⟩

theorem CanTransformLOCC.trans {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    {ψ φ : EuclideanSpace ℂ (V → Bool)}
    (h₁ : CanTransformLOCC ρ ψ) (h₂ : CanTransformLOCC (pureState ψ) φ) :
    CanTransformLOCC ρ φ := by
  obtain ⟨P, hP⟩ := h₁
  obtain ⟨Q, hQ⟩ := h₂
  exact ⟨P.seq Q, by rw [LOCCProtocol.eval_seq, hP, hQ]⟩

/-- Conjugating a pure state by a matrix `M` gives `pureState (M *ᵥ ψ)`. -/
theorem mul_pureState_mul_conjTranspose (M : Matrix (V → Bool) (V → Bool) ℂ)
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    M * pureState ψ * Mᴴ = pureState (WithLp.toLp 2 (M *ᵥ ψ.ofLp)) := by
  ext x y
  simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.sum_mul]
  have hL : ∑ j, (∑ i, M x i * (ψ.ofLp i * star (ψ.ofLp j))) * star (M y j) =
      ∑ i, ∑ j, M x i * ψ.ofLp i * star (ψ.ofLp j) * star (M y j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- Global phase does not change `pureState`. -/
theorem pureState_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ (V → Bool)) :
    pureState (c • ψ) = pureState ψ := by
  have hc2 : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  ext x y
  simp only [Cslib.Quantum.pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  linear_combination ψ.ofLp x * star (ψ.ofLp y) * hc2

/-- Local Clifford equivalence implies CLOCC transformability. -/
theorem canTransformCLOCC_of_localClifford {ψ φ : EuclideanSpace ℂ (V → Bool)}
    {U : V → Matrix Bool Bool ℂ} (hU : ∀ v, IsSingleQubitClifford (U v))
    {c : ℂ} (hc : ‖c‖ = 1) (hEq : tensorOp U *ᵥ ψ.ofLp = c • φ.ofLp) :
    CanTransformCLOCC (pureState ψ) φ := by
  refine ⟨CLOCCProtocol.applyLocalClifford U hU, ?_⟩
  rw [CLOCCProtocol.eval_applyLocalClifford, mul_pureState_mul_conjTranspose, hEq]
  have h1 : WithLp.toLp 2 (c • φ.ofLp) = c • φ := rfl
  rw [h1, pureState_smul_of_norm_eq_one hc]

/-- Every `LOCCProtocol` admits a finite list of product Kraus operators (`main.tex:241`). -/
theorem LOCCProtocol.exists_product_kraus (P : LOCCProtocol V) :
    ∃ L : List (V → Matrix Bool Bool ℂ),
      ∀ ρ : Matrix (V → Bool) (V → Bool) ℂ,
        P.eval ρ = (L.map fun M => tensorOp M * ρ * (tensorOp M)ᴴ).sum := by
  induction P with
  | done =>
    refine ⟨[fun _ => 1], fun ρ => ?_⟩
    simp [LOCCProtocol.eval, tensorOp_one]
  | step u m E _ next ih =>
    let Ls : Fin m → List (V → Matrix Bool Bool ℂ) := fun i => (ih i).choose
    have hLs : ∀ i ρ, (next i).eval ρ =
        ((Ls i).map fun M => tensorOp M * ρ * (tensorOp M)ᴴ).sum :=
      fun i => (ih i).choose_spec
    let L : List (V → Matrix Bool Bool ℂ) :=
      (List.finRange m).flatMap fun i =>
        (Ls i).map fun M v => M v * if v = u then E i else 1
    have hsum_flatMap : ∀ (l : List (Fin m))
        (g : Fin m → List (Matrix (V → Bool) (V → Bool) ℂ)),
        (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
    refine ⟨L, fun ρ => ?_⟩
    simp only [LOCCProtocol.eval, L, List.map_flatMap]
    rw [hsum_flatMap]
    have hperm : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).mpr ?_
      intro i; simp
    have hsum_eq : ∑ i : Fin m, (next i).eval (localOp u (E i) * ρ * (localOp u (E i))ᴴ) =
        ((List.finRange m).map fun i =>
          (next i).eval (localOp u (E i) * ρ * (localOp u (E i))ᴴ)).sum := by
      rw [← (hperm.map _).sum_eq]
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList Finset.univ]
      rfl
    rw [hsum_eq]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [hLs i, List.map_map]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    have hmul : tensorOp (fun v => M v * if v = u then E i else 1) =
        tensorOp M * localOp u (E i) := by
      rw [localOp_eq_tensorOp, tensorOp_mul]
      congr 1; funext v
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]
    simp only [Function.comp_apply, hmul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Key consequence of product Kraus decomposition (`main.tex:241`): if a LOCC protocol transforms
`|ψ⟩⟨ψ|` into a normalized pure state `|φ⟩⟨φ|`, then there exists a product Kraus operator
`M = ⊗_v M_v` and a nonzero scalar `c ≠ 0` such that `M |ψ⟩ = c |φ⟩`. -/
theorem LOCCProtocol.exists_product_kraus_mulVec_eq_smul {P : LOCCProtocol V}
    {ψ φ : EuclideanSpace ℂ (V → Bool)} (hφ : ‖φ‖ = 1)
    (heval : P.eval (pureState ψ) = pureState φ) :
    ∃ (M : V → Matrix Bool Bool ℂ) (c : ℂ),
      c ≠ 0 ∧ tensorOp M *ᵥ ψ.ofLp = c • φ.ofLp := by
  obtain ⟨L, hL⟩ := P.exists_product_kraus
  have hsum : pureState φ =
      (L.map fun M => pureState (WithLp.toLp 2 (tensorOp M *ᵥ ψ.ofLp))).sum := by
    rw [← heval, hL]
    congr 1
    exact List.map_congr_left fun M _ => mul_pureState_mul_conjTranspose (tensorOp M) ψ
  -- Quadratic form helper: `star w ⬝ᵥ (pureState v *ᵥ w) = ‖star w ⬝ᵥ v.ofLp‖^2`.
  have hquad : ∀ (v : EuclideanSpace ℂ (V → Bool)) (w : (V → Bool) → ℂ),
      star w ⬝ᵥ (pureState v *ᵥ w) = ((‖star w ⬝ᵥ v.ofLp‖ ^ 2 : ℝ) : ℂ) := by
    intro v w
    have h1 : star w ⬝ᵥ (pureState v *ᵥ w) = (star w ⬝ᵥ v.ofLp) * star (star w ⬝ᵥ v.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Cslib.Quantum.pureState_apply, Pi.star_apply,
        star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Every Kraus output `v = M |ψ⟩` is orthogonal to every `w ⊥ φ`, hence a scalar multiple of `φ`.
  have hsmul_all : ∀ M ∈ L, ∃ c : ℂ, tensorOp M *ᵥ ψ.ofLp = c • φ.ofLp := by
    intro M hML
    let v : (V → Bool) → ℂ := tensorOp M *ᵥ ψ.ofLp
    have hφ1 : star φ.ofLp ⬝ᵥ φ.ofLp = 1 := by
      have hsq : ∑ x : V → Bool, ‖φ.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      have hdot : star φ.ofLp ⬝ᵥ φ.ofLp = ((∑ x : V → Bool, ‖φ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hdot, hsq]; norm_num
    let c : ℂ := star φ.ofLp ⬝ᵥ v
    let w : (V → Bool) → ℂ := v - c • φ.ofLp
    have hw_orth : star w ⬝ᵥ φ.ofLp = 0 := by
      have hdot_symm : ∀ a b : (V → Bool) → ℂ, star a ⬝ᵥ b = star (star b ⬝ᵥ a) := fun a b => by
        simp [dotProduct, star_sum, star_mul, mul_comm]
      rw [hdot_symm]
      have h2 : star φ.ofLp ⬝ᵥ w = 0 := by
        simp only [w, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, c]
        have hmul : ∑ x, star (φ.ofLp x) * (c * φ.ofLp x) = c * (star φ.ofLp ⬝ᵥ φ.ofLp) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by simp only [Pi.star_apply]; ring
        change (star φ.ofLp ⬝ᵥ v) - ∑ x, star (φ.ofLp x) * (c * φ.ofLp x) = 0
        rw [hmul, hφ1, mul_one, sub_self]
      rw [h2, star_zero]
    have hsum_quad : ∀ l : List (V → Matrix Bool Bool ℂ),
        star w ⬝ᵥ ((l.map fun N => pureState (WithLp.toLp 2 (tensorOp N *ᵥ ψ.ofLp))).sum *ᵥ w) =
        ((l.map fun N => ‖star w ⬝ᵥ (tensorOp N *ᵥ ψ.ofLp)‖ ^ 2).sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons N t ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_mulVec, dotProduct_add,
          Complex.ofReal_add, ih]
        rw [hquad]
    have hzero_sum : ((L.map fun N => ‖star w ⬝ᵥ (tensorOp N *ᵥ ψ.ofLp)‖ ^ 2).sum : ℝ) = 0 := by
      have hLHS : star w ⬝ᵥ (pureState φ *ᵥ w) = 0 := by
        rw [hquad, hw_orth, norm_zero, zero_pow (by norm_num)]; norm_num
      rw [hsum, hsum_quad] at hLHS
      exact_mod_cast hLHS
    have hnonneg : ∀ r ∈ L.map (fun N => ‖star w ⬝ᵥ (tensorOp N *ᵥ ψ.ofLp)‖ ^ 2), (0 : ℝ) ≤ r := by
      intro r hr
      obtain ⟨N, _, rfl⟩ := List.mem_map.mp hr
      positivity
    have hlist_zero : ∀ (l : List ℝ), (∀ r ∈ l, (0 : ℝ) ≤ r) → l.sum = 0 → ∀ r ∈ l, r = 0 := by
      intro l
      induction l with
      | nil => intro _ _ r hr; cases hr
      | cons a t ih =>
        intro hnn h0 r hr
        have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
        have ht : 0 ≤ t.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem a hx)
        simp only [List.sum_cons] at h0
        have ha0 : a = 0 := by linarith
        have ht0 : t.sum = 0 := by linarith
        rcases List.mem_cons.mp hr with rfl | hrt
        · exact ha0
        · exact ih (fun x hx => hnn x (List.mem_cons_of_mem a hx)) ht0 r hrt
    have hM0 : ‖star w ⬝ᵥ v‖ ^ 2 = 0 :=
      hlist_zero _ hnonneg hzero_sum _ (List.mem_map.mpr ⟨M, hML, rfl⟩)
    have hwv0 : star w ⬝ᵥ v = 0 := by
      have : ‖star w ⬝ᵥ v‖ = 0 := by nlinarith [norm_nonneg (star w ⬝ᵥ v)]
      exact norm_eq_zero.mp this
    have hww0 : star w ⬝ᵥ w = 0 := by
      have : star w ⬝ᵥ w = star w ⬝ᵥ v - c * (star w ⬝ᵥ φ.ofLp) := by
        simp only [w, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, hwv0, hw_orth, mul_zero, sub_zero]
    have hw0 : w = 0 := by
      have hre : ∑ x : V → Bool, ‖w x‖ ^ 2 = 0 := by
        have hdot : ((∑ x : V → Bool, ‖w x‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
          rw [dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        rw [hww0] at hdot
        exact_mod_cast hdot
      funext x
      have hx0 : ‖w x‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun y : V → Bool => ‖w y‖ ^ 2)
          (fun y _ => sq_nonneg _) (Finset.mem_univ x)
        nlinarith [sq_nonneg ‖w x‖]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w x)])
    exact ⟨c, sub_eq_zero.mp hw0⟩
  -- Not all Kraus outputs can be zero because `trace (pureState φ) = 1 ≠ 0`.
  have hex_ne : ∃ M ∈ L, tensorOp M *ᵥ ψ.ofLp ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (L.map fun M => pureState (WithLp.toLp 2 (tensorOp M *ᵥ ψ.ofLp))).sum = 0 := by
      have : ∀ M ∈ L, pureState (WithLp.toLp 2 (tensorOp M *ᵥ ψ.ofLp)) = 0 := fun M hM => by
        ext x y; simp [Cslib.Quantum.pureState_apply, hall M hM]
      have hmap : L.map (fun M => pureState (WithLp.toLp 2 (tensorOp M *ᵥ ψ.ofLp))) =
          L.map (fun _ => (0 : Matrix (V → Bool) (V → Bool) ℂ)) :=
        List.map_congr_left this
      rw [hmap]
      induction L with
      | nil => simp
      | cons _ _ _ => simp
    rw [hzero] at hsum
    have htr := congrArg Matrix.trace hsum
    rw [Cslib.Quantum.trace_pureState, hφ, Matrix.trace_zero] at htr
    norm_num at htr
  obtain ⟨M, hML, hMne⟩ := hex_ne
  obtain ⟨c, hcEq⟩ := hsmul_all M hML
  have hcne : c ≠ 0 := fun hc0 => hMne (by rw [hcEq, hc0, zero_smul])
  exact ⟨M, c, hcne, hcEq⟩

end LOCCDefinitions

section VertexDeletionAndPauliMeasurements

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex deletion `G \ u` realized on the same vertex type `V` by removing all edges incident
to `u` (making `u` isolated, matching `|G \ u⟩ ⊗ |+⟩_u`). -/
def deleteVertex (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj x y := x ≠ u ∧ y ≠ u ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, (G.adj_comm _ _).mp h⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => G.loopless.irrefl _ h⟩

omit [Fintype V] [DecidableEq V] in
theorem deleteVertex_adj (G : SimpleGraph V) (u x y : V) :
    (deleteVertex G u).Adj x y ↔ x ≠ u ∧ y ≠ u ∧ G.Adj x y := by rfl

omit [Fintype V] [DecidableEq V] in
theorem deleteVertex_eq_self_of_isolated (G : SimpleGraph V) (u : V)
    (hiso : ∀ w, ¬ G.Adj u w) : deleteVertex G u = G := by
  ext x y
  rw [deleteVertex_adj]
  refine ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨?_, ?_, h⟩⟩
  · rintro rfl; exact hiso y h
  · rintro rfl; exact hiso x ((G.adj_comm _ _).mp h)

omit [Fintype V] [DecidableEq V] in
theorem localComplement_eq_self_of_isolated (G : SimpleGraph V) (u : V)
    (hiso : ∀ w, ¬ G.Adj u w) : localComplement G u = G := by
  ext x y
  rw [localComplement_adj]
  simp only [hiso x, false_and, iff_false, not_not]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

omit [Fintype V] in
/-- `inducedEdgeCount (deleteVertex G u)` is independent of coordinate `u`. -/
private theorem inducedEdgeCount_deleteVertex_update (G : SimpleGraph V) (u : V)
    (x : V → Bool) (b : Bool) :
    inducedEdgeCount (deleteVertex G u) (Function.update x u b) =
      inducedEdgeCount (deleteVertex G u) x := by
  classical
  rw [inducedEdgeCount_eq, inducedEdgeCount_eq]
  congr 1; ext e
  induction e using Sym2.ind with
  | _ a c =>
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, deleteVertex_adj]
    constructor
    · rintro ⟨⟨hau, hcu, hac⟩, hall⟩
      refine ⟨⟨hau, hcu, hac⟩, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with hv | hv
      · rw [hv]; simpa [hau] using hall a (Sym2.mem_mk_left a c)
      · rw [hv]; simpa [hcu] using hall c (Sym2.mem_mk_right a c)
    · rintro ⟨⟨hau, hcu, hac⟩, hall⟩
      refine ⟨⟨hau, hcu, hac⟩, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with hv | hv
      · rw [hv]; simp [hau, hall a (Sym2.mem_mk_left a c)]
      · rw [hv]; simp [hcu, hall c (Sym2.mem_mk_right a c)]

omit [Fintype V] [DecidableEq V] in
/-- Relation between `inducedEdgeCount G x` and `inducedEdgeCount (deleteVertex G u) x`. -/
private theorem inducedEdgeCount_eq_deleteVertex_add [Finite V] (G : SimpleGraph V) (u : V)
    (x : V → Bool) :
    inducedEdgeCount G x =
      inducedEdgeCount (deleteVertex G u) x +
        if x u = true then ({ w : V | G.Adj u w ∧ x w = true }).ncard else 0 := by
  classical
  cases nonempty_fintype V
  let E := Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ v ∈ e, x v = true
  let E_del := Finset.univ.filter fun e : Sym2 V =>
    e ∈ (deleteVertex G u).edgeSet ∧ ∀ v ∈ e, x v = true
  have hE : inducedEdgeCount G x = E.card := by
    rw [inducedEdgeCount_eq, Set.ncard_eq_toFinset_card']; congr 1; ext e; simp [E]
  have hEdel : inducedEdgeCount (deleteVertex G u) x = E_del.card := by
    rw [inducedEdgeCount_eq, Set.ncard_eq_toFinset_card']; congr 1; ext e; simp [E_del]
  rw [hE, hEdel]
  cases hxu : x u
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
        deleteVertex_adj, E, E_del]
      constructor
      · rintro ⟨hab, hall⟩
        refine ⟨⟨?_, ?_, hab⟩, hall⟩
        · rintro rfl; have := hall a (Sym2.mem_mk_left a b); rw [hxu] at this; cases this
        · rintro rfl; have := hall b (Sym2.mem_mk_right a b); rw [hxu] at this; cases this
      · rintro ⟨⟨_, _, hab⟩, hall⟩; exact ⟨hab, hall⟩
  · simp only [↓reduceIte]
    let N := Finset.univ.filter fun w : V => G.Adj u w ∧ x w = true
    have hN : ({ w : V | G.Adj u w ∧ x w = true }).ncard = N.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [N]
    rw [hN]
    have hdisj : Disjoint E_del (N.image fun w => s(u, w)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he2
      exact (Finset.mem_filter.mp he1).2.1.1 rfl
    have hunion : E = E_del ∪ N.image (fun w => s(u, w)) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, E, E_del, N]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, deleteVertex_adj]
        constructor
        · rintro ⟨hab, hall⟩
          by_cases hau : a = u
          · subst hau
            right; exact ⟨b, ⟨hab, hall b (Sym2.mem_mk_right a b)⟩, rfl⟩
          · by_cases hbu : b = u
            · subst hbu
              right; exact ⟨a, ⟨(G.adj_comm _ _).mp hab, hall a (Sym2.mem_mk_left a b)⟩,
                Sym2.eq_swap⟩
            · left; exact ⟨⟨hau, hbu, hab⟩, hall⟩
        · rintro (⟨⟨_, _, hab⟩, hall⟩ | ⟨w, ⟨huw, hwx⟩, hEq⟩)
          · exact ⟨hab, hall⟩
          · have hab : G.Adj a b := by
              have hmem : s(a, b) ∈ G.edgeSet := by rw [← hEq]; exact huw
              exact hmem
            refine ⟨hab, fun v hv => ?_⟩
            rw [← hEq] at hv
            rcases Sym2.mem_iff.mp hv with hv | hv
            · rw [hv]; exact hxu
            · rw [hv]; exact hwx
    have hinj : Set.InjOn (fun w : V => s(u, w)) (N : Set V) := by
      intro w₁ _ w₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, hw⟩ | ⟨h1, h2⟩
      · exact hw
      · exact h2.trans h1
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

/-- The local Clifford correction after a `Z`-basis measurement of vertex `u` with outcome `b`:
`H` (if `b = false`) or `H X` (if `b = true`) on `u`, and `Z^b` on `N_G(u)` (`main.tex:604`). -/
noncomputable def zMeasureCorrection (G : SimpleGraph V) (u : V) (b : Bool) :
    V → Matrix Bool Bool ℂ := by
  classical
  exact fun v =>
    if v = u then (if b then hadamard * pauliX else hadamard)
    else if b = true ∧ G.Adj u v then pauliZ else 1

omit [Fintype V] in
theorem zMeasureCorrection_isClifford (G : SimpleGraph V) (u : V) (b : Bool) (v : V) :
    IsSingleQubitClifford (zMeasureCorrection G u b v) := by
  classical
  unfold zMeasureCorrection
  split_ifs
  · exact isSingleQubitClifford_hadamard.mul isSingleQubitClifford_pauliX
  · exact isSingleQubitClifford_hadamard
  · exact isSingleQubitClifford_pauliZ
  · exact isSingleQubitClifford_one

/-- Exact effect of a `Z`-basis measurement on vertex `u` of `|G⟩`, followed by
`zMeasureCorrection G u b`: yields `(1/√2) • |deleteVertex G u⟩` for both outcomes `b`. -/
theorem zMeasure_mulVec_graphState (G : SimpleGraph V) (u : V) (b : Bool) :
    tensorOp (zMeasureCorrection G u b) *ᵥ (localOp u (PauliAxis.Z.proj b) *ᵥ (graphState G).ofLp) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (graphState (deleteVertex G u)).ofLp := by
  classical
  have hfac : tensorOp (zMeasureCorrection G u b) * localOp u (PauliAxis.Z.proj b) =
      localOp u ((if b then hadamard * pauliX else hadamard) * PauliAxis.Z.proj b) *
        tensorOp (fun v => if b = true ∧ G.Adj u v then pauliZ else 1) := by
    rw [localOp_eq_tensorOp, localOp_eq_tensorOp, tensorOp_mul, tensorOp_mul]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu; simp [zMeasureCorrection]
    · simp [zMeasureCorrection, hvu]
  rw [Matrix.mulVec_mulVec, hfac, ← Matrix.mulVec_mulVec]
  funext x
  let D : V → Bool → ℂ := fun v c => if b = true ∧ G.Adj u v ∧ c = true then -1 else 1
  have hdiag : (fun v => if b = true ∧ G.Adj u v then pauliZ else 1) =
      fun v => Matrix.diagonal (D v) := by
    funext v
    by_cases h : b = true ∧ G.Adj u v <;> ext i j <;> cases i <;> cases j <;>
      simp [h, D]
  rw [localOp_mulVec, hdiag, tensorOp_diag_mulVec, tensorOp_diag_mulVec]
  have hDprod : ∀ y : V → Bool,
      ∏ v : V, D v (y v) =
        if b = true then (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ y w = true }).ncard else 1 := by
    intro y
    cases hb : b
    · simp [D, hb]
    · simp only [↓reduceIte]
      have hnc : ({ w : V | G.Adj u w ∧ y w = true }).ncard =
          (Finset.univ.filter fun w : V => G.Adj u w ∧ y w = true).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp
      rw [hnc, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun w => G.Adj u w ∧ y w = true)]
      have h1 : ∏ w ∈ Finset.univ.filter (fun w => G.Adj u w ∧ y w = true), D w (y w) =
          (-1 : ℂ) ^ (Finset.univ.filter fun w : V => G.Adj u w ∧ y w = true).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun w hw => by simp [D, hb, (Finset.mem_filter.mp hw).2]
      have h2 : ∏ w ∈ Finset.univ.filter (fun w => ¬ (G.Adj u w ∧ y w = true)), D w (y w) = 1 :=
        Finset.prod_eq_one fun w hw => by simp [D, hb, (Finset.mem_filter.mp hw).2]
      rw [h1, h2, mul_one]
  cases b
  · have hmat : ∀ i j : Bool,
        (hadamard * PauliAxis.Z.proj false) i j =
          if j = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
      intro i j; cases i <;> cases j <;>
        simp [Matrix.mul_apply, hadamard_apply, PauliAxis.proj_Z_apply]
    simp only [hmat, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, hDprod,
      one_mul, Pi.smul_apply, smul_eq_mul, graphState_apply]
    rw [inducedEdgeCount_eq_deleteVertex_add G u (Function.update x u false)]
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, add_zero,
      inducedEdgeCount_deleteVertex_update]
  · have hmat : ∀ i j : Bool,
        (hadamard * pauliX * PauliAxis.Z.proj true) i j =
          if j = true then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
      intro i j; cases i <;> cases j <;>
        simp [Matrix.mul_apply, hadamard_apply, PauliAxis.proj_Z_apply]
    simp only [hmat, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, hDprod,
      Pi.smul_apply, smul_eq_mul, graphState_apply]
    rw [inducedEdgeCount_eq_deleteVertex_add G u (Function.update x u true)]
    simp only [Function.update_self, ↓reduceIte, inducedEdgeCount_deleteVertex_update, pow_add]
    have hsq : ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ Function.update x u true w = true }).ncard) *
        ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ Function.update x u true w = true }).ncard) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
      ((-1 : ℂ) ^ inducedEdgeCount (deleteVertex G u) x) * hsq

/-- Deleting a vertex `u` from `|G⟩` is implemented deterministically by a 1-measurement CLOCC
protocol (`main.tex:289, 604`). -/
theorem canTransformCLOCC_deleteVertex (G : SimpleGraph V) (u : V) :
    CanTransformCLOCC (pureState (graphState G)) (graphState (deleteVertex G u)) := by
  refine ⟨.measure u .Z fun b =>
    CLOCCProtocol.applyLocalClifford (zMeasureCorrection G u b)
      (zMeasureCorrection_isClifford G u b),
    ?_⟩
  rw [CLOCCProtocol.eval_measure, CLOCCProtocol.eval_applyLocalClifford,
    CLOCCProtocol.eval_applyLocalClifford]
  have hbranch : ∀ b : Bool,
      tensorOp (zMeasureCorrection G u b) *
        (localOp u (PauliAxis.Z.proj b) * pureState (graphState G) *
          (localOp u (PauliAxis.Z.proj b))ᴴ) *
        (tensorOp (zMeasureCorrection G u b))ᴴ =
      ((2 : ℂ)⁻¹) • pureState (graphState (deleteVertex G u)) := by
    intro b
    have h1 : tensorOp (zMeasureCorrection G u b) *
        (localOp u (PauliAxis.Z.proj b) * pureState (graphState G) *
          (localOp u (PauliAxis.Z.proj b))ᴴ) *
        (tensorOp (zMeasureCorrection G u b))ᴴ =
      (tensorOp (zMeasureCorrection G u b) * localOp u (PauliAxis.Z.proj b)) *
        pureState (graphState G) *
        (tensorOp (zMeasureCorrection G u b) * localOp u (PauliAxis.Z.proj b))ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, mul_pureState_mul_conjTranspose, ← Matrix.mulVec_mulVec, zMeasure_mulVec_graphState]
    ext x y
    simp only [Cslib.Quantum.pureState_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, star_mul]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    linear_combination (graphState (deleteVertex G u)).ofLp x *
      star ((graphState (deleteVertex G u)).ofLp y) * hsq
  rw [hbranch false, hbranch true, ← add_smul]
  norm_num

/-- Deleting all vertices in a list `l` from `G`. -/
def deleteVertices (G : SimpleGraph V) : List V → SimpleGraph V
  | [] => G
  | u :: t => deleteVertices (deleteVertex G u) t

omit [Fintype V] [DecidableEq V] in
theorem deleteVertices_nil (G : SimpleGraph V) : deleteVertices G [] = G := by rfl

omit [Fintype V] [DecidableEq V] in
theorem deleteVertices_cons (G : SimpleGraph V) (u : V) (t : List V) :
    deleteVertices G (u :: t) = deleteVertices (deleteVertex G u) t := by rfl

omit [Fintype V] [DecidableEq V] in
theorem deleteVertices_adj (G : SimpleGraph V) (l : List V) (x y : V) :
    (deleteVertices G l).Adj x y ↔ x ∉ l ∧ y ∉ l ∧ G.Adj x y := by
  induction l generalizing G with
  | nil => simp [deleteVertices]
  | cons u t ih =>
    simp only [deleteVertices, ih, deleteVertex_adj, List.mem_cons, not_or]
    tauto

theorem canTransformCLOCC_deleteVertices (G : SimpleGraph V) (l : List V) :
    CanTransformCLOCC (pureState (graphState G)) (graphState (deleteVertices G l)) := by
  induction l generalizing G with
  | nil => exact .refl _
  | cons u t ih =>
    exact (canTransformCLOCC_deleteVertex G u).trans (ih (deleteVertex G u))

/-- **Vertex-minor → CLOCC (`main.tex:289`)**: If `H` is a vertex-minor of `G` on `K ⊆ V`, then
`|G⟩` can be transformed into `|extendByIsolated K H⟩` by a CLOCC protocol. -/
theorem canTransformCLOCC_of_isVertexMinorOn (G : SimpleGraph V) (K : Finset V)
    (H : SimpleGraph K) (hvm : IsVertexMinorOn G K H) :
    CanTransformCLOCC (pureState (graphState G)) (graphState (extendByIsolated K H)) := by
  rcases (isVertexMinorOn_iff G K H).mp hvm with ⟨G', hGG', hG'ind⟩
  obtain ⟨U, hU, hUG⟩ := exists_localClifford_mulVec_graphState_of_lcEquiv hGG'
  have h1 : CanTransformCLOCC (pureState (graphState G)) (graphState G') :=
    canTransformCLOCC_of_localClifford hU (by simp : ‖(1 : ℂ)‖ = 1) (by simpa using hUG)
  let comp : List V := (Finset.univ \ K).toList
  have hdel_eq : deleteVertices G' comp = extendByIsolated K H := by
    ext x y
    rw [deleteVertices_adj, extendByIsolated_adj]
    simp only [comp, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    constructor
    · rintro ⟨hxK, hyK, hadj⟩
      refine ⟨hxK, hyK, ?_⟩
      have : (G'.induce (K : Set V)).Adj ⟨x, hxK⟩ ⟨y, hyK⟩ := hadj
      rwa [hG'ind] at this
    · rintro ⟨hxK, hyK, hadj⟩
      refine ⟨hxK, hyK, ?_⟩
      rw [← hG'ind] at hadj
      exact hadj
  have h2 := canTransformCLOCC_deleteVertices G' comp
  rw [hdel_eq] at h2
  exact h1.trans h2

/-- Effect of a `Y`-basis measurement on vertex `u` of `|G⟩`: up to a local Clifford, yields
`(1/√2) • |deleteVertex (localComplement G u) u⟩`. -/
theorem yMeasure_mulVec_graphState (G : SimpleGraph V) (u : V) (b : Bool) :
    ∃ U : V → Matrix Bool Bool ℂ,
      (∀ v, IsSingleQubitClifford (U v)) ∧
      tensorOp U *ᵥ (localOp u (PauliAxis.Y.proj b) *ᵥ (graphState G).ofLp) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (graphState (deleteVertex (localComplement G u) u)).ofLp := by
  let U : V → Matrix Bool Bool ℂ := fun v =>
    zMeasureCorrection (localComplement G u) u b v * lcUnitary G u v
  refine ⟨U, fun v => (zMeasureCorrection_isClifford _ u b v).mul (lcUnitary_isClifford G u v), ?_⟩
  have hcomm : tensorOp (lcUnitary G u) * localOp u (PauliAxis.Y.proj b) =
      localOp u (PauliAxis.Z.proj b) * tensorOp (lcUnitary G u) := by
    rw [localOp_eq_tensorOp, localOp_eq_tensorOp, tensorOp_mul, tensorOp_mul]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu
      rw [Function.update_self, Function.update_self, lcUnitary_self]
      have hlcY : lcCenterGate * pauliY * lcCenterGateᴴ = pauliZ := by
        ext i j; cases i <;> cases j <;>
          simp [lcCenterGate_apply, pauliY_apply, Matrix.mul_apply, map_inv₀, map_ofNat] <;>
          ring_nf <;> simp [Complex.I_sq]
      have hlcY' : lcCenterGate * pauliY = pauliZ * lcCenterGate := by
        calc lcCenterGate * pauliY = lcCenterGate * pauliY * (lcCenterGateᴴ * lcCenterGate) := by
              rw [show lcCenterGateᴴ * lcCenterGate = 1 by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp lcCenterGate_mem_unitaryGroup, mul_one]
          _ = (lcCenterGate * pauliY * lcCenterGateᴴ) * lcCenterGate := by
              simp only [Matrix.mul_assoc]
          _ = pauliZ * lcCenterGate := by rw [hlcY]
      rw [PauliAxis.proj_eq, PauliAxis.proj_eq, PauliAxis.matrix_Y, PauliAxis.matrix_Z]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul, hlcY']
    · simp [hvu]
  have hU_mul : tensorOp U =
      tensorOp (zMeasureCorrection (localComplement G u) u b) * tensorOp (lcUnitary G u) :=
    (tensorOp_mul _ _).symm
  rw [hU_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tensorOp_lcUnitary_mulVec_graphState,
    zMeasure_mulVec_graphState]

/-- Effect of an `X`-basis measurement on an isolated vertex `u` of `|G⟩`: outcome `false` keeps
`|G⟩`, outcome `true` gives `0`. -/
theorem xMeasure_mulVec_graphState_of_isolated (G : SimpleGraph V) (u : V)
    (hiso : ∀ w, ¬ G.Adj u w) (b : Bool) :
    localOp u (PauliAxis.X.proj b) *ᵥ (graphState G).ofLp =
      if b then 0 else (graphState G).ofLp := by
  have hgen : localOp u pauliX = tensorOp (graphStabilizerGen G u) := by
    rw [localOp_eq_tensorOp]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu; rw [Function.update_self, graphStabilizerGen_self]
    · rw [Function.update_of_ne hvu, graphStabilizerGen_of_ne_of_not_adj G hvu (hiso v)]
  have hfix : localOp u pauliX *ᵥ (graphState G).ofLp = (graphState G).ofLp := by
    rw [hgen]; exact graphStabilizerGen_mulVec_graphState G u
  have hproj : localOp u (PauliAxis.X.proj b) =
      ((2 : ℂ)⁻¹) • ((1 : Matrix (V → Bool) (V → Bool) ℂ) +
        (if b then (-1 : ℂ) else 1) • localOp u pauliX) := by
    ext x y
    rw [localOp_eq_tensorOp, localOp_eq_tensorOp, PauliAxis.proj_eq, PauliAxis.matrix_X]
    simp only [tensorOp_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrest : ∀ v, v ≠ u → x v = y v
    · have hprod_one : ∀ A : Matrix Bool Bool ℂ,
          (∏ v : V, Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) u A v (x v) (y v)) =
            A (x u) (y u) := by
        intro A
        rw [Finset.prod_eq_single u]
        · simp
        · intro v _ hvu; simp [hvu, hrest v hvu]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [hprod_one, hprod_one]
      have hxy : x = y ↔ x u = y u := ⟨fun h => congrFun h u, fun h => funext fun v => by
        by_cases hvu : v = u
        · subst hvu; exact h
        · exact hrest v hvu⟩
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hxy]
    · push Not at hrest
      obtain ⟨v, hvu, hxyv⟩ := hrest
      have hxy : x ≠ y := fun h => hxyv (congrFun h v)
      have h0 : ∀ A : Matrix Bool Bool ℂ,
          (∏ w : V, Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) u A w (x w) (y w)) = 0 :=
        fun A => Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvu, hxyv])
      rw [h0, h0]
      simp [hxy]
  rw [hproj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hfix]
  cases b
  · ext x; simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  · ext x; simp only [↓reduceIte, neg_smul, one_smul, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul]; ring

/-- Effect of an `X`-basis measurement on a non-isolated vertex `u` with neighbor `w` in `|G⟩`:
up to a local Clifford, yields `(1/√2) • |deleteVertex ((G ⋆ w) ⋆ u) u⟩`. -/
theorem xMeasure_mulVec_graphState_of_adj (G : SimpleGraph V) {u w : V} (huw : G.Adj u w)
    (b : Bool) :
    ∃ U : V → Matrix Bool Bool ℂ,
      (∀ v, IsSingleQubitClifford (U v)) ∧
      tensorOp U *ᵥ (localOp u (PauliAxis.X.proj b) *ᵥ (graphState G).ofLp) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (graphState (deleteVertex (localComplement (localComplement G w) u) u)).ofLp := by
  obtain ⟨U₁, hU₁, hY⟩ := yMeasure_mulVec_graphState (localComplement G w) u (!b)
  refine ⟨fun v => U₁ v * lcUnitary G w v,
    fun v => (hU₁ v).mul (lcUnitary_isClifford G w v), ?_⟩
  have hcomm : tensorOp (lcUnitary G w) * localOp u (PauliAxis.X.proj b) =
      localOp u (PauliAxis.Y.proj (!b)) * tensorOp (lcUnitary G w) := by
    rw [localOp_eq_tensorOp, localOp_eq_tensorOp, tensorOp_mul, tensorOp_mul]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu
      have hwv : G.Adj w v := (G.adj_comm _ _).mp huw
      rw [Function.update_self, Function.update_self, lcUnitary_of_adj G hwv]
      have hsX : phaseSᴴ * pauliX = (-pauliY) * phaseSᴴ := by
        ext i j; cases i <;> cases j <;>
          simp [phaseS_apply, pauliY_apply, Matrix.mul_apply]
      rw [PauliAxis.proj_eq, PauliAxis.proj_eq, PauliAxis.matrix_X, PauliAxis.matrix_Y]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul, hsX]
      cases b <;> simp
    · simp [hvu]
  rw [← tensorOp_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tensorOp_lcUnitary_mulVec_graphState, hY]

/-- Invariant tracked through CLOCC branches starting from `|G⟩`: all vertices outside `A` are
isolated in `G'`, and `G'[A]` is a vertex-minor of `G`. -/
private def GraphCLOCCState (G : SimpleGraph V) (A : Finset V) (G' : SimpleGraph V) : Prop :=
  (∀ v ∉ A, ∀ w, ¬ G'.Adj v w) ∧ IsVertexMinorOn G A (G'.induce (A : Set V))

omit [DecidableEq V] in
private theorem graphCLOCCState_init (G : SimpleGraph V) :
    GraphCLOCCState G Finset.univ G :=
  ⟨fun v hv => absurd (Finset.mem_univ v) hv, (isVertexMinorOn_iff G _ _).mpr ⟨G, .refl G, rfl⟩⟩

omit [Fintype V] in
private theorem graphCLOCCState_deleteVertex {G G' : SimpleGraph V} {A : Finset V}
    (h : GraphCLOCCState G A G') (u : V) :
    GraphCLOCCState G (A.erase u) (deleteVertex G' u) := by
  refine ⟨fun v hv w => ?_, ?_⟩
  · rw [deleteVertex_adj]
    rintro ⟨hvu, _, hvw⟩
    have hvA : v ∉ A := fun hv' => hv (Finset.mem_erase.mpr ⟨hvu, hv'⟩)
    exact h.1 v hvA w hvw
  · rcases (isVertexMinorOn_iff G A _).mp h.2 with ⟨G₀, hGG₀, hG₀ind⟩
    rw [isVertexMinorOn_iff]
    refine ⟨G₀, hGG₀, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    have hEq : G₀.Adj x y ↔ G'.Adj x y := by
      have := congrArg (fun H : SimpleGraph A => H.Adj ⟨x, hx'.2⟩ ⟨y, hy'.2⟩) hG₀ind
      exact of_eq_true (eq_true (Iff.of_eq this))
    simp [deleteVertex_adj, hx'.1, hy'.1, hEq]

omit [Fintype V] [DecidableEq V] in
private theorem graphCLOCCState_localComplement {G G' : SimpleGraph V} {A : Finset V}
    (h : GraphCLOCCState G A G') {u : V} (huA : u ∈ A) :
    GraphCLOCCState G A (localComplement G' u) := by
  refine ⟨fun v hv w => ?_, ?_⟩
  · rw [localComplement_adj]
    have hv1 : ¬ G'.Adj v w := h.1 v hv w
    have hv2 : ¬ G'.Adj u v := fun hadj => h.1 v hv u ((G'.adj_comm _ _).mp hadj)
    simp [hv1, hv2]
  · rcases (isVertexMinorOn_iff G A _).mp h.2 with ⟨G₀, hGG₀, hG₀ind⟩
    have hlc_ind : (localComplement G' u).induce (A : Set V) =
        localComplement (G'.induce (A : Set V)) ⟨u, huA⟩ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp [localComplement_adj, Subtype.mk.injEq]
    rw [hlc_ind, ← hG₀ind]
    have hlc_step : IsLCEquiv (G₀.induce (A : Set V))
        (localComplement (G₀.induce (A : Set V)) ⟨u, huA⟩) :=
      IsLCEquiv.step (G₀.induce (A : Set V)) ⟨u, huA⟩
    obtain ⟨G₁, hG₀G₁, hG₁ind⟩ := hlc_step.lift_induce
    exact (isVertexMinorOn_iff G A _).mpr ⟨G₁, hGG₀.trans hG₀G₁, hG₁ind⟩

/-- **CLOCC branch tracking theorem**: If a `CLOCCProtocol` transforms `|G⟩` into a normalized
pure state `|φ⟩`, then some nonzero branch terminates in `tensorOp C *ᵥ |G'⟩ = c • |φ⟩` with
`C` local Clifford, `c ≠ 0`, and `G'` satisfying `GraphCLOCCState G A G'`. -/
theorem exists_vertexMinor_branch_of_canTransformCLOCC_graphState
    {G : SimpleGraph V} {φ : EuclideanSpace ℂ (V → Bool)} (hφ : ‖φ‖ = 1)
    (h : CanTransformCLOCC (pureState (graphState G)) φ) :
    ∃ (A : Finset V) (G' : SimpleGraph V) (C : V → Matrix Bool Bool ℂ) (c : ℂ),
      (∀ v ∉ A, ∀ w, ¬ G'.Adj v w) ∧
      IsVertexMinorOn G A (G'.induce (A : Set V)) ∧
      (∀ v, IsSingleQubitClifford (C v)) ∧
      c ≠ 0 ∧
      tensorOp C *ᵥ (graphState G').ofLp = c • φ.ofLp := by
  -- Stronger inductive statement on arbitrary `P : CLOCCProtocol V` starting from `C |G'⟩`
  -- where `P.eval (pureState (C |G'⟩)) = r • pureState φ` with `r > 0`.
  have hmain : ∀ (P : CLOCCProtocol V) (A : Finset V) (G' : SimpleGraph V)
      (C : V → Matrix Bool Bool ℂ) (r : ℝ),
      GraphCLOCCState G A G' →
      (∀ v, IsSingleQubitClifford (C v)) →
      0 < r →
      P.eval (pureState (WithLp.toLp 2 (tensorOp C *ᵥ (graphState G').ofLp))) =
        (r : ℂ) • pureState φ →
      ∃ (A₁ : Finset V) (G₁ : SimpleGraph V) (C₁ : V → Matrix Bool Bool ℂ) (c : ℂ),
        GraphCLOCCState G A₁ G₁ ∧
        (∀ v, IsSingleQubitClifford (C₁ v)) ∧
        c ≠ 0 ∧
        tensorOp C₁ *ᵥ (graphState G₁).ofLp = c • φ.ofLp := by
    intro P
    induction P with
    | done =>
      intro A G' C r hstate hC hr heval
      simp only [CLOCCProtocol.eval, CLOCCProtocol.toLOCC, LOCCProtocol.eval] at heval
      -- `pureState v = r • pureState φ` implies `v = c • φ` with `|c|^2 = r > 0`.
      let v : (V → Bool) → ℂ := tensorOp C *ᵥ (graphState G').ofLp
      have hφ1 : ∑ x : V → Bool, ‖φ.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      have hex_y : ∃ y : V → Bool, φ.ofLp y ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ x : V → Bool, ‖φ.ofLp x‖ ^ 2 = 0 := by simp [hall]
        linarith
      obtain ⟨y, hy⟩ := hex_y
      have hvy_ne : v y ≠ 0 := by
        have hdiag := congrFun (congrFun heval y) y
        simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
        change v y * star (v y) = (r : ℂ) * (φ.ofLp y * star (φ.ofLp y)) at hdiag
        intro h0
        rw [h0, zero_mul] at hdiag
        have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        have hφy_ne : φ.ofLp y * star (φ.ofLp y) ≠ 0 :=
          mul_ne_zero hy (star_ne_zero.mpr hy)
        exact mul_ne_zero hrne hφy_ne hdiag.symm
      let c : ℂ := (r : ℂ) * star (φ.ofLp y) / star (v y)
      have hcne : c ≠ 0 :=
        div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) (star_ne_zero.mpr hy))
          (star_ne_zero.mpr hvy_ne)
      refine ⟨A, G', C, c, hstate, hC, hcne, ?_⟩
      funext x
      have hxy := congrFun (congrFun heval x) y
      simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.smul_apply] at hxy ⊢
      change v x * star (v y) = (r : ℂ) * (φ.ofLp x * star (φ.ofLp y)) at hxy
      change v x = c * φ.ofLp x
      have hstar_ne : star (v y) ≠ 0 := star_ne_zero.mpr hvy_ne
      dsimp only [c]
      field_simp [hstar_ne]
      linear_combination hxy
    | clifford u U hU next ih =>
      intro A G' C r hstate hC hr heval
      rw [CLOCCProtocol.eval_clifford, mul_pureState_mul_conjTranspose,
        Matrix.mulVec_mulVec] at heval
      let C' : V → Matrix Bool Bool ℂ := fun v => (if v = u then U else 1) * C v
      have hC' : ∀ v, IsSingleQubitClifford (C' v) := fun v => by
        dsimp only [C']; split_ifs
        · exact hU.mul (hC v)
        · exact isSingleQubitClifford_one.mul (hC v)
      have hmul : localOp u U * tensorOp C = tensorOp C' := by
        rw [localOp_eq_tensorOp, tensorOp_mul]
        congr 1; funext v; by_cases hvu : v = u <;> simp [C', hvu]
      rw [hmul] at heval
      exact ih A G' C' r hstate hC' hr heval
    | measure u a next ih =>
      intro A G' C r hstate hC hr heval
      rw [CLOCCProtocol.eval_measure] at heval
      -- Conjugate `a.proj b` through `C u`: `a.proj b * C u = C u * a'.proj (xor b s)`.
      obtain ⟨s, a', hconj⟩ := (hC u).conj_pauliProj a
      have hpull : ∀ b : Bool,
          localOp u (a.proj b) * tensorOp C = tensorOp C * localOp u (a'.proj (xor b s)) := by
        intro b
        rw [localOp_eq_tensorOp, localOp_eq_tensorOp, tensorOp_mul, tensorOp_mul]
        congr 1; funext v
        by_cases hvu : v = u
        · subst hvu
          simp only [Function.update_self]
          have hCu : C v * (C v)ᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff.mp (hC v).mem_unitaryGroup
          calc a.proj b * C v = (C v * (C v)ᴴ) * a.proj b * C v := by rw [hCu, one_mul]
            _ = C v * ((C v)ᴴ * a.proj b * C v) := by simp only [Matrix.mul_assoc]
            _ = C v * a'.proj (xor b s) := by rw [hconj b]
        · simp [hvu]
      -- Each outcome `b` yields `0` or a positive-norm `C_b |G_b⟩` with `GraphCLOCCState`,
      -- and `(next b).eval (...)` is a nonnegative real multiple of `pureState φ`.
      have hbranch_pos : ∀ (P₀ : CLOCCProtocol V) (M : Matrix (V → Bool) (V → Bool) ℂ),
          (P₀.eval (M * Mᴴ)).PosSemidef := by
        intro P₀
        induction P₀ with
        | done =>
          intro M; exact Matrix.posSemidef_self_mul_conjTranspose M
        | clifford v W _ nxt ihn =>
          intro M
          rw [CLOCCProtocol.eval_clifford]
          have h1 : localOp v W * (M * Mᴴ) * (localOp v W)ᴴ =
              (localOp v W * M) * (localOp v W * M)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          rw [h1]; exact ihn _
        | measure v ax nxt ihn =>
          intro M
          rw [CLOCCProtocol.eval_measure]
          have h1 : ∀ b, localOp v (ax.proj b) * (M * Mᴴ) * (localOp v (ax.proj b))ᴴ =
              (localOp v (ax.proj b) * M) * (localOp v (ax.proj b) * M)ᴴ := fun b => by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          rw [h1 false, h1 true]
          exact (ihn false _).add (ihn true _)
      -- Key helper: if `σ₀ + σ₁ = r • pureState φ` with `σ₀, σ₁` PosSemidef and `r > 0`, then
      -- both `σ₀` and `σ₁` are nonnegative real multiples of `pureState φ`, and at least one has
      -- positive coefficient (`r₀ > 0` or `r₁ > 0`)!
      have hsplit_psd : ∀ {σ₀ σ₁ : Matrix (V → Bool) (V → Bool) ℂ},
          σ₀.PosSemidef → σ₁.PosSemidef → σ₀ + σ₁ = (r : ℂ) • pureState φ →
          (∃ r₀ : ℝ, 0 < r₀ ∧ σ₀ = (r₀ : ℂ) • pureState φ) ∨
          (∃ r₁ : ℝ, 0 < r₁ ∧ σ₁ = (r₁ : ℂ) • pureState φ) := by
        intro σ₀ σ₁ h0 h1 hsum
        have htr_eq : σ₀.trace + σ₁.trace = (r : ℂ) := by
          have := congrArg Matrix.trace hsum
          rw [Matrix.trace_add, Matrix.trace_smul, Cslib.Quantum.trace_pureState, hφ] at this
          simpa using this
        have htr_re : ∀ {σ : Matrix (V → Bool) (V → Bool) ℂ}, σ.PosSemidef →
            ∃ t : ℝ, 0 ≤ t ∧ σ.trace = (t : ℂ) := by
          intro σ hσ
          refine ⟨∑ x : V → Bool, (σ x x).re, Finset.sum_nonneg fun x _ => ?_, ?_⟩
          · exact (Complex.le_def.mp (hσ.diag_nonneg (i := x))).1
          · rw [Matrix.trace, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have him : (σ x x).im = 0 := (Complex.le_def.mp (hσ.diag_nonneg (i := x))).2.symm
            exact Complex.ext (by simp) (by simp [him])
        -- Any PSD `σ ≤ r • pureState φ` is `t • pureState φ` where `t = σ.trace`.
        have hpsd_prop : ∀ {σ τ : Matrix (V → Bool) (V → Bool) ℂ},
            σ.PosSemidef → τ.PosSemidef → σ + τ = (r : ℂ) • pureState φ →
            ∃ t : ℝ, 0 ≤ t ∧ σ = (t : ℂ) • pureState φ := by
          intro σ τ hσ hτ hst
          obtain ⟨t, ht0, htr⟩ := htr_re hσ
          refine ⟨t, ht0, ?_⟩
          have hφ1 : star φ.ofLp ⬝ᵥ φ.ofLp = 1 := by
            have hsq : ∑ x : V → Bool, ‖φ.ofLp x‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
            have hdot : star φ.ofLp ⬝ᵥ φ.ofLp = ((∑ x : V → Bool, ‖φ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
              rw [dotProduct, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
                Complex.normSq_eq_norm_sq]
            rw [hdot, hsq]; norm_num
          -- For any `w ⊥ φ`, `star w ⬝ᵥ σ *ᵥ w = 0`, and since `σ` is PSD, `σ *ᵥ w = 0`!
          have hker : ∀ w : (V → Bool) → ℂ, star φ.ofLp ⬝ᵥ w = 0 → σ *ᵥ w = 0 := by
            intro w hw
            have hsum0 : star w ⬝ᵥ (σ *ᵥ w) + star w ⬝ᵥ (τ *ᵥ w) = 0 := by
              have : star w ⬝ᵥ ((σ + τ) *ᵥ w) = 0 := by
                rw [hst, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
                have hzero : pureState φ *ᵥ w = 0 := by
                  funext x
                  have h1 : (pureState φ *ᵥ w) x = φ.ofLp x * (star φ.ofLp ⬝ᵥ w) := by
                    simp [Matrix.mulVec, dotProduct, Cslib.Quantum.pureState_apply, Finset.mul_sum,
                      mul_assoc]
                  rw [h1, hw, mul_zero]; rfl
                rw [hzero, dotProduct_zero, mul_zero]
              simpa [Matrix.add_mulVec, dotProduct_add] using this
            have hσw : 0 ≤ star w ⬝ᵥ (σ *ᵥ w) := hσ.dotProduct_mulVec_nonneg w
            have hτw : 0 ≤ star w ⬝ᵥ (τ *ᵥ w) := hτ.dotProduct_mulVec_nonneg w
            have hσw0 : star w ⬝ᵥ (σ *ᵥ w) = 0 := by
              have hre0 : (star w ⬝ᵥ (σ *ᵥ w)).re + (star w ⬝ᵥ (τ *ᵥ w)).re = 0 := by
                have := congrArg Complex.re hsum0; simpa using this
              have hre1 : 0 ≤ (star w ⬝ᵥ (σ *ᵥ w)).re := (Complex.le_def.mp hσw).1
              have hre2 : 0 ≤ (star w ⬝ᵥ (τ *ᵥ w)).re := (Complex.le_def.mp hτw).1
              exact Complex.ext (by simp only [Complex.zero_re]; linarith)
                (by simp only [Complex.zero_im]; exact (Complex.le_def.mp hσw).2.symm)
            exact hσ.dotProduct_mulVec_zero_iff.mp hσw0
          -- For any `v`, `v - (star φ ⬝ᵥ v) φ ⊥ φ`, so `σ *ᵥ v = (star φ ⬝ᵥ v) • (σ *ᵥ φ)`.
          have hσ_mulVec : ∀ v : (V → Bool) → ℂ,
              σ *ᵥ v = (star φ.ofLp ⬝ᵥ v) • (σ *ᵥ φ.ofLp) := by
            intro v
            have horth : star φ.ofLp ⬝ᵥ (v - (star φ.ofLp ⬝ᵥ v) • φ.ofLp) = 0 := by
              rw [dotProduct_sub, dotProduct_smul, hφ1, smul_eq_mul, mul_one, sub_self]
            have h0 := hker _ horth
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at h0
            exact sub_eq_zero.mp h0
          -- Show `σ *ᵥ φ = lam • φ`.
          let lam : ℂ := star φ.ofLp ⬝ᵥ (σ *ᵥ φ.ofLp)
          have hσφ : σ *ᵥ φ.ofLp = lam • φ.ofLp := by
            let w := σ *ᵥ φ.ofLp - lam • φ.ofLp
            have hw_orth : star φ.ofLp ⬝ᵥ w = 0 := by
              dsimp only [w, lam]
              rw [dotProduct_sub, dotProduct_smul, hφ1, smul_eq_mul, mul_one, sub_self]
            have hσw0 := hker w hw_orth
            have hw_dot_σφ : star w ⬝ᵥ (σ *ᵥ φ.ofLp) = 0 := by
              have h1 : star w ⬝ᵥ (σ *ᵥ φ.ofLp) = star (star φ.ofLp ⬝ᵥ (σᴴ *ᵥ w)) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                  star_sum, star_mul, star_star, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              rw [h1, hσ.isHermitian.eq, hσw0, dotProduct_zero, star_zero]
            have hww0 : star w ⬝ᵥ w = 0 := by
              have hw_φ : star w ⬝ᵥ φ.ofLp = 0 := by
                have hsym : star w ⬝ᵥ φ.ofLp = star (star φ.ofLp ⬝ᵥ w) := by
                  simp [dotProduct, star_sum, star_mul, mul_comm]
                rw [hsym, hw_orth, star_zero]
              dsimp only [w]
              rw [dotProduct_sub, dotProduct_smul, hw_dot_σφ, hw_φ, smul_zero, sub_zero]
            have hw0 : w = 0 := by
              funext x
              have hre : ∑ y : V → Bool, ‖w y‖ ^ 2 = 0 := by
                have hdot : ((∑ y : V → Bool, ‖w y‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
                  rw [dotProduct, Complex.ofReal_sum]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
                    Complex.normSq_eq_norm_sq]
                rw [hww0] at hdot; exact_mod_cast hdot
              have hle := Finset.single_le_sum (f := fun y : V → Bool => ‖w y‖ ^ 2)
                (fun y _ => sq_nonneg _) (Finset.mem_univ x)
              exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w x‖, norm_nonneg (w x)])
            exact sub_eq_zero.mp hw0
          have hσ_eq : σ = lam • pureState φ := by
            ext x y
            have h1 := congrFun (hσ_mulVec (Pi.single y 1)) x
            have hLHS : (σ *ᵥ Pi.single y 1) x = σ x y := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            have hdot : star φ.ofLp ⬝ᵥ Pi.single y (1 : ℂ) = star (φ.ofLp y) := by
              simp [dotProduct, Pi.single_apply]
            rw [hLHS, hdot, hσφ] at h1
            simp only [Pi.smul_apply, smul_eq_mul] at h1
            simp only [Matrix.smul_apply, Cslib.Quantum.pureState_apply, smul_eq_mul]
            linear_combination h1
          have hlam_eq : lam = (t : ℂ) := by
            have := congrArg Matrix.trace hσ_eq
            rw [htr, Matrix.trace_smul, Cslib.Quantum.trace_pureState, hφ] at this
            simpa using this.symm
          rw [hσ_eq, hlam_eq]
        obtain ⟨r₀, hr₀, hσ₀⟩ := hpsd_prop h0 h1 hsum
        obtain ⟨r₁, hr₁, hσ₁⟩ := hpsd_prop h1 h0 (by rwa [add_comm])
        have hsum_r : r₀ + r₁ = r := by
          rw [hσ₀, hσ₁] at htr_eq
          simp only [Matrix.trace_smul, Cslib.Quantum.trace_pureState, hφ, one_pow,
            Complex.ofReal_one, smul_eq_mul, mul_one, ← Complex.ofReal_add] at htr_eq
          exact_mod_cast htr_eq
        by_cases hpos0 : 0 < r₀
        · exact Or.inl ⟨r₀, hpos0, hσ₀⟩
        · exact Or.inr ⟨r₁, by linarith, hσ₁⟩
      -- Apply `hsplit_psd` to the two measurement branches!
      have hpsd_branch : ∀ b : Bool,
          ((next b).eval (localOp u (a.proj b) *
            pureState (WithLp.toLp 2 (tensorOp C *ᵥ (graphState G').ofLp)) *
            (localOp u (a.proj b))ᴴ)).PosSemidef := by
        intro b
        have h1 : localOp u (a.proj b) *
            pureState (WithLp.toLp 2 (tensorOp C *ᵥ (graphState G').ofLp)) *
            (localOp u (a.proj b))ᴴ =
          pureState (WithLp.toLp 2
            (localOp u (a.proj b) *ᵥ (tensorOp C *ᵥ (graphState G').ofLp))) :=
          mul_pureState_mul_conjTranspose _ _
        rw [h1]
        have h2 : ∀ v : EuclideanSpace ℂ (V → Bool), pureState v =
            (Matrix.of fun x (z : V → Bool) => if z = (fun _ => false) then v.ofLp x else 0) *
            (Matrix.of fun x (z : V → Bool) => if z = (fun _ => false) then v.ofLp x else 0)ᴴ := by
          intro v; ext x y
          simp only [Cslib.Quantum.pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply]
          rw [Finset.sum_eq_single (fun _ => false)]
          · simp
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2]
        exact hbranch_pos (next b) _
      have hstep_b : ∀ (b : Bool) (r_b : ℝ), 0 < r_b →
          (next b).eval (localOp u (a.proj b) *
            pureState (WithLp.toLp 2 (tensorOp C *ᵥ (graphState G').ofLp)) *
            (localOp u (a.proj b))ᴴ) = (r_b : ℂ) • pureState φ →
          ∃ (A₁ : Finset V) (G₁ : SimpleGraph V) (C₁ : V → Matrix Bool Bool ℂ) (c : ℂ),
            GraphCLOCCState G A₁ G₁ ∧
            (∀ v, IsSingleQubitClifford (C₁ v)) ∧
            c ≠ 0 ∧
            tensorOp C₁ *ᵥ (graphState G₁).ofLp = c • φ.ofLp := by
        intro b r_b hrb hev
        have heval_smul : ∀ (Q : CLOCCProtocol V) (c : ℂ)
            (σ : Matrix (V → Bool) (V → Bool) ℂ), Q.eval (c • σ) = c • Q.eval σ := by
          intro Q c
          induction Q with
          | done => intro σ; rfl
          | clifford _ _ _ _ ihQ =>
            intro σ; simp [CLOCCProtocol.eval_clifford, ihQ]
          | measure _ _ _ ihQ =>
            intro σ; simp [CLOCCProtocol.eval_measure, ihQ, smul_add]
        have hsc_half : ∀ v : (V → Bool) → ℂ,
            pureState (WithLp.toLp 2 ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • v)) =
              ((2 : ℂ)⁻¹) • pureState (WithLp.toLp 2 v) := by
          intro v; ext x y
          simp only [Cslib.Quantum.pureState_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.smul_apply, star_mul]
          have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
              (2 : ℂ)⁻¹ := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (by norm_num)]
            push_cast; rfl
          linear_combination v x * star (v y) * hsq
        rw [mul_pureState_mul_conjTranspose, Matrix.mulVec_mulVec, hpull b,
          ← Matrix.mulVec_mulVec] at hev
        cases ha' : a'
        · rw [ha'] at hev
          by_cases hiso : ∀ w, ¬ G'.Adj u w
          · rw [xMeasure_mulVec_graphState_of_isolated G' u hiso] at hev
            rcases hbx : xor b s with _ | _
            · rw [hbx] at hev
              simp only [Bool.false_eq_true, ↓reduceIte] at hev
              exact ih b A G' C r_b hstate hC hrb hev
            · rw [hbx] at hev
              simp only [↓reduceIte, Matrix.mulVec_zero] at hev
              have hzero_eval : ∀ (Q : CLOCCProtocol V), Q.eval 0 = 0 := by
                intro Q; induction Q with
                | done => rfl
                | clifford _ _ _ _ ihQ => simp [CLOCCProtocol.eval_clifford, ihQ]
                | measure _ _ _ ihQ => simp [CLOCCProtocol.eval_measure, ihQ]
              have hp0 : pureState (WithLp.toLp 2 (0 : (V → Bool) → ℂ)) = 0 := by
                ext x y; simp [Cslib.Quantum.pureState_apply]
              rw [hp0, hzero_eval] at hev
              have htr := congrArg Matrix.trace hev
              rw [Matrix.trace_zero, Matrix.trace_smul, Cslib.Quantum.trace_pureState, hφ] at htr
              simp only [one_pow, Complex.ofReal_one, smul_eq_mul, mul_one] at htr
              exact absurd (Complex.ofReal_eq_zero.mp htr.symm) (ne_of_gt hrb)
          · push Not at hiso
            obtain ⟨w, huw⟩ := hiso
            have huA : u ∈ A := by by_contra hu'; exact hstate.1 u hu' w huw
            have hwA : w ∈ A := by
              by_contra hw'; exact hstate.1 w hw' u ((G'.adj_comm _ _).mp huw)
            obtain ⟨U, hU, hX⟩ := xMeasure_mulVec_graphState_of_adj G' huw (xor b s)
            let C' : V → Matrix Bool Bool ℂ := fun v => C v * (U v)ᴴ
            have hC' : ∀ v, IsSingleQubitClifford (C' v) :=
              fun v => (hC v).mul (hU v).conjTranspose
            have hUinv : tensorOp (fun v => (U v)ᴴ) * tensorOp U = 1 := by
              rw [tensorOp_mul]
              have h1 : (fun v => (U v)ᴴ * U v) = fun _ => 1 := funext fun v => by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp (hU v).mem_unitaryGroup
              rw [h1, tensorOp_one]
            have hvec : tensorOp C *ᵥ (localOp u (PauliAxis.X.proj (xor b s)) *ᵥ
                (graphState G').ofLp) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
                (tensorOp C' *ᵥ (graphState (deleteVertex
                  (localComplement (localComplement G' w) u) u)).ofLp) := by
              calc tensorOp C *ᵥ (localOp u (PauliAxis.X.proj (xor b s)) *ᵥ (graphState G').ofLp)
                  = (tensorOp C * (tensorOp (fun v => (U v)ᴴ) * tensorOp U)) *ᵥ
                      (localOp u (PauliAxis.X.proj (xor b s)) *ᵥ (graphState G').ofLp) := by
                    rw [hUinv, mul_one]
                _ = (tensorOp C * tensorOp (fun v => (U v)ᴴ)) *ᵥ
                      (tensorOp U *ᵥ (localOp u (PauliAxis.X.proj (xor b s)) *ᵥ
                        (graphState G').ofLp)) := by
                    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
                _ = tensorOp C' *ᵥ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
                      (graphState (deleteVertex
                        (localComplement (localComplement G' w) u) u)).ofLp) := by
                    rw [tensorOp_mul, hX]
                _ = _ := Matrix.mulVec_smul _ _ _
            rw [hvec, hsc_half, heval_smul] at hev
            have hev2 : (next b).eval (pureState (WithLp.toLp 2 (tensorOp C' *ᵥ
                (graphState (deleteVertex (localComplement (localComplement G' w) u) u)).ofLp))) =
                ((2 * r_b : ℝ) : ℂ) • pureState φ := by
              have := congrArg ((2 : ℂ) • ·) hev
              have h2inv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
              rw [smul_smul, smul_smul, h2inv, one_smul] at this
              rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
              exact this
            have hstate' := graphCLOCCState_deleteVertex
              (graphCLOCCState_localComplement (graphCLOCCState_localComplement hstate hwA) huA) u
            exact ih b (A.erase u) _ C' (2 * r_b) hstate' hC' (by linarith) hev2
        · rw [ha'] at hev
          obtain ⟨U, hU, hY⟩ := yMeasure_mulVec_graphState G' u (xor b s)
          let C' : V → Matrix Bool Bool ℂ := fun v => C v * (U v)ᴴ
          have hC' : ∀ v, IsSingleQubitClifford (C' v) :=
            fun v => (hC v).mul (hU v).conjTranspose
          have hUinv : tensorOp (fun v => (U v)ᴴ) * tensorOp U = 1 := by
            rw [tensorOp_mul]
            have h1 : (fun v => (U v)ᴴ * U v) = fun _ => 1 := funext fun v => by
              simpa [Matrix.star_eq_conjTranspose] using
                Matrix.mem_unitaryGroup_iff'.mp (hU v).mem_unitaryGroup
            rw [h1, tensorOp_one]
          have hvec : tensorOp C *ᵥ (localOp u (PauliAxis.Y.proj (xor b s)) *ᵥ
              (graphState G').ofLp) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (tensorOp C' *ᵥ (graphState (deleteVertex (localComplement G' u) u)).ofLp) := by
            calc tensorOp C *ᵥ (localOp u (PauliAxis.Y.proj (xor b s)) *ᵥ (graphState G').ofLp)
                = (tensorOp C * (tensorOp (fun v => (U v)ᴴ) * tensorOp U)) *ᵥ
                    (localOp u (PauliAxis.Y.proj (xor b s)) *ᵥ (graphState G').ofLp) := by
                  rw [hUinv, mul_one]
              _ = (tensorOp C * tensorOp (fun v => (U v)ᴴ)) *ᵥ
                    (tensorOp U *ᵥ (localOp u (PauliAxis.Y.proj (xor b s)) *ᵥ
                      (graphState G').ofLp)) := by
                  rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
              _ = tensorOp C' *ᵥ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
                    (graphState (deleteVertex (localComplement G' u) u)).ofLp) := by
                  rw [tensorOp_mul, hY]
              _ = _ := Matrix.mulVec_smul _ _ _
          rw [hvec, hsc_half, heval_smul] at hev
          have hev2 : (next b).eval (pureState (WithLp.toLp 2 (tensorOp C' *ᵥ
              (graphState (deleteVertex (localComplement G' u) u)).ofLp))) =
              ((2 * r_b : ℝ) : ℂ) • pureState φ := by
            have := congrArg ((2 : ℂ) • ·) hev
            have h2inv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
            rw [smul_smul, smul_smul, h2inv, one_smul] at this
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
            exact this
          by_cases huA : u ∈ A
          · have hstate' := graphCLOCCState_deleteVertex
              (graphCLOCCState_localComplement hstate huA) u
            exact ih b (A.erase u) _ C' (2 * r_b) hstate' hC' (by linarith) hev2
          · have hG'eq : deleteVertex (localComplement G' u) u = G' := by
              rw [localComplement_eq_self_of_isolated G' u (hstate.1 u huA),
                deleteVertex_eq_self_of_isolated G' u (hstate.1 u huA)]
            rw [hG'eq] at hev2
            exact ih b A G' C' (2 * r_b) hstate hC' (by linarith) hev2
        · rw [ha'] at hev
          let U := zMeasureCorrection G' u (xor b s)
          have hU := zMeasureCorrection_isClifford G' u (xor b s)
          let C' : V → Matrix Bool Bool ℂ := fun v => C v * (U v)ᴴ
          have hC' : ∀ v, IsSingleQubitClifford (C' v) :=
            fun v => (hC v).mul (hU v).conjTranspose
          have hUinv : tensorOp (fun v => (U v)ᴴ) * tensorOp U = 1 := by
            rw [tensorOp_mul]
            have h1 : (fun v => (U v)ᴴ * U v) = fun _ => 1 := funext fun v => by
              simpa [Matrix.star_eq_conjTranspose] using
                Matrix.mem_unitaryGroup_iff'.mp (hU v).mem_unitaryGroup
            rw [h1, tensorOp_one]
          have hvec : tensorOp C *ᵥ (localOp u (PauliAxis.Z.proj (xor b s)) *ᵥ
              (graphState G').ofLp) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (tensorOp C' *ᵥ (graphState (deleteVertex G' u)).ofLp) := by
            calc tensorOp C *ᵥ (localOp u (PauliAxis.Z.proj (xor b s)) *ᵥ (graphState G').ofLp)
                = (tensorOp C * (tensorOp (fun v => (U v)ᴴ) * tensorOp U)) *ᵥ
                    (localOp u (PauliAxis.Z.proj (xor b s)) *ᵥ (graphState G').ofLp) := by
                  rw [hUinv, mul_one]
              _ = (tensorOp C * tensorOp (fun v => (U v)ᴴ)) *ᵥ
                    (tensorOp U *ᵥ (localOp u (PauliAxis.Z.proj (xor b s)) *ᵥ
                      (graphState G').ofLp)) := by
                  rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
              _ = tensorOp C' *ᵥ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
                    (graphState (deleteVertex G' u)).ofLp) := by
                  rw [tensorOp_mul, zMeasure_mulVec_graphState]
              _ = _ := Matrix.mulVec_smul _ _ _
          rw [hvec, hsc_half, heval_smul] at hev
          have hev2 : (next b).eval (pureState (WithLp.toLp 2 (tensorOp C' *ᵥ
              (graphState (deleteVertex G' u)).ofLp))) = ((2 * r_b : ℝ) : ℂ) • pureState φ := by
            have := congrArg ((2 : ℂ) • ·) hev
            have h2inv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
            rw [smul_smul, smul_smul, h2inv, one_smul] at this
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
            exact this
          exact ih b (A.erase u) (deleteVertex G' u) C' (2 * r_b)
            (graphCLOCCState_deleteVertex hstate u) hC' (by linarith) hev2
      rcases hsplit_psd (hpsd_branch false) (hpsd_branch true) heval with
        ⟨r₀, hr₀, hbr⟩ | ⟨r₁, hr₁, hbr⟩
      · exact hstep_b false r₀ hr₀ hbr
      · exact hstep_b true r₁ hr₁ hbr
  obtain ⟨P, hP⟩ := h
  obtain ⟨A, G', C, c, hstate, hC, hcne, heq⟩ :=
    hmain P Finset.univ G (fun _ => 1) 1 (graphCLOCCState_init G)
      (fun _ => isSingleQubitClifford_one) zero_lt_one (by
        rw [tensorOp_one, Matrix.one_mulVec]
        simpa using hP)
  exact ⟨A, G', C, c, hstate.1, hstate.2, hC, hcne, heq⟩

end VertexDeletionAndPauliMeasurements

end Papers.arxiv_2309_09956
