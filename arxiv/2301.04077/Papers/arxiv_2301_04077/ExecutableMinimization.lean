module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_04077.Defs
public import Papers.arxiv_2301_04077.DenseLinearAlgebra
public import Papers.arxiv_2301_04077.M2MA
public import Papers.arxiv_2301_04077.MinimizationAndLearning
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Executable Sakarovitch Minimization for M2MAs and Multiplicity Automata

This module formalizes the executable Sakarovitch minimization algorithm (`main.tex:48,124,223`)
of Nevin George, *ALMA: Automata Learner using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`):

* `computeReachPrefixes`, `computeObsSuffixes`: computable basis extraction for the reachable
  state space and observable co-state space via row-echelon selection (`selectIndependentIndices`);
* `minimizeMultiplicityAutomaton`, `minimizeM2MA`: computable Sakarovitch minimization returning
  a minimal dimension `r`, equivalent automaton via `beimelHypothesis` and `gaussJordanInv`, and
  invertible `r × r` Hankel table witness `(prefixes, suffixes)`;
* `minimizeMultiplicityAutomaton_spec`, `minimizeM2MA_spec`: exact correctness and minimality;
* `exampleM2MAWithDummy_minimized`: concrete 4-state M2MA witness minimized to dimension `3`.
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata Cslib.Automata.Weighted Matrix

section ExecutableMinimization

variable {K Sym : Type*} [Field K]

/-- Result of Sakarovitch minimization: minimal dimension `dim`, equivalent automaton
`automaton`, and invertible `dim × dim` observation-table witness `(prefixes, suffixes)`. -/
structure MinimizedAutomaton (K Sym : Type*) where
  /-- Minimal dimension (rank of the Hankel matrix) of the minimized automaton. -/
  dim : ℕ
  /-- Minimized multiplicity automaton of dimension `dim`. -/
  automaton : MultiplicityAutomaton K Sym dim
  /-- Linearly independent reachable prefix basis words for the Hankel witness. -/
  prefixes : Fin dim → List Sym
  /-- Linearly independent observable suffix basis words for the Hankel witness. -/
  suffixes : Fin dim → List Sym

private theorem isUnit_of_mulVecLin_ker_eq_bot_exec {r : ℕ}
    {M : Matrix (Fin r) (Fin r) K} (hker : LinearMap.ker M.mulVecLin = ⊥) :
    IsUnit M := by
  have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let eLin : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
  let HN : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' eLin.symm.toLinearMap
  have hMN : M * HN = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hHN : HN *ᵥ v = eLin.symm v :=
      congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' eLin.symm.toLinearMap)) v
    rw [hHN]
    exact LinearEquiv.apply_symm_apply eLin v
  have hNM : HN * M = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hHN : HN *ᵥ (M *ᵥ v) = eLin.symm (eLin v) :=
      congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' eLin.symm.toLinearMap)) (eLin v)
    rw [hHN]
    exact LinearEquiv.symm_apply_apply eLin v
  exact ⟨⟨M, HN, hMN, hNM⟩, rfl⟩

private theorem card_le_of_linearIndependent_fin_exec {m n : ℕ}
    {v : Fin m → (Fin n → K)} (hli : LinearIndependent K v) : m ≤ n := by
  let f : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun c₁ c₂ => by
        ext j
        simp only [Finset.sum_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    ext i
    exact Fintype.linearIndependent_iff.mp hli c hc i
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fin_fun] using hle

private def selectList [DecidableEq K] {m : ℕ} (v : List Sym → (Fin m → K))
    (cand : List (List Sym)) : List (List Sym) :=
  (selectIndependentIndices (fun i : Fin cand.length => v cand[i])).map fun i => cand[i]

private theorem selectList_spec [DecidableEq K] {m : ℕ} (v : List Sym → (Fin m → K))
    (cand : List (List Sym)) :
    let L' := selectList v cand
    LinearIndependent K (fun i : Fin L'.length => v L'[i]) ∧
      Submodule.span K (Set.range fun i : Fin L'.length => v L'[i]) =
        Submodule.span K (Set.range fun i : Fin cand.length => v cand[i]) := by
  let idx := selectIndependentIndices (fun i : Fin cand.length => v cand[i])
  have hspec := selectIndependentIndices_spec (fun i : Fin cand.length => v cand[i])
  let L' := selectList v cand
  have hlen : L'.length = idx.length := List.length_map _
  have hget : ∀ (a : Fin idx.length), L'[Fin.cast hlen.symm a] = cand[idx[a]] := by
    intro a
    simp [L', selectList, idx]
    rfl
  have hli : LinearIndependent K (fun i : Fin L'.length => v L'[i]) := by
    let e : Fin L'.length ≃ Fin idx.length :=
      { toFun := Fin.cast hlen
        invFun := Fin.cast hlen.symm
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    rw [← linearIndependent_equiv e.symm]
    have hfun : (fun i : Fin L'.length => v L'[i]) ∘ e.symm =
        (fun a : Fin idx.length => v cand[idx[a]]) := by
      ext a x
      change v L'[Fin.cast hlen.symm a] x = v cand[idx[a]] x
      rw [hget a]
    rw [hfun]
    exact hspec.1
  have hspan : Submodule.span K (Set.range fun i : Fin L'.length => v L'[i]) =
      Submodule.span K (Set.range fun i : Fin cand.length => v cand[i]) := by
    have hrange : (Set.range fun i : Fin L'.length => v L'[i]) =
        (Set.range fun a : Fin idx.length => v cand[idx[a]]) := by
      ext u
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨Fin.cast hlen i, ?_⟩
        have hi : Fin.cast hlen.symm (Fin.cast hlen i) = i := Fin.ext rfl
        have h1 : L'[i] = cand[idx[Fin.cast hlen i]] :=
          (congrArg (fun k : Fin L'.length => L'[k]) hi.symm).trans (hget (Fin.cast hlen i))
        rw [h1]
      · rintro ⟨a, rfl⟩
        exact ⟨Fin.cast hlen.symm a, congrArg v (hget a)⟩
    rw [hrange]
    exact hspec.2
  exact ⟨hli, hspan⟩

private theorem linearIndependent_list_congr {m : ℕ} (v : List Sym → (Fin m → K))
    {L₁ L₂ : List (List Sym)} (h : L₁ = L₂)
    (hli : LinearIndependent K (fun i : Fin L₁.length => v L₁[i])) :
    LinearIndependent K (fun i : Fin L₂.length => v L₂[i]) := by
  subst h
  exact hli

private theorem iterate_selectList_spec [DecidableEq K] {m : ℕ}
    (v : List Sym → (Fin m → K)) (expand : List (List Sym) → List (List Sym))
    (h0_ne : v [] ≠ 0) :
    let step : List (List Sym) → List (List Sym) := fun L => selectList v (L ++ expand L)
    let init := selectList v [[]]
    let Lf := step^[m] init
    LinearIndependent K (fun i : Fin Lf.length => v Lf[i]) ∧
      ∃ L : List (List Sym),
        Submodule.span K (Set.range fun i : Fin L.length => v L[i]) ≤
          Submodule.span K (Set.range fun i : Fin Lf.length => v Lf[i]) ∧
        v [] ∈ Submodule.span K (Set.range fun i : Fin L.length => v L[i]) ∧
        ∀ x ∈ expand L, v x ∈ Submodule.span K (Set.range fun i : Fin L.length => v L[i]) := by
  let step : List (List Sym) → List (List Sym) := fun L => selectList v (L ++ expand L)
  let init := selectList v [[]]
  let V : List (List Sym) → Submodule K (Fin m → K) :=
    fun L => Submodule.span K (Set.range fun i : Fin L.length => v L[i])
  have hinit_spec := selectList_spec v [[]]
  have h0_mem : v [] ∈ V init := by
    change v [] ∈ Submodule.span K (Set.range fun i : Fin init.length => v init[i])
    rw [hinit_spec.2]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hstep_sub : ∀ L : List (List Sym), V L ≤ V (step L) := by
    intro L
    change Submodule.span K (Set.range fun i : Fin L.length => v L[i]) ≤
      Submodule.span K (Set.range fun i : Fin (selectList v (L ++ expand L)).length =>
        v (selectList v (L ++ expand L))[i])
    rw [(selectList_spec v (L ++ expand L)).2, Submodule.span_le]
    rintro u ⟨i, rfl⟩
    have hmem : L[i] ∈ L ++ expand L := List.mem_append_left _ (List.getElem_mem _)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    exact Submodule.subset_span ⟨⟨j, hj⟩, congrArg v hjeq⟩
  have hmono : ∀ a b : ℕ, a ≤ b → V (step^[a] init) ≤ V (step^[b] init) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right a d)).trans (hstep_sub (step^[a + d] init))
  have hli_iter : ∀ k : ℕ,
      LinearIndependent K (fun i : Fin (step^[k] init).length => v (step^[k] init)[i]) := by
    intro k
    cases k with
    | zero => simpa [init] using hinit_spec.1
    | succ k =>
      have hsucc : step^[k + 1] init = selectList v (step^[k] init ++ expand (step^[k] init)) :=
        Function.iterate_succ_apply' step k init
      exact linearIndependent_list_congr v hsucc.symm (selectList_spec v _).1
  have hfin_iter : ∀ k : ℕ, (step^[k] init).length ≤ Module.finrank K (V (step^[k] init)) := by
    intro k
    let L := step^[k] init
    let map : (Fin L.length → K) →ₗ[K] V L :=
      { toFun := fun c => ⟨∑ i : Fin L.length, c i • v L[i],
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
        map_add' := fun c₁ c₂ => by
          ext j
          simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, add_smul,
            Finset.sum_add_distrib]
        map_smul' := fun a c => by
          ext j
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.sum_apply, Finset.mul_sum, mul_assoc] }
    have hinj : Function.Injective map := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have h0 : ∑ i : Fin L.length, c i • v L[i] = 0 := congrArg Subtype.val hc
      ext i
      exact Fintype.linearIndependent_iff.mp (hli_iter k) c h0 i
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  have hinit_ne : init ≠ [] := by
    intro he
    rw [he] at h0_mem
    have hbot : V [] = ⊥ := by simp [V, Set.range_eq_empty]
    rw [hbot] at h0_mem
    exact h0_ne h0_mem
  have hinit_pos : 1 ≤ init.length := List.length_pos_of_ne_nil hinit_ne
  by_cases hex : ∃ k < m, V (step^[k + 1] init) ≤ V (step^[k] init)
  · obtain ⟨k, hkm, hk⟩ := hex
    refine ⟨hli_iter m, step^[k] init, hmono k m (Nat.le_of_lt hkm),
      hmono 0 k (Nat.zero_le k) h0_mem, ?_⟩
    intro x hx
    apply hk
    have hmem_step : v x ∈ V (step (step^[k] init)) := by
      dsimp only [V, step]
      rw [(selectList_spec v _).2]
      have hmem : x ∈ step^[k] init ++ expand (step^[k] init) := List.mem_append_right _ hx
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      exact Submodule.subset_span ⟨⟨j, hj⟩, congrArg v hjeq⟩
    rwa [← Function.iterate_succ_apply' step k init] at hmem_step
  · exfalso
    have hstrict : ∀ k < m, V (step^[k] init) < V (step^[k + 1] init) := by
      intro k hkm
      refine lt_of_le_of_ne (hmono k (k + 1) (Nat.le_succ k)) fun heq => hex ⟨k, hkm, ?_⟩
      rw [heq]
    have hrank : ∀ k ≤ m, k + 1 ≤ Module.finrank K (V (step^[k] init)) := by
      intro k hk
      induction k with
      | zero => exact hinit_pos.trans (hfin_iter 0)
      | succ k ih =>
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k hk)
        have ih' := ih (Nat.le_of_lt hk)
        omega
    have hm1 := hrank m le_rfl
    have hle : Module.finrank K (V (step^[m] init)) ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V (step^[m] init))
    omega

/-- One reachability-basis expansion step along `alphabet`. -/
def reachStepPrefixes [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym) (P : List (List Sym)) :
    List (List Sym) :=
  selectList (stateVec A) (P ++ P.flatMap fun p => alphabet.map fun a => p ++ [a])

/-- **Unfolding equation for `reachStepPrefixes`** (`main.tex:223`): selects linearly independent
reachable-prefix candidates via `selectIndependentIndices` on `stateVec A`. -/
theorem reachStepPrefixes_eq [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym)
    (P cand : List (List Sym))
    (hcand : cand = P ++ P.flatMap fun p => alphabet.map fun a => p ++ [a]) :
    reachStepPrefixes A alphabet P =
      (selectIndependentIndices (fun i : Fin cand.length => stateVec A cand[i])).map
        fun i => cand[i] := by
  subst hcand
  rfl

/-- Computably extract a linearly independent prefix basis spanning all reachable state vectors
of `A` (`main.tex:223`). -/
def computeReachPrefixes [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym) : List (List Sym) :=
  (reachStepPrefixes A alphabet)^[n] (selectList (stateVec A) [[]])

private theorem reachSpan_closed_implies_all {n : ℕ} (A : MultiplicityAutomaton K Sym n)
    (P : List (List Sym))
    (h0 : stateVec A [] ∈ Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i]))
    (hstep : ∀ p ∈ P, ∀ a : Sym, stateVec A (p ++ [a]) ∈
      Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i])) :
    ∀ w : List Sym, stateVec A w ∈
      Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i]) := by
  let V := Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i])
  have hmul : ∀ v ∈ V, ∀ a : Sym, v ᵥ* A.mu a ∈ V := by
    intro v hv a
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← stateVec_append_singleton]
      exact hstep P[i] (List.getElem_mem _) a
    | zero => simp [V]
    | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact Submodule.add_mem V hx hy
    | smul c x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem V c hx
  intro w
  induction w using List.reverseRecOn with
  | nil => exact h0
  | append_singleton w a ih =>
    rw [stateVec_append_singleton]
    exact hmul _ ih a

private theorem computeReachPrefixes_spec [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym)
    (halph : ∀ a : Sym, a ∈ alphabet) :
    let P := computeReachPrefixes A alphabet
    LinearIndependent K (fun i : Fin P.length => stateVec A P[i]) ∧
      ∀ w : List Sym, stateVec A w ∈
        Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i]) := by
  by_cases hzero : stateVec A [] = 0
  · refine ⟨?_, ?_⟩
    · cases n with
      | zero => exact (selectList_spec (stateVec A) [[]]).1
      | succ k =>
        have hsucc : computeReachPrefixes A alphabet =
            selectList (stateVec A)
              ((reachStepPrefixes A alphabet)^[k] (selectList (stateVec A) [[]]) ++
              ((reachStepPrefixes A alphabet)^[k] (selectList (stateVec A) [[]])).flatMap
                fun p => alphabet.map fun a => p ++ [a]) :=
          Function.iterate_succ_apply' (reachStepPrefixes A alphabet) k _
        exact linearIndependent_list_congr (stateVec A) hsucc.symm
          (selectList_spec (stateVec A) _).1
    · intro w
      have hw : stateVec A w = 0 := by
        induction w using List.reverseRecOn with
        | nil => exact hzero
        | append_singleton w a ih => rw [stateVec_append_singleton, ih, Matrix.zero_vecMul]
      rw [hw]
      exact Submodule.zero_mem _
  · have h := iterate_selectList_spec (stateVec A)
      (fun P => P.flatMap fun p => alphabet.map fun a => p ++ [a]) hzero
    refine ⟨h.1, ?_⟩
    obtain ⟨L, hLsub, h0L, hLstep⟩ := h.2
    have hall : ∀ w : List Sym, stateVec A w ∈
        Submodule.span K (Set.range fun i : Fin L.length => stateVec A L[i]) := by
      refine reachSpan_closed_implies_all A L h0L fun p hp a => hLstep (p ++ [a]) ?_
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨a, halph a, rfl⟩⟩
    exact fun w => hLsub (hall w)

/-- Observation vector of suffix `s` against prefix basis `P`:
`(obsVec A P s) i = A.series (P[i] ++ s)`. -/
def obsVec {n : ℕ} (A : MultiplicityAutomaton K Sym n)
    (P : List (List Sym)) (s : List Sym) : Fin P.length → K :=
  fun i => A.series (P[i] ++ s)

/-- One observability-basis expansion step along `alphabet`. -/
def obsStepSuffixes [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym)
    (P S : List (List Sym)) : List (List Sym) :=
  selectList (obsVec A P) (S ++ S.flatMap fun s => alphabet.map fun a => a :: s)

/-- Computably extract a linearly independent suffix basis spanning all observation vectors
`obsVec A P s` (`main.tex:223`). -/
def computeObsSuffixes [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym)
    (P : List (List Sym)) : List (List Sym) :=
  (obsStepSuffixes A alphabet P)^[P.length] (selectList (obsVec A P) [[]])

private theorem obsSpan_closed_implies_all {n : ℕ} (A : MultiplicityAutomaton K Sym n)
    (P S : List (List Sym))
    (hP_span : ∀ w : List Sym, stateVec A w ∈
      Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i]))
    (h0 : obsVec A P [] ∈ Submodule.span K (Set.range fun j : Fin S.length => obsVec A P S[j]))
    (hstep : ∀ s ∈ S, ∀ a : Sym, obsVec A P (a :: s) ∈
      Submodule.span K (Set.range fun j : Fin S.length => obsVec A P S[j])) :
    ∀ s : List Sym, obsVec A P s ∈
      Submodule.span K (Set.range fun j : Fin S.length => obsVec A P S[j]) := by
  let V := Submodule.span K (Set.range fun j : Fin S.length => obsVec A P S[j])
  have hshift : ∀ a : Sym, ∀ v ∈ V,
      ∃ L : (Fin P.length → K) →ₗ[K] (Fin P.length → K),
        (∀ s : List Sym, L (obsVec A P s) = obsVec A P (a :: s)) ∧ L v ∈ V := by
    intro a v hv
    have hex : ∀ i : Fin P.length, ∃ c : Fin P.length → K,
        stateVec A (P[i] ++ [a]) = ∑ i' : Fin P.length, c i' • stateVec A P[i'] := by
      intro i
      have hmem := hP_span (P[i] ++ [a])
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    choose c hc using hex
    let L : (Fin P.length → K) →ₗ[K] (Fin P.length → K) :=
      { toFun := fun u i => ∑ i' : Fin P.length, c i i' * u i'
        map_add' := fun u₁ u₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u => by ext i; simp [mul_left_comm, Finset.mul_sum] }
    have hLobs : ∀ s : List Sym, L (obsVec A P s) = obsVec A P (a :: s) := by
      intro s
      ext i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, obsVec]
      have h1 : A.series (P[i] ++ a :: s) = stateVec A (P[i] ++ [a]) ⬝ᵥ A.tail s := by
        rw [← series_append_eq_stateVec_dotProduct_tail, List.append_assoc, List.singleton_append]
      calc
        ∑ i' : Fin P.length, c i i' * A.series (P[i'] ++ s)
          = ∑ i' : Fin P.length, c i i' * (stateVec A P[i'] ⬝ᵥ A.tail s) := by
              simp only [series_append_eq_stateVec_dotProduct_tail]
        _ = (∑ i' : Fin P.length, c i i' • stateVec A P[i']) ⬝ᵥ A.tail s := by
              simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              simp_rw [Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
        _ = stateVec A (P[i] ++ [a]) ⬝ᵥ A.tail s := by rw [← hc i]
        _ = A.series (P[i] ++ a :: s) := h1.symm
    refine ⟨L, hLobs, ?_⟩
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [hLobs]
      exact hstep S[j] (List.getElem_mem _) a
    | zero => simp [V]
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem V hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem V r hx
  intro s
  induction s with
  | nil => exact h0
  | cons a s ih =>
    obtain ⟨L, hLobs, hLV⟩ := hshift a (obsVec A P s) ih
    rwa [hLobs] at hLV

private theorem computeObsSuffixes_spec [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym)
    (halph : ∀ a : Sym, a ∈ alphabet) (P : List (List Sym))
    (hP_span : ∀ w : List Sym, stateVec A w ∈
      Submodule.span K (Set.range fun i : Fin P.length => stateVec A P[i])) :
    let S := computeObsSuffixes A alphabet P
    LinearIndependent K (fun j : Fin S.length => obsVec A P S[j]) ∧
      ∀ s : List Sym, obsVec A P s ∈
        Submodule.span K (Set.range fun j : Fin S.length => obsVec A P S[j]) := by
  by_cases hzero : obsVec A P [] = 0
  · refine ⟨?_, ?_⟩
    · have hli_iter : ∀ k : ℕ, LinearIndependent K (fun j :
          Fin ((obsStepSuffixes A alphabet P)^[k] (selectList (obsVec A P) [[]])).length =>
            obsVec A P ((obsStepSuffixes A alphabet P)^[k] (selectList (obsVec A P) [[]]))[j]) := by
        intro k
        cases k with
        | zero => exact (selectList_spec (obsVec A P) [[]]).1
        | succ k =>
          have hsucc : (obsStepSuffixes A alphabet P)^[k + 1] (selectList (obsVec A P) [[]]) =
              selectList (obsVec A P) _ :=
            Function.iterate_succ_apply' (obsStepSuffixes A alphabet P) k _
          exact linearIndependent_list_congr (obsVec A P) hsucc.symm
            (selectList_spec (obsVec A P) _).1
      exact hli_iter P.length
    · intro s
      have hs0 : obsVec A P s = 0 := by
        ext i
        have hmem := hP_span (P[i] ++ s)
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hnil : ∀ j : Fin P.length, stateVec A P[j] ⬝ᵥ A.gam = 0 := by
          intro j
          have := congrFun hzero j
          simpa [obsVec, series_eq_stateVec_dotProduct] using this
        calc
          obsVec A P s i = A.series (P[i] ++ s) := rfl
          _ = stateVec A (P[i] ++ s) ⬝ᵥ A.gam := series_eq_stateVec_dotProduct A _
          _ = (∑ j : Fin P.length, c j • stateVec A P[j]) ⬝ᵥ A.gam := by rw [hc]
          _ = ∑ j : Fin P.length, c j * (stateVec A P[j] ⬝ᵥ A.gam) := by
                simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_mul]
                simp_rw [Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hnil j, mul_zero]
      rw [hs0]
      exact Submodule.zero_mem _
  · have h := iterate_selectList_spec (obsVec A P)
      (fun S => S.flatMap fun s => alphabet.map fun a => a :: s) hzero
    refine ⟨h.1, ?_⟩
    obtain ⟨L, hLsub, h0L, hLstep⟩ := h.2
    have hall : ∀ s : List Sym, obsVec A P s ∈
        Submodule.span K (Set.range fun j : Fin L.length => obsVec A P L[j]) := by
      refine obsSpan_closed_implies_all A P L hP_span h0L fun s hs a => hLstep (a :: s) ?_
      exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨a, halph a, rfl⟩⟩
    exact fun s => hLsub (hall s)

/-- **Executable Sakarovitch multiplicity-automaton minimization** (`main.tex:223`):
computably builds a reachable prefix basis `P`, observable suffix basis `S`, selects a maximal
independent row subset `Pvec` of size `r = S.length`, inverts `hankelMatrix A.series Pvec Svec`
via `gaussJordanInv`, and returns the equivalent minimal automaton with its table witness. -/
def minimizeMultiplicityAutomaton [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym) :
    MinimizedAutomaton K Sym :=
  let P := computeReachPrefixes A alphabet
  let S := computeObsSuffixes A alphabet P
  let idx := selectIndependentIndices
    (fun i : Fin P.length => fun j : Fin S.length => A.series (P[i] ++ S[j]))
  let Svec : Fin S.length → List Sym := fun j => S[j]
  if hlen : idx.length = S.length then
    let Pvec : Fin S.length → List Sym := fun i => P[idx[Fin.cast hlen.symm i]]
    let Hinv := gaussJordanInv (hankelMatrix A.series Pvec Svec)
    { dim := S.length
      automaton := beimelHypothesis A.series Pvec Svec Hinv
      prefixes := Pvec
      suffixes := Svec }
  else
    { dim := n
      automaton := A
      prefixes := fun _ => []
      suffixes := fun _ => [] }

/-- **Correctness of executable Sakarovitch minimization** (`main.tex:48,124,223`):
`minimizeMultiplicityAutomaton A alphabet` outputs an equivalent multiplicity automaton of
minimal dimension `r ≤ n` together with an invertible `r × r` Hankel submatrix witness. -/
theorem minimizeMultiplicityAutomaton_spec [DecidableEq K] {n : ℕ}
    (A : MultiplicityAutomaton K Sym n) (alphabet : List Sym)
    (halph : ∀ a : Sym, a ∈ alphabet) :
    let res := minimizeMultiplicityAutomaton A alphabet
    res.dim ≤ n ∧
      res.automaton.series = A.series ∧
      IsUnit (hankelMatrix res.automaton.series res.prefixes res.suffixes) ∧
      ∀ {Q' : Type*} [Fintype Q'], ∀ (B : Rep K Sym Q'),
        B.series = A.series → res.dim ≤ Fintype.card Q' := by
  let P := computeReachPrefixes A alphabet
  let S := computeObsSuffixes A alphabet P
  obtain ⟨hP_li, hP_span⟩ := computeReachPrefixes_spec A alphabet halph
  obtain ⟨hS_li, hS_span⟩ := computeObsSuffixes_spec A alphabet halph P hP_span
  let obsRow : Fin P.length → (Fin S.length → K) :=
    fun i j => A.series (P[i] ++ S[j])
  let idx := selectIndependentIndices obsRow
  obtain ⟨hidx_li, hidx_span⟩ := selectIndependentIndices_spec obsRow
  have hle_S : idx.length ≤ S.length := card_le_of_linearIndependent_fin_exec hidx_li
  let Φ : (Fin S.length → K) →ₗ[K] (Fin idx.length → K) :=
    { toFun := fun c a => ∑ j : Fin S.length, obsRow idx[a] j * c j
      map_add' := fun c₁ c₂ => by
        ext a
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hidx0 : ∀ a : Fin idx.length, ∑ j : Fin S.length, obsRow idx[a] j * c j = 0 :=
      congrFun hc
    have hspan0 : ∀ u ∈ Submodule.span K (Set.range fun a : Fin idx.length => obsRow idx[a]),
        ∑ j : Fin S.length, u j * c j = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact hidx0 a
      | zero => simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      | add x y _ _ hx hy =>
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul r x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    have hobs0 : ∑ j : Fin S.length, c j • obsVec A P S[j] = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, obsVec, Pi.zero_apply]
      have hi :
          obsRow i ∈ Submodule.span K (Set.range fun a : Fin idx.length => obsRow idx[a]) := by
        rw [hidx_span]
        exact Submodule.subset_span ⟨i, rfl⟩
      have h0 := hspan0 (obsRow i) hi
      simpa only [obsRow, mul_comm] using h0
    ext j
    exact Fintype.linearIndependent_iff.mp hS_li c hobs0 j
  have hS_le : S.length ≤ idx.length := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hΦ_inj
  have hlen : idx.length = S.length := le_antisymm hle_S hS_le
  let Pvec : Fin S.length → List Sym := fun i => P[idx[Fin.cast hlen.symm i]]
  let Svec : Fin S.length → List Sym := fun j => S[j]
  let HM := hankelMatrix A.series Pvec Svec
  have hker : LinearMap.ker HM.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    apply hΦ_inj
    rw [map_zero]
    ext a
    have hidx_eq : Fin.cast hlen.symm (Fin.cast hlen a) = a := Fin.ext rfl
    have hc0 := congrFun hc (Fin.cast hlen a)
    simp only [HM, Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply] at hc0
    change ∑ j : Fin S.length, obsRow idx[a] j * c j = 0
    simpa only [obsRow, Pvec, Svec, hidx_eq] using hc0
  have hHM_unit : IsUnit HM := isUnit_of_mulVecLin_ker_eq_bot_exec hker
  let Hinv := gaussJordanInv HM
  have hL : Hinv * HM = 1 := gaussJordanInv_mul hHM_unit
  have hM : (beimelHypothesis A.series Pvec Svec Hinv).series = A.series := by
    let M := beimelHypothesis A.series Pvec Svec Hinv
    have hstep_B : ∀ (a : Sym) (j : Fin S.length), ∃ b : Fin S.length → K,
        ∀ w : List Sym,
          A.series (w ++ a :: Svec j) = ∑ k : Fin S.length, b k * A.series (w ++ Svec k) := by
      intro a j
      have hmem := hS_span (a :: Svec j)
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨b, hb⟩ := hmem
      refine ⟨b, fun w => ?_⟩
      have hw := hP_span w
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨α, hα⟩ := hw
      have eval_word : ∀ s : List Sym,
          A.series (w ++ s) = ∑ i : Fin P.length, α i * A.series (P[i] ++ s) := by
        intro s
        rw [series_append_eq_stateVec_dotProduct_tail, ← hα]
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          series_append_eq_stateVec_dotProduct_tail]
        simp_rw [Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [eval_word (a :: Svec j)]
      have hbi : ∀ i : Fin P.length, A.series (P[i] ++ a :: Svec j) =
          ∑ k : Fin S.length, b k * A.series (P[i] ++ Svec k) := by
        intro i
        have := congrFun hb i
        simpa [obsVec, Svec] using this.symm
      simp_rw [hbi, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_word (Svec k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    choose B hB using hstep_B
    have hstate : ∀ w : List Sym,
        stateVec M w ᵥ* HM = fun j : Fin S.length => A.series (w ++ Svec j) := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        rw [stateVec_nil]
        change (beimelHypothesis A.series Pvec Svec Hinv).lam ᵥ* HM = _
        rw [beimelHypothesis_lam, Matrix.vecMul_vecMul, hL, Matrix.vecMul_one]
        rfl
      | append_singleton w a ih =>
        rw [stateVec_append_singleton, Matrix.vecMul_vecMul]
        have hmu : M.mu a * HM = hankelStepMatrix A.series Pvec Svec a := by
          change (beimelHypothesis A.series Pvec Svec Hinv).mu a * HM = _
          rw [beimelHypothesis_mu, Matrix.mul_assoc, hL, Matrix.mul_one]
        rw [hmu]
        have hfac :
            hankelStepMatrix A.series Pvec Svec a = HM * Matrix.of (fun k j => B a j k) := by
          ext l j
          simp only [hankelStepMatrix_apply, Matrix.mul_apply, HM, hankelMatrix_apply,
            Matrix.of_apply]
          rw [hB a j (Pvec l)]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hfac, ← Matrix.vecMul_vecMul, ih]
        ext j
        simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
        rw [List.append_assoc, List.singleton_append, hB a j w]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hgam_vec : ∃ γ : Fin S.length → K,
        ∀ w : List Sym, A.series w = ∑ k : Fin S.length, γ k * A.series (w ++ Svec k) := by
      have hmem := hS_span []
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨γ, hγ⟩ := hmem
      refine ⟨γ, fun w => ?_⟩
      have hw := hP_span w
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨α, hα⟩ := hw
      have eval_word : ∀ s : List Sym,
          A.series (w ++ s) = ∑ i : Fin P.length, α i * A.series (P[i] ++ s) := by
        intro s
        rw [series_append_eq_stateVec_dotProduct_tail, ← hα]
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          series_append_eq_stateVec_dotProduct_tail]
        simp_rw [Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have h0 : A.series w = ∑ i : Fin P.length, α i * A.series P[i] := by
        simpa using eval_word []
      rw [h0]
      have hγi : ∀ i : Fin P.length,
          A.series P[i] = ∑ k : Fin S.length, γ k * A.series (P[i] ++ Svec k) := by
        intro i
        have := congrFun hγ i
        simpa [obsVec, Svec] using this.symm
      simp_rw [hγi, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_word (Svec k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨γ, hγ⟩ := hgam_vec
    have hMgam : M.gam = HM *ᵥ γ := by
      ext l
      change (beimelHypothesis A.series Pvec Svec Hinv).gam l = (HM *ᵥ γ) l
      rw [beimelHypothesis_gam]
      simp only [Matrix.mulVec, dotProduct, HM, hankelMatrix_apply]
      rw [hγ (Pvec l)]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    funext w
    rw [series_eq_stateVec_dotProduct, hMgam, Matrix.dotProduct_mulVec, hstate w]
    simp only [dotProduct]
    rw [hγ w]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hS_le_P : S.length ≤ P.length := card_le_of_linearIndependent_fin_exec hS_li
  have hP_le_n : P.length ≤ n := card_le_of_linearIndependent_fin_exec hP_li
  change let res := minimizeMultiplicityAutomaton A alphabet; _
  have hres : minimizeMultiplicityAutomaton A alphabet =
      { dim := S.length
        automaton := beimelHypothesis A.series Pvec Svec Hinv
        prefixes := Pvec
        suffixes := Svec } := by
    simp only [minimizeMultiplicityAutomaton]
    change (if h : idx.length = S.length then _ else _) = _
    simp only [hlen, ↓reduceDIte]
    rfl
  rw [hres]
  refine ⟨hS_le_P.trans hP_le_n, hM, ?_, ?_⟩
  · change IsUnit (hankelMatrix (beimelHypothesis A.series Pvec Svec Hinv).series Pvec Svec)
    rw [hM]
    exact hHM_unit
  · intro Q' _ B hB
    dsimp only [HM] at hHM_unit
    rw [← hB] at hHM_unit
    exact dim_ge_of_isUnit_hankelMatrix B Pvec Svec hHM_unit

/-- **Executable Sakarovitch M2MA minimization** (`main.tex:48,124,223`): specialization of
`minimizeMultiplicityAutomaton` to modulo 2 multiplicity automata (`ZMod 2`). -/
def minimizeM2MA {n : ℕ} (A : M2MA Sym n) (alphabet : List Sym) :
    MinimizedAutomaton (ZMod 2) Sym :=
  minimizeMultiplicityAutomaton A alphabet

/-- **Correctness of executable Sakarovitch M2MA minimization** (`main.tex:48,124,223`). -/
theorem minimizeM2MA_spec {n : ℕ} (A : M2MA Sym n) (alphabet : List Sym)
    (halph : ∀ a : Sym, a ∈ alphabet) :
    let res := minimizeM2MA A alphabet
    res.dim ≤ n ∧
      m2maLanguage res.automaton = m2maLanguage A ∧
      IsUnit (hankelMatrix res.automaton.series res.prefixes res.suffixes) ∧
      ∀ {Q' : Type*} [Fintype Q'], ∀ (B : Rep (ZMod 2) Sym Q'),
        m2maLanguage B = m2maLanguage A → res.dim ≤ Fintype.card Q' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hdim, hser, hunit, hmin⟩ := minimizeMultiplicityAutomaton_spec A alphabet halph
  refine ⟨hdim, (m2maLanguage_eq_iff_series_eq _ A).mpr hser, hunit, ?_⟩
  intro Q' _ B hB
  exact hmin B ((m2maLanguage_eq_iff_series_eq B A).mp hB)

/-- Non-minimal 4-state M2MA obtained by adjoining a redundant 4th coordinate to `exampleM2MA`. -/
def exampleM2MAWithDummy : M2MA ExampleSym 4 where
  lam := Fin.snoc exampleM2MA.lam 0
  mu x := Matrix.of fun i j =>
    Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' => exampleM2MA.mu x i' j') j) i
  gam := Fin.snoc exampleM2MA.gam 1

private theorem exampleM2MAWithDummy_series :
    exampleM2MAWithDummy.series = exampleM2MA.series := by
  have hstate : ∀ w : List ExampleSym,
      stateVec exampleM2MAWithDummy w = Fin.snoc (stateVec exampleM2MA w) 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      rw [stateVec_nil, stateVec_nil]
      ext j
      cases j using Fin.lastCases <;> rfl
    | append_singleton w x ih =>
      rw [stateVec_append_singleton, stateVec_append_singleton, ih]
      ext j
      cases j using Fin.lastCases with
      | last =>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, exampleM2MAWithDummy,
          Matrix.of_apply, mul_zero, add_zero, Finset.sum_const_zero]
      | cast j' =>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, exampleM2MAWithDummy,
          Matrix.of_apply, zero_mul, add_zero]
  funext w
  rw [series_eq_stateVec_dotProduct, series_eq_stateVec_dotProduct, hstate w]
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    exampleM2MAWithDummy, zero_mul, add_zero]

/-- Executable Sakarovitch minimization reduces `exampleM2MAWithDummy` from dimension `4` down to
minimal dimension `3` while preserving its accepted language (`main.tex:223`). -/
theorem exampleM2MAWithDummy_minimized :
    let res := minimizeM2MA exampleM2MAWithDummy [.a, .b]
    res.dim = 3 ∧ m2maLanguage res.automaton = m2maLanguage exampleM2MA := by
  have halph : ∀ x : ExampleSym, x ∈ ([.a, .b] : List ExampleSym) := by
    intro x; cases x <;> simp
  have hspec := minimizeM2MA_spec exampleM2MAWithDummy [.a, .b] halph
  have hlang_dummy : m2maLanguage exampleM2MAWithDummy = m2maLanguage exampleM2MA :=
    (m2maLanguage_eq_iff_series_eq _ _).mpr exampleM2MAWithDummy_series
  have hle3 : (minimizeM2MA exampleM2MAWithDummy [.a, .b]).dim ≤ 3 :=
    hspec.2.2.2 exampleM2MA hlang_dummy.symm
  have hlang : m2maLanguage (minimizeM2MA exampleM2MAWithDummy [.a, .b]).automaton =
      m2maLanguage exampleM2MA :=
    hspec.2.1.trans hlang_dummy
  have hge3 : 3 ≤ (minimizeM2MA exampleM2MAWithDummy [.a, .b]).dim := by
    simpa [Fintype.card_fin] using exampleM2MA_minimal _ hlang
  exact ⟨le_antisymm hle3 hge3, hlang⟩

end ExecutableMinimization

attribute [nolint defsWithUnderscore]
  MinimizedAutomaton.dim MinimizedAutomaton.automaton
  MinimizedAutomaton.prefixes MinimizedAutomaton.suffixes
  reachStepPrefixes computeReachPrefixes obsVec obsStepSuffixes computeObsSuffixes
  minimizeMultiplicityAutomaton minimizeM2MA exampleM2MAWithDummy

end Papers.arxiv_2301_04077
