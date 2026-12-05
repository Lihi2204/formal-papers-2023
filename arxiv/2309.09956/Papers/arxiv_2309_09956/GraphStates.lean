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

public import Papers.arxiv_2309_09956.LocalComplementation
public import Papers.arxiv_2309_09956.LocalDegreeBounds
public import Papers.arxiv_2309_09956.QuantumOperators

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph states, local complementation unitaries, and separability criteria

Formalizes multi-qubit graph states `|G⟩`, their stabilizer generators `X_u Z_{N(u)}`, uniqueness
up to global phase, local sets as supports of stabilizing local unitaries, exact local Clifford
implementation of local complementation `|G ⋆ u⟩`, and bipartition separability criteria for
Nathan Claudet, Mehdi Mhalla, and Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`,
Sections 2, 3, and 5).

## Main definitions

* `Papers.arxiv_2309_09956.inducedEdgeCount`: edge count `|G[x]|` of the subgraph induced by
  `{v | x v = true}` (`main.tex:118`).
* `Papers.arxiv_2309_09956.graphState`: the `|V|`-qubit graph state `|G⟩` (`main.tex:118`).
* `Papers.arxiv_2309_09956.graphStabilizerGen`: stabilizer generator `X_u Z_{N(u)}`
  (`main.tex:120`).
* `Papers.arxiv_2309_09956.lcUnitary`: local Clifford unitary implementing `G ⋆ u`
  (`main.tex:222`).

## Main results

* `Papers.arxiv_2309_09956.norm_graphState`: `‖graphState G‖ = 1`.
* `Papers.arxiv_2309_09956.graphStabilizerGen_mulVec_graphState` and
  `Papers.arxiv_2309_09956.eq_smul_graphState_of_stabilized`: `|G⟩` is the unique common
  `+1`-eigenstate of `X_u Z_{N(u)}` up to global phase (`main.tex:120`).
* `Papers.arxiv_2309_09956.exists_localUnitary_stabilizing_graphState_support_eq_localSet`:
  every local set `L_G(D)` is the support of a local unitary stabilizing `|G⟩` (`main.tex:260`).
* `Papers.arxiv_2309_09956.tensorOp_lcUnitary_mulVec_graphState`: exact local Clifford
  implementation of local complementation (`main.tex:222`).
* `Papers.arxiv_2309_09956.eq_of_localUnitary_graphState_isMatching`: any local unitary mapping
  `|G₁⟩` to a matching graph state `|π⟩` forces `G₁ = π`.
-/

public section

namespace Papers.arxiv_2309_09956

open Matrix Finset Cslib.Quantum SimpleGraph

section GraphStates

variable {V : Type*} [Fintype V]

/-- Number of edges `|G[x]|` of `G` with both endpoints assigned `true` by `x : V → Bool`
(`main.tex:118`). -/
noncomputable def inducedEdgeCount (G : SimpleGraph V) (x : V → Bool) : ℕ :=
  ({ e : Sym2 V | e ∈ G.edgeSet ∧ ∀ v ∈ e, x v = true }).ncard

omit [Fintype V] in
theorem inducedEdgeCount_eq (G : SimpleGraph V) (x : V → Bool) :
    inducedEdgeCount G x =
      ({ e : Sym2 V | e ∈ G.edgeSet ∧ ∀ v ∈ e, x v = true }).ncard := by rfl

private theorem inducedEdgeCount_eq_card_filter [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → Bool) :
    inducedEdgeCount G x =
      (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ v ∈ e, x v = true).card := by
  classical
  rw [inducedEdgeCount, Set.ncard_eq_toFinset_card']
  congr 1; ext e; simp

/-- The `|V|`-qubit graph state `|G⟩ = 2^{-|V|/2} ∑_{x ∈ 2^V} (-1)^{|G[x]|} |x⟩`
(`main.tex:118`). -/
noncomputable def graphState (G : SimpleGraph V) : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun x : V → Bool =>
    (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ inducedEdgeCount G x

theorem graphState_apply (G : SimpleGraph V) (x : V → Bool) :
    (graphState G).ofLp x =
      (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
        (-1 : ℂ) ^ inducedEdgeCount G x := by rfl

theorem norm_graphState [DecidableEq V] (G : SimpleGraph V) : ‖graphState G‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : V → Bool,
      ‖(graphState G).ofLp x‖ ^ 2 = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
    intro x
    rw [graphState_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V))

theorem isDensityMatrix_pureState_graphState [DecidableEq V] (G : SimpleGraph V) :
    IsDensityMatrix (pureState (graphState G)) :=
  isDensityMatrix_pureState (norm_graphState G)

omit [Fintype V] in
/-- Flipping coordinate `u` in `x : V → Bool` changes `inducedEdgeCount G` by the number of
true neighbors of `u`. -/
private theorem inducedEdgeCount_update_not [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → Bool) (u : V) :
    let d := ({ w : V | G.Adj u w ∧ x w = true }).ncard
    if x u = false then
      inducedEdgeCount G (Function.update x u true) = inducedEdgeCount G x + d
    else
      inducedEdgeCount G x = inducedEdgeCount G (Function.update x u false) + d := by
  classical
  cases nonempty_fintype V
  have hstep : ∀ (y : V → Bool), y u = false →
      inducedEdgeCount G (Function.update y u true) =
        inducedEdgeCount G y + ({ w : V | G.Adj u w ∧ y w = true }).ncard := by
    intro y hyu
    let E0 := Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ v ∈ e, y v = true
    let E1 := Finset.univ.filter fun e : Sym2 V =>
      e ∈ G.edgeSet ∧ ∀ v ∈ e, Function.update y u true v = true
    let N := Finset.univ.filter fun w : V => G.Adj u w ∧ y w = true
    have hdisj : Disjoint E0 (N.image fun w => s(u, w)) := by
      rw [Finset.disjoint_left]
      intro e he0 heN
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp heN
      have hu : y u = true := (Finset.mem_filter.mp he0).2.2 u (Sym2.mem_mk_left u w)
      rw [hyu] at hu; cases hu
    have hunion : E1 = E0 ∪ N.image (fun w => s(u, w)) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, E0, E1, N]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨hab, hall⟩
          by_cases hua : a = u
          · subst hua
            right
            refine ⟨b, ⟨hab, ?_⟩, rfl⟩
            have hbu : b ≠ a := (G.ne_of_adj hab).symm
            simpa [hbu] using hall b (Sym2.mem_mk_right a b)
          · by_cases hub : b = u
            · subst hub
              right
              refine ⟨a, ⟨(G.adj_comm _ _).mp hab, ?_⟩, Sym2.eq_swap⟩
              simpa [hua] using hall a (Sym2.mem_mk_left a b)
            · left
              refine ⟨hab, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with hv | hv
              · rw [hv]; simpa [hua] using hall a (Sym2.mem_mk_left a b)
              · rw [hv]; simpa [hub] using hall b (Sym2.mem_mk_right a b)
        · rintro (⟨hab, hall⟩ | ⟨w, ⟨huw, hwy⟩, hEq⟩)
          · refine ⟨hab, fun v hv => ?_⟩
            by_cases hvu : v = u
            · subst hvu; simp
            · simp [hvu, hall v hv]
          · rw [← hEq]
            refine ⟨huw, fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with hv | hv
            · rw [hv]; simp
            · rw [hv]
              have hwu : w ≠ u := (G.ne_of_adj huw).symm
              simp [hwu, hwy]
    have hinj : Set.InjOn (fun w : V => s(u, w)) (N : Set V) := by
      intro w₁ _ w₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, hw⟩ | ⟨h1, h2⟩
      · exact hw
      · exact h2.trans h1
    rw [inducedEdgeCount_eq_card_filter, inducedEdgeCount_eq_card_filter]
    have hNcard : ({ w : V | G.Adj u w ∧ y w = true }).ncard = N.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [N]
    rw [hNcard]
    change E1.card = E0.card + N.card
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
  dsimp only
  cases hxu : x u
  · simp only [↓reduceIte]
    exact hstep x hxu
  · simp only [Bool.true_eq_false, ↓reduceIte]
    let y := Function.update x u false
    have hyu : y u = false := by simp [y]
    have hxy : Function.update y u true = x := by
      funext v; by_cases hvu : v = u <;> simp [y, hvu, hxu]
    have hN : ({ w : V | G.Adj u w ∧ y w = true } : Set V) =
        { w : V | G.Adj u w ∧ x w = true } := by
      ext w
      simp only [Set.mem_ofPred_eq, y]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu]
    simpa only [hxy, hN] using hstep y hyu

/-- The stabilizer generator `K_u = X_u Z_{N_G(u)}` associated to vertex `u` (`main.tex:120`). -/
noncomputable def graphStabilizerGen (G : SimpleGraph V) (u : V) : V → Matrix Bool Bool ℂ := by
  classical
  exact fun v => if v = u then pauliX else if G.Adj u v then pauliZ else 1

omit [Fintype V] in
theorem graphStabilizerGen_self (G : SimpleGraph V) (u : V) :
    graphStabilizerGen G u u = pauliX := by
  classical simp [graphStabilizerGen]

omit [Fintype V] in
theorem graphStabilizerGen_of_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    graphStabilizerGen G u v = pauliZ := by
  classical
  have hne : v ≠ u := (G.ne_of_adj h).symm
  simp [graphStabilizerGen, hne, h]

omit [Fintype V] in
theorem graphStabilizerGen_of_ne_of_not_adj (G : SimpleGraph V) {u v : V} (hne : v ≠ u)
    (hnadj : ¬ G.Adj u v) : graphStabilizerGen G u v = 1 := by
  classical simp [graphStabilizerGen, hne, hnadj]

omit [Fintype V] in
theorem graphStabilizerGen_mem_unitaryGroup (G : SimpleGraph V) (u v : V) :
    graphStabilizerGen G u v ∈ unitaryGroup Bool ℂ := by
  classical
  unfold graphStabilizerGen
  split_ifs
  · exact pauliX_mem_unitaryGroup
  · exact pauliZ_mem_unitaryGroup
  · exact Submonoid.one_mem _

private lemma prod_ite_eq_pow_ncard (p : V → Prop) [DecidablePred p] (c : ℂ) :
    (∏ v : V, if p v then c else 1) = c ^ ({ w : V | p w }).ncard := by
  have hnc : ({ w : V | p w }).ncard = (Finset.univ.filter p).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp
  rw [hnc, ← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have h1 : ∏ w ∈ Finset.univ.filter p, (if p w then c else 1) =
      c ^ (Finset.univ.filter p).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun w hw => by simp [(Finset.mem_filter.mp hw).2]
  have h2 : ∏ w ∈ Finset.univ.filter (fun w => ¬ p w), (if p w then c else 1) = 1 :=
    Finset.prod_eq_one fun w hw => by simp [(Finset.mem_filter.mp hw).2]
  rw [h1, h2, mul_one]

omit [Fintype V] in
private lemma adj_update_set_eq [DecidableEq V] (G : SimpleGraph V) (u : V)
    (x : V → Bool) (b : Bool) :
    ({ w : V | G.Adj u w ∧ Function.update x u b w = true } : Set V) =
      { w : V | G.Adj u w ∧ x w = true } := by
  ext w; simp only [Set.mem_ofPred_eq]
  by_cases hwu : w = u
  · subst hwu; simp
  · simp [hwu]

/-- Every graph state `|G⟩` is a `+1`-eigenstate of every stabilizer generator `X_u Z_{N_G(u)}`
(`main.tex:120`). -/
theorem graphStabilizerGen_mulVec_graphState [DecidableEq V] (G : SimpleGraph V) (u : V) :
    tensorOp (graphStabilizerGen G u) *ᵥ (graphState G).ofLp = (graphState G).ofLp := by
  classical
  have hfac : tensorOp (graphStabilizerGen G u) =
      localOp u pauliX * tensorOp (fun v => if G.Adj u v then pauliZ else 1) := by
    rw [localOp_eq_tensorOp, tensorOp_mul]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu; simp [graphStabilizerGen]
    · simp [graphStabilizerGen, hvu]
  rw [hfac, ← Matrix.mulVec_mulVec]
  funext x
  let D : V → Bool → ℂ := fun v b => if G.Adj u v ∧ b = true then -1 else 1
  have hdiag : (fun v => if G.Adj u v then pauliZ else 1) = fun v => Matrix.diagonal (D v) := by
    funext v
    by_cases huv : G.Adj u v <;> ext a b <;> cases a <;> cases b <;>
      simp [huv, D]
  rw [localOp_mulVec, hdiag, tensorOp_diag_mulVec, tensorOp_diag_mulVec]
  have hDprod : ∀ y : V → Bool,
      ∏ v : V, D v (y v) = (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ y w = true }).ncard :=
    fun y => prod_ite_eq_pow_ncard (fun w => G.Adj u w ∧ y w = true) (-1)
  have hN_upd := adj_update_set_eq G u x
  have hcount := inducedEdgeCount_update_not G x u
  cases hxu : x u
  · simp only [pauliX_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      zero_mul, one_mul, zero_add]
    rw [hDprod, hN_upd, graphState_apply, graphState_apply]
    simp only [hxu, ↓reduceIte] at hcount
    rw [hcount, pow_add]
    have hsq : ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard) *
        ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
      ((-1 : ℂ) ^ inducedEdgeCount G x) * hsq
  · simp only [pauliX_apply, Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    rw [hDprod, hN_upd, graphState_apply, graphState_apply]
    simp only [hxu, Bool.true_eq_false, ↓reduceIte] at hcount
    rw [hcount, pow_add]
    ring

/-- Uniqueness of graph states (`main.tex:120`): any state stabilized by all `X_u Z_{N_G(u)}` is
a scalar multiple of `|G⟩`. -/
theorem eq_smul_graphState_of_stabilized [DecidableEq V] (G : SimpleGraph V)
    (ψ : (V → Bool) → ℂ)
    (hstab : ∀ u : V, tensorOp (graphStabilizerGen G u) *ᵥ ψ = ψ) :
    ∃ c : ℂ, ψ = c • (graphState G).ofLp := by
  classical
  have hflip : ∀ (u : V) (x : V → Bool),
      ψ (Function.update x u (!x u)) =
        (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard * ψ x := by
    intro u x
    have hu := congrFun (hstab u) x
    have hfac : tensorOp (graphStabilizerGen G u) =
        localOp u pauliX * tensorOp (fun v => if G.Adj u v then pauliZ else 1) := by
      rw [localOp_eq_tensorOp, tensorOp_mul]; congr 1; funext v
      by_cases hvu : v = u
      · subst hvu; simp [graphStabilizerGen]
      · simp [graphStabilizerGen, hvu]
    rw [hfac, ← Matrix.mulVec_mulVec] at hu
    let D : V → Bool → ℂ := fun v b => if G.Adj u v ∧ b = true then -1 else 1
    have hdiag : (fun v => if G.Adj u v then pauliZ else 1) = fun v => Matrix.diagonal (D v) := by
      funext v
      by_cases huv : G.Adj u v <;> ext a b <;> cases a <;> cases b <;>
        simp [huv, D]
    rw [localOp_mulVec, hdiag, tensorOp_diag_mulVec, tensorOp_diag_mulVec] at hu
    have hDprod : ∀ y : V → Bool,
        ∏ v : V, D v (y v) = (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ y w = true }).ncard :=
      fun y => prod_ite_eq_pow_ncard (fun w => G.Adj u w ∧ y w = true) (-1)
    have hN_upd := adj_update_set_eq G u x
    have hsq : ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard) *
        ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    cases hxu : x u
    · simp only [pauliX_apply, hxu, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        zero_mul, one_mul, zero_add] at hu ⊢
      rw [hDprod, hN_upd] at hu
      calc ψ (Function.update x u true)
          = ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard *
              (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard) *
              ψ (Function.update x u true) := by rw [hsq, one_mul]
        _ = (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard *
              ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard *
                ψ (Function.update x u true)) := by ring
        _ = (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard * ψ x := by rw [hu]
    · simp only [pauliX_apply, hxu, Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte,
        one_mul, zero_mul, add_zero] at hu ⊢
      rw [hDprod, hN_upd] at hu
      calc ψ (Function.update x u false)
          = ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard *
              (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard) *
              ψ (Function.update x u false) := by rw [hsq, one_mul]
        _ = (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard *
              ((-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard *
                ψ (Function.update x u false)) := by ring
        _ = (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard * ψ x := by rw [hu]
  have hformula : ∀ (n : ℕ) (x : V → Bool),
      (Finset.univ.filter fun v : V => x v = true).card = n →
      ψ x = (-1 : ℂ) ^ inducedEdgeCount G x * ψ (fun _ => false) := by
    intro n
    induction n with
    | zero =>
      intro x hx0
      have hx_all : x = fun _ => false := by
        funext v
        by_contra h
        have hvt : x v = true := by cases hxv : x v <;> simp_all
        have hmem : v ∈ Finset.univ.filter (fun v : V => x v = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvt⟩
        have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      subst hx_all
      have he0 : inducedEdgeCount G (fun _ => false) = 0 := by
        rw [inducedEdgeCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨_, hall⟩
        induction e using Sym2.ind with
        | _ a b => exact Bool.false_ne_true (hall a (Sym2.mem_mk_left a b))
      simp [he0]
    | succ m ih =>
      intro x hxcard
      have hne : (Finset.univ.filter fun v : V => x v = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      have hut : x u = true := (Finset.mem_filter.mp hu).2
      let y := Function.update x u false
      have hycard : (Finset.univ.filter fun v : V => y v = true).card = m := by
        have hEq : (Finset.univ.filter fun v : V => y v = true) =
            (Finset.univ.filter fun v : V => x v = true).erase u := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y]
          by_cases hvu : v = u
          · subst hvu; simp
          · simp [hvu]
        rw [hEq, Finset.card_erase_of_mem hu, hxcard]; omega
      have hih := ih y hycard
      have hyu : y u = false := by simp [y]
      have hxy : Function.update y u (!y u) = x := by
        funext v; by_cases hvu : v = u <;> simp [y, hvu, hut]
      have hstep := hflip u y
      rw [hxy] at hstep
      have hcnt := inducedEdgeCount_update_not G y u
      simp only [hyu, ↓reduceIte] at hcnt
      have hxy' : Function.update y u true = x := by simpa [hyu] using hxy
      rw [hxy'] at hcnt
      rw [hstep, hih, hcnt, pow_add]
      ring
  refine ⟨(((Real.sqrt ((2 : ℝ) ^ Fintype.card V)) : ℝ) : ℂ) * ψ (fun _ => false), ?_⟩
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, graphState_apply]
  rw [hformula (Finset.univ.filter fun v : V => x v = true).card x rfl]
  have hcancel : ((Real.sqrt ((2 : ℝ) ^ Fintype.card V) : ℝ) : ℂ) *
      (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
    norm_num
  linear_combination (-1 : ℂ) ^ inducedEdgeCount G x * ψ (fun _ => false) * hcancel.symm

/-- Every local set `localSet G D` is the support of a local unitary stabilizing `|G⟩`
(`main.tex:260-261`). -/
theorem exists_localUnitary_stabilizing_graphState_support_eq_localSet [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) :
    ∃ U : V → Matrix Bool Bool ℂ,
      (∀ v, U v ∈ unitaryGroup Bool ℂ) ∧
      tensorOp U *ᵥ (graphState G).ofLp = (graphState G).ofLp ∧
      localSupport U = localSet G D := by
  classical
  let L : List V := D.toList
  have hnodup : L.Nodup := D.nodup_toList
  have hmemL : ∀ u, u ∈ L ↔ u ∈ D := fun u => Finset.mem_toList
  let U : V → Matrix Bool Bool ℂ := fun v => (L.map fun u => graphStabilizerGen G u v).prod
  have hU_unit : ∀ v, U v ∈ unitaryGroup Bool ℂ := by
    intro v
    have hprod : ∀ l : List V, (l.map fun u => graphStabilizerGen G u v).prod ∈
        unitaryGroup Bool ℂ := by
      intro l
      induction l with
      | nil => exact Submonoid.one_mem _
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Submonoid.mul_mem _ (graphStabilizerGen_mem_unitaryGroup G a v) ih
    exact hprod L
  have hU_fix : tensorOp U *ᵥ (graphState G).ofLp = (graphState G).ofLp := by
    have hprod_fix : ∀ l : List V,
        tensorOp (fun v => (l.map fun u => graphStabilizerGen G u v).prod) *ᵥ (graphState G).ofLp =
          (graphState G).ofLp := by
      intro l
      induction l with
      | nil => simp [tensorOp_one]
      | cons a t ih =>
        have hmul : tensorOp (fun v => ((a :: t).map fun u => graphStabilizerGen G u v).prod) =
            tensorOp (graphStabilizerGen G a) *
              tensorOp (fun v => (t.map fun u => graphStabilizerGen G u v).prod) := by
          rw [tensorOp_mul]; rfl
        rw [hmul, ← Matrix.mulVec_mulVec, ih, graphStabilizerGen_mulVec_graphState]
    exact hprod_fix L
  have hU_form : ∀ v, ∃ s : ℂ, ‖s‖ = 1 ∧
      U v = s • ((if v ∈ D then pauliX else 1) *
        (if v ∈ oddNeighborhood G D then pauliZ else 1)) := by
    intro v
    have hrec : ∀ l : List V, l.Nodup →
        ∃ s : ℂ, ‖s‖ = 1 ∧
          (l.map fun u => graphStabilizerGen G u v).prod =
            s • ((if v ∈ l then pauliX else 1) *
              (if Odd (l.countP fun u => decide (G.Adj u v)) then pauliZ else 1)) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨1, by simp, by simp⟩
      | cons a t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨hat, hnd_t⟩ := hnd
        obtain ⟨s, hs, hprod_t⟩ := ih hnd_t
        simp only [List.map_cons, List.prod_cons, hprod_t, Matrix.mul_smul]
        by_cases hva : v = a
        · subst hva
          have hvt : v ∉ t := hat
          have hnotadj : ¬ G.Adj v v := G.loopless.irrefl v
          refine ⟨s, hs, ?_⟩
          simp only [graphStabilizerGen, ↓reduceIte, List.mem_cons, true_or, hvt, one_mul,
            List.countP_cons, hnotadj, decide_false, Bool.false_eq_true, Nat.add_zero]
        · have hmem_eq : (v ∈ a :: t) ↔ (v ∈ t) := by simp [hva]
          by_cases hav : G.Adj a v
          · have hgen : graphStabilizerGen G a v = pauliZ := by
              simp [graphStabilizerGen, hva, hav]
            rw [hgen]
            have hcnt : (a :: t).countP (fun u => decide (G.Adj u v)) =
                t.countP (fun u => decide (G.Adj u v)) + 1 := by simp [hav]
            have hodd : Odd ((a :: t).countP fun u => decide (G.Adj u v)) ↔
                ¬ Odd (t.countP fun u => decide (G.Adj u v)) := by
              rw [hcnt, Nat.odd_add]; simp
            by_cases hvt : v ∈ t
            · refine ⟨-s, by simp [hs], ?_⟩
              simp only [hmem_eq, hvt, ↓reduceIte, hodd]
              by_cases ho : Odd (t.countP fun u => decide (G.Adj u v))
              · simp only [ho, not_true_eq_false, ↓reduceIte, mul_one]
                rw [← Matrix.mul_assoc, pauliZ_mul_pauliX, Matrix.neg_mul, Matrix.mul_assoc,
                  pauliZ_mul_self, mul_one, smul_neg, neg_smul]
              · simp only [ho, not_false_eq_true, ↓reduceIte, mul_one]
                rw [pauliZ_mul_pauliX, smul_neg, neg_smul]
            · refine ⟨s, hs, ?_⟩
              simp only [hmem_eq, hvt, ↓reduceIte, one_mul, hodd]
              by_cases ho : Odd (t.countP fun u => decide (G.Adj u v))
              · simp only [ho, not_true_eq_false, ↓reduceIte, pauliZ_mul_self]
              · simp only [ho, not_false_eq_true, ↓reduceIte, mul_one]
          · have hgen : graphStabilizerGen G a v = 1 := by simp [graphStabilizerGen, hva, hav]
            refine ⟨s, hs, ?_⟩
            simp [hgen, hmem_eq, hav]
    obtain ⟨s, hs, hEq⟩ := hrec L hnodup
    refine ⟨s, hs, ?_⟩
    have hcnt : L.countP (fun u => decide (G.Adj u v)) = (D.filter (G.Adj v)).card := by
      rw [List.countP_eq_length_filter]
      have hfil : (L.filter fun u => decide (G.Adj u v)).toFinset = D.filter (G.Adj v) := by
        ext w
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
          hmemL, G.adj_comm]
      rw [← hfil, List.toFinset_card_of_nodup (hnodup.filter _)]
    have hodd_iff : Odd (L.countP fun u => decide (G.Adj u v)) ↔ v ∈ oddNeighborhood G D := by
      rw [hcnt, mem_oddNeighborhood_iff]
      have hnc : (D.filter (G.Adj v)).card = ((D : Set V) ∩ G.neighborSet v).ncard := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
      rw [hnc]
    simpa only [hmemL, hodd_iff] using hEq
  refine ⟨U, hU_unit, hU_fix, ?_⟩
  ext v
  rw [mem_localSupport_iff, mem_localSet_iff]
  obtain ⟨s, hs, hUv⟩ := hU_form v
  have hsne : s ≠ 0 := fun h0 => by rw [h0, norm_zero] at hs; norm_num at hs
  by_cases hvD : v ∈ D <;> by_cases hvO : v ∈ oddNeighborhood G D
  · simp only [hvD, hvO, or_self, iff_true, isPhaseMultiple_iff]
    rintro ⟨c, _, hc⟩
    rw [hUv] at hc
    simp only [hvD, hvO, ↓reduceIte] at hc
    exact hsne (by simpa [Matrix.mul_apply] using congrFun (congrFun hc false) true)
  · simp only [hvD, hvO, or_false, iff_true, isPhaseMultiple_iff]
    rintro ⟨c, _, hc⟩
    rw [hUv] at hc
    simp only [hvD, hvO, ↓reduceIte, mul_one] at hc
    exact hsne (by simpa using congrFun (congrFun hc false) true)
  · simp only [hvD, hvO, false_or, iff_true, isPhaseMultiple_iff]
    rintro ⟨c, _, hc⟩
    rw [hUv] at hc
    simp only [hvD, hvO, ↓reduceIte, one_mul] at hc
    have h00 : s = c := by simpa using congrFun (congrFun hc false) false
    have h11 : -s = c := by simpa using congrFun (congrFun hc true) true
    exact hsne (by linear_combination (h00 - h11) / 2)
  · simp only [hvD, hvO, or_self, iff_false, not_not, isPhaseMultiple_iff]
    rw [hUv]
    simp only [hvD, hvO, ↓reduceIte, mul_one]
    exact ⟨s, hs, rfl⟩

/-- Exact local Clifford unitary `lcUnitary G u` implementing local complementation `G ⋆ u`:
`lcCenterGate` on `u`, `phaseSᴴ` on `N_G(u)`, and `1` elsewhere (`main.tex:222`). -/
noncomputable def lcUnitary (G : SimpleGraph V) (u : V) : V → Matrix Bool Bool ℂ := by
  classical
  exact fun v => if v = u then lcCenterGate else if G.Adj u v then phaseSᴴ else 1

omit [Fintype V] in
theorem lcUnitary_self (G : SimpleGraph V) (u : V) : lcUnitary G u u = lcCenterGate := by
  classical simp [lcUnitary]

omit [Fintype V] in
theorem lcUnitary_of_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    lcUnitary G u v = phaseSᴴ := by
  classical
  have hne : v ≠ u := (G.ne_of_adj h).symm
  simp [lcUnitary, hne, h]

omit [Fintype V] in
theorem lcUnitary_of_ne_of_not_adj (G : SimpleGraph V) {u v : V} (hne : v ≠ u)
    (hnadj : ¬ G.Adj u v) : lcUnitary G u v = 1 := by
  classical simp [lcUnitary, hne, hnadj]

omit [Fintype V] in
theorem lcUnitary_isClifford (G : SimpleGraph V) (u v : V) :
    IsSingleQubitClifford (lcUnitary G u v) := by
  classical
  unfold lcUnitary
  split_ifs
  · exact isSingleQubitClifford_lcCenterGate
  · exact isSingleQubitClifford_phaseS.conjTranspose
  · exact isSingleQubitClifford_one

omit [Fintype V] in
theorem lcUnitary_mem_unitaryGroup (G : SimpleGraph V) (u v : V) :
    lcUnitary G u v ∈ unitaryGroup Bool ℂ :=
  (lcUnitary_isClifford G u v).mem_unitaryGroup

omit [Fintype V] in
/-- Parity change of `inducedEdgeCount` under local complementation `G ⋆ u`: the difference mod 2
is `(d.choose 2)` where `d = |{w ∈ N_G(u) | x w = true}|`. -/
private theorem neg_one_pow_inducedEdgeCount_localComplement [Finite V] (G : SimpleGraph V)
    (u : V) (x : V → Bool) :
    (-1 : ℂ) ^ inducedEdgeCount (localComplement G u) x =
      (-1 : ℂ) ^ inducedEdgeCount G x *
        (-1 : ℂ) ^ ({ w : V | G.Adj u w ∧ x w = true }).ncard.choose 2 := by
  classical
  cases nonempty_fintype V
  let E_G := Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ v ∈ e, x v = true
  let E_LC := Finset.univ.filter fun e : Sym2 V =>
    e ∈ (localComplement G u).edgeSet ∧ ∀ v ∈ e, x v = true
  let Nx := Finset.univ.filter fun w : V => G.Adj u w ∧ x w = true
  let K_Nx := Finset.univ.filter fun e : Sym2 V => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Nx
  have hsymm : E_LC = symmDiff E_G K_Nx := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      E_LC, E_G, K_Nx, Nx]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Sym2.mk_isDiag_iff, localComplement_adj]
      have hall_x : (∀ v ∈ s(a, b), x v = true) ↔ x a = true ∧ x b = true := by
        constructor
        · intro h; exact ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)⟩
        · rintro ⟨ha, hb⟩ v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      have hall_N : (∀ v ∈ s(a, b), G.Adj u v ∧ x v = true) ↔
          (G.Adj u a ∧ x a = true) ∧ (G.Adj u b ∧ x b = true) := by
        constructor
        · intro h; exact ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)⟩
        · rintro ⟨ha, hb⟩ v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      rw [hall_x, hall_N]
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hxa : x a = true <;> by_cases hxb : x b = true <;>
          by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj u a <;> by_cases h3 : G.Adj u b <;>
          simp [hab, hxa, hxb, h1, h2, h3]
  have hKcard : K_Nx.card = Nx.card.choose 2 := by
    have hbij : K_Nx.card = (Nx.powersetCard 2).card := by
      refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
      · intro e he
        obtain ⟨hnd, hall⟩ := (Finset.mem_filter.mp he).2
        rw [Finset.mem_powersetCard]
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
          refine ⟨fun v hv => hall v (by simpa [Sym2.mem_toFinset] using hv), ?_⟩
          rw [Sym2.toFinset_mk_eq]; exact Finset.card_pair hab
      · intro e₁ he₁ e₂ _ hEq
        have hnd1 := (Finset.mem_filter.mp he₁).2.1
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hne1 : a₁ ≠ b₁ := by simpa [Sym2.mk_isDiag_iff] using hnd1
            rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
            have h1 : a₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ Finset.mem_insert_self _ _
            have h2 : b₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hne1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne1
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        refine ⟨s(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Sym2.mk_isDiag_iff] using hab, fun v hv => ?_⟩, Sym2.toFinset_mk_eq⟩
        exact hs.1 (by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
    rw [hbij, Finset.card_powersetCard]
  have hcard_rel : E_LC.card + 2 * (E_G ∩ K_Nx).card = E_G.card + K_Nx.card := by
    rw [hsymm]
    have h1 := Finset.card_sdiff_add_card_inter E_G K_Nx
    have h2 := Finset.card_sdiff_add_card_inter K_Nx E_G
    have h3 : (symmDiff E_G K_Nx).card = (E_G \ K_Nx).card + (K_Nx \ E_G).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    rw [Finset.inter_comm K_Nx E_G] at h2
    omega
  rw [inducedEdgeCount_eq_card_filter, inducedEdgeCount_eq_card_filter]
  have hNnc : ({ w : V | G.Adj u w ∧ x w = true }).ncard = Nx.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [Nx]
  rw [hNnc]
  change (-1 : ℂ) ^ E_LC.card = (-1 : ℂ) ^ E_G.card * (-1 : ℂ) ^ Nx.card.choose 2
  rw [← hKcard, ← pow_add, ← hcard_rel, pow_add, pow_mul]
  norm_num

/-- Exact phase identity underlying local complementation on `|G⟩`. -/
private theorem lc_phase_identity (d : ℕ) (b : Bool) :
    (-Complex.I) ^ d *
      ((2 : ℂ)⁻¹ * ((if b then 1 - Complex.I else 1 + Complex.I) +
        (if b then 1 + Complex.I else 1 - Complex.I) * (-1 : ℂ) ^ d)) =
    (-1 : ℂ) ^ (d.choose 2) * (if b then (-1 : ℂ) ^ d else 1) := by
  have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  have hdiv := (Nat.div_add_mod d 4).symm
  have hI4 : (-Complex.I) ^ 4 = (1 : ℂ) := by ring_nf; simp
  have hchoose_even : ∀ q r : ℕ, r < 4 →
      (-1 : ℂ) ^ ((4 * q + r).choose 2) = (-1 : ℂ) ^ (r.choose 2) := by
    intro q r _
    have hnat : 2 * (4 * q + r).choose 2 = (4 * q + r) * (4 * q + r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have hnat2 : 2 * r.choose 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have hparity : (4 * q + r).choose 2 % 2 = r.choose 2 % 2 := by
      have : (4 * q + r) * (4 * q + r - 1) % 4 = r * (r - 1) % 4 := by
        cases r with
        | zero =>
          cases q with
          | zero => simp
          | succ q' =>
            have h1 : 4 * (q' + 1) + 0 = 4 * (q' + 1) := by omega
            rw [h1, mul_assoc]; omega
        | succ r' =>
          have h1 : 4 * q + (r' + 1) - 1 = 4 * q + r' := by omega
          have h2 : r' + 1 - 1 = r' := by omega
          rw [h1, h2]
          have hexp : (4 * q + (r' + 1)) * (4 * q + r') =
              (r' + 1) * r' + 4 * (4 * q * q + q * (2 * r' + 1)) := by ring
          rw [hexp, Nat.add_mul_mod_self_left]
      omega
    have hpow_mod : ∀ m : ℕ, (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
      norm_num
    rw [hpow_mod ((4 * q + r).choose 2), hparity, ← hpow_mod (r.choose 2)]
  rcases hmod with h0 | h1 | h2 | h3
  · rw [hdiv, h0, pow_add, pow_mul, hI4, one_pow, one_mul,
      pow_add, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow, one_mul,
      hchoose_even (d / 4) 0 (by omega)]
    cases b <;> simp <;> ring
  · rw [hdiv, h1, pow_add, pow_mul, hI4, one_pow, one_mul,
      pow_add, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow, one_mul,
      hchoose_even (d / 4) 1 (by omega)]
    cases b <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  · rw [hdiv, h2, pow_add, pow_mul, hI4, one_pow, one_mul,
      pow_add, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow, one_mul,
      hchoose_even (d / 4) 2 (by omega)]
    cases b <;> simp <;> ring_nf
  · rw [hdiv, h3, pow_add, pow_mul, hI4, one_pow, one_mul,
      pow_add, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow, one_mul,
      hchoose_even (d / 4) 3 (by omega)]
    cases b <;> simp <;> ring_nf <;> simp

/-- Local complementation `G ⋆ u` is implemented on `|G⟩` by the local Clifford unitary
`lcUnitary G u` with exact global phase `1` (`main.tex:222`). -/
theorem tensorOp_lcUnitary_mulVec_graphState [DecidableEq V] (G : SimpleGraph V) (u : V) :
    tensorOp (lcUnitary G u) *ᵥ (graphState G).ofLp =
      (graphState (localComplement G u)).ofLp := by
  classical
  have hfac : tensorOp (lcUnitary G u) =
      localOp u lcCenterGate * tensorOp (fun v => if G.Adj u v then phaseSᴴ else 1) := by
    rw [localOp_eq_tensorOp, tensorOp_mul]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu; simp [lcUnitary]
    · simp [lcUnitary, hvu]
  rw [hfac, ← Matrix.mulVec_mulVec]
  funext x
  let D : V → Bool → ℂ := fun v b => if G.Adj u v ∧ b = true then -Complex.I else 1
  have hdiag : (fun v => if G.Adj u v then phaseSᴴ else 1) = fun v => Matrix.diagonal (D v) := by
    funext v
    by_cases huv : G.Adj u v <;> ext a b <;> cases a <;> cases b <;>
      simp [huv, D, phaseS_apply]
  rw [localOp_mulVec, hdiag, tensorOp_diag_mulVec, tensorOp_diag_mulVec]
  have hDprod : ∀ y : V → Bool,
      ∏ v : V, D v (y v) =
        (-Complex.I) ^ ({ w : V | G.Adj u w ∧ y w = true }).ncard :=
    fun y => prod_ite_eq_pow_ncard (fun w => G.Adj u w ∧ y w = true) (-Complex.I)
  have hN_upd := adj_update_set_eq G u x
  set d := ({ w : V | G.Adj u w ∧ x w = true }).ncard
  set x₀ := Function.update x u false
  set x₁ := Function.update x u true
  have hx₀u : x₀ u = false := by simp [x₀]
  have hx₁_eq : Function.update x₀ u true = x₁ := by
    funext v; by_cases hvu : v = u <;> simp [x₀, x₁, hvu]
  have hcnt_step : inducedEdgeCount G x₁ = inducedEdgeCount G x₀ + d := by
    have h := inducedEdgeCount_update_not G x₀ u
    simp only [hx₀u, ↓reduceIte, hx₁_eq] at h
    have hN0 : ({ w : V | G.Adj u w ∧ x₀ w = true }).ncard = d := by
      simp [x₀, hN_upd, d]
    rw [h, hN0]
  rw [hDprod, hDprod, hN_upd, hN_upd, graphState_apply, graphState_apply, graphState_apply,
    neg_one_pow_inducedEdgeCount_localComplement, hcnt_step, pow_add]
  have hid := lc_phase_identity d (x u)
  cases hxu : x u
  · have hxeq : x₀ = x := by
      funext v; by_cases hvu : v = u <;> simp [x₀, hvu, hxu]
    rw [hxeq]
    simp only [lcCenterGate_apply, hxu, ↓reduceIte, Bool.false_eq_true] at hid ⊢
    linear_combination (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
      ((-1 : ℂ) ^ inducedEdgeCount G x) * hid
  · have hxeq : x₁ = x := by
      funext v; by_cases hvu : v = u <;> simp [x₁, hvu, hxu]
    have hcntx : inducedEdgeCount G x = inducedEdgeCount G x₀ + d := by rw [← hxeq, hcnt_step]
    rw [hcntx, pow_add]
    simp only [lcCenterGate_apply, hxu, ↓reduceIte, Bool.true_eq_false] at hid ⊢
    linear_combination (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
      ((-1 : ℂ) ^ inducedEdgeCount G x₀) * hid

/-- Locally equivalent graphs have locally Clifford equivalent graph states (`main.tex:222`). -/
theorem exists_localClifford_mulVec_graphState_of_lcEquiv [DecidableEq V]
    {G H : SimpleGraph V} (h : IsLCEquiv G H) :
    ∃ U : V → Matrix Bool Bool ℂ,
      (∀ v, IsSingleQubitClifford (U v)) ∧
      tensorOp U *ᵥ (graphState G).ofLp = (graphState H).ofLp :=
  h.ind (P := fun K => ∃ U : V → Matrix Bool Bool ℂ,
      (∀ v, IsSingleQubitClifford (U v)) ∧
      tensorOp U *ᵥ (graphState G).ofLp = (graphState K).ofLp)
    ⟨fun _ => 1, fun _ => isSingleQubitClifford_one, by rw [tensorOp_one, Matrix.one_mulVec]⟩
    (fun K u _ ih => by
      obtain ⟨U, hU, hUG⟩ := ih
      refine ⟨fun v => lcUnitary K u v * U v,
        fun v => (lcUnitary_isClifford K u v).mul (hU v), ?_⟩
      rw [← tensorOp_mul, ← Matrix.mulVec_mulVec, hUG, tensorOp_lcUnitary_mulVec_graphState])

end GraphStates

section SeparabilityCriteria

variable {V : Type*} [Fintype V]

/-- A product state across `A | V \ A` cannot equal a nonzero multiple of `|G⟩` if `G` has an edge
crossing `A | V \ A`. -/
theorem not_factor_graphState_of_crossing_edge (G : SimpleGraph V)
    (A : Finset V) {u v : V} (huv : G.Adj u v) (huA : u ∈ A) (hvA : v ∉ A)
    {c : ℂ} (hc : c ≠ 0)
    (ψ₁ : (A → Bool) → ℂ) (ψ₂ : ({ w : V // w ∉ A } → Bool) → ℂ)
    (hfac : ∀ x : V → Bool,
      c * (graphState G).ofLp x =
        ψ₁ (fun w => x w.1) * ψ₂ (fun w => x w.1)) : False := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv
  let x00 : V → Bool := fun _ => false
  let x10 : V → Bool := Function.update x00 u true
  let x01 : V → Bool := Function.update x00 v true
  let x11 : V → Bool := Function.update x10 v true
  have hdet0 : (c * (graphState G).ofLp x00) * (c * (graphState G).ofLp x11) -
      (c * (graphState G).ofLp x10) * (c * (graphState G).ofLp x01) = 0 := by
    rw [hfac x00, hfac x11, hfac x10, hfac x01]
    have hA1 : (fun w : A => x00 w.1) = (fun w : A => x01 w.1) := by
      funext ⟨w, hw⟩; have h : w ≠ v := fun hEq => hvA (hEq ▸ hw); simp [x00, x01, h]
    have hA2 : (fun w : A => x10 w.1) = (fun w : A => x11 w.1) := by
      funext ⟨w, hw⟩; have h : w ≠ v := fun hEq => hvA (hEq ▸ hw); simp [x10, x11, h]
    have hB1 : (fun w : { w : V // w ∉ A } => x00 w.1) = (fun w => x10 w.1) := by
      funext ⟨w, hw⟩; have h : w ≠ u := fun hEq => hw (hEq ▸ huA); simp [x00, x10, h]
    have hB2 : (fun w : { w : V // w ∉ A } => x01 w.1) = (fun w => x11 w.1) := by
      funext ⟨w, hw⟩
      have h : w ≠ u := fun hEq => hw (hEq ▸ huA)
      by_cases hwv : w = v
      · subst hwv; simp [x01, x11]
      · simp [x01, x11, x10, hwv, h]
    rw [hA1, hA2, hB1, hB2]; ring
  have hc00 : inducedEdgeCount G x00 = 0 := by
    rw [inducedEdgeCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ ⟨_, hall⟩
    induction e using Sym2.ind with
    | _ a b => exact Bool.false_ne_true (hall a (Sym2.mem_mk_left a b))
  have hc10 : inducedEdgeCount G x10 = 0 := by
    have h := inducedEdgeCount_update_not G x00 u
    simp only [x00, ↓reduceIte] at h
    have h0 : ({ w : V | G.Adj u w ∧ false = true } : Set V).ncard = 0 := by simp
    change inducedEdgeCount G x10 = _ at h
    rw [h, hc00, h0]
  have hc01 : inducedEdgeCount G x01 = 0 := by
    have h := inducedEdgeCount_update_not G x00 v
    simp only [x00, ↓reduceIte] at h
    have h0 : ({ w : V | G.Adj v w ∧ false = true } : Set V).ncard = 0 := by simp
    change inducedEdgeCount G x01 = _ at h
    rw [h, hc00, h0]
  have hc11 : inducedEdgeCount G x11 = 1 := by
    have h := inducedEdgeCount_update_not G x10 v
    have hv10 : x10 v = false := by simp [x10, x00, hne.symm]
    simp only [hv10, ↓reduceIte] at h
    have hset : ({ w : V | G.Adj v w ∧ x10 w = true } : Set V) = {u} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, x10, x00]
      by_cases hwu : w = u
      · subst hwu; simp [(G.adj_comm _ _).mp huv]
      · simp [hwu]
    change inducedEdgeCount G x11 = _ at h
    rw [h, hc10, hset, Set.ncard_singleton]
  simp only [graphState_apply, hc00, hc10, hc01, hc11, pow_zero, pow_one, mul_one] at hdet0
  have hs_ne : (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity :
      (0 : ℝ) < (2 : ℝ) ^ Fintype.card V)))
  have hprod_ne : (-2 : ℂ) * (c * (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hc hs_ne))
  exact hprod_ne (by linear_combination hdet0)

/-- If no edge of `G` crosses between `A` and `V \ A`, then `|G⟩` factors as
`|G[A]⟩ ⊗ |G[V \ A]⟩`. -/
theorem graphState_factor_of_no_crossing_edges [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (hno : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v) (x : V → Bool) :
    (graphState G).ofLp x =
      (graphState (G.induce (A : Set V))).ofLp (fun w => x w.1) *
        (graphState (G.induce { w : V | w ∉ A })).ofLp (fun w => x w.1) := by
  classical
  have hedge : inducedEdgeCount G x =
      inducedEdgeCount (G.induce (A : Set V)) (fun w => x w.1) +
        inducedEdgeCount (G.induce { w : V | w ∉ A }) (fun w => x w.1) := by
    let E := Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ v ∈ e, x v = true
    let EA := E.filter fun e => ∀ v ∈ e, v ∈ A
    let EC := E.filter fun e => ∀ v ∈ e, v ∉ A
    have hdisj : Disjoint EA EC := by
      rw [Finset.disjoint_left]
      intro e heA heC
      induction e using Sym2.ind with
      | _ a b =>
        exact (Finset.mem_filter.mp heC).2 a (Sym2.mem_mk_left a b)
          ((Finset.mem_filter.mp heA).2 a (Sym2.mem_mk_left a b))
    have hunion : E = EA ∪ EC := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, EA, EC]
      constructor
      · intro he
        have hadj := (Finset.mem_filter.mp he).2.1
        induction e using Sym2.ind with
        | _ a b =>
          by_cases ha : a ∈ A
          · left
            refine ⟨he, fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with hv | hv
            · exact hv ▸ ha
            · rw [hv]; by_contra hb; exact hno a ha b hb hadj
          · right
            refine ⟨he, fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with hv | hv
            · exact hv ▸ ha
            · rw [hv]; intro hb; exact hno b hb a ha ((G.adj_comm _ _).mp hadj)
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hcardA : EA.card = inducedEdgeCount (G.induce (A : Set V)) (fun w => x w.1) := by
      rw [inducedEdgeCount_eq_card_filter]
      symm
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        obtain ⟨hadj, hall⟩ := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩, ?_⟩
          · intro v hv
            rcases Sym2.mem_iff.mp (by simpa using hv) with hv | hv
            · rw [hv]; exact hall a (Sym2.mem_mk_left a b)
            · rw [hv]; exact hall b (Sym2.mem_mk_right a b)
          · intro v hv
            rcases Sym2.mem_iff.mp (by simpa using hv) with hv | hv
            · rw [hv]; exact a.2
            · rw [hv]; exact b.2
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.val_injective hEq
      · intro e he
        obtain ⟨heE, hallA⟩ := Finset.mem_filter.mp he
        obtain ⟨hadj, hallx⟩ := (Finset.mem_filter.mp heE).2
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∈ A := hallA a (Sym2.mem_mk_left a b)
          have hb : b ∈ A := hallA b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩, rfl⟩
          intro v hv
          rcases Sym2.mem_iff.mp hv with hv | hv
          · rw [hv]; exact hallx a (Sym2.mem_mk_left a b)
          · rw [hv]; exact hallx b (Sym2.mem_mk_right a b)
    have hcardC : EC.card = inducedEdgeCount (G.induce { w : V | w ∉ A }) (fun w => x w.1) := by
      rw [inducedEdgeCount_eq_card_filter]
      symm
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        obtain ⟨hadj, hall⟩ := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩, ?_⟩
          · intro v hv
            rcases Sym2.mem_iff.mp (by simpa using hv) with hv | hv
            · rw [hv]; exact hall a (Sym2.mem_mk_left a b)
            · rw [hv]; exact hall b (Sym2.mem_mk_right a b)
          · intro v hv
            rcases Sym2.mem_iff.mp (by simpa using hv) with hv | hv
            · rw [hv]; exact a.2
            · rw [hv]; exact b.2
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.val_injective hEq
      · intro e he
        obtain ⟨heE, hallC⟩ := Finset.mem_filter.mp he
        obtain ⟨hadj, hallx⟩ := (Finset.mem_filter.mp heE).2
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∉ A := hallC a (Sym2.mem_mk_left a b)
          have hb : b ∉ A := hallC b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩, rfl⟩
          intro v hv
          rcases Sym2.mem_iff.mp hv with hv | hv
          · rw [hv]; exact hallx a (Sym2.mem_mk_left a b)
          · rw [hv]; exact hallx b (Sym2.mem_mk_right a b)
    rw [inducedEdgeCount_eq_card_filter]
    change E.card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardC]
  have hcards : Fintype.card V =
      Fintype.card (A : Set V) + Fintype.card { w : V | w ∉ A } := by
    have h1 : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
    have h2 : Fintype.card { w : V | w ∉ A } = (Finset.univ \ A).card := by
      rw [Fintype.card_subtype]; congr 1; ext w; simp
    rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    exact (Nat.add_sub_of_le (Finset.card_le_univ A)).symm
  simp only [graphState_apply, hedge, pow_add]
  have hsqrt : (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((2 : ℝ) ^ Fintype.card (A : Set V)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ Fintype.card { w : V | w ∉ A }))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity), ← pow_add, ← hcards]
  rw [hsqrt]; ring

/-- Local unitaries preserve the existence of crossing edges across any bipartition `A | V \ A`. -/
theorem crossing_edge_iff_of_localUnitary_graphState [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {U : V → Matrix Bool Bool ℂ}
    (hU : ∀ v, U v ∈ unitaryGroup Bool ℂ) {c : ℂ} (hc : c ≠ 0)
    (heq : tensorOp U *ᵥ (graphState G₁).ofLp = c • (graphState G₂).ofLp)
    (A : Finset V) :
    (∃ u ∈ A, ∃ v ∉ A, G₁.Adj u v) ↔ (∃ u ∈ A, ∃ v ∉ A, G₂.Adj u v) := by
  suffices hfwd : ∀ (H₁ H₂ : SimpleGraph V) (W : V → Matrix Bool Bool ℂ) (a : ℂ),
      (∀ v, W v ∈ unitaryGroup Bool ℂ) → a ≠ 0 →
      tensorOp W *ᵥ (graphState H₁).ofLp = a • (graphState H₂).ofLp →
      (∀ u ∈ A, ∀ v ∉ A, ¬ H₁.Adj u v) → (∀ u ∈ A, ∀ v ∉ A, ¬ H₂.Adj u v) by
    constructor
    · intro h1; by_contra h2; push Not at h2
      have hUinv : tensorOp (fun v => (U v)ᴴ) *ᵥ (graphState G₂).ofLp =
          c⁻¹ • (graphState G₁).ofLp := by
        have h1' : tensorOp (fun v => (U v)ᴴ) *ᵥ (tensorOp U *ᵥ (graphState G₁).ofLp) =
            (graphState G₁).ofLp := by
          rw [Matrix.mulVec_mulVec, tensorOp_mul]
          have h1 : (fun v => (U v)ᴴ * U v) = fun _ => 1 :=
            funext fun v => by
              simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU v)
          rw [h1, tensorOp_one, Matrix.one_mulVec]
        rw [heq, Matrix.mulVec_smul] at h1'
        have := congrArg (c⁻¹ • ·) h1'
        simpa [smul_smul, inv_mul_cancel₀ hc] using this
      have hUconj : ∀ v, (U v)ᴴ ∈ unitaryGroup Bool ℂ := fun v => by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU v)
      have hno1 := hfwd G₂ G₁ (fun v => (U v)ᴴ) c⁻¹ hUconj (inv_ne_zero hc) hUinv h2
      obtain ⟨u, hu, v, hv, huv⟩ := h1
      exact hno1 u hu v hv huv
    · intro h2; by_contra h1; push Not at h1
      have hno2 := hfwd G₁ G₂ U c hU hc heq h1
      obtain ⟨u, hu, v, hv, huv⟩ := h2
      exact hno2 u hu v hv huv
  intro H₁ H₂ W a _ ha hW hno1 u hu v hv huv
  let W_A : Matrix (A → Bool) (A → Bool) ℂ := tensorOp (fun w : A => W w.1)
  let W_C : Matrix ({ w : V // w ∉ A } → Bool) ({ w : V // w ∉ A } → Bool) ℂ :=
    tensorOp (fun w : { w : V // w ∉ A } => W w.1)
  let φ₁ : (A → Bool) → ℂ := W_A *ᵥ (graphState (H₁.induce (A : Set V))).ofLp
  let φ₂ : ({ w : V // w ∉ A } → Bool) → ℂ :=
    W_C *ᵥ (graphState (H₁.induce { w : V | w ∉ A })).ofLp
  have hfac : ∀ x : V → Bool, a * (graphState H₂).ofLp x =
      φ₁ (fun w => x w.1) * φ₂ (fun w => x w.1) := by
    intro x
    have hx := congrFun hW x
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [← hx]
    simp only [Matrix.mulVec, dotProduct, tensorOp_apply, φ₁, φ₂, W_A, W_C]
    have hsplit : ∀ y : V → Bool,
        (∏ w : V, W w (x w) (y w)) * (graphState H₁).ofLp y =
        ((∏ w : A, W w.1 (x w.1) (y w.1)) * (graphState (H₁.induce (A : Set V))).ofLp
          (fun w => y w.1)) *
        ((∏ w : { w : V // w ∉ A }, W w.1 (x w.1) (y w.1)) *
          (graphState (H₁.induce { w : V | w ∉ A })).ofLp (fun w => y w.1)) := by
      intro y
      rw [graphState_factor_of_no_crossing_edges H₁ A hno1 y]
      have hprod : ∏ w : V, W w (x w) (y w) =
          (∏ w : A, W w.1 (x w.1) (y w.1)) *
            (∏ w : { w : V // w ∉ A }, W w.1 (x w.1) (y w.1)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
        congr 1
        · refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro w _; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩
          · intro _ _; rfl
        · refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro w _; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩
          · intro _ _; rfl
      rw [hprod]; ring
    simp_rw [hsplit]
    rw [← Equiv.sum_comp (splitConfig A).symm, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hz1 : (fun w : A => (splitConfig A).symm (z, t) w.1) = z := by
      funext ⟨w, hw⟩; exact splitConfig_symm_of_mem A z t hw
    have ht1 : (fun w : { w : V // w ∉ A } => (splitConfig A).symm (z, t) w.1) = t := by
      funext ⟨w, hw⟩; exact splitConfig_symm_of_not_mem A z t hw
    have hp1 : (∏ w : A, W w.1 (x w.1) ((splitConfig A).symm (z, t) w.1)) =
        ∏ w : A, W w.1 (x w.1) (z w) :=
      Finset.prod_congr rfl fun w _ => by rw [splitConfig_symm_of_mem A z t w.2]
    have hp2 : (∏ w : { w : V // w ∉ A }, W w.1 (x w.1) ((splitConfig A).symm (z, t) w.1)) =
        ∏ w : { w : V // w ∉ A }, W w.1 (x w.1) (t w) :=
      Finset.prod_congr rfl fun w _ => by rw [splitConfig_symm_of_not_mem A z t w.2]
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) hp1 (congrArg (graphState (H₁.induce (A : Set V))).ofLp hz1))
      (congrArg₂ (· * ·) hp2 (congrArg (graphState (H₁.induce { w : V | w ∉ A })).ofLp ht1))
  exact not_factor_graphState_of_crossing_edge H₂ A huv hu hv ha φ₁ φ₂ hfac

/-- If a local unitary maps `|G⟩` to a nonzero scalar multiple of a matching graph state `|π⟩`,
then `G = π` literally (used in the converse of Proposition `prop:cond_k_pairaibility`). -/
theorem eq_of_localUnitary_graphState_isMatching [DecidableEq V] {G π : SimpleGraph V} {k : ℕ}
    (hπ : IsMatchingGraph π k) {U : V → Matrix Bool Bool ℂ}
    (hU : ∀ v, U v ∈ unitaryGroup Bool ℂ) {c : ℂ} (hc : c ≠ 0)
    (heq : tensorOp U *ᵥ (graphState G).ofLp = c • (graphState π).ofLp) : G = π := by
  ext u v
  constructor
  · intro huv
    have hdegπ : (π.neighborSet u).ncard ≤ 1 := hπ.neighborSet_ncard_le u
    have hu_has : ∃ w, π.Adj u w := by
      have hcross := (crossing_edge_iff_of_localUnitary_graphState hU hc heq {u}).mp
        ⟨u, Finset.mem_singleton_self u, v, by simp [(G.ne_of_adj huv).symm], huv⟩
      obtain ⟨u', hu', w, _, huw⟩ := hcross
      rw [Finset.mem_singleton.mp hu'] at huw
      exact ⟨w, huw⟩
    obtain ⟨w, huw⟩ := hu_has
    by_cases hvw : v = w
    · exact hvw ▸ huw
    · exfalso
      have hpair_no : ¬ ∃ a ∈ ({u, w} : Finset V), ∃ b ∉ ({u, w} : Finset V), π.Adj a b := by
        rintro ⟨a, ha, b, hb, hab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        push Not at hb
        rcases ha with ha | ha
        · rw [ha] at hab
          have hsub : ({w, b} : Set V) ⊆ π.neighborSet u := by
            intro x hx; rcases hx with rfl | rfl
            · exact huw
            · exact hab
          have h2 : 2 ≤ (π.neighborSet u).ncard := by
            calc 2 = ({w, b} : Set V).ncard := (Set.ncard_pair (Ne.symm hb.2)).symm
              _ ≤ (π.neighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
        · rw [ha] at hab
          have hdegw := hπ.neighborSet_ncard_le w
          have hsub : ({u, b} : Set V) ⊆ π.neighborSet w := by
            intro x hx; rcases hx with rfl | rfl
            · exact (π.adj_comm _ _).mp huw
            · exact hab
          have h2 : 2 ≤ (π.neighborSet w).ncard := by
            calc 2 = ({u, b} : Set V).ncard := (Set.ncard_pair (Ne.symm hb.1)).symm
              _ ≤ (π.neighborSet w).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
      have hv_not : v ∉ ({u, w} : Finset V) := by
        simp [(G.ne_of_adj huv).symm, hvw]
      exact hpair_no ((crossing_edge_iff_of_localUnitary_graphState hU hc heq {u, w}).mp
        ⟨u, Finset.mem_insert_self u {w}, v, hv_not, huv⟩)
  · intro huv
    have hcross := (crossing_edge_iff_of_localUnitary_graphState hU hc heq {u}).mpr
      ⟨u, Finset.mem_singleton_self u, v, by simp [(π.ne_of_adj huv).symm], huv⟩
    obtain ⟨u', hu', w, hw_not, huw⟩ := hcross
    rw [Finset.mem_singleton.mp hu'] at huw
    by_cases hvw : w = v
    · exact hvw ▸ huw
    · exfalso
      have hpair_no : ¬ ∃ a ∈ ({u, v} : Finset V), ∃ b ∉ ({u, v} : Finset V), π.Adj a b := by
        rintro ⟨a, ha, b, hb, hab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        push Not at hb
        rcases ha with ha | ha
        · rw [ha] at hab
          have hdegu := hπ.neighborSet_ncard_le u
          have hsub : ({v, b} : Set V) ⊆ π.neighborSet u := by
            intro x hx; rcases hx with rfl | rfl
            · exact huv
            · exact hab
          have h2 : 2 ≤ (π.neighborSet u).ncard := by
            calc 2 = ({v, b} : Set V).ncard := (Set.ncard_pair (Ne.symm hb.2)).symm
              _ ≤ (π.neighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
        · rw [ha] at hab
          have hdegv := hπ.neighborSet_ncard_le v
          have hsub : ({u, b} : Set V) ⊆ π.neighborSet v := by
            intro x hx; rcases hx with rfl | rfl
            · exact (π.adj_comm _ _).mp huv
            · exact hab
          have h2 : 2 ≤ (π.neighborSet v).ncard := by
            calc 2 = ({u, b} : Set V).ncard := (Set.ncard_pair (Ne.symm hb.1)).symm
              _ ≤ (π.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
      have hw_not2 : w ∉ ({u, v} : Finset V) := by
        simp only [Finset.mem_singleton] at hw_not
        simp [hw_not, hvw]
      exact hpair_no ((crossing_edge_iff_of_localUnitary_graphState hU hc heq {u, v}).mp
        ⟨u, Finset.mem_insert_self u {v}, w, hw_not2, huw⟩)

end SeparabilityCriteria

end Papers.arxiv_2309_09956
