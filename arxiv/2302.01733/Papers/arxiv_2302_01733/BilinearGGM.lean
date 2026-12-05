module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Cao, Hong Yen Tran, Son Hoang Dau,
   Xun Yi, Emanuele Viterbo, Chen Feng, Yu-Chih Huang, Jingge Zhu, Stanislav Kruglik, Han Mao
   Kiah, "Committed Private Information Retrieval", arXiv:2302.01733,
   https://arxiv.org/abs/2302.01733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2302_01733.BilinearGGMCore

import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Generic Bilinear Group Model Master Bound for Lai–Malavolta Setup

This module establishes the master query-complexity bound in the Type-III generic bilinear group
model for adversaries receiving the Lai–Malavolta public parameters
$(G_1, \{G_1^{\alpha^j}\}_{j=1}^n, G_2, \{G_2^{\alpha^j}\}_{j \in [2n] \setminus \{n+1\}}, G_T)$
(Algorithm 1, `main.tex:558-560`).

## Main definitions

* `Papers.arxiv_2302_01733.LMGGMInput`: the encoded Lai–Malavolta setup labels handed to a
  generic bilinear group adversary.
* `Papers.arxiv_2302_01733.mkLMGGMInput`: constructs `LMGGMInput` from group labelings
  `(L₁, L₂, L_T)` and secret trapdoor `α : ZMod p`.
* `Papers.arxiv_2302_01733.lmBilinearGame`: generic bilinear group game with Lai–Malavolta
  setup inputs and winning predicate `W`.

## Main results

* `Papers.arxiv_2302_01733.succProbability_lmBilinearGame_le`: for prime `p`, if a winning
  predicate `W` holds on at most `E` points `α : ZMod p` for every symbolic assignment of
  degree-`≤ n` polynomials in $\mathbb{G}_1$ and degree-`≤ 2n` polynomials with vanishing
  $X^{n+1}$-coefficient in $\mathbb{G}_2$, then any `T`-query adversary wins `lmBilinearGame W A`
  with probability at most
  `(((3 * T + 3 * n + 3 + |κ₁| + |κ₂|).choose 2) * (3 * n) + E) / p`.
-/

public section

namespace Papers.arxiv_2302_01733

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomOracle Polynomial
open scoped NNReal ENNReal

/-! ### Lai–Malavolta Generic Bilinear Group Game -/

/-- The Lai–Malavolta public-parameter labels given to a generic bilinear group adversary
(`main.tex:558-560`): generator labels `g₁, g₂, gT`, powers $G_1^{\alpha^j}$ for
$j \in \{1, \dots, n\}$, and powers $G_2^{\alpha^k}$ for $k \in \{1, \dots, 2n\} \setminus \{n+1\}$.
-/
structure LMGGMInput (n : ℕ) (S₁ S₂ S_T : Type) where
  /-- Label of generator $G_1$. -/
  g₁ : S₁
  /-- Labels of $G_1^{\alpha^{j+1}}$ for `j : Fin n`. -/
  g1Pow : Fin n → S₁
  /-- Label of generator $G_2$. -/
  g₂ : S₂
  /-- Labels of $G_2^{\alpha^{k+1}}$ for `k : Fin (2 * n)` with `k + 1 ≠ n + 1`. -/
  g2Pow : (k : Fin (2 * n)) → k.val + 1 ≠ n + 1 → S₂
  /-- Label of generator $G_T = e(G_1, G_2)$. -/
  gT : S_T

/-- Map label functions across an `LMGGMInput`. -/
@[expose] def LMGGMInput.map {n : ℕ} {S₁ S₂ S_T S₁' S₂' S_T' : Type}
    (f₁ : S₁ → S₁') (f₂ : S₂ → S₂') (fT : S_T → S_T')
    (inp : LMGGMInput n S₁ S₂ S_T) : LMGGMInput n S₁' S₂' S_T' where
  g₁ := f₁ inp.g₁
  g1Pow j := f₁ (inp.g1Pow j)
  g₂ := f₂ inp.g₂
  g2Pow k hk := f₂ (inp.g2Pow k hk)
  gT := fT inp.gT

/-- Construct the Lai–Malavolta public-parameter labels from group labelings `(L₁, L₂, L_T)`
and secret `α : ZMod p`. -/
@[expose] def mkLMGGMInput {p : ℕ} {S₁ S₂ S_T : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)
    (n : ℕ) (α : ZMod p) : LMGGMInput n S₁ S₂ S_T where
  g₁ := L₁ 1
  g1Pow j := L₁ (α ^ (j.val + 1))
  g₂ := L₂ 1
  g2Pow k _ := L₂ (α ^ (k.val + 1))
  gT := L_T 1

/-- $\mathbb{G}_1$ power-label projection of `mkLMGGMInput`. -/
theorem mkLMGGMInput_g1Pow {p : ℕ} {S₁ S₂ S_T : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)
    (n : ℕ) (α : ZMod p) (j : Fin n) :
    (mkLMGGMInput L₁ L₂ L_T n α).g1Pow j = L₁ (α ^ (j.val + 1)) := rfl

/-- Generic bilinear group game with Lai–Malavolta public parameters. Uniform injective
labelings `L₁, L₂, L_T` and a uniform secret `α : ZMod p` are sampled; the adversary receives
`mkLMGGMInput L₁ L₂ L_T n α`, queries the bilinear group oracle, and outputs classical data `o : γ`
together with group labels in `S₁` (indexed by `κ₁`) and `S₂` (indexed by `κ₂`). It wins when all
output labels are valid encodings of exponents `(u, v)` satisfying `W α o u v`. -/
@[expose] noncomputable def lmBilinearGame
    {p n : ℕ} {S₁ S₂ S_T γ κ₁ κ₂ : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (γ × (κ₁ → S₁) × (κ₂ → S₂))) : Game :=
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
    (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (runBilinearLabeled L₁ L₂ L_T (A (mkLMGGMInput L₁ L₂ L_T n α))).map fun out ↦
            decide (∃ (u : κ₁ → ZMod p) (v : κ₂ → ZMod p),
              (∀ i, L₁ (u i) = out.2.1 i) ∧ (∀ j, L₂ (v j) = out.2.2 j) ∧ W α out.1 u v)

/-- Bind characterization of `lmBilinearGame`. -/
theorem lmBilinearGame_eq_bind
    {p n : ℕ} {S₁ S₂ S_T γ κ₁ κ₂ : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (γ × (κ₁ → S₁) × (κ₂ → S₂))) :
    lmBilinearGame hS₁ hS₂ hST W A =
      (@PMF.uniformOfFintype (ZMod p ↪ S₁) _ hS₁).bind fun L₁ ↦
        (@PMF.uniformOfFintype (ZMod p ↪ S₂) _ hS₂).bind fun L₂ ↦
          (@PMF.uniformOfFintype (ZMod p ↪ S_T) _ hST).bind fun L_T ↦
            (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
              (runBilinearLabeled L₁ L₂ L_T (A (mkLMGGMInput L₁ L₂ L_T n α))).map fun out ↦
                decide (∃ (u : κ₁ → ZMod p) (v : κ₂ → ZMod p),
                  (∀ i, L₁ (u i) = out.2.1 i) ∧ (∀ j, L₂ (v j) = out.2.2 j) ∧ W α out.1 u v) :=
  rfl

/-! ### Step 1: Reduction to Three Uniform Permutations -/

private noncomputable def permLMGame {p n : ℕ} {γ κ₁ κ₂ : Type} [NeZero p]
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (B : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      ProbOracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₁ ↦
    (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
      (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (runBilinearLabeled (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
              (σT : ZMod p → ZMod p) (B (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
            W α out.1 (fun i ↦ σ₁.symm (out.2.1 i)) (fun j ↦ σ₂.symm (out.2.2 j))

private noncomputable def relabelLMOut {p n : ℕ} {S₁ S₂ S_T γ κ₁ κ₂ : Type}
    (j₁ : ZMod p ↪ S₁) (j₂ : ZMod p ↪ S₂) (jT : ZMod p ↪ S_T)
    (A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (γ × (κ₁ → S₁) × (κ₂ → S₂)))
    (inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p)) :
    ProbOracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
      (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p)) :=
  (fun out ↦ (out.1,
      (fun i ↦ (Function.partialInv j₁ (out.2.1 i)).getD 0),
      (fun j ↦ (Function.partialInv j₂ (out.2.2 j)).getD 0))) <$>
    bgRelabel j₁ j₂ jT (A (inp.map j₁ j₂ jT))

private theorem isQueryBounded_relabelLMOut {p n : ℕ} {S₁ S₂ S_T γ κ₁ κ₂ : Type}
    (j₁ : ZMod p ↪ S₁) (j₂ : ZMod p ↪ S₂) (jT : ZMod p ↪ S_T)
    {A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) (γ × (κ₁ → S₁) × (κ₂ → S₂))}
    {T : ℕ} (hA : ∀ inp, (A inp).IsQueryBounded T)
    (inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p)) :
    (relabelLMOut j₁ j₂ jT A inp).IsQueryBounded T :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_bgRelabel j₁ j₂ jT (hA _))

private theorem lmBilinearGame_le_bind_permLMGame
    {p n : ℕ} {S₁ S₂ S_T γ κ₁ κ₂ : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (γ × (κ₁ → S₁) × (κ₂ → S₂))) :
    lmBilinearGame hS₁ hS₂ hST W A true ≤
      ((@PMF.uniformOfFintype (ZMod p ↪ S₁) _ hS₁).bind fun j₁ ↦
        (@PMF.uniformOfFintype (ZMod p ↪ S₂) _ hS₂).bind fun j₂ ↦
          (@PMF.uniformOfFintype (ZMod p ↪ S_T) _ hST).bind fun jT ↦
            permLMGame W (relabelLMOut j₁ j₂ jT A)) true := by
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  unfold lmBilinearGame permLMGame
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans (T := ZMod p) (α := S₁)]
  refine PMF.bind_apply_mono_on_support _ _ fun j₁ _ ↦ ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
    (PMF.uniformOfFintype (ZMod p ↪ S₂))]
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans (T := ZMod p) (α := S₂)]
  refine PMF.bind_apply_mono_on_support _ _ fun j₂ _ ↦ ?_
  conv_lhs =>
    arg 1; arg 2; intro σ₂
    rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
      (PMF.uniformOfFintype (ZMod p ↪ S_T))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
    (PMF.uniformOfFintype (ZMod p ↪ S_T))]
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans (T := ZMod p) (α := S_T)]
  refine PMF.bind_apply_mono_on_support _ _ fun jT _ ↦ ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
    (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))]
  conv_lhs =>
    arg 1; arg 2; intro σ₂
    rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
      (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
    (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))]
  refine PMF.bind_apply_mono_on_support _ _ fun σ₁ _ ↦
    PMF.bind_apply_mono_on_support _ _ fun σ₂ _ ↦
      PMF.bind_apply_mono_on_support _ _ fun σT _ ↦
        PMF.bind_apply_mono_on_support _ _ fun α _ ↦ ?_
  have hinp : (mkLMGGMInput (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
      (σT : ZMod p → ZMod p) n α).map j₁ j₂ jT =
      mkLMGGMInput (fun β ↦ j₁ (σ₁ β)) (fun β ↦ j₂ (σ₂ β)) (fun β ↦ jT (σT β)) n α := rfl
  have hmap :
      runBilinearLabeled (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p) (σT : ZMod p → ZMod p)
          (relabelLMOut j₁ j₂ jT A (mkLMGGMInput σ₁ σ₂ σT n α)) =
        (fun out ↦ (out.1,
            (fun i ↦ (Function.partialInv j₁ (out.2.1 i)).getD 0),
            (fun j ↦ (Function.partialInv j₂ (out.2.2 j)).getD 0))) <$>
          runBilinearLabeled (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p) (σT : ZMod p → ZMod p)
            (bgRelabel j₁ j₂ jT
              (A (mkLMGGMInput (fun β ↦ j₁ (σ₁ β)) (fun β ↦ j₂ (σ₂ β))
                (fun β ↦ jT (σT β)) n α))) := by
    unfold relabelLMOut
    rw [hinp, runBilinearLabeled_map]
  rw [hmap, runBilinearLabeled_relabel, PMF.monad_map_eq_map, PMF.map_comp, PMF.map, PMF.map]
  refine PMF.bind_apply_mono_on_support _ _ fun out _ ↦ ?_
  by_cases h : ∃ (u : κ₁ → ZMod p) (v : κ₂ → ZMod p),
      (∀ i, j₁ (σ₁ (u i)) = out.2.1 i) ∧ (∀ j, j₂ (σ₂ (v j)) = out.2.2 j) ∧ W α out.1 u v
  · obtain ⟨u, v, hu, hv, hW⟩ := h
    have hσ₁ : (fun i ↦ σ₁.symm ((Function.partialInv j₁ (out.2.1 i)).getD 0)) = u := by
      funext i
      rw [← hu i, Function.partialInv_left j₁.injective]
      simp
    have hσ₂ : (fun j ↦ σ₂.symm ((Function.partialInv j₂ (out.2.2 j)).getD 0)) = v := by
      funext j
      rw [← hv j, Function.partialInv_left j₂.injective]
      simp
    calc _ ≤ 1 := PMF.coe_le_one _ _
      _ = _ := by simp [Function.comp_def, hσ₁, hσ₂, hW]
  · simp only [PMF.pure_apply, Function.comp_def, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, decide_eq_false_iff_not.mpr h, Bool.true_eq_false, ↓reduceIte]
    exact zero_le

/-! ### Step 2: Tabulation and Translation to Primitive Polynomial Queries -/

private def tabulateM {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    (act : K → OracleComp spec R) : List K → OracleComp spec (K → R)
  | [] => pure 0
  | k :: l => do
    let r ← act k
    let t ← tabulateM act l
    return Function.update t k r

private theorem isQueryBounded_tabulateM {I K R : Type} {spec : OracleSpec I}
    [DecidableEq K] [Zero R] {act : K → OracleComp spec R}
    (hact : ∀ k, (act k).IsQueryBounded 1) (l : List K) :
    (tabulateM act l).IsQueryBounded l.length := by
  induction l with
  | nil => exact IsCostBounded.pure _ 0
  | cons k l ih =>
    exact ((hact k).bind fun r ↦ ih.bind fun t ↦
      IsCostBounded.pure (Function.update t k r) 0).mono (by simp only [List.length_cons]; omega)

private theorem interpret_tabulateM_pure {I K R : Type} {spec : OracleSpec I}
    [DecidableEq K] [Zero R] (h : (i : I) → PMF (spec i)) (act : K → OracleComp spec R)
    (g : K → R) (hact : ∀ k, OracleComp.interpret h (act k) = PMF.pure (g k)) (l : List K) :
    OracleComp.interpret h (tabulateM act l) = PMF.pure fun k ↦ if k ∈ l then g k else 0 := by
  induction l with
  | nil => simp only [tabulateM, OracleComp.interpret_pure, List.not_mem_nil, ite_false]; rfl
  | cons k l ih =>
    simp only [tabulateM, interp_norm, pmf_norm, hact, ih]
    congr 1 with k' : 1
    by_cases hk : k' = k <;> simp [hk]

private theorem map_bind_eq_of_step {A A' B B' σ σ' : Type} (φ : A → A') (ψ : B → B')
    (r : σ → σ') (I : σ → Prop) {m : PMF (A × σ)} {m' : PMF (A' × σ')}
    (hm : m.map (fun x ↦ (φ x.1, r x.2)) = m') (hI : ∀ x ∈ m.support, I x.2)
    (f : A × σ → PMF (B × σ)) (f' : A' × σ' → PMF (B' × σ'))
    (hf : ∀ a s, I s → (f (a, s)).map (fun x ↦ (ψ x.1, r x.2)) = f' (φ a, r s)) :
    (m.bind f).map (fun x ↦ (ψ x.1, r x.2)) = m'.bind f' := by
  rw [PMF.map_bind, ← hm, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun x hx ↦ hf x.1 x.2 (hI x hx)

private theorem map_run_tabulateM {I I' K R R' Q Q' : Type} {spec : OracleSpec I}
    {spec' : OracleSpec I'} [DecidableEq K] [Zero R] [Zero R']
    (h : (i : I) → StateT Q PMF (spec i)) (h' : (i : I') → StateT Q' PMF (spec' i))
    (act : K → OracleComp spec R) (act' : K → OracleComp spec' R') (φ : R → R') (hφ : φ 0 = 0)
    (r : Q → Q') (I : Q → Prop)
    (hpres : ∀ i s, I s → ∀ a s', (a, s') ∈ (h i s).support → I s')
    (hstep : ∀ k s, I s → ((OracleComp.interpret h (act k)).run s).map
      (fun x ↦ (φ x.1, r x.2)) = (OracleComp.interpret h' (act' k)).run (r s))
    (l : List K) (s : Q) (hs : I s) :
    ((OracleComp.interpret h (tabulateM act l)).run s).map (fun x ↦ (fun k ↦ φ (x.1 k), r x.2)) =
      (OracleComp.interpret h' (tabulateM act' l)).run (r s) := by
  induction l generalizing s with
  | nil => simp [tabulateM, interp_norm, pmf_norm, Pi.zero_def, hφ]
  | cons k l ih =>
    simp only [tabulateM, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    refine map_bind_eq_of_step φ (fun (t : K → R) k ↦ φ (t k)) r I (hstep k s hs)
      (fun x hx ↦ OracleComp.run_interpret_invariant h I hpres (act k) s hs x.1 x.2 hx) _ _ ?_
    intro a s₁ hs₁
    refine map_bind_eq_of_step (fun (t : K → R) k ↦ φ (t k)) (fun (t : K → R) k ↦ φ (t k)) r I
      (ih s₁ hs₁)
      (fun x hx ↦ OracleComp.run_interpret_invariant h I hpres _ s₁ hs₁ x.1 x.2 hx) _ _ ?_
    intro t s₂ _
    simp only [PMF.pure_map]
    congr 2 with k'
    by_cases hk : k' = k <;> simp [hk]

/-- Translate a bilinear group query into at most 3 `TriPrim` polynomial-table queries. -/
private noncomputable def bgToPrim {p : ℕ} :
    (q : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p)) →
      OracleComp (TriPrimSpec p) (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p) q)
  | .label₁ β => OracleComp.query (spec := TriPrimSpec p) (.g1, .fwd (C β))
  | .op₁ ℓ₁ ℓ₂ c₁ c₂ => do
    let P₁ ← OracleComp.query (spec := TriPrimSpec p) (.g1, .inv ℓ₁)
    let P₂ ← OracleComp.query (spec := TriPrimSpec p) (.g1, .inv ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPrimSpec p) (.g1, .fwd (C c₁ * P₁ + C c₂ * P₂))
    return some ℓ
  | .label₂ β => OracleComp.query (spec := TriPrimSpec p) (.g2, .fwd (C β))
  | .op₂ ℓ₁ ℓ₂ c₁ c₂ => do
    let P₁ ← OracleComp.query (spec := TriPrimSpec p) (.g2, .inv ℓ₁)
    let P₂ ← OracleComp.query (spec := TriPrimSpec p) (.g2, .inv ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPrimSpec p) (.g2, .fwd (C c₁ * P₁ + C c₂ * P₂))
    return some ℓ
  | .labelT β => OracleComp.query (spec := TriPrimSpec p) (.gT, .fwd (C β))
  | .opT ℓ₁ ℓ₂ c₁ c₂ => do
    let P₁ ← OracleComp.query (spec := TriPrimSpec p) (.gT, .inv ℓ₁)
    let P₂ ← OracleComp.query (spec := TriPrimSpec p) (.gT, .inv ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPrimSpec p) (.gT, .fwd (C c₁ * P₁ + C c₂ * P₂))
    return some ℓ
  | .pair ℓ₁ ℓ₂ => do
    let P₁ ← OracleComp.query (spec := TriPrimSpec p) (.g1, .inv ℓ₁)
    let P₂ ← OracleComp.query (spec := TriPrimSpec p) (.g2, .inv ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPrimSpec p) (.gT, .fwd (P₁ * P₂))
    return some ℓ

/-- Translate a bilinear group query into at most 3 `TriPermQuery` permutation queries. -/
private def bgToTriPerm {p : ℕ} :
    (q : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p)) →
      OracleComp (TriPermSpec p) (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p) q)
  | .label₁ β => OracleComp.query (spec := TriPermSpec p) (.g1, .forward β)
  | .op₁ ℓ₁ ℓ₂ c₁ c₂ => do
    let y₁ ← OracleComp.query (spec := TriPermSpec p) (.g1, .inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := TriPermSpec p) (.g1, .inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPermSpec p) (.g1, .forward (c₁ * y₁ + c₂ * y₂))
    return some ℓ
  | .label₂ β => OracleComp.query (spec := TriPermSpec p) (.g2, .forward β)
  | .op₂ ℓ₁ ℓ₂ c₁ c₂ => do
    let y₁ ← OracleComp.query (spec := TriPermSpec p) (.g2, .inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := TriPermSpec p) (.g2, .inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPermSpec p) (.g2, .forward (c₁ * y₁ + c₂ * y₂))
    return some ℓ
  | .labelT β => OracleComp.query (spec := TriPermSpec p) (.gT, .forward β)
  | .opT ℓ₁ ℓ₂ c₁ c₂ => do
    let y₁ ← OracleComp.query (spec := TriPermSpec p) (.gT, .inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := TriPermSpec p) (.gT, .inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPermSpec p) (.gT, .forward (c₁ * y₁ + c₂ * y₂))
    return some ℓ
  | .pair ℓ₁ ℓ₂ => do
    let y₁ ← OracleComp.query (spec := TriPermSpec p) (.g1, .inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := TriPermSpec p) (.g2, .inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := TriPermSpec p) (.gT, .forward (y₁ * y₂))
    return some ℓ

private abbrev G2Index (n : ℕ) := {k : Fin (2 * n) // k.val + 1 ≠ n + 1}

private noncomputable def primLMGame {p n : ℕ} {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    OracleComp (TriPrimSpec p) (γ × (κ₁ → (ZMod p)[X]) × (κ₂ → (ZMod p)[X])) := do
  let g₁ ← OracleComp.query (spec := TriPrimSpec p) (.g1, .fwd (1 : (ZMod p)[X]))
  let g1Pow ← tabulateM (R := ZMod p)
    (fun j : Fin n ↦ OracleComp.query (spec := TriPrimSpec p) (.g1, .fwd (X ^ (j.val + 1))))
    (Finset.univ : Finset (Fin n)).toList
  let g₂ ← OracleComp.query (spec := TriPrimSpec p) (.g2, .fwd (1 : (ZMod p)[X]))
  let g2Pow ← tabulateM (R := ZMod p)
    (fun k : G2Index n ↦ OracleComp.query (spec := TriPrimSpec p) (.g2, .fwd (X ^ (k.1.val + 1))))
    (Finset.univ : Finset (G2Index n)).toList
  let gT ← OracleComp.query (spec := TriPrimSpec p) (.gT, .fwd (1 : (ZMod p)[X]))
  let out ← OracleComp.interpret bgToPrim
    (D ⟨g₁, g1Pow, g₂, fun k hk ↦ g2Pow ⟨k, hk⟩, gT⟩)
  let P₁ ← tabulateM (R := (ZMod p)[X])
    (fun i : κ₁ ↦ OracleComp.query (spec := TriPrimSpec p) (.g1, .inv (out.2.1 i)))
    (Finset.univ : Finset κ₁).toList
  let P₂ ← tabulateM (R := (ZMod p)[X])
    (fun j : κ₂ ↦ OracleComp.query (spec := TriPrimSpec p) (.g2, .inv (out.2.2 j)))
    (Finset.univ : Finset κ₂).toList
  return (out.1, P₁, P₂)

private noncomputable def permLMProg {p n : ℕ} {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (α : ZMod p)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    OracleComp (TriPermSpec p) (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p)) := do
  let g₁ ← OracleComp.query (spec := TriPermSpec p) (.g1, .forward 1)
  let g1Pow ← tabulateM (R := ZMod p)
    (fun j : Fin n ↦ OracleComp.query (spec := TriPermSpec p) (.g1, .forward (α ^ (j.val + 1))))
    (Finset.univ : Finset (Fin n)).toList
  let g₂ ← OracleComp.query (spec := TriPermSpec p) (.g2, .forward 1)
  let g2Pow ← tabulateM (R := ZMod p)
    (fun k : G2Index n ↦
      OracleComp.query (spec := TriPermSpec p) (.g2, .forward (α ^ (k.1.val + 1))))
    (Finset.univ : Finset (G2Index n)).toList
  let gT ← OracleComp.query (spec := TriPermSpec p) (.gT, .forward 1)
  let out ← OracleComp.interpret bgToTriPerm
    (D ⟨g₁, g1Pow, g₂, fun k hk ↦ g2Pow ⟨k, hk⟩, gT⟩)
  let u ← tabulateM (R := ZMod p)
    (fun i : κ₁ ↦ OracleComp.query (spec := TriPermSpec p) (.g1, .inverse (out.2.1 i)))
    (Finset.univ : Finset κ₁).toList
  let v ← tabulateM (R := ZMod p)
    (fun j : κ₂ ↦ OracleComp.query (spec := TriPermSpec p) (.g2, .inverse (out.2.2 j)))
    (Finset.univ : Finset κ₂).toList
  return (out.1, u, v)

private theorem isQueryBounded_primLMGame {p n T : ℕ} {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))}
    (hD : ∀ inp, (D inp).IsQueryBounded T) :
    (primLMGame D).IsQueryBounded (3 * T + 3 * n + 3 + Fintype.card κ₁ + Fintype.card κ₂) := by
  have hq (q : TriPrim p) : (OracleComp.query (spec := TriPrimSpec p) q).IsQueryBounded 1 :=
    IsCostBounded.query q
  have htoPrim : ∀ query : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p),
      (bgToPrim query).IsQueryBounded
        ((fun _ : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p) ↦ 3) query) := by
    intro query
    cases query with
    | label₁ _ | label₂ _ | labelT _ => exact (hq _).mono (by norm_num)
    | op₁ _ _ _ _ | op₂ _ _ _ _ | opT _ _ _ _ | pair _ _ =>
      exact ((hq _).bind fun _ ↦ (hq _).bind fun _ ↦
        (hq _).bind fun _ ↦ IsCostBounded.pure _ 0).mono (by norm_num)
  have hD' (inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p)) :
      IsCostBounded (fun _ : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p) ↦ 3)
        (D inp) (T * 3) :=
    (hD inp).isCostBounded_mul_of_forall_le fun _ ↦ le_rfl
  have hcardG2 : Fintype.card (G2Index n) ≤ 2 * n := by
    calc Fintype.card (G2Index n) ≤ Fintype.card (Fin (2 * n)) := Fintype.card_subtype_le _
      _ = 2 * n := Fintype.card_fin (2 * n)
  have h :=
    (hq (.g1, .fwd 1)).bind fun g₁ ↦
      (isQueryBounded_tabulateM (R := ZMod p)
        (fun j : Fin n ↦ hq (.g1, .fwd (X ^ (j.val + 1))))
        (Finset.univ : Finset (Fin n)).toList).bind fun g1Pow ↦
        (hq (.g2, .fwd 1)).bind fun g₂ ↦
          (isQueryBounded_tabulateM (R := ZMod p)
            (fun k : G2Index n ↦ hq (.g2, .fwd (X ^ (k.1.val + 1))))
            (Finset.univ : Finset (G2Index n)).toList).bind fun g2Pow ↦
            (hq (.gT, .fwd 1)).bind fun gT ↦
              (IsCostBounded.interpret htoPrim
                (hD' ⟨g₁, g1Pow, g₂, fun k hk ↦ g2Pow ⟨k, hk⟩, gT⟩)).bind fun out ↦
                (isQueryBounded_tabulateM (R := (ZMod p)[X])
                  (fun i : κ₁ ↦ hq (.g1, .inv (out.2.1 i)))
                  (Finset.univ : Finset κ₁).toList).bind fun P₁ ↦
                  (isQueryBounded_tabulateM (R := (ZMod p)[X])
                    (fun j : κ₂ ↦ hq (.g2, .inv (out.2.2 j)))
                    (Finset.univ : Finset κ₂).toList).bind fun P₂ ↦
                    IsCostBounded.pure (out.1, P₁, P₂) 0
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at h
  exact h.mono (by omega)

/-! ### Step 3: Degree and Missing-Monomial Invariant on `triSymOracle` -/

/-- Structural invariant on the symbolic triple table for Lai–Malavolta public parameters:
polynomials in $\mathbb{G}_1$ have degree $\le n$; polynomials in $\mathbb{G}_2$ have degree
$\le 2n$ and zero coefficient at $X^{n+1}$; polynomials in $\mathbb{G}_T$ have degree $\le 3n$. -/
private def LMInvariant {p : ℕ} (n : ℕ) (tt : TriTab p) : Prop :=
  (∀ e ∈ tt.1, e.1.natDegree ≤ n) ∧
    (∀ e ∈ tt.2.1, e.1.natDegree ≤ 2 * n ∧ e.1.coeff (n + 1) = 0) ∧
    (∀ e ∈ tt.2.2, e.1.natDegree ≤ 3 * n)

private theorem lmInvariant_nil {p : ℕ} (n : ℕ) : LMInvariant (p := p) n ([], [], []) :=
  ⟨by simp, by simp, by simp⟩

private theorem lmInvariant_fwd_g1 {p : ℕ} [NeZero p] {n : ℕ} {P : (ZMod p)[X]}
    (hP : P.natDegree ≤ n) {tt tt' : TriTab p} (htt : LMInvariant n tt) {ℓ : ZMod p}
    (h : (ℓ, tt') ∈ (triSymOracle (.g1, .fwd P) tt).support) : LMInvariant n tt' := by
  rcases tt with ⟨t₁, t₂, tT⟩
  simp only [triSymOracle_g1, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a₀, t₁'⟩, hw, rfl, rfl⟩ := h
  refine ⟨fun e he ↦ ?_, htt.2.1, htt.2.2⟩
  rcases (symOracle1_support (.fwd P) t₁ a₀ t₁' hw).2 e he with he' | ⟨Q, m, hQ, rfl⟩ | ⟨b, m, rfl⟩
  · exact htt.1 e he'
  · injection hQ with hPQ; subst hPQ; exact hP
  · simp

private theorem lmInvariant_fwd_g2 {p : ℕ} [NeZero p] {n : ℕ} {P : (ZMod p)[X]}
    (hP : P.natDegree ≤ 2 * n ∧ P.coeff (n + 1) = 0) {tt tt' : TriTab p} (htt : LMInvariant n tt)
    {ℓ : ZMod p} (h : (ℓ, tt') ∈ (triSymOracle (.g2, .fwd P) tt).support) : LMInvariant n tt' := by
  rcases tt with ⟨t₁, t₂, tT⟩
  simp only [triSymOracle_g2, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a₀, t₂'⟩, hw, rfl, rfl⟩ := h
  refine ⟨htt.1, fun e he ↦ ?_, htt.2.2⟩
  rcases (symOracle1_support (.fwd P) t₂ a₀ t₂' hw).2 e he with he' | ⟨Q, m, hQ, rfl⟩ | ⟨b, m, rfl⟩
  · exact htt.2.1 e he'
  · injection hQ with hPQ; subst hPQ; exact hP
  · exact ⟨by simp, by simp⟩

private theorem lmInvariant_fwd_gT {p : ℕ} [NeZero p] {n : ℕ} {P : (ZMod p)[X]}
    (hP : P.natDegree ≤ 3 * n) {tt tt' : TriTab p} (htt : LMInvariant n tt) {ℓ : ZMod p}
    (h : (ℓ, tt') ∈ (triSymOracle (.gT, .fwd P) tt).support) : LMInvariant n tt' := by
  rcases tt with ⟨t₁, t₂, tT⟩
  simp only [triSymOracle_gT, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a₀, tT'⟩, hw, rfl, rfl⟩ := h
  refine ⟨htt.1, htt.2.1, fun e he ↦ ?_⟩
  rcases (symOracle1_support (.fwd P) tT a₀ tT' hw).2 e he with he' | ⟨Q, m, hQ, rfl⟩ | ⟨b, m, rfl⟩
  · exact htt.2.2 e he'
  · injection hQ with hPQ; subst hPQ; exact hP
  · simp

private theorem lmInvariant_inv_g1 {p : ℕ} [NeZero p] {n : ℕ} {ℓ : ZMod p}
    {tt tt' : TriTab p} (htt : LMInvariant n tt) {P : (ZMod p)[X]}
    (h : (P, tt') ∈ (triSymOracle (.g1, .inv ℓ) tt).support) :
    LMInvariant n tt' ∧ P.natDegree ≤ n := by
  rcases tt with ⟨t₁, t₂, tT⟩
  simp only [triSymOracle_g1, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a₀, t₁'⟩, hw, rfl, rfl⟩ := h
  have h1 : ∀ e ∈ t₁', e.1.natDegree ≤ n := by
    intro e he
    rcases (symOracle1_support (.inv ℓ) t₁ a₀ t₁' hw).2 e he with
      he' | ⟨_, _, hcon, _⟩ | ⟨b, m, rfl⟩
    · exact htt.1 e he'
    · cases hcon
    · simp
  obtain ⟨m, hm⟩ := symOracle1_inv_mem_fst ℓ t₁ a₀ t₁' hw
  exact ⟨⟨h1, htt.2.1, htt.2.2⟩, h1 (a₀, m) hm⟩

private theorem lmInvariant_inv_g2 {p : ℕ} [NeZero p] {n : ℕ} {ℓ : ZMod p}
    {tt tt' : TriTab p} (htt : LMInvariant n tt) {P : (ZMod p)[X]}
    (h : (P, tt') ∈ (triSymOracle (.g2, .inv ℓ) tt).support) :
    LMInvariant n tt' ∧ P.natDegree ≤ 2 * n ∧ P.coeff (n + 1) = 0 := by
  rcases tt with ⟨t₁, t₂, tT⟩
  simp only [triSymOracle_g2, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a₀, t₂'⟩, hw, rfl, rfl⟩ := h
  have h2 : ∀ e ∈ t₂', e.1.natDegree ≤ 2 * n ∧ e.1.coeff (n + 1) = 0 := by
    intro e he
    rcases (symOracle1_support (.inv ℓ) t₂ a₀ t₂' hw).2 e he with
      he' | ⟨_, _, hcon, _⟩ | ⟨b, m, rfl⟩
    · exact htt.2.1 e he'
    · cases hcon
    · exact ⟨by simp, by simp⟩
  obtain ⟨m, hm⟩ := symOracle1_inv_mem_fst ℓ t₂ a₀ t₂' hw
  exact ⟨⟨htt.1, h2, htt.2.2⟩, h2 (a₀, m) hm⟩

private theorem lmInvariant_inv_gT {p : ℕ} [NeZero p] {n : ℕ} {ℓ : ZMod p}
    {tt tt' : TriTab p} (htt : LMInvariant n tt) {P : (ZMod p)[X]}
    (h : (P, tt') ∈ (triSymOracle (.gT, .inv ℓ) tt).support) :
    LMInvariant n tt' ∧ P.natDegree ≤ 3 * n := by
  rcases tt with ⟨t₁, t₂, tT⟩
  simp only [triSymOracle_gT, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a₀, tT'⟩, hw, rfl, rfl⟩ := h
  have hT : ∀ e ∈ tT', e.1.natDegree ≤ 3 * n := by
    intro e he
    rcases (symOracle1_support (.inv ℓ) tT a₀ tT' hw).2 e he with
      he' | ⟨_, _, hcon, _⟩ | ⟨b, m, rfl⟩
    · exact htt.2.2 e he'
    · cases hcon
    · simp
  obtain ⟨m, hm⟩ := symOracle1_inv_mem_fst ℓ tT a₀ tT' hw
  exact ⟨⟨htt.1, htt.2.1, hT⟩, hT (a₀, m) hm⟩

private theorem lmInvariant_bgToPrim {p : ℕ} [NeZero p] {n : ℕ}
    (q : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p)) (tt : TriTab p) (htt : LMInvariant n tt)
    (a : BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p) q) (tt' : TriTab p)
    (h : (a, tt') ∈ ((OracleComp.interpret triSymOracle (bgToPrim q)).run tt).support) :
    LMInvariant n tt' := by
  cases q with
  | label₁ β =>
    exact lmInvariant_fwd_g1 (P := C β) (by simp) htt (by simpa [bgToPrim, StateT.run] using h)
  | label₂ β =>
    exact lmInvariant_fwd_g2 (P := C β) ⟨by simp, by simp⟩ htt
      (by simpa [bgToPrim, StateT.run] using h)
  | labelT β =>
    exact lmInvariant_fwd_gT (P := C β) (by simp) htt (by simpa [bgToPrim, StateT.run] using h)
  | op₁ ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgToPrim, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨⟨P₁, tt₁⟩, h₁, ⟨P₂, tt₂⟩, h₂, ⟨ℓ, tt₃⟩, h₃, -, rfl⟩ := h
    obtain ⟨htt₁, hP₁⟩ := lmInvariant_inv_g1 htt h₁
    obtain ⟨htt₂, hP₂⟩ := lmInvariant_inv_g1 htt₁ h₂
    have hdeg : (C c₁ * P₁ + C c₂ * P₂).natDegree ≤ n :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le c₁ P₁).trans hP₁)
        ((Polynomial.natDegree_C_mul_le c₂ P₂).trans hP₂))
    exact lmInvariant_fwd_g1 hdeg htt₂ h₃
  | op₂ ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgToPrim, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨⟨P₁, tt₁⟩, h₁, ⟨P₂, tt₂⟩, h₂, ⟨ℓ, tt₃⟩, h₃, -, rfl⟩ := h
    obtain ⟨htt₁, hP₁⟩ := lmInvariant_inv_g2 htt h₁
    obtain ⟨htt₂, hP₂⟩ := lmInvariant_inv_g2 htt₁ h₂
    have hdeg : (C c₁ * P₁ + C c₂ * P₂).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le c₁ P₁).trans hP₁.1)
        ((Polynomial.natDegree_C_mul_le c₂ P₂).trans hP₂.1))
    have hcoeff : (C c₁ * P₁ + C c₂ * P₂).coeff (n + 1) = 0 := by
      rw [coeff_add, coeff_C_mul, coeff_C_mul, hP₁.2, hP₂.2, mul_zero, mul_zero, add_zero]
    exact lmInvariant_fwd_g2 ⟨hdeg, hcoeff⟩ htt₂ h₃
  | opT ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgToPrim, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨⟨P₁, tt₁⟩, h₁, ⟨P₂, tt₂⟩, h₂, ⟨ℓ, tt₃⟩, h₃, -, rfl⟩ := h
    obtain ⟨htt₁, hP₁⟩ := lmInvariant_inv_gT htt h₁
    obtain ⟨htt₂, hP₂⟩ := lmInvariant_inv_gT htt₁ h₂
    have hdeg : (C c₁ * P₁ + C c₂ * P₂).natDegree ≤ 3 * n :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le c₁ P₁).trans hP₁)
        ((Polynomial.natDegree_C_mul_le c₂ P₂).trans hP₂))
    exact lmInvariant_fwd_gT hdeg htt₂ h₃
  | pair ℓ₁ ℓ₂ =>
    simp only [bgToPrim, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨⟨P₁, tt₁⟩, h₁, ⟨P₂, tt₂⟩, h₂, ⟨ℓ, tt₃⟩, h₃, -, rfl⟩ := h
    obtain ⟨htt₁, hP₁⟩ := lmInvariant_inv_g1 htt h₁
    obtain ⟨htt₂, hP₂⟩ := lmInvariant_inv_g2 htt₁ h₂
    have hdeg : (P₁ * P₂).natDegree ≤ 3 * n :=
      (Polynomial.natDegree_mul_le (p := P₁) (q := P₂)).trans (by omega)
    exact lmInvariant_fwd_gT hdeg htt₂ h₃

private theorem run_tabulateM_invariant {I K R Q : Type} {spec : OracleSpec I}
    [DecidableEq K] [Zero R] (h : (i : I) → StateT Q PMF (spec i)) (Inv : Q → Prop)
    (P : R → Prop) (hP0 : P 0)
    (act : K → OracleComp spec R)
    (hact : ∀ k s, Inv s → ∀ a s', (a, s') ∈ ((OracleComp.interpret h (act k)).run s).support →
      Inv s' ∧ P a)
    (l : List K) (s : Q) (hs : Inv s) :
    ∀ t s', (t, s') ∈ ((OracleComp.interpret h (tabulateM act l)).run s).support →
      Inv s' ∧ ∀ k, P (t k) := by
  induction l generalizing s with
  | nil =>
    intro t s' hm
    simp only [tabulateM, interp_norm, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hs, fun _ ↦ hP0⟩
  | cons k l ih =>
    intro t s' hm
    simp only [tabulateM, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨⟨r, s₁⟩, h₁, ⟨t₀, s₂⟩, h₂, rfl, rfl⟩ := hm
    obtain ⟨hs₁, hr⟩ := hact k s hs r s₁ h₁
    obtain ⟨hs₂, ht₀⟩ := ih s₁ hs₁ t₀ s' h₂
    refine ⟨hs₂, fun k' ↦ ?_⟩
    by_cases hk : k' = k
    · subst hk; simpa using hr
    · simpa [Function.update, hk] using ht₀ k'

private theorem primLMGame_sym_support {p n : ℕ} [NeZero p] {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p)))
    {y : (γ × (κ₁ → (ZMod p)[X]) × (κ₂ → (ZMod p)[X])) × TriTab p}
    (hy : y ∈ ((OracleComp.interpret triSymOracle (primLMGame D)).run ([], [], [])).support) :
    LMInvariant n y.2 ∧
      (∀ i : κ₁, (y.1.2.1 i).natDegree ≤ n) ∧
      (∀ j : κ₂, (y.1.2.2 j).natDegree ≤ 2 * n ∧ (y.1.2.2 j).coeff (n + 1) = 0) := by
  simp only [primLMGame, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
  obtain ⟨⟨g₁, s₁⟩, hg₁, ⟨g1Pow, s₂⟩, hg1Pow, ⟨g₂, s₃⟩, hg₂, ⟨g2Pow, s₄⟩, hg2Pow,
    ⟨gT, s₅⟩, hgT, ⟨out, s₆⟩, hout, ⟨P₁, s₇⟩, hP₁, ⟨P₂, s₈⟩, hP₂, rfl⟩ := hy
  have hs₁ : LMInvariant n s₁ := lmInvariant_fwd_g1 (by simp) (lmInvariant_nil n) hg₁
  have hs₂ : LMInvariant n s₂ :=
    (run_tabulateM_invariant triSymOracle (LMInvariant n) (fun _ ↦ True) trivial _
      (fun j s hs a s' hm ↦ ⟨lmInvariant_fwd_g1
        ((Polynomial.natDegree_X_pow_le _).trans (Nat.succ_le_of_lt j.isLt)) hs
        (by simpa [StateT.run] using hm), trivial⟩)
      _ s₁ hs₁ g1Pow s₂ hg1Pow).1
  have hs₃ : LMInvariant n s₃ :=
    lmInvariant_fwd_g2 ⟨by simp, by simp [Polynomial.coeff_one]⟩ hs₂ hg₂
  have hs₄ : LMInvariant n s₄ :=
    (run_tabulateM_invariant triSymOracle (LMInvariant n) (fun _ ↦ True) trivial _
      (fun k s hs a s' hm ↦ ⟨lmInvariant_fwd_g2
        ⟨(Polynomial.natDegree_X_pow_le _).trans (Nat.succ_le_of_lt k.1.isLt),
          by rw [Polynomial.coeff_X_pow, ite_eq_right k.2.symm]⟩ hs
        (by simpa [StateT.run] using hm), trivial⟩)
      _ s₃ hs₃ g2Pow s₄ hg2Pow).1
  have hs₅ : LMInvariant n s₅ := lmInvariant_fwd_gT (by simp) hs₄ hgT
  have hs₆ : LMInvariant n s₆ := by
    rw [OracleComp.interpret_interpret] at hout
    exact OracleComp.run_interpret_invariant
      (fun q ↦ OracleComp.interpret triSymOracle (bgToPrim q))
      (LMInvariant n) (fun q s hs a s' hm ↦ lmInvariant_bgToPrim q s hs a s' hm)
      _ s₅ hs₅ out s₆ hout
  obtain ⟨hs₇, hP₁_inv⟩ :=
    run_tabulateM_invariant triSymOracle (LMInvariant n) (fun P : (ZMod p)[X] ↦ P.natDegree ≤ n)
      (by simp) _
      (fun i s hs P s' hm ↦ lmInvariant_inv_g1 hs (by simpa [StateT.run] using hm))
      _ s₆ hs₆ P₁ s₇ hP₁
  obtain ⟨hs₈, hP₂_inv⟩ :=
    run_tabulateM_invariant triSymOracle (LMInvariant n)
      (fun P : (ZMod p)[X] ↦ P.natDegree ≤ 2 * n ∧ P.coeff (n + 1) = 0)
      ⟨by simp, by simp⟩ _
      (fun j s hs P s' hm ↦ lmInvariant_inv_g2 hs (by simpa [StateT.run] using hm))
      _ s₇ hs₇ P₂ s₈ hP₂
  exact ⟨hs₈, hP₁_inv, hP₂_inv⟩

/-! ### Step 4: Real-to-Lazy and Real-to-Symbolic Bounds -/

private theorem interpret_triEvalPerm_bgToTriPerm {p : ℕ}
    (σ₁ σ₂ σT : Equiv.Perm (ZMod p))
    (query : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p)) :
    OracleComp.interpret (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q)) (bgToTriPerm query) =
      PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
        (σT : ZMod p → ZMod p) query) := by
  have hpi (σ : Equiv.Perm (ZMod p)) (x : ZMod p) :
      Function.partialInv (σ : ZMod p → ZMod p) x = some (σ.symm x) :=
    (σ.injective.isPartialInv _ _).mpr (by simp)
  cases query with
  | label₁ β => simp [bgToTriPerm, triEvalPerm_g1, bgAnswer_label₁]
  | label₂ β => simp [bgToTriPerm, triEvalPerm_g2, bgAnswer_label₂]
  | labelT β => simp [bgToTriPerm, triEvalPerm_gT, bgAnswer_labelT]
  | op₁ ℓ₁ ℓ₂ c₁ c₂ =>
    simp [bgToTriPerm, triEvalPerm_g1, bgAnswer_op₁, hpi, PMF.monad_bind_eq_bind]
  | op₂ ℓ₁ ℓ₂ c₁ c₂ =>
    simp [bgToTriPerm, triEvalPerm_g2, bgAnswer_op₂, hpi, PMF.monad_bind_eq_bind]
  | opT ℓ₁ ℓ₂ c₁ c₂ =>
    simp [bgToTriPerm, triEvalPerm_gT, bgAnswer_opT, hpi, PMF.monad_bind_eq_bind]
  | pair ℓ₁ ℓ₂ =>
    simp [bgToTriPerm, triEvalPerm_g1, triEvalPerm_g2, triEvalPerm_gT, bgAnswer_pair, hpi,
      PMF.monad_bind_eq_bind]

private theorem interpret_triEvalPerm_permLMProg {p n : ℕ} {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (σ₁ σ₂ σT : Equiv.Perm (ZMod p)) (α : ZMod p)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    OracleComp.interpret (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q)) (permLMProg α D) =
      (OracleComp.interpret
        (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
          (σT : ZMod p → ZMod p) query))
        (D (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
          (out.1, (fun i ↦ σ₁.symm (out.2.1 i)), (fun j ↦ σ₂.symm (out.2.2 j))) := by
  have hg1Pow := interpret_tabulateM_pure (spec := TriPermSpec p) (R := ZMod p)
    (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q))
    (fun j : Fin n ↦ OracleComp.query (spec := TriPermSpec p) (.g1, .forward (α ^ (j.val + 1))))
    (fun j : Fin n ↦ σ₁ (α ^ (j.val + 1))) (fun j ↦ by simp [triEvalPerm_g1])
    (Finset.univ : Finset (Fin n)).toList
  have hg2Pow := interpret_tabulateM_pure (spec := TriPermSpec p) (R := ZMod p)
    (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q))
    (fun k : G2Index n ↦
      OracleComp.query (spec := TriPermSpec p) (.g2, .forward (α ^ (k.1.val + 1))))
    (fun k : G2Index n ↦ σ₂ (α ^ (k.1.val + 1))) (fun k ↦ by simp [triEvalPerm_g2])
    (Finset.univ : Finset (G2Index n)).toList
  have hu (out : γ × (κ₁ → ZMod p) × (κ₂ → ZMod p)) :=
    interpret_tabulateM_pure (spec := TriPermSpec p) (R := ZMod p)
      (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q))
      (fun i : κ₁ ↦ OracleComp.query (spec := TriPermSpec p) (.g1, .inverse (out.2.1 i)))
      (fun i : κ₁ ↦ σ₁.symm (out.2.1 i)) (fun i ↦ by simp [triEvalPerm_g1])
      (Finset.univ : Finset κ₁).toList
  have hv (out : γ × (κ₁ → ZMod p) × (κ₂ → ZMod p)) :=
    interpret_tabulateM_pure (spec := TriPermSpec p) (R := ZMod p)
      (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q))
      (fun j : κ₂ ↦ OracleComp.query (spec := TriPermSpec p) (.g2, .inverse (out.2.2 j)))
      (fun j : κ₂ ↦ σ₂.symm (out.2.2 j)) (fun j ↦ by simp [triEvalPerm_g2])
      (Finset.univ : Finset κ₂).toList
  simp only [permLMProg, interp_norm, pmf_norm, hg1Pow, hg2Pow, hu, hv,
    OracleComp.interpret_interpret, interpret_triEvalPerm_bgToTriPerm]
  simp only [triEvalPerm_g1, triEvalPerm_g2, triEvalPerm_gT, RandomPermutation.evalPerm_forward,
    Finset.mem_toList, Finset.mem_univ, ite_true]
  exact PMF.bind_pure_comp _ _

private theorem realBG_step {p : ℕ} [NeZero p] (α : ZMod p)
    (query : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p))
    (s : TriTab p × Bool) (hs : TriConsistent α s.1) :
    ((OracleComp.interpret (withBadFlag (triRealStep α)) (bgToPrim query)).run s).map
        (fun y ↦ (y.1, triRep α y.2.1)) =
      (OracleComp.interpret triAnswer (bgToTriPerm query)).run (triRep α s.1) := by
  let r (s : TriTab p × Bool) := triRep α s.1
  let I (s : TriTab p × Bool) : Prop := TriConsistent α s.1
  cases query with
  | label₁ β =>
    simpa only [bgToPrim, bgToTriPerm, OracleComp.interpret_query, eval_C] using
      triRealFl_fwd_map hs .g1 (C β)
  | label₂ β =>
    simpa only [bgToPrim, bgToTriPerm, OracleComp.interpret_query, eval_C] using
      triRealFl_fwd_map hs .g2 (C β)
  | labelT β =>
    simpa only [bgToPrim, bgToTriPerm, OracleComp.interpret_query, eval_C] using
      triRealFl_fwd_map hs .gT (C β)
  | op₁ ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgToPrim, bgToTriPerm, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs .g1 ℓ₁)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs _ hy) _ _ fun P₁ s₁ hs₁ ↦ ?_
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs₁ .g1 ℓ₂)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs₁ _ hy) _ _ fun P₂ s₂ hs₂ ↦ ?_
    refine map_bind_eq_of_step id id r (fun _ ↦ True)
      (by
        simpa only [id, eval_add, eval_mul, eval_C] using
          triRealFl_fwd_map hs₂ .g1 (C c₁ * P₁ + C c₂ * P₂))
      (fun _ _ ↦ trivial) _ _ fun _ _ _ ↦ ?_
    simp only [PMF.pure_map, id]
  | op₂ ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgToPrim, bgToTriPerm, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs .g2 ℓ₁)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs _ hy) _ _ fun P₁ s₁ hs₁ ↦ ?_
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs₁ .g2 ℓ₂)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs₁ _ hy) _ _ fun P₂ s₂ hs₂ ↦ ?_
    refine map_bind_eq_of_step id id r (fun _ ↦ True)
      (by
        simpa only [id, eval_add, eval_mul, eval_C] using
          triRealFl_fwd_map hs₂ .g2 (C c₁ * P₁ + C c₂ * P₂))
      (fun _ _ ↦ trivial) _ _ fun _ _ _ ↦ ?_
    simp only [PMF.pure_map, id]
  | opT ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgToPrim, bgToTriPerm, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs .gT ℓ₁)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs _ hy) _ _ fun P₁ s₁ hs₁ ↦ ?_
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs₁ .gT ℓ₂)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs₁ _ hy) _ _ fun P₂ s₂ hs₂ ↦ ?_
    refine map_bind_eq_of_step id id r (fun _ ↦ True)
      (by
        simpa only [id, eval_add, eval_mul, eval_C] using
          triRealFl_fwd_map hs₂ .gT (C c₁ * P₁ + C c₂ * P₂))
      (fun _ _ ↦ trivial) _ _ fun _ _ _ ↦ ?_
    simp only [PMF.pure_map, id]
  | pair ℓ₁ ℓ₂ =>
    simp only [bgToPrim, bgToTriPerm, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs .g1 ℓ₁)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs _ hy) _ _ fun P₁ s₁ hs₁ ↦ ?_
    refine map_bind_eq_of_step (eval α) id r I (triRealFl_inv_map hs₁ .g2 ℓ₂)
      (fun _ hy ↦ triConsistent_of_mem_support_withBadFlag hs₁ _ hy) _ _ fun P₂ s₂ hs₂ ↦ ?_
    refine map_bind_eq_of_step id id r (fun _ ↦ True)
      (by simpa only [id, eval_mul] using triRealFl_fwd_map hs₂ .gT (P₁ * P₂))
      (fun _ _ ↦ trivial) _ _ fun _ _ _ ↦ ?_
    simp only [PMF.pure_map, id]

private theorem realLM_eq_lazy {p n : ℕ} [NeZero p] {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (α : ZMod p)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    ((OracleComp.interpret (withBadFlag (triRealStep α)) (primLMGame D)).run
        (([], [], []), false)).map
        (fun r ↦ ((r.1.1, (fun i ↦ (r.1.2.1 i).eval α), (fun j ↦ (r.1.2.2 j).eval α)),
          triRep α r.2.1)) =
      (OracleComp.interpret triAnswer (permLMProg α D)).run ([], [], []) := by
  let r (s : TriTab p × Bool) := triRep α s.1
  let I (s : TriTab p × Bool) : Prop := TriConsistent α s.1
  let ψ (b : γ × (κ₁ → (ZMod p)[X]) × (κ₂ → (ZMod p)[X])) :=
    (b.1, (fun i ↦ (b.2.1 i).eval α), (fun j ↦ (b.2.2 j).eval α))
  have hpres : ∀ (q : TriPrim p) (s : TriTab p × Bool), I s →
      ∀ a s', (a, s') ∈ (withBadFlag (triRealStep α) q s).support → I s' :=
    fun q s hs _ _ h ↦ triConsistent_of_mem_support_withBadFlag hs q h
  have hgroup (inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p))
      (s : TriTab p × Bool) (hs : I s) :
      ((OracleComp.interpret (withBadFlag (triRealStep α))
          (OracleComp.interpret bgToPrim (D inp))).run s).map (fun y ↦ (y.1, r y.2)) =
        (OracleComp.interpret triAnswer
          (OracleComp.interpret bgToTriPerm (D inp))).run (r s) := by
    rw [OracleComp.interpret_interpret, OracleComp.interpret_interpret]
    exact OracleComp.run_interpret_map_state_of_invariant _ _ r I
      (fun query s hs a s' h ↦
        OracleComp.run_interpret_invariant _ _ hpres (bgToPrim query) s hs a s' h)
      (fun query s hs ↦ realBG_step α query s hs) (D inp) s hs
  have h0 : I (([], [], []), false) :=
    ⟨⟨List.nodup_nil, List.nodup_nil⟩, ⟨List.nodup_nil, List.nodup_nil⟩,
      ⟨List.nodup_nil, List.nodup_nil⟩⟩
  simp only [primLMGame, permLMProg, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine map_bind_eq_of_step id ψ r I
    (by
      have hstep := triRealFl_fwd_map h0 .g1 1
      rw [eval_one] at hstep
      exact hstep)
    (fun y hy ↦ hpres _ _ h0 y.1 y.2 hy) _ _ fun g₁ s₁ hs₁ ↦ ?_
  dsimp only [id]
  refine map_bind_eq_of_step (fun (t : Fin n → ZMod p) j ↦ id (t j)) ψ r I
    (map_run_tabulateM _ _ _ _ id rfl r I hpres
      (fun j s hs ↦ by
        simpa only [OracleComp.interpret_query, id, eval_pow, eval_X] using
          triRealFl_fwd_map hs .g1 (X ^ (j.val + 1)))
      _ s₁ hs₁)
    (fun y hy ↦ OracleComp.run_interpret_invariant _ _ hpres _ s₁ hs₁ y.1 y.2 hy) _ _
    fun g1Pow s₂ hs₂ ↦ ?_
  dsimp only [id]
  refine map_bind_eq_of_step id ψ r I
    (by simpa only [id, StateT.run, eval_one] using triRealFl_fwd_map hs₂ .g2 1)
    (fun y hy ↦ hpres _ _ hs₂ y.1 y.2 hy) _ _ fun g₂ s₃ hs₃ ↦ ?_
  dsimp only [id]
  refine map_bind_eq_of_step (fun (t : G2Index n → ZMod p) k ↦ id (t k)) ψ r I
    (map_run_tabulateM _ _ _ _ id rfl r I hpres
      (fun k s hs ↦ by
        simpa only [OracleComp.interpret_query, id, eval_pow, eval_X] using
          triRealFl_fwd_map hs .g2 (X ^ (k.1.val + 1)))
      _ s₃ hs₃)
    (fun y hy ↦ OracleComp.run_interpret_invariant _ _ hpres _ s₃ hs₃ y.1 y.2 hy) _ _
    fun g2Pow s₄ hs₄ ↦ ?_
  dsimp only [id]
  refine map_bind_eq_of_step id ψ r I
    (by simpa only [id, StateT.run, eval_one] using triRealFl_fwd_map hs₄ .gT 1)
    (fun y hy ↦ hpres _ _ hs₄ y.1 y.2 hy) _ _ fun gT s₅ hs₅ ↦ ?_
  dsimp only [id]
  refine map_bind_eq_of_step id ψ r I
    (hgroup ⟨g₁, g1Pow, g₂, fun k hk ↦ g2Pow ⟨k, hk⟩, gT⟩ s₅ hs₅)
    (fun y hy ↦ OracleComp.run_interpret_invariant _ _
      (fun query s hs a s' h ↦
        OracleComp.run_interpret_invariant _ _ hpres (bgToPrim query) s hs a s' h)
      (D ⟨g₁, g1Pow, g₂, fun k hk ↦ g2Pow ⟨k, hk⟩, gT⟩) s₅ hs₅ y.1 y.2
      (by rwa [OracleComp.interpret_interpret] at hy)) _ _ fun out s₆ hs₆ ↦ ?_
  dsimp only [id]
  refine map_bind_eq_of_step (fun (t : κ₁ → (ZMod p)[X]) i ↦ (t i).eval α) ψ r I
    (map_run_tabulateM _ _ _ _ (eval α) (by simp) r I hpres
      (fun i s hs ↦ by simpa only [OracleComp.interpret_query] using
        triRealFl_inv_map hs .g1 (out.2.1 i))
      _ s₆ hs₆)
    (fun y hy ↦ OracleComp.run_interpret_invariant _ _ hpres _ s₆ hs₆ y.1 y.2 hy) _ _
    fun P₁ s₇ hs₇ ↦ ?_
  refine map_bind_eq_of_step (fun (t : κ₂ → (ZMod p)[X]) j ↦ (t j).eval α) ψ r I
    (map_run_tabulateM _ _ _ _ (eval α) (by simp) r I hpres
      (fun j s hs ↦ by simpa only [OracleComp.interpret_query] using
        triRealFl_inv_map hs .g2 (out.2.2 j))
      _ s₇ hs₇)
    (fun y hy ↦ OracleComp.run_interpret_invariant _ _ hpres _ s₇ hs₇ y.1 y.2 hy) _ _
    fun P₂ s₈ _ ↦ ?_
  rw [PMF.pure_map]

private theorem uniform_interpret_lm_eq_real {p n : ℕ} [NeZero p] {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (α : ZMod p)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind (fun σ₁ ↦
      (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
          (OracleComp.interpret
            (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
              (σT : ZMod p → ZMod p) query))
            (D (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
              (out.1, (fun i ↦ σ₁.symm (out.2.1 i)), (fun j ↦ σ₂.symm (out.2.2 j)))) =
      ((OracleComp.interpret (withBadFlag (triRealStep α)) (primLMGame D)).run
          (([], [], []), false)).map
        fun r ↦ (r.1.1, (fun i ↦ (r.1.2.1 i).eval α), (fun j ↦ (r.1.2.2 j).eval α)) := by
  simpa only [interpret_triEvalPerm_permLMProg, ← realLM_eq_lazy α D, PMF.map_comp,
    Function.comp_def] using triUniform_interpret_eq_lazy (permLMProg α D)

private noncomputable def detLMGame {p n : ℕ} {γ κ₁ κ₂ : Type} [NeZero p]
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₁ ↦
    (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
      (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (OracleComp.interpret
            (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
              (σT : ZMod p → ZMod p) query))
            (D (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
              W α out.1 (fun i ↦ σ₁.symm (out.2.1 i)) (fun j ↦ σ₂.symm (out.2.2 j))

private theorem detLMGame_eq {p n : ℕ} [NeZero p] {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    detLMGame W D = (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
      ((OracleComp.interpret (withBadFlag (triRealStep α)) (primLMGame D)).run
          (([], [], []), false)).bind
        fun r ↦ PMF.pure (W α r.1.1 (fun i ↦ (r.1.2.1 i).eval α) (fun j ↦ (r.1.2.2 j).eval α)) := by
  unfold detLMGame
  have hswap :
      ((PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₁ ↦
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
          (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
            (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
              (OracleComp.interpret
                (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
                  (σT : ZMod p → ZMod p) query))
                (D (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
                  W α out.1 (fun i ↦ σ₁.symm (out.2.1 i)) (fun j ↦ σ₂.symm (out.2.2 j))) =
      (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₁ ↦
          (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
            (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
              (OracleComp.interpret
                (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
                  (σT : ZMod p → ZMod p) query))
                (D (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
                  W α out.1 (fun i ↦ σ₁.symm (out.2.1 i)) (fun j ↦ σ₂.symm (out.2.2 j)) := by
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
      (PMF.uniformOfFintype (ZMod p))]
  rw [hswap]
  refine congrArg _ (funext fun α ↦ ?_)
  calc _ = ((PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₁ ↦
            (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
              (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
                (OracleComp.interpret
                  (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
                    (σT : ZMod p → ZMod p) query))
                  (D (mkLMGGMInput σ₁ σ₂ σT n α))).map fun out ↦
                    (out.1, (fun i ↦ σ₁.symm (out.2.1 i)), (fun j ↦ σ₂.symm (out.2.2 j)))).bind
              fun r ↦ PMF.pure (W α r.1 r.2.1 r.2.2) := by
          simp only [PMF.bind_bind, PMF.map, PMF.pure_bind, Function.comp_def]
    _ = _ := by
          rw [uniform_interpret_lm_eq_real, PMF.bind_map]; rfl

private theorem realLM_le {p n : ℕ} [NeZero p] {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (α : ZMod p) (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    ((OracleComp.interpret (withBadFlag (triRealStep α)) (primLMGame D)).run
        (([], [], []), false)).bind
        (fun r ↦ PMF.pure (W α r.1.1 (fun i ↦ (r.1.2.1 i).eval α) (fun j ↦ (r.1.2.2 j).eval α)))
        true ≤
      ((OracleComp.interpret triSymOracle (primLMGame D)).run ([], [], [])).bind
          (fun y ↦ PMF.pure (W α y.1.1 (fun i ↦ (y.1.2.1 i).eval α) (fun j ↦ (y.1.2.2 j).eval α)))
          true +
        ((OracleComp.interpret triSymOracle (primLMGame D)).run ([], [], [])).bind
          (fun y ↦ PMF.pure (@Decidable.decide (TriHasImageCollision α y.2)
            (Classical.propDecidable _))) true := by
  classical
  have hiub := OracleComp.identicalUntilBad_withBadFlag (triRealStep α) (triSymStep α)
    (triRealStep_agree α)
  have hfst := OracleComp.run_interpret_withBadFlag_map_fst (triSymStep α) triSymOracle
    (triSymStep_map_fst α) (primLMGame D) ([], [], []) false
  refine (hiub.bind_apply_le (primLMGame D) (([], [], []), false) _ true).trans ?_
  rw [hiub.bad_eq, ← hfst, PMF.bind_map, PMF.bind_map]
  refine add_le_add le_rfl (le_of_le_of_eq ?_ (PMF.bind_pure_decide_apply_true _
    (fun y : (γ × (κ₁ → (ZMod p)[X]) × (κ₂ → (ZMod p)[X])) × (TriTab p × Bool) ↦
      TriHasImageCollision α y.2.1)).symm)
  refine PMF.toOuterMeasure_mono _ fun y hy ↦ ?_
  exact OracleComp.run_interpret_invariant (withBadFlag (triSymStep α))
    (fun s ↦ s.2 = true → TriHasImageCollision α s.1) (triSymFlag_preserve α)
    (primLMGame D) (([], [], []), false) (by simp) y.1 y.2 hy.2 hy.1

private theorem uniform_bind_apply_true_le_nat {p : ℕ} [NeZero p] {E : ℕ}
    {f : ZMod p → Bool} (hf : (Finset.univ.filter fun α : ZMod p ↦ f α = true).card ≤ E) :
    ((PMF.uniformOfFintype (ZMod p)).bind fun α ↦ PMF.pure (f α)) true ≤ (E : ℝ≥0∞) / p := by
  classical
  have hE := PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (ZMod p)) fun α ↦ f α = true
  simp only [Bool.decide_eq_true] at hE
  rw [hE, PMF.toOuterMeasure_uniformOfFintype, ZMod.card, ← div_eq_mul_inv]
  gcongr
  simpa only [Set.mem_ofPred_eq] using hf

private theorem detLMGame_apply_le {p n T : ℕ} [NeZero p] (hp : p.Prime) {γ κ₁ κ₂ : Type}
    [Fintype κ₁] [Fintype κ₂]
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    {D : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      OracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))}
    (hD : ∀ inp, (D inp).IsQueryBounded T)
    (E : ℕ)
    (hW : ∀ (o : γ) (P₁ : κ₁ → (ZMod p)[X]) (P₂ : κ₂ → (ZMod p)[X]),
      (∀ i, (P₁ i).natDegree ≤ n) →
      (∀ j, (P₂ j).natDegree ≤ 2 * n ∧ (P₂ j).coeff (n + 1) = 0) →
      (Finset.univ.filter fun α : ZMod p ↦
        W α o (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α) = true).card ≤ E) :
    detLMGame W D true ≤
      (((3 * T + 3 * n + 3 + Fintype.card κ₁ + Fintype.card κ₂).choose 2 * (3 * n) + E : ℕ) :
        ℝ≥0∞) / p := by
  classical
  rw [detLMGame_eq]
  set symRun := (OracleComp.interpret triSymOracle (primLMGame D)).run ([], [], [])
  have hlen : ∀ y ∈ symRun.support,
      triTabSize y.2 ≤ 3 * T + 3 * n + 3 + Fintype.card κ₁ + Fintype.card κ₂ := fun y hy ↦ by
    simpa only [triTabSize_nil, zero_add] using
      (isQueryBounded_primLMGame hD).measure_le triSymOracle triTabSize
      (fun q s res s' h ↦ triTabSize_le_of_mem_support_triSymOracle q s res s' h)
      (s := ([], [], [])) hy
  calc _ ≤ ((PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          symRun.bind fun y ↦
            PMF.pure (W α y.1.1 (fun i ↦ (y.1.2.1 i).eval α) (fun j ↦ (y.1.2.2 j).eval α))) true +
        ((PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          symRun.bind fun y ↦ PMF.pure (decide (TriHasImageCollision α y.2))) true :=
        PMF.bind_apply_le_add_on_support _ true fun α _ ↦ realLM_le α W D
    _ ≤ (E : ℝ≥0∞) / p +
        (((3 * T + 3 * n + 3 + Fintype.card κ₁ + Fintype.card κ₂).choose 2 * (3 * n) : ℕ) :
          ℝ≥0∞) / p := by
        rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (ZMod p))]
        refine add_le_add (PMF.bind_apply_le_on_support _ fun y hy ↦ ?_)
          (PMF.bind_apply_le_on_support _ fun y hy ↦ ?_)
        · obtain ⟨_, hP₁, hP₂⟩ := primLMGame_sym_support D hy
          exact uniform_bind_apply_true_le_nat (hW y.1.1 y.1.2.1 y.1.2.2 hP₁ hP₂)
        · rw [PMF.bind_pure_decide_apply_true _ (fun α : ZMod p ↦ TriHasImageCollision α y.2)]
          obtain ⟨hinv, _, _⟩ := primLMGame_sym_support D hy
          have h1 : ∀ e ∈ y.2.1, e.1.natDegree ≤ 3 * n := fun e he ↦ (hinv.1 e he).trans (by omega)
          have h2 : ∀ e ∈ y.2.2.1, e.1.natDegree ≤ 3 * n :=
            fun e he ↦ (hinv.2.1 e he).1.trans (by omega)
          have hT : ∀ e ∈ y.2.2.2, e.1.natDegree ≤ 3 * n := hinv.2.2
          refine (toOuterMeasure_triCollides_le hp y.2 h1 h2 hT).trans ?_
          gcongr
          exact hlen y hy
    _ = _ := by
        rw [add_comm, ← ENNReal.add_div, ← Nat.cast_add]

/-! ### Step 5: Coin Fixing and Master Bound -/

/-- `Fintype` instance for `LMGGMInput` derived from its finite product representation. -/
instance instFintypeLMGGMInput {n : ℕ} {S₁ S₂ S_T : Type}
    [Fintype S₁] [Fintype S₂] [Fintype S_T] : Fintype (LMGGMInput n S₁ S₂ S_T) :=
  Fintype.ofEquiv
    (S₁ × (Fin n → S₁) × S₂ × ({k : Fin (2 * n) // k.val + 1 ≠ n + 1} → S₂) × S_T)
    { toFun := fun y ↦ ⟨y.1, y.2.1, y.2.2.1, fun k hk ↦ y.2.2.2.1 ⟨k, hk⟩, y.2.2.2.2⟩
      invFun := fun x ↦ (x.g₁, x.g1Pow, x.g₂, fun k ↦ x.g2Pow k.1 k.2, x.gT)
      left_inv := fun y ↦ by rcases y with ⟨_, _, _, _, _⟩; rfl
      right_inv := fun x ↦ by cases x; rfl }

@[instance_reducible] private def fintypeBGSpec {p : ℕ} [NeZero p]
    (q : BilinearGroupQuery p (ZMod p) (ZMod p) (ZMod p)) :
    Fintype (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p) q) :=
  match q with
  | .label₁ _ => inferInstanceAs (Fintype (ZMod p))
  | .op₁ _ _ _ _ => inferInstanceAs (Fintype (Option (ZMod p)))
  | .label₂ _ => inferInstanceAs (Fintype (ZMod p))
  | .op₂ _ _ _ _ => inferInstanceAs (Fintype (Option (ZMod p)))
  | .labelT _ => inferInstanceAs (Fintype (ZMod p))
  | .opT _ _ _ _ => inferInstanceAs (Fintype (Option (ZMod p)))
  | .pair _ _ => inferInstanceAs (Fintype (Option (ZMod p)))

private theorem permLMGame_eq_bind_detLMGame {p n : ℕ} [NeZero p] {γ κ₁ κ₂ : Type}
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    (B : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) →
      ProbOracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p))
        (γ × (κ₁ → ZMod p) × (κ₂ → ZMod p))) :
    let _ := fintypeBGSpec (p := p)
    permLMGame W B =
      (Probability.PMF.pi fun inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) ↦
        ProbOracleComp.coinLaw (B inp)).bind fun Ω ↦
          detLMGame W fun inp ↦ ProbOracleComp.fixCoins (B inp) (Ω inp) := by
  let _ := fintypeBGSpec (p := p)
  have key (σ₁ σ₂ σT : Equiv.Perm (ZMod p)) (inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p)) :
      runBilinearLabeled (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p) (σT : ZMod p → ZMod p)
          (B inp) =
        (Probability.PMF.pi fun x : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) ↦
          ProbOracleComp.coinLaw (B x)).bind fun Ω ↦
            OracleComp.interpret
              (fun query ↦ PMF.pure (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p)
                (σT : ZMod p → ZMod p) query))
              (ProbOracleComp.fixCoins (B inp) (Ω inp)) := by
    rw [runBilinearLabeled_eq_interpret]
    rw [← ProbOracleComp.bind_interpret_fixCoins (B inp)
        (bgAnswer (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p) (σT : ZMod p → ZMod p)),
      ← Probability.PMF.pi_map_eval
        (fun x : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) ↦ ProbOracleComp.coinLaw (B x)) inp,
      PMF.bind_map]
    rfl
  unfold permLMGame detLMGame
  simp_rw [key, PMF.map_bind]
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p))
    (Probability.PMF.pi fun inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) ↦
      ProbOracleComp.coinLaw (B inp))]
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (ZMod p)))
    (Probability.PMF.pi fun inp : LMGGMInput n (ZMod p) (ZMod p) (ZMod p) ↦
      ProbOracleComp.coinLaw (B inp))]

/-- **Master bound for Type-III generic bilinear group games with Lai–Malavolta setup.**

For prime `p`, suppose that for every classical output `o : γ`, every tuple of $\mathbb{G}_1$
polynomials `P₁ : κ₁ → (ZMod p)[X]` of degree at most `n`, and every tuple of $\mathbb{G}_2$
polynomials `P₂ : κ₂ → (ZMod p)[X]` of degree at most `2 * n` with vanishing `X^(n + 1)`
coefficient, the winning predicate `W α o (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α)`
holds for at most `E` choices of `α : ZMod p`. Then every adversary making at most `T` bilinear
group oracle queries wins `lmBilinearGame W A` with probability at most
`(((3 * T + 3 * n + 3 + |κ₁| + |κ₂|).choose 2) * (3 * n) + E) / p`. -/
theorem succProbability_lmBilinearGame_le
    {p n : ℕ} {S₁ S₂ S_T γ κ₁ κ₂ : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (hp : p.Prime) {T : ℕ}
    (W : ZMod p → γ → (κ₁ → ZMod p) → (κ₂ → ZMod p) → Bool)
    {A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (γ × (κ₁ → S₁) × (κ₂ → S₂))}
    (hA : ∀ inp, (A inp).IsQueryBounded T)
    (E : ℕ)
    (hW : ∀ (o : γ) (P₁ : κ₁ → (ZMod p)[X]) (P₂ : κ₂ → (ZMod p)[X]),
      (∀ i, (P₁ i).natDegree ≤ n) →
      (∀ j, (P₂ j).natDegree ≤ 2 * n ∧ (P₂ j).coeff (n + 1) = 0) →
      (Finset.univ.filter fun α : ZMod p ↦
        W α o (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α) = true).card ≤ E) :
    (lmBilinearGame hS₁ hS₂ hST W A).succProbability ≤
      (((3 * T + 3 * n + 3 + Fintype.card κ₁ + Fintype.card κ₂).choose 2 * (3 * n) + E : ℕ) :
        ℝ≥0) / p := by
  have hq0 : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hle : lmBilinearGame hS₁ hS₂ hST W A true ≤
      ((((((3 * T + 3 * n + 3 + Fintype.card κ₁ + Fintype.card κ₂).choose 2 * (3 * n) + E : ℕ) :
        ℝ≥0) / p : ℝ≥0)) : ℝ≥0∞) := by
    refine (lmBilinearGame_le_bind_permLMGame hS₁ hS₂ hST W A).trans
      (PMF.bind_apply_le_on_support _ fun j₁ _ ↦
        PMF.bind_apply_le_on_support _ fun j₂ _ ↦
          PMF.bind_apply_le_on_support _ fun jT _ ↦ ?_)
    rw [permLMGame_eq_bind_detLMGame]
    refine PMF.bind_apply_le_on_support _ fun Ω _ ↦ ?_
    refine (detLMGame_apply_le hp W
      (fun inp ↦ ProbOracleComp.isQueryBounded_fixCoins
        (isQueryBounded_relabelLMOut j₁ j₂ jT hA inp) _) E hW).trans_eq ?_
    rw [ENNReal.coe_div hq0, ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

end Papers.arxiv_2302_01733
