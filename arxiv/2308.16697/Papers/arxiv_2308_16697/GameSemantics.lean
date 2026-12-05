module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.GameSignatures

/-!
# Evaluation Game Determinacy, Correctness, and Fallible-World Semantics

Formalization of positional strategy construction, positional determinacy (Theorem 7), and
game-Kripke equivalence (Theorem 8) from Section 3 of Leonardo Pacheco's "Game semantics for the
constructive $\mu$-calculus" (`arXiv:2308.16697v1`).

## Main declarations

- `evalGame_determined`, `EvalGame.determined`: positional determinacy for every evaluation game
  of a well-named $\mu$-formula over an arbitrary $\mathsf{CK}$-model (Theorem 7).
- `p1HasWinningStrategy_iff_mem_gameTruthSet`, `p2HasWinningStrategy_iff_notMem_gameTruthSet`:
  exact characterization of winning positions across all $\mathsf{CK}$-models via `gameTruthSet`.
- `evalGame_correct_of_fallible_eq_empty`, `evalGame_correct_mdp_of_fallible_eq_empty`,
  `evalGame_correct_is5`: exact equivalence with both `Formula.truthSet` and `Formula.truthSetMdP`
  whenever $W^\bot = \emptyset$, and in particular on all $\mathsf{IS5}$-models (Theorem 8).
- `exampleFallibleCKModel_game_vs_truthSet_and_truthSetMdP`: explicit fallible-world witness
  separating game winning positions from both `Formula.truthSet` and `Formula.truthSetMdP`.

## Source correspondence

- `mu-game-semantics.tex`:
  - Positional determinacy (Theorem 7, L542–555): `evalGame_determined`, `EvalGame.determined`.
  - Game-Kripke equivalence (Theorem 8 / `\label{thm::corectness-game-semantics}`, L584–754):
    `p1HasWinningStrategy_iff_mem_gameTruthSet`, `p2HasWinningStrategy_iff_notMem_gameTruthSet`,
    `evalGame_correct_of_fallible_eq_empty`, `evalGame_correct_mdp_of_fallible_eq_empty`,
    `evalGame_correct_is5`.

## Formalization Notes

- On fallible worlds ($W^\bot \neq \emptyset$), Table 1 makes every position at $v \in W^\bot$
  terminal and owned by `refuter`, so `P1HasWinningStrategy` holds for $\neg \bot$ at
  non-fallible $w_0 \le w_1 \in W^\bot$ only if `refuter` cannot reach $w_1$, whereas
  `Formula.truthSetMdP` skips $w_1 \in W^\bot$ in the $\neg$ clause;
  `exampleFallibleCKModel_game_vs_truthSet_and_truthSetMdP` separates `P1HasWinningStrategy` from
  both `Formula.truthSet` and `Formula.truthSetMdP`, while
  `evalGame_correct_of_fallible_eq_empty` and `evalGame_correct_mdp_of_fallible_eq_empty` hold
  whenever $W^\bot = \emptyset$ (in particular on all `IS5Model`s).
- The signature proof of `\label{thm::corectness-game-semantics}` (L607–715, L727–754) assigns
  ordinal approximants to fixed points owned by the winning player instead of the opponent; the
  proof here assigns ordinal approximants to the opponent's fixed points (`target.dual`) so that
  infinite regenerations contradict well-foundedness.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Fixed-Point Step Preservation, Winning Strategy Construction, and Correctness -/

section WinningStrategyConstruction

variable {P : Type u} {V : Type v}

private lemma exists_lt_of_mem_lfpApprox {W : Type w} {F : Set W → Set W}
    {α : Ordinal.{w}} {w : W} (hw : w ∈ lfpApprox F α) :
    ∃ β < α, w ∈ F (lfpApprox F β) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [lfpApprox_zero] at hw; exact hw.elim
  | add_one α _ => rw [lfpApprox_add_one] at hw; exact ⟨α, Order.lt_succ α, hw⟩
  | limit lam hlam ih =>
      obtain ⟨γ, hγ, hwγ⟩ := (mem_lfpApprox_of_isSuccLimit F hlam).1 hw
      obtain ⟨β, hβγ, hwβ⟩ := ih γ hγ hwγ
      exact ⟨β, lt_trans hβγ hγ, hwβ⟩

private lemma exists_lt_of_notMem_gfpApprox {W : Type w} {F : Set W → Set W}
    {α : Ordinal.{w}} {w : W} (hw : w ∉ gfpApprox F α) :
    ∃ β < α, w ∉ F (gfpApprox F β) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [gfpApprox_zero] at hw; exact absurd (Set.mem_univ w) hw
  | add_one α _ => rw [gfpApprox_add_one] at hw; exact ⟨α, Order.lt_succ α, hw⟩
  | limit lam hlam ih =>
      obtain ⟨γ, hγ, hwγ⟩ := (notMem_gfpApprox_of_isSuccLimit F hlam).1 hw
      obtain ⟨β, hβγ, hwβ⟩ := ih γ hγ hwγ
      exact ⟨β, lt_trans hβγ hγ, hwβ⟩

private lemma reachable_mem_subformulas [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    {env : V → Set M.W} {φ : Formula P V} {w : M.W} {pos : Position P V M.W}
    (hreach : Relation.ReflTransGen (EvalStep M env φ) (.main w φ .verifier) pos) :
    pos.formula ∈ φ.subformulas := by
  induction hreach with
  | refl => cases φ <;> simp
  | @tail pos₁ pos₂ _ hstep ih =>
      rw [evalStep_iff] at hstep
      rcases hstep with ⟨_, h⟩
      cases pos₁ with
      | main v ψ r =>
          cases ψ with
          | prop _ | bot | top => exact h.elim
          | var x =>
              cases hfop : findFixOp? x φ with
              | none => simp [hfop] at h
              | some pr =>
                  simp only [hfop] at h; subst h
                  exact fixOp_mem_subformulas_of_findFixOp? hfop
          | neg α =>
              rcases h with ⟨u, _, rfl⟩
              exact Formula.mem_subformulas_trans (by simp) ih
          | and α β | or α β =>
              rcases h with rfl | rfl <;> exact Formula.mem_subformulas_trans (by simp) ih
          | imp α β =>
              rcases h with ⟨u, _, rfl⟩; exact ih
          | box α | dia α =>
              rcases h with ⟨u, _, rfl⟩; exact ih
          | mu x α | nu x α =>
              subst h; exact Formula.mem_subformulas_trans (by simp) ih
      | diaAux v ψ r | boxAux v ψ r =>
          rcases h with ⟨u, _, rfl⟩
          exact Formula.mem_subformulas_trans (by simp) ih
      | impAux v ψ θ r =>
          rcases h with rfl | rfl <;> exact Formula.mem_subformulas_trans (by simp) ih

private lemma fixOp_index_of_mem [DecidableEq P] [DecidableEq V] {φ : Formula P V}
    {op : FixOp} {x : V} {body : Formula P V}
    (hmem : Formula.fixOp op x body ∈ φ.subformulas) :
    ∃ k : Fin (fixOpsList φ).length, (fixOpsList φ)[k.1] = (op, x, body) := by
  have hm := (mem_fixOpsList_iff_mem_subformulas φ op x body).2 hmem
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hm
  exact ⟨⟨i, hi⟩, heq⟩

private lemma fixOp_index_of_reachable [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    {env : V → Set M.W} {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    {w v : M.W} {op : FixOp} {x : V} {body : Formula P V} {role : Role}
    (hreach : Relation.ReflTransGen (EvalStep M env φ) (.main w φ .verifier)
      (.main v (Formula.fixOp op x body) role)) :
    role = fixReachRole φ op x body ∧
      ∃ k : Fin (fixOpsList φ).length, (fixOpsList φ)[k.1] = (op, x, body) :=
  ⟨reachable_role_eq_fixReachRole hwf hu hreach,
    fixOp_index_of_mem (reachable_mem_subformulas hreach)⟩

private lemma envSig_fixOp_eval [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) (k : Fin (fixOpsList φ).length) :
    gameTruthSet M (envSig M env φ target r)
        (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2) =
      match (fixOpsList φ)[k.1].1 with
      | .mu => Order.lfp (fun A ↦ M.fallible ∪ gameTruthSet M
          (Function.update (envPrefix M env φ target r k.1) (fixOpsList φ)[k.1].2.1 A)
          (fixOpsList φ)[k.1].2.2)
      | .nu => Order.gfp (fun A ↦ M.fallible ∪ gameTruthSet M
          (Function.update (envPrefix M env φ target r k.1) (fixOpsList φ)[k.1].2.1 A)
          (fixOpsList φ)[k.1].2.2) := by
  rw [gameTruthSet_envSig_fixOp env hu target r k.isLt]
  cases h : (fixOpsList φ)[k.1].1
  · change gameTruthSet M (envPrefix M env φ target r k.1)
        (.mu (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2) = _
    rw [gameTruthSet_mu]
  · change gameTruthSet M (envPrefix M env φ target r k.1)
        (.nu (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2) = _
    rw [gameTruthSet_nu]

private lemma envSig_var_mem_iff [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) (k : Fin (fixOpsList φ).length)
    {v : M.W} (hf : v ∉ M.fallible) :
    v ∈ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1) ↔
      v ∈ envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1 := by
  rw [gameTruthSet_var, envSig_get_var env hu target r k.isLt, Set.mem_union, or_iff_right hf]

private lemma envSig_body_mem_iff [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) (k : Fin (fixOpsList φ).length)
    {v : M.W} (hf : v ∉ M.fallible) :
    v ∈ gameTruthSet M (envSig M env φ target r) (fixOpsList φ)[k.1].2.2 ↔
      v ∈ M.fallible ∪ gameTruthSet M (Function.update (envPrefix M env φ target r k.1)
        (fixOpsList φ)[k.1].2.1
        (envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1))
        (fixOpsList φ)[k.1].2.2 := by
  rw [gameTruthSet_envSig_body env hu target r k.isLt, Set.mem_union, or_iff_right hf,
    envPrefix_succ_lt M env φ target r k.isLt, Function.update_self]

private lemma envSig_fixOp_step_aux [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (r : Sig.{w} (fixOpsList φ).length)
    (k : Fin (fixOpsList φ).length) (v : M.W) (hf : v ∉ M.fallible) :
    let op := (fixOpsList φ)[k.1].1
    let x := (fixOpsList φ)[k.1].2.1
    let body := (fixOpsList φ)[k.1].2.2
    let role := fixReachRole φ op x body
    posOk M (envSig M env φ target r) target (.main v (Formula.fixOp op x body) role) →
    (fixOwner φ op x body = target →
      posOk M (envSig M env φ target r) target (.main v body role)) ∧
    (fixOwner φ op x body = target.dual →
      ∃ r' : Sig.{w} (fixOpsList φ).length,
        (∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r' j = r j) ∧
        posOk M (envSig M env φ target r') target (.main v body role)) := by
  classical
  intro op x body role hok
  let F : Set M.W → Set M.W :=
    fun A ↦ M.fallible ∪ gameTruthSet M (Function.update (envPrefix M env φ target r k.1) x A) body
  have hmono : Monotone F := envPrefix_op_monotone env hwf target r k.isLt
  have hfix := envSig_fixOp_eval env hu target r k
  have hbody := envSig_body_mem_iff env hu target r k hf
  simp only [posOk_main] at hok ⊢
  constructor
  · intro hown
    have hdual_ne : fixOwner φ (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
        (fixOpsList φ)[k.1].2.2 ≠ target.dual := by
      rw [show fixOwner φ (fixOpsList φ)[k.1].1 _ _ = target from hown]
      cases target <;> simp
    have hsucc : envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
        match (fixOpsList φ)[k.1].1 with
        | .mu => Order.lfp F
        | .nu => Order.gfp F := by
      rw [envPrefix_succ_lt M env φ target r k.isLt, Function.update_self, ite_eq_right hdual_ne]
      cases (fixOpsList φ)[k.1].1 <;> rfl
    rw [hbody]
    change (if wantsTrue target role = true then
      v ∈ F (envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1)
      else v ∉ F (envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1))
    rw [hsucc]
    change (if wantsTrue target role = true then
      v ∈ gameTruthSet M (envSig M env φ target r)
        (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2)
      else v ∉ gameTruthSet M (envSig M env φ target r)
        (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
          (fixOpsList φ)[k.1].2.2)) at hok
    rw [hfix] at hok
    have hlfp : F (Order.lfp F) = Order.lfp F := Order.apply_lfp hmono
    have hgfp : F (Order.gfp F) = Order.gfp F := Order.apply_gfp hmono
    cases hop : (fixOpsList φ)[k.1].1
    · rw [hop] at hok
      split_ifs at hok ⊢
      · change v ∈ Order.lfp F at hok; rwa [hlfp]
      · change v ∉ Order.lfp F at hok; rwa [hlfp]
    · rw [hop] at hok
      split_ifs at hok ⊢
      · change v ∈ Order.gfp F at hok; rwa [hgfp]
      · change v ∉ Order.gfp F at hok; rwa [hgfp]
  · intro hown
    rcases (fixOwner_eq_dual_iff φ target op x body).1 hown with
      ⟨hwt, hop⟩ | ⟨hwt, hop⟩
    · have hop' : (fixOpsList φ)[k.1].1 = .mu := hop
      change wantsTrue target role = true at hwt
      have hmem_lfp : v ∈ Order.lfp F := by
        rw [ite_eq_left hwt] at hok
        change v ∈ gameTruthSet M (envSig M env φ target r)
          (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
            (fixOpsList φ)[k.1].2.2) at hok
        rw [hfix, hop'] at hok; exact hok
      rw [← lfpApprox_ord_eq_lfp hmono] at hmem_lfp
      obtain ⟨β, _, hβ⟩ := exists_lt_of_mem_lfpApprox hmem_lfp
      let r' : Sig.{w} (fixOpsList φ).length :=
        fun j ↦ if j.1 < k.1 then r j else if j = k then β else stabOrd M
      have hagree : ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r' j = r j :=
        fun j hj ↦ ite_eq_left hj
      have hpre_eq : envPrefix M env φ target r' k.1 = envPrefix M env φ target r k.1 :=
        envPrefix_agree_lt env φ target hagree
      have hF_eq : (fun A ↦ M.fallible ∪ gameTruthSet M
          (Function.update (envPrefix M env φ target r' k.1) x A) body) = F := by
        rw [hpre_eq]
      have hown' : fixOwner φ (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
          (fixOpsList φ)[k.1].2.2 = target.dual := hown
      have hval_eq : envPrefix M env φ target r' (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
          lfpApprox F β := by
        rw [envPrefix_succ_lt M env φ target r' k.isLt, Function.update_self, ite_eq_left hown',
          hF_eq, hop']
        simp [r']
      refine ⟨r', hagree, ?_⟩
      rw [ite_eq_left hwt, envSig_body_mem_iff env hu target r' k hf, hpre_eq]
      change v ∈ F (envPrefix M env φ target r' (k.1 + 1) (fixOpsList φ)[k.1].2.1)
      rw [hval_eq]; exact hβ
    · have hop' : (fixOpsList φ)[k.1].1 = .nu := hop
      change wantsTrue target role = false at hwt
      have hmem_gfp : v ∉ Order.gfp F := by
        rw [ite_eq_right (by simp [hwt])] at hok
        change v ∉ gameTruthSet M (envSig M env φ target r)
          (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
            (fixOpsList φ)[k.1].2.2) at hok
        rw [hfix, hop'] at hok; exact hok
      rw [← gfpApprox_ord_eq_gfp hmono] at hmem_gfp
      obtain ⟨β, _, hβ⟩ := exists_lt_of_notMem_gfpApprox hmem_gfp
      let r' : Sig.{w} (fixOpsList φ).length :=
        fun j ↦ if j.1 < k.1 then r j else if j = k then β else stabOrd M
      have hagree : ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r' j = r j :=
        fun j hj ↦ ite_eq_left hj
      have hpre_eq : envPrefix M env φ target r' k.1 = envPrefix M env φ target r k.1 :=
        envPrefix_agree_lt env φ target hagree
      have hF_eq : (fun A ↦ M.fallible ∪ gameTruthSet M
          (Function.update (envPrefix M env φ target r' k.1) x A) body) = F := by
        rw [hpre_eq]
      have hown' : fixOwner φ (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
          (fixOpsList φ)[k.1].2.2 = target.dual := hown
      have hval_eq : envPrefix M env φ target r' (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
          gfpApprox F β := by
        rw [envPrefix_succ_lt M env φ target r' k.isLt, Function.update_self, ite_eq_left hown',
          hF_eq, hop']
        simp [r']
      refine ⟨r', hagree, ?_⟩
      rw [ite_eq_right (by simp [hwt]), envSig_body_mem_iff env hu target r' k hf, hpre_eq]
      change v ∉ F (envPrefix M env φ target r' (k.1 + 1) (fixOpsList φ)[k.1].2.1)
      rw [hval_eq]; exact hβ

private lemma envSig_var_step_aux [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (r : Sig.{w} (fixOpsList φ).length)
    (k : Fin (fixOpsList φ).length) (v : M.W) (hf : v ∉ M.fallible) :
    let op := (fixOpsList φ)[k.1].1
    let x := (fixOpsList φ)[k.1].2.1
    let body := (fixOpsList φ)[k.1].2.2
    let role := fixReachRole φ op x body
    posOk M (envSig M env φ target r) target (.main v (.var x) role) →
    (fixOwner φ op x body = target →
      posOk M (envSig M env φ target r) target (.main v (Formula.fixOp op x body) role)) ∧
    (fixOwner φ op x body = target.dual →
      (∃ r' : Sig.{w} (fixOpsList φ).length,
        (∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r' j = r j) ∧
        posOk M (envSig M env φ target r') target (.main v (Formula.fixOp op x body) role)) ∧
      (∃ r'' : Sig.{w} (fixOpsList φ).length,
        sigPrefixLt k.1 r'' r ∧
        posOk M (envSig M env φ target r'') target (.main v body role))) := by
  classical
  intro op x body role hok
  let F : Set M.W → Set M.W :=
    fun A ↦ M.fallible ∪ gameTruthSet M (Function.update (envPrefix M env φ target r k.1) x A) body
  have hmono : Monotone F := envPrefix_op_monotone env hwf target r k.isLt
  have hfix := envSig_fixOp_eval env hu target r k
  have hvar := envSig_var_mem_iff env hu target r k hf
  simp only [posOk_main] at hok ⊢
  constructor
  · intro hown
    have hdual_ne : fixOwner φ (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
        (fixOpsList φ)[k.1].2.2 ≠ target.dual := by
      rw [show fixOwner φ (fixOpsList φ)[k.1].1 _ _ = target from hown]
      cases target <;> simp
    have hsucc : envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
        match (fixOpsList φ)[k.1].1 with
        | .mu => Order.lfp F
        | .nu => Order.gfp F := by
      rw [envPrefix_succ_lt M env φ target r k.isLt, Function.update_self, ite_eq_right hdual_ne]
      cases (fixOpsList φ)[k.1].1 <;> rfl
    change (if wantsTrue target role = true then
      v ∈ gameTruthSet M (envSig M env φ target r)
        (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2)
      else v ∉ gameTruthSet M (envSig M env φ target r)
        (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2))
    change (if wantsTrue target role = true then
      v ∈ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1)
      else v ∉ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1)) at hok
    rw [hvar, hsucc] at hok
    rw [hfix]
    cases hop : (fixOpsList φ)[k.1].1
    · rw [hop] at hok
      split_ifs at hok ⊢ <;> exact hok
    · rw [hop] at hok
      split_ifs at hok ⊢ <;> exact hok
  · intro hown
    have hown' : fixOwner φ (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
        (fixOpsList φ)[k.1].2.2 = target.dual := hown
    have hsucc : envPrefix M env φ target r (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
        match (fixOpsList φ)[k.1].1 with
        | .mu => lfpApprox F (r k)
        | .nu => gfpApprox F (r k) := by
      rw [envPrefix_succ_lt M env φ target r k.isLt, Function.update_self, ite_eq_left hown']
      cases (fixOpsList φ)[k.1].1 <;> rfl
    rcases (fixOwner_eq_dual_iff φ target op x body).1 hown with
      ⟨hwt, hop⟩ | ⟨hwt, hop⟩
    · have hop' : (fixOpsList φ)[k.1].1 = .mu := hop
      change wantsTrue target role = true at hwt
      have hmem_approx : v ∈ lfpApprox F (r k) := by
        change (if wantsTrue target role = true then
          v ∈ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1)
          else v ∉ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1)) at hok
        rw [ite_eq_left hwt, hvar, hsucc, hop'] at hok; exact hok
      let r' : Sig.{w} (fixOpsList φ).length :=
        fun j ↦ if j.1 < k.1 then r j else stabOrd M
      have hagree' : ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r' j = r j :=
        fun j hj ↦ ite_eq_left hj
      have hpre_eq' : envPrefix M env φ target r' k.1 = envPrefix M env φ target r k.1 :=
        envPrefix_agree_lt env φ target hagree'
      have hfix' := envSig_fixOp_eval env hu target r' k
      obtain ⟨β, hβlt, hβ⟩ := exists_lt_of_mem_lfpApprox hmem_approx
      let r'' : Sig.{w} (fixOpsList φ).length :=
        fun j ↦ if j.1 < k.1 then r j else if j = k then β else stabOrd M
      have hagree'' : ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r'' j = r j :=
        fun j hj ↦ ite_eq_left hj
      have hpre_eq'' : envPrefix M env φ target r'' k.1 = envPrefix M env φ target r k.1 :=
        envPrefix_agree_lt env φ target hagree''
      have hF_eq'' : (fun A ↦ M.fallible ∪ gameTruthSet M
          (Function.update (envPrefix M env φ target r'' k.1) x A) body) = F := by
        rw [hpre_eq'']
      have hval_eq'' : envPrefix M env φ target r'' (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
          lfpApprox F β := by
        rw [envPrefix_succ_lt M env φ target r'' k.isLt, Function.update_self, ite_eq_left hown',
          hF_eq'', hop']
        simp [r'']
      have hplt : sigPrefixLt k.1 r'' r := by
        rw [sigPrefixLt_iff]
        refine ⟨k, le_rfl, fun j hj ↦ ite_eq_left hj, ?_⟩
        dsimp only [r'']; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact hβlt
      refine ⟨⟨r', hagree', ?_⟩, ⟨r'', hplt, ?_⟩⟩
      · rw [ite_eq_left hwt]
        change v ∈ gameTruthSet M (envSig M env φ target r')
          (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2)
        rw [hfix', hpre_eq', hop']
        exact lfpApprox_le_lfp hmono (r k) hmem_approx
      · rw [ite_eq_left hwt, envSig_body_mem_iff env hu target r'' k hf, hpre_eq'']
        change v ∈ F (envPrefix M env φ target r'' (k.1 + 1) (fixOpsList φ)[k.1].2.1)
        rw [hval_eq'']; exact hβ
    · have hop' : (fixOpsList φ)[k.1].1 = .nu := hop
      change wantsTrue target role = false at hwt
      have hnmem_approx : v ∉ gfpApprox F (r k) := by
        change (if wantsTrue target role = true then
          v ∈ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1)
          else v ∉ gameTruthSet M (envSig M env φ target r) (.var (fixOpsList φ)[k.1].2.1)) at hok
        rw [ite_eq_right (by simp [hwt]), hvar, hsucc, hop'] at hok; exact hok
      let r' : Sig.{w} (fixOpsList φ).length :=
        fun j ↦ if j.1 < k.1 then r j else stabOrd M
      have hagree' : ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r' j = r j :=
        fun j hj ↦ ite_eq_left hj
      have hpre_eq' : envPrefix M env φ target r' k.1 = envPrefix M env φ target r k.1 :=
        envPrefix_agree_lt env φ target hagree'
      have hfix' := envSig_fixOp_eval env hu target r' k
      obtain ⟨β, hβlt, hβ⟩ := exists_lt_of_notMem_gfpApprox hnmem_approx
      let r'' : Sig.{w} (fixOpsList φ).length :=
        fun j ↦ if j.1 < k.1 then r j else if j = k then β else stabOrd M
      have hagree'' : ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 → r'' j = r j :=
        fun j hj ↦ ite_eq_left hj
      have hpre_eq'' : envPrefix M env φ target r'' k.1 = envPrefix M env φ target r k.1 :=
        envPrefix_agree_lt env φ target hagree''
      have hF_eq'' : (fun A ↦ M.fallible ∪ gameTruthSet M
          (Function.update (envPrefix M env φ target r'' k.1) x A) body) = F := by
        rw [hpre_eq'']
      have hval_eq'' : envPrefix M env φ target r'' (k.1 + 1) (fixOpsList φ)[k.1].2.1 =
          gfpApprox F β := by
        rw [envPrefix_succ_lt M env φ target r'' k.isLt, Function.update_self, ite_eq_left hown',
          hF_eq'', hop']
        simp [r'']
      have hplt : sigPrefixLt k.1 r'' r := by
        rw [sigPrefixLt_iff]
        refine ⟨k, le_rfl, fun j hj ↦ ite_eq_left hj, ?_⟩
        dsimp only [r'']; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact hβlt
      refine ⟨⟨r', hagree', ?_⟩, ⟨r'', hplt, ?_⟩⟩
      · rw [ite_eq_right (by simp [hwt])]
        change v ∉ gameTruthSet M (envSig M env φ target r')
          (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2)
        rw [hfix', hpre_eq', hop']
        exact fun hmem ↦ hnmem_approx (gfp_le_gfpApprox hmono (r k) hmem)
      · rw [ite_eq_right (by simp [hwt]), envSig_body_mem_iff env hu target r'' k hf, hpre_eq'']
        change v ∉ F (envPrefix M env φ target r'' (k.1 + 1) (fixOpsList φ)[k.1].2.1)
        rw [hval_eq'']; exact hβ

private def posReachGood [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player) (w₀ : M.W)
    (pos : Position P V M.W) : Prop :=
  Relation.ReflTransGen (EvalStep M env φ) (.main w₀ φ .verifier) pos ∧
    ∃ r : Sig.{w} (fixOpsList φ).length, posOk M (envSig M env φ target r) target pos

private lemma fixOp_step_next_ok [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (w₀ v : M.W) (op : FixOp) (x : V) (body : Formula P V) (role : Role)
    (hf : v ∉ M.fallible)
    (hg : posReachGood env φ target w₀ (.main v (Formula.fixOp op x body) role)) :
    ∃ r' : Sig.{w} (fixOpsList φ).length,
      posOk M (envSig M env φ target r') target (.main v body role) ∧
      (fixOwner φ op x body = target →
        r' = sigOf M env φ target (.main v (Formula.fixOp op x body) role)) ∧
      (∀ k : Fin (fixOpsList φ).length, (fixOpsList φ)[k.1] = (op, x, body) →
        ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 →
          r' j = sigOf M env φ target (.main v (Formula.fixOp op x body) role) j) := by
  classical
  have ⟨hrole, k, hk⟩ := fixOp_index_of_reachable hwf hu hg.1
  subst hrole
  let pos₀ : Position P V M.W := .main v (Formula.fixOp op x body) (fixReachRole φ op x body)
  have hok := posOk_sigOf env φ target hg.2
  have hok' : posOk M (envSig M env φ target (sigOf M env φ target pos₀)) target
      (.main v (Formula.fixOp (fixOpsList φ)[k.1].1 (fixOpsList φ)[k.1].2.1
        (fixOpsList φ)[k.1].2.2) (fixReachRole φ (fixOpsList φ)[k.1].1
        (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2)) := by
    simpa [pos₀, hk] using hok
  have haux := envSig_fixOp_step_aux env hwf hu target (sigOf M env φ target pos₀) k v hf hok'
  by_cases heq : fixOwner φ op x body = target
  · have h1 := haux.1 (by simpa [hk] using heq)
    refine ⟨sigOf M env φ target pos₀, by simpa [hk] using h1, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  · have hdual : fixOwner φ op x body = target.dual := by
      cases h : fixOwner φ op x body <;> cases target <;> simp_all
    obtain ⟨r', hagree, hr'⟩ := haux.2 (by simpa [hk] using hdual)
    refine ⟨r', by simpa [hk] using hr', fun ht ↦ absurd ht heq, fun k' hk' j hj ↦ ?_⟩
    have hkeq : k' = k := Fin.ext (by
      have hnd := fixOpsList_nodup hu
      rw [← hk'] at hk
      exact (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨k.1, k.isLt⟩) (a₂ := ⟨k'.1, k'.isLt⟩) hk |>.symm |> congrArg Fin.val)
    subst hkeq; exact hagree j hj

private lemma fixVar_step_next_ok [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (w₀ v : M.W) (op : FixOp) (x : V) (body : Formula P V) (role : Role)
    (hf : v ∉ M.fallible)
    (hstep : EvalStep M env φ (.main v (.var x) role) (.main v (Formula.fixOp op x body) role))
    (hg : posReachGood env φ target w₀ (.main v (.var x) role)) :
    ∃ r' : Sig.{w} (fixOpsList φ).length,
      posOk M (envSig M env φ target r') target (.main v (Formula.fixOp op x body) role) ∧
      (fixOwner φ op x body = target →
        r' = sigOf M env φ target (.main v (.var x) role)) ∧
      (∀ k : Fin (fixOpsList φ).length, (fixOpsList φ)[k.1] = (op, x, body) →
        ∀ j : Fin (fixOpsList φ).length, j.1 < k.1 →
          r' j = sigOf M env φ target (.main v (.var x) role) j) := by
  classical
  have ⟨hrole, k, hk⟩ := fixOp_index_of_reachable hwf hu (Relation.ReflTransGen.tail hg.1 hstep)
  subst hrole
  let pos₀ : Position P V M.W := .main v (.var x) (fixReachRole φ op x body)
  have hok := posOk_sigOf env φ target hg.2
  have hok' : posOk M (envSig M env φ target (sigOf M env φ target pos₀)) target
      (.main v (.var (fixOpsList φ)[k.1].2.1) (fixReachRole φ (fixOpsList φ)[k.1].1
        (fixOpsList φ)[k.1].2.1 (fixOpsList φ)[k.1].2.2)) := by
    simpa [pos₀, hk] using hok
  have haux := envSig_var_step_aux env hwf hu target (sigOf M env φ target pos₀) k v hf hok'
  by_cases heq : fixOwner φ op x body = target
  · have h1 := haux.1 (by simpa [hk] using heq)
    refine ⟨sigOf M env φ target pos₀, by simpa [hk] using h1, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  · have hdual : fixOwner φ op x body = target.dual := by
      cases h : fixOwner φ op x body <;> cases target <;> simp_all
    obtain ⟨r', hagree, hr'⟩ := (haux.2 (by simpa [hk] using hdual)).1
    refine ⟨r', by simpa [hk] using hr', fun ht ↦ absurd ht heq, fun k' hk' j hj ↦ ?_⟩
    have hkeq : k' = k := Fin.ext (by
      have hnd := fixOpsList_nodup hu
      rw [← hk'] at hk
      exact (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨k.1, k.isLt⟩) (a₂ := ⟨k'.1, k'.isLt⟩) hk |>.symm |> congrArg Fin.val)
    subst hkeq; exact hagree j hj

private lemma target_step_spec [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (w₀ : M.W) {pos : Position P V M.W}
    (hg : posReachGood env φ target w₀ pos) (hnt : ¬ IsTerminal M env φ pos)
    (hown : Position.owner M env φ pos = target) :
    ∃ pos', EvalStep M env φ pos pos' ∧ posReachGood env φ target w₀ pos' ∧
      ((∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False) →
        (∀ v x r, pos = .main v (.var x) r → False) →
        posOk M (envSig M env φ target (sigOf M env φ target pos)) target pos') := by
  classical
  have hok := posOk_sigOf env φ target hg.2
  have hf : pos.world ∉ M.fallible := fun h ↦ hnt (isTerminal_of_fallible h)
  by_cases hfx : ∃ v op x body r, pos = .main v (Formula.fixOp op x body) r
  · rcases hfx with ⟨v, op, x, body, role, rfl⟩
    have hstep : EvalStep M env φ (.main v (Formula.fixOp op x body) role)
        (.main v body role) := by
      rw [evalStep_iff]; exact ⟨hf, by cases op <;> rfl⟩
    obtain ⟨r', hr', _⟩ := fixOp_step_next_ok env hwf hu target w₀ v op x body role hf hg
    exact ⟨_, hstep, ⟨Relation.ReflTransGen.tail hg.1 hstep, ⟨r', hr'⟩⟩,
      fun hno _ ↦ absurd rfl (hno v op x body _)⟩
  · by_cases hvar : ∃ v x r, pos = .main v (.var x) r
    · rcases hvar with ⟨v, x, role, rfl⟩
      cases hfop : findFixOp? x φ with
      | none =>
          exfalso; apply hnt; intro pos' hs; rw [evalStep_iff] at hs; simp [hfop] at hs
      | some pr =>
          rcases pr with ⟨op, body⟩
          have hstep : EvalStep M env φ (.main v (.var x) role)
              (.main v (Formula.fixOp op x body) role) := by
            rw [evalStep_iff]; exact ⟨hf, by simp [hfop]⟩
          obtain ⟨r', hr', _⟩ :=
            fixVar_step_next_ok env hwf hu target w₀ v op x body role hf hstep hg
          exact ⟨_, hstep, ⟨Relation.ReflTransGen.tail hg.1 hstep, ⟨r', hr'⟩⟩,
            fun _ hno ↦ absurd rfl (hno v x _)⟩
    · have hnf : (∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False) ∧
          (∀ v x r, pos = .main v (.var x) r → False) :=
        ⟨fun v op x body r h ↦ hfx ⟨v, op, x, body, r, h⟩,
          fun v x r h ↦ hvar ⟨v, x, r, h⟩⟩
      obtain ⟨pos', hs, hok'⟩ := (nonFix_preserve_step env φ target
        (envSig M env φ target (sigOf M env φ target pos)) hnt hnf hok).1 hown
      exact ⟨pos', hs, ⟨Relation.ReflTransGen.tail hg.1 hs, ⟨_, hok'⟩⟩, fun _ _ ↦ hok'⟩

private lemma opp_step_preserve [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (w₀ : M.W) {pos pos' : Position P V M.W}
    (hg : posReachGood env φ target w₀ pos) (hs : EvalStep M env φ pos pos')
    (hown : Position.owner M env φ pos = target.dual) :
    posReachGood env φ target w₀ pos' ∧
      ((∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False) →
        (∀ v x r, pos = .main v (.var x) r → False) →
        posOk M (envSig M env φ target (sigOf M env φ target pos)) target pos') := by
  classical
  have hnt : ¬ IsTerminal M env φ pos := fun ht ↦ (isTerminal_iff M env φ pos).1 ht pos' hs
  have hok := posOk_sigOf env φ target hg.2
  have hf : pos.world ∉ M.fallible := fun h ↦ hnt (isTerminal_of_fallible h)
  by_cases hfx : ∃ v op x body r, pos = .main v (Formula.fixOp op x body) r
  · rcases hfx with ⟨v, op, x, body, role, rfl⟩
    have huniq : pos' = .main v body role := by
      rw [evalStep_iff] at hs; cases op <;> exact hs.2
    subst huniq
    obtain ⟨r', hr', _⟩ := fixOp_step_next_ok env hwf hu target w₀ v op x body role hf hg
    exact ⟨⟨Relation.ReflTransGen.tail hg.1 hs, ⟨r', hr'⟩⟩,
      fun hno _ ↦ absurd rfl (hno v op x body _)⟩
  · by_cases hvar : ∃ v x r, pos = .main v (.var x) r
    · rcases hvar with ⟨v, x, role, rfl⟩
      cases hfop : findFixOp? x φ with
      | none =>
          exfalso; apply hnt; intro p' hp'; rw [evalStep_iff] at hp'; simp [hfop] at hp'
      | some pr =>
          rcases pr with ⟨op, body⟩
          have huniq : pos' = .main v (Formula.fixOp op x body) role := by
            rw [evalStep_iff] at hs; simpa [hfop] using hs.2
          subst huniq
          obtain ⟨r', hr', _⟩ :=
            fixVar_step_next_ok env hwf hu target w₀ v op x body role hf hs hg
          exact ⟨⟨Relation.ReflTransGen.tail hg.1 hs, ⟨r', hr'⟩⟩,
            fun _ hno ↦ absurd rfl (hno v x _)⟩
    · have hnf : (∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False) ∧
          (∀ v x r, pos = .main v (.var x) r → False) :=
        ⟨fun v op x body r h ↦ hfx ⟨v, op, x, body, r, h⟩,
          fun v x r h ↦ hvar ⟨v, x, r, h⟩⟩
      have hok' := (nonFix_preserve_step env φ target
        (envSig M env φ target (sigOf M env φ target pos)) hnt hnf hok).2 hown pos' hs
      exact ⟨⟨Relation.ReflTransGen.tail hg.1 hs, ⟨_, hok'⟩⟩, fun _ _ ↦ hok'⟩

private noncomputable def targetStrategy [DecidableEq P] [DecidableEq V]
    {M : CKModel.{u, w} P} (env : V → Set M.W) {φ : Formula P V}
    (hwf : φ.IsWf) (hu : φ.UniqueBinders) (target : Player) (w₀ : M.W)
    (pos : Position P V M.W) : Position P V M.W := by
  classical
  exact if h : posReachGood env φ target w₀ pos ∧ ¬ IsTerminal M env φ pos ∧
      Position.owner M env φ pos = target
    then Classical.choose (target_step_spec env hwf hu target w₀ h.1 h.2.1 h.2.2)
    else if hnt : ¬ IsTerminal M env φ pos then
      Classical.choose (by rw [isTerminal_iff] at hnt; push Not at hnt; exact hnt)
    else pos

private lemma targetStrategy_step_spec [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (w₀ : M.W) {pos : Position P V M.W}
    (hg : posReachGood env φ target w₀ pos) (hnt : ¬ IsTerminal M env φ pos)
    (hown : Position.owner M env φ pos = target) :
    let pos' := targetStrategy env hwf hu target w₀ pos
    EvalStep M env φ pos pos' ∧ posReachGood env φ target w₀ pos' ∧
      ((∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False) →
        (∀ v x r, pos = .main v (.var x) r → False) →
        posOk M (envSig M env φ target (sigOf M env φ target pos)) target pos') := by
  classical
  have h : posReachGood env φ target w₀ pos ∧ ¬ IsTerminal M env φ pos ∧
      Position.owner M env φ pos = target := ⟨hg, hnt, hown⟩
  dsimp only [targetStrategy]
  rw [dite_eq_left h]
  exact Classical.choose_spec (target_step_spec env hwf hu target w₀ h.1 h.2.1 h.2.2)

private lemma sigPrefixLe_of_step [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    (target : Player) (w₀ : M.W) {pos pos' : Position P V M.W}
    (hg : posReachGood env φ target w₀ pos) (hs : EvalStep M env φ pos pos')
    (hfollow : Position.owner M env φ pos = target →
      pos' = targetStrategy env hwf hu target w₀ pos)
    {op₀ : FixOp} {x₀ : V} {body₀ : Formula P V}
    {k₀ : Fin (fixOpsList φ).length} (hk₀ : (fixOpsList φ)[k₀.1] = (op₀, x₀, body₀))
    (hsub : pos.formula ∈ (Formula.fixOp op₀ x₀ body₀).subformulas)
    (hsub' : pos'.formula ∈ (Formula.fixOp op₀ x₀ body₀).subformulas)
    (hne : pos.formula ≠ Formula.fixOp op₀ x₀ body₀)
    (hne' : pos'.formula ≠ Formula.fixOp op₀ x₀ body₀) :
    sigPrefixLe k₀.1 (sigOf M env φ target pos') (sigOf M env φ target pos) := by
  classical
  have hnt : ¬ IsTerminal M env φ pos := fun ht ↦ (isTerminal_iff M env φ pos).1 ht pos' hs
  have hf : pos.world ∉ M.fallible := fun h ↦ hnt (isTerminal_of_fallible h)
  by_cases hfx : ∃ v op x body r, pos = .main v (Formula.fixOp op x body) r
  · rcases hfx with ⟨v, op, x, body, role, rfl⟩
    have huniq : pos' = .main v body role := by
      rw [evalStep_iff] at hs; cases op <;> exact hs.2
    subst huniq
    have ⟨_, k, hk⟩ := fixOp_index_of_reachable hwf hu hg.1
    obtain ⟨r', hr', _, hagree⟩ :=
      fixOp_step_next_ok env hwf hu target w₀ v op x body role hf hg
    have hle : sigLe (sigOf M env φ target _) r' := sigOf_le_of_posOk env φ target hr'
    have hk_gt : k₀.1 < k.1 := by
      by_contra hle_k
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 hle_k) with heq_k | hlt_k
      · have hk' :=
          (congrArg (fun j : Fin (fixOpsList φ).length ↦ (fixOpsList φ)[j.1])
            (Fin.ext heq_k)).symm.trans hk
        rw [hk₀] at hk'
        rcases Prod.mk.inj hk' with ⟨rfl, hx⟩
        rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
        exact hne rfl
      · have hord := fixOpsList_order hu k.isLt k₀.isLt hlt_k
        rw [hk, hk₀] at hord
        exact hord hsub
    have hle' : sigPrefixLe k₀.1 r'
        (sigOf M env φ target (.main v (Formula.fixOp op x body) role)) := by
      rw [sigPrefixLe_iff]; right
      intro j hj; exact hagree k hk j (Nat.lt_of_le_of_lt hj hk_gt)
    exact sigPrefixLe_trans (sigLe_imp_prefixLe k₀.1 hle) hle'
  · by_cases hvar : ∃ v x r, pos = .main v (.var x) r
    · rcases hvar with ⟨v, x, role, rfl⟩
      cases hfop : findFixOp? x φ with
      | none =>
          exfalso; apply hnt; intro p' hp'; rw [evalStep_iff] at hp'; simp [hfop] at hp'
      | some pr =>
          rcases pr with ⟨op, body⟩
          have huniq : pos' = .main v (Formula.fixOp op x body) role := by
            rw [evalStep_iff] at hs; simpa [hfop] using hs.2
          subst huniq
          have ⟨_, k, hk⟩ := fixOp_index_of_reachable hwf hu (Relation.ReflTransGen.tail hg.1 hs)
          obtain ⟨r', hr', _, hagree⟩ :=
            fixVar_step_next_ok env hwf hu target w₀ v op x body role hf hs hg
          have hle : sigLe (sigOf M env φ target _) r' := sigOf_le_of_posOk env φ target hr'
          have hk_gt : k₀.1 < k.1 := by
            by_contra hle_k
            rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 hle_k) with heq_k | hlt_k
            · have hk' :=
                (congrArg (fun j : Fin (fixOpsList φ).length ↦ (fixOpsList φ)[j.1])
                  (Fin.ext heq_k)).symm.trans hk
              rw [hk₀] at hk'
              rcases Prod.mk.inj hk' with ⟨rfl, hx⟩
              rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
              exact hne' rfl
            · have hord := fixOpsList_order hu k.isLt k₀.isLt hlt_k
              rw [hk, hk₀] at hord
              exact hord hsub'
          have hle' : sigPrefixLe k₀.1 r' (sigOf M env φ target (.main v (.var x) role)) := by
            rw [sigPrefixLe_iff]; right
            intro j hj; exact hagree k hk j (Nat.lt_of_le_of_lt hj hk_gt)
          exact sigPrefixLe_trans (sigLe_imp_prefixLe k₀.1 hle) hle'
    · have hnf₁ : ∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False :=
        fun v op x body r h ↦ hfx ⟨v, op, x, body, r, h⟩
      have hnf₂ : ∀ v x r, pos = .main v (.var x) r → False :=
        fun v x r h ↦ hvar ⟨v, x, r, h⟩
      have hok_next : posOk M (envSig M env φ target (sigOf M env φ target pos)) target pos' := by
        by_cases heq : Position.owner M env φ pos = target
        · rw [hfollow heq]
          exact (targetStrategy_step_spec env hwf hu target w₀ hg hnt heq).2.2 hnf₁ hnf₂
        · have hdual : Position.owner M env φ pos = target.dual := by
            cases h : Position.owner M env φ pos <;> cases target <;> simp_all
          exact (opp_step_preserve env hwf hu target w₀ hg hs hdual).2 hnf₁ hnf₂
      exact sigLe_imp_prefixLe k₀.1 (sigOf_le_of_posOk env φ target hok_next)

private lemma sigPrefixLt_two_steps_of_regen [DecidableEq P] [DecidableEq V]
    {M : CKModel.{u, w} P} (env : V → Set M.W) {φ : Formula P V}
    (hwf : φ.IsWf) (hu : φ.UniqueBinders) (target : Player) (w₀ : M.W)
    {seq : ℕ → Position P V M.W} {s : ℕ}
    (hstep : ∀ n, EvalStep M env φ (seq n) (seq (n + 1)))
    (hg : posReachGood env φ target w₀ (seq s))
    {op₀ : FixOp} {x₀ : V} {body₀ : Formula P V}
    {k₀ : Fin (fixOpsList φ).length} (hk₀ : (fixOpsList φ)[k₀.1] = (op₀, x₀, body₀))
    (hown : fixOwner φ op₀ x₀ body₀ = target.dual)
    (hreg : RegeneratedAt M env φ seq s (Formula.fixOp op₀ x₀ body₀)) :
    sigPrefixLt k₀.1 (sigOf M env φ target (seq (s + 2))) (sigOf M env φ target (seq s)) := by
  classical
  rw [regeneratedAt_iff] at hreg
  rcases hreg with ⟨v, role, op, x, body, heqξ, hss, hss1, _⟩
  rcases Formula.fixOp_inj.mp heqξ with ⟨rfl, rfl, rfl⟩
  have hnt_s : ¬ IsTerminal M env φ (seq s) :=
    fun ht ↦ (isTerminal_iff M env φ _).1 ht (seq (s + 1)) (hstep s)
  have hf_s : v ∉ M.fallible := by
    have := fun h ↦ hnt_s (isTerminal_of_fallible h)
    rwa [hss] at this
  have hreach1 : Relation.ReflTransGen (EvalStep M env φ) (.main w₀ φ .verifier)
      (.main v (Formula.fixOp op₀ x₀ body₀) role) := by
    rw [← hss1]; exact Relation.ReflTransGen.tail hg.1 (hstep s)
  have hrole : role = fixReachRole φ op₀ x₀ body₀ :=
    reachable_role_eq_fixReachRole hwf hu hreach1
  subst hrole
  have hss2 : seq (s + 2) = .main v body₀ (fixReachRole φ op₀ x₀ body₀) := by
    have hs1 := hstep (s + 1)
    rw [hss1, evalStep_iff] at hs1
    cases op₀ <;> exact hs1.2
  have hok_s := posOk_sigOf env φ target hg.2
  have hok_s' : posOk M (envSig M env φ target (sigOf M env φ target (seq s))) target
      (.main v (.var (fixOpsList φ)[k₀.1].2.1) (fixReachRole φ (fixOpsList φ)[k₀.1].1
        (fixOpsList φ)[k₀.1].2.1 (fixOpsList φ)[k₀.1].2.2)) := by
    simpa [hss, hk₀] using hok_s
  obtain ⟨r'', hlt'', hok''⟩ :=
    ((envSig_var_step_aux env hwf hu target (sigOf M env φ target (seq s)) k₀ v hf_s hok_s').2
      (by simpa [hk₀] using hown)).2
  have hok_s2 : posOk M (envSig M env φ target r'') target (seq (s + 2)) := by
    simpa [hss2, hk₀] using hok''
  exact sigPrefixLe_trans_lt
    (sigLe_imp_prefixLe k₀.1 (sigOf_le_of_posOk env φ target hok_s2)) hlt''

private lemma exists_winningStrategy_of_posOk [DecidableEq P] [DecidableEq V]
    {M : CKModel.{u, w} P} (env : V → Set M.W) {φ : Formula P V}
    (hwf : φ.IsWf) (hu : φ.UniqueBinders) (target : Player) (w₀ : M.W)
    (hok : posOk M (fullEnv M env φ target) target (.main w₀ φ .verifier)) :
    ∃ σ : Position P V M.W → Position P V M.W, IsWinningStrategy M env φ w₀ target σ := by
  classical
  let σ := targetStrategy env hwf hu target w₀
  refine ⟨σ, ?_⟩
  rw [isWinningStrategy_iff, isStrategyValid_iff]
  refine ⟨fun pos hown hnt ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hg : posReachGood env φ target w₀ pos
    · exact (targetStrategy_step_spec env hwf hu target w₀ hg hnt hown).1
    · have hnot : ¬ (posReachGood env φ target w₀ pos ∧ ¬ IsTerminal M env φ pos ∧
          Position.owner M env φ pos = target) := fun h ↦ hg h.1
      dsimp only [σ, targetStrategy]
      rw [dite_eq_right hnot, dite_eq_left hnt]
      exact Classical.choose_spec (by rw [isTerminal_iff] at hnt; push Not at hnt; exact hnt)
  · cases r with
    | fin states hne hhead hstep hterm =>
        rw [playerWinsRun_fin]
        rw [followsStrategy_fin] at hr
        have hlast_good : posReachGood env φ target w₀ (states.getLast hne) := by
          have hmem : ∀ i (hi : i < states.length), posReachGood env φ target w₀ states[i] := by
            intro i
            induction i with
            | zero =>
                intro hi; rw [hhead]
                exact ⟨Relation.ReflTransGen.refl, ⟨stabSig M (fixOpsList φ).length,
                  by rw [← fullEnv_def]; exact hok⟩⟩
            | succ i ih =>
                intro hi
                have ig := ih (Nat.lt_of_succ_lt hi)
                have hnt_i : ¬ IsTerminal M env φ states[i] :=
                  fun ht ↦ (isTerminal_iff M env φ _).1 ht states[i + 1] (hstep i hi)
                by_cases heq : Position.owner M env φ states[i] = target
                · rw [hr i hi heq]
                  exact (targetStrategy_step_spec env hwf hu target w₀ ig hnt_i heq).2.1
                · have hdual : Position.owner M env φ states[i] = target.dual := by
                    cases h : Position.owner M env φ states[i] <;> cases target <;> simp_all
                  exact (opp_step_preserve env hwf hu target w₀ ig (hstep i hi) hdual).1
          rw [List.getLast_eq_getElem]
          exact hmem (states.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
        exact owner_eq_dual_of_posOk_terminal env φ target (sigOf M env φ target
          (states.getLast hne)) hterm (posOk_sigOf env φ target hlast_good.2)
    | inf seq hzero hstep =>
        rw [playerWinsRun_inf]
        rw [followsStrategy_inf] at hr
        have hg_all : ∀ n, posReachGood env φ target w₀ (seq n) := by
          intro n
          induction n with
          | zero =>
              rw [hzero]
              exact ⟨Relation.ReflTransGen.refl, ⟨stabSig M (fixOpsList φ).length,
                by rw [← fullEnv_def]; exact hok⟩⟩
          | succ n ih =>
              have hnt_n : ¬ IsTerminal M env φ (seq n) :=
                fun ht ↦ (isTerminal_iff M env φ _).1 ht (seq (n + 1)) (hstep n)
              by_cases heq : Position.owner M env φ (seq n) = target
              · rw [hr n heq]
                exact (targetStrategy_step_spec env hwf hu target w₀ ih hnt_n heq).2.1
              · have hdual : Position.owner M env φ (seq n) = target.dual := by
                  cases h : Position.owner M env φ (seq n) <;> cases target <;> simp_all
                exact (opp_step_preserve env hwf hu target w₀ ih (hstep n) hdual).1
        obtain ⟨ξ₀, houter, _⟩ := existsUnique_outermost_infOftenRegen hu hzero hstep
        rcases houter.2.1 with ⟨op₀, x₀, body₀, rfl, hmem₀⟩
        refine ⟨_, houter, op₀, x₀, body₀, rfl, ?_⟩
        by_contra hnot_own
        have hdual₀ : fixOwner φ op₀ x₀ body₀ = target.dual := by
          cases h : fixOwner φ op₀ x₀ body₀ <;> cases target <;> simp_all
        obtain ⟨k₀, hk₀⟩ := fixOp_index_of_mem hmem₀
        obtain ⟨N₀, hN₀⟩ := outermost_infOftenRegen_tail hu hstep houter
        have hwf_desc : ∀ r₀ : Sig.{w} (fixOpsList φ).length, ∀ n ≥ N₀ + 1,
            (seq n).formula ≠ Formula.fixOp op₀ x₀ body₀ →
            sigOf M env φ target (seq n) = r₀ → False := by
          intro r₀
          induction r₀ using (WellFounded.induction (sigPrefixLt_wf.{w} k₀.1)) with
          | h r₀ ih =>
              intro n hn hne_n heqr
              let s₀ := Nat.find (houter.1 n)
              have hs₀_ge : n ≤ s₀ := (Nat.find_spec (houter.1 n)).1
              have hs₀_reg : RegeneratedAt M env φ seq s₀ (Formula.fixOp op₀ x₀ body₀) :=
                (Nat.find_spec (houter.1 n)).2
              have hle_ns₀ : sigPrefixLe k₀.1 (sigOf M env φ target (seq s₀))
                  (sigOf M env φ target (seq n)) := by
                have hno_regen : ∀ t, n ≤ t → t < s₀ →
                    (seq t).formula ≠ Formula.fixOp op₀ x₀ body₀ := by
                  intro t hnt hts heq_t
                  rcases Nat.eq_or_lt_of_le hnt with rfl | hlt
                  · exact hne_n heq_t
                  · have ht1 : t - 1 ≥ N₀ := by omega
                    have hreg_prev := regen_of_prev_formula_eq_fixOp (hstep (t - 1))
                      (hN₀ (t - 1) ht1)
                      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using heq_t)
                    exact Nat.find_min (houter.1 n) (by omega) ⟨by omega, hreg_prev⟩
                have hchain : ∀ m, n ≤ m → m ≤ s₀ →
                    sigPrefixLe k₀.1 (sigOf M env φ target (seq m))
                      (sigOf M env φ target (seq n)) := by
                  intro m hnm hms
                  induction m with
                  | zero => obtain rfl : n = 0 := by omega
                            exact Or.inr fun _ _ ↦ rfl
                  | succ m ihm =>
                      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
                      · exact Or.inr fun _ _ ↦ rfl
                      · have hm_lt : m < s₀ := by omega
                        have ih' := ihm (by omega) (by omega)
                        have hsub_m := hN₀ m (by omega)
                        have hsub_m1 := hN₀ (m + 1) (by omega)
                        have hne_m := hno_regen m (by omega) hm_lt
                        have hne_m1 : (seq (m + 1)).formula ≠ Formula.fixOp op₀ x₀ body₀ := by
                          intro heq_m1
                          have hreg_m := regen_of_prev_formula_eq_fixOp (hstep m) hsub_m heq_m1
                          exact Nat.find_min (houter.1 n) hm_lt ⟨by omega, hreg_m⟩
                        have hstep_le := sigPrefixLe_of_step env hwf hu target w₀ (hg_all m)
                          (hstep m) (hr m) hk₀ hsub_m hsub_m1 hne_m hne_m1
                        exact sigPrefixLe_trans hstep_le ih'
                exact hchain s₀ hs₀_ge le_rfl
              have hlt_2 := sigPrefixLt_two_steps_of_regen env hwf hu target w₀ hstep (hg_all s₀)
                hk₀ hdual₀ hs₀_reg
              have hlt_desc : sigPrefixLt k₀.1 (sigOf M env φ target (seq (s₀ + 2))) r₀ := by
                rw [← heqr]; exact sigPrefixLt_trans_le hlt_2 hle_ns₀
              have hss2_ne : (seq (s₀ + 2)).formula ≠ Formula.fixOp op₀ x₀ body₀ := by
                have hsreg' := hs₀_reg
                rw [regeneratedAt_iff] at hsreg'
                rcases hsreg' with ⟨v, r', op', x', body', heqξ', _, hss1, _⟩
                rcases Formula.fixOp_inj.mp heqξ' with ⟨rfl, rfl, rfl⟩
                have hs1 := hstep (s₀ + 1)
                rw [hss1, evalStep_iff] at hs1
                have hseq2 : seq (s₀ + 2) = .main v body₀ r' := by
                  cases op₀ <;> exact hs1.2
                rw [hseq2]
                change body₀ ≠ Formula.fixOp op₀ x₀ body₀
                intro heq_b
                have hsz := congrArg Formula.size heq_b
                cases op₀ <;> simp at hsz
              exact ih _ hlt_desc (s₀ + 2) (by omega) hss2_ne rfl
        obtain ⟨n, hn, hreg_n⟩ := houter.1 (N₀ + 1)
        have hne_n : (seq n).formula ≠ Formula.fixOp op₀ x₀ body₀ := by
          rw [regeneratedAt_iff] at hreg_n
          rcases hreg_n with ⟨_, _, _, _, _, _, hsn, _, _⟩
          rw [hsn]; cases op₀ <;> simp
        exact hwf_desc (sigOf M env φ target (seq n)) n hn hne_n rfl

end WinningStrategyConstruction

/-! ### Determinacy, Equivalence, and Fallible-World Witness -/

private lemma wantsTrue_P1_verifier : wantsTrue .P1 .verifier = true := rfl
private lemma wantsTrue_P2_verifier : wantsTrue .P2 .verifier = false := rfl

/-- Positional determinacy for the evaluation game over arbitrary $\mathsf{CK}$-models. -/
theorem evalGame_determined {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (M : CKModel.{u, w} P) (env : V → Set M.W) (w : M.W) {φ : Formula P V}
    (hwn : φ.IsWellNamed) :
    (P1HasWinningStrategy M env w φ ∧ ¬ P2HasWinningStrategy M env w φ) ∨
    (P2HasWinningStrategy M env w φ ∧ ¬ P1HasWinningStrategy M env w φ) := by
  by_cases hm : w ∈ gameTruthSet M env φ
  · have hok : posOk M (fullEnv M env φ .P1) .P1 (.main w φ .verifier) := by
      rw [posOk_main, ite_eq_left wantsTrue_P1_verifier]
      rw [fullEnv_def, gameTruthSet_envSig_eq_init env hwn.uniqueBinders]; exact hm
    obtain ⟨σ, hσ⟩ := exists_winningStrategy_of_posOk env hwn.isWf hwn.uniqueBinders .P1 w hok
    have hp1 : P1HasWinningStrategy M env w φ := ⟨σ, hσ⟩
    exact Or.inl ⟨hp1, fun hp2 ↦ not_both_winning_strategies hwn.uniqueBinders w ⟨hp1, hp2⟩⟩
  · have hok : posOk M (fullEnv M env φ .P2) .P2 (.main w φ .verifier) := by
      rw [posOk_main, ite_eq_right (by simp [wantsTrue_P2_verifier])]
      rw [fullEnv_def, gameTruthSet_envSig_eq_init env hwn.uniqueBinders]; exact hm
    obtain ⟨τ, hτ⟩ := exists_winningStrategy_of_posOk env hwn.isWf hwn.uniqueBinders .P2 w hok
    have hp2 : P2HasWinningStrategy M env w φ := ⟨τ, hτ⟩
    exact Or.inr ⟨hp2, fun hp1 ↦ not_both_winning_strategies hwn.uniqueBinders w ⟨hp1, hp2⟩⟩

/-- Positional determinacy for bundled `EvalGame` structures. -/
theorem EvalGame.determined {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (G : EvalGame.{u, v, w} P V) (hwn : G.formula.IsWellNamed) :
    (G.P1HasWinningStrategy ∧ ¬ G.P2HasWinningStrategy) ∨
    (G.P2HasWinningStrategy ∧ ¬ G.P1HasWinningStrategy) :=
  evalGame_determined G.model G.env G.world hwn

/-- Player `P1` has a positional winning strategy iff `w ∈ gameTruthSet M env φ`. -/
theorem p1HasWinningStrategy_iff_mem_gameTruthSet {P : Type u} {V : Type v}
    [DecidableEq P] [DecidableEq V] (M : CKModel.{u, w} P) (env : V → Set M.W) (w : M.W)
    {φ : Formula P V} (hwn : φ.IsWellNamed) :
    P1HasWinningStrategy M env w φ ↔ w ∈ gameTruthSet M env φ := by
  constructor
  · intro hp1
    by_contra hm
    have hok : posOk M (fullEnv M env φ .P2) .P2 (.main w φ .verifier) := by
      rw [posOk_main, ite_eq_right (by simp [wantsTrue_P2_verifier])]
      rw [fullEnv_def, gameTruthSet_envSig_eq_init env hwn.uniqueBinders]; exact hm
    obtain ⟨τ, hτ⟩ := exists_winningStrategy_of_posOk env hwn.isWf hwn.uniqueBinders .P2 w hok
    exact not_both_winning_strategies hwn.uniqueBinders w ⟨hp1, ⟨τ, hτ⟩⟩
  · intro hm
    have hok : posOk M (fullEnv M env φ .P1) .P1 (.main w φ .verifier) := by
      rw [posOk_main, ite_eq_left wantsTrue_P1_verifier]
      rw [fullEnv_def, gameTruthSet_envSig_eq_init env hwn.uniqueBinders]; exact hm
    exact exists_winningStrategy_of_posOk env hwn.isWf hwn.uniqueBinders .P1 w hok

/-- Player `P2` has a positional winning strategy iff `w ∉ gameTruthSet M env φ`. -/
theorem p2HasWinningStrategy_iff_notMem_gameTruthSet {P : Type u} {V : Type v}
    [DecidableEq P] [DecidableEq V] (M : CKModel.{u, w} P) (env : V → Set M.W) (w : M.W)
    {φ : Formula P V} (hwn : φ.IsWellNamed) :
    P2HasWinningStrategy M env w φ ↔ w ∉ gameTruthSet M env φ := by
  rw [← p1HasWinningStrategy_iff_mem_gameTruthSet M env w hwn]
  rcases evalGame_determined M env w hwn with ⟨hp1, hnp2⟩ | ⟨hp2, hnp1⟩
  · exact iff_of_false hnp2 (not_not.mpr hp1)
  · exact iff_of_true hp2 hnp1

/-- Correctness of the evaluation game with respect to `Formula.truthSet` on fallible-free models.
-/
theorem evalGame_correct_of_fallible_eq_empty {P : Type u} {V : Type v}
    [DecidableEq P] [DecidableEq V] (M : CKModel.{u, w} P) (env : V → Set M.W) (w : M.W)
    (hbot : M.fallible = ∅) {φ : Formula P V} (hwn : φ.IsWellNamed) :
    (P1HasWinningStrategy M env w φ ↔ w ∈ φ.truthSet M env) ∧
    (P2HasWinningStrategy M env w φ ↔ w ∉ φ.truthSet M env) := by
  rw [← gameTruthSet_eq_truthSet_of_fallible_eq_empty M env hbot]
  exact ⟨p1HasWinningStrategy_iff_mem_gameTruthSet M env w hwn,
    p2HasWinningStrategy_iff_notMem_gameTruthSet M env w hwn⟩

/-- Correctness of the evaluation game with respect to `Formula.truthSetMdP` on fallible-free
models. -/
theorem evalGame_correct_mdp_of_fallible_eq_empty {P : Type u} {V : Type v}
    [DecidableEq P] [DecidableEq V] (M : CKModel.{u, w} P) (env : V → Set M.W) (w : M.W)
    (hbot : M.fallible = ∅) {φ : Formula P V} (hwn : φ.IsWellNamed) :
    (P1HasWinningStrategy M env w φ ↔ w ∈ φ.truthSetMdP M env) ∧
    (P2HasWinningStrategy M env w φ ↔ w ∉ φ.truthSetMdP M env) := by
  rw [← gameTruthSet_eq_truthSetMdP_of_fallible_eq_empty M env hbot]
  exact ⟨p1HasWinningStrategy_iff_mem_gameTruthSet M env w hwn,
    p2HasWinningStrategy_iff_notMem_gameTruthSet M env w hwn⟩

/-- Correctness of the evaluation game for every $\mathsf{IS5}$-model. -/
theorem evalGame_correct_is5 {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (M : IS5Model.{u, w} P) (env : V → Set M.W) (w : M.W) {φ : Formula P V}
    (hwn : φ.IsWellNamed) :
    (P1HasWinningStrategy M.toCKModel env w φ ↔ w ∈ φ.truthSet M.toCKModel env) ∧
    (P2HasWinningStrategy M.toCKModel env w φ ↔ w ∉ φ.truthSet M.toCKModel env) :=
  evalGame_correct_of_fallible_eq_empty M.toCKModel env w M.fallible_eq_empty hwn

/-- Explicit fallible-world witness separating evaluation-game winning positions from both
`Formula.truthSet` and `Formula.truthSetMdP` on `exampleFallibleCKModel`. -/
theorem exampleFallibleCKModel_game_vs_truthSet_and_truthSetMdP :
    let env : Unit → Set exampleFallibleCKModel.W := fun _ ↦ Set.univ
    let φ : Formula Bool Unit := Formula.neg (.prop false)
    φ.IsClosed ∧ φ.IsWellNamed ∧
      P1HasWinningStrategy exampleFallibleCKModel env (1 : Fin 2) φ ∧
      (1 : Fin 2) ∉ φ.truthSet exampleFallibleCKModel env ∧
      ¬ P1HasWinningStrategy exampleFallibleCKModel env (0 : Fin 2) φ ∧
      (0 : Fin 2) ∈ φ.truthSetMdP exampleFallibleCKModel env := by
  let env : Unit → Set exampleFallibleCKModel.W := fun _ ↦ Set.univ
  let φ : Formula Bool Unit := Formula.neg (.prop false)
  have hwn : φ.IsWellNamed :=
    (Formula.isWellNamed_iff φ).2 ⟨by simp [φ], by rw [Formula.uniqueBinders_iff]; simp [φ]⟩
  refine ⟨(Formula.isClosed_iff φ).2 (by simp [φ]), hwn, ?_, ?_, ?_, ?_⟩
  · rw [p1HasWinningStrategy_iff_mem_gameTruthSet exampleFallibleCKModel env (1 : Fin 2) hwn]
    exact fallible_subset_gameTruthSet exampleFallibleCKModel env φ rfl
  · exact exampleFallibleCKModel_truthSet_vs_truthSetMdP.2.2.2.2.1
  · rw [p1HasWinningStrategy_iff_mem_gameTruthSet exampleFallibleCKModel env (0 : Fin 2) hwn]
    intro h0
    dsimp only [φ] at h0
    rw [gameTruthSet_neg, gameTruthSet_prop] at h0
    rcases h0 with h0f | h0n
    · exact exampleFallibleCKModel_truthSet_vs_truthSetMdP.2.1 h0f
    · exact h0n (1 : Fin 2) exampleFallibleCKModel_truthSet_vs_truthSetMdP.2.2.1 rfl
  · intro v hle hv
    rw [Formula.truthSetMdP_prop] at hv
    exact hv

/-- Non-vacuity witness instantiating `evalGame_determined`, `EvalGame.determined`, and
`evalGame_correct_is5` on a closed well-named non-modal fixed-point formula over `exampleIS5Model`.
-/
theorem exampleIS5Model_evalGame_fixpoint_witness :
    let φ : Formula Bool ℕ := Formula.nu 0 (.dia ((Formula.top).or (.var 0)))
    let G : EvalGame.{0, 0, 0} Bool ℕ :=
      ⟨exampleIS5Model.toCKModel, (fun _ ↦ ∅), ((0, 0) : Fin 2 × Fin 2), φ⟩
    ¬ φ.IsModal ∧ φ.IsClosed ∧ φ.IsWellNamed ∧
      ((P1HasWinningStrategy exampleIS5Model.toCKModel (fun _ ↦ ∅) (0, 0) φ ∧
          ¬ P2HasWinningStrategy exampleIS5Model.toCKModel (fun _ ↦ ∅) (0, 0) φ) ∨
        (P2HasWinningStrategy exampleIS5Model.toCKModel (fun _ ↦ ∅) (0, 0) φ ∧
          ¬ P1HasWinningStrategy exampleIS5Model.toCKModel (fun _ ↦ ∅) (0, 0) φ)) ∧
      ((G.P1HasWinningStrategy ∧ ¬ G.P2HasWinningStrategy) ∨
        (G.P2HasWinningStrategy ∧ ¬ G.P1HasWinningStrategy)) ∧
      P1HasWinningStrategy exampleIS5Model.toCKModel (fun _ ↦ ∅) (0, 0) φ := by
  intro φ G
  have hcl : φ.IsClosed := by rw [Formula.isClosed_iff]; simp [φ]
  have hwn : φ.IsWellNamed := by
    rw [Formula.isWellNamed_iff, Formula.uniqueBinders_iff]; simp [φ]
  have hdet := evalGame_determined exampleIS5Model.toCKModel (fun _ ↦ ∅) (0, 0) hwn
  have hGdet := EvalGame.determined G hwn
  have hcorr := (evalGame_correct_is5 exampleIS5Model (fun _ ↦ ∅) (0, 0) hwn).1
  have hmem : ((0, 0) : Fin 2 × Fin 2) ∈
      φ.truthSet exampleIS5Model.toCKModel (fun _ ↦ ∅) := by
    refine Formula.truthSet_le_nu exampleIS5Model.toCKModel (fun _ ↦ ∅) ?_ (Set.mem_univ _)
    intro u _ v _
    exact ⟨v, exampleIS5Model.rel_refl v, Or.inl trivial⟩
  exact ⟨by simp [φ], hcl, hwn, hdet, hGdet, hcorr.2 hmem⟩

end Papers.arxiv_2308_16697
