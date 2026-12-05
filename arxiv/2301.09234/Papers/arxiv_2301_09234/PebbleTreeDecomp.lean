module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.PebbleTreeInner
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Huet-Zipper Decomposition and Theorem `thm:pebble-to-macro`

This module completes the proof of Theorem `thm:pebble-to-macro` (`main.tex:940-943`, Engelfriet
& Maneth 2003): every `(k + 2)`-pebble tree transducer decomposes on its domain as a single `MTT`
producing a Huet-zipper depth-`0` skeleton followed by the inner `(k + 1)`-pebble tree transducer
from `PebbleTreeInner`. By induction on `k` over domain-restricted derivations (with
`pebbleTree_one_to_mtt_on` as base case), every `k`-pebble tree transducer (`k ≥ 1`) lies in
`IsMTTPow k`.

## Main results

* `Papers.arxiv_2301_09234.pebbleTree_to_mtt_on`: domain-restricted inductive theorem showing
  that if a `k`-pebble tree transducer (`k ≥ 1`) derives `f t` for every `t ∈ L`, then some
  `g ∈ IsMTTPow k` agrees with `f` on `L`.
* `Papers.arxiv_2301_09234.pebble_tree_to_mtt`: Theorem `thm:pebble-to-macro`
  (`main.tex:940-943`): for every `k ≥ 1`, `IsPebbleTreeFun k f → IsMTTPow k f`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Depth-`0` Huet-zipper skeleton `MTT` -/

private inductive ZipMttQ (Γ : RankedAlphabet.{0}) (Q : Type) : Type
  | copy
  | walk (q : Q) (pInfo : ParentInfo Γ)
  deriving DecidableEq

private noncomputable instance instFintypeZipMttQ (Γ : RankedAlphabet.{0}) (Q : Type)
    [Fintype Q] : Fintype (ZipMttQ Γ Q) :=
  Fintype.ofEquiv (Fin 1 ⊕ (Q × ParentInfo Γ))
    { toFun
        | .inl _ => .copy
        | .inr (q, pi) => .walk q pi
      invFun
        | .copy => .inl 0
        | .walk q pi => .inr (q, pi)
      left_inv := fun x => by
        rcases x with x | ⟨_, _⟩
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private abbrev zipWalkRank (nQ : ℕ) {Γ : RankedAlphabet.{0}} : ParentInfo Γ → ℕ
  | none => 0
  | some _ => 1 + nQ

private abbrev zipMttParamRank (nQ : ℕ) {Γ : RankedAlphabet.{0}} {Q : Type} : ZipMttQ Γ Q → ℕ
  | .copy => 0
  | .walk _ pInfo => zipWalkRank nQ pInfo

private noncomputable def zipSelfExpr {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (s : Γ.Sym) : (pInfo : ParentInfo Γ) →
      MttExpr (ZipMttQ Γ Q) (zipMttParamRank (Fintype.card Q)) (zipAlphabet Γ Δ Q)
        (Γ.rank s) (zipWalkRank (Fintype.card Q) pInfo)
  | none => .node .zipRoot Fin.elim0
  | some _ => .param ⟨0, by dsimp [zipWalkRank]; omega⟩

private noncomputable def zipExprAt {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (s : Γ.Sym) (pInfo : ParentInfo Γ) :
    (vis : Finset P.Q) → P.Q →
      MttExpr (ZipMttQ Γ P.Q) (zipMttParamRank (Fintype.card P.Q)) (zipAlphabet Γ Δ P.Q)
        (Γ.rank s) (zipWalkRank (Fintype.card P.Q) pInfo) :=
  fun vis q =>
    let zipSelf := zipSelfExpr (Δ := Δ) (Q := P.Q) s pInfo
    if hmem : q ∈ vis then
      .node .zipRoot Fin.elim0
    else
      let vis' := insert q vis
      have _hdec : (Finset.univ \ vis').card < (Finset.univ \ vis).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert q vis),
          fun heq => ?_⟩
        have h1 : q ∈ Finset.univ \ vis := Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hmem⟩
        rw [← heq] at h1
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_insert_self q vis)
      match P.delta ⟨0, Nat.zero_lt_succ _⟩ q s pInfo (fun _ => false) with
      | .stay q' => zipExprAt P eQ s pInfo vis' q'
      | .up q' =>
        match pInfo with
        | none => .node .zipRoot Fin.elim0
        | some _ => .param ⟨1 + (eQ q').1, by dsimp [zipWalkRank]; have := (eQ q').2; omega⟩
      | .down q' i =>
        let zipChild :=
          MttExpr.node (Δ := zipAlphabet Γ Δ P.Q) (.zipStep s i pInfo)
            (fun j => if j = i then zipSelf else .call .copy j Fin.elim0)
        .call (.walk q' (some ⟨s, i⟩)) i (fun j =>
          if hj : j.1 = 0 then zipChild
          else zipExprAt P eQ s pInfo vis'
            (eQ.symm ⟨j.1 - 1, by
              have h2 := j.2; dsimp [zipMttParamRank, zipWalkRank] at h2; omega⟩))
      | .output d next =>
        .node (.outNode d) (fun c => zipExprAt P eQ s pInfo vis' (next c))
      | .drop qCallee =>
        let copySelf := MttExpr.node (Δ := zipAlphabet Γ Δ P.Q) (.copyNode s)
          (fun j => .call .copy j Fin.elim0)
        .node (.subcall qCallee pInfo) (fun j =>
          if hj0 : j.1 = 0 then zipSelf
          else if hj1 : j.1 = 1 then copySelf
          else zipExprAt P eQ s pInfo vis'
            (eQ.symm ⟨j.1 - 2, by have h2 : j.1 < 2 + Fintype.card P.Q := j.2; omega⟩))
      | .lift _ => .node .zipRoot Fin.elim0
termination_by vis => (Finset.univ \ vis).card

private noncomputable abbrev zipSkeletonMTT {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q)) :
    MTT Γ (zipAlphabet Γ Δ P.Q) where
  Q := ZipMttQ Γ P.Q
  paramRank := zipMttParamRank (Fintype.card P.Q)
  q₀ := .walk P.q₀ none
  hinit := rfl
  rule
    | .copy, s => .node (.copyNode s) (fun i => .call .copy i Fin.elim0)
    | .walk q pInfo, s => zipExprAt P eQ s pInfo ∅ q

private theorem zipSkeletonMTT_copy {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (t : RankedTree Γ) (env : Fin 0 → RankedTree (zipAlphabet Γ Δ P.Q)) :
    (zipSkeletonMTT P eQ).eval t ZipMttQ.copy env = copyTree t := by
  induction t generalizing env with
  | node s ch ih =>
    rw [MTT.eval_node]
    change MttExpr.eval (fun i => (zipSkeletonMTT P eQ).eval (ch i)) env
      (.node (ZipSym.copyNode s) (fun i => .call ZipMttQ.copy i Fin.elim0)) = copyTree (.node s ch)
    rw [MttExpr.eval_node]
    rw [copyTree_node]
    congr 1; funext i
    rw [MttExpr.eval_call]
    exact ih i _

private theorem isMTT_id (Δ : RankedAlphabet.{0}) : IsMTT (id : RankedTree Δ → RankedTree Δ) := by
  let M : MTT Δ Δ :=
    { Q := Fin 1
      paramRank := fun _ => 0
      q₀ := 0
      hinit := rfl
      rule := fun _ s => .node s (fun i => .call 0 i Fin.elim0) }
  refine (isMTT_iff id).2 ⟨M, funext fun t => ?_⟩
  rw [MTT.run_eq]
  suffices ∀ s (env : Fin 0 → RankedTree Δ), M.eval s 0 env = s from this t Fin.elim0
  intro s
  induction s with
  | node a ch ih =>
    intro env
    rw [MTT.eval_node]
    change MttExpr.eval (fun i => M.eval (ch i)) env
      (.node a (fun i => .call 0 i Fin.elim0)) = RankedTree.node a ch
    rw [MttExpr.eval_node]
    congr 1; funext i
    rw [MttExpr.eval_call]
    exact ih i _

/-! ## Depth-`0` skeleton simulation -/

/-- Core Huet-zipper simulation: if a `(k + 2)`-pebble tree transducer `P` derives `out` on `t`,
then `zipInnerTransducer P eQ` derives `out` on `(zipSkeletonMTT P eQ).run t`. -/
private theorem pebbleTree_succ_sim {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (t : RankedTree Γ) (out : RankedTree Δ) (n : ℕ)
    (hd : P.Deriv t [] .root P.q₀ out n) :
    ∃ n', (zipInnerTransducer P eQ).Deriv ((zipSkeletonMTT P eQ).run t) [] .root .main out n' := by
  let M := zipSkeletonMTT P eQ
  let PI := zipInnerTransducer P eQ
  let EnvZipOk : (pInfo : ParentInfo Γ) →
      (Fin (zipWalkRank (Fintype.card P.Q) pInfo) → RankedTree (zipAlphabet Γ Δ P.Q)) →
      TreePos t → Prop
    | none, _, _ => True
    | some _, env, pos => env ⟨0, by dsimp [zipWalkRank]; omega⟩ = zipOfPos pos
  let EnvRetOk : (pInfo : ParentInfo Γ) →
      (Fin (zipWalkRank (Fintype.card P.Q) pInfo) → RankedTree (zipAlphabet Γ Δ P.Q)) →
      P.Q → RankedTree Δ → Prop
    | none, _, _, _ => True
    | some _, env, q', out' =>
      ∀ (T : RankedTree (zipAlphabet Γ Δ P.Q)) (pRet : TreePos T),
        pRet.subtreeAt = env ⟨1 + (eQ q').1, by dsimp [zipWalkRank]; have := (eQ q').2; omega⟩ →
        ∃ m, PI.Deriv T [] pRet .main out' m
  have hdepthZero : ∀ n (pos : TreePos t) (pInfo : ParentInfo Γ) (_hpInfo : pos.parentInfo = pInfo)
      (q : P.Q) (out : RankedTree Δ),
      P.Deriv t [] pos q out n →
      ∀ (vis : Finset P.Q)
        (_hvis : ∀ q' ∈ vis, ∀ out' n', n' ≤ n → ¬ P.Deriv t [] pos q' out' n')
        (env : Fin (zipWalkRank (Fintype.card P.Q) pInfo) → RankedTree (zipAlphabet Γ Δ P.Q))
        (_henvZip : EnvZipOk pInfo env pos)
        (_henvRet : ∀ pos' q' out' n', n' < n → pos.moveUp = some pos' →
          P.Deriv t [] pos' q' out' n' → EnvRetOk pInfo env q' out')
        (ch : Fin (Γ.rank pos.symAt) → RankedTree Γ)
        (_hsub : pos.subtreeAt = .node pos.symAt ch)
        (T : RankedTree (zipAlphabet Γ Δ P.Q)) (curPos : TreePos T),
        curPos.subtreeAt =
          (zipExprAt P eQ pos.symAt pInfo vis q).eval (fun i => M.eval (ch i)) env →
        ∃ m, PI.Deriv T [] curPos .main out m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro pos pInfo hpInfo q out hd vis hvis env henvZip henvRet ch hsub T curPos hcur
      have hnotmem : q ∉ vis := fun hq => hvis q hq out n le_rfl hd
      unfold zipExprAt at hcur
      simp only [hnotmem, ↓reduceDIte] at hcur
      let vis' := insert q vis
      have hvis' : ∀ {n_sub : ℕ}, n_sub < n →
          ∀ q' ∈ vis', ∀ out' n', n' ≤ n_sub → ¬ P.Deriv t [] pos q' out' n' := by
        intro n_sub hlt q' hq' out' n' hn' hd'
        rcases Finset.mem_insert.1 hq' with rfl | hqvis
        · have heq := (hd.unique hd').2; omega
        · exact hvis q' hqvis out' n' (by omega) hd'
      have henvRet' : ∀ {n_sub : ℕ}, n_sub < n →
          ∀ pos' q' out' n', n' < n_sub → pos.moveUp = some pos' →
            P.Deriv t [] pos' q' out' n' → EnvRetOk pInfo env q' out' :=
        fun hlt pos' q' out' n' hn' hup hd' => henvRet pos' q' out' n' (by omega) hup hd'
      have hzipSelf :
          (zipSelfExpr (Δ := Δ) (Q := P.Q) pos.symAt pInfo).eval
            (fun i => M.eval (ch i)) env = zipOfPos pos := by
        cases pInfo with
        | none =>
          have hpr := TreePos.eq_root_of_parentInfo_none hpInfo
          subst hpr
          dsimp only [zipSelfExpr]
          rw [MttExpr.eval_node]
          change RankedTree.node (Γ := zipAlphabet Γ Δ P.Q) ZipSym.zipRoot _ =
            RankedTree.node (Γ := zipAlphabet Γ Δ P.Q) ZipSym.zipRoot Fin.elim0
          congr 1; funext x; exact Fin.elim0 x
        | some _ =>
          dsimp only [zipSelfExpr]
          rw [MttExpr.eval_param]
          exact henvZip
      cases hd with
      | stay hstk hact hsubd =>
        rw [treeCoincMask_nil, hpInfo] at hact
        have hact' : P.delta ⟨0, Nat.zero_lt_succ _⟩ q pos.symAt pInfo (fun _ => false) =
            .stay _ := hact
        rw [hact'] at hcur
        exact ih _ (Nat.lt_succ_self _) pos pInfo hpInfo _ out hsubd vis'
          (hvis' (Nat.lt_succ_self _)) env henvZip (henvRet' (Nat.lt_succ_self _))
          ch hsub T curPos hcur
      | up hstk hact hup hsubd =>
        rw [treeCoincMask_nil, hpInfo] at hact
        have hact' : P.delta ⟨0, Nat.zero_lt_succ _⟩ q pos.symAt pInfo (fun _ => false) =
            .up _ := hact
        rw [hact'] at hcur
        have h1 := henvRet _ _ out _ (Nat.lt_succ_self _) hup hsubd
        rcases TreePos.exists_moveDown_of_moveUp hup with ⟨j, _, hpi⟩
        rw [hpInfo] at hpi
        cases pInfo with
        | none => cases hpi
        | some _ =>
          rw [MttExpr.eval_param] at hcur
          exact h1 T curPos hcur
      | down hstk i hact hsubd =>
        rename_i q_down n_sub
        rw [treeCoincMask_nil, hpInfo] at hact
        have hact' : P.delta ⟨0, Nat.zero_lt_succ _⟩ q pos.symAt pInfo (fun _ => false) =
            .down _ i := hact
        rw [hact'] at hcur
        rw [MttExpr.eval_call] at hcur
        rcases pos.moveDown_symAt_subtree ch hsub i with ⟨hsub_i, hpi_i⟩
        rcases (pos.moveDown i).subtreeAt_eq_node with ⟨ch_i, hch_i⟩
        have heq_ch : ch i = .node (pos.moveDown i).symAt ch_i := hsub_i.symm.trans hch_i
        rw [heq_ch] at hcur
        have heval_node := MTT.eval_node (M := M)
          (q := (ZipMttQ.walk q_down (some ⟨pos.symAt, i⟩) : M.Q))
          (pos.moveDown i).symAt ch_i
        rw [heval_node] at hcur
        let env_i : Fin (1 + Fintype.card P.Q) → RankedTree (zipAlphabet Γ Δ P.Q) :=
          fun j => (if hj : j.1 = 0 then
            MttExpr.node (Δ := zipAlphabet Γ Δ P.Q) (.zipStep pos.symAt i pInfo)
              (fun k => if k = i then zipSelfExpr (Δ := Δ) (Q := P.Q) pos.symAt pInfo
                else .call .copy k Fin.elim0)
          else zipExprAt P eQ pos.symAt pInfo vis'
            (eQ.symm ⟨j.1 - 1, by have := j.2; omega⟩)).eval (fun k => M.eval (ch k)) env
        have henvZip_i : EnvZipOk (some ⟨pos.symAt, i⟩) env_i (pos.moveDown i) := by
          dsimp only [EnvZipOk, env_i]
          simp only [↓reduceDIte, MttExpr.eval_node]
          rw [zipOfPos_moveDown pos ch hsub i, hpInfo]
          congr 1; funext k
          split_ifs with hk
          · exact hzipSelf
          · rw [MttExpr.eval_call]
            exact zipSkeletonMTT_copy P eQ (ch k) _
        have henvRet_i : ∀ pos' q' out' n', n' < n_sub → (pos.moveDown i).moveUp = some pos' →
            P.Deriv t [] pos' q' out' n' → EnvRetOk (some ⟨pos.symAt, i⟩) env_i q' out' := by
          intro pos' q' out' n' hn' hup' hd' T' pRet hpRet
          rw [TreePos.moveUp_moveDown] at hup'
          cases hup'
          dsimp only [env_i] at hpRet
          simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte,
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply] at hpRet
          exact ih n' (by omega) pos pInfo hpInfo q' out' hd' vis' (hvis' (by omega))
            env henvZip (henvRet' (by omega)) ch hsub T' pRet hpRet
        exact ih _ (Nat.lt_succ_self _) (pos.moveDown i) (some ⟨pos.symAt, i⟩) hpi_i
          q_down out hsubd ∅ (fun _ h => absurd h (Finset.notMem_empty _))
          env_i henvZip_i henvRet_i ch_i hch_i T curPos hcur
      | output hstk hact hsubd =>
        rename_i d next ch_out ns
        rw [treeCoincMask_nil, hpInfo] at hact
        have hact' : P.delta ⟨0, Nat.zero_lt_succ _⟩ q pos.symAt pInfo (fun _ => false) =
            .output d next := hact
        rw [hact'] at hcur
        rw [MttExpr.eval_node] at hcur
        have hsymCur : curPos.symAt = .outNode d := symAt_of_subtreeAt_eq curPos hcur
        have hstep_c : ∀ c : Fin (Δ.rank d),
            ∃ m_c, PI.Deriv T [] curPos (.goChild d c) (ch_out c) m_c := by
          intro c
          have hlt : ns c < 1 + Finset.univ.sup ns := by
            have := Finset.le_sup (f := ns) (Finset.mem_univ c); omega
          let cIdx : Fin ((zipAlphabet Γ Δ P.Q).rank curPos.symAt) :=
            c.cast (by rw [hsymCur])
          have hact_go : PI.delta ⟨0, Nat.zero_lt_succ _⟩ (.goChild d c) curPos.symAt
              curPos.parentInfo (treeCoincMask (k + 1) [] curPos) = .down .main cIdx := by
            dsimp only [PI, cIdx]
            generalize hs : curPos.symAt = s0 at hsymCur ⊢
            subst hsymCur
            exact zipInnerTransducer_delta_goChild_outNode P eQ _ d c _ _
          have hmd := moveDown_of_subtreeAt_eq curPos hcur c hsymCur
          have hsub_c : (curPos.moveDown cIdx).subtreeAt =
              (zipExprAt P eQ pos.symAt pInfo vis' (next c)).eval
                (fun i => M.eval (ch i)) env := by
            change (curPos.moveDown (c.cast (by rw [hsymCur]))).subtreeAt = _
            rw [hmd, graft_cast_subtreeAt curPos hcur]; rfl
          rcases ih (ns c) hlt pos pInfo hpInfo (next c) (ch_out c) (hsubd c) vis'
            (hvis' hlt) env henvZip (henvRet' hlt) ch hsub T (curPos.moveDown cIdx) hsub_c
            with ⟨m_c, hm_c⟩
          exact ⟨m_c + 1, .down (Nat.zero_lt_succ _) cIdx hact_go hm_c⟩
        choose ms hms using hstep_c
        have hact_out : PI.delta ⟨0, Nat.zero_lt_succ _⟩ .main curPos.symAt curPos.parentInfo
            (treeCoincMask (k + 1) [] curPos) = .output d (fun c => .goChild d c) := by
          dsimp only [PI]
          rw [hsymCur]
          exact zipInnerTransducer_delta_main_outNode P eQ _ d _ _
        exact ⟨1 + Finset.univ.sup ms, .output (Nat.zero_lt_succ _) hact_out hms⟩
      | drop hstk hpush hact hsubd =>
        rename_i qCallee n_sub
        rw [treeCoincMask_nil, hpInfo] at hact
        have hact' : P.delta ⟨0, Nat.zero_lt_succ _⟩ q pos.symAt pInfo (fun _ => false) =
            .drop qCallee := hact
        rw [hact'] at hcur
        rw [MttExpr.eval_node] at hcur
        let chSub : Fin (2 + Fintype.card P.Q) → RankedTree (zipAlphabet Γ Δ P.Q) :=
          fun j => (if hj0 : j.1 = 0 then zipSelfExpr (Δ := Δ) (Q := P.Q) pos.symAt pInfo
            else if hj1 : j.1 = 1 then
              .node (.copyNode pos.symAt) (fun i => .call .copy i Fin.elim0)
            else zipExprAt P eQ pos.symAt pInfo vis'
              (eQ.symm ⟨j.1 - 2, by have := j.2; omega⟩)).eval (fun i => M.eval (ch i)) env
        have hcur' : curPos.subtreeAt = .node (.subcall qCallee pos.parentInfo) chSub := by
          rw [hpInfo]; exact hcur
        have hch0 : chSub (zipSubChildIdx (Δ := Δ) qCallee pos.parentInfo ⟨0, by omega⟩) =
            zipAbove pos (.node .zipRoot Fin.elim0) none := by
          change chSub ⟨0, by omega⟩ = _
          dsimp only [chSub]; simp only [↓reduceDIte]; exact hzipSelf
        have hch1 : chSub (zipSubChildIdx (Δ := Δ) qCallee pos.parentInfo ⟨1, by omega⟩) =
            copyTree pos.subtreeAt := by
          change chSub ⟨1, by omega⟩ = _
          dsimp only [chSub]
          simp only [one_ne_zero, ↓reduceDIte, MttExpr.eval_node]
          rw [hsub, copyTree_node]
          congr 1; funext i
          rw [MttExpr.eval_call]
          exact zipSkeletonMTT_copy P eQ (ch i) _
        have hcont : ∀ qRet out' n', n' < n_sub → P.Deriv t [] pos qRet out' n' →
            ∃ m, PI.Deriv T [] (curPos.graft (hcur'.symm ▸
              @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qCallee pos.parentInfo) chSub
                (zipSubChildIdx qCallee pos.parentInfo
                  ⟨2 + (eQ qRet).1, by have := (eQ qRet).2; omega⟩) .root)) .main out' m := by
          intro qRet out' n' hn' hd'
          have hsub_ret : (curPos.graft (hcur'.symm ▸
              @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qCallee pos.parentInfo) chSub
                (zipSubChildIdx qCallee pos.parentInfo
                  ⟨2 + (eQ qRet).1, by have := (eQ qRet).2; omega⟩) .root)).subtreeAt =
              (zipExprAt P eQ pos.symAt pInfo vis' qRet).eval (fun i => M.eval (ch i)) env := by
            rw [graft_cast_subtreeAt curPos hcur']
            change chSub ⟨2 + (eQ qRet).1, _⟩ = _
            dsimp only [chSub]
            have h0 : 2 + (eQ qRet).1 ≠ 0 := by omega
            have h1 : 2 + (eQ qRet).1 ≠ 1 := by omega
            simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta,
              Equiv.symm_apply_apply]
          exact ih n' (by omega) pos pInfo hpInfo qRet out' hd' vis' (hvis' (by omega))
            env henvZip (henvRet' (by omega)) ch hsub T _ hsub_ret
        rcases zipInner_sim_depthPos P eQ curPos pos qCallee chSub hcur' hch0 hch1 n_sub hcont
          [] pos qCallee out hsubd with ⟨m, hm⟩
        have hsymCur : curPos.symAt = .subcall qCallee pos.parentInfo :=
          symAt_of_subtreeAt_eq curPos hcur'
        let idx1 : Fin ((zipAlphabet Γ Δ P.Q).rank curPos.symAt) :=
          (zipSubChildIdx qCallee pos.parentInfo ⟨1, by omega⟩).cast (by rw [hsymCur])
        have hact_sub : PI.delta ⟨0, Nat.zero_lt_succ _⟩ .main curPos.symAt curPos.parentInfo
            (treeCoincMask (k + 1) [] curPos) = .down (.sim qCallee) idx1 := by
          dsimp only [PI, idx1]
          generalize hs : curPos.symAt = s0 at hsymCur ⊢
          subst hsymCur
          exact zipInnerTransducer_delta_main_subcall P eQ _ qCallee pos.parentInfo _ _
        have hmd1 : curPos.moveDown idx1 =
            curPos.graft (hcur'.symm ▸
              @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qCallee pos.parentInfo) chSub
                (zipSubChildIdx qCallee pos.parentInfo ⟨1, by omega⟩)
                (hch1.symm ▸ (TreePos.root (t := copyTree pos.subtreeAt)))) := by
          rw [cast_treePos_root]
          exact moveDown_of_subtreeAt_eq curPos hcur'
            (zipSubChildIdx qCallee pos.parentInfo ⟨1, by omega⟩) hsymCur
        have henc_self : zipEncPos curPos pos hcur' hch0 hch1 pos = curPos.moveDown idx1 := by
          rw [zipEncPos_self, hmd1]
        exact ⟨m + 1, .down (Nat.zero_lt_succ _) idx1 hact_sub (henc_self ▸ hm)⟩
  cases t with
  | node s ch =>
    have hrun : (M.run (.node s ch)) =
        (zipExprAt P eQ s none ∅ P.q₀).eval (fun i => M.eval (ch i)) Fin.elim0 := by
      rw [MTT.run_eq, MTT.eval_node]
    exact hdepthZero n .root none rfl P.q₀ out hd ∅
      (fun _ h => absurd h (Finset.notMem_empty _)) Fin.elim0 trivial
      (fun _ _ _ _ _ hup _ => by cases hup) ch rfl (M.run (.node s ch)) .root hrun

/-! ## Domain-restricted induction and Theorem `thm:pebble-to-macro` -/

/-- Domain-restricted version of Theorem `thm:pebble-to-macro`: if a `k`-pebble tree transducer
(`k ≥ 1`) derives `f t` on every tree `t ∈ L`, then there exists an `MTT^k`-computable function
`g` agreeing with `f` on `L`. -/
theorem pebbleTree_to_mtt_on :
    ∀ {k : ℕ} (_hk : 1 ≤ k) {Γ Δ : RankedAlphabet.{0}}
      (L : Set (RankedTree Γ)) {f : RankedTree Γ → RankedTree Δ}
      (P : PebbleTreeTransducer Γ Δ k),
      (∀ t ∈ L, ∃ n, P.Deriv t [] .root P.q₀ (f t) n) →
      ∃ g : RankedTree Γ → RankedTree Δ, IsMTTPow k g ∧ ∀ t ∈ L, g t = f t
  | 0, hk, _, _, _, _, _, _ => by omega
  | 1, _, Γ, Δ, L, f, P, hP => by
    rcases pebbleTree_one_to_mtt_on L P hP with ⟨g, hg, hfg⟩
    exact ⟨g, (isMTTPow_one_iff g).2 hg, hfg⟩
  | k + 2, _, Γ, Δ, L, f, P, hP => by
    classical
    by_cases he : Nonempty (RankedTree Γ)
    · rcases he with ⟨t₀⟩
      let eQ : P.Q ≃ Fin (Fintype.card P.Q) := Fintype.equivFin P.Q
      let M := zipSkeletonMTT P eQ
      let PI := zipInnerTransducer P eQ
      let L' : Set (RankedTree (zipAlphabet Γ Δ P.Q)) := M.run '' L
      let h : RankedTree (zipAlphabet Γ Δ P.Q) → RankedTree Δ := fun s =>
        if hs : ∃ out n', PI.Deriv s [] .root .main out n' then Classical.choose hs else f t₀
      have hPI : ∀ s ∈ L', ∃ n', PI.Deriv s [] .root PI.q₀ (h s) n' := by
        rintro s ⟨t, ht, rfl⟩
        rcases hP t ht with ⟨n, hd⟩
        rcases pebbleTree_succ_sim P eQ t (f t) n hd with ⟨n', hd'⟩
        have hex : ∃ out m, PI.Deriv (M.run t) [] .root .main out m := ⟨f t, n', hd'⟩
        have hch := Classical.choose_spec hex
        have hhs : h (M.run t) = Classical.choose hex := by simp [h, hex]
        rw [hhs]
        exact hch
      have hagree : ∀ t ∈ L, h (M.run t) = f t := by
        intro t ht
        rcases hP t ht with ⟨n, hd⟩
        rcases pebbleTree_succ_sim P eQ t (f t) n hd with ⟨n', hd'⟩
        have hex : ∃ out m, PI.Deriv (M.run t) [] .root .main out m := ⟨f t, n', hd'⟩
        rcases Classical.choose_spec hex with ⟨m, hm⟩
        have hhs : h (M.run t) = Classical.choose hex := by simp [h, hex]
        rw [hhs]
        exact (hm.unique hd').1
      rcases pebbleTree_to_mtt_on (k := k + 1) (Nat.succ_pos k) L' PI hPI with
        ⟨g_rest, hg_rest, hrest_eq⟩
      refine ⟨g_rest ∘ M.run, ?_, fun t ht => ?_⟩
      · simpa [Nat.zero_add] using isMTTPow_comp (j := 0) (k := k)
          ((isMTTPow_one_iff M.run).2 ((isMTT_iff M.run).2 ⟨M, rfl⟩)) hg_rest
      · exact (hrest_eq (M.run t) ⟨t, ht, rfl⟩).trans (hagree t ht)
    · refine ⟨f, ?_, fun _ _ => rfl⟩
      have hmtt : IsMTT f := isMTT_of_isEmpty ⟨fun t => he ⟨t⟩⟩ f
      have hid : ∀ m, IsMTTPow (m + 1) (id : RankedTree Δ → RankedTree Δ) := by
        intro m
        induction m with
        | zero => exact (isMTTPow_one_iff id).2 (isMTT_id Δ)
        | succ m ih =>
          simpa [Nat.zero_add, Function.id_comp] using
            isMTTPow_comp (j := 0) (k := m) ((isMTTPow_one_iff id).2 (isMTT_id Δ)) ih
      simpa [Nat.zero_add, Function.id_comp] using
        isMTTPow_comp (j := 0) (k := k) ((isMTTPow_one_iff f).2 hmtt) (hid k)

/-- **Theorem `thm:pebble-to-macro`** (`main.tex:940-943`, Engelfriet & Maneth 2003): every tree
transduction computable by a `k`-pebble tree transducer (`k ≥ 1`) is computable by a composition of
`k` macro tree transducers (`IsMTTPow k`). -/
theorem pebble_tree_to_mtt {k : ℕ} (hk : 1 ≤ k) {Γ Δ : RankedAlphabet.{0}}
    {f : RankedTree Γ → RankedTree Δ} (hf : IsPebbleTreeFun k f) : IsMTTPow k f := by
  rcases (isPebbleTreeFun_iff k f).1 hf with ⟨P, hP⟩
  rcases pebbleTree_to_mtt_on hk Set.univ P (fun t _ => hP.deriv t) with ⟨g, hg, hfg⟩
  rwa [show f = g from funext fun t => (hfg t trivial).symm]

end Papers.arxiv_2301_09234

end
