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

public import Papers.arxiv_2301_09234.PrefixSST
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rozoy's Pumping Lemma for Output Languages of Deterministic Two-Way Transducers

This module proves Lemma `lem:2dftoutpump` from `main.tex` (Rozoy 1986, §4.1) unconditionally under
standard Lean axioms using the copyless substitution semantics of `PrefixSST.lean`, finite-rank
induction on live registers, and `ramsey_triangle` / `copyless_idempotent_iter` from
`CopylessSST.lean`.

## Main results

* `Papers.arxiv_2301_09234.regular_image_pumping`: Rozoy's pumping lemma (`lem:2dftoutpump`).
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Finite-rank induction for dead-register-stable idempotent loops -/

section RankInduction

variable {Q Γ Δ : Type*}

private def liveCount {R : Type*} [Fintype R] (S : Skel R) : ℕ :=
  (Finset.univ.filter fun r => S r ≠ []).card

private theorem liveCount_compSkel_le {R : Type*} [Fintype R]
    (S₂ S₁ : Skel R) : liveCount (compSkel S₂ S₁) ≤ liveCount S₂ := by
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  intro h0; apply hr; simp [compSkel_eq, h0]

private theorem dead_iff_of_liveCount_eq {R : Type*} [Fintype R]
    {S₂ S₁ : Skel R} (heq : liveCount (compSkel S₂ S₁) = liveCount S₂) (r : R) :
    compSkel S₂ S₁ r = [] ↔ S₂ r = [] := by
  have hsub : (Finset.univ.filter fun x => compSkel S₂ S₁ x ≠ []) ⊆
      (Finset.univ.filter fun x => S₂ x ≠ []) := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro h0; apply hx; simp [compSkel_eq, h0]
  have hset := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
  have hmem : r ∈ (Finset.univ.filter fun x => compSkel S₂ S₁ x ≠ []) ↔
      r ∈ (Finset.univ.filter fun x => S₂ x ≠ []) := by rw [hset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hmem
  exact not_iff_not.1 hmem

private theorem compSubst_eq_of_skel_nil {R Δ : Type*} (U₂ U₁ : Subst R Δ) {r : R}
    (h0 : substSkel U₂ r = []) : compSubst U₂ U₁ r = U₂ r := by
  have haux : ∀ t : List (Δ ⊕ R),
      t.filterMap (fun | .inl _ => none | .inr x => some x) = [] →
      t.flatMap (fun | .inl c => [.inl c] | .inr x => U₁ x) = t := by
    intro t ht
    induction t with
    | nil => rfl
    | cons a as ih =>
      cases a with
      | inl c => simp only [List.filterMap_cons] at ht; simp [ih ht]
      | inr x => simp at ht
  exact haux (U₂ r) h0

private theorem evalSymWord_eq_of_skel_nil {R Δ : Type*} {t : List (Δ ⊕ R)}
    (h0 : t.filterMap (fun | .inl _ => none | .inr x => some x) = [])
    (vals₁ vals₂ : R → List Δ) :
    evalSymWord t vals₁ = evalSymWord t vals₂ := by
  induction t with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | inl c =>
      simp only [List.filterMap_cons] at h0
      rw [evalSymWord_eq_flatMap, evalSymWord_eq_flatMap, List.flatMap_cons, List.flatMap_cons]
      exact congrArg (c :: ·) (ih h0)
    | inr x => simp at h0

private def GoodPump [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (v : List Γ) (retR : TwoWayDFT.RightBehavior Q)
    (W : ℕ) : Prop :=
  ∃ x b y z : List Γ,
    v = x ++ b ++ y ++ z ∧
    y ≠ [] ∧
    y.length ≤ W ∧
    let behL_x := List.foldl T.leftDFA.step behL x
    let behL_xb := List.foldl T.leftDFA.step behL_x b
    let retR_z := List.foldl T.rightDFA.step retR z.reverse
    List.foldl T.leftDFA.step behL_xb y = behL_xb ∧
    List.foldl T.rightDFA.step retR_z y.reverse = retR_z ∧
    compSkel (substSkel (wordSubst T behL_xb y retR_z))
      (substSkel (wordSubst T behL_xb y retR_z)) =
      substSkel (wordSubst T behL_xb y retR_z) ∧
    ∀ r, substSkel (wordSubst T behL_xb y retR_z) r = [] →
      ∀ vals, evalSymWord (wordSubst T behL_xb y retR_z r)
          (evalSubst (wordSubst T behL_x b retR_z) vals) =
        evalSubst (wordSubst T behL_x b retR_z) vals r

private theorem goodPump_mono [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    {behL v retR W₁ W₂} (hW : W₁ ≤ W₂) (h : GoodPump T behL v retR W₁) :
    GoodPump T behL v retR W₂ := by
  rcases h with ⟨x, b, y, z, hv, hne, hlen, rest⟩
  exact ⟨x, b, y, z, hv, hne, le_trans hlen hW, rest⟩

private theorem goodPump_embed [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    {behL retR W} {p mid s : List Γ}
    (h : GoodPump T (List.foldl T.leftDFA.step behL p) mid
      (List.foldl T.rightDFA.step retR s.reverse) W) :
    GoodPump T behL (p ++ mid ++ s) retR W := by
  rcases h with ⟨x, b, y, z, hmid, hne, hlen, hL, hR, hidem, hdead⟩
  refine ⟨p ++ x, b, y, z ++ s, by rw [hmid]; simp [List.append_assoc], hne, hlen, ?_⟩
  have h1 : List.foldl T.leftDFA.step behL (p ++ x) =
      List.foldl T.leftDFA.step (List.foldl T.leftDFA.step behL p) x := List.foldl_append
  have h2 : List.foldl T.rightDFA.step retR (z ++ s).reverse =
      List.foldl T.rightDFA.step (List.foldl T.rightDFA.step retR s.reverse) z.reverse := by
    rw [List.reverse_append, List.foldl_append]
  simpa only [h1, h2] using ⟨hL, hR, hidem, hdead⟩

private theorem finite_bounded_lists {Γ : Type*} [Finite Γ] (W : ℕ) :
    Finite { b : List Γ // 1 ≤ b.length ∧ b.length ≤ W } := by
  refine Finite.of_injective
    (f := fun (b : { b : List Γ // 1 ≤ b.length ∧ b.length ≤ W }) (i : Fin W) => b.1[i.1]?) ?_
  intro a b hab
  apply Subtype.ext
  refine List.ext_getElem? fun n => ?_
  by_cases hn : n < W
  · exact congrFun hab ⟨n, hn⟩
  · rw [List.getElem?_eq_none (by have := a.2.2; omega),
      List.getElem?_eq_none (by have := b.2.2; omega)]

private theorem pigeonhole_fintype {α : Type*} [Fintype α] [DecidableEq α] {B : ℕ}
    (f : Fin (Fintype.card α * B + 1) → α) :
    ∃ a : α, B + 1 ≤ (Finset.univ.filter fun i => f i = a).card := by
  by_contra h
  push Not at h
  have hsum : (Finset.univ : Finset (Fin (Fintype.card α * B + 1))).card =
      ∑ a : α, (Finset.univ.filter fun i => f i = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hle : ∑ a : α, (Finset.univ.filter fun i => f i = a).card ≤ ∑ _a : α, B :=
    Finset.sum_le_sum fun a _ => Nat.le_of_lt_succ (h a)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at hsum hle
  omega

private theorem exists_goodPump_or_low_live [Fintype Q] [DecidableEq Q] [Finite Γ]
    (T : TwoWayDFT Q Γ Δ) :
    ∀ d : ℕ, ∃ W : ℕ, 1 ≤ W ∧ ∀ (behL : TwoWayDFT.LeftBehavior Q) (v : List Γ)
      (retR : TwoWayDFT.RightBehavior Q), W ≤ v.length →
      GoodPump T behL v retR W ∨
      ∃ x b z : List Γ, v = x ++ b ++ z ∧ b ≠ [] ∧ b.length ≤ W ∧
        liveCount (substSkel (wordSubst T (List.foldl T.leftDFA.step behL x) b
          (List.foldl T.rightDFA.step retR z.reverse))) + d ≤ Fintype.card (Option Q) := by
  classical
  intro d
  induction d with
  | zero =>
    refine ⟨1, le_refl 1, fun behL v retR hv => Or.inr ?_⟩
    cases v with
    | nil => simp at hv
    | cons c cs =>
      refine ⟨[], [c], cs, rfl, List.cons_ne_nil _ _, le_refl 1, ?_⟩
      simpa [liveCount] using Finset.card_filter_le (Finset.univ : Finset (Option Q)) _
  | succ d ih =>
    rcases ih with ⟨W, hWpos, hW⟩
    have : Finite { b : List Γ // 1 ≤ b.length ∧ b.length ≤ W } := finite_bounded_lists W
    have : Fintype { b : List Γ // 1 ≤ b.length ∧ b.length ≤ W } := Fintype.ofFinite _
    have : Finite { S : Skel (Option Q) // IsCopyless S } := finite_copyless_skel (Option Q)
    have : Fintype { S : Skel (Option Q) // IsCopyless S } := Fintype.ofFinite _
    let Key := TwoWayDFT.LeftBehavior Q × { b : List Γ // 1 ≤ b.length ∧ b.length ≤ W } ×
      TwoWayDFT.RightBehavior Q
    let R' := ramseyNum (Fintype.card { S : Skel (Option Q) // IsCopyless S })
    let N := Fintype.card Key * R' + 1
    let W' := N * W
    have hW'pos : 1 ≤ W' := by
      have : 1 ≤ N := by omega
      exact Nat.mul_pos this hWpos
    refine ⟨W', hW'pos, fun behL v retR hv => ?_⟩
    -- Split `v` into `N` chunks of length `W`, each starting at `m * W`.
    let chunk (m : Fin N) : List Γ := (v.drop (m.1 * W)).take W
    have hchunk_len : ∀ m : Fin N, (chunk m).length = W := fun m => by
      have hm := m.2
      have hmul : (m.1 + 1) * W ≤ v.length := by
        calc (m.1 + 1) * W ≤ N * W := Nat.mul_le_mul_right W hm
        _ ≤ v.length := hv
      simp only [chunk, List.length_take, List.length_drop]
      have : W ≤ v.length - m.1 * W := by rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      exact Nat.min_eq_left this
    have hv_chunk : ∀ m : Fin N,
        v = v.take (m.1 * W) ++ chunk m ++ v.drop ((m.1 + 1) * W) := fun m => by
      have h1 : v = v.take (m.1 * W) ++ v.drop (m.1 * W) := (List.take_append_drop _ v).symm
      have h2 : v.drop (m.1 * W) = chunk m ++ (v.drop (m.1 * W)).drop W :=
        (List.take_append_drop W _).symm
      conv_lhs => rw [h1, h2]
      rw [← List.append_assoc, List.drop_drop,
        show (m.1 + 1) * W = m.1 * W + W by rw [Nat.add_mul, Nat.one_mul]]
    by_cases hgood : ∃ m : Fin N,
        GoodPump T (List.foldl T.leftDFA.step behL (v.take (m.1 * W))) (chunk m)
          (List.foldl T.rightDFA.step retR (v.drop ((m.1 + 1) * W)).reverse) W
    · rcases hgood with ⟨m, hm⟩
      refine Or.inl (goodPump_mono T (Nat.le_mul_of_pos_left W (by omega)) ?_)
      rw [hv_chunk m]
      exact goodPump_embed T hm
    · push Not at hgood
      have hlow : ∀ m : Fin N,
          ∃ x b z : List Γ, chunk m = x ++ b ++ z ∧ b ≠ [] ∧ b.length ≤ W ∧
            liveCount (substSkel (wordSubst T
              (List.foldl T.leftDFA.step (List.foldl T.leftDFA.step behL (v.take (m.1 * W))) x) b
              (List.foldl T.rightDFA.step
                (List.foldl T.rightDFA.step retR (v.drop ((m.1 + 1) * W)).reverse) z.reverse))) +
              d ≤ Fintype.card (Option Q) := fun m =>
        (hW _ (chunk m) _ (le_of_eq (hchunk_len m).symm)).resolve_left (hgood m)
      choose xm bm zm hchunk_eq hbm_ne hbm_le hbm_live using hlow
      -- Positions in `v` where `bm m` starts and ends:
      let sPos (m : Fin N) : ℕ := m.1 * W + (xm m).length
      let ePos (m : Fin N) : ℕ := sPos m + (bm m).length
      have hv_split : ∀ m : Fin N,
          v.take (sPos m) = v.take (m.1 * W) ++ xm m ∧
          v.drop (ePos m) = zm m ++ v.drop ((m.1 + 1) * W) ∧
          (v.drop (sPos m)).take (bm m).length = bm m ∧
          ePos m ≤ (m.1 + 1) * W := by
        intro m
        have hlen_c := hchunk_len m
        have hlen_sum : (xm m).length + (bm m).length + (zm m).length = W := by
          have := congrArg List.length (hchunk_eq m)
          simp only [List.length_append] at this; omega
        have htake_len : (v.take (m.1 * W)).length = m.1 * W := by
          have hm := m.2
          have : m.1 * W ≤ v.length := le_trans (Nat.mul_le_mul_right W (by omega)) hv
          simp [List.length_take, this]
        have hv_eq :
            v = (v.take (m.1 * W) ++ xm m) ++ bm m ++ (zm m ++ v.drop ((m.1 + 1) * W)) := by
          conv_lhs => rw [hv_chunk m, hchunk_eq m]
          simp [List.append_assoc]
        have hlen1 : (v.take (m.1 * W) ++ xm m).length = sPos m := by
          simp [sPos, htake_len]
        have hlen2 : ((v.take (m.1 * W) ++ xm m) ++ bm m).length = ePos m := by
          rw [List.length_append, hlen1]
        refine ⟨?_, ?_, ?_, by simp only [ePos, sPos, Nat.add_mul, Nat.one_mul]; omega⟩
        · conv_lhs => rw [hv_eq]
          rw [List.append_assoc, ← hlen1, List.take_left]
        · conv_lhs => rw [hv_eq]
          rw [← hlen2, List.drop_left]
        · conv_lhs => rw [hv_eq]
          rw [List.append_assoc, ← hlen1, List.drop_left, List.take_left]
      let key (m : Fin N) : Key :=
        (List.foldl T.leftDFA.step behL (v.take (sPos m)),
          ⟨bm m, List.length_pos_of_ne_nil (hbm_ne m), hbm_le m⟩,
          List.foldl T.rightDFA.step retR (v.drop (ePos m)).reverse)
      obtain ⟨⟨behL₀, ⟨b₀, hb₀_pos, hb₀_le⟩, retR₀⟩, hcard⟩ := pigeonhole_fintype key
      let S := (Finset.univ.filter fun m : Fin N =>
        key m = (behL₀, ⟨b₀, hb₀_pos, hb₀_le⟩, retR₀)).sort (· ≤ ·)
      have hS_len : R' + 1 ≤ S.length := by simpa [S] using hcard
      have hS_sorted : S.Pairwise (· < ·) := by
        let F := Finset.univ.filter fun m : Fin N =>
          key m = (behL₀, ⟨b₀, hb₀_pos, hb₀_le⟩, retR₀)
        have hs := Finset.pairwise_sort F (· ≤ ·)
        have hnd := Finset.sort_nodup F (· ≤ ·)
        exact (List.pairwise_and_iff.2 ⟨hs, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
      have hS_lt : ∀ {a c : ℕ} (ha : a < S.length) (hc : c < S.length),
          a < c → S[a].1 < S[c].1 := by
        intro a c ha hc hac
        exact (List.pairwise_iff_getElem.1 hS_sorted) a c ha hc hac
      have hS_key : ∀ {a : ℕ} (ha : a < S.length),
          key S[a] = (behL₀, ⟨b₀, hb₀_pos, hb₀_le⟩, retR₀) := by
        intro a ha
        have hmem : S[a] ∈ Finset.univ.filter fun m : Fin N =>
            key m = (behL₀, ⟨b₀, hb₀_pos, hb₀_le⟩, retR₀) := by
          rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem ha
        exact (Finset.mem_filter.1 hmem).2
      have hS_bm : ∀ {a : ℕ} (ha : a < S.length), bm S[a] = b₀ := by
        intro a ha
        have := congrArg (fun k => k.2.1.1) (hS_key ha); exact this
      have hS_L : ∀ {a : ℕ} (ha : a < S.length),
          List.foldl T.leftDFA.step behL (v.take (sPos S[a])) = behL₀ := by
        intro a ha; exact congrArg Prod.fst (hS_key ha)
      have hS_R : ∀ {a : ℕ} (ha : a < S.length),
          List.foldl T.rightDFA.step retR (v.drop (ePos S[a])).reverse = retR₀ := by
        intro a ha; exact congrArg (fun k => k.2.2) (hS_key ha)
      let behL₁ := List.foldl T.leftDFA.step behL₀ b₀
      have hS_L1 : ∀ {a : ℕ} (ha : a < S.length),
          List.foldl T.leftDFA.step behL (v.take (ePos S[a])) = behL₁ := by
        intro a ha
        have hsp := hv_split S[a]
        have htake_e : v.take (ePos S[a]) = v.take (sPos S[a]) ++ b₀ := by
          have h1 : v.take (ePos S[a]) =
              v.take (sPos S[a]) ++ (v.drop (sPos S[a])).take (bm S[a]).length := by
            rw [← List.take_add]
          rw [h1, hsp.2.2.1, hS_bm ha]
        rw [htake_e, List.foldl_append, hS_L ha]
      let seg (p q : ℕ) : List Γ :=
        if hp : p < S.length then
          if hq : q < S.length then (v.drop (ePos S[p])).take (ePos S[q] - ePos S[p])
          else []
        else []
      have hePos_lt : ∀ {p q : ℕ} (hp : p < S.length) (hq : q < S.length),
          p < q → ePos S[p] ≤ sPos S[q] := by
        intro p q hp hq hpq
        have hlt := hS_lt hp hq hpq
        have h1 := (hv_split S[p]).2.2.2
        have h2 : (S[p].1 + 1) * W ≤ S[q].1 * W := Nat.mul_le_mul_right W hlt
        dsimp only [sPos]; omega
      have hseg_eq : ∀ {p q : ℕ} (hp : p < S.length) (hq : q < S.length), p < q →
          v = v.take (ePos S[p]) ++ seg p q ++ v.drop (ePos S[q]) ∧
          seg p q = (v.drop (ePos S[p])).take (sPos S[q] - ePos S[p]) ++ b₀ ∧
          (seg p q).length ≤ W' ∧
          List.foldl T.leftDFA.step behL₁ (seg p q) = behL₁ ∧
          List.foldl T.rightDFA.step retR₀ (seg p q).reverse = retR₀ := by
        intro p q hp hq hpq
        have hle1 : ePos S[p] ≤ sPos S[q] := hePos_lt hp hq hpq
        have hle_ep : ePos S[p] ≤ ePos S[q] := le_trans hle1 (Nat.le_add_right _ _)
        have hle2 : ePos S[q] ≤ W' := by
          have := (hv_split S[q]).2.2.2
          have hqlt : S[q].1 + 1 ≤ N := S[q].2
          exact le_trans this (Nat.mul_le_mul_right W hqlt)
        have hle3 : ePos S[q] ≤ v.length := le_trans hle2 hv
        have hseg_def : seg p q = (v.drop (ePos S[p])).take (ePos S[q] - ePos S[p]) := by
          simp [seg, hp, hq]
        have hv_pq : v = v.take (ePos S[p]) ++ seg p q ++ v.drop (ePos S[q]) := by
          rw [hseg_def]
          have h1 : v.take (ePos S[p]) ++ (v.drop (ePos S[p])).take (ePos S[q] - ePos S[p]) =
              v.take (ePos S[q]) := by
            rw [← List.take_add, Nat.add_sub_of_le hle_ep]
          rw [h1, List.take_append_drop]
        have hseg_end : seg p q = (v.drop (ePos S[p])).take (sPos S[q] - ePos S[p]) ++ b₀ := by
          rw [hseg_def, show ePos S[q] - ePos S[p] = (sPos S[q] - ePos S[p]) + (bm S[q]).length by
            change sPos S[q] + (bm S[q]).length - ePos S[p] = _; omega, List.take_add,
            List.drop_drop, Nat.add_sub_of_le hle1, (hv_split S[q]).2.2.1, hS_bm hq]
        have hseg_len : (seg p q).length ≤ W' := by
          rw [hseg_def, List.length_take]; exact le_trans (Nat.min_le_left _ _) (by omega)
        have hL_seg : List.foldl T.leftDFA.step behL₁ (seg p q) = behL₁ := by
          have h1 : v.take (ePos S[q]) = v.take (ePos S[p]) ++ seg p q := by
            rw [hseg_def, ← List.take_add, Nat.add_sub_of_le hle_ep]
          conv_rhs => rw [← hS_L1 hq, h1, List.foldl_append, hS_L1 hp]
        have hR_seg : List.foldl T.rightDFA.step retR₀ (seg p q).reverse = retR₀ := by
          have h1 : v.drop (ePos S[p]) = seg p q ++ v.drop (ePos S[q]) := by
            have := congrArg (List.drop (ePos S[p])) hv_pq
            rw [List.append_assoc, List.drop_left' (by
              simp [List.length_take]; omega)] at this
            exact this
          conv_rhs => rw [← hS_R hp, h1, List.reverse_append, List.foldl_append, hS_R hq]
        exact ⟨hv_pq, hseg_end, hseg_len, hL_seg, hR_seg⟩
      have hseg_append : ∀ {p q s : ℕ} (hp : p < S.length) (hq : q < S.length) (hs : s < S.length),
          p < q → q < s → seg p s = seg p q ++ seg q s := by
        intro p q s hp hq hs hpq hqs
        have hle_pq : ePos S[p] ≤ ePos S[q] := le_trans (hePos_lt hp hq hpq) (Nat.le_add_right _ _)
        have hle_qs : ePos S[q] ≤ ePos S[s] := le_trans (hePos_lt hq hs hqs) (Nat.le_add_right _ _)
        simp only [seg, hp, hq, hs, ↓reduceDIte]
        rw [show ePos S[s] - ePos S[p] = (ePos S[q] - ePos S[p]) + (ePos S[s] - ePos S[q]) by omega,
          List.take_add, List.drop_drop, Nat.add_sub_of_le hle_pq]
      let col (p q : ℕ) : { S : Skel (Option Q) // IsCopyless S } :=
        ⟨substSkel (wordSubst T behL₁ (seg p q) retR₀),
          isCopyless_wordSubst T behL₁ (seg p q) retR₀⟩
      obtain ⟨p, q, s, hpq, hqs, hsR, hcol1, hcol2⟩ := ramsey_triangle col
      have hpS : p < S.length := by omega
      have hqS : q < S.length := by omega
      have hsS : s < S.length := by omega
      obtain ⟨hv_pq, hseg_end, hseg_len, hL_seg, hR_seg⟩ := hseg_eq hpS hqS hpq
      obtain ⟨_, _, _, hL_qs, hR_qs⟩ := hseg_eq hqS hsS hqs
      have hseg_ne : seg p q ≠ [] := by
        rw [hseg_end]; intro hnil
        rw [List.append_eq_nil_iff] at hnil
        have := hb₀_pos; rw [hnil.2] at this; simp at this
      have hidem : compSkel (substSkel (wordSubst T behL₁ (seg p q) retR₀))
          (substSkel (wordSubst T behL₁ (seg p q) retR₀)) =
          substSkel (wordSubst T behL₁ (seg p q) retR₀) := by
        have h1 : substSkel (wordSubst T behL₁ (seg p q) retR₀) =
            substSkel (wordSubst T behL₁ (seg q s) retR₀) := congrArg Subtype.val hcol1
        have h2 : substSkel (wordSubst T behL₁ (seg p q) retR₀) =
            substSkel (wordSubst T behL₁ (seg p s) retR₀) := congrArg Subtype.val hcol2
        conv_rhs =>
          rw [h2, hseg_append hpS hqS hsS hpq hqs, wordSubst_append, hL_seg, hR_qs,
            substSkel_comp, ← h1]
      -- Factor `wordSubst T behL₁ (seg p q) retR₀` via the terminal copy of `b₀`:
      set rest := (v.drop (ePos S[p])).take (sPos S[q] - ePos S[p])
      have hL_rest : List.foldl T.leftDFA.step behL₁ rest = behL₀ := by
        have h1 : v.take (sPos S[q]) = v.take (ePos S[p]) ++ rest := by
          have hle1 := hePos_lt hpS hqS hpq
          rw [← List.take_add, Nat.add_sub_of_le hle1]
        rw [← hS_L hqS, h1, List.foldl_append, hS_L1 hpS]
      have hU_factor : wordSubst T behL₁ (seg p q) retR₀ =
          compSubst (wordSubst T behL₀ b₀ retR₀)
            (wordSubst T behL₁ rest (List.foldl T.rightDFA.step retR₀ b₀.reverse)) := by
        rw [hseg_end, wordSubst_append, hL_rest]
      have hS_factor : substSkel (wordSubst T behL₁ (seg p q) retR₀) =
          compSkel (substSkel (wordSubst T behL₀ b₀ retR₀))
            (substSkel (wordSubst T behL₁ rest (List.foldl T.rightDFA.step retR₀ b₀.reverse))) := by
        rw [hU_factor, substSkel_comp]
      have hlive_le : liveCount (substSkel (wordSubst T behL₁ (seg p q) retR₀)) ≤
          liveCount (substSkel (wordSubst T behL₀ b₀ retR₀)) := by
        rw [hS_factor]; exact liveCount_compSkel_le _ _
      have hlive_b₀ : liveCount (substSkel (wordSubst T behL₀ b₀ retR₀)) + d ≤
          Fintype.card (Option Q) := by
        have h1 := hbm_live S[p]
        have hsp := hv_split S[p]
        have hLx : List.foldl T.leftDFA.step (List.foldl T.leftDFA.step behL (v.take (S[p].1 * W)))
            (xm S[p]) = behL₀ := by
          rw [← List.foldl_append, ← hsp.1, hS_L hpS]
        have hRz : List.foldl T.rightDFA.step
            (List.foldl T.rightDFA.step retR (v.drop ((S[p].1 + 1) * W)).reverse)
            (zm S[p]).reverse = retR₀ := by
          rw [← List.foldl_append, ← List.reverse_append, ← hsp.2.1, hS_R hpS]
        rw [hLx, hRz, hS_bm hpS] at h1
        exact h1
      by_cases heq_live : liveCount (substSkel (wordSubst T behL₁ (seg p q) retR₀)) =
          liveCount (substSkel (wordSubst T behL₀ b₀ retR₀))
      · refine Or.inl ?_
        have htake_e : v.take (ePos S[p]) = v.take (sPos S[p]) ++ b₀ := by
          have h1 : v.take (ePos S[p]) =
              v.take (sPos S[p]) ++ (v.drop (sPos S[p])).take (bm S[p]).length := by
            rw [← List.take_add]
          rw [h1, (hv_split S[p]).2.2.1, hS_bm hpS]
        refine ⟨v.take (sPos S[p]), b₀, seg p q, v.drop (ePos S[q]), ?_, hseg_ne, hseg_len, ?_⟩
        · conv_lhs => rw [hv_pq, htake_e]
        · dsimp only
          rw [hS_L hpS, hS_R hqS]
          refine ⟨hL_seg, hR_seg, hidem, fun r hr0 vals => ?_⟩
          have hb_nil : substSkel (wordSubst T behL₀ b₀ retR₀) r = [] := by
            rw [hS_factor] at hr0 heq_live
            exact (dead_iff_of_liveCount_eq heq_live r).1 hr0
          have hUr : wordSubst T behL₁ (seg p q) retR₀ r = wordSubst T behL₀ b₀ retR₀ r := by
            rw [hU_factor]; exact compSubst_eq_of_skel_nil _ _ hb_nil
          rw [hUr, evalSubst_eq]
          exact evalSymWord_eq_of_skel_nil hb_nil _ _
      · refine Or.inr ⟨v.take (ePos S[p]), seg p q, v.drop (ePos S[q]), hv_pq, hseg_ne,
          hseg_len, ?_⟩
        rw [hS_L1 hpS, hS_R hqS]
        omega

private theorem exists_goodPump [Fintype Q] [DecidableEq Q] [Finite Γ] (T : TwoWayDFT Q Γ Δ) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ (behL : TwoWayDFT.LeftBehavior Q) (v : List Γ)
      (retR : TwoWayDFT.RightBehavior Q), W ≤ v.length →
      GoodPump T behL v retR W := by
  obtain ⟨W, hWpos, hW⟩ := exists_goodPump_or_low_live T (Fintype.card (Option Q) + 1)
  refine ⟨W, hWpos, fun behL v retR hv => (hW behL v retR hv).resolve_right ?_⟩
  rintro ⟨_, _, _, _, _, _, hbad⟩
  omega

end RankInduction

/-! ## Rozoy's pumping lemma (`lem:2dftoutpump`) -/

/-- Rozoy's pumping lemma (`lem:2dftoutpump` in `main.tex`, Rozoy 1986 §4.1):
for every regular image `L ⊆ Δ*`, there exist `k, K : ℕ` such that every word `w ∈ L` of length
`|w| ≥ K` decomposes as `w = u₀ v₁ u₁ ⋯ u_{k-1} v_k u_k` with at least one `v_i ≠ []`, every
`|v_i| ≤ K`, and `u₀ v₁^n u₁ ⋯ u_{k-1} v_k^n u_k ∈ L` for all `n : ℕ`. -/
theorem regular_image_pumping {Δ : Type*} {L : Set (List Δ)} (hL : IsRegularImage L) :
    ∃ k K : ℕ, ∀ w ∈ L, K ≤ w.length →
      ∃ (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ),
        w = pumpWord u v 1 ∧
        (∃ i : Fin k, v i ≠ []) ∧
        (∀ i : Fin k, (v i).length ≤ K) ∧
        ∀ n : ℕ, pumpWord u v n ∈ L := by
  classical
  rcases hL with ⟨Γ, _, f, ⟨Q, _, T, htot, hf_eq⟩, hrange⟩
  obtain ⟨W, hWpos, hW⟩ := exists_goodPump T
  let C := Fintype.card Q * T.maxOutLen
  let k := 2 * Fintype.card (Option Q)
  let K := C * W + 1
  refine ⟨k, K, fun w hw hlen => ?_⟩
  have hex_pre : ∃ len : ℕ, ∃ s : List Γ, s.length = len ∧ T.eval s = w := by
    rw [← hrange] at hw
    rcases hw with ⟨s, hs⟩
    exact ⟨s.length, s, rfl, (hf_eq s).trans hs⟩
  let minLen := Nat.find hex_pre
  obtain ⟨s, hs_len, hs_eval⟩ := Nat.find_spec hex_pre
  have hs_min : ∀ s' : List Γ, s'.length < s.length → T.eval s' ≠ w := by
    intro s' hlt heq
    exact Nat.find_min hex_pre (by omega : s'.length < minLen) ⟨s', rfl, heq⟩
  have hs_ge_W : W ≤ s.length := by
    have hbound : w.length ≤ C * s.length := by
      rw [← hs_eval]; exact T.eval_length_le s (htot s)
    by_contra hlt
    have h1 : C * s.length ≤ C * W := Nat.mul_le_mul_left C (by omega)
    omega
  obtain ⟨x, b, y, z, hs_eq, hy_ne, hy_le, hL_y, hR_y, hidem, hdead⟩ :=
    hW T.leftDFA.start s T.rightDFA.start hs_ge_W
  let behL_x := List.foldl T.leftDFA.step T.leftDFA.start x
  let behL_xb := List.foldl T.leftDFA.step behL_x b
  let retR_z := List.foldl T.rightDFA.step T.rightDFA.start z.reverse
  let U_b := wordSubst T behL_x b retR_z
  let U_y := wordSubst T behL_xb y retR_z
  let U_z := wordSubst T behL_xb z T.rightDFA.start
  let vals_x := evalSubst (wordSubst T T.leftDFA.start x
    (List.foldl T.rightDFA.step retR_z b.reverse)) (fun _ => [])
  let vals_xb := evalSubst U_b vals_x
  let t_fin : List (Δ ⊕ Option Q) :=
    (finalWord T (List.foldl T.leftDFA.step behL_xb z)).flatMap fun
      | .inl c => [.inl c]
      | .inr r => U_z r
  have hcopy_y : IsCopyless (substSkel U_y) := isCopyless_wordSubst T behL_xb y retR_z
  have hcopy_z : IsCopyless (substSkel U_z) := isCopyless_wordSubst T behL_xb z T.rightDFA.start
  have ht_nd : (t_fin.filterMap (Sum.elim (fun _ => none) some)).Nodup := by
    have hact_nd : (activeRegs (List.foldl T.leftDFA.step behL_xb z) T.rightDFA.start).Nodup := by
      have hfull_L : T.leftDFA.run s = List.foldl T.leftDFA.step behL_xb z := by
        rw [hs_eq, SimpleDFA.run_eq_foldl, List.foldl_append, List.foldl_append,
          List.foldl_append, hL_y]
      rw [← hfull_L]
      exact activeRegs_nodup_of_total T htot s
    have hflt_eq : (t_fin.filterMap (Sum.elim (fun _ => none) some)) =
        (activeRegs (List.foldl T.leftDFA.step behL_xb z) T.rightDFA.start).flatMap
          (substSkel U_z) := by
      simp only [t_fin, finalWord_eq]
      rw [List.flatMap_map, List.filterMap_flatMap]
      refine List.flatMap_congr fun a _ => ?_
      simp only [substSkel_eq]
      exact List.filterMap_congr fun x _ => by cases x <;> rfl
    rw [hflt_eq, List.nodup_flatMap]
    refine ⟨fun r _ => hcopy_z.1 r, hact_nd.imp fun {a b} hab =>
      List.disjoint_left.2 fun r hra hrb => hab (hcopy_z.2 a b r hra hrb)⟩
  obtain ⟨α, β, _, hiter⟩ := copyless_idempotent_iter U_y vals_xb hcopy_y hidem
    (fun r hr => hdead r hr vals_x)
  obtain ⟨u, v, hpump_eq⟩ := evalSymWord_iter_eq_pumpWord t_fin α β vals_xb
    (by
      rw [show (t_fin.filterMap _) = t_fin.filterMap (Sum.elim (fun _ => none) some) from
        List.filterMap_congr fun x _ => by cases x <;> rfl]
      exact ht_nd)
  have hL_rep : ∀ n, List.foldl T.leftDFA.step behL_xb (List.replicate n y).flatten = behL_xb := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn => rw [List.replicate_succ, List.flatten_cons, List.foldl_append, hL_y, ihn]
  have hR_rep : ∀ n,
      List.foldl T.rightDFA.step retR_z (List.replicate n y).flatten.reverse = retR_z := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn =>
      rw [List.replicate_succ, List.flatten_cons, List.reverse_append, List.foldl_append,
        ihn, hR_y]
  have heval_pump : ∀ n : ℕ,
      T.eval (x ++ b ++ (List.replicate n y).flatten ++ z) = pumpWord u v n := by
    intro n
    rw [← hpump_eq n, ← eval_eq_wordSubst T htot]
    have hiter_fn : (evalSubst U_y)^[n] vals_xb = fun r =>
        (List.replicate n (α r)).flatten ++ vals_xb r ++ (List.replicate n (β r)).flatten :=
      funext (hiter n)
    rw [← hiter_fn]
    have hrun_full : T.leftDFA.run (x ++ b ++ (List.replicate n y).flatten ++ z) =
        List.foldl T.leftDFA.step behL_xb z := by
      rw [SimpleDFA.run_eq_foldl, List.foldl_append, List.foldl_append, List.foldl_append, hL_rep n]
    rw [hrun_full, wordSubst_append, wordSubst_append, wordSubst_append]
    simp only [List.foldl_append]
    change evalSymWord (finalWord T (List.foldl T.leftDFA.step behL_xb z))
        (evalSubst (compSubst (wordSubst T (List.foldl T.leftDFA.step behL_xb
            (List.replicate n y).flatten) z T.rightDFA.start)
          (compSubst (wordSubst T behL_xb (List.replicate n y).flatten retR_z)
            (compSubst (wordSubst T behL_x b
                (List.foldl T.rightDFA.step retR_z (List.replicate n y).flatten.reverse))
              (wordSubst T T.leftDFA.start x
                (List.foldl T.rightDFA.step
                  (List.foldl T.rightDFA.step retR_z (List.replicate n y).flatten.reverse)
                  b.reverse))))) (fun _ => [])) = _
    rw [hL_rep n, hR_rep n, evalSubst_comp, evalSubst_comp, evalSubst_comp,
      wordSubst_replicate T behL_xb y retR_z hL_y hR_y n vals_xb]
    have hfin_eval : ∀ (t : List (Δ ⊕ Option Q)) (vs : Option Q → List Δ),
        evalSymWord t (evalSubst U_z vs) =
          evalSymWord (t.flatMap fun | .inl c => [.inl c] | .inr r => U_z r) vs := by
      intro t vs
      induction t with
      | nil => rfl
      | cons a as iha =>
        cases a with
        | inl c =>
          rw [List.flatMap_cons, evalSymWord_eq_flatMap, evalSymWord_eq_flatMap,
            List.flatMap_cons, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil]
          exact congrArg (c :: ·) iha
        | inr r =>
          rw [List.flatMap_cons, evalSymWord_eq_flatMap, evalSymWord_eq_flatMap,
            List.flatMap_cons, List.flatMap_append]
          exact congrArg (evalSubst U_z vs r ++ ·) iha
    exact hfin_eval (finalWord T (List.foldl T.leftDFA.step behL_xb z)) _
  have hw_eq : w = pumpWord u v 1 := by
    rw [← hs_eval, ← heval_pump 1]
    simp [hs_eq]
  have hv_ne : ∃ i : Fin k, v i ≠ [] := by
    by_contra hall
    push Not at hall
    have h01 : pumpWord u v 0 = pumpWord u v 1 := pumpWord_eq_of_v_nil u v hall 0 1
    rw [← heval_pump 0, ← hw_eq] at h01
    have hlt : (x ++ b ++ (List.replicate 0 y).flatten ++ z).length < s.length := by
      rw [hs_eq]; simp only [List.replicate_zero, List.flatten_nil, List.append_nil,
        List.length_append]
      have := List.length_pos_of_ne_nil hy_ne; omega
    exact hs_min _ hlt h01
  have hv_le : ∀ i : Fin k, (v i).length ≤ K := by
    have hsum_le : ∑ i : Fin k, (v i).length ≤ C * y.length := by
      let B := C * (x.length + b.length + z.length)
      let n := B + 1
      have hlen_n := T.eval_length_le (x ++ b ++ (List.replicate n y).flatten ++ z) (htot _)
      rw [heval_pump n, pumpWord_length] at hlen_n
      have hrep_len : (x ++ b ++ (List.replicate n y).flatten ++ z).length =
          (x.length + b.length + z.length) + n * y.length := by
        simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
          smul_eq_mul]; omega
      rw [hrep_len, Nat.mul_add] at hlen_n
      have hmul_assoc : C * (n * y.length) = n * (C * y.length) := by ring
      change ∑ i : Fin (k + 1), (u i).length + n * ∑ i : Fin k, (v i).length ≤
        C * (x.length + b.length + z.length) + C * (n * y.length) at hlen_n
      rw [hmul_assoc] at hlen_n
      have hbound : n * (∑ i : Fin k, (v i).length) ≤ B + n * (C * y.length) := by
        dsimp only [B]; omega
      by_contra hgt
      have hge : C * y.length + 1 ≤ ∑ i : Fin k, (v i).length := by omega
      have h1 : n * (C * y.length + 1) ≤ n * (∑ i : Fin k, (v i).length) :=
        Nat.mul_le_mul_left n hge
      rw [Nat.mul_add, Nat.mul_one] at h1
      dsimp only [n] at h1 hbound; omega
    intro i
    have hsingle : (v i).length ≤ ∑ j : Fin k, (v j).length :=
      Finset.single_le_sum (f := fun j : Fin k => (v j).length)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hCW : C * y.length ≤ C * W := Nat.mul_le_mul_left C hy_le
    dsimp only [K]; omega
  refine ⟨u, v, hw_eq, hv_ne, hv_le, fun n => ?_⟩
  rw [← hrange]
  exact ⟨x ++ b ++ (List.replicate n y).flatten ++ z, by rw [← hf_eq, heval_pump n]⟩

end Papers.arxiv_2301_09234
