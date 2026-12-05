module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19314.Defs

import Papers.arxiv_2310_19314.CountableMinimax
import Papers.arxiv_2310_19314.CountableExamples
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

/-!
# Characterization of Totally Minimax Win-Lose Games

This module formalizes Section 3 of Ron Holzman, *"The minimax property in infinite two-person
win-lose games"* (`arXiv:2310.19314v1`), characterizing totally minimax games via absence of
larger number game (LNG) subgames and deriving explicit row/column counting criteria.

## Main declarations

- `WinLoseGame.Arxiv231019314.hasMinimaxProperty_of_isLNGFree`: every nonempty LNG-free
  win-lose game (over arbitrary strategy sets $S, T$) satisfies the minimax property.
- `WinLoseGame.Arxiv231019314.isTotallyMinimax_iff_isLNGFree`: a win-lose game $G = (S, T, \pi)$
  is totally minimax if and only if $G$ is LNG-free.
- `WinLoseGame.Arxiv231019314.isTotallyMinimax_of_counting_conditions`: any of the four row/column
  finiteness or boundedness conditions on $0$- or $1$-entries implies that $G$ is totally minimax.

## Source correspondence

- `\label{thm:31}`:
  `WinLoseGame.Arxiv231019314.isTotallyMinimax_iff_isLNGFree`,
  `WinLoseGame.Arxiv231019314.hasMinimaxProperty_of_isLNGFree`.
- `\label{cor:32}`: `WinLoseGame.Arxiv231019314.isTotallyMinimax_of_counting_conditions`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal Topology
open Filter MeasureTheory Set TopologicalSpace

namespace WinLoseGame.Arxiv231019314

/-! ### 1. Rational finitely-supported strategy enumeration and Step 1 approximation -/

section CountableCase

private lemma bddBelow_range_mixedPayoff_right_tm {S T : Type*} (G : Game S T) (p : PMF S) :
    BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩

private lemma bddAbove_range_mixedPayoff_left_tm {S T : Type*} (G : Game S T) (q : PMF T) :
    BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩

private lemma bddAbove_range_inf_tm {S T : Type*} [Nonempty T] (G : Game S T) :
    BddAbove (Set.range fun p : PMF S ↦
      sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right_tm G p)
    ⟨pure (Classical.arbitrary T), rfl⟩).trans (G.mixedPayoff_le_one _ _)

private lemma bddBelow_range_sup_tm {S T : Type*} [Nonempty S] (G : Game S T) :
    BddBelow (Set.range fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans
    (le_csSup (bddAbove_range_mixedPayoff_left_tm G q) ⟨pure (Classical.arbitrary S), rfl⟩)

private lemma pmf_summable_toReal_tm {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_tm {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma mixedPayoff_eq_sum_of_finset_right_tm {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) (F : Finset T) (hq : ∀ t ∉ F, q t = 0) :
    G.mixedPayoff p q = ∑ t ∈ F, (q t).toReal * G.mixedPayoff p (pure t) := by
  rw [G.mixedPayoff_eq_tsum_right]
  refine tsum_eq_sum (s := F) fun t ht ↦ ?_
  simp [hq t ht]

private lemma mixedPayoff_ge_of_forall_pure_right_tm {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ t : T, c ≤ G.mixedPayoff p (pure t)) :
    c ≤ G.mixedPayoff p q := by
  rw [G.mixedPayoff_eq_tsum_right]
  have hsum1 : Summable fun t : T ↦ (q t).toReal * c :=
    (pmf_summable_toReal_tm q).mul_right c
  have hsum2 : Summable fun t : T ↦ (q t).toReal * G.mixedPayoff p (pure t) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg p (pure t)))
      (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one p (pure t)))
      (pmf_summable_toReal_tm q)
  calc c = 1 * c := (one_mul c).symm
    _ = (∑' t : T, (q t).toReal) * c := by rw [pmf_tsum_toReal_tm]
    _ = ∑' t : T, (q t).toReal * c := tsum_mul_right.symm
    _ ≤ ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) :=
        hsum1.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hc t) ENNReal.toReal_nonneg) hsum2

private lemma mixedPayoff_le_of_forall_pure_left_tm {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ s : S, G.mixedPayoff (pure s) q ≤ c) :
    G.mixedPayoff p q ≤ c := by
  rw [G.mixedPayoff_eq_tsum_left]
  have hsum1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (pure s) q))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (pure s) q))
      (pmf_summable_toReal_tm p)
  have hsum2 : Summable fun s : S ↦ (p s).toReal * c :=
    (pmf_summable_toReal_tm p).mul_right c
  calc ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q
      ≤ ∑' s : S, (p s).toReal * c :=
        hsum1.tsum_le_tsum (fun s ↦ mul_le_mul_of_nonneg_left (hc s) ENNReal.toReal_nonneg) hsum2
    _ = (∑' s : S, (p s).toReal) * c := tsum_mul_right
    _ = 1 * c := by rw [pmf_tsum_toReal_tm]
    _ = c := one_mul c

private lemma list_filter_decide_eq_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) (s : α) :
    l.filter (fun u ↦ decide (u = s)) = if s ∈ l then [s] else [] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.filter_cons]
    by_cases has : a = s
    · subst has
      have hnot : t.filter (fun u ↦ decide (u = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu hdec
        exact hnodup.1 ((of_decide_eq_true hdec) ▸ hu)
      simp [hnot]
    · simp [has, Ne.symm has, ih hnodup.2]

private noncomputable def pmfOfRatList {S : Type*} [Nonempty S] [DecidableEq S]
    (l : List (S × ℚ)) : PMF S :=
  let A : Finset S := (l.map Prod.fst).toFinset
  let r : S → ℚ := fun s ↦ ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum
  if h : (∀ s ∈ A, 0 ≤ r s) ∧ ∑ s ∈ A, r s = 1 then
    PMF.ofFinset (fun s ↦ ENNReal.ofReal ((r s : ℝ))) A
      (by
        have hr_real : ∑ s ∈ A, ((r s : ℝ)) = 1 := by exact_mod_cast h.2
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs ↦ Rat.cast_nonneg.mpr (h.1 s hs)),
          hr_real, ENNReal.ofReal_one])
      (by
        intro s hs
        have hnil : l.filter (fun x ↦ decide (x.1 = s)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hdec
          apply hs
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨x, hx, of_decide_eq_true hdec⟩
        simp [r, hnil])
  else
    pure (Classical.arbitrary S)

private lemma pmfOfRatList_spec {S : Type*} [Nonempty S] [DecidableEq S]
    (p : PMF S) (A : Finset S) (r : S → ℚ)
    (hr_supp : ∀ s ∉ A, r s = 0)
    (hr_nonneg : ∀ s : S, 0 ≤ r s) (hr_sum : ∑ s ∈ A, r s = 1)
    (hp_eq : ∀ s : S, p s = ENNReal.ofReal ((r s : ℝ))) :
    pmfOfRatList (A.toList.map (fun s ↦ (s, r s))) = p := by
  let l : List (S × ℚ) := A.toList.map (fun s ↦ (s, r s))
  have hA : (l.map Prod.fst).toFinset = A := by
    have hmap : l.map Prod.fst = A.toList := by simp [l, Function.comp_def]
    rw [hmap, Finset.toList_toFinset]
  have hr : ∀ s : S, ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum = r s := by
    intro s
    have hfilt : (l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd =
        (A.toList.filter (fun u ↦ decide (u = s))).map r := by
      simp [l, List.filter_map, Function.comp_def]
    rw [hfilt, list_filter_decide_eq_nodup A.nodup_toList s]
    by_cases hs : s ∈ A
    · have hsl : s ∈ A.toList := Finset.mem_toList.mpr hs
      simp [hsl]
    · have hsl : s ∉ A.toList := by simpa using hs
      simp [hsl, hr_supp s hs]
  have hcond : (∀ s ∈ (l.map Prod.fst).toFinset,
      0 ≤ ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum) ∧
      ∑ s ∈ (l.map Prod.fst).toFinset,
        ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum = 1 := by
    refine ⟨fun s _ ↦ ?_, ?_⟩
    · rw [hr s]
      exact hr_nonneg s
    · rw [hA]
      calc ∑ s ∈ A, ((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum
          = ∑ s ∈ A, r s := Finset.sum_congr rfl fun s _ ↦ hr s
        _ = 1 := hr_sum
  dsimp only [pmfOfRatList]
  split_ifs with hcond'
  · ext s
    change ENNReal.ofReal ((((l.filter (fun x ↦ decide (x.1 = s))).map Prod.snd).sum : ℝ)) = p s
    rw [hr s, hp_eq s]
  · exact absurd hcond hcond'

private lemma closure_step1_approx {S T : Type*} [Countable S] [Countable T]
    (G : Game S T) (hLNG : G.IsLNGFree)
    {z : T → Fin 2} (hz : z ∈ closure (Set.range fun s : S ↦ fun t : T ↦ G.payoff s t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : PMF S) (A : Finset S) (r : S → ℚ),
      (∀ s ∉ A, p s = 0) ∧
      (∀ s ∉ A, r s = 0) ∧
      (∀ s : S, 0 ≤ r s) ∧
      (∑ s ∈ A, r s = 1) ∧
      (∀ s : S, p s = ENNReal.ofReal ((r s : ℝ))) ∧
      (∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff p (pure t)) := by
  classical
  let rowVec : S → (T → Fin 2) := fun s t ↦ G.payoff s t
  obtain ⟨u, hu_range, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  choose sSeq hsSeq using hu_range
  have hlim : Tendsto (fun n : ℕ ↦ rowVec (sSeq n)) atTop (𝓝 z) := by
    have heq : (fun n : ℕ ↦ rowVec (sSeq n)) = u := funext hsSeq
    rwa [heq]
  have hpt : ∀ t : T, ∀ᶠ n : ℕ in atTop, G.payoff (sSeq n) t = z t := by
    intro t
    have ht := (tendsto_pi_nhds.mp hlim) t
    rwa [nhds_discrete, tendsto_pure] at ht
  let S' : Set S := Set.range sSeq
  let T' : Set T := {t : T | z t = 1}
  have hS'_ne : S'.Nonempty := ⟨sSeq 0, ⟨0, rfl⟩⟩
  have h0_ex : ∃ p₀ : PMF S, ∀ t : T, z t = 1 → 1 - ε / 2 ≤ G.mixedPayoff p₀ (pure t) := by
    by_cases hwin : ∃ s₀ : S', ∀ t : T', G.payoff s₀.1 t.1 = 1
    · obtain ⟨s₀, hs₀⟩ := hwin
      refine ⟨pure s₀.1, fun t ht ↦ ?_⟩
      rw [G.mixedPayoff_pure_pure, hs₀ ⟨t, ht⟩]
      simp only [Fin.val_one, Nat.cast_one]
      linarith
    · have hT'_inf : T'.Infinite := by
        intro hT'_fin
        have : Finite T' := hT'_fin.to_subtype
        have hev : ∀ᶠ n : ℕ in atTop, ∀ t : T', G.payoff (sSeq n) t.1 = 1 :=
          Filter.eventually_all.mpr fun t ↦ by
            filter_upwards [hpt t.1] with n hn
            exact hn.trans t.2
        obtain ⟨N, hN⟩ := hev.exists
        exact hwin ⟨⟨sSeq N, ⟨N, rfl⟩⟩, hN⟩
      have hS'_inf : S'.Infinite := by
        intro hS'_fin
        have : Finite S' := hS'_fin.to_subtype
        obtain ⟨s₀, hs₀_inf⟩ :=
          Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨sSeq n, ⟨n, rfl⟩⟩ : S'))
        have hs₀_set_inf : ((fun n : ℕ ↦ (⟨sSeq n, ⟨n, rfl⟩⟩ : S')) ⁻¹' {s₀}).Infinite :=
          Set.infinite_coe_iff.mp hs₀_inf
        refine hwin ⟨s₀, fun t ↦ ?_⟩
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpt t.1)
        have hnot_sub : ¬ ({n : ℕ | (⟨sSeq n, ⟨n, rfl⟩⟩ : S') = s₀} ⊆
            (Finset.range N : Set ℕ)) :=
          fun hsub ↦ hs₀_set_inf ((Finset.range N).finite_toSet.subset hsub)
        obtain ⟨n, hn_fib, hn_not_lt⟩ := Set.not_subset.mp hnot_sub
        have hn_ge : N ≤ n := not_lt.mp (by simpa using hn_not_lt)
        have hsn : sSeq n = s₀.1 := congrArg Subtype.val hn_fib
        rw [← hsn]
        exact (hN n hn_ge).trans t.2
      have : Nonempty S' := hS'_ne.to_subtype
      have : Nonempty T' := hT'_inf.nonempty.to_subtype
      have : Infinite S' := hS'_inf.to_subtype
      have : Infinite T' := hT'_inf.to_subtype
      have : Countable S' := inferInstance
      have : Countable T' := inferInstance
      let G' : Game S' T' := G.subgame S' T'
      have hcol_fin : ∀ t : T', (G'.colLoseSet t).Finite := by
        intro t
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpt t.1)
        refine (((Finset.range N).finite_toSet.image sSeq).preimage
          Subtype.val_injective.injOn).subset ?_
        intro s hs
        rw [G'.mem_colLoseSet_iff, Game.subgame_payoff] at hs
        obtain ⟨n, hsn⟩ := s.2
        refine ⟨n, ?_, hsn⟩
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        have h1 : G.payoff (sSeq n) t.1 = 1 := (hN n (not_lt.mp hge)).trans t.2
        rw [hsn, hs] at h1
        exact absurd h1 (by decide)
      obtain ⟨hl1, _, _, _⟩ :=
        minimax_eq_one_of_finite_colLoseSet G' hcol_fin (Game.IsLNGFree.subgame G hLNG S' T')
      have hlt : 1 - ε / 2 < G'.lowerValue := by
        rw [hl1]
        linarith
      rw [Game.lowerValue_def] at hlt
      obtain ⟨_, ⟨p', rfl⟩, hp'_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
      refine ⟨p'.map Subtype.val, fun t ht ↦ ?_⟩
      have hle_inf : sInf (Set.range fun q' : PMF T' ↦ G'.mixedPayoff p' q') ≤
          G'.mixedPayoff p' (pure ⟨t, ht⟩) :=
        csInf_le ⟨0, by rintro _ ⟨q', rfl⟩; exact G'.mixedPayoff_nonneg p' q'⟩ ⟨pure ⟨t, ht⟩, rfl⟩
      have heq_pay :
          G'.mixedPayoff p' (pure ⟨t, ht⟩) = G.mixedPayoff (p'.map Subtype.val) (pure t) := by
        rw [Game.subgame_mixedPayoff]
        change G.mixedPayoff (p'.map Subtype.val) ((PMF.pure ⟨t, ht⟩).bind (pure ∘ Subtype.val)) = _
        rw [PMF.pure_bind]
        rfl
      linarith
  obtain ⟨p₀, hp₀⟩ := h0_ex
  obtain ⟨p, A, r, hp_supp, hr_supp, hr_nonneg, hr_sum, hp_eq, happrox⟩ :=
    exists_rat_finset_pmf_approx G p₀ (half_pos hε)
  refine ⟨p, A, r, hp_supp, hr_supp, hr_nonneg, hr_sum, hp_eq, fun t ht ↦ ?_⟩
  have h1 := hp₀ t ht
  have h2 := (abs_le.mp (happrox (pure t))).2
  linarith

private lemma hasMinimaxProperty_of_isLNGFree_countable {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T) (hLNG : G.IsLNGFree) :
    G.HasMinimaxProperty := by
  classical
  let rowVec : S → (T → Fin 2) := fun s t ↦ G.payoff s t
  let K : Set (T → Fin 2) := closure (Set.range rowVec)
  have hK_closed : IsClosed K := isClosed_closure
  obtain ⟨enumT, henumT⟩ := exists_surjective_nat T
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image enumT
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := fun n ↦
    ⟨enumT 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have hF_sub : ∀ n : ℕ, F n ⊆ F (n + 1) := fun n ↦
    Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1)))
  have hstep : ∀ n : ℕ,
      ∃ (vn : ℝ) (pn : PMF S) (qn : PMF T),
        0 ≤ vn ∧ vn ≤ 1 ∧
        (∀ t ∉ F n, qn t = 0) ∧
        (∀ t ∈ F n, vn ≤ G.mixedPayoff pn (pure t)) ∧
        (∀ s : S, G.mixedPayoff (pure s) qn ≤ vn) := by
    intro n
    obtain ⟨vn, pn, qn, hv0, hv1, _, hqF, hcol, hrow⟩ :=
      exists_finset_saddle_right G (F n) (hF_ne n)
    exact ⟨vn, pn, qn, hv0, hv1, hqF, hcol, hrow⟩
  choose vn pn qn hvn0 hvn1 hqnF hpn_col hqn_row using hstep
  have hanti : Antitone vn := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 : vn (n + 1) ≤ G.mixedPayoff (pn (n + 1)) (qn n) := by
      rw [mixedPayoff_eq_sum_of_finset_right_tm G (pn (n + 1)) (qn n) (F n) (hqnF n)]
      calc vn (n + 1)
          = (∑ t ∈ F n, (qn n t).toReal) * vn (n + 1) := by
            have htot_eq : (∑' t : T, (qn n t).toReal) = ∑ t ∈ F n, (qn n t).toReal :=
              tsum_eq_sum fun t ht ↦ by simp [hqnF n t ht]
            have htot : ∑ t ∈ F n, (qn n t).toReal = 1 := by
              rw [← htot_eq, pmf_tsum_toReal_tm]
            rw [htot, one_mul]
        _ = ∑ t ∈ F n, (qn n t).toReal * vn (n + 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ F n, (qn n t).toReal * G.mixedPayoff (pn (n + 1)) (pure t) :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (hpn_col (n + 1) t (hF_sub n ht)) ENNReal.toReal_nonneg
    have h2 : G.mixedPayoff (pn (n + 1)) (qn n) ≤ vn n :=
      mixedPayoff_le_of_forall_pure_left_tm G (pn (n + 1)) (qn n) (hqn_row n)
    exact h1.trans h2
  let v : ℝ := ⨅ n : ℕ, vn n
  have hbdd : BddBelow (Set.range vn) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hvn0 n⟩
  have hv_le : ∀ n : ℕ, v ≤ vn n := fun n ↦ ciInf_le hbdd n
  have hupper_le : G.upperValue ≤ v := by
    refine le_ciInf fun n ↦ ?_
    rw [G.upperValue_def]
    refine (csInf_le (bddBelow_range_sup_tm G) ⟨qn n, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact mixedPayoff_le_of_forall_pure_left_tm G p (qn n) (hqn_row n)
  obtain ⟨enumL, henumL⟩ := exists_surjective_nat (List (S × ℚ))
  let f : ℕ → PMF S := fun i ↦ pmfOfRatList (enumL i)
  have hv_le_lower : v ≤ G.lowerValue := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hε_le_half : ε ≤ δ / 2 := min_le_left _ _
    obtain ⟨p_ε, hp_ε⟩ := exists_prokhorov_mixed_strategy G hK_closed pn
      (fun _ s _ ↦ subset_closure ⟨s, rfl⟩)
      (fun t ↦ by
        obtain ⟨k, hk⟩ := henumT t
        refine ⟨k, fun n hn ↦ (hv_le n).trans (hpn_col n t ?_)⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hk⟩)
      hε_le_one f
      (fun z hzK ↦ by
        obtain ⟨p, A, r, _, hr_supp, hr_nonneg, hr_sum, hp_eq, hgood⟩ :=
          closure_step1_approx G hLNG hzK hε_pos
        obtain ⟨i, hi⟩ := henumL (A.toList.map (fun s ↦ (s, r s)))
        refine ⟨i, fun t hzt ↦ ?_⟩
        have hfi : f i = p := by
          simp only [f, hi]
          exact pmfOfRatList_spec p A r hr_supp hr_nonneg hr_sum hp_eq
        rw [hfi]
        exact hgood t hzt)
    have hp_all : ∀ q : PMF T, v * (1 - ε) ≤ G.mixedPayoff p_ε q :=
      fun q ↦ mixedPayoff_ge_of_forall_pure_right_tm G p_ε q hp_ε
    have hlow_ge : v * (1 - ε) ≤ G.lowerValue := by
      rw [G.lowerValue_def]
      refine le_trans ?_ (le_csSup (bddAbove_range_inf_tm G) ⟨p_ε, rfl⟩)
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      exact hp_all q
    have hv_le_one : v ≤ 1 := (hv_le 0).trans (hvn1 0)
    have hv_diff : v ≤ v * (1 - ε) + ε := by nlinarith
    linarith
  rw [G.hasMinimaxProperty_def]
  exact le_antisymm G.lowerValue_le_upperValue (hupper_le.trans hv_le_lower)

end CountableCase

/-! ### 2. Reduction from arbitrary strategy sets to countable subgames (Theorem 3.1) -/

section GeneralCase

private structure StepState {S T : Type*} (G : Game S T) where
  p : PMF S
  q : PMF T
  A : Finset S
  B : Finset T
  hp_supp : ∀ s ∉ A, p s = 0
  hq_supp : ∀ t ∉ B, q t = 0
  hA_ne : A.Nonempty
  hB_ne : B.Nonempty

private lemma finset_support_nonempty_of_pmf {α : Type*} (p : PMF α) (A : Finset α)
    (hp : ∀ a ∉ A, p a = 0) : A.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ a : α, p a = 0 := fun a ↦ hp a (by simp [hemp])
  have hsum := p.tsum_coe
  simp_rw [h0, tsum_zero] at hsum
  exact zero_ne_one hsum

private noncomputable def restrictPMF {α : Type*} (p : PMF α) (U : Set α)
    (hsupp : ∀ a : α, p a ≠ 0 → a ∈ U) : PMF U :=
  ⟨fun x : U ↦ p x.1,
    (hasSum_subtype_iff_of_support_subset (f := fun a : α ↦ p a)
      (fun a ha ↦ hsupp a ha)).mpr p.hasSum_coe_one⟩

private lemma restrictPMF_map_val {α : Type*} (p : PMF α) (U : Set α)
    (hsupp : ∀ a : α, p a ≠ 0 → a ∈ U) :
    (restrictPMF p U hsupp).map Subtype.val = p := by
  classical
  ext a
  rw [PMF.map_apply]
  by_cases ha : a ∈ U
  · rw [tsum_eq_single ⟨a, ha⟩]
    · have hval : restrictPMF p U hsupp ⟨a, ha⟩ = p a := rfl
      rw [hval]
      simp
    · intro x hx
      have hne : a ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
      simp [hne]
  · have h0 : ∀ x : U, (if a = x.1 then restrictPMF p U hsupp x else 0) = 0 := by
      intro x
      have hne : a ≠ x.1 := fun h ↦ ha (h ▸ x.2)
      rw [ite_eq_right_iff]
      exact fun h ↦ False.elim (hne h)
    simp_rw [h0, tsum_zero]
    by_contra hp0
    exact ha (hsupp a (Ne.symm hp0))

private lemma exists_step0State {S T : Type*} [Nonempty S] [Nonempty T] (G : Game S T) :
    ∃ st : StepState G, ∀ s ∈ st.A, G.mixedPayoff (pure s) st.q ≤ G.lowerValue := by
  classical
  let s₀ : S := Classical.arbitrary S
  let A₀ : Finset S := {s₀}
  have hA₀_ne : A₀.Nonempty := ⟨s₀, Finset.mem_singleton_self s₀⟩
  obtain ⟨v₀, p', q₀, _, _, _, ⟨B₀, hq₀_supp⟩, hp'_col, hq₀_row⟩ :=
    exists_finset_saddle_left G A₀ hA₀_ne
  have hv₀_le : v₀ ≤ G.lowerValue := by
    rw [Game.lowerValue_def]
    refine le_trans ?_ (le_csSup (bddAbove_range_inf_tm G) ⟨p', rfl⟩)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact mixedPayoff_ge_of_forall_pure_right_tm G p' q hp'_col
  refine ⟨⟨pure s₀, q₀, A₀, B₀, fun s hs ↦ ?_, hq₀_supp, hA₀_ne,
    finset_support_nonempty_of_pmf q₀ B₀ hq₀_supp⟩, fun s hs ↦ (hq₀_row s hs).trans hv₀_le⟩
  have hne : s ≠ s₀ := by simpa [A₀] using hs
  change PMF.pure s₀ s = 0
  rw [PMF.pure_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hne

private lemma exists_stepSuccState {S T : Type*} [Nonempty S] [Nonempty T] (G : Game S T)
    (st : StepState G) :
    ∃ st' : StepState G,
      st.A ⊆ st'.A ∧ st.B ⊆ st'.B ∧
      (∀ t ∈ st.B, G.upperValue ≤ G.mixedPayoff st'.p (pure t)) ∧
      (∀ s ∈ st'.A, G.mixedPayoff (pure s) st'.q ≤ G.lowerValue) := by
  classical
  obtain ⟨v₁, p_new, q_tmp, _, _, ⟨A_new, hp_supp⟩, _, hp_col, hq_row⟩ :=
    exists_finset_saddle_right G st.B st.hB_ne
  have hw_le : G.upperValue ≤ v₁ := by
    rw [Game.upperValue_def]
    refine (csInf_le (bddBelow_range_sup_tm G) ⟨q_tmp, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact mixedPayoff_le_of_forall_pure_left_tm G p q_tmp hq_row
  let A_next : Finset S := st.A ∪ A_new
  have hA_sub : st.A ⊆ A_next := Finset.subset_union_left
  have hA_next_ne : A_next.Nonempty := st.hA_ne.mono hA_sub
  obtain ⟨v₂, p_tmp, q_new, _, _, _, ⟨B_new, hq_supp⟩, hp_col₂, hq_row₂⟩ :=
    exists_finset_saddle_left G A_next hA_next_ne
  have hv₂_le : v₂ ≤ G.lowerValue := by
    rw [Game.lowerValue_def]
    refine le_trans ?_ (le_csSup (bddAbove_range_inf_tm G) ⟨p_tmp, rfl⟩)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact mixedPayoff_ge_of_forall_pure_right_tm G p_tmp q hp_col₂
  let B_next : Finset T := st.B ∪ B_new
  have hB_sub : st.B ⊆ B_next := Finset.subset_union_left
  have hB_next_ne : B_next.Nonempty := st.hB_ne.mono hB_sub
  refine ⟨⟨p_new, q_new, A_next, B_next,
    fun s hs ↦ hp_supp s fun hsA ↦ hs (Finset.mem_union_right _ hsA),
    fun t ht ↦ hq_supp t fun htB ↦ ht (Finset.mem_union_right _ htB),
    hA_next_ne, hB_next_ne⟩,
    hA_sub, hB_sub,
    fun t ht ↦ hw_le.trans (hp_col t ht),
    fun s hs ↦ (hq_row₂ s hs).trans hv₂_le⟩

private lemma tsum_split_finset_real {α : Type*} [DecidableEq α] (F : Finset α)
    (g : α → ℝ) (hg : Summable g) :
    (∑' a : α, g a) = (∑ a ∈ F, g a) + (∑' a : α, if a ∈ F then 0 else g a) := by
  have h1 : (∑' a : α, if a ∈ F then g a else 0) +
      (∑' a : α, if a ∈ F then 0 else g a) = ∑' a : α, g a := by
    rw [← Summable.tsum_add]
    · refine tsum_congr fun a ↦ ?_
      split_ifs <;> ring
    · exact (hg.indicator (F : Set α)).congr fun a ↦ by simp [Set.indicator_apply]
    · exact (hg.indicator (F : Set α)ᶜ).congr fun a ↦ by simp [Set.indicator_apply]
  have h2 : (∑' a : α, if a ∈ F then g a else 0) = ∑ a ∈ F, g a := by
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [ite_eq_left_iff]
      exact fun hna ↦ False.elim (hna ha)
    · intro a ha
      rw [ite_eq_right_iff]
      exact fun hya ↦ False.elim (ha hya)
  rw [← h1, h2]

/-- Every win-lose game $G = (S, T, \pi)$ with nonempty strategy sets that is LNG-free
satisfies the minimax property. -/
theorem hasMinimaxProperty_of_isLNGFree {S T : Type*} [Nonempty S] [Nonempty T]
    (G : Game S T) (hLNG : G.IsLNGFree) : G.HasMinimaxProperty := by
  classical
  by_contra hnot
  have hlt : G.lowerValue < G.upperValue :=
    lt_of_le_of_ne G.lowerValue_le_upperValue (by rwa [Game.hasMinimaxProperty_def] at hnot)
  let step0 : StepState G := Classical.choose (exists_step0State G)
  let stepSucc : StepState G → StepState G :=
    fun st ↦ Classical.choose (exists_stepSuccState G st)
  have hsucc_spec : ∀ st : StepState G,
      st.A ⊆ (stepSucc st).A ∧ st.B ⊆ (stepSucc st).B ∧
      (∀ t ∈ st.B, G.upperValue ≤ G.mixedPayoff (stepSucc st).p (pure t)) ∧
      (∀ s ∈ (stepSucc st).A, G.mixedPayoff (pure s) (stepSucc st).q ≤ G.lowerValue) :=
    fun st ↦ Classical.choose_spec (exists_stepSuccState G st)
  let seq : ℕ → StepState G := Nat.rec step0 (fun _ st ↦ stepSucc st)
  have hA_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).A ⊆ (seq n).A := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hsucc_spec _).1
  have hB_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).B ⊆ (seq n).B := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hsucc_spec _).2.1
  let S' : Set S := ⋃ k : ℕ, ((seq k).A : Set S)
  let T' : Set T := ⋃ k : ℕ, ((seq k).B : Set T)
  have hS'_cnt : S'.Countable := Set.countable_iUnion fun k ↦ (seq k).A.countable_toSet
  have hT'_cnt : T'.Countable := Set.countable_iUnion fun k ↦ (seq k).B.countable_toSet
  have hS'_ne : S'.Nonempty :=
    ⟨(seq 0).hA_ne.choose, Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (seq 0).hA_ne.choose_spec⟩⟩
  have hT'_ne : T'.Nonempty :=
    ⟨(seq 0).hB_ne.choose, Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (seq 0).hB_ne.choose_spec⟩⟩
  have : Nonempty S' := hS'_ne.to_subtype
  have : Nonempty T' := hT'_ne.to_subtype
  have : Countable S' := hS'_cnt.to_subtype
  have : Countable T' := hT'_cnt.to_subtype
  let G' : Game S' T' := G.subgame S' T'
  have hG'_min : G'.HasMinimaxProperty :=
    hasMinimaxProperty_of_isLNGFree_countable G' (Game.IsLNGFree.subgame G hLNG S' T')
  have hlow_le : G'.lowerValue ≤ G.lowerValue := by
    rw [Game.lowerValue_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p', rfl⟩
    dsimp only
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsum : HasSum (fun s' : S' ↦ (p' s').toReal) 1 := by
      rw [← pmf_tsum_toReal_tm p']
      exact (pmf_summable_toReal_tm p').hasSum
    obtain ⟨F, hF_mem⟩ :=
      (hsum.eventually (Ioo_mem_nhds (a := 1 - ε) (b := 1 + ε) (by linarith) (by linarith))).exists
    let idx : S' → ℕ := fun s' ↦ Classical.choose (Set.mem_iUnion.mp s'.2)
    have hidx : ∀ s' : S', s'.1 ∈ (seq (idx s')).A :=
      fun s' ↦ Finset.mem_coe.mp (Classical.choose_spec (Set.mem_iUnion.mp s'.2))
    let K : ℕ := F.sup idx
    let q' : PMF T' := restrictPMF (seq (K + 1)).q T' fun t ht ↦ by
      refine Set.mem_iUnion.mpr ⟨K + 1, Finset.mem_coe.mpr ?_⟩
      by_contra hnt
      exact ht ((seq (K + 1)).hq_supp t hnt)
    have hpay : G'.mixedPayoff p' q' =
        ∑' s' : S', (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q := by
      rw [Game.subgame_mixedPayoff, restrictPMF_map_val, G.mixedPayoff_map_left]
    have hsum_compl : (∑' s' : S', if s' ∈ F then 0 else (p' s').toReal) =
        1 - ∑ s' ∈ F, (p' s').toReal := by
      have hsp := tsum_split_finset_real F
        (fun s' : S' ↦ (p' s').toReal) (pmf_summable_toReal_tm p')
      rw [pmf_tsum_toReal_tm] at hsp
      linarith
    have hterm_sum : Summable fun s' : S' ↦
        (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q :=
      (pmf_summable_toReal_tm p').of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
    have hle_pay : G'.mixedPayoff p' q' ≤ G.lowerValue + ε := by
      rw [hpay, tsum_split_finset_real F _ hterm_sum]
      have hpart1 : (∑ s' ∈ F, (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q) ≤
          G.lowerValue := by
        calc ∑ s' ∈ F, (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q
            ≤ ∑ s' ∈ F, (p' s').toReal * G.lowerValue := by
              refine Finset.sum_le_sum fun s' hs' ↦
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hs'_in : s'.1 ∈ (seq (K + 1)).A :=
                hA_mono ((Finset.le_sup hs').trans (Nat.le_succ K)) (hidx s')
              exact (hsucc_spec (seq K)).2.2.2 s'.1 hs'_in
          _ = (∑ s' ∈ F, (p' s').toReal) * G.lowerValue := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * G.lowerValue := by
              have hle1 : ∑ s' ∈ F, (p' s').toReal ≤ 1 := by
                rw [← pmf_tsum_toReal_tm p']
                exact (pmf_summable_toReal_tm p').sum_le_tsum F (fun _ _ ↦ ENNReal.toReal_nonneg)
              exact mul_le_mul_of_nonneg_right hle1 G.lowerValue_nonneg
          _ = G.lowerValue := one_mul _
      have hpart2 : (∑' s' : S', if s' ∈ F then 0 else
            (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q) ≤ ε := by
        have hsum_c1 : Summable fun s' : S' ↦ if s' ∈ F then 0 else
            (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q :=
          (pmf_summable_toReal_tm p').of_nonneg_of_le
            (fun s' ↦ by
              by_cases hs : s' ∈ F
              · simp [hs]
              · simp only [hs, ↓reduceIte]
                exact mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
            (fun s' ↦ by
              by_cases hs : s' ∈ F
              · simp [hs]
              · simp only [hs, ↓reduceIte]
                exact mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
        have hsum_c2 : Summable fun s' : S' ↦ if s' ∈ F then 0 else (p' s').toReal :=
          (pmf_summable_toReal_tm p').of_nonneg_of_le
            (fun s' ↦ by by_cases hs : s' ∈ F <;> simp [hs])
            (fun s' ↦ by by_cases hs : s' ∈ F <;> simp [hs])
        have hle_c : (∑' s' : S', if s' ∈ F then 0 else
              (p' s').toReal * G.mixedPayoff (pure s'.1) (seq (K + 1)).q) ≤
            ∑' s' : S', if s' ∈ F then 0 else (p' s').toReal :=
          hsum_c1.tsum_le_tsum (fun s' ↦ by
            by_cases hs : s' ∈ F
            · simp [hs]
            · simp only [hs, ↓reduceIte]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                (G.mixedPayoff_le_one _ _)) hsum_c2
        rw [hsum_compl] at hle_c
        linarith [hF_mem.1]
      linarith
    have hbdd_q : BddBelow (Set.range fun q'' : PMF T' ↦ G'.mixedPayoff p' q'') :=
      ⟨0, by rintro _ ⟨q'', rfl⟩; exact G'.mixedPayoff_nonneg p' q''⟩
    exact (csInf_le hbdd_q ⟨q', rfl⟩).trans hle_pay
  have hup_ge : G.upperValue ≤ G'.upperValue := by
    rw [Game.upperValue_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q', rfl⟩
    dsimp only
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsum : HasSum (fun t' : T' ↦ (q' t').toReal) 1 := by
      rw [← pmf_tsum_toReal_tm q']
      exact (pmf_summable_toReal_tm q').hasSum
    obtain ⟨F, hF_mem⟩ :=
      (hsum.eventually (Ioo_mem_nhds (a := 1 - ε) (b := 1 + ε) (by linarith) (by linarith))).exists
    let idx : T' → ℕ := fun t' ↦ Classical.choose (Set.mem_iUnion.mp t'.2)
    have hidx : ∀ t' : T', t'.1 ∈ (seq (idx t')).B :=
      fun t' ↦ Finset.mem_coe.mp (Classical.choose_spec (Set.mem_iUnion.mp t'.2))
    let K : ℕ := F.sup idx
    let p' : PMF S' := restrictPMF (seq (K + 1)).p S' fun s hs ↦ by
      refine Set.mem_iUnion.mpr ⟨K + 1, Finset.mem_coe.mpr ?_⟩
      by_contra hns
      exact hs ((seq (K + 1)).hp_supp s hns)
    have hpay : G'.mixedPayoff p' q' =
        ∑' t' : T', (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) := by
      rw [Game.subgame_mixedPayoff, restrictPMF_map_val, G.mixedPayoff_map_right]
    have hterm_sum : Summable fun t' : T' ↦
        (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) :=
      (pmf_summable_toReal_tm q').of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
    have hge_pay : G.upperValue ≤ G'.mixedPayoff p' q' + ε := by
      rw [hpay, tsum_split_finset_real F _ hterm_sum]
      have hpart2_nonneg : 0 ≤ ∑' t' : T', if t' ∈ F then 0 else
          (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) :=
        tsum_nonneg fun t' ↦ by
          by_cases ht : t' ∈ F
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _)
      have hpart1 : (∑ t' ∈ F, (q' t').toReal) * G.upperValue ≤
          ∑ t' ∈ F, (q' t').toReal * G.mixedPayoff (seq (K + 1)).p (pure t'.1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun t' ht' ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have ht'_in : t'.1 ∈ (seq K).B := hB_mono (Finset.le_sup ht') (hidx t')
        exact (hsucc_spec (seq K)).2.2.1 t'.1 ht'_in
      have hF_le1 : ∑ t' ∈ F, (q' t').toReal ≤ 1 := by
        rw [← pmf_tsum_toReal_tm q']
        exact (pmf_summable_toReal_tm q').sum_le_tsum F (fun _ _ ↦ ENNReal.toReal_nonneg)
      have hdiff_le : (1 - ∑ t' ∈ F, (q' t').toReal) * G.upperValue ≤ ε := by
        calc (1 - ∑ t' ∈ F, (q' t').toReal) * G.upperValue
            ≤ (1 - ∑ t' ∈ F, (q' t').toReal) * 1 :=
              mul_le_mul_of_nonneg_left G.upperValue_le_one (by linarith)
          _ ≤ ε := by linarith [hF_mem.1]
      nlinarith
    have hbdd_p : BddAbove (Set.range fun p'' : PMF S' ↦ G'.mixedPayoff p'' q') :=
      ⟨1, by rintro _ ⟨p'', rfl⟩; exact G'.mixedPayoff_le_one p'' q'⟩
    have hle_sup := le_csSup hbdd_p ⟨p', rfl⟩
    rw [Game.upperValue_def] at hge_pay
    linarith
  rw [Game.hasMinimaxProperty_def] at hG'_min
  linarith

/-- A two-person win-lose game $G = (S, T, \pi)$ is totally minimax if and only if it is
LNG-free. -/
theorem isTotallyMinimax_iff_isLNGFree {S T : Type*} (G : Game S T) :
    G.IsTotallyMinimax ↔ G.IsLNGFree := by
  refine ⟨Game.IsTotallyMinimax.isLNGFree G, fun hLNG ↦ ?_⟩
  rw [Game.isTotallyMinimax_def]
  intro S' T' hS' hT'
  have : Nonempty S' := hS'.to_subtype
  have : Nonempty T' := hT'.to_subtype
  exact hasMinimaxProperty_of_isLNGFree (G.subgame S' T') (Game.IsLNGFree.subgame G hLNG S' T')

end GeneralCase

/-! ### 3. Counting conditions for total minimax (Corollary 3.2) -/

section Corollary32

private lemma seq_left_injective {S T : Type*} (G : Game S T)
    (s : ℕ → S) (t : ℕ → T) (hst : ∀ i j : ℕ, G.payoff (s i) (t j) = if j ≤ i then 1 else 0) :
    Function.Injective s := by
  intro i₁ i₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hst i₁ i₂
    have h2 := hst i₂ i₂
    rw [heq, h2] at h1
    simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h1
    exact absurd h1 (by decide)
  · have h1 := hst i₂ i₁
    have h2 := hst i₁ i₁
    rw [← heq, h2] at h1
    simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h1
    exact absurd h1 (by decide)

private lemma seq_right_injective {S T : Type*} (G : Game S T)
    (s : ℕ → S) (t : ℕ → T) (hst : ∀ i j : ℕ, G.payoff (s i) (t j) = if j ≤ i then 1 else 0) :
    Function.Injective t := by
  intro j₁ j₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hst j₁ j₁
    have h2 := hst j₁ j₂
    rw [← heq, h1] at h2
    simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h2
    exact absurd h2 (by decide)
  · have h1 := hst j₂ j₂
    have h2 := hst j₂ j₁
    rw [heq, h1] at h2
    simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h2
    exact absurd h2 (by decide)

private lemma isLNGFree_of_finite_rowZeros_ae {S T : Type*} (G : Game S T)
    (h : {s : S | ¬ {t : T | G.payoff s t = 0}.Finite}.Finite) : G.IsLNGFree := by
  rw [G.isLNGFree_iff_not_exists_seq]
  rintro ⟨s, t, hst⟩
  have hs_inj := seq_left_injective G s t hst
  have ht_inj := seq_right_injective G s t hst
  have hsub : Set.range s ⊆ {s' : S | ¬ {t' : T | G.payoff s' t' = 0}.Finite} := by
    rintro _ ⟨i, rfl⟩ hfin
    have hsub_t : Set.range (fun k : ℕ ↦ t (i + 1 + k)) ⊆ {t' : T | G.payoff (s i) t' = 0} := by
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq, hst i (i + 1 + k)]
      have hnot : ¬ (i + 1 + k ≤ i) := by omega
      simp [hnot]
    have hinj_k : Function.Injective (fun k : ℕ ↦ t (i + 1 + k)) :=
      ht_inj.comp fun _ _ h' ↦ by omega
    exact (Set.infinite_range_of_injective hinj_k) (hfin.subset hsub_t)
  exact (Set.infinite_range_of_injective hs_inj) (h.subset hsub)

private lemma isLNGFree_of_bounded_rowOnes_ae {S T : Type*} (G : Game S T)
    {B : ℕ} (h : {s : S | ¬ ((G.rowWinSet s).Finite ∧ (G.rowWinSet s).ncard ≤ B)}.Finite) :
    G.IsLNGFree := by
  classical
  rw [G.isLNGFree_iff_not_exists_seq]
  rintro ⟨s, t, hst⟩
  have hs_inj := seq_left_injective G s t hst
  have ht_inj := seq_right_injective G s t hst
  have hsub : Set.range (fun k : ℕ ↦ s (B + k)) ⊆
      {s' : S | ¬ ((G.rowWinSet s').Finite ∧ (G.rowWinSet s').ncard ≤ B)} := by
    rintro _ ⟨k, rfl⟩ ⟨hfin, hcard⟩
    dsimp only at hfin hcard
    let F : Finset T := (Finset.range (B + k + 1)).image t
    have hF_sub : (F : Set T) ⊆ G.rowWinSet (s (B + k)) := by
      intro x hx
      have hx' : x ∈ F := Finset.mem_coe.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
      have hle : j ≤ B + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [G.mem_rowWinSet_iff, hst (B + k) j, hle]
    have hF_card : F.card = B + k + 1 := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_range]
    have hle := Set.ncard_le_ncard hF_sub hfin
    rw [Set.ncard_coe_finset, hF_card] at hle
    omega
  have hinj_k : Function.Injective (fun k : ℕ ↦ s (B + k)) :=
    hs_inj.comp fun _ _ h' ↦ by omega
  exact (Set.infinite_range_of_injective hinj_k) (h.subset hsub)

/-- If the payoff matrix of $G = (S, T, \pi)$ satisfies any of the four counting conditions—(1)
all but finitely many rows have finitely many $0$-entries, (2) all but finitely many rows have a
uniformly bounded finite number of $1$-entries, (3) all but finitely many columns have a uniformly
bounded finite number of $0$-entries, or (4) all but finitely many columns have finitely many
$1$-entries—then $G$ is totally minimax. -/
theorem isTotallyMinimax_of_counting_conditions {S T : Type*} (G : Game S T)
    (hcond :
      {s : S | ¬ {t : T | G.payoff s t = 0}.Finite}.Finite ∨
      (∃ B : ℕ, {s : S | ¬ ((G.rowWinSet s).Finite ∧ (G.rowWinSet s).ncard ≤ B)}.Finite) ∨
      (∃ B : ℕ, {t : T | ¬ ((G.colLoseSet t).Finite ∧ (G.colLoseSet t).ncard ≤ B)}.Finite) ∨
      {t : T | ¬ {s : S | G.payoff s t = 1}.Finite}.Finite) :
    G.IsTotallyMinimax := by
  rw [isTotallyMinimax_iff_isLNGFree]
  rcases hcond with h1 | ⟨B, h2⟩ | ⟨B, h3⟩ | h4
  · exact isLNGFree_of_finite_rowZeros_ae G h1
  · exact isLNGFree_of_bounded_rowOnes_ae G h2
  · rw [← G.isLNGFree_dual_iff]
    refine isLNGFree_of_bounded_rowOnes_ae G.dual (B := B) ?_
    simpa only [G.dual_rowWinSet] using h3
  · rw [← G.isLNGFree_dual_iff]
    refine isLNGFree_of_finite_rowZeros_ae G.dual ?_
    have heq : ∀ t : T, {s : S | G.dual.payoff t s = 0} = {s : S | G.payoff s t = 1} := by
      intro t
      ext s
      simp only [Set.mem_ofPred_eq, Game.dual_payoff]
      rcases h : G.payoff s t with ⟨val, hlt⟩
      interval_cases val <;> simp
    simpa only [heq] using h4

end Corollary32

end WinLoseGame.Arxiv231019314
