module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.MultiSwitchingCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully-Derandomized Multi-Switching Lemma (Lemmas 2 and 3, Section 6)

Formalizes the main theorem of Section 6 of Lyu's paper:
- **Lemma 3 (`lyu_derandomized_multi_switching_lemma`)**: for any list `Fs` of `≤ m` `k`-DNFs
  each of wire-size `dnfLeafCount F ≤ m`, under a `(t + k)`-wise `p`-bounded subset `Λ` and a
  conditionally `m ^ 2`-clause CNF-fooling generator `X`, the probability that `Fs` restricted by
  `setStrRestr (Λ u.1) (X u.1 u.2)` fails to have a common `w`-truncated depth-`≤ t` partial
  decision tree is at most
  `4 * m ^ ⌈t / w⌉ * (24 * k * p) ^ t + m ^ ⌈t / w⌉ * (24 * m) ^ (t + k) * eps`.
- **Lemma 2 (`lyu_multi_switching_lemma_independent`)**: immediate corollary when `X` is
  independent of `Λ` (i.e., `X` does not depend on `u₁`).
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-- **Fully-Derandomized Multi-Switching Lemma (Lemma 3, Section 6)**:
for any list `Fs` of `≤ m` `k`-DNFs each of wire-size `dnfLeafCount F ≤ m` (`1 ≤ k, m, w, t`),
if `Λ` is `(t + k)`-wise `p`-bounded (`0 ≤ p`) and for every seed `u₁`, `X u₁` `eps`-fools CNFs
of at most `m ^ 2` clauses (`0 ≤ eps`), then the probability over `(u₁, u₂)` that `Fs` restricted
by `setStrRestr (Λ u₁) (X u₁ u₂)` fails to have a common `w`-truncated depth-`≤ t` decision tree
is at most
`4 * m ^ (ceilDiv t w) * (24 * k * p) ^ t + m ^ (ceilDiv t w) * (24 * m) ^ (t + k) * eps`. -/
theorem lyu_derandomized_multi_switching_lemma {n s₁ s₂ m k w t : ℕ} {p eps : ℝ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hw1 : 1 ≤ w) (ht1 : 1 ≤ t) (hp0 : 0 ≤ p) (heps0 : 0 ≤ eps)
    {Fs : List (DNF n)} (hlen : Fs.length ≤ m)
    (hwidth : ∀ F ∈ Fs, F.WidthAtMost k) (hleaf : ∀ F ∈ Fs, dnfLeafCount F ≤ m)
    {Λ : Assignment s₁ → Finset (Fin n)} (hΛ : IsKWisePBounded (t + k) p Λ)
    {X : Assignment s₁ → Assignment s₂ → Assignment n}
    (hX : ∀ u₁ : Assignment s₁,
      EpsFools (X u₁)
        {f : BoolFunc n | ∃ C : CNF n, C.length ≤ m ^ 2 ∧
          (fun x => Cslib.Logic.PL.CNF.eval x C) = f} eps) :
    (Nat.card {u : Assignment s₁ × Assignment s₂ //
        ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))} : ℝ) /
      (2 ^ (s₁ + s₂) : ℝ) ≤
      4 * (m : ℝ) ^ (ceilDiv t w) * (24 * (k : ℝ) * p) ^ t +
        ((m ^ (ceilDiv t w) * (24 * m) ^ (t + k) : ℕ) : ℝ) * eps := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Gs : List (DNF n) := (Fs.map normDNF).filter (fun G => decide ([] ∉ G))
  have hGs_len : Gs.length ≤ m := by
    calc
      Gs.length ≤ (Fs.map normDNF).length := List.length_filter_le _ _
      _ = Fs.length := by simp
      _ ≤ m := hlen
  have hGs_width : ∀ G ∈ Gs, G.WidthAtMost k := by
    intro G hG
    rcases List.mem_map.mp (List.mem_filter.mp hG).1 with ⟨F, hF, rfl⟩
    exact widthAtMost_normDNF (hwidth F hF)
  have hGs_nodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup := by
    intro G hG T hT
    rcases List.mem_map.mp (List.mem_filter.mp hG).1 with ⟨F, _, rfl⟩
    exact nodup_of_mem_normDNF hT
  have hGs_leaf : ∀ G ∈ Gs, dnfLeafCount G ≤ m := by
    intro G hG
    rcases List.mem_map.mp (List.mem_filter.mp hG).1 with ⟨F, hF, rfl⟩
    exact le_trans (dnfLeafCount_normDNF_le F) (hleaf F hF)
  have hGs_nonempty : ∀ G ∈ Gs, ∀ T ∈ G, 1 ≤ T.length := by
    intro G hG T hT
    have hnot_nil : [] ∉ G := of_decide_eq_true (List.mem_filter.mp hG).2
    cases T with
    | nil => exact absurd hT hnot_nil
    | cons _ _ => simp
  have hGs_sum_leaf : (Gs.map dnfLeafCount).sum ≤ m ^ 2 := by
    have hle : ∀ L : List (DNF n), (∀ G ∈ L, dnfLeafCount G ≤ m) →
        (L.map dnfLeafCount).sum ≤ L.length * m := by
      intro L
      induction L with
      | nil => simp
      | cons G tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := h G List.mem_cons_self
        have h2 := ih (fun G' hG' => h G' (List.mem_cons_of_mem _ hG'))
        calc
          dnfLeafCount G + (tl.map dnfLeafCount).sum ≤ m + tl.length * m := Nat.add_le_add h1 h2
          _ = (tl.length + 1) * m := by ring
    calc
      (Gs.map dnfLeafCount).sum ≤ Gs.length * m := hle Gs hGs_leaf
      _ ≤ m * m := Nat.mul_le_mul_right m hGs_len
      _ = m ^ 2 := (sq m).symm
  have hFs_iff_Gs : ∀ ρ : Restriction n,
      HasPartialDT w t (Fs.map (restrictDNF ρ)) ↔
      ∃ T : DecisionTree n, T.depth ≤ t ∧
        ∀ leaf ∈ dtLeaves T, ∀ G ∈ Gs,
          dtDepth (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) leaf.1) ≤
            w := by
    intro ρ
    rw [hasPartialDT_map_restrictDNF_iff]
    refine exists_congr fun T => and_congr_right fun _ => ?_
    refine forall₂_congr fun leaf _ => ?_
    constructor
    · intro hF G hG
      rcases List.mem_map.mp (List.mem_filter.mp hG).1 with ⟨F, hF_mem, rfl⟩
      rw [eval_normDNF]
      exact hF F hF_mem
    · intro hG F hF
      rw [← eval_normDNF F]
      by_cases hnil : [] ∈ normDNF F
      · have hconst :
            restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x (normDNF F)) ρ) leaf.1 =
              fun _ => true := by
          funext y
          exact (Cslib.Logic.PL.DNF.eval_eq_true_iff _ _).mpr ⟨[], hnil, rfl⟩
        rw [hconst, dtDepth_eq_complexity, Cslib.DecisionTree.complexity_le_iff]
        exact ⟨.leaf true, Cslib.DecisionTree.computes_iff.mpr rfl, Nat.zero_le w⟩
      · exact hG (normDNF F)
          (List.mem_filter.mpr ⟨List.mem_map_of_mem hF, decide_eq_true hnil⟩)
  by_cases hGs_emp : Gs = []
  · have hfilt_emp :
        (Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
          ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      rw [hFs_iff_Gs, hGs_emp]
      exact ⟨.leaf false, Nat.zero_le t, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
    rw [hfilt_emp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hGs_pos : 1 ≤ Gs.length := by
      cases h : Gs with
      | nil => exact absurd h hGs_emp
      | cons _ _ => simp
    let R_max := ceilDiv t w
    have hRmax1 : 1 ≤ R_max := le_ceilDiv_of_mul_lt hw1 (by omega)
    by_cases hbig : 1 ≤ 24 * (k : ℝ) * p
    · have hcard_le :
          ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
              ¬HasPartialDT w t
                (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))).card : ℝ) /
            (2 ^ (s₁ + s₂) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hc : (Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
            ¬HasPartialDT w t
              (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))).card ≤
            2 ^ (s₁ + s₂) := by
          calc
            _ ≤ (Finset.univ : Finset (Assignment s₁ × Assignment s₂)).card :=
                Finset.card_filter_le _ _
            _ = 2 ^ (s₁ + s₂) := by simp [pow_add]
        exact_mod_cast hc
      have hm_pow1 : (1 : ℝ) ≤ (m : ℝ) ^ R_max := one_le_pow₀ (by exact_mod_cast hm1)
      have hkp_pow1 : (1 : ℝ) ≤ (24 * (k : ℝ) * p) ^ t := one_le_pow₀ hbig
      have hprod_ge1 : (1 : ℝ) ≤ 4 * (m : ℝ) ^ R_max * (24 * (k : ℝ) * p) ^ t := by nlinarith
      have heps_nn : 0 ≤ ((m ^ R_max * (24 * m) ^ (t + k) : ℕ) : ℝ) * eps := by positivity
      linarith
    · push Not at hbig
      let VSet := validGlobalCompleteWitnesses Gs R_max t k
      have hunif_sum_bound :
          (∑ W ∈ VSet,
            (1 / (2 ^ s₁ : ℝ)) *
              ∑ u₁ : Assignment s₁,
                unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                  (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) ≤
          4 * (m : ℝ) ^ R_max * (24 * (k : ℝ) * p) ^ t := by
        by_cases hp_zero : p = 0
        · subst hp_zero
          have hall_zero : ∀ W ∈ VSet,
              (1 / (2 ^ s₁ : ℝ)) *
                (∑ u₁ : Assignment s₁,
                  unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                    (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) = 0 := by
            intro W hW
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u₁ _ => ?_)
            rw [unifBitExp_eq_avg]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
            split_ifs with hev
            · exfalso
              have hrun_ne :=
                (globalWitnessTesterCNF_eval_iff hGs_width hGs_nodup (Λ u₁) _ x).mp hev
              obtain ⟨⟨σ_f, L_a⟩, hrun⟩ := Option.ne_none_iff_exists'.mp hrun_ne
              obtain ⟨hL_len, hL_nd, hL_free, _⟩ :=
                runGlobalWitnessAux_invariants hGs_width hGs_nodup _ _ σ_f L_a hrun
              rw [mkGlobalExecRounds_size_eq] at hL_len
              let B_vars := (L_a.map litVar).toFinset
              have hB_card : B_vars.card = globalPrewitnessSize W.1 := by
                rw [List.toFinset_card_of_nodup hL_nd, List.length_map, hL_len]
              have hB_pos : 1 ≤ B_vars.card := by
                have := (Finset.mem_filter.mp hW).2.1; omega
              have hB_le : B_vars.card ≤ t + k := by
                have := (Finset.mem_filter.mp hW).2.2.1; omega
              have hB_sub : B_vars ⊆ Λ u₁ := by
                intro v hv
                have hn := hL_free v (List.mem_toFinset.mp hv)
                rw [← freeVars_setStrRestr (Λ u₁) x]
                exact Cslib.BitString.PartialAssignment.mem_free.mpr hn
              have hprob0 := hΛ B_vars hB_le
              rw [zero_pow (by omega)] at hprob0
              have hc_pos : 1 ≤ (Finset.univ.filter (fun z => B_vars ⊆ Λ z)).card :=
                Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hB_sub⟩⟩
              have hpos_div :
                  (0 : ℝ) <
                    ((Finset.univ.filter (fun z => B_vars ⊆ Λ z)).card : ℝ) / (2 ^ s₁ : ℝ) :=
                div_pos (by exact_mod_cast hc_pos) (by positivity)
              linarith
            · rfl
          rw [Finset.sum_congr rfl hall_zero, Finset.sum_const_zero]
          positivity
        · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
          let PSet : Finset (GlobalPrewitnessPool Gs.length R_max t k) :=
            Finset.univ.filter fun P =>
              t ≤ globalPrewitnessSize P ∧ globalPrewitnessSize P ≤ t + k - 1
          have hper_P : ∀ P ∈ PSet,
              (∑ jss : GlobalCompletionFor Gs P,
                if (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∈ VSet then
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                        (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))
                else 0) ≤
              (2 * p) ^ globalPrewitnessSize P := by
            intro P hP
            rcases (Finset.mem_filter.mp hP).2 with ⟨hP_lo, hP_hi⟩
            let prs_P : List (Fin Gs.length × List (GlobalPWStep k)) :=
              List.ofFn fun c : Fin (P.1.val + 1) => ((P.2 c).1, globalRoundStepsList (P.2 c).2)
            have hdrop_ite :
                (∑ jss : GlobalCompletionFor Gs P,
                  if (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁,
                        unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                          (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))
                  else 0) ≤
                (1 / (2 ^ s₁ : ℝ)) *
                  ∑ u₁ : Assignment s₁,
                    (1 / (2 ^ n : ℝ)) *
                      ∑ x : Assignment n,
                        ∑ jss : GlobalCompletionFor Gs P,
                          if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                              (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0 := by
              have hterm_le : ∀ jss : GlobalCompletionFor Gs P,
                  (if (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁,
                        unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                          (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))
                  else 0) ≤
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      (1 / (2 ^ n : ℝ)) *
                        ∑ x : Assignment n,
                          if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                              (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0 := by
                intro jss
                have hrhs_eq :
                    (1 / (2 ^ s₁ : ℝ)) *
                      (∑ u₁ : Assignment s₁,
                        unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                          (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))) =
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁,
                        (1 / (2 ^ n : ℝ)) *
                          ∑ x : Assignment n,
                            if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                                (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0 := by
                  congr 1
                  refine Finset.sum_congr rfl fun u₁ _ => ?_
                  rw [unifBitExp_eq_avg]
                  congr 1
                  refine Finset.sum_congr rfl fun x _ => ?_
                  simp [globalWitnessTesterCNF_eval_iff hGs_width hGs_nodup]
                split_ifs
                · exact le_of_eq hrhs_eq
                · positivity
              refine le_trans (Finset.sum_le_sum fun jss _ => hterm_le jss) (le_of_eq ?_)
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_comm
            have hsearcher_insert : ∀ (u₁ : Assignment s₁) (x : Assignment n),
                (∑ jss : GlobalCompletionFor Gs P,
                  if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                      (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) ≤
                (2 : ℝ) ^ globalPrewitnessSize P *
                  (1 / (2 ^ n : ℝ)) *
                  ∑ y : Assignment n,
                    if (match globalWitnessSearcher Gs prs_P (setStrMix (Λ u₁) x y) with
                        | none => false
                        | some jss_vals =>
                          decide (∃ (jss : GlobalCompletionFor Gs P) (o : _),
                            ((mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val) =
                              jss_vals ∧
                            runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                              (setStrRestr (Λ u₁) x) = some o)) then (1 : ℝ) else 0 := by
              intro u₁ x
              by_cases hex : ∃ jss₀ : GlobalCompletionFor Gs P,
                  runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss₀)
                    (setStrRestr (Λ u₁) x) ≠ none
              · rcases hex with ⟨jss₀, hjss₀⟩
                obtain ⟨⟨σ_f, L_a⟩, hrun₀⟩ := Option.ne_none_iff_exists'.mp hjss₀
                have huniq : ∀ jss : GlobalCompletionFor Gs P,
                    runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                        (setStrRestr (Λ u₁) x) ≠ none → jss = jss₀ := by
                  intro jss hjss
                  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hjss
                  have hrds_eq := runGlobalWitnessAux_unique Gs
                    (mkGlobalExecRounds Gs P jss) (mkGlobalExecRounds Gs P jss₀) _ o (σ_f, L_a)
                    ((mkGlobalExecRounds_prewitness_map Gs P jss).trans
                      (mkGlobalExecRounds_prewitness_map Gs P jss₀).symm)
                    ho hrun₀
                  funext c idx
                  have hget_c := congrArg (fun L => L[c.val]?) hrds_eq
                  rw [mkGlobalExecRounds_eq_ofFn, mkGlobalExecRounds_eq_ofFn] at hget_c
                  simp only [List.getElem?_ofFn, c.isLt, ↓reduceDIte, Option.some.injEq] at hget_c
                  have hjs_eq : List.ofFn (jss c) = List.ofFn (jss₀ c) := by
                    have h2 := Sigma.ext_iff.mp hget_c |>.2
                    exact (Prod.ext_iff.mp (eq_of_heq h2)).1
                  have hget_i := congrArg (fun L => L[idx.val]?) hjs_eq
                  simp only [List.getElem?_ofFn, idx.isLt, ↓reduceDIte, Option.some.injEq] at hget_i
                  exact hget_i
                have hlhs_one :
                    (∑ jss : GlobalCompletionFor Gs P,
                      if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                          (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) = 1 := by
                  have hite : ∀ jss : GlobalCompletionFor Gs P,
                      (if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                          (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) =
                      if jss = jss₀ then 1 else 0 := by
                    intro jss
                    by_cases h : jss = jss₀
                    · subst h; rw [hrun₀]; simp
                    · have hn : ¬(runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                          (setStrRestr (Λ u₁) x) ≠ none) := fun hne => h (huniq jss hne)
                      simp only [hn, h, ↓reduceIte]
                  simp_rw [hite]
                  simp [Finset.sum_ite_eq']
                rw [hlhs_one]
                have hprob_y := globalWitnessSearcher_uniform_prob_eq hGs_width hGs_nodup hrun₀
                rw [mkGlobalExecRounds_prewitness_map, mkGlobalExecRounds_size_eq] at hprob_y
                change ((Finset.univ.filter fun y : Assignment n =>
                    globalWitnessSearcher Gs prs_P ((setStrRestr (Λ u₁) x).fill y) =
                      some ((mkGlobalExecRounds Gs P jss₀).map fun rd => rd.2.1.map Fin.val)).card :
                    ℝ) / (2 ^ n : ℝ) = (1 / 2 : ℝ) ^ globalPrewitnessSize P at hprob_y
                have hsub_y :
                    ((Finset.univ.filter fun y : Assignment n =>
                      globalWitnessSearcher Gs prs_P ((setStrRestr (Λ u₁) x).fill y) =
                        some ((mkGlobalExecRounds Gs P jss₀).map fun rd =>
                          rd.2.1.map Fin.val)).card : ℝ) ≤
                    ∑ y : Assignment n,
                      if (match globalWitnessSearcher Gs prs_P (setStrMix (Λ u₁) x y) with
                          | none => false
                          | some jss_vals =>
                            decide (∃ (jss : GlobalCompletionFor Gs P) (o : _),
                              ((mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val) =
                                jss_vals ∧
                              runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                                (setStrRestr (Λ u₁) x) = some o)) then (1 : ℝ) else 0 := by
                  have hc_eq :
                      ((Finset.univ.filter fun y : Assignment n =>
                        globalWitnessSearcher Gs prs_P ((setStrRestr (Λ u₁) x).fill y) =
                          some ((mkGlobalExecRounds Gs P jss₀).map fun rd =>
                            rd.2.1.map Fin.val)).card : ℝ) =
                      ∑ y : Assignment n,
                        if globalWitnessSearcher Gs prs_P ((setStrRestr (Λ u₁) x).fill y) =
                          some ((mkGlobalExecRounds Gs P jss₀).map fun rd => rd.2.1.map Fin.val)
                        then (1 : ℝ) else 0 := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  rw [hc_eq]
                  refine Finset.sum_le_sum fun y _ => ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exfalso
                    rw [apply_setStrRestr] at h1
                    rw [h1] at h2
                    exact h2 (decide_eq_true ⟨jss₀, (σ_f, L_a), rfl, hrun₀⟩)
                  · exact zero_le_one
                  · exact le_rfl
                have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
                have h1_eq : (1 : ℝ) = (2 : ℝ) ^ globalPrewitnessSize P *
                    (1 / (2 ^ n : ℝ)) *
                    ((Finset.univ.filter fun y : Assignment n =>
                      globalWitnessSearcher Gs prs_P ((setStrRestr (Λ u₁) x).fill y) =
                        some ((mkGlobalExecRounds Gs P jss₀).map fun rd =>
                          rd.2.1.map Fin.val)).card : ℝ) := by
                  have hp_eq := (div_eq_iff h2n_pos.ne').mp hprob_y
                  rw [hp_eq]
                  have h2_cancel :
                      (2 : ℝ) ^ globalPrewitnessSize P * (1 / 2 : ℝ) ^ globalPrewitnessSize P = 1 :=
                    by rw [← mul_pow]; norm_num
                  calc
                    (1 : ℝ) =
                        ((2 : ℝ) ^ globalPrewitnessSize P * (1 / 2 : ℝ) ^ globalPrewitnessSize P) *
                        ((1 / (2 ^ n : ℝ)) * (2 ^ n : ℝ)) := by
                        rw [h2_cancel, one_div_mul_cancel h2n_pos.ne', mul_one]
                    _ = _ := by ring
                conv_lhs => rw [h1_eq]
                exact mul_le_mul_of_nonneg_left hsub_y
                  (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ globalPrewitnessSize P * (1 / (2 ^ n : ℝ)))
              · push Not at hex
                have hlhs_zero :
                    (∑ jss : GlobalCompletionFor Gs P,
                      if runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                          (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun jss _ => by simp [hex jss]
                rw [hlhs_zero]
                refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ?_)
                split_ifs <;> norm_num
            let candVars (jss_vals : List (List ℕ)) : Finset (Fin n) :=
              ((List.zipWith (fun pr js_v =>
                  (List.zipWith (fun j_nat g =>
                    if hj : j_nat < (Gs.get pr.1).length then
                      selectPosLits k g.1.2.1.val ((Gs.get pr.1).get ⟨j_nat, hj⟩)
                    else []) js_v pr.2).flatten)
                prs_P jss_vals).flatten.map litVar).toFinset
            have hcand_spec : ∀ (u₁ : Assignment s₁) (x : Assignment n)
                (jss : GlobalCompletionFor Gs P) (o : Restriction n × List (Literal n)),
                runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss) (setStrRestr (Λ u₁) x) =
                  some o →
                let jss_vals := (mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val
                candVars jss_vals = (o.2.map litVar).toFinset ∧
                (candVars jss_vals).card = globalPrewitnessSize P ∧
                candVars jss_vals ⊆ Λ u₁ := by
              intro u₁ x jss o hrun
              obtain ⟨hL_len, hL_nd, hL_free, _⟩ :=
                runGlobalWitnessAux_invariants hGs_width hGs_nodup _ _ o.1 o.2 hrun
              rw [mkGlobalExecRounds_size_eq] at hL_len
              have hrds_flat : ∀ (rds : List (GlobalExecRound Gs k)) (τ : Restriction n)
                  (out : Restriction n × List (Literal n)),
                  runGlobalWitnessAux Gs rds τ = some out →
                  (List.zipWith (fun pr js_v =>
                      (List.zipWith (fun j_nat g =>
                        if hj : j_nat < (Gs.get pr.1).length then
                          selectPosLits k g.1.2.1.val ((Gs.get pr.1).get ⟨j_nat, hj⟩)
                        else []) js_v pr.2).flatten)
                    (rds.map fun rd => (rd.1, rd.2.2))
                    (rds.map fun rd => rd.2.1.map Fin.val)).flatten = out.2 := by
                intro rds
                induction rds with
                | nil =>
                  intro τ out hr
                  rcases out with ⟨τ_o, L_o⟩
                  simp only [runGlobalWitnessAux_nil, Option.some.injEq, Prod.mk.injEq] at hr
                  rw [← hr.2]; rfl
                | cons rd rest ihr =>
                  rcases rd with ⟨i, js, gs⟩
                  intro τ out hr
                  rcases out with ⟨τ_out, L_out⟩
                  rw [runGlobalWitnessAux_cons] at hr
                  cases hd : runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) τ with
                  | none => rw [hd] at hr; cases hr
                  | some o_c =>
                    rcases o_c with ⟨τ_c, L_c⟩
                    rw [hd] at hr
                    dsimp only at hr
                    cases hg : runGlobalWitnessAux Gs rest
                        (applyLitBits L_c ((gs.map fun g => List.ofFn g.2).flatten) τ) with
                    | none => rw [hg] at hr; cases hr
                    | some o_tl =>
                      rcases o_tl with ⟨τ_tl, L_tl⟩
                      rw [hg, Option.some.injEq, Prod.mk.injEq] at hr
                      rcases hr with ⟨rfl, rfl⟩
                      simp only [List.map_cons, List.zipWith_cons_cons, List.flatten_cons]
                      rw [ihr _ (τ_tl, L_tl) hg]
                      congr 1
                      have hstep_eq : ∀ (js' : List (Fin (Gs.get i).length))
                          (gs' : List (GlobalPWStep k)),
                          List.zipWith (fun j_nat g =>
                            if hj : j_nat < (Gs.get i).length then
                              selectPosLits k g.1.2.1.val ((Gs.get i).get ⟨j_nat, hj⟩)
                            else []) (js'.map Fin.val) gs' =
                          List.zipWith (fun j g =>
                            selectPosLits k g.1.2.1.val ((Gs.get i).get j)) js' gs' := by
                        intro js'
                        induction js' with
                        | nil => intro _; rfl
                        | cons j js_tl ihj =>
                          intro gs'
                          cases gs' with
                          | nil => rfl
                          | cons g gs_tl =>
                            simp only [List.map_cons, List.zipWith_cons_cons, j.isLt, ↓reduceDIte,
                              ihj gs_tl]
                      rw [hstep_eq js gs]
                      exact selectPosLits_zipWith_eq_of_run (hGs_width _ (List.get_mem Gs i))
                        gs js τ (τ_c, L_c) hd
              intro jss_vals
              have hprs_eq :
                  ((mkGlobalExecRounds Gs P jss).map fun rd => (rd.1, rd.2.2)) = prs_P :=
                mkGlobalExecRounds_prewitness_map Gs P jss
              have hflat := hrds_flat (mkGlobalExecRounds Gs P jss) (setStrRestr (Λ u₁) x) o hrun
              rw [hprs_eq] at hflat
              have hc_eq : candVars jss_vals = (o.2.map litVar).toFinset := by
                dsimp only [candVars, jss_vals]; rw [hflat]
              refine ⟨hc_eq, ?_, ?_⟩
              · rw [hc_eq, List.toFinset_card_of_nodup hL_nd, List.length_map, hL_len]
              · rw [hc_eq]
                intro v hv
                have hn := hL_free v (List.mem_toFinset.mp hv)
                rw [← freeVars_setStrRestr (Λ u₁) x]
                exact Cslib.BitString.PartialAssignment.mem_free.mpr hn
            let Φ (S : Finset (Fin n)) (z : Assignment n) : ℝ :=
              match globalWitnessSearcher Gs prs_P z with
              | none => 0
              | some jss_vals =>
                if (candVars jss_vals).card = globalPrewitnessSize P ∧ candVars jss_vals ⊆ S
                then 1 else 0
            have hind_le_Φ : ∀ (u₁ : Assignment s₁) (x y : Assignment n),
                (if (match globalWitnessSearcher Gs prs_P (setStrMix (Λ u₁) x y) with
                    | none => false
                    | some jss_vals =>
                      decide (∃ (jss : GlobalCompletionFor Gs P) (o : _),
                        ((mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val) =
                          jss_vals ∧
                        runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                          (setStrRestr (Λ u₁) x) = some o)) then (1 : ℝ) else 0) ≤
                Φ (Λ u₁) (setStrMix (Λ u₁) x y) := by
              intro u₁ x y
              dsimp only [Φ]
              cases hws : globalWitnessSearcher Gs prs_P (setStrMix (Λ u₁) x y) with
              | none => dsimp only; norm_num
              | some jss_vals =>
                dsimp only
                by_cases hex_o : ∃ (jss : GlobalCompletionFor Gs P) (o : _),
                    ((mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val) = jss_vals ∧
                    runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                      (setStrRestr (Λ u₁) x) = some o
                · rcases hex_o with ⟨jss, o, rfl, ho⟩
                  obtain ⟨_, hcard_c, hsub_c⟩ := hcand_spec u₁ x jss o ho
                  have hd_true : decide (∃ (jss' : GlobalCompletionFor Gs P) (o' : _),
                      ((mkGlobalExecRounds Gs P jss').map fun rd => rd.2.1.map Fin.val) =
                        ((mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val) ∧
                      runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss')
                        (setStrRestr (Λ u₁) x) = some o') = true :=
                    decide_eq_true ⟨jss, o, rfl, ho⟩
                  simp only [hd_true, hcard_c, hsub_c, and_self, ↓reduceIte, le_rfl]
                · have hd_false : decide (∃ (jss : GlobalCompletionFor Gs P) (o : _),
                      ((mkGlobalExecRounds Gs P jss).map fun rd => rd.2.1.map Fin.val) =
                        jss_vals ∧
                      runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P jss)
                        (setStrRestr (Λ u₁) x) = some o) = false :=
                    decide_eq_false hex_o
                  simp only [hd_false, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
            have hΦ_z_bound : ∀ z : Assignment n,
                (1 / (2 ^ s₁ : ℝ)) * (∑ u₁ : Assignment s₁, Φ (Λ u₁) z) ≤
                  p ^ globalPrewitnessSize P := by
              intro z
              dsimp only [Φ]
              cases hws : globalWitnessSearcher Gs prs_P z with
              | none => simp [pow_nonneg hp_pos.le]
              | some jss_vals =>
                by_cases hc_eq : (candVars jss_vals).card = globalPrewitnessSize P
                · have hite : ∀ u₁ : Assignment s₁,
                      (if (candVars jss_vals).card = globalPrewitnessSize P ∧
                          candVars jss_vals ⊆ Λ u₁
                       then (1 : ℝ) else 0) =
                      if candVars jss_vals ⊆ Λ u₁ then 1 else 0 :=
                    fun u₁ => by simp [hc_eq]
                  simp_rw [hite]
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hb := hΛ (candVars jss_vals) (by omega)
                  rw [hc_eq] at hb
                  simpa [div_eq_inv_mul, one_div] using hb
                · have hite : ∀ u₁ : Assignment s₁,
                      (if (candVars jss_vals).card = globalPrewitnessSize P ∧
                          candVars jss_vals ⊆ Λ u₁
                       then (1 : ℝ) else 0) = 0 :=
                    fun u₁ => by simp [hc_eq]
                  simp_rw [hite, Finset.sum_const_zero, mul_zero]
                  exact pow_nonneg hp_pos.le _
            calc
              (∑ jss : GlobalCompletionFor Gs P,
                if (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∈ VSet then
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                        (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))
                else 0)
                ≤ (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      (1 / (2 ^ n : ℝ)) *
                        ∑ x : Assignment n,
                          (2 : ℝ) ^ globalPrewitnessSize P * (1 / (2 ^ n : ℝ)) *
                            ∑ y : Assignment n, Φ (Λ u₁) (setStrMix (Λ u₁) x y) := by
                  refine le_trans hdrop_ite ?_
                  refine mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun u₁ _ => ?_) (by positivity)
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
                  exact le_trans (hsearcher_insert u₁ x)
                    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hind_le_Φ u₁ x y)
                      (by positivity))
              _ = (2 : ℝ) ^ globalPrewitnessSize P *
                    (1 / (2 ^ n : ℝ)) *
                    ∑ z : Assignment n,
                      ((1 / (2 ^ s₁ : ℝ)) * ∑ u₁ : Assignment s₁, Φ (Λ u₁) z) := by
                  have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
                  have hper_u : ∀ u₁ : Assignment s₁,
                      (1 / (2 ^ n : ℝ)) *
                        (∑ x : Assignment n,
                          (2 : ℝ) ^ globalPrewitnessSize P * (1 / (2 ^ n : ℝ)) *
                            ∑ y : Assignment n, Φ (Λ u₁) (setStrMix (Λ u₁) x y)) =
                      (2 : ℝ) ^ globalPrewitnessSize P * (1 / (2 ^ n : ℝ)) *
                        ∑ z : Assignment n, Φ (Λ u₁) z := by
                    intro u₁
                    rw [← Finset.mul_sum, sum_setStrMix_decouple (Λ u₁) (Φ (Λ u₁))]
                    field_simp [h2n_ne]
                  simp_rw [hper_u]
                  rw [← Finset.mul_sum, Finset.sum_comm,
                    ← mul_assoc, mul_comm (1 / (2 ^ s₁ : ℝ)), mul_assoc, Finset.mul_sum]
              _ ≤ (2 : ℝ) ^ globalPrewitnessSize P *
                    (1 / (2 ^ n : ℝ)) *
                    ∑ _z : Assignment n, p ^ globalPrewitnessSize P :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hΦ_z_bound z)
                    (by positivity)
              _ = (2 * p) ^ globalPrewitnessSize P := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
                  have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
                  field_simp [h2n_ne]
          have hsum_VSet_eq :
              (∑ W ∈ VSet,
                (1 / (2 ^ s₁ : ℝ)) *
                  ∑ u₁ : Assignment s₁,
                    unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                      (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) =
              ∑ P ∈ PSet,
                ∑ jss : GlobalCompletionFor Gs P,
                  if (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁,
                        unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                          (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))
                  else 0 := by
            have hlhs :
                (∑ W ∈ VSet,
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                        (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) =
                ∑ W : GlobalCompleteWitnessPool Gs R_max t k,
                  if W ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁,
                        unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                          (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))
                  else 0 := by
              simp only [Finset.sum_ite_mem, Finset.univ_inter]
            rw [hlhs, Fintype.sum_sigma]
            symm
            rw [Finset.sum_subset (Finset.subset_univ PSet)]
            intro P _ hP
            refine Finset.sum_eq_zero fun jss _ => ?_
            have hnotV : (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∉ VSet := by
              intro hm
              rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2, _⟩
              exact hP (Finset.mem_filter.mpr ⟨Finset.mem_univ P, h1, h2⟩)
            simp only [hnotV, ↓reduceIte]
          rw [hsum_VSet_eq]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have h24kp_pos : 0 < 24 * (k : ℝ) * p := by positivity
          have h24kp_le1 : 24 * (k : ℝ) * p ≤ 1 := hbig.le
          let roundWeight (rd : Fin Gs.length × GlobalRoundStepsPool t k) : ℝ :=
            ∏ idx : Fin (rd.2.1.val + 1), (1 / (12 * (k : ℝ))) ^ ((rd.2.2 idx).1.1.val + 1)
          have hround_sum_le :
              (∑ rd : Fin Gs.length × GlobalRoundStepsPool t k, roundWeight rd) ≤
                (Gs.length : ℝ) * (4 / 5) := by
            dsimp only [roundWeight]
            rw [Fintype.sum_prod_type]
            have hconst_i : ∀ _i : Fin Gs.length,
                (∑ rs : GlobalRoundStepsPool t k,
                  ∏ idx : Fin (rs.1.val + 1), (1 / (12 * (k : ℝ))) ^ ((rs.2 idx).1.1.val + 1)) ≤
                4 / 5 := by
              intro _
              rw [Fintype.sum_sigma]
              have hprod_eq : ∀ r : Fin t,
                  (∑ fn : Fin (r.val + 1) → GlobalPWStep k,
                    ∏ idx : Fin (r.val + 1), (1 / (12 * (k : ℝ))) ^ ((fn idx).1.1.val + 1)) =
                  (∑ g : GlobalPWStep k, (1 / (12 * (k : ℝ))) ^ (g.1.1.val + 1)) ^ (r.val + 1) := by
                intro r
                rw [(Fintype.prod_sum fun (_ : Fin (r.val + 1)) (g : GlobalPWStep k) =>
                  (1 / (12 * (k : ℝ))) ^ (g.1.1.val + 1)).symm]
                simp
              simp_rw [hprod_eq]
              refine le_trans (Finset.sum_le_sum fun r _ =>
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
                  (globalPWStep_generating_sum_le hk1) (r.val + 1)) ?_
              exact sum_four_ninths_pow_le t
            calc
              (∑ i : Fin Gs.length,
                ∑ rs : GlobalRoundStepsPool t k,
                  ∏ idx : Fin (rs.1.val + 1), (1 / (12 * (k : ℝ))) ^ ((rs.2 idx).1.1.val + 1))
                ≤ ∑ _i : Fin Gs.length, (4 / 5 : ℝ) := Finset.sum_le_sum fun i _ => hconst_i i
              _ = (Gs.length : ℝ) * (4 / 5) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h2p_factor : ∀ P ∈ PSet,
              (2 * p) ^ globalPrewitnessSize P ≤
                (24 * (k : ℝ) * p) ^ t * ∏ c : Fin (P.1.val + 1), roundWeight (P.2 c) := by
            intro P hP
            have hP_lo : t ≤ globalPrewitnessSize P := (Finset.mem_filter.mp hP).2.1
            have heq_base : (2 * p) = (24 * (k : ℝ) * p) * (1 / (12 * (k : ℝ))) := by
              field_simp [hk_pos.ne']; ring
            have hsize_sum : globalPrewitnessSize P =
                ∑ c : Fin (P.1.val + 1),
                  ∑ idx : Fin ((P.2 c).2.1.val + 1), (((P.2 c).2.2 idx).1.1.val + 1) := by
              rw [globalPrewitnessSize_eq_sum]
              simp_rw [globalRoundStepsList_eq_ofFn]
              rw [List.map_ofFn, List.sum_ofFn]
              refine Finset.sum_congr rfl fun c _ => ?_
              dsimp only [Function.comp_apply]
              rw [List.map_ofFn, List.sum_ofFn]
              rfl
            calc
              (2 * p) ^ globalPrewitnessSize P
                = (24 * (k : ℝ) * p) ^ globalPrewitnessSize P *
                    (1 / (12 * (k : ℝ))) ^ globalPrewitnessSize P := by
                  rw [heq_base, mul_pow]
              _ ≤ (24 * (k : ℝ) * p) ^ t *
                    (1 / (12 * (k : ℝ))) ^ globalPrewitnessSize P :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one h24kp_pos.le h24kp_le1 hP_lo) (by positivity)
              _ = (24 * (k : ℝ) * p) ^ t * ∏ c : Fin (P.1.val + 1), roundWeight (P.2 c) := by
                  congr 1
                  rw [hsize_sum, ← Finset.prod_pow_eq_pow_sum]
                  refine Finset.prod_congr rfl fun c _ => ?_
                  rw [← Finset.prod_pow_eq_pow_sum]
          calc
            (∑ P ∈ PSet,
              ∑ jss : GlobalCompletionFor Gs P,
                if (⟨P, jss⟩ : GlobalCompleteWitnessPool Gs R_max t k) ∈ VSet then
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                        (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs P jss)))
                else 0)
              ≤ ∑ P ∈ PSet,
                  (24 * (k : ℝ) * p) ^ t * ∏ c : Fin (P.1.val + 1), roundWeight (P.2 c) :=
                Finset.sum_le_sum fun P hP => le_trans (hper_P P hP) (h2p_factor P hP)
            _ ≤ ∑ P : GlobalPrewitnessPool Gs.length R_max t k,
                  (24 * (k : ℝ) * p) ^ t * ∏ c : Fin (P.1.val + 1), roundWeight (P.2 c) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by
                  dsimp only [roundWeight]; positivity
            _ = (24 * (k : ℝ) * p) ^ t *
                  ∑ R_idx : Fin R_max,
                    (∑ rd : Fin Gs.length × GlobalRoundStepsPool t k, roundWeight rd) ^
                      (R_idx.val + 1) := by
                rw [← Finset.mul_sum, Fintype.sum_sigma]
                congr 1
                refine Finset.sum_congr rfl fun R_idx _ => ?_
                rw [(Fintype.prod_sum fun (_ : Fin (R_idx.val + 1))
                  (rd : Fin Gs.length × GlobalRoundStepsPool t k) => roundWeight rd).symm]
                simp
            _ ≤ (24 * (k : ℝ) * p) ^ t *
                  ∑ R_idx : Fin R_max, ((m : ℝ) ^ R_max * (4 / 5 : ℝ) ^ (R_idx.val + 1)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R_idx _ => ?_)
                  (by positivity)
                calc
                  (∑ rd : Fin Gs.length × GlobalRoundStepsPool t k, roundWeight rd) ^
                      (R_idx.val + 1)
                    ≤ ((Gs.length : ℝ) * (4 / 5)) ^ (R_idx.val + 1) :=
                      pow_le_pow_left₀
                        (Finset.sum_nonneg fun _ _ => by dsimp only [roundWeight]; positivity)
                        hround_sum_le _
                  _ ≤ ((m : ℝ) * (4 / 5)) ^ (R_idx.val + 1) :=
                      pow_le_pow_left₀ (by positivity)
                        (mul_le_mul_of_nonneg_right (by exact_mod_cast hGs_len) (by positivity)) _
                  _ = (m : ℝ) ^ (R_idx.val + 1) * (4 / 5 : ℝ) ^ (R_idx.val + 1) := mul_pow _ _ _
                  _ ≤ (m : ℝ) ^ R_max * (4 / 5 : ℝ) ^ (R_idx.val + 1) :=
                      mul_le_mul_of_nonneg_right
                        (pow_le_pow_right₀ (by exact_mod_cast hm1) R_idx.isLt) (by positivity)
            _ = (24 * (k : ℝ) * p) ^ t *
                  ((m : ℝ) ^ R_max * ∑ R_idx : Fin R_max, (4 / 5 : ℝ) ^ (R_idx.val + 1)) := by
                rw [← Finset.mul_sum]
            _ ≤ (24 * (k : ℝ) * p) ^ t * ((m : ℝ) ^ R_max * 4) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (sum_four_fifths_pow_le R_max) (by positivity))
                  (by positivity)
            _ = 4 * (m : ℝ) ^ R_max * (24 * (k : ℝ) * p) ^ t := by ring
      have hpseudo_per_W : ∀ W ∈ VSet,
          (1 / (2 ^ s₁ : ℝ)) *
              (∑ u₁ : Assignment s₁,
                prgBitExp (X u₁) (fun x => Cslib.Logic.PL.CNF.eval x
                  (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) ≤
            ((1 / (2 ^ s₁ : ℝ)) *
              ∑ u₁ : Assignment s₁,
                unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                  (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) +
            eps := by
        intro W _
        have hper_u : ∀ u₁ : Assignment s₁,
            prgBitExp (X u₁) (fun x => Cslib.Logic.PL.CNF.eval x
                (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))) ≤
              unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))) + eps := by
          intro u₁
          let C_w := globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)
          have hClen : C_w.length ≤ m ^ 2 := by
            calc
              C_w.length ≤ max 1 ((Gs.map dnfLeafCount).sum) :=
                globalWitnessTesterCNF_length_le hGs_nonempty (Λ u₁) _
              _ ≤ m ^ 2 := max_le (Nat.one_le_pow 2 m hm1) hGs_sum_leaf
          have hfool := hX u₁ (fun x => Cslib.Logic.PL.CNF.eval x C_w) ⟨C_w, hClen, rfl⟩
          linarith [(abs_le.mp hfool).2]
        have hsum_le := Finset.sum_le_sum fun u₁ (_ : u₁ ∈ Finset.univ) => hper_u u₁
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat] at hsum_le
        have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 ^ s₁ : ℝ))
        rw [mul_add] at hm
        have hcancel : (1 / (2 ^ s₁ : ℝ)) * ((2 ^ s₁ : ℝ) * eps) = eps := by
          have h2s : (2 ^ s₁ : ℝ) ≠ 0 := by positivity
          field_simp [h2s]
        rwa [hcancel] at hm
      have hbad_le_sum :
          ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
              ¬HasPartialDT w t
                (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))).card : ℝ) /
            (2 ^ (s₁ + s₂) : ℝ) ≤
          ∑ W ∈ VSet,
            (1 / (2 ^ s₁ : ℝ)) *
              ∑ u₁ : Assignment s₁,
                prgBitExp (X u₁) (fun x => Cslib.Logic.PL.CNF.eval x
                  (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))) := by
        have hpt_bad : ∀ (u₁ : Assignment s₁) (u₂ : Assignment s₂),
            (if ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u₁) (X u₁ u₂))))
             then (1 : ℝ) else 0) ≤
              ∑ W ∈ VSet,
                if Cslib.Logic.PL.CNF.eval (X u₁ u₂)
                    (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))
                then (1 : ℝ) else 0 := by
          intro u₁ u₂
          by_cases hbad : ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u₁) (X u₁ u₂))))
          · simp only [hbad, not_false_eq_true, ↓reduceIte]
            let ρ := setStrRestr (Λ u₁) (X u₁ u₂)
            have hfail_Gs : ¬∃ T : DecisionTree n, T.depth ≤ t ∧
                ∀ leaf ∈ dtLeaves T, ∀ G ∈ Gs,
                  dtDepth
                    (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) leaf.1) ≤
                    w :=
              fun h => hbad ((hFs_iff_Gs ρ).mpr h)
            obtain ⟨rds, σ_fin, L_all, hrds1, hrds_hi, hlo_L, hhi_L, hrd_bds, hrun⟩ :=
              exists_powerful_refutation hk1 hw1 ht1 hGs_width hGs_nodup ρ hfail_Gs
            obtain ⟨hL_eq_sum, _, _, hjs_eq_gs⟩ :=
              runGlobalWitnessAux_invariants hGs_width hGs_nodup rds ρ σ_fin L_all hrun
            let packRd : ∀ rd : GlobalExecRound Gs k,
                1 ≤ rd.2.2.length → rd.2.2.length ≤ t → rd.2.1.length = rd.2.2.length →
                Sigma fun pr : Fin Gs.length × GlobalRoundStepsPool t k =>
                  Fin (pr.2.1.val + 1) → Fin (Gs.get pr.1).length
              | ⟨i_c, js_c, gs_c⟩, h1, h2, hjeq =>
                have h1' : 1 ≤ gs_c.length := h1
                have h2' : gs_c.length ≤ t := h2
                have hjeq' : js_c.length = gs_c.length := hjeq
                let r_c : Fin t := ⟨gs_c.length - 1, by omega⟩
                ⟨(i_c, ⟨r_c, fun idx => gs_c[idx.val]'(by
                    have hi := idx.isLt; dsimp only [r_c] at hi; have _ := h1'; omega)⟩),
                 fun idx => js_c[idx.val]'(by
                    have hi := idx.isLt; dsimp only [r_c] at hi; have _ := h1'
                    have _ := hjeq'; omega)⟩
            have hunpack : ∀ (rd : GlobalExecRound Gs k) (h1 : 1 ≤ rd.2.2.length)
                (h2 : rd.2.2.length ≤ t) (hjeq : rd.2.1.length = rd.2.2.length),
                let pk := packRd rd h1 h2 hjeq
                (⟨pk.1.1, List.ofFn pk.2, globalRoundStepsList pk.1.2⟩ : GlobalExecRound Gs k) =
                  rd := by
              rintro ⟨i_c, js_c, gs_c⟩ h1 h2 hjeq
              have h1' : 1 ≤ gs_c.length := h1
              have hjeq' : js_c.length = gs_c.length := hjeq
              dsimp [packRd]
              congr 1
              refine Prod.ext ?_ ?_
              · apply List.ext_getElem (by rw [List.length_ofFn]; dsimp only at *; omega)
                intro k_idx _ _; rw [List.getElem_ofFn]
              · rw [globalRoundStepsList_eq_ofFn]
                apply List.ext_getElem (by rw [List.length_ofFn]; dsimp only at *; omega)
                intro k_idx _ _; rw [List.getElem_ofFn]
            let R_fin : Fin R_max := ⟨rds.length - 1, by dsimp only [R_max]; omega⟩
            have hR_val : R_fin.val + 1 = rds.length := by dsimp only [R_fin]; omega
            let packedAt (c : Fin (R_fin.val + 1)) :=
              have hc_lt : c.val < rds.length := by rw [← hR_val]; exact c.isLt
              let rd := rds[c.val]'hc_lt
              have hb := hrd_bds rd (List.getElem_mem hc_lt)
              have hjeq := hjs_eq_gs rd (List.getElem_mem hc_lt)
              packRd rd hb.1 hb.2 hjeq
            let P₀ : GlobalPrewitnessPool Gs.length R_max t k := ⟨R_fin, fun c => (packedAt c).1⟩
            let jss₀ : GlobalCompletionFor Gs P₀ := fun c => (packedAt c).2
            have hrds_eq : mkGlobalExecRounds Gs P₀ jss₀ = rds := by
              rw [mkGlobalExecRounds_eq_ofFn]
              apply List.ext_getElem (by rw [List.length_ofFn]; dsimp only [P₀]; exact hR_val)
              intro c_idx _ hc2
              rw [List.getElem_ofFn]
              exact hunpack (rds[c_idx]'hc2)
                (hrd_bds _ (List.getElem_mem hc2)).1
                (hrd_bds _ (List.getElem_mem hc2)).2
                (hjs_eq_gs _ (List.getElem_mem hc2))
            have hrun₀ : runGlobalWitnessAux Gs (mkGlobalExecRounds Gs P₀ jss₀) ρ ≠ none := by
              rw [hrds_eq, hrun]; simp
            have hP₀_size : globalPrewitnessSize P₀ = L_all.length := by
              rw [← mkGlobalExecRounds_size_eq Gs P₀ jss₀, hrds_eq, hL_eq_sum]
            have hP₀_lo : t ≤ globalPrewitnessSize P₀ := by omega
            have hP₀_hi : globalPrewitnessSize P₀ ≤ t + k - 1 := by omega
            let W₀ : GlobalCompleteWitnessPool Gs R_max t k := ⟨P₀, jss₀⟩
            have hW₀_mem : W₀ ∈ VSet :=
              mem_validGlobalCompleteWitnesses_of_run hP₀_lo hP₀_hi hrun₀
            have hev₀ :
                Cslib.Logic.PL.CNF.eval (X u₁ u₂)
                  (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W₀.1 W₀.2)) = true :=
              (globalWitnessTesterCNF_eval_iff hGs_width hGs_nodup (Λ u₁) _ (X u₁ u₂)).mpr hrun₀
            have hs := Finset.single_le_sum
              (f := fun W : GlobalCompleteWitnessPool Gs R_max t k =>
                if Cslib.Logic.PL.CNF.eval (X u₁ u₂)
                    (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))
                then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hW₀_mem
            simpa only [hev₀, ↓reduceIte] using hs
          · push Not at hbad
            simp only [hbad, not_true_eq_false, ↓reduceIte]
            refine Finset.sum_nonneg fun _ _ => ?_
            split_ifs <;> norm_num
        have hcard_eq :
            ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
                ¬HasPartialDT w t
                  (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))).card : ℝ) =
              ∑ u₁ : Assignment s₁, ∑ u₂ : Assignment s₂,
                if ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u₁) (X u₁ u₂))))
                then (1 : ℝ) else 0 := by
          have hones : ∀ S : Finset (Assignment s₁ × Assignment s₂),
              (S.card : ℝ) = ∑ _u ∈ S, (1 : ℝ) := fun S => by simp
          rw [hones, Finset.sum_filter]
          exact Fintype.sum_prod_type fun u : Assignment s₁ × Assignment s₂ =>
            if ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))
            then (1 : ℝ) else 0
        have hdiv_rw : ∀ a b : ℝ, a / b = (1 / b) * a := fun a b => by ring
        rw [hcard_eq, hdiv_rw, pow_add, ← one_div_mul_one_div]
        have hsum2 := Finset.sum_le_sum fun u₁ (_ : u₁ ∈ Finset.univ) =>
          Finset.sum_le_sum fun u₂ (_ : u₂ ∈ Finset.univ) => hpt_bad u₁ u₂
        refine le_trans (mul_le_mul_of_nonneg_left hsum2 (by positivity)) (le_of_eq ?_)
        calc
          (((1 / (2 ^ s₁ : ℝ)) * (1 / (2 ^ s₂ : ℝ))) *
              ∑ u₁ : Assignment s₁, ∑ u₂ : Assignment s₂,
                ∑ W ∈ VSet,
                  if Cslib.Logic.PL.CNF.eval (X u₁ u₂)
                      (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))
                  then (1 : ℝ) else 0)
            = (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  (1 / (2 ^ s₂ : ℝ)) *
                    ∑ u₂ : Assignment s₂,
                      ∑ W ∈ VSet,
                        if Cslib.Logic.PL.CNF.eval (X u₁ u₂)
                            (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))
                        then (1 : ℝ) else 0 := by
              rw [mul_assoc, Finset.mul_sum]
          _ = (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  ∑ W ∈ VSet,
                    prgBitExp (X u₁) (fun x => Cslib.Logic.PL.CNF.eval x
                      (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))) := by
              congr 1
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              rfl
          _ = ∑ W ∈ VSet,
                (1 / (2 ^ s₁ : ℝ)) *
                  ∑ u₁ : Assignment s₁,
                    prgBitExp (X u₁) (fun x => Cslib.Logic.PL.CNF.eval x
                      (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))) := by
              rw [Finset.sum_comm (s := Finset.univ) (t := VSet), Finset.mul_sum]
      have hcard_V : (VSet.card : ℝ) ≤ ((m ^ R_max * (24 * m) ^ (t + k) : ℕ) : ℝ) := by
        have hc := card_validGlobalCompleteWitnesses_le Gs hGs_pos hm1 hk1 hGs_len hGs_leaf
          (R_max := R_max) (t := t)
        exact_mod_cast hc
      calc
        ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
            ¬HasPartialDT w t
              (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.1 u.2))))).card : ℝ) /
          (2 ^ (s₁ + s₂) : ℝ)
          ≤ ∑ W ∈ VSet,
              (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  prgBitExp (X u₁) (fun x => Cslib.Logic.PL.CNF.eval x
                    (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2))) :=
            hbad_le_sum
        _ ≤ ∑ W ∈ VSet,
              (((1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                    (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) +
              eps) :=
            Finset.sum_le_sum hpseudo_per_W
        _ = (∑ W ∈ VSet,
              (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  unifBitExp (fun x => Cslib.Logic.PL.CNF.eval x
                    (globalWitnessTesterCNF Gs (Λ u₁) (mkGlobalExecRounds Gs W.1 W.2)))) +
            (VSet.card : ℝ) * eps := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (m : ℝ) ^ R_max * (24 * (k : ℝ) * p) ^ t +
              ((m ^ R_max * (24 * m) ^ (t + k) : ℕ) : ℝ) * eps :=
            add_le_add hunif_sum_bound (mul_le_mul_of_nonneg_right hcard_V heps0)

/-- **Independent Multi-Switching Lemma (Lemma 2, Section 3.3)**:
specializes `lyu_derandomized_multi_switching_lemma` to an independent CNF-fooling generator
`X : Assignment s₂ → Assignment n` (independent of `u₁`). -/
theorem lyu_multi_switching_lemma_independent {n s₁ s₂ m k w t : ℕ} {p eps : ℝ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hw1 : 1 ≤ w) (ht1 : 1 ≤ t) (hp0 : 0 ≤ p) (heps0 : 0 ≤ eps)
    {Fs : List (DNF n)} (hlen : Fs.length ≤ m)
    (hwidth : ∀ F ∈ Fs, F.WidthAtMost k) (hleaf : ∀ F ∈ Fs, dnfLeafCount F ≤ m)
    {Λ : Assignment s₁ → Finset (Fin n)} (hΛ : IsKWisePBounded (t + k) p Λ)
    {X : Assignment s₂ → Assignment n}
    (hX : EpsFools X
      {f : BoolFunc n | ∃ C : CNF n, C.length ≤ m ^ 2 ∧
        (fun x => Cslib.Logic.PL.CNF.eval x C) = f} eps) :
    (Nat.card {u : Assignment s₁ × Assignment s₂ //
        ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (Λ u.1) (X u.2))))} : ℝ) /
      (2 ^ (s₁ + s₂) : ℝ) ≤
      4 * (m : ℝ) ^ (ceilDiv t w) * (24 * (k : ℝ) * p) ^ t +
        ((m ^ (ceilDiv t w) * (24 * m) ^ (t + k) : ℕ) : ℝ) * eps :=
  lyu_derandomized_multi_switching_lemma hk1 hm1 hw1 ht1 hp0 heps0 hlen hwidth hleaf hΛ
    (X := fun _ => X) (fun _ => hX)

end Papers.arxiv_2301_10102
