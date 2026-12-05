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

public import Papers.arxiv_2301_10102.SingleSwitchingTester
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully-Derandomized Single-Switching Lemma (Lemmas 1 and 4)

Formalizes the main theorems of Section 5 of Lyu's paper:
- **Lemma 4 (`lyu_derandomized_switching_lemma_ge`)** and **Lemma 1
  (`lyu_derandomized_switching_lemma`)**: the fully-derandomized single-switching lemma for
  `k`-DNFs under `(t + k)`-wise `p`-bounded `Λ` and conditionally `m`-clause CNF-fooling `X`.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Main Derandomized Single-Switching Lemma (Lemmas 4 and 1) -/

/-- **Fully-Derandomized Single-Switching Lemma (`≥ t` form; Lemma 4 of Lyu §5)**:
for any `k`-DNF `F` of wire-size `dnfLeafCount F ≤ m` (`1 ≤ k, m, t`), if `Λ` is `(t + k)`-wise
`p`-bounded (`0 ≤ p`) and for every seed `u₁`, `X u₁` `eps`-fools CNFs of at most `m` clauses
(`0 ≤ eps`), then
`Pr_{u₁, u₂}[t ≤ dtDepth (F|_{Λ[X, *]})] ≤ (10 * k * p)^t + (4 * m)^(t + k) * eps`. -/
theorem lyu_derandomized_switching_lemma_ge {n s₁ s₂ m k t : ℕ} {p eps : ℝ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (ht1 : 1 ≤ t) (hp0 : 0 ≤ p) (heps0 : 0 ≤ eps)
    {F : DNF n} (hwidth : F.WidthAtMost k) (hleaf : dnfLeafCount F ≤ m)
    {Λ : Assignment s₁ → Finset (Fin n)} (hΛ : IsKWisePBounded (t + k) p Λ)
    {X : Assignment s₁ → Assignment s₂ → Assignment n}
    (hX : ∀ u₁ : Assignment s₁,
      EpsFools (X u₁)
        {f : BoolFunc n | ∃ C : CNF n, C.length ≤ m ∧ (fun x => Cslib.Logic.PL.CNF.eval x C) = f}
        eps) :
    ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
        t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
          (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
      (2 ^ (s₁ + s₂) : ℝ) ≤
      (10 * (k : ℝ) * p) ^ t + ((4 * m : ℕ) : ℝ) ^ (t + k) * eps := by
  classical
  let G := normDNF F
  have hGeval : (fun x => Cslib.Logic.PL.DNF.eval x G) = fun x => Cslib.Logic.PL.DNF.eval x F :=
    eval_normDNF F
  have hGwidth : G.WidthAtMost k := widthAtMost_normDNF hwidth
  have hGnodup : ∀ T ∈ G, (T.map litVar).Nodup := fun _ hT => nodup_of_mem_normDNF hT
  have hGleaf : dnfLeafCount G ≤ m := le_trans (dnfLeafCount_normDNF_le F) hleaf
  by_cases hempT : [] ∈ G
  · have htrue : ∀ x : Assignment n, Cslib.Logic.PL.DNF.eval x G = true := fun x =>
      (Cslib.Logic.PL.DNF.eval_eq_true_iff x G).mpr ⟨[], hempT, rfl⟩
    have hfilt_emp :
        (Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
          t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
            (setStrRestr (Λ u.1) (X u.1 u.2)))) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hdt
      have hconst : restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
          (setStrRestr (Λ u.1) (X u.1 u.2)) = fun _ => true := by
        rw [← hGeval]
        funext y
        exact htrue _
      have hd0 : dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
          (setStrRestr (Λ u.1) (X u.1 u.2))) ≤ 0 := by
        rw [hconst, dtDepth_eq_complexity, Cslib.DecisionTree.complexity_le_iff]
        exact ⟨Cslib.DecisionTree.leaf true, Cslib.DecisionTree.computes_iff.mpr rfl, le_rfl⟩
      omega
    rw [hfilt_emp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hG_nonempty : ∀ T ∈ G, 1 ≤ T.length := by
      intro T hT
      cases T with
      | nil => exact absurd hT hempT
      | cons _ _ => simp
    by_cases hbig : 1 ≤ 10 * (k : ℝ) * p
    · have hcard_le :
          ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
              t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
                (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
            (2 ^ (s₁ + s₂) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hc : (Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
            t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
              (setStrRestr (Λ u.1) (X u.1 u.2)))).card ≤
            2 ^ (s₁ + s₂) := by
          calc
            _ ≤ (Finset.univ : Finset (Assignment s₁ × Assignment s₂)).card :=
                Finset.card_filter_le _ _
            _ = 2 ^ (s₁ + s₂) := by simp [pow_add]
        exact_mod_cast hc
      have h1_pow : (1 : ℝ) ≤ (10 * (k : ℝ) * p) ^ t := one_le_pow₀ hbig
      have h_eps_nn : 0 ≤ ((4 * m : ℕ) : ℝ) ^ (t + k) * eps := by positivity
      linarith
    · push Not at hbig
      let VSet := validCompleteWitnesses G t k
      let tester (u₁ : Assignment s₁) (W : CompleteWitnessPool G t k) : BoolFunc n :=
        fun x => Cslib.Logic.PL.CNF.eval x
          (witnessTesterCNF G (Λ u₁) (List.ofFn W.2) (prewitnessSteps W.1))
      have hunif_sum_bound :
          (∑ W ∈ VSet,
            (1 / (2 ^ s₁ : ℝ)) *
              ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) ≤
          (10 * (k : ℝ) * p) ^ t := by
        by_cases hp_zero : p = 0
        · subst hp_zero
          have hall_zero : ∀ W ∈ VSet,
              (1 / (2 ^ s₁ : ℝ)) * (∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) = 0 := by
            intro W hW
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u₁ _ => ?_)
            rw [unifBitExp_eq_avg]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
            split_ifs with hev
            · exfalso
              have hrun_ne :=
                (witnessTesterCNF_eval_iff G (Λ u₁) (List.ofFn W.2) (prewitnessSteps W.1) x).mp hev
              obtain ⟨⟨ρ_f, L_a⟩, hrun⟩ := Option.ne_none_iff_exists'.mp hrun_ne
              obtain ⟨_, hL_len, hL_nd, hL_free, _, _⟩ :=
                runDNFWitnessAux_invariants hGwidth hGnodup _ _ _ ρ_f L_a hrun
              let B_vars := (L_a.map litVar).toFinset
              have hB_card : B_vars.card = prewitnessSize W.1 := by
                rw [List.toFinset_card_of_nodup hL_nd, List.length_map, hL_len]; rfl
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
              have hmem_filt : u₁ ∈ Finset.univ.filter (fun z => B_vars ⊆ Λ z) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hB_sub⟩
              have hc_pos : 1 ≤ (Finset.univ.filter (fun z => B_vars ⊆ Λ z)).card :=
                Finset.card_pos.mpr ⟨u₁, hmem_filt⟩
              have hpos_div :
                  (0 : ℝ) <
                    ((Finset.univ.filter (fun z => B_vars ⊆ Λ z)).card : ℝ) / (2 ^ s₁ : ℝ) :=
                div_pos (by exact_mod_cast hc_pos) (by positivity)
              linarith
            · rfl
          rw [Finset.sum_congr rfl hall_zero, Finset.sum_const_zero]
          positivity
        · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
          let PSet : Finset (PrewitnessPool t k) :=
            Finset.univ.filter fun P => t ≤ prewitnessSize P ∧ prewitnessSize P ≤ t + k - 1
          have hper_P : ∀ P ∈ PSet,
              (∑ js : Fin (P.1.val + 1) → Fin G.length,
                if (⟨P, js⟩ : CompleteWitnessPool G t k) ∈ VSet then
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)
                else 0) ≤
              (2 * p) ^ prewitnessSize P := by
            intro P hP
            rcases (Finset.mem_filter.mp hP).2 with ⟨hP_lo, hP_hi⟩
            have hdrop_ite :
                (∑ js : Fin (P.1.val + 1) → Fin G.length,
                  if (⟨P, js⟩ : CompleteWitnessPool G t k) ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)
                  else 0) ≤
                (1 / (2 ^ s₁ : ℝ)) *
                  ∑ u₁ : Assignment s₁,
                    (1 / (2 ^ n : ℝ)) *
                      ∑ x : Assignment n,
                        ∑ js : Fin (P.1.val + 1) → Fin G.length,
                          if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                              (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0 := by
              have hterm_le : ∀ js : Fin (P.1.val + 1) → Fin G.length,
                  (if (⟨P, js⟩ : CompleteWitnessPool G t k) ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)
                  else 0) ≤
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      (1 / (2 ^ n : ℝ)) *
                        ∑ x : Assignment n,
                          if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                              (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0 := by
                intro js
                have hrhs_eq :
                    (1 / (2 ^ s₁ : ℝ)) *
                      (∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)) =
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁,
                        (1 / (2 ^ n : ℝ)) *
                          ∑ x : Assignment n,
                            if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                                (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0 := by
                  congr 1
                  refine Finset.sum_congr rfl fun u₁ _ => ?_
                  dsimp only [tester]
                  rw [unifBitExp_eq_avg]
                  congr 1
                  refine Finset.sum_congr rfl fun x _ => ?_
                  simp [witnessTesterCNF_eval_iff]
                split_ifs
                · exact le_of_eq hrhs_eq
                · positivity
              refine le_trans (Finset.sum_le_sum fun js _ => hterm_le js) (le_of_eq ?_)
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_comm
            have hsearcher_insert : ∀ (u₁ : Assignment s₁) (x : Assignment n),
                (∑ js : Fin (P.1.val + 1) → Fin G.length,
                  if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                      (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) ≤
                (2 : ℝ) ^ prewitnessSize P *
                  (1 / (2 ^ n : ℝ)) *
                  ∑ y : Assignment n,
                    if (match witnessSearcher G (prewitnessSteps P) (setStrMix (Λ u₁) x y) with
                        | none => false
                        | some js_list =>
                          decide (∃ o, runDNFWitnessAux G js_list (prewitnessSteps P)
                            (setStrRestr (Λ u₁) x) = some o)) then (1 : ℝ) else 0 := by
              intro u₁ x
              by_cases hex : ∃ js₀ : Fin (P.1.val + 1) → Fin G.length,
                  runDNFWitnessAux G (List.ofFn js₀) (prewitnessSteps P)
                    (setStrRestr (Λ u₁) x) ≠ none
              · rcases hex with ⟨js₀, hjs₀⟩
                obtain ⟨⟨ρ_f, L_a⟩, hrun₀⟩ := Option.ne_none_iff_exists'.mp hjs₀
                have huniq : ∀ js : Fin (P.1.val + 1) → Fin G.length,
                    runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                        (setStrRestr (Λ u₁) x) ≠ none → js = js₀ := by
                  intro js hjs
                  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hjs
                  have hlist := runDNFWitnessAux_unique_js G (prewitnessSteps P)
                    (List.ofFn js) (List.ofFn js₀) _ o (ρ_f, L_a) ho hrun₀
                  funext idx
                  have hget := congrArg (fun L => L[idx.val]?) hlist
                  simp only [List.getElem?_ofFn, idx.isLt, ↓reduceDIte, Option.some.injEq] at hget
                  exact hget
                have hlhs_one :
                    (∑ js : Fin (P.1.val + 1) → Fin G.length,
                      if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                          (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) = 1 := by
                  have hite : ∀ js : Fin (P.1.val + 1) → Fin G.length,
                      (if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                          (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) =
                      if js = js₀ then 1 else 0 := by
                    intro js
                    by_cases h : js = js₀
                    · subst h
                      rw [hrun₀]; simp
                    · have hne : ¬(runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                          (setStrRestr (Λ u₁) x) ≠ none) := fun hn => h (huniq js hn)
                      simp only [hne, h, ↓reduceIte]
                  simp_rw [hite]
                  simp
                rw [hlhs_one]
                have hprob_y := witnessSearcher_uniform_prob_eq hGwidth hGnodup hrun₀
                have hs_eq : ((prewitnessSteps P).map fun s => s.1.val + 1).sum =
                    prewitnessSize P := rfl
                rw [hs_eq] at hprob_y
                have hsub_y :
                    ((Finset.univ.filter fun y : Assignment n =>
                      witnessSearcher G (prewitnessSteps P)
                        ((setStrRestr (Λ u₁) x).fill y) = some (List.ofFn js₀)).card : ℝ) ≤
                    ∑ y : Assignment n,
                      if (match witnessSearcher G (prewitnessSteps P) (setStrMix (Λ u₁) x y) with
                          | none => false
                          | some js_list =>
                            decide (∃ o, runDNFWitnessAux G js_list (prewitnessSteps P)
                              (setStrRestr (Λ u₁) x) = some o)) then (1 : ℝ) else 0 := by
                  have hc_eq :
                      ((Finset.univ.filter fun y : Assignment n =>
                        witnessSearcher G (prewitnessSteps P)
                          ((setStrRestr (Λ u₁) x).fill y) = some (List.ofFn js₀)).card : ℝ) =
                      ∑ y : Assignment n,
                        if witnessSearcher G (prewitnessSteps P)
                          ((setStrRestr (Λ u₁) x).fill y) = some (List.ofFn js₀)
                        then (1 : ℝ) else 0 := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  rw [hc_eq]
                  refine Finset.sum_le_sum fun y _ => ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exfalso
                    rw [apply_setStrRestr] at h1
                    rw [h1] at h2
                    exact h2 (decide_eq_true ⟨(ρ_f, L_a), hrun₀⟩)
                  · exact zero_le_one
                  · exact le_rfl
                have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
                have h1_eq : (1 : ℝ) = (2 : ℝ) ^ prewitnessSize P *
                    (1 / (2 ^ n : ℝ)) *
                    ((Finset.univ.filter fun y : Assignment n =>
                      witnessSearcher G (prewitnessSteps P)
                        ((setStrRestr (Λ u₁) x).fill y) = some (List.ofFn js₀)).card : ℝ) := by
                  have hp_eq : ((Finset.univ.filter fun y : Assignment n =>
                      witnessSearcher G (prewitnessSteps P)
                        ((setStrRestr (Λ u₁) x).fill y) = some (List.ofFn js₀)).card : ℝ) =
                      (1 / 2 : ℝ) ^ prewitnessSize P * (2 ^ n : ℝ) :=
                    (div_eq_iff h2n_pos.ne').mp hprob_y
                  rw [hp_eq]
                  have h2_cancel :
                      (2 : ℝ) ^ prewitnessSize P * (1 / 2 : ℝ) ^ prewitnessSize P = 1 := by
                    rw [← mul_pow]; norm_num
                  calc
                    (1 : ℝ) = ((2 : ℝ) ^ prewitnessSize P * (1 / 2 : ℝ) ^ prewitnessSize P) *
                        ((1 / (2 ^ n : ℝ)) * (2 ^ n : ℝ)) := by
                        rw [h2_cancel, one_div_mul_cancel h2n_pos.ne', mul_one]
                    _ = _ := by ring
                conv_lhs => rw [h1_eq]
                exact mul_le_mul_of_nonneg_left hsub_y
                  (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ prewitnessSize P * (1 / (2 ^ n : ℝ)))
              · push Not at hex
                have hlhs_zero :
                    (∑ js : Fin (P.1.val + 1) → Fin G.length,
                      if runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                          (setStrRestr (Λ u₁) x) ≠ none then (1 : ℝ) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun js _ => by
                    have hnone : ¬(runDNFWitnessAux G (List.ofFn js) (prewitnessSteps P)
                        (setStrRestr (Λ u₁) x) ≠ none) := not_not.mpr (hex js)
                    simp only [hnone, ↓reduceIte]
                rw [hlhs_zero]
                refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ?_)
                split_ifs <;> norm_num
            let candVars (js_list : List (Fin G.length)) : Finset (Fin n) :=
              ((List.zipWith (fun j step => selectPosLits k step.2.1.val (G.get j))
                js_list (prewitnessSteps P)).flatten.map litVar).toFinset
            have hcand_spec : ∀ (u₁ : Assignment s₁) (x : Assignment n)
                (js_list : List (Fin G.length)) (o : Restriction n × List (Literal n)),
                runDNFWitnessAux G js_list (prewitnessSteps P) (setStrRestr (Λ u₁) x) = some o →
                candVars js_list = (o.2.map litVar).toFinset ∧
                (candVars js_list).card = prewitnessSize P ∧
                candVars js_list ⊆ Λ u₁ := by
              intro u₁ x js_list o hrun
              obtain ⟨_, hL_len, hL_nd, hL_free, _, _⟩ :=
                runDNFWitnessAux_invariants hGwidth hGnodup (prewitnessSteps P) js_list
                  (setStrRestr (Λ u₁) x) o.1 o.2 hrun
              have hzip_eq : ∀ (ps' : List (PWStep k)) (js' : List (Fin G.length))
                  (σ : Restriction n) (o' : Restriction n × List (Literal n)),
                  runDNFWitnessAux G js' ps' σ = some o' →
                  (List.zipWith (fun j step => selectPosLits k step.2.1.val (G.get j))
                    js' ps').flatten = o'.2 := by
                intro ps'
                induction ps' with
                | nil =>
                  intro js' σ o' hr
                  cases js' with
                  | nil =>
                    rcases o' with ⟨σ_o, L_o⟩
                    simp only [runDNFWitnessAux_nil_nil, Option.some.injEq, Prod.mk.injEq] at hr
                    rw [← hr.2]; rfl
                  | cons _ _ => simp at hr
                | cons step ps_tl ihp =>
                  intro js' σ o' hr
                  cases js' with
                  | nil => simp at hr
                  | cons j js_tl =>
                    rw [runDNFWitnessAux_cons_cons] at hr
                    split_ifs at hr with hc
                    cases htl : runDNFWitnessAux G js_tl ps_tl
                        (applyLitBits (termFreeLits σ (G.get j)) (List.ofFn step.2.2) σ) with
                    | none => rw [htl] at hr; cases hr
                    | some o_tl =>
                      rw [htl, Option.some.injEq] at hr
                      subst hr
                      simp only [List.zipWith_cons_cons, List.flatten_cons]
                      have hTk : (G.get j).length ≤ k := hGwidth _ (List.get_mem G j)
                      rw [← hc.2.1, selectPosLits_relPosSet_eq σ (G.get j) hTk,
                        ihp js_tl _ o_tl htl]
              have hflat := hzip_eq (prewitnessSteps P) js_list (setStrRestr (Λ u₁) x) o hrun
              have hc_eq : candVars js_list = (o.2.map litVar).toFinset := by
                dsimp only [candVars]; rw [hflat]
              refine ⟨hc_eq, ?_, ?_⟩
              · rw [hc_eq, List.toFinset_card_of_nodup hL_nd, List.length_map, hL_len]; rfl
              · rw [hc_eq]
                intro v hv
                have hn := hL_free v (List.mem_toFinset.mp hv)
                rw [← freeVars_setStrRestr (Λ u₁) x]
                exact Cslib.BitString.PartialAssignment.mem_free.mpr hn
            let Φ (S : Finset (Fin n)) (z : Assignment n) : ℝ :=
              match witnessSearcher G (prewitnessSteps P) z with
              | none => 0
              | some js_list =>
                if (candVars js_list).card = prewitnessSize P ∧ candVars js_list ⊆ S
                then 1 else 0
            have hind_le_Φ : ∀ (u₁ : Assignment s₁) (x y : Assignment n),
                (if (match witnessSearcher G (prewitnessSteps P) (setStrMix (Λ u₁) x y) with
                    | none => false
                    | some js_list =>
                      decide (∃ o, runDNFWitnessAux G js_list (prewitnessSteps P)
                        (setStrRestr (Λ u₁) x) = some o)) then (1 : ℝ) else 0) ≤
                Φ (Λ u₁) (setStrMix (Λ u₁) x y) := by
              intro u₁ x y
              dsimp only [Φ]
              cases hws : witnessSearcher G (prewitnessSteps P) (setStrMix (Λ u₁) x y) with
              | none => dsimp only; norm_num
              | some js_list =>
                dsimp only
                by_cases hex_o : ∃ o, runDNFWitnessAux G js_list (prewitnessSteps P)
                    (setStrRestr (Λ u₁) x) = some o
                · rcases hex_o with ⟨o, ho⟩
                  obtain ⟨_, hcard_c, hsub_c⟩ := hcand_spec u₁ x js_list o ho
                  simp only [hcard_c, hsub_c, and_self, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp only [decide_eq_false hex_o, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
            have hΦ_z_bound : ∀ z : Assignment n,
                (1 / (2 ^ s₁ : ℝ)) * (∑ u₁ : Assignment s₁, Φ (Λ u₁) z) ≤
                  p ^ prewitnessSize P := by
              intro z
              dsimp only [Φ]
              cases hws : witnessSearcher G (prewitnessSteps P) z with
              | none => simp [pow_nonneg hp_pos.le]
              | some js_list =>
                by_cases hc_eq : (candVars js_list).card = prewitnessSize P
                · have hite : ∀ u₁ : Assignment s₁,
                      (if (candVars js_list).card = prewitnessSize P ∧ candVars js_list ⊆ Λ u₁
                       then (1 : ℝ) else 0) =
                      if candVars js_list ⊆ Λ u₁ then 1 else 0 :=
                    fun u₁ => by simp [hc_eq]
                  simp_rw [hite]
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hcard_le_tk : (candVars js_list).card ≤ t + k := by omega
                  have hb := hΛ (candVars js_list) hcard_le_tk
                  rw [hc_eq] at hb
                  simpa [div_eq_inv_mul, one_div] using hb
                · have hite : ∀ u₁ : Assignment s₁,
                      (if (candVars js_list).card = prewitnessSize P ∧ candVars js_list ⊆ Λ u₁
                       then (1 : ℝ) else 0) = 0 :=
                    fun u₁ => by simp [hc_eq]
                  simp_rw [hite, Finset.sum_const_zero, mul_zero]
                  exact pow_nonneg hp_pos.le _
            calc
              (∑ js : Fin (P.1.val + 1) → Fin G.length,
                if (⟨P, js⟩ : CompleteWitnessPool G t k) ∈ VSet then
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)
                else 0)
                ≤ (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁,
                      (1 / (2 ^ n : ℝ)) *
                        ∑ x : Assignment n,
                          (2 : ℝ) ^ prewitnessSize P * (1 / (2 ^ n : ℝ)) *
                            ∑ y : Assignment n, Φ (Λ u₁) (setStrMix (Λ u₁) x y) := by
                  refine le_trans hdrop_ite ?_
                  refine mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun u₁ _ => ?_) (by positivity)
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
                  exact le_trans (hsearcher_insert u₁ x)
                    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hind_le_Φ u₁ x y)
                      (by positivity))
              _ = (2 : ℝ) ^ prewitnessSize P *
                    (1 / (2 ^ n : ℝ)) *
                    ∑ z : Assignment n,
                      ((1 / (2 ^ s₁ : ℝ)) * ∑ u₁ : Assignment s₁, Φ (Λ u₁) z) := by
                  have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
                  have hper_u : ∀ u₁ : Assignment s₁,
                      (1 / (2 ^ n : ℝ)) *
                        (∑ x : Assignment n,
                          (2 : ℝ) ^ prewitnessSize P * (1 / (2 ^ n : ℝ)) *
                            ∑ y : Assignment n, Φ (Λ u₁) (setStrMix (Λ u₁) x y)) =
                      (2 : ℝ) ^ prewitnessSize P * (1 / (2 ^ n : ℝ)) *
                        ∑ z : Assignment n, Φ (Λ u₁) z := by
                    intro u₁
                    rw [← Finset.mul_sum, sum_setStrMix_decouple (Λ u₁) (Φ (Λ u₁))]
                    field_simp [h2n_ne]
                  simp_rw [hper_u]
                  rw [← Finset.mul_sum, Finset.sum_comm,
                    ← mul_assoc, mul_comm (1 / (2 ^ s₁ : ℝ)), mul_assoc, Finset.mul_sum]
              _ ≤ (2 : ℝ) ^ prewitnessSize P *
                    (1 / (2 ^ n : ℝ)) *
                    ∑ _z : Assignment n, p ^ prewitnessSize P :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun z _ => hΦ_z_bound z) (by positivity)
              _ = (2 * p) ^ prewitnessSize P := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
                  have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
                  field_simp [h2n_ne]
          have hsum_VSet_eq :
              (∑ W ∈ VSet,
                (1 / (2 ^ s₁ : ℝ)) *
                  ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) =
              ∑ P ∈ PSet,
                ∑ js : Fin (P.1.val + 1) → Fin G.length,
                  if (⟨P, js⟩ : CompleteWitnessPool G t k) ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)
                  else 0 := by
            have hlhs :
                (∑ W ∈ VSet,
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) =
                ∑ W : CompleteWitnessPool G t k,
                  if W ∈ VSet then
                    (1 / (2 ^ s₁ : ℝ)) *
                      ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)
                  else 0 := by
              simp only [Finset.sum_ite_mem, Finset.univ_inter]
            rw [hlhs, Fintype.sum_sigma]
            symm
            rw [Finset.sum_subset (Finset.subset_univ PSet)]
            · intro P _ hP
              refine Finset.sum_eq_zero fun js _ => ?_
              have hnotV : (⟨P, js⟩ : CompleteWitnessPool G t k) ∉ VSet := by
                intro hm
                rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2, _⟩
                exact hP (Finset.mem_filter.mpr ⟨Finset.mem_univ P, h1, h2⟩)
              simp [hnotV]
          rw [hsum_VSet_eq]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have h10kp_pos : 0 < 10 * (k : ℝ) * p := by positivity
          have h10kp_le1 : 10 * (k : ℝ) * p ≤ 1 := hbig.le
          have h2p_factor : ∀ P ∈ PSet,
              (2 * p) ^ prewitnessSize P ≤
                (10 * (k : ℝ) * p) ^ t *
                  ∏ c : Fin (P.1.val + 1), (1 / (5 * (k : ℝ))) ^ ((P.2 c).1.val + 1) := by
            intro P hP
            have hP_lo : t ≤ prewitnessSize P := (Finset.mem_filter.mp hP).2.1
            have heq_base : (2 * p) = (10 * (k : ℝ) * p) * (1 / (5 * (k : ℝ))) := by
              field_simp [hk_pos.ne']
              ring
            have hsize_sum :
                prewitnessSize P = ∑ c : Fin (P.1.val + 1), ((P.2 c).1.val + 1) := by
              rw [prewitnessSize_eq_sum, prewitnessSteps_eq_ofFn]
              rw [List.map_ofFn, List.sum_ofFn]
              rfl
            calc
              (2 * p) ^ prewitnessSize P
                = (10 * (k : ℝ) * p) ^ prewitnessSize P *
                    (1 / (5 * (k : ℝ))) ^ prewitnessSize P := by
                  rw [heq_base, mul_pow]
              _ ≤ (10 * (k : ℝ) * p) ^ t *
                    (1 / (5 * (k : ℝ))) ^ prewitnessSize P :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one h10kp_pos.le h10kp_le1 hP_lo) (by positivity)
              _ = (10 * (k : ℝ) * p) ^ t *
                    ∏ c : Fin (P.1.val + 1), (1 / (5 * (k : ℝ))) ^ ((P.2 c).1.val + 1) := by
                  rw [hsize_sum, ← Finset.prod_pow_eq_pow_sum]
          calc
            (∑ P ∈ PSet,
              ∑ js : Fin (P.1.val + 1) → Fin G.length,
                if (⟨P, js⟩ : CompleteWitnessPool G t k) ∈ VSet then
                  (1 / (2 ^ s₁ : ℝ)) *
                    ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ ⟨P, js⟩)
                else 0)
              ≤ ∑ P ∈ PSet,
                  (10 * (k : ℝ) * p) ^ t *
                    ∏ c : Fin (P.1.val + 1), (1 / (5 * (k : ℝ))) ^ ((P.2 c).1.val + 1) :=
                Finset.sum_le_sum fun P hP => le_trans (hper_P P hP) (h2p_factor P hP)
            _ ≤ ∑ P : PrewitnessPool t k,
                  (10 * (k : ℝ) * p) ^ t *
                    ∏ c : Fin (P.1.val + 1), (1 / (5 * (k : ℝ))) ^ ((P.2 c).1.val + 1) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
            _ = (10 * (k : ℝ) * p) ^ t *
                  ∑ r : Fin t,
                    (∑ step : PWStep k, (1 / (5 * (k : ℝ))) ^ (step.1.val + 1)) ^ (r.val + 1) := by
                rw [← Finset.mul_sum, Fintype.sum_sigma]
                congr 1
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [(Fintype.prod_sum fun (_ : Fin (r.val + 1)) (step : PWStep k) =>
                  (1 / (5 * (k : ℝ))) ^ (step.1.val + 1)).symm]
                simp
            _ ≤ (10 * (k : ℝ) * p) ^ t * ∑ r : Fin t, (1 / 2 : ℝ) ^ (r.val + 1) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
                exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
                  (pwStep_generating_sum_le_half hk1) _
            _ ≤ (10 * (k : ℝ) * p) ^ t * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have himg : (Finset.range t).image (· + 1) = Finset.Icc 1 t := by
                  ext m
                  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
                  constructor
                  · rintro ⟨a, ha, rfl⟩; omega
                  · intro hm; exact ⟨m - 1, by omega, by omega⟩
                rw [Fin.sum_univ_eq_sum_range (fun a => (1 / 2 : ℝ) ^ (a + 1)) t,
                  ← Finset.sum_image (f := fun m => (1 / 2 : ℝ) ^ m)
                    (fun _ _ _ _ h => Nat.succ.inj h), himg]
                exact sum_half_pow_Icc_le_one t
            _ = (10 * (k : ℝ) * p) ^ t := mul_one _
      have hpseudo_per_W : ∀ W ∈ VSet,
          (1 / (2 ^ s₁ : ℝ)) *
              (∑ u₁ : Assignment s₁, prgBitExp (X u₁) (tester u₁ W)) ≤
            ((1 / (2 ^ s₁ : ℝ)) *
              ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) +
            eps := by
        intro W _
        have hper_u : ∀ u₁ : Assignment s₁,
            prgBitExp (X u₁) (tester u₁ W) ≤ unifBitExp (tester u₁ W) + eps := by
          intro u₁
          let C_w := witnessTesterCNF G (Λ u₁) (List.ofFn W.2) (prewitnessSteps W.1)
          have hClen : C_w.length ≤ m := by
            calc
              C_w.length ≤ max 1 (dnfLeafCount G) :=
                witnessTesterCNF_length_le hG_nonempty (Λ u₁) _ _
              _ ≤ m := max_le hm1 hGleaf
          have hfool := hX u₁ (tester u₁ W) ⟨C_w, hClen, rfl⟩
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
              t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
                (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
            (2 ^ (s₁ + s₂) : ℝ) ≤
          ∑ W ∈ VSet,
            (1 / (2 ^ s₁ : ℝ)) *
              ∑ u₁ : Assignment s₁, prgBitExp (X u₁) (tester u₁ W) := by
        have hpt_bad : ∀ (u₁ : Assignment s₁) (u₂ : Assignment s₂),
            (if t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
                (setStrRestr (Λ u₁) (X u₁ u₂))) then (1 : ℝ) else 0) ≤
              ∑ W ∈ VSet, if tester u₁ W (X u₁ u₂) then (1 : ℝ) else 0 := by
          intro u₁ u₂
          by_cases hbad : t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
              (setStrRestr (Λ u₁) (X u₁ u₂)))
          · simp only [hbad, ↓reduceIte]
            let ρ := setStrRestr (Λ u₁) (X u₁ u₂)
            have heval_cdt : (dnfCDT n G ρ).eval =
                restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F) ρ := by
              rw [← hGeval]
              exact dnfCDT_eval_eq n ρ (by simpa using ρ.free.card_le_univ)
            have hdepth_cdt : t ≤ (dnfCDT n G ρ).depth :=
              le_trans hbad (Cslib.DecisionTree.complexity_le_depth
                (Cslib.DecisionTree.computes_iff.mpr heval_cdt))
            obtain ⟨js_l, ps_l, ρ_fin, L_all, hps1, hps_hi, hsum_lo, hsum_hi, hrun⟩ :=
              exists_runDNFWitnessAux_of_depth_ge hk1 hGwidth n 0 t ρ
                (by omega) (by simpa using hdepth_cdt)
            simp only [Nat.sub_zero] at hps_hi hsum_lo hsum_hi
            have hjs_len : js_l.length = ps_l.length :=
              (runDNFWitnessAux_invariants hGwidth hGnodup ps_l js_l ρ ρ_fin L_all hrun).1
            let r_fin : Fin t := ⟨ps_l.length - 1, by omega⟩
            have hr_val : r_fin.val + 1 = ps_l.length := by dsimp only [r_fin]; omega
            let P₀ : PrewitnessPool t k :=
              ⟨r_fin, fun idx => ps_l[idx.val]'(by rw [← hr_val]; exact idx.isLt)⟩
            let js₀ : Fin (P₀.1.val + 1) → Fin G.length :=
              fun idx => js_l[idx.val]'(by rw [hjs_len, ← hr_val]; exact idx.isLt)
            have hP₀_steps : prewitnessSteps P₀ = ps_l := by
              rw [prewitnessSteps_eq_ofFn]
              dsimp only [P₀]
              apply List.ext_getElem (by rw [List.length_ofFn, hr_val])
              intro idx _ _
              rw [List.getElem_ofFn]
            have hjs₀_list : List.ofFn js₀ = js_l := by
              apply List.ext_getElem
                (by rw [List.length_ofFn]; dsimp only [P₀]; rw [hr_val, hjs_len])
              intro idx _ _
              rw [List.getElem_ofFn]
            have hrun₀ : runDNFWitnessAux G (List.ofFn js₀) (prewitnessSteps P₀) ρ ≠ none := by
              rw [hjs₀_list, hP₀_steps, hrun]; simp
            have hP₀_lo : t ≤ prewitnessSize P₀ := by
              rw [prewitnessSize_eq_sum]; rwa [hP₀_steps]
            have hP₀_hi : prewitnessSize P₀ ≤ t + k - 1 := by
              rw [prewitnessSize_eq_sum]; rwa [hP₀_steps]
            let W₀ : CompleteWitnessPool G t k := ⟨P₀, js₀⟩
            have hW₀_mem : W₀ ∈ VSet :=
              mem_validCompleteWitnesses_of_run hP₀_lo hP₀_hi hrun₀
            have hev₀ : tester u₁ W₀ (X u₁ u₂) = true :=
              (witnessTesterCNF_eval_iff G (Λ u₁) _ _ (X u₁ u₂)).mpr hrun₀
            have hs := Finset.single_le_sum
              (f := fun W : CompleteWitnessPool G t k =>
                if tester u₁ W (X u₁ u₂) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hW₀_mem
            simpa [hev₀] using hs
          · simp only [hbad, ↓reduceIte]
            refine Finset.sum_nonneg fun _ _ => ?_
            split_ifs <;> norm_num
        have hcard_eq :
            ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
                t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
                  (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) =
              ∑ u₁ : Assignment s₁, ∑ u₂ : Assignment s₂,
                if t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
                  (setStrRestr (Λ u₁) (X u₁ u₂))) then (1 : ℝ) else 0 := by
          have hones : ∀ S : Finset (Assignment s₁ × Assignment s₂),
              (S.card : ℝ) = ∑ _u ∈ S, (1 : ℝ) := fun S => by simp
          rw [hones, Finset.sum_filter]
          exact Fintype.sum_prod_type fun u : Assignment s₁ × Assignment s₂ =>
            if t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
              (setStrRestr (Λ u.1) (X u.1 u.2))) then (1 : ℝ) else 0
        have hdiv_rw : ∀ a b : ℝ, a / b = (1 / b) * a := fun a b => by ring
        rw [hcard_eq, hdiv_rw, pow_add, ← one_div_mul_one_div]
        have hsum2 := Finset.sum_le_sum fun u₁ (_ : u₁ ∈ Finset.univ) =>
          Finset.sum_le_sum fun u₂ (_ : u₂ ∈ Finset.univ) => hpt_bad u₁ u₂
        refine le_trans (mul_le_mul_of_nonneg_left hsum2 (by positivity)) (le_of_eq ?_)
        calc
          (((1 / (2 ^ s₁ : ℝ)) * (1 / (2 ^ s₂ : ℝ))) *
              ∑ u₁ : Assignment s₁, ∑ u₂ : Assignment s₂,
                ∑ W ∈ VSet, if tester u₁ W (X u₁ u₂) then (1 : ℝ) else 0)
            = (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  (1 / (2 ^ s₂ : ℝ)) *
                    ∑ u₂ : Assignment s₂,
                      ∑ W ∈ VSet, if tester u₁ W (X u₁ u₂) then (1 : ℝ) else 0 := by
              rw [mul_assoc, Finset.mul_sum]
          _ = (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁,
                  ∑ W ∈ VSet, prgBitExp (X u₁) (tester u₁ W) := by
              congr 1
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              rfl
          _ = ∑ W ∈ VSet,
                (1 / (2 ^ s₁ : ℝ)) *
                  ∑ u₁ : Assignment s₁, prgBitExp (X u₁) (tester u₁ W) := by
              rw [Finset.sum_comm (s := Finset.univ) (t := VSet), Finset.mul_sum]
      have hcard_V : (VSet.card : ℝ) ≤ ((4 * m : ℕ) : ℝ) ^ (t + k) := by
        have hc := card_validCompleteWitnesses_le G (t := t) hm1 hk1 hGleaf
        exact_mod_cast hc
      calc
        ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
            t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
              (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
          (2 ^ (s₁ + s₂) : ℝ)
          ≤ ∑ W ∈ VSet,
              (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁, prgBitExp (X u₁) (tester u₁ W) :=
            hbad_le_sum
        _ ≤ ∑ W ∈ VSet,
              (((1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) + eps) :=
            Finset.sum_le_sum hpseudo_per_W
        _ = (∑ W ∈ VSet,
              (1 / (2 ^ s₁ : ℝ)) *
                ∑ u₁ : Assignment s₁, unifBitExp (tester u₁ W)) +
            (VSet.card : ℝ) * eps := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 * (k : ℝ) * p) ^ t + ((4 * m : ℕ) : ℝ) ^ (t + k) * eps :=
            add_le_add hunif_sum_bound (mul_le_mul_of_nonneg_right hcard_V heps0)

/-- **Fully-Derandomized Single-Switching Lemma (Strict-Inequality Form `dtDepth > t`;
Lemma 1 of Lyu §1)**: immediate corollary of `lyu_derandomized_switching_lemma_ge`. -/
theorem lyu_derandomized_switching_lemma {n s₁ s₂ m k t : ℕ} {p eps : ℝ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (ht1 : 1 ≤ t) (hp0 : 0 ≤ p) (heps0 : 0 ≤ eps)
    {F : DNF n} (hwidth : F.WidthAtMost k) (hleaf : dnfLeafCount F ≤ m)
    {Λ : Assignment s₁ → Finset (Fin n)} (hΛ : IsKWisePBounded (t + k) p Λ)
    {X : Assignment s₁ → Assignment s₂ → Assignment n}
    (hX : ∀ u₁ : Assignment s₁,
      EpsFools (X u₁)
        {f : BoolFunc n | ∃ C : CNF n, C.length ≤ m ∧ (fun x => Cslib.Logic.PL.CNF.eval x C) = f}
        eps) :
    ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
        t < dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
          (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
      (2 ^ (s₁ + s₂) : ℝ) ≤
      (10 * (k : ℝ) * p) ^ t + ((4 * m : ℕ) : ℝ) ^ (t + k) * eps := by
  classical
  have hsub :
      (Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
        t < dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
          (setStrRestr (Λ u.1) (X u.1 u.2)))) ⊆
      (Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
        t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
          (setStrRestr (Λ u.1) (X u.1 u.2)))) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_lt (Finset.mem_filter.mp hu).2⟩
  have hle :
      ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
          t < dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
            (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
        (2 ^ (s₁ + s₂) : ℝ) ≤
      ((Finset.univ.filter fun u : Assignment s₁ × Assignment s₂ =>
          t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
            (setStrRestr (Λ u.1) (X u.1 u.2)))).card : ℝ) /
        (2 ^ (s₁ + s₂) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  exact le_trans hle
    (lyu_derandomized_switching_lemma_ge hk1 hm1 ht1 hp0 heps0 hwidth hleaf hΛ hX)

end Papers.arxiv_2301_10102
