module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13750.ConvexSubproblems
public import Papers.arxiv_2307_13750.SubproblemSolvers

/-!
# Parametric Solution Path Algorithm and Runtime Guarantee

Formalizes Proposition 1 (`prop:complexity`, `main_arXiv.tex:499-501`) and Theorem 1
(`thm_runtime`, `main_arXiv.tex:375-377`) of Salar Fattahi and Andrés Gómez, *"Solution Path
of Time-varying Markov Random Fields with Discrete Regularization"* (`arXiv:2307.13750v1`),
constructing the complete solution path for both $q = 0$ and $q \ge 1$ in $\mathcal{O}(p T^3)$
operations.

## Main declarations

- `solveSubproblemTable`, `buildCoordSolutionPath`, `evalScaled1DSolutionPath`,
  `evalScaled1DSolutionPathTop`, `coordSolutionPathOps`, `buildCoordSolutionPath_spec`,
  `isScaled1DOptimal_evalScaled1DSolutionPath`, `evalScaled1DSolutionPathTop_optimal`,
  `coordSolutionPathOps_le`, `evalCoordProxGLSolutionPath`,
  `isCoordProxGLOptimal_evalCoordProxGLSolutionPath`: Proposition 1 for the 1D parametric path.
- `ProxGLSolutionPath`, `buildProxGLSolutionPath`, `evalProxGLSolutionPath`,
  `proxGLSolutionPathOps`, `isProxGLOptimal_evalProxGLSolutionPath`,
  `proxGLSolutionPathOps_le`, `proxGLSolutionPath_nonvacuous`: Theorem 1 for the full
  `(ProxGL)` estimator across all $\gamma \in [0, 1]$ and $q \in \{0\} \cup [1, \infty)$, with
  distinct non-vacuous $\gamma = 0$ vs. $\gamma = 1$ witnesses on `Fin 2`.

## Source correspondence

- Proposition `prop:complexity` (`main_arXiv.tex:499-501`) -> `buildCoordSolutionPath`,
  `evalScaled1DSolutionPath`, `evalScaled1DSolutionPathTop`, `coordSolutionPathOps`,
  `isScaled1DOptimal_evalScaled1DSolutionPath`, `evalScaled1DSolutionPathTop_optimal`,
  `coordSolutionPathOps_le`.
- Theorem `thm_runtime` (`main_arXiv.tex:375-377`) -> `ProxGLSolutionPath`,
  `buildProxGLSolutionPath`, `evalProxGLSolutionPath`, `isProxGLOptimal_evalProxGLSolutionPath`,
  `proxGLSolutionPathOps_le`.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open Set
open scoped BigOperators

private lemma subproblemObjF_eq_ite {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) :
    subproblemObjF q a b θ = if _ : a < b ∧ b ≤ T + 1 then
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
          temporalPenalty q (θ s.succ - θ s.castSucc)) +
        (if 0 < a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
        (if b < T + 1 then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) else 0 := rfl
private lemma paramValueNu_eq_ite {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (b : ℕ) (k : ℤ) :
    paramValueNu q ℓ u b k = if b ≤ T + 1 then
      ⨅ (θ : Fin (T + 1) → ℝ) (_ : IsCardSubintervalFeasible ℓ u b k θ),
        ENNReal.ofReal (subproblemObjF q 0 b θ) else ⊤ := rfl
private lemma subproblemObjF_nonneg_local {T : ℕ} {q : ℝ} (hq : 0 ≤ q) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ subproblemObjF q a b θ := by
  rw [subproblemObjF_eq_ite]; by_cases h : a < b ∧ b ≤ T + 1
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq _) ?_) ?_
    · split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]
    · split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]
  · simp [h]
private lemma temporalPenalty_zero_le_one_local (x : ℝ) : temporalPenalty 0 x ≤ 1 := by
  by_cases hx : x = 0 <;> [simp [hx]; rw [temporalPenalty_zero_left_of_ne_zero hx]]
private def clampSeg {T : ℕ} (a b : ℕ) (θ : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  if a ≤ (t : ℕ) ∧ (t : ℕ) < b then θ t else 0
private lemma subproblemObjF_eq_sum_clampSeg {T : ℕ} {q : ℝ} (hq : 0 ≤ q) {a b : ℕ}
    (hb : b ≤ T + 1) (θ : Fin (T + 1) → ℝ) :
    subproblemObjF q a b θ =
      ∑ s : Fin T, temporalPenalty q (clampSeg a b θ s.succ - clampSeg a b θ s.castSucc) := by
  by_cases hab : a < b
  · have hpt (m : ℕ) (v : ℝ) : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = m), v) =
        if 0 < m ∧ m ≤ T then v else 0 := by
      split_ifs with hm
      · rw [show Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = m) = {⟨m - 1, by omega⟩} by
          ext s; simp [Fin.ext_iff]; omega]; simp
      · exact Finset.sum_eq_zero fun s hs ↦ by
          simp only [Finset.mem_filter] at hs; have := s.isLt; omega
    have ht (s : Fin T) :
        temporalPenalty q (clampSeg a b θ s.succ - clampSeg a b θ s.castSucc) =
          (if a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b then temporalPenalty q (θ s.succ - θ s.castSucc)
            else 0) + (if (s : ℕ) + 1 = a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
          (if (s : ℕ) + 1 = b then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) := by
      simp only [clampSeg, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
      · simp
      · rw [show s.succ = ⟨a, by omega⟩ from Fin.ext (by simp; omega)]; simp
      · rw [show s.castSucc = ⟨b - 1, by omega⟩ from Fin.ext (by simp; omega)]
        simp [temporalPenalty_neg]
      · simp [temporalPenalty_zero_right hq]
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_filter, hpt]
    simp only [subproblemObjF_eq_ite, hab, hb, and_self, ↓reduceDIte]
    congr 1; · congr 1; simp [show a ≤ T by omega]
    · simp [show (0 < b ∧ b ≤ T) ↔ b < T + 1 by omega]
  · rw [show clampSeg a b θ = 0 from funext fun t ↦ by simp [clampSeg]; omega]
    simp [subproblemObjF_eq_ite, hab, temporalPenalty_zero_right hq]
private lemma glueAtZero_subproblemObjF {T : ℕ} {q : ℝ} (hq : 0 ≤ q) {b : ℕ} {t : Fin (T + 1)}
    (htb : (t : ℕ) < b) (hb : b ≤ T + 1) (θ₁ θ₂ : Fin (T + 1) → ℝ) :
    let θ : Fin (T + 1) → ℝ := fun r ↦ if (r : ℕ) < (t : ℕ) then θ₁ r else if r = t then 0 else θ₂ r
    subproblemObjF q 0 b θ = subproblemObjF q 0 (t : ℕ) θ₁ +
      subproblemObjF q ((t : ℕ) + 1) b θ₂ := by
  intro θ
  rw [subproblemObjF_eq_sum_clampSeg hq hb, subproblemObjF_eq_sum_clampSeg hq (by omega),
    subproblemObjF_eq_sum_clampSeg hq hb, ← Finset.sum_add_distrib]
  have hcl (x : Fin (T + 1)) :
      ((x : ℕ) ≤ (t : ℕ) → clampSeg 0 b θ x = clampSeg 0 (t : ℕ) θ₁ x ∧
        clampSeg ((t : ℕ) + 1) b θ₂ x = 0) ∧
      ((t : ℕ) ≤ (x : ℕ) → clampSeg 0 b θ x = clampSeg ((t : ℕ) + 1) b θ₂ x ∧
        clampSeg 0 (t : ℕ) θ₁ x = 0) := by
    by_cases hxt : (x : ℕ) = (t : ℕ)
    · obtain rfl := Fin.ext hxt; simp [clampSeg, θ]
    · constructor <;> intro _ <;> (simp only [clampSeg, θ]; constructor <;>
        (split_ifs <;> first | rfl | omega))
  refine Finset.sum_congr rfl fun s _ ↦ ?_; by_cases hs : (s : ℕ) < (t : ℕ)
  · rw [((hcl s.succ).1 (by simp; omega)).1, ((hcl s.castSucc).1 (by simp; omega)).1,
      ((hcl s.succ).1 (by simp; omega)).2, ((hcl s.castSucc).1 (by simp; omega)).2, sub_self,
      temporalPenalty_zero_right hq, add_zero]
  · rw [((hcl s.succ).2 (by simp; omega)).1, ((hcl s.castSucc).2 (by simp; omega)).1,
      ((hcl s.succ).2 (by simp; omega)).2, ((hcl s.castSucc).2 (by simp; omega)).2, sub_self,
      temporalPenalty_zero_right hq, zero_add]
private lemma glueAtZero_subintervalFeasible {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {b : ℕ}
    {t : Fin (T + 1)} (h0 : ℓ t ≤ 0 ∧ 0 ≤ u t) {θ₁ θ₂ : Fin (T + 1) → ℝ}
    (h₁ : IsSubintervalFeasible ℓ u 0 (t : ℕ) θ₁)
    (h₂ : IsSubintervalFeasible ℓ u ((t : ℕ) + 1) b θ₂) :
    IsSubintervalFeasible ℓ u 0 b (fun r ↦ if (r : ℕ) < (t : ℕ) then θ₁ r else
      if r = t then 0 else θ₂ r) := fun r hr0 hrb ↦ by
  dsimp only; split_ifs with hlt heq
  · exact h₁ r hr0 hlt
  · subst heq; exact h0
  · exact h₂ r (by have : (r : ℕ) ≠ (t : ℕ) := fun h ↦ heq (Fin.ext h); omega) hrb
private lemma sum_temporalPenalty_zero_filter_lt_le {T b : ℕ} (θ : Fin (T + 1) → ℝ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ (t : ℕ) < b), temporalPenalty 0 (θ t)) ≤
      (b : ℝ) := by
  have hcard : (Finset.univ.filter (fun t : Fin (T + 1) ↦ (t : ℕ) < b)).card ≤ b := by
    rw [← Nat.card_Iio b, ← Finset.card_image_of_injective _ Fin.val_injective]
    refine Finset.card_le_card fun m hm ↦ ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
      Nat.card_Iio] at hm ⊢
    rcases hm with ⟨_, h, rfl⟩; exact h
  refine (Finset.sum_le_sum fun _ _ ↦ temporalPenalty_zero_le_one_local _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
private lemma sum_temporalPenalty_zero_filter_tail_le {T b t : ℕ} (θ : Fin (T + 1) → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ t + 1 ≤ (s : ℕ) ∧ (s : ℕ) < b),
      temporalPenalty 0 (θ s)) ≤ ((b - (t + 1) : ℕ) : ℝ) := by
  have hcard : (Finset.univ.filter (fun s : Fin (T + 1) ↦
      t + 1 ≤ (s : ℕ) ∧ (s : ℕ) < b)).card ≤ b - (t + 1) := by
    rw [← Nat.card_Ico (t + 1) b, ← Finset.card_image_of_injective _ Fin.val_injective]
    refine Finset.card_le_card fun m hm ↦ ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      at hm ⊢; rcases hm with ⟨_, h, rfl⟩; exact h
  refine (Finset.sum_le_sum fun _ _ ↦ temporalPenalty_zero_le_one_local _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
private lemma subproblemObjF_zero_succ_eq {T : ℕ} (q : ℝ) (θ : Fin (T + 1) → ℝ) :
    subproblemObjF q 0 (T + 1) θ = ∑ s : Fin T, temporalPenalty q (θ s.succ - θ s.castSucc) := by
  simp only [subproblemObjF_eq_ite, Nat.succ_pos T, le_rfl, and_self, ↓reduceDIte, lt_irrefl,
    ↓reduceIte, add_zero]
  rw [Finset.filter_true_of_mem fun s : Fin T ↦ fun _ ↦
    ⟨Nat.zero_le _, Nat.add_lt_add_right s.isLt 1⟩]

end Papers.arxiv_2307_13750
end
public section
namespace Papers.arxiv_2307_13750

private lemma foldl_min_pair_coord {α β : Type*} (g : α → ENNReal × β) (init : ENNReal × β) :
    ∀ l : List α, let res := l.foldl (fun acc x ↦ if (g x).1 < acc.1 then g x else acc) init
      res.1 = init.1 ⊓ (⨅ x ∈ l, (g x).1) ∧ (res = init ∨ ∃ x ∈ l, res = g x)
  | [] => by simp
  | a :: l => by
    simp only [List.foldl_cons]
    have hsplit : (⨅ x ∈ a :: l, (g x).1) = (g a).1 ⊓ ⨅ x ∈ l, (g x).1 := le_antisymm
      (le_inf (iInf₂_le a List.mem_cons_self)
        (le_iInf₂ fun x hx ↦ iInf₂_le x (List.mem_cons_of_mem a hx)))
      (le_iInf₂ fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | h <;>
        [exact inf_le_left; exact inf_le_of_right_le (iInf₂_le x h)])
    split_ifs with ha
    · obtain ⟨h1, h2⟩ := foldl_min_pair_coord g (g a) l
      refine ⟨?_, ?_⟩
      · rw [h1, hsplit, ← inf_assoc, inf_of_le_right ha.le]
      · rcases h2 with hinit | ⟨x, hx, he⟩
        · exact .inr ⟨a, List.mem_cons_self, hinit⟩
        · exact .inr ⟨x, List.mem_cons_of_mem a hx, he⟩
    · obtain ⟨h1, h2⟩ := foldl_min_pair_coord g init l
      refine ⟨?_, ?_⟩
      · rw [h1, hsplit, ← inf_assoc, inf_of_le_left (not_lt.mp ha)]
      · exact h2.imp id fun ⟨x, hx, he⟩ ↦ ⟨x, List.mem_cons_of_mem a hx, he⟩

private lemma foldl_min_nat_pair {α β : Type*} (g : α → ℕ × β) (init : ℕ × β) :
    ∀ l : List α, let res := l.foldl (fun acc x ↦ if (g x).1 < acc.1 then g x else acc) init
      (res.1 ≤ init.1 ∧ ∀ x ∈ l, res.1 ≤ (g x).1) ∧ (res = init ∨ ∃ x ∈ l, res = g x)
  | [] => ⟨⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩, .inl rfl⟩
  | a :: l => by
    simp only [List.foldl_cons]; split_ifs with ha
    · obtain ⟨⟨h1, hl⟩, h2⟩ := foldl_min_nat_pair g (g a) l
      refine ⟨⟨h1.trans ha.le, fun x hx ↦ ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'; exacts [h1, hl x hx']
      · rcases h2 with hinit | ⟨x, hx, he⟩
        exacts [.inr ⟨a, List.mem_cons_self, hinit⟩, .inr ⟨x, List.mem_cons_of_mem a hx, he⟩]
    · obtain ⟨⟨h1, hl⟩, h2⟩ := foldl_min_nat_pair g init l
      refine ⟨⟨h1, fun x hx ↦ ?_⟩, h2.imp id fun ⟨x, hx, he⟩ ↦ ⟨x, List.mem_cons_of_mem a hx, he⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'; exacts [h1.trans (not_lt.mp ha), hl x hx']

/-- Pairwise subproblem solver table $(f(a, b), \theta^{(a,b)})$ for $0 \le a < b \le T + 1$
and $q \in \{0\} \cup [1, \infty)$. -/
noncomputable def solveSubproblemTable {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) :
    ℝ × (Fin (T + 1) → ℝ) :=
  if q = 0 then
    let res := l0GreedyPrefixScan ℓ u a b
    ((res.1 : ℝ), res.2)
  else computeConvexSubproblemTable T q ℓ u a b

private lemma solveSubproblemTable_optimal {T : ℕ} {q : ℝ} (hq : q = 0 ∨ 1 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    let res := solveSubproblemTable q ℓ u a b
    IsSubintervalFeasible ℓ u a b res.2 ∧ subproblemObjF q a b res.2 = res.1 ∧
      res.1 = subproblemValueF q ℓ u a b := by
  rcases hq with rfl | hq1
  · simp only [solveSubproblemTable, ↓reduceIte]
    obtain ⟨hv, hf, ho⟩ := l0GreedyPrefixScan_optimal hℓu hab hb
    exact ⟨hf, ho.trans hv.symm, hv⟩
  · have hq0 : q ≠ 0 := by linarith
    simp only [solveSubproblemTable, hq0, ↓reduceIte]
    exact computeConvexSubproblemTable_optimal hq1 hℓu hab hb

private noncomputable def parametricPathStep {T : ℕ} (ℓ u : Fin (T + 1) → ℝ)
    (fTab : ℕ → ℕ → ℝ × (Fin (T + 1) → ℝ)) (b₀ : ℕ)
    (ν : ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ)) (b' : ℕ) (k' : ℤ) :
    ENNReal × (Fin (T + 1) → ℝ) :=
  if _ : b' = b₀ + 1 ∧ b' ≤ T + 1 then
    if k' < 0 then (⊤, 0)
    else if (b' : ℤ) ≤ k' then (ENNReal.ofReal (fTab 0 b').1, (fTab 0 b').2)
    else
      let cand (i : Fin (b₀ + 1)) : ENNReal × (Fin (T + 1) → ℝ) :=
        if ℓ ⟨(i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨(i : ℕ), by omega⟩ then
          let p1 := ν (i : ℕ) (k' - ((b' : ℤ) - ((i : ℕ) : ℤ) - 1))
          let suf := if (i : ℕ) + 1 < b' then (ENNReal.ofReal (fTab ((i : ℕ) + 1) b').1,
            (fTab ((i : ℕ) + 1) b').2) else (0, 0)
          (p1.1 + suf.1, fun r : Fin (T + 1) ↦
            if (r : ℕ) < (i : ℕ) then p1.2 r else if (r : ℕ) = (i : ℕ) then 0 else suf.2 r)
        else (⊤, 0)
      (List.finRange (b₀ + 1)).foldl (fun acc i ↦ if (cand i).1 < acc.1 then cand i else acc) (⊤, 0)
  else ν b' k'

private noncomputable def parametricPathDP {T : ℕ} (ℓ u : Fin (T + 1) → ℝ)
    (fTab : ℕ → ℕ → ℝ × (Fin (T + 1) → ℝ)) (b : ℕ) (k : ℤ) : ENNReal × (Fin (T + 1) → ℝ) :=
  Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
    (fun b' k' ↦ if b' = 0 ∧ 0 ≤ k' then (0, 0) else (⊤, 0))
    (parametricPathStep ℓ u fTab) (min b (T + 1)) b k

/-- Precomputes the full 1D parametric solution path $\{(\nu(T + 1, k), \theta^{(k)})\}_{k=0}^{T+1}$
in $\mathcal{O}(T^3)$ operations independently of $\gamma$ (`prop:complexity`). -/
noncomputable def buildCoordSolutionPath {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) :
    Fin (T + 2) → ENNReal × (Fin (T + 1) → ℝ) :=
  let fTab := fun a b ↦ solveSubproblemTable q ℓ u a b
  fun k ↦ parametricPathDP ℓ u fTab (T + 1) (k : ℤ)

/-- Evaluates the precomputed 1D solution path at any finite parameter $\bar\gamma \ge 0$. -/
noncomputable def evalScaled1DSolutionPath {T : ℕ}
    (path : Fin (T + 2) → ENNReal × (Fin (T + 1) → ℝ)) (γBar : ℝ) : Fin (T + 1) → ℝ :=
  ((List.finRange (T + 2)).foldl (fun acc (k : Fin (T + 2)) ↦
    let cost := ENNReal.ofReal (γBar * (k : ℝ)) + (path k).1
    if cost < acc.1 then (cost, (path k).2) else acc) ((⊤, 0) : ENNReal × (Fin (T + 1) → ℝ))).2

private noncomputable def topCand {T : ℕ}
    (path : Fin (T + 2) → ENNReal × (Fin (T + 1) → ℝ)) (k : Fin (T + 2)) :
    ℕ × (Fin (T + 1) → ℝ) :=
  if (path k).1 < ⊤ then ((k : ℕ), (path k).2) else (T + 2, 0)

/-- Evaluates the $\bar\gamma = \infty$ limit of the 1D solution path by picking the minimum
cardinality $k$ with finite cost `(path k).1 < ⊤` (`main_arXiv.tex:500`). -/
noncomputable def evalScaled1DSolutionPathTop {T : ℕ}
    (path : Fin (T + 2) → ENNReal × (Fin (T + 1) → ℝ)) : Fin (T + 1) → ℝ :=
  ((List.finRange (T + 2)).foldl
    (fun acc k ↦ if (topCand path k).1 < acc.1 then topCand path k else acc) (T + 2, 0)).2

/-- Total arithmetic/comparison operations for `buildCoordSolutionPath` at exponent $q$. -/
noncomputable def coordSolutionPathOps (q : ℝ) (T : ℕ) : ℕ :=
  (if q = 0 then l0TableSteps T else convexSubproblemOps T) + parametricDPComparisons T

/-- `buildCoordSolutionPath` recovers $\nu(T + 1, k)$ and an optimal trajectory for every
cardinality budget $k \in \{0, \dots, T + 1\}$ (`prop:complexity`). -/
theorem buildCoordSolutionPath_spec {T : ℕ} {q : ℝ} (hq : q = 0 ∨ 1 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t) (k : Fin (T + 2)) :
    (buildCoordSolutionPath q ℓ u k).1 = paramValueNu q ℓ u (T + 1) (k : ℤ) ∧
      ((buildCoordSolutionPath q ℓ u k).1 < ⊤ →
        IsCardSubintervalFeasible ℓ u (T + 1) (k : ℤ) (buildCoordSolutionPath q ℓ u k).2 ∧
          ENNReal.ofReal (subproblemObjF q 0 (T + 1) (buildCoordSolutionPath q ℓ u k).2) =
            paramValueNu q ℓ u (T + 1) (k : ℤ)) := by
  classical
  have hq0 : 0 ≤ q := by rcases hq with rfl | h <;> linarith
  let fTab := fun a b ↦ solveSubproblemTable q ℓ u a b
  have hdp : ∀ (B b : ℕ) (k' : ℤ), b ≤ B → B ≤ T + 1 →
      let p := Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
        (fun b' k'' ↦ if b' = 0 ∧ 0 ≤ k'' then (0, 0) else (⊤, 0))
        (parametricPathStep ℓ u fTab) B b k'
      p.1 = paramValueNu q ℓ u b k' ∧ (p.1 < ⊤ →
        IsCardSubintervalFeasible ℓ u b k' p.2 ∧
          ENNReal.ofReal (subproblemObjF q 0 b p.2) = paramValueNu q ℓ u b k') := by
    intro B; induction B with
    | zero =>
      intro b k' hbB _
      obtain rfl := Nat.eq_zero_of_le_zero hbB
      change (if 0 = 0 ∧ 0 ≤ k' then ((0 : ENNReal), (0 : Fin (T + 1) → ℝ)) else (⊤, 0)).1 =
        paramValueNu q ℓ u 0 k' ∧ _
      split_ifs with hk
      · refine ⟨(paramValueNu_zero_of_nonneg q ℓ u hk.2).symm, fun _ ↦ ?_⟩
        refine ⟨⟨fun _ _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩, ?_⟩
        · simp [show (k' : ℝ) ≥ 0 by exact_mod_cast hk.2]
        · rw [paramValueNu_zero_of_nonneg q ℓ u hk.2, subproblemObjF_eq_ite]; simp
      · have hkn : k' < 0 := by omega
        refine ⟨(paramValueNu_of_neg q ℓ u 0 hkn).symm, fun h ↦ ?_⟩
        exact absurd h (by simp [hkn.not_ge])
    | succ b₀ ih =>
      intro b k' hbB hBT; dsimp only; rw [parametricPathStep]
      split_ifs with hb hkneg hbk
      · obtain ⟨rfl, _⟩ := hb
        exact ⟨(paramValueNu_of_neg q ℓ u _ hkneg).symm, fun h ↦ (lt_irrefl _ h).elim⟩
      · obtain ⟨rfl, _⟩ := hb
        obtain ⟨hf, ho, hv⟩ := solveSubproblemTable_optimal hq hℓu (Nat.succ_pos b₀) hBT
        have hnu := paramValueNu_eq_ofReal_subproblemValueF hq0 hℓu hBT hbk
        refine ⟨by dsimp [fTab]; rw [hv, hnu], fun _ ↦ ⟨⟨hf, ?_⟩, ?_⟩⟩
        · exact (sum_temporalPenalty_zero_filter_lt_le _).trans (by exact_mod_cast hbk)
        · dsimp [fTab]; rw [ho, hv, hnu]
      · obtain ⟨rfl, _⟩ := hb
        let cand (i : Fin (b₀ + 1)) : ENNReal × (Fin (T + 1) → ℝ) :=
          if ℓ ⟨(i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨(i : ℕ), by omega⟩ then
            let p1 := Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
              (fun b' k'' ↦ if b' = 0 ∧ 0 ≤ k'' then (0, 0) else (⊤, 0))
              (parametricPathStep ℓ u fTab) b₀ (i : ℕ) (k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1))
            let suf := if (i : ℕ) + 1 < b₀ + 1 then
              (ENNReal.ofReal (fTab ((i : ℕ) + 1) (b₀ + 1)).1, (fTab ((i : ℕ) + 1) (b₀ + 1)).2)
              else (0, 0)
            (p1.1 + suf.1, fun r : Fin (T + 1) ↦
              if (r : ℕ) < (i : ℕ) then p1.2 r else if (r : ℕ) = (i : ℕ) then 0 else suf.2 r)
          else (⊤, 0)
        obtain ⟨hmin, hch⟩ := foldl_min_pair_coord cand (⊤, 0) (List.finRange (b₀ + 1))
        have ih_i (i : Fin (b₀ + 1)) := ih (i : ℕ) (k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1))
          (Nat.le_of_lt_succ i.isLt) (by omega)
        have hsuf (i : Fin (b₀ + 1)) :
            (if (i : ℕ) + 1 < b₀ + 1 then ENNReal.ofReal (fTab ((i : ℕ) + 1) (b₀ + 1)).1 else 0) =
              ENNReal.ofReal (subproblemValueF q ℓ u ((i : ℕ) + 1) (b₀ + 1)) := by
          by_cases him : (i : ℕ) + 1 < b₀ + 1
          · simp only [him, ↓reduceIte, fTab]
            rw [(solveSubproblemTable_optimal hq hℓu him hBT).2.2]
          · simp only [him, ↓reduceIte]; rw [subproblemValueF_of_le q ℓ u (by omega),
              ENNReal.ofReal_zero]
        have hk_eq : (k'.toNat : ℤ) = k' := Int.toNat_of_nonneg (by omega)
        have hrec := paramValueNu_eq_iInf_recursion hq0 hℓu (k := k'.toNat) (by omega) hBT
        rw [hk_eq] at hrec
        have hval : ((List.finRange (b₀ + 1)).foldl
            (fun acc i ↦ if (cand i).1 < acc.1 then cand i else acc) (⊤, 0)).1 =
            paramValueNu q ℓ u (b₀ + 1) k' := by
          rw [hmin, top_inf_eq, hrec]; refine le_antisymm ?_ ?_
          · refine le_iInf fun t ↦ le_iInf fun htb ↦ le_iInf fun h0 ↦ ?_
            let i : Fin (b₀ + 1) := ⟨(t : ℕ), htb⟩
            have hteq : (⟨(i : ℕ), by omega⟩ : Fin (T + 1)) = t := Fin.ext rfl
            have hcand_eq : (cand i).1 =
                (Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
                  (fun b' k'' ↦ if b' = 0 ∧ 0 ≤ k'' then (0, 0) else (⊤, 0))
                  (parametricPathStep ℓ u fTab) b₀ (i : ℕ)
                  (k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1))).1 +
                (if (i : ℕ) + 1 < b₀ + 1 then
                  ENNReal.ofReal (fTab ((i : ℕ) + 1) (b₀ + 1)).1 else 0) := by
              dsimp only [cand]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hteq.symm ▸ h0) hc]
              by_cases him : (i : ℕ) + 1 < b₀ + 1 <;> simp [him]
            refine (iInf₂_le i (List.mem_finRange i)).trans_eq ?_
            rw [hcand_eq, (ih_i i).1, hsuf i]; rfl
          · refine le_iInf₂ fun i _ ↦ ?_
            by_cases h0 : ℓ ⟨(i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨(i : ℕ), by omega⟩
            · have hcand_eq : (cand i).1 =
                  (Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
                    (fun b' k'' ↦ if b' = 0 ∧ 0 ≤ k'' then (0, 0) else (⊤, 0))
                    (parametricPathStep ℓ u fTab) b₀ (i : ℕ)
                    (k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1))).1 +
                  (if (i : ℕ) + 1 < b₀ + 1 then
                    ENNReal.ofReal (fTab ((i : ℕ) + 1) (b₀ + 1)).1 else 0) := by
                dsimp only [cand]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc]
                by_cases him : (i : ℕ) + 1 < b₀ + 1 <;> simp [him]
              rw [hcand_eq, (ih_i i).1, hsuf i]
              exact iInf_le_of_le ⟨(i : ℕ), by omega⟩ (iInf_le_of_le i.isLt (iInf_le _ h0))
            · have hcand_top : (cand i).1 = ⊤ := by
                dsimp only [cand]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0]
              rw [hcand_top]; exact le_top
        refine ⟨hval, fun hlt ↦ ?_⟩
        set res := (List.finRange (b₀ + 1)).foldl
          (fun acc i ↦ if (cand i).1 < acc.1 then cand i else acc) (⊤, 0)
        change res.1 < ⊤ at hlt
        change IsCardSubintervalFeasible ℓ u (b₀ + 1) k' res.2 ∧
          ENNReal.ofReal (subproblemObjF q 0 (b₀ + 1) res.2) = paramValueNu q ℓ u (b₀ + 1) k'
        rcases hch with htop | ⟨i, _, hres⟩
        · rw [htop] at hlt; exact (lt_irrefl _ hlt).elim
        · have hres' : res = cand i := hres
          have h0 : ℓ ⟨(i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨(i : ℕ), by omega⟩ := by
            by_contra hc
            have hct : (cand i).1 = ⊤ := by
              dsimp [cand]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
            rw [hres', hct] at hlt; exact (lt_irrefl _ hlt).elim
          have hci : cand i =
              let p1 := Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
                (fun b' k'' ↦ if b' = 0 ∧ 0 ≤ k'' then (0, 0) else (⊤, 0))
                (parametricPathStep ℓ u fTab) b₀ (i : ℕ) (k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1))
              let suf := if (i : ℕ) + 1 < b₀ + 1 then
                (ENNReal.ofReal (fTab ((i : ℕ) + 1) (b₀ + 1)).1, (fTab ((i : ℕ) + 1) (b₀ + 1)).2)
                else (0, 0)
              (p1.1 + suf.1, fun r : Fin (T + 1) ↦
                if (r : ℕ) < (i : ℕ) then p1.2 r
                else if (r : ℕ) = (i : ℕ) then 0 else suf.2 r) := by
            dsimp [cand]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc
          have hlt' : res.1 < ⊤ := hlt
          rw [hres', hci] at hlt'
          obtain ⟨hlt1, _⟩ := ENNReal.add_lt_top.mp hlt'
          obtain ⟨⟨h1f, h1c⟩, h1o⟩ := (ih_i i).2 hlt1
          let t : Fin (T + 1) := ⟨(i : ℕ), by omega⟩
          let suf := if (i : ℕ) + 1 < b₀ + 1 then
            (ENNReal.ofReal (fTab ((i : ℕ) + 1) (b₀ + 1)).1, (fTab ((i : ℕ) + 1) (b₀ + 1)).2)
            else (0, 0)
          have h2 : IsSubintervalFeasible ℓ u ((t : ℕ) + 1) (b₀ + 1) suf.2 ∧
              ENNReal.ofReal (subproblemObjF q ((t : ℕ) + 1) (b₀ + 1) suf.2) = suf.1 := by
            by_cases him : (i : ℕ) + 1 < b₀ + 1
            · obtain ⟨h2f, h2o, _⟩ := solveSubproblemTable_optimal hq hℓu him hBT
              exact ⟨by simpa [suf, him, t, fTab] using h2f,
                by simp only [suf, him, ↓reduceIte, t, fTab]; rw [h2o]⟩
            · simp only [suf, him, ↓reduceIte, t]
              exact ⟨fun _ h1 h2 ↦ (by omega),
                by rw [subproblemObjF_eq_ite]; simp [show ¬(i : ℕ) + 1 < b₀ + 1 by omega]⟩
          let p1 := Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal × (Fin (T + 1) → ℝ))
            (fun b' k'' ↦ if b' = 0 ∧ 0 ≤ k'' then (0, 0) else (⊤, 0))
            (parametricPathStep ℓ u fTab) b₀ (i : ℕ) (k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1))
          let θ : Fin (T + 1) → ℝ := fun r ↦
            if (r : ℕ) < (t : ℕ) then p1.2 r else if r = t then 0 else suf.2 r
          have hres2 : res.2 = θ := by
            rw [hres', hci]; ext r; simp only [θ, t, Fin.ext_iff]; rfl
          rw [hres2]
          refine ⟨⟨glueAtZero_subintervalFeasible h0 h1f h2.1, ?_⟩, ?_⟩
          · have hsp : (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < b₀ + 1),
                temporalPenalty 0 (θ s)) =
                (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < (t : ℕ)),
                  temporalPenalty 0 (p1.2 s)) +
                ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦
                  (t : ℕ) + 1 ≤ (s : ℕ) ∧ (s : ℕ) < b₀ + 1), temporalPenalty 0 (suf.2 s) := by
              simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hst : s = t
              · subst hst; have hs_lt : (t : ℕ) < b₀ + 1 := i.isLt
                simp [θ, show (t : ℕ) < b₀ + 1 from hs_lt]
              · have hsne : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h)
                by_cases hlt'' : (s : ℕ) < (t : ℕ)
                · have hs_lt_b : (s : ℕ) < b₀ + 1 := hlt''.trans i.isLt
                  have hlt_fin : s < t := Fin.lt_def.mpr hlt''
                  simp [θ, hlt'', hs_lt_b, hlt_fin, show ¬((t : ℕ) + 1 ≤ (s : ℕ)) by omega]
                · have hs_ge : (t : ℕ) + 1 ≤ (s : ℕ) := by omega
                  have hnlt_fin : ¬s < t := not_lt.mpr (Fin.le_def.mpr (by omega))
                  by_cases hsb' : (s : ℕ) < b₀ + 1
                  · simp [θ, hlt'', hst, hsb', hs_ge, hnlt_fin]
                  · simp [hlt'', hsb']
            have htl := sum_temporalPenalty_zero_filter_tail_le (T := T) (b := b₀ + 1)
              (t := (t : ℕ)) suf.2
            have hcast : ((k' - ((b₀ + 1 : ℤ) - ((i : ℕ) : ℤ) - 1) : ℤ) : ℝ) +
                (((b₀ + 1) - ((t : ℕ) + 1) : ℕ) : ℝ) = (k' : ℝ) := by
              have := i.isLt; rw [Nat.cast_sub (by simp [t]; omega)]; push_cast [t]; ring
            linarith
          · have hgl := glueAtZero_subproblemObjF hq0 (b := b₀ + 1) (t := t)
              (by have := i.isLt; simp [t]; omega) hBT p1.2 suf.2
            have hres1 : res.1 = p1.1 + suf.1 := by rw [hres', hci]
            rw [hgl, ENNReal.ofReal_add (subproblemObjF_nonneg_local hq0 _ _ _)
              (subproblemObjF_nonneg_local hq0 _ _ _), h1o, h2.2, ← (ih_i i).1, ← hres1, hval]
      · exact ih b k' (by omega) (by omega)
  simpa [buildCoordSolutionPath, parametricPathDP, fTab] using
    hdp (T + 1) (T + 1) (k : ℤ) le_rfl le_rfl

/-- Evaluating `buildCoordSolutionPath` at any $\bar\gamma \ge 0$ yields a globally optimal solution
for `scaled1DObjective γBar q` (`prop:complexity`). -/
theorem isScaled1DOptimal_evalScaled1DSolutionPath {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar)
    (hq : q = 0 ∨ 1 ≤ q) {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t) :
    IsScaled1DOptimal γBar q ℓ u
      (evalScaled1DSolutionPath (buildCoordSolutionPath q ℓ u) γBar) := by
  have hq0 : 0 ≤ q := by rcases hq with rfl | h <;> linarith
  let path := buildCoordSolutionPath q ℓ u
  let g (k : Fin (T + 2)) : ENNReal × (Fin (T + 1) → ℝ) :=
    (ENNReal.ofReal (γBar * (k : ℝ)) + (path k).1, (path k).2)
  obtain ⟨hmin, hch⟩ := foldl_min_pair_coord g (⊤, 0) (List.finRange (T + 2))
  have hspec (k : Fin (T + 2)) := buildCoordSolutionPath_spec hq hℓu k
  have hdp : ((List.finRange (T + 2)).foldl (fun acc x ↦ if (g x).1 < acc.1 then g x else acc)
      (⊤, 0)).1 = ENNReal.ofReal (dpValueV γBar q ℓ u 0 (T + 1)) := by
    rw [hmin, top_inf_eq, ofReal_dpValueV_zero_succ_eq_iInf_paramValueNu hγ hq0 hℓu]
    refine le_antisymm
      (le_iInf fun k ↦ (iInf₂_le k (List.mem_finRange k)).trans_eq (by dsimp [g]; rw [(hspec k).1]))
      (le_iInf₂ fun k _ ↦ by dsimp [g]; rw [(hspec k).1]; exact iInf_le _ k)
  rcases hch with htop | ⟨k, _, hk⟩
  · have hlt : ENNReal.ofReal (dpValueV γBar q ℓ u 0 (T + 1)) < ⊤ := ENNReal.ofReal_lt_top
    rw [← hdp, htop] at hlt; exact (lt_irrefl _ hlt).elim
  · have hlt : (g k).1 < ⊤ := by rw [← hk, hdp]; exact ENNReal.ofReal_lt_top
    have hpk_lt : (path k).1 < ⊤ := (ENNReal.add_lt_top.mp hlt).2
    obtain ⟨hcard, hobj⟩ := (hspec k).2 hpk_lt
    have hres_eq : evalScaled1DSolutionPath path γBar = (path k).2 := by
      change ((List.finRange (T + 2)).foldl (fun acc x ↦ if (g x).1 < acc.1 then g x else acc)
        (⊤, 0)).2 = (path k).2
      rw [hk]
    rw [hres_eq]
    have hfeas : IsIntervalFeasible ℓ u (path k).2 := fun t ↦ hcard.1 t (Nat.zero_le _) t.isLt
    refine ⟨hfeas, fun θ hθ ↦ ?_⟩
    have hv_le : dpValueV γBar q ℓ u 0 (T + 1) ≤ scaled1DObjective γBar q θ :=
      (isGLB_dpValueV_zero_succ hγ hq0 hℓu).1 ⟨θ, hθ, rfl⟩
    have hcard_le : (∑ t : Fin (T + 1), temporalPenalty 0 ((path k).2 t)) ≤ (k : ℝ) := by
      have hcd := hcard.2
      rwa [show (Finset.univ.filter fun t : Fin (T + 1) ↦ (t : ℕ) < T + 1) = Finset.univ from
        Finset.filter_true_of_mem fun t _ ↦ t.isLt] at hcd
    have hobj_eq : ENNReal.ofReal (scaled1DObjective γBar q (path k).2) ≤
        ENNReal.ofReal (dpValueV γBar q ℓ u 0 (T + 1)) := by
      rw [← hdp, hk]; dsimp only [g]; rw [(hspec k).1, ← hobj,
        ← ENNReal.ofReal_add (mul_nonneg hγ (Nat.cast_nonneg _))
          (subproblemObjF_nonneg_local hq0 _ _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [scaled1DObjective_def, subproblemObjF_zero_succ_eq]
      linarith [mul_le_mul_of_nonneg_left hcard_le hγ]
    exact (ENNReal.ofReal_le_ofReal_iff (dpValueV_nonneg hγ hq0 hℓu _ _)).mp hobj_eq |>.trans hv_le

/-- Evaluating `evalScaled1DSolutionPathTop` ($\bar\gamma = \infty$) yields a feasible trajectory
minimizing $\sum_{t=0}^T \mathbb{I}[\theta_t \ne 0]$ (`main_arXiv.tex:500`). -/
theorem evalScaled1DSolutionPathTop_optimal {T : ℕ} {q : ℝ} (hq : q = 0 ∨ 1 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t) :
    let θTop := evalScaled1DSolutionPathTop (buildCoordSolutionPath q ℓ u)
    IsIntervalFeasible ℓ u θTop ∧
      ∀ θ, IsIntervalFeasible ℓ u θ →
        (∑ t : Fin (T + 1), temporalPenalty 0 (θTop t)) ≤
          ∑ t : Fin (T + 1), temporalPenalty 0 (θ t) := by
  have hq0 : 0 ≤ q := by rcases hq with rfl | h <;> linarith
  let path := buildCoordSolutionPath q ℓ u
  have hspec (k : Fin (T + 2)) := buildCoordSolutionPath_spec hq hℓu k
  have htopCand_lt {k : Fin (T + 2)} (h : (path k).1 < ⊤) :
      topCand path k = ((k : ℕ), (path k).2) := by
    dsimp only [topCand]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have htopCand_top {k : Fin (T + 2)} (h : ¬(path k).1 < ⊤) :
      topCand path k = (T + 2, 0) := by
    dsimp only [topCand]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h
  have hfin_of_feas {θ : Fin (T + 1) → ℝ} (hθ : IsIntervalFeasible ℓ u θ) :
      let k₀ := Set.ncard (Function.support θ)
      ∃ hk₀ : k₀ < T + 2, (path ⟨k₀, hk₀⟩).1 < ⊤ := by
    intro k₀
    have hk₀ : k₀ < T + 2 := Nat.lt_succ_of_le <|
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq <| by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨hk₀, ?_⟩
    have hu : (Finset.univ.filter fun t : Fin (T + 1) ↦ (t : ℕ) < T + 1) = Finset.univ :=
      Finset.filter_true_of_mem fun t _ ↦ t.isLt
    have hc : IsCardSubintervalFeasible ℓ u (T + 1) ((⟨k₀, hk₀⟩ : Fin (T + 2)) : ℤ) θ := by
      refine ⟨fun t _ _ ↦ hθ t, ?_⟩
      rw [hu, sum_temporalPenalty_zero_eq_ncard_support]; simp [k₀]
    rw [(hspec ⟨k₀, hk₀⟩).1, paramValueNu_eq_ite]
    simp only [le_rfl, ↓reduceIte]
    exact (iInf₂_le θ hc).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨⟨hle, hl⟩, hch⟩ := foldl_min_nat_pair (topCand path) (T + 2, 0) (List.finRange (T + 2))
  obtain ⟨hkℓ, hltℓ⟩ := hfin_of_feas (fun t ↦ ⟨le_rfl, hℓu t⟩)
  have hleℓ : ((List.finRange (T + 2)).foldl
      (fun acc k ↦ if (topCand path k).1 < acc.1 then topCand path k else acc)
      (T + 2, 0)).1 < T + 2 := by
    have h1 := hl ⟨_, hkℓ⟩ (List.mem_finRange _)
    rw [htopCand_lt hltℓ] at h1; exact h1.trans_lt hkℓ
  rcases hch with hinit | ⟨kMin, _, hkMin⟩
  · rw [hinit] at hleℓ; exact (lt_irrefl _ hleℓ).elim
  · rw [hkMin] at hleℓ
    have hkMin_lt : (path kMin).1 < ⊤ := by
      by_contra hc; rw [htopCand_top hc] at hleℓ; exact (lt_irrefl _ hleℓ).elim
    have hcMin_eq := htopCand_lt hkMin_lt
    have hres_eq : evalScaled1DSolutionPathTop path = (path kMin).2 := by
      dsimp only [evalScaled1DSolutionPathTop]; rw [hkMin, hcMin_eq]
    obtain ⟨hcMin, _⟩ := (hspec kMin).2 hkMin_lt
    have hMin_le : (∑ t : Fin (T + 1), temporalPenalty 0 ((path kMin).2 t)) ≤ (kMin : ℝ) := by
      have hcd := hcMin.2
      rwa [show (Finset.univ.filter fun t : Fin (T + 1) ↦ (t : ℕ) < T + 1) = Finset.univ from
        Finset.filter_true_of_mem fun t _ ↦ t.isLt] at hcd
    refine ⟨by rw [hres_eq]; exact fun t ↦ hcMin.1 t (Nat.zero_le _) t.isLt, fun θ hθ ↦ ?_⟩
    rw [hres_eq, sum_temporalPenalty_zero_eq_ncard_support θ]
    obtain ⟨hkθ, hltθ⟩ := hfin_of_feas hθ
    have hcard_le := hl ⟨_, hkθ⟩ (List.mem_finRange _)
    rw [hkMin, hcMin_eq, htopCand_lt hltθ] at hcard_le
    exact hMin_le.trans (by exact_mod_cast hcard_le)

/-- `buildCoordSolutionPath` performs at most $28 (T + 1)^3$ operations (`prop:complexity`). -/
theorem coordSolutionPathOps_le (q : ℝ) (T : ℕ) : coordSolutionPathOps q T ≤ 28 * (T + 1) ^ 3 := by
  have hl0 : l0TableSteps T ≤ 27 * (T + 1) ^ 3 := (l0TableSteps_le T).trans <| by
    have h1 : (T + 1) ^ 2 ≤ (T + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos T) (by decide)
    omega
  have htab : (if q = 0 then l0TableSteps T else convexSubproblemOps T) ≤ 27 * (T + 1) ^ 3 := by
    split_ifs <;> [exact hl0; exact convexSubproblemOps_le T]
  rw [coordSolutionPathOps]; linarith [htab, parametricDPComparisons_le T]

/-- Evaluates a precomputed 1D solution path for coordinatewise `(ProxGL)` at $\gamma \in [0, 1]$.
-/
noncomputable def evalCoordProxGLSolutionPath {T : ℕ} (c lam : Fin (T + 1) → ℝ)
    (path : Fin (T + 2) → ENNReal × (Fin (T + 1) → ℝ)) (γ : ℝ) : Fin (T + 1) → ℝ :=
  if γ = 1 then gammaOneCoordSolver c lam else evalScaled1DSolutionPath path (γ / (1 - γ))

/-- Evaluating the coordinatewise solution path achieves `IsCoordProxGLOptimal γ q c lam` for
every $\gamma \in [0, 1]$ and $q \in \{0\} \cup [1, \infty)$. -/
theorem isCoordProxGLOptimal_evalCoordProxGLSolutionPath {T : ℕ} {γ q : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hq : q = 0 ∨ 1 ≤ q) {c lam : Fin (T + 1) → ℝ}
    (hlam : ∀ t, 0 ≤ lam t) :
    IsCoordProxGLOptimal γ q c lam
      (evalCoordProxGLSolutionPath c lam (buildCoordSolutionPath q (c - lam) (c + lam)) γ) := by
  by_cases h1 : γ = 1
  · subst h1; simp only [evalCoordProxGLSolutionPath, ↓reduceIte]
    exact isCoordProxGLOptimal_gammaOneCoordSolver q hlam
  · have hlt : γ < 1 := lt_of_le_of_ne hγ1 h1
    simp only [evalCoordProxGLSolutionPath, h1, ↓reduceIte]
    rw [isCoordProxGLOptimal_iff_isScaled1DOptimal hlt]
    exact isScaled1DOptimal_evalScaled1DSolutionPath (div_nonneg hγ0 (sub_pos.mpr hlt).le) hq
      fun t ↦ by simp [Pi.sub_apply, Pi.add_apply]; linarith [hlam t]

/-- Precomputed coordinatewise parametric solution path for `(ProxGL)` (`thm_runtime`),
constructed independently of $\gamma \in [0, 1]$. -/
structure ProxGLSolutionPath (T : ℕ) (ι : Type*) where
  /-- Approximate backward-mapping centers $\widetilde{F}^*(\widehat{\mu}_t)$ across $t$. -/
  center : Fin (T + 1) → ι → ℝ
  /-- Box half-widths $\lambda_t \ge 0$ across $t = 0, \dots, T$. -/
  lam : Fin (T + 1) → ℝ
  /-- Precomputed 1D parametric solution path for each coordinate $i \in \iota$. -/
  coordPaths : ι → Fin (T + 2) → ENNReal × (Fin (T + 1) → ℝ)

/-- Constructs the full `(ProxGL)` solution path independently of $\gamma \in [0, 1]$
(`thm_runtime`). -/
noncomputable def buildProxGLSolutionPath {T : ℕ} {ι : Type*} (q : ℝ)
    (center : Fin (T + 1) → ι → ℝ) (lam : Fin (T + 1) → ℝ) : ProxGLSolutionPath T ι :=
  ⟨center, lam, fun i ↦
    buildCoordSolutionPath q (fun t ↦ center t i - lam t) (fun t ↦ center t i + lam t)⟩

/-- Evaluates a precomputed `ProxGLSolutionPath` at any $\gamma \in [0, 1]$ (`thm_runtime`). -/
noncomputable def evalProxGLSolutionPath {T : ℕ} {ι : Type*} (sp : ProxGLSolutionPath T ι)
    (γ : ℝ) : Fin (T + 1) → ι → ℝ :=
  fun t i ↦ evalCoordProxGLSolutionPath (fun s ↦ sp.center s i) sp.lam (sp.coordPaths i) γ t

/-- Total arithmetic/comparison count $\mathcal{O}(p T^3)$ for `buildProxGLSolutionPath` across
$p$ coordinates (`thm_runtime`). -/
def proxGLSolutionPathOps (p T : ℕ) : ℕ :=
  p * (max (l0TableSteps T) (convexSubproblemOps T) + parametricDPComparisons T)

/-- Evaluating `buildProxGLSolutionPath` achieves `IsProxGLOptimal` for every $\gamma \in [0, 1]$
and every $q \in \{0\} \cup [1, \infty)$ (`thm_runtime`). -/
theorem isProxGLOptimal_evalProxGLSolutionPath {T : ℕ} {ι : Type*} [Fintype ι] {γ q : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hq : q = 0 ∨ 1 ≤ q) {center : Fin (T + 1) → ι → ℝ}
    {lam : Fin (T + 1) → ℝ} (hlam : ∀ t, 0 ≤ lam t) :
    IsProxGLOptimal γ q center lam
      (evalProxGLSolutionPath (buildProxGLSolutionPath q center lam) γ) := by
  rw [isProxGLOptimal_iff_forall_coord hlam]; intro i
  exact isCoordProxGLOptimal_evalCoordProxGLSolutionPath hγ0 hγ1 hq hlam

/-- `buildProxGLSolutionPath` executes at most $28 p (T + 1)^3$ operations across $p = |\iota|$
coordinates (`thm_runtime`). -/
theorem proxGLSolutionPathOps_le (p T : ℕ) :
    proxGLSolutionPathOps p T ≤ 28 * p * (T + 1) ^ 3 := by
  have hl0 : l0TableSteps T ≤ 27 * (T + 1) ^ 3 := (l0TableSteps_le T).trans <| by
    have h1 : (T + 1) ^ 2 ≤ (T + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos T) (by decide)
    omega
  have hmax : max (l0TableSteps T) (convexSubproblemOps T) ≤ 27 * (T + 1) ^ 3 :=
    max_le hl0 (convexSubproblemOps_le T)
  have h1 : max (l0TableSteps T) (convexSubproblemOps T) + parametricDPComparisons T ≤
      28 * (T + 1) ^ 3 := by linarith [hmax, parametricDPComparisons_le T]
  calc proxGLSolutionPathOps p T
      = p * (max (l0TableSteps T) (convexSubproblemOps T) + parametricDPComparisons T) := rfl
    _ ≤ p * (28 * (T + 1) ^ 3) := Nat.mul_le_mul_left p h1
    _ = 28 * p * (T + 1) ^ 3 := by ring

/-- Concrete non-vacuity witness on `ι = Fin 2, T = 2` producing distinct `(ProxGL)` optimal
solutions at $\gamma = 0$ and $\gamma = 1$ for both $q = 0$ and $q = 2$. -/
theorem proxGLSolutionPath_nonvacuous :
    ∃ (center : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ), (∀ t, 0 ≤ lam t) ∧
      (let sp0 := buildProxGLSolutionPath (0 : ℝ) center lam
       let sp2 := buildProxGLSolutionPath (2 : ℝ) center lam
       IsProxGLOptimal 0 0 center lam (evalProxGLSolutionPath sp0 0) ∧
       IsProxGLOptimal 1 0 center lam (evalProxGLSolutionPath sp0 1) ∧
       evalProxGLSolutionPath sp0 0 ≠ evalProxGLSolutionPath sp0 1 ∧
       IsProxGLOptimal 0 2 center lam (evalProxGLSolutionPath sp2 0) ∧
       IsProxGLOptimal 1 2 center lam (evalProxGLSolutionPath sp2 1) ∧
       evalProxGLSolutionPath sp2 0 ≠ evalProxGLSolutionPath sp2 1) := by
  let center : Fin 3 → Fin 2 → ℝ := fun t _ ↦ if t = 0 then (1 / 2 : ℝ) else 2
  let lam : Fin 3 → ℝ := fun _ ↦ 1
  have hlam : ∀ t, 0 ≤ lam t := fun _ ↦ by norm_num [lam]
  refine ⟨center, lam, hlam, ?_⟩
  let θConst : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hConstFeas : IsProxGLFeasible center lam θConst := by
    rw [isProxGLFeasible_iff_forall_coord hlam]; intro i t; fin_cases t <;>
      norm_num [θConst, center, lam]
  let θZero : Fin 3 → Fin 2 → ℝ := fun t _ ↦ if t = 0 then 0 else 1
  have hZeroFeas : IsProxGLFeasible center lam θZero := by
    rw [isProxGLFeasible_iff_forall_coord hlam]; intro i t; fin_cases t <;>
      norm_num [θZero, center, lam]
  have hZeroAbs : absRegularizer θZero = 4 := by
    rw [absRegularizer_def, Fin.sum_univ_three]
    have h0 : Function.support (θZero 0) = ∅ := by ext i; simp [θZero]
    have h1 : Function.support (θZero 1) = Set.univ := by ext i; simp [θZero]
    have h2 : Function.support (θZero 2) = Set.univ := by ext i; simp [θZero]
    rw [h0, h1, h2]; norm_num
  have hdiff {q : ℝ} (hq : q = 0 ∨ 1 ≤ q) :
      evalProxGLSolutionPath (buildProxGLSolutionPath q center lam) 0 ≠
        evalProxGLSolutionPath (buildProxGLSolutionPath q center lam) 1 := by
    have hq0 : 0 ≤ q := by rcases hq with rfl | h <;> linarith
    have ho0 := isProxGLOptimal_evalProxGLSolutionPath (ι := Fin 2) (γ := 0) (q := q)
      (center := center) le_rfl zero_le_one hq hlam
    have ho1 := isProxGLOptimal_evalProxGLSolutionPath (ι := Fin 2) (γ := 1) (q := q)
      (center := center) zero_le_one le_rfl hq hlam
    let θ₀ := evalProxGLSolutionPath (buildProxGLSolutionPath q center lam) 0
    let θ₁ := evalProxGLSolutionPath (buildProxGLSolutionPath q center lam) 1
    have hobj0 : proxGLObjective 0 q θ₀ ≤ proxGLObjective 0 q θConst := ho0.2 θConst hConstFeas
    have hc0 : temporalRegularizer q θConst = 0 := by
      rw [temporalRegularizer_def]
      exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [θConst, temporalPenalty_zero_right hq0]
    rw [proxGLObjective_def, proxGLObjective_def, zero_mul, sub_zero, one_mul, zero_mul, one_mul,
      hc0, zero_add, zero_add] at hobj0
    have hterm_le : temporalPenalty q (θ₀ 1 0 - θ₀ 0 0) ≤ temporalRegularizer q θ₀ := by
      rw [temporalRegularizer_def]
      have hs : ∑ i : Fin 2, temporalPenalty q (θ₀ (0 : Fin 2).succ i - θ₀ (0 : Fin 2).castSucc i) ≤
          ∑ s : Fin 2, ∑ i : Fin 2, temporalPenalty q (θ₀ s.succ i - θ₀ s.castSucc i) :=
        Finset.single_le_sum (f := fun s : Fin 2 ↦ ∑ i : Fin 2,
          temporalPenalty q (θ₀ s.succ i - θ₀ s.castSucc i))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq0 _) (Finset.mem_univ 0)
      have hi : temporalPenalty q (θ₀ (0 : Fin 2).succ 0 - θ₀ (0 : Fin 2).castSucc 0) ≤
          ∑ i : Fin 2, temporalPenalty q (θ₀ (0 : Fin 2).succ i - θ₀ (0 : Fin 2).castSucc i) :=
        Finset.single_le_sum (fun _ _ ↦ temporalPenalty_nonneg hq0 _) (Finset.mem_univ 0)
      simpa using hi.trans hs
    have hpen0 : temporalPenalty q (θ₀ 1 0 - θ₀ 0 0) = 0 :=
      le_antisymm (hterm_le.trans hobj0) (temporalPenalty_nonneg hq0 _)
    have h0eq : θ₀ 0 0 = θ₀ 1 0 := by
      rcases hq with rfl | hq1
      · by_contra hne
        rw [temporalPenalty_zero_left_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))] at hpen0
        norm_num at hpen0
      · have hqp : 0 < q := by linarith
        rw [temporalPenalty_of_pos hqp] at hpen0
        have habs : |θ₀ 1 0 - θ₀ 0 0| = 0 := by
          by_contra hne
          have hpos : 0 < |θ₀ 1 0 - θ₀ 0 0| ^ q :=
            Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) q
          linarith
        linarith [abs_eq_zero.mp habs]
    have hobj1 : proxGLObjective 1 q θ₁ ≤ proxGLObjective 1 q θZero := ho1.2 θZero hZeroFeas
    rw [proxGLObjective_def, proxGLObjective_def, one_mul, sub_self, zero_mul, add_zero, one_mul,
      zero_mul, add_zero, hZeroAbs] at hobj1
    have hne_ge1 (t : Fin 3) (ht : t = 1 ∨ t = 2) (i : Fin 2) : θ₁ t i ≠ 0 := by
      have hb := ho1.1.abs_sub_le t i
      rcases ht with rfl | rfl
      · have hc : center 1 i = 2 := rfl; have hl : lam 1 = 1 := rfl; linarith [(abs_le.mp hb).1]
      · have hc : center 2 i = 2 := rfl; have hl : lam 2 = 1 := rfl; linarith [(abs_le.mp hb).1]
    have hs1 : Function.support (θ₁ 1) = Set.univ := by
      ext i; simp [Function.mem_support, hne_ge1 1 (.inl rfl) i]
    have hs2 : Function.support (θ₁ 2) = Set.univ := by
      ext i; simp [Function.mem_support, hne_ge1 2 (.inr rfl) i]
    rw [absRegularizer_def, Fin.sum_univ_three, hs1, hs2] at hobj1
    have hnc0 : (Set.ncard (Function.support (θ₁ 0)) : ℝ) = 0 := by
      have hnn : (0 : ℝ) ≤ Set.ncard (Function.support (θ₁ 0)) := Nat.cast_nonneg _
      have : (Set.ncard (Set.univ : Set (Fin 2)) : ℝ) = 2 := by simp
      linarith
    have hsupp0 : Function.support (θ₁ 0) = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by exact_mod_cast hnc0)
    have h10 : θ₁ 0 0 = 0 := by
      by_contra hc; exact Set.notMem_empty 0 (hsupp0 ▸ Function.mem_support.mpr hc)
    have h1ne : θ₁ 0 0 ≠ θ₁ 1 0 := by
      rw [h10]; exact (hne_ge1 1 (.inl rfl) 0).symm
    intro heq
    have h1 := congrFun (congrFun heq 0) 0; have h2 := congrFun (congrFun heq 1) 0
    exact h1ne (h1.symm.trans (h0eq.trans h2))
  exact ⟨isProxGLOptimal_evalProxGLSolutionPath le_rfl zero_le_one (.inl rfl) hlam,
    isProxGLOptimal_evalProxGLSolutionPath zero_le_one le_rfl (.inl rfl) hlam, hdiff (.inl rfl),
    isProxGLOptimal_evalProxGLSolutionPath le_rfl zero_le_one (.inr (by norm_num)) hlam,
    isProxGLOptimal_evalProxGLSolutionPath zero_le_one le_rfl (.inr (by norm_num)) hlam,
    hdiff (.inr (by norm_num))⟩

end Papers.arxiv_2307_13750
end
