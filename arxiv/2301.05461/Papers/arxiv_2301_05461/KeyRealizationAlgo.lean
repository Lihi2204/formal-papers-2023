module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05461.HornBitvectorOperators
public import Papers.arxiv_2301_05461.PotentialImplicateSets
public import Papers.arxiv_2301_05461.KeyRealizationTheory

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Hypergraph Horn Functions: Key Realization Algorithm (`alg:key`)

Formalization of Algorithm `alg:key` (`solveKeyRealization`), correctness and edge-count bound,
polynomial-time computability (`\label{t-comp-keyrealization}`), `InP` membership for unrestricted
and nonempty Sperner hypergraphs, and `Fin 3` witnesses from Section 5.3 of *Hypergraph Horn
Functions* (`hypergraph_horn.tex`, `arXiv:2301.05461v1`), placed
strictly inside `Papers.arxiv_2301_05461`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability Finset

private lemma p_to_enc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma p_l {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → γ} (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  (computableInPolyTime_fst ea eb).comp hf
private lemma p_app {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma p_cons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD
private lemma p_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-! ### 1. Algorithm `alg:key` (`solveKeyRealization`) and Correctness -/

private def keyFindPivot (K : FinHypergraph) (T : Finset (Fin K.numVars)) :
    Option (Fin K.numVars) :=
  (List.finRange K.numVars).find? fun v ↦ decide (v ∉ T ∧ v ∈ algPIS K.toFinset (insert v T))

private def keyStep (K : FinHypergraph) (s : ℕ)
    (st : Bool × List (Finset (Fin K.numVars))) : Bool × List (Finset (Fin K.numVars)) :=
  if !st.1 then st else
    let T := forwardChain (circularCNF st.2.toFinset)
      (K.edges.getD (if K.numVars = 0 then 0 else s / K.numVars) ∅)
    if T = Finset.univ then st else match keyFindPivot K T with
      | some v => (true, st.2 ++ [algPIS K.toFinset (insert v T)]) | none => (false, st.2)

private def keyLoop (K : FinHypergraph) : ℕ → Bool × List (Finset (Fin K.numVars))
  | 0 => (K.isSpernerBool && !decide (K.edges.length = 0), [])
  | s + 1 => keyStep K s (keyLoop K s)

/-- Algorithm `alg:key` (`\label{alg:key}`): checks that `K` is a nonempty Sperner hypergraph and
adds potential implicate sets from `algPIS` over `K.edges.length * K.numVars` steps to build a
circular hypergraph realization `H` with `H.edges.length ≤ K.numVars * K.edges.length`. -/
def solveKeyRealization (K : FinHypergraph) : Option FinHypergraph :=
  let res := (List.range (K.edges.length * K.numVars)).foldl (fun st s ↦
    if !st.1 then st else
      let T := forwardChain (circularCNF st.2.toFinset)
        (K.edges.getD (if K.numVars = 0 then 0 else s / K.numVars) ∅)
      if T = Finset.univ then st else match (List.finRange K.numVars).find? fun v ↦
          decide (v ∉ T ∧ v ∈ algPIS K.toFinset (insert v T)) with
        | some v => (true, st.2 ++ [algPIS K.toFinset (insert v T)]) | none => (false, st.2))
    (K.isSpernerBool && !decide (K.edges.length = 0), [])
  if res.1 then some ⟨K.numVars, res.2⟩ else none

/-- Definitional unfolding of `solveKeyRealization`. -/
lemma solveKeyRealization_def (K : FinHypergraph) :
    solveKeyRealization K =
      let res := (List.range (K.edges.length * K.numVars)).foldl (fun st s ↦
        if !st.1 then st else
          let T := forwardChain (circularCNF st.2.toFinset)
            (K.edges.getD (if K.numVars = 0 then 0 else s / K.numVars) ∅)
          if T = Finset.univ then st else match (List.finRange K.numVars).find? fun v ↦
              decide (v ∉ T ∧ v ∈ algPIS K.toFinset (insert v T)) with
            | some v => (true, st.2 ++ [algPIS K.toFinset (insert v T)]) | none => (false, st.2))
        (K.isSpernerBool && !decide (K.edges.length = 0), [])
      if res.1 then some ⟨K.numVars, res.2⟩ else none := rfl

private lemma solveKeyRealization_eq_keyLoop (K : FinHypergraph) :
    solveKeyRealization K =
      if (keyLoop K (K.edges.length * K.numVars)).1 then
        some ⟨K.numVars, (keyLoop K (K.edges.length * K.numVars)).2⟩ else none := by
  have hfold : ∀ s, (List.range s).foldl (fun st j ↦ keyStep K j st)
      (K.isSpernerBool && !decide (K.edges.length = 0), []) = keyLoop K s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl
  rw [solveKeyRealization_def]
  exact congrArg (fun res : Bool × List (Finset (Fin K.numVars)) ↦
      if res.1 then some (⟨K.numVars, res.2⟩ : FinHypergraph) else none)
    (hfold (K.edges.length * K.numVars))

private lemma keyStep_invariants (K : FinHypergraph) (s : ℕ)
    (st : Bool × List (Finset (Fin K.numVars))) :
    (keyStep K s st).2.length ≤ st.2.length + 1 ∧ st.2.toFinset ⊆ (keyStep K s st).2.toFinset ∧
      (st.2.toFinset ⊆ potentialImplicateSets K.toFinset →
        (keyStep K s st).2.toFinset ⊆ potentialImplicateSets K.toFinset) := by
  dsimp only [keyStep]; by_cases h1 : (!st.1) = true
  · simp only [h1, ↓reduceIte]; exact ⟨Nat.le_succ _, Subset.rfl, id⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hTu : forwardChain (circularCNF st.2.toFinset)
        (K.edges.getD (if K.numVars = 0 then 0 else s / K.numVars) ∅) = Finset.univ
    · simp only [hTu, ↓reduceIte]; exact ⟨Nat.le_succ _, Subset.rfl, id⟩
    · simp only [hTu, ↓reduceIte]; cases keyFindPivot K _ with
      | none => exact ⟨Nat.le_succ _, Subset.rfl, id⟩
      | some v =>
        refine ⟨by simp, fun E hE ↦ ?_, fun hsub E hE ↦ ?_⟩
        · rw [List.mem_toFinset] at hE ⊢; exact List.mem_append_left _ hE
        · rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hE
          rcases hE with hE | rfl
          · exact hsub (List.mem_toFinset.mpr hE)
          · exact algPIS_mem_potentialImplicateSets K.toFinset _

private lemma keyLoop_invariants (K : FinHypergraph) (s : ℕ) :
    (keyLoop K s).2.length ≤ s ∧ (keyLoop K s).2.toFinset ⊆ potentialImplicateSets K.toFinset := by
  induction s with
  | zero => simp [keyLoop]
  | succ s ih =>
    have hs := keyStep_invariants K s (keyLoop K s); exact ⟨hs.1.trans (by omega), hs.2.2 ih.2⟩

private lemma keyLoop_mono {K : FinHypergraph} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    ((keyLoop K s₂).1 = true → (keyLoop K s₁).1 = true) ∧
      (keyLoop K s₁).2.toFinset ⊆ (keyLoop K s₂).2.toFinset := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact ⟨id, Subset.rfl⟩
  | succ d ih =>
    have ih' := ih (Nat.le_add_right _ _)
    refine ⟨fun hok ↦ ih'.1 ?_, ih'.2.trans (keyStep_invariants K _ _).2.1⟩
    dsimp only [keyLoop, keyStep] at hok; by_cases h1 : (keyLoop K (s₁ + d)).1 = true
    · exact h1
    · have hf : (keyLoop K (s₁ + d)).1 = false := Bool.eq_false_iff.mpr h1; simp [hf] at hok

private lemma forwardChain_circularCNF_mono {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Finset (Finset V)} (hH : H₁ ⊆ H₂) (J : Finset V) :
    forwardChain (circularCNF H₁) J ⊆ forwardChain (circularCNF H₂) J := by
  rw [forwardChain_eq_hornClosure, forwardChain_eq_hornClosure]
  refine Finset.inf_mono fun T hT ↦ ?_; rw [Finset.mem_filter, mem_trueFinset_iff] at hT ⊢
  have hle := evalHornCNF_anti (circularCNF_mono hH) T; rw [hT.1] at hle
  cases hev : evalHornCNF (circularCNF H₁) T
  · rw [hev] at hle; exact absurd (hle rfl) Bool.false_ne_true
  · exact ⟨rfl, hT.2⟩

private lemma edge_getD_eq {K : FinHypergraph} {s : ℕ} (hn0 : K.numVars ≠ 0)
    (hi : s / K.numVars < K.edges.length) :
    K.edges.getD (if K.numVars = 0 then 0 else s / K.numVars) ∅ = K.edges[s / K.numVars] := by
  simp [hn0, List.getD_eq_getElem?_getD, hi]

private lemma keyLoop_false_imp_notMem (K : FinHypergraph)
    (hinit : (K.isSpernerBool && !decide (K.edges.length = 0)) = true)
    (hfalse : (keyLoop K (K.edges.length * K.numVars)).1 = false) :
    K ∉ keyRealizationLanguage := by
  let S : Finset ℕ :=
    (Finset.range (K.edges.length * K.numVars + 1)).filter fun s ↦ (keyLoop K s).1 = false
  obtain ⟨s₁, hs₁mem, hs₁min⟩ := S.exists_min_image id ⟨K.edges.length * K.numVars,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hfalse⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hs₁mem
  have hs₁pos : 0 < s₁ := by
    by_contra h0; obtain rfl : s₁ = 0 := by omega
    exact Bool.false_ne_true (hs₁mem.2.symm.trans hinit)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs₁pos.ne'
  have hs_true : (keyLoop K s).1 = true := Bool.eq_true_of_not_eq_false fun hf ↦
    Nat.not_lt_of_ge (hs₁min s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf⟩))
      (Nat.lt_succ_self s)
  have hn_pos : 0 < K.numVars := Nat.pos_of_ne_zero fun h0 ↦ by
    have : K.edges.length * K.numVars = 0 := Nat.mul_eq_zero.mpr (Or.inr h0); omega
  have hi_lt : s / K.numVars < K.edges.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  let H := (keyLoop K s).2; let J := K.edges[s / K.numVars]
  let T := forwardChain (circularCNF H.toFinset) J
  have hkl : keyLoop K s = (true, H) := Prod.ext hs_true rfl
  have hstep_f : (keyStep K s (true, H)).1 = false := hkl ▸ hs₁mem.2
  dsimp only [keyStep] at hstep_f
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    edge_getD_eq hn_pos.ne' hi_lt] at hstep_f
  have hstep_b : (if T = Finset.univ then (true, H) else match keyFindPivot K T with
    | some v => (true, H ++ [algPIS K.toFinset (insert v T)]) | none => (false, H)).1 = false :=
    hstep_f
  have hTne : T ≠ Finset.univ := fun hTu ↦ by simp [hTu] at hstep_b
  simp only [hTne, ite_false] at hstep_b
  have hno : ∀ v : Fin K.numVars, v ∉ T → v ∉ algPIS K.toFinset (insert v T) := by
    have hp0 : keyFindPivot K T = none := by cases hp : keyFindPivot K T <;> simp_all
    rw [keyFindPivot, List.find?_eq_none] at hp0
    simpa only [List.mem_finRange, decide_eq_true_eq, not_and, forall_true_left] using hp0
  intro hmem; obtain ⟨hKanti, hKne, h, hh, hhK⟩ := mem_keyRealizationLanguage_iff.mp hmem
  have hpot := (exists_isHypergraphHorn_minKeys_eq_iff hKne hKanti).mp ⟨h, hh, hhK⟩
  have hg_false := ((minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn hKne hKanti
    (isDefiniteHorn_evalHornCNF_circularCNF _)).mp hpot).2 T (Finset.mem_sdiff.mpr
      ⟨mem_hypergraphUpperClosure_iff.mpr
        ⟨J, FinHypergraph.mem_toFinset_iff.mpr (List.getElem_mem hi_lt),
          subset_forwardChain _ _⟩, Finset.notMem_singleton.mpr hTne⟩)
  rw [evalHornCNF_circularCNF_eq_false_iff] at hg_false
  obtain ⟨I, hIpot, hIcard⟩ := hg_false; obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hIcard
  obtain ⟨hvI, hvT⟩ := Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)
  have hIsub : I ⊆ insert v T := fun x hxI ↦ (em (x ∈ T)).elim Finset.mem_insert_of_mem
    fun hxT ↦ (Finset.mem_singleton.mp (hvEq ▸ Finset.mem_sdiff.mpr ⟨hxI, hxT⟩)) ▸
      Finset.mem_insert_self v T
  exact hno v hvT (subset_algPIS_of_mem_potentialImplicateSets hIpot hIsub hvI)

private lemma keyLoop_true_imp_all_edges_univ (K : FinHypergraph)
    (htrue : (keyLoop K (K.edges.length * K.numVars)).1 = true) :
    ∀ J ∈ K.toFinset,
      forwardChain (circularCNF (keyLoop K (K.edges.length * K.numVars)).2.toFinset) J =
        Finset.univ := by
  intro J hJK; obtain ⟨i, hi, rfl⟩ :=
    List.mem_iff_getElem.mp (FinHypergraph.mem_toFinset_iff.mp hJK)
  by_cases hn0 : K.numVars = 0
  · exact Finset.eq_univ_of_forall fun v ↦ (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim
  · have hn_pos : 0 < K.numVars := Nat.pos_of_ne_zero hn0
    let T : ℕ → Finset (Fin K.numVars) := fun k ↦
      forwardChain (circularCNF (keyLoop K (i * K.numVars + k)).2.toFinset) K.edges[i]
    have hT_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → T k₁ ⊆ T k₂ := fun hle ↦
      forwardChain_circularCNF_mono (keyLoop_mono (Nat.add_le_add_left hle _)).2 _
    have hprogress : ∀ k ≤ K.numVars, T k = Finset.univ ∨ k ≤ (T k).card := fun k hk ↦ by
      induction k with
      | zero => exact Or.inr (Nat.zero_le _)
      | succ k ih =>
        rcases ih (by omega) with hTu | hcard
        · exact Or.inl
            (Finset.Subset.antisymm (Finset.subset_univ _) (hTu ▸ hT_mono (Nat.le_succ k)))
        · by_cases hTu : T k = Finset.univ
          · exact Or.inl
              (Finset.Subset.antisymm (Finset.subset_univ _) (hTu ▸ hT_mono (Nat.le_succ k)))
          · right
            have hle_end : i * K.numVars + (k + 1) ≤ K.edges.length * K.numVars := by
              calc i * K.numVars + (k + 1) ≤ (i + 1) * K.numVars := by rw [Nat.add_one_mul]; omega
                _ ≤ K.edges.length * K.numVars := Nat.mul_le_mul_right _ hi
            have hs_true : (keyLoop K (i * K.numVars + k)).1 = true :=
              (keyLoop_mono (by omega)).1 htrue
            have hs1_true : (keyLoop K (i * K.numVars + k + 1)).1 = true :=
              (keyLoop_mono hle_end).1 htrue
            have hdiv : (i * K.numVars + k) / K.numVars = i := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt hk, Nat.zero_add]
            have hJeq : K.edges.getD
                (if K.numVars = 0 then 0 else (i * K.numVars + k) / K.numVars) ∅ = K.edges[i] := by
              simpa [hdiv] using
                edge_getD_eq (K := K) (s := i * K.numVars + k) hn0 (by simpa [hdiv])
            let es := (keyLoop K (i * K.numVars + k)).2
            have hkl : keyLoop K (i * K.numVars + k) = (true, es) := Prod.ext hs_true rfl
            dsimp only [keyLoop] at hs1_true; rw [hkl] at hs1_true; dsimp only [keyStep] at hs1_true
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hJeq] at hs1_true
            have hs1_b : (if T k = Finset.univ then (true, es) else match keyFindPivot K (T k) with
              | some v => (true, es ++ [algPIS K.toFinset (insert v (T k))])
              | none => (false, es)).1 = true := hs1_true
            simp only [hTu, ite_false] at hs1_b
            rcases hp : keyFindPivot K (T k) with _ | v
            · simp [hp] at hs1_b
            · obtain ⟨hvT, hvI⟩ : v ∉ T k ∧ v ∈ algPIS K.toFinset (insert v (T k)) := by
                simpa using List.find?_some hp
              let I := algPIS K.toFinset (insert v (T k))
              have hImem : I ∈ (keyLoop K (i * K.numVars + (k + 1))).2.toFinset := by
                change
                  I ∈ (keyStep K (i * K.numVars + k) (keyLoop K (i * K.numVars + k))).2.toFinset
                rw [hkl]; dsimp only [keyStep]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hJeq]
                change I ∈ (if T k = Finset.univ then (true, es) else
                  match keyFindPivot K (T k) with
                  | some v => (true, es ++ [algPIS K.toFinset (insert v (T k))])
                  | none => (false, es)).2.toFinset
                simp only [hTu, ite_false, hp]; simp [I]
              have hv_in_T1 : v ∈ T (k + 1) := by
                have hfix := forwardChainStep_forwardChain_eq
                  (circularCNF (keyLoop K (i * K.numVars + (k + 1))).2.toFinset) K.edges[i]
                change forwardChainStep _ (T (k + 1)) = T (k + 1) at hfix
                refine hfix ▸ mem_forwardChainStep_iff.mpr (Or.inr ⟨I.erase v,
                  mem_circularCNF_iff.mpr ⟨I, hImem, v, hvI, rfl⟩, fun x hx ↦ ?_⟩)
                obtain ⟨hxne, hxI⟩ := Finset.mem_erase.mp hx
                exact hT_mono (Nat.le_succ k)
                  ((Finset.mem_insert.mp (algPIS_subset K.toFinset _ hxI)).resolve_left hxne)
              have hlt : (T k).card < (T (k + 1)).card := Finset.card_lt_card
                ((hT_mono (Nat.le_succ k)).ssubset_of_ne fun hEq ↦ hvT (hEq ▸ hv_in_T1))
              omega
    have hTn : T K.numVars = Finset.univ := by
      rcases hprogress K.numVars le_rfl with hTu | hcard
      · exact hTu
      · have hle : (T K.numVars).card ≤ Fintype.card (Fin K.numVars) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        exact Finset.eq_univ_of_card (T K.numVars) (by rw [Fintype.card_fin]; omega)
    have hle_end : i * K.numVars + K.numVars ≤ K.edges.length * K.numVars := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hi
    have hsub := forwardChain_circularCNF_mono (keyLoop_mono hle_end).2 K.edges[i]
    change T K.numVars ⊆ _ at hsub; rw [hTn] at hsub
    exact Finset.Subset.antisymm (Finset.subset_univ _) hsub

/-- Correctness and edge-count bound for `solveKeyRealization` when returning `some H`
(`\label{alg:key}`). -/
theorem solveKeyRealization_eq_some_spec {K H : FinHypergraph}
    (hEq : solveKeyRealization K = some H) :
    IsAntichain (· ⊆ ·) (K.toFinset : Set (Finset (Fin K.numVars))) ∧
      K.toFinset.Nonempty ∧ H.numVars = K.numVars ∧ H.edges.length ≤ K.numVars * K.edges.length ∧
      ∃ es : List (Finset (Fin K.numVars)),
        H = ⟨K.numVars, es⟩ ∧ es.toFinset ⊆ potentialImplicateSets K.toFinset ∧
        minKeys (evalHornCNF (circularCNF es.toFinset)) = K.toFinset := by
  rw [solveKeyRealization_eq_keyLoop] at hEq; split_ifs at hEq with hok; cases hEq
  have hinit : (K.isSpernerBool && !decide (K.edges.length = 0)) = true :=
    (keyLoop_mono (Nat.zero_le _)).1 hok
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    FinHypergraph.isSpernerBool_eq_true_iff] at hinit
  obtain ⟨hKanti, hKlen_ne⟩ := hinit
  have hKne : K.toFinset.Nonempty := ⟨K.edges[0],
    FinHypergraph.mem_toFinset_iff.mpr (List.getElem_mem (Nat.pos_of_ne_zero hKlen_ne))⟩
  let es := (keyLoop K (K.edges.length * K.numVars)).2
  have hinv := keyLoop_invariants K (K.edges.length * K.numVars)
  have hes_len : es.length ≤ K.numVars * K.edges.length := by rw [Nat.mul_comm]; exact hinv.1
  have hkeys : minKeys (evalHornCNF (circularCNF es.toFinset)) = K.toFinset := by
    let h := evalHornCNF (circularCNF es.toFinset)
    have hh : IsDefiniteHorn h := isDefiniteHorn_evalHornCNF_circularCNF es.toFinset
    rw [minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn hKne hKanti hh]
    refine ⟨fun S hS ↦ ?_, fun F hF ↦ ?_⟩
    · rw [mem_trueFinset_iff]; change evalHornCNF (circularCNF es.toFinset) S = true
      rw [evalHornCNF_circularCNF_eq_true_iff]; intro I hI
      have hIpot := (mem_potentialImplicateSets_iff.mp (hinv.2 hI)) S hS
      rw [evalHornCNF_circularCNF_eq_true_iff] at hIpot; exact hIpot I (Finset.mem_singleton_self I)
    · rw [Finset.mem_sdiff, Finset.mem_singleton, mem_hypergraphUpperClosure_iff] at hF
      obtain ⟨⟨J, hJK, hJF⟩, hFne⟩ := hF
      have huniv := keyLoop_true_imp_all_edges_univ K hok J hJK
      rw [forwardChain_eq_hornClosure] at huniv
      have hJcl := Finset.Subset.antisymm (Finset.subset_univ _) (huniv ▸ hornClosure_mono h hJF)
      by_contra hFtrue
      have hFtrue' : F ∈ trueFinset h := by rw [mem_trueFinset_iff]; cases hFv : h F <;> simp_all
      exact hFne ((hornClosure_eq_self_iff hh).mpr hFtrue' ▸ hJcl)
  exact ⟨hKanti, hKne, rfl, hes_len, es, rfl, hinv.2, hkeys⟩

/-- `solveKeyRealization K` succeeds (`isSome`) if and only if `K ∈ keyRealizationLanguage`. -/
@[simp, grind =]
theorem solveKeyRealization_isSome_iff (K : FinHypergraph) :
    (solveKeyRealization K).isSome ↔ K ∈ keyRealizationLanguage := by
  constructor
  · intro hsome; obtain ⟨H, hEq⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hKanti, hKne, -, -, es, -, -, hmin⟩ := solveKeyRealization_eq_some_spec hEq
    exact mem_keyRealizationLanguage_iff.mpr
      ⟨hKanti, hKne, evalHornCNF (circularCNF es.toFinset), ⟨es.toFinset, rfl⟩, hmin⟩
  · intro hmem; by_contra hnot
    have hnone : solveKeyRealization K = none := Option.not_isSome_iff_eq_none.mp hnot
    rw [solveKeyRealization_eq_keyLoop] at hnone
    have hres_f : (keyLoop K (K.edges.length * K.numVars)).1 = false := by
      cases hb : (keyLoop K (K.edges.length * K.numVars)).1 <;> simp_all
    obtain ⟨hKanti, hKne, -⟩ := mem_keyRealizationLanguage_iff.mp hmem
    have hKlen_ne : K.edges.length ≠ 0 := by
      obtain ⟨E, hE⟩ := hKne
      exact (List.ne_nil_iff_length_pos.mp
        (List.ne_nil_of_mem (FinHypergraph.mem_toFinset_iff.mp hE))).ne'
    have hinit : (K.isSpernerBool && !decide (K.edges.length = 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        FinHypergraph.isSpernerBool_eq_true_iff]; exact ⟨hKanti, hKlen_ne⟩
    exact keyLoop_false_imp_notMem K hinit hres_f hmem

/-! ### 2. Polynomial-Time Complexity (`\label{t-comp-keyrealization}`) -/

private def keyStepVec (K : FinHypergraph) (s : ℕ) : List Bool → List Bool
  | [] => []
  | false :: esVec => false :: esVec
  | true :: esVec =>
    let n := K.numVars
    let tVec := circForwardChainVec n (if n = 0 then 0 else esVec.length / n) esVec
      (hgEdgeVec K (if n = 0 then 0 else s / n))
    let good : ℕ → Bool := fun v ↦
      !(tVec.getD v false) && (algPISVec K (bvInsert tVec v)).getD v false
    let v₀ := firstFalseIdx ((List.range n).map (fun v ↦ !(good v)) ++ [false])
    if bvEq tVec (bvUniv n) then true :: esVec
    else if decide (v₀ < n) then true :: (esVec ++ algPISVec K (bvInsert tVec v₀))
    else false :: esVec

private lemma length_keyStepVec_le (K : FinHypergraph) (s : ℕ) (acc : List Bool)
    (hacc : 1 ≤ acc.length) :
    1 ≤ (keyStepVec K s acc).length ∧ (keyStepVec K s acc).length ≤ acc.length + K.numVars := by
  cases acc with
  | nil => simp at hacc
  | cons b bs =>
    cases b
    · exact ⟨hacc, Nat.le_add_right _ _⟩
    · dsimp only [keyStepVec]
      set tVec := circForwardChainVec K.numVars
        (if K.numVars = 0 then 0 else bs.length / K.numVars) bs
        (hgEdgeVec K (if K.numVars = 0 then 0 else s / K.numVars))
      by_cases h1 : bvEq tVec (bvUniv K.numVars) = true
      · simp only [h1, ↓reduceIte, List.length_cons]; omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : decide (firstFalseIdx ((List.range K.numVars).map
            (fun v ↦ !(!(tVec.getD v false) && (algPISVec K (bvInsert tVec v)).getD v false)) ++
            [false]) < K.numVars) = true
        · simp only [h2, ↓reduceIte, List.length_cons, List.length_append]
          have ht_le : tVec.length ≤ K.numVars :=
            (length_circForwardChainVec_le _ _ _ _).trans (max_le le_rfl (length_hgEdgeVec_le _ _))
          have hpis_le : ∀ v, (algPISVec K (bvInsert tVec v)).length ≤ K.numVars :=
            fun v ↦ (length_algPISVec_le K _).trans (by simp [ht_le])
          exact ⟨by omega,
            (Nat.add_le_add_right (Nat.add_le_add_left (hpis_le _) bs.length) 1).trans (by omega)⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private lemma firstFalseIdx_keyFindPivot {K : FinHypergraph} {T : Finset (Fin K.numVars)}
    (P : ℕ → Bool) (hP : ∀ k (hk : k < K.numVars), P k = decide
      ((⟨k, hk⟩ : Fin K.numVars) ∉ T ∧
        (⟨k, hk⟩ : Fin K.numVars) ∈ algPIS K.toFinset (insert ⟨k, hk⟩ T))) :
    firstFalseIdx ((List.range K.numVars).map (fun v ↦ !(P v)) ++ [false]) =
      match keyFindPivot K T with | none => K.numVars | some vf => vf.1 := by
  let bs := (List.range K.numVars).map (fun j ↦ !(P j))
  rcases hp : keyFindPivot K T with _ | vf
  · have hfalse : ∀ k < K.numVars, P k = false := fun k hk ↦ by
      rw [hP k hk, decide_eq_false_iff_not, keyFindPivot, List.find?_eq_none] at *
      exact fun hg ↦ hp ⟨k, hk⟩ (List.mem_finRange _) (decide_eq_true hg)
    have hrep : bs = List.replicate K.numVars true :=
      List.ext_getElem (by simp [bs]) fun j hj _ ↦ by simp [bs, hfalse j (by simpa [bs] using hj)]
    change firstFalseIdx (bs ++ [false]) = K.numVars
    rw [hrep, ← encodeUnary_def, ← List.append_nil (encodeUnary K.numVars),
      firstFalseIdx_encodeUnary_append]
  · have hlt : ∀ j < vf.1, P j = false := fun j hj ↦ by
      have hjn : j < K.numVars := hj.trans vf.2
      rw [hP j hjn, decide_eq_false_iff_not, keyFindPivot, List.find?_eq_some_iff_append] at *
      obtain ⟨_, before, after, hsplit, hbef⟩ := hp
      have hpair : (List.finRange K.numVars).Pairwise (fun a b : Fin K.numVars ↦ a.1 < b.1) := by
        simp [List.pairwise_iff_getElem]
      rw [hsplit, List.pairwise_append] at hpair
      rcases List.mem_append.mp (hsplit ▸ List.mem_finRange ⟨j, hjn⟩) with hbj | hrv
      · rintro ⟨h1, h2⟩; have hf := hbef ⟨j, hjn⟩ hbj; simp [h1, h2] at hf
      · rcases List.mem_cons.mp hrv with heq | haf
        · have : j = vf.1 := congrArg Fin.val heq; omega
        · have hlt' : vf.1 < j := (List.pairwise_cons.mp hpair.2.1).1 ⟨j, hjn⟩ haf; omega
    have hvf : P vf.1 = true := by
      rw [hP vf.1 vf.2, decide_eq_true_eq]; simpa using List.find?_some hp
    have htake : bs.take vf.1 = List.replicate vf.1 true :=
      List.ext_getElem (by simp [bs, vf.2.le]) fun j hj _ ↦ by
        have hjk : j < vf.1 := by
          rw [List.length_take, List.length_map, List.length_range, min_eq_left vf.2.le] at hj
          exact hj
        simp [bs, hlt j hjk]
    have hget : bs[vf.1]'(by simp [bs, vf.2]) = false := by simp [bs, hvf]
    have hsplit : bs = bs.take vf.1 ++ bs[vf.1]'(by simp [bs, vf.2]) :: bs.drop (vf.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop vf.1 bs]
      congr 1; exact (List.getElem_cons_drop (by simp [bs, vf.2])).symm
    have hfull : bs ++ [false] = encodeUnary vf.1 ++ (bs.drop (vf.1 + 1) ++ [false]) := by
      conv_lhs => rw [hsplit, htake, hget]
      rw [encodeUnary_def]; simp
    change firstFalseIdx (bs ++ [false]) = vf.1; rw [hfull, firstFalseIdx_encodeUnary_append]

private lemma iterUnary_keyStepVec_eq (K : FinHypergraph) :
    ∀ s ≤ K.edges.length * K.numVars,
      iterUnary (fun q : (FinHypergraph × ℕ) × List Bool ↦ keyStepVec q.1.1 q.1.2 q.2)
        (fun K ↦ [K.isSpernerBool && !decide (K.edges.length = 0)]) K s =
      (keyLoop K s).1 :: (keyLoop K s).2.flatMap (bitVec K.numVars) := by
  have hflat : ∀ {n : ℕ} (es : List (Finset (Fin n))),
      (es.flatMap (bitVec n)).length = es.length * n := fun es ↦ by
    induction es with
    | nil => simp
    | cons _ _ ih => simp [List.flatMap_cons, length_bitVec, ih]; ring
  intro s hs
  induction s with
  | zero => simp [iterUnary_zero, keyLoop]
  | succ s ih =>
    have hn_pos : 0 < K.numVars := Nat.pos_of_ne_zero fun h0 ↦ by
      have : K.edges.length * K.numVars = 0 := Nat.mul_eq_zero.mpr (Or.inr h0); omega
    have hi_lt : s / K.numVars < K.edges.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    rw [iterUnary_succ, ih (by omega)]; dsimp only [keyLoop, keyStep]
    have hdiv : (if K.numVars = 0 then 0 else s / K.numVars) = s / K.numVars := by simp [hn_pos.ne']
    have hmH : (if K.numVars = 0 then 0 else
        ((keyLoop K s).2.flatMap (bitVec K.numVars)).length / K.numVars) =
        (keyLoop K s).2.length := by
      rw [hflat]; simp [hn_pos.ne', Nat.mul_div_cancel _ hn_pos]
    cases hok : (keyLoop K s).1
    · simp [keyStepVec, hok]
    · dsimp only [keyStepVec]
      rw [edge_getD_eq hn_pos.ne' hi_lt, hdiv, hmH, hgEdgeVec_eq_bitVec hi_lt,
        circForwardChainVec_bitVec]
      let T := forwardChain (circularCNF (keyLoop K s).2.toFinset) K.edges[s / K.numVars]
      have heq : bvEq (bitVec K.numVars T) (bvUniv K.numVars) = decide (T = Finset.univ) := by
        rw [bvUniv_eq_bitVec, bvEq_bitVec]
      change (if bvEq (bitVec K.numVars T) (bvUniv K.numVars) = true then _ else _) = _; rw [heq]
      by_cases hTu : T = Finset.univ
      · simp [T, hTu, hok]
      · simp only [hTu, decide_false, Bool.false_eq_true, ↓reduceIte]
        let good : ℕ → Bool := fun v ↦
          !((bitVec K.numVars T).getD v false) &&
            (algPISVec K (bvInsert (bitVec K.numVars T) v)).getD v false
        have hv0 := firstFalseIdx_keyFindPivot (K := K) (T := T) good fun k hk ↦ by
          dsimp only [good]
          rw [getD_bitVec_fin T ⟨k, hk⟩, bvInsert_bitVec T ⟨k, hk⟩, algPISVec_bitVec K _,
            getD_bitVec_fin _ ⟨k, hk⟩]
          simp [Bool.decide_and]
        change (if decide (firstFalseIdx ((List.range K.numVars).map (fun v ↦ !(good v)) ++
          [false]) < K.numVars) = true then _ else _) = _
        rw [hv0]; rcases hp : keyFindPivot K T with _ | vf
        · simp [T, hTu]
        · simp only [vf.2, decide_true, ↓reduceIte, bvInsert_bitVec, algPISVec_bitVec]
          dsimp only [T] at hTu; simp [hTu, List.flatMap_append, List.flatMap_cons]

private lemma computableInPolyTime_keyStepVec :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ keyStepVec q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList (encodeProdList encodeFinHypergraph unaryUnit)
    (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let KFn : (FinHypergraph × ℕ) × List Bool → FinHypergraph := fun q ↦ q.1.1
  let accFn : (FinHypergraph × ℕ) × List Bool → List Bool := fun q ↦ q.2
  let nFn : (FinHypergraph × ℕ) × List Bool → ℕ := fun q ↦ q.1.1.numVars
  let esFn : (FinHypergraph × ℕ) × List Bool → List Bool := fun q ↦ q.2.tail
  let mHFn : (FinHypergraph × ℕ) × List Bool → ℕ := fun q ↦
    if decide (q.1.1.numVars = 0) then 0 else q.2.tail.length / q.1.1.numVars
  let iFn : (FinHypergraph × ℕ) × List Bool → ℕ := fun q ↦
    if decide (q.1.1.numVars = 0) then 0 else q.1.2 / q.1.1.numVars
  let tVecFn : (FinHypergraph × ℕ) × List Bool → List Bool := fun q ↦
    circForwardChainVec (nFn q) (mHFn q) (esFn q) (hgEdgeVec (KFn q) (iFn q))
  have hK : ComputableInPolyTime enc0 encodeFinHypergraph KFn :=
    p_l (p_l (computableInPolyTime_id _))
  have hs : ComputableInPolyTime enc0 unaryUnit
      (fun q : (FinHypergraph × ℕ) × List Bool ↦ q.1.2) :=
    p_l (computableInPolyTime_snd encodeFinHypergraph unaryUnit)
  have hacc : ComputableInPolyTime enc0 (id : List Bool → List Bool) accFn :=
    computableInPolyTime_snd _ _
  have hn := hK.comp computableInPolyTime_hgNumVars
  have hok := hacc.comp computableInPolyTime_list_headD
  have hes := hacc.comp computableInPolyTime_list_tail
  have hn0 := p_eq hn (computableInPolyTime_const _ _ 0)
  have hmH := hn0.ite (computableInPolyTime_const _ _ 0)
    (p_div (hes.comp (computableInPolyTime_length (id : List Bool → List Bool))) hn)
  have hi := hn0.ite (computableInPolyTime_const _ _ 0) (p_div hs hn)
  have htVec : ComputableInPolyTime enc0 (id : List Bool → List Bool) tVecFn :=
    (((hn.prodMk hmH).prodMk hes).prodMk
      ((hK.prodMk hi).comp computableInPolyTime_hgEdgeVec)).comp
      computableInPolyTime_circForwardChainVec
  have hUniv := (htVec.prodMk (hn.comp computableInPolyTime_bvUniv)).comp computableInPolyTime_bvEq
  have hv1 : ComputableInPolyTime enc1 unaryUnit
      (fun r : ((FinHypergraph × ℕ) × List Bool) × ℕ ↦ r.2) := computableInPolyTime_snd _ _
  have hnotGood : ComputableInPolyTime enc1 encodeBool
      (fun r : ((FinHypergraph × ℕ) × List Bool) × ℕ ↦
        !(!((tVecFn r.1).getD r.2 false) &&
          (algPISVec (KFn r.1) (bvInsert (tVecFn r.1) r.2)).getD r.2 false)) :=
    ((p_getD (p_l htVec) hv1).not.and
      (p_getD (((p_l hK).prodMk ((p_l htVec).prodMk hv1 |>.comp computableInPolyTime_bvInsert)).comp
        computableInPolyTime_algPISVec) hv1)).not
  let v₀Fn : (FinHypergraph × ℕ) × List Bool → ℕ := fun q ↦
    firstFalseIdx ((List.range (nFn q)).map (fun v ↦
      !(!((tVecFn q).getD v false) && (algPISVec (KFn q) (bvInsert (tVecFn q) v)).getD v false)) ++
      [false])
  have hv₀ : ComputableInPolyTime enc0 unaryUnit v₀Fn :=
    (p_app (hn.build_bool_list hnotGood) (computableInPolyTime_const _ _ [false])).comp
      computableInPolyTime_firstFalseIdx
  have hnewEdge := (hK.prodMk ((htVec.prodMk hv₀).comp computableInPolyTime_bvInsert)).comp
    computableInPolyTime_algPISVec
  have hbranch2 := ((hv₀.prodMk hn).comp computableInPolyTime_lt_unary).ite
    (p_cons (computableInPolyTime_const _ _ true) (p_app hes hnewEdge))
    (p_cons (computableInPolyTime_const _ _ false) hes)
  refine (hok.not.ite hacc
    (hUniv.ite (p_cons (computableInPolyTime_const _ _ true) hes) hbranch2)).of_eq fun q ↦ ?_
  cases hq : q.2 with
  | nil => simp [keyStepVec, accFn, hq]
  | cons b bs =>
    cases b
    · simp [keyStepVec, accFn, hq]
    · simp only [keyStepVec, KFn, accFn, nFn, esFn, mHFn, iFn, tVecFn, v₀Fn, Function.comp_apply,
        decide_eq_true_eq, hq, List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons]

/-- Computing `solveKeyRealization` is in polynomial time (`\label{t-comp-keyrealization}`). -/
theorem computableInPolyTime_solveKeyRealization :
    ComputableInPolyTime encodeFinHypergraph encodeOptionFinHypergraph solveKeyRealization := by
  let init : FinHypergraph → List Bool := fun K ↦
    [K.isSpernerBool && !decide (K.edges.length = 0)]
  let step : (FinHypergraph × ℕ) × List Bool → List Bool := fun q ↦ keyStepVec q.1.1 q.1.2 q.2
  let bound : FinHypergraph → ℕ := fun K ↦ K.edges.length * K.numVars
  have hbound : ComputableInPolyTime encodeFinHypergraph unaryUnit bound :=
    (computableInPolyTime_hgNumEdges.prodMk computableInPolyTime_hgNumVars).comp
      computableInPolyTime_mul_unary
  have hinit : ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool) init :=
    (computableInPolyTime_isSpernerBool.and ((computableInPolyTime_hgNumEdges.prodMk
      (computableInPolyTime_const _ _ 0)).comp computableInPolyTime_eq_unary).not).comp
      computableInPolyTime_list_encodeBool_to_list
  let S : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 3
  have hlen : ∀ K j, j ≤ bound K →
      (iterUnary step init K j).length ≤ S.eval (encodeFinHypergraph K).length := by
    have hinv : ∀ K j, 1 ≤ (iterUnary step init K j).length ∧
        (iterUnary step init K j).length ≤ 1 + j * K.numVars := fun K j ↦ by
      induction j with
      | zero => simp [iterUnary_zero, init]
      | succ j ih =>
        rw [iterUnary_succ]
        have hstep := length_keyStepVec_le K j (iterUnary step init K j) ih.1
        refine ⟨hstep.1, hstep.2.trans ?_⟩; rw [Nat.add_one_mul]; omega
    intro K j hj; let L := (encodeFinHypergraph K).length
    have hL := length_encodeFinHypergraph K
    have hmul : j * K.numVars ≤ L * L * L :=
      (Nat.mul_le_mul_right _ hj).trans
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    simp only [S, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc (iterUnary step init K j).length ≤ 1 + j * K.numVars := (hinv K j).2
      _ ≤ 1 + L * L * L := Nat.add_le_add_left hmul 1
      _ = 1 + L ^ 3 := by ring
  have hfinal := hbound.iterate_unary hinit computableInPolyTime_keyStepVec S hlen
  let finalVec : FinHypergraph → List Bool := fun K ↦ iterUnary step init K (bound K)
  have hok := hfinal.comp computableInPolyTime_list_headD
  have hn := computableInPolyTime_hgNumVars
  have hp := hfinal.comp computableInPolyTime_list_tail
  have hm := (p_eq hn (computableInPolyTime_const _ _ 0)).ite (computableInPolyTime_const _ _ 0)
    (p_div (hp.comp (computableInPolyTime_length (id : List Bool → List Bool))) hn)
  refine computableInPolyTime_encodeOptionFinHypergraph_of_bool_parts hok hn hm hp fun K ↦ ?_
  have heq : finalVec K = (keyLoop K (K.edges.length * K.numVars)).1 ::
      (keyLoop K (K.edges.length * K.numVars)).2.flatMap (bitVec K.numVars) :=
    iterUnary_keyStepVec_eq K (K.edges.length * K.numVars) le_rfl
  rw [solveKeyRealization_eq_keyLoop]
  cases hres : (keyLoop K (K.edges.length * K.numVars)).1
  · change (finalVec K).headD false = false; rw [heq, hres]; rfl
  · refine ⟨?_, rfl, ?_, ?_⟩
    · change List.headD (finalVec K) false = true; rw [heq, hres]; rfl
    · change (keyLoop K (K.edges.length * K.numVars)).2.length =
        if decide (K.numVars = 0) = true then 0 else (finalVec K).tail.length / K.numVars
      have hflat : ((keyLoop K (K.edges.length * K.numVars)).2.flatMap (bitVec K.numVars)).length =
          (keyLoop K (K.edges.length * K.numVars)).2.length * K.numVars := by
        induction (keyLoop K (K.edges.length * K.numVars)).2 with
        | nil => simp
        | cons _ _ ih => simp [List.flatMap_cons, length_bitVec, ih]; ring
      rw [heq, List.tail_cons, hflat]
      by_cases hn0 : K.numVars = 0
      · simp [hn0, keyLoop]
      · simp [hn0, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn0)]
    · change hgPayload ⟨K.numVars, (keyLoop K (K.edges.length * K.numVars)).2⟩ = (finalVec K).tail
      rw [heq, List.tail_cons, hgPayload_def]

/-- `keyRealizationLanguage` belongs to `InP encodeFinHypergraph`
(`\label{t-comp-keyrealization}`). -/
theorem inP_keyRealizationLanguage :
    InP encodeFinHypergraph keyRealizationLanguage :=
  inP_iff.mpr ⟨fun K ↦ (solveKeyRealization K).isSome,
    fun K ↦ (solveKeyRealization_isSome_iff K).symm,
    ((p_to_enc computableInPolyTime_solveKeyRealization).comp
      computableInPolyTime_list_headD).of_eq fun K ↦ by
        dsimp only [Function.comp_apply]
        cases solveKeyRealization K <;>
          simp [encodeOptionFinHypergraph_none, encodeOptionFinHypergraph_some]⟩

/-- Subtype corollary of `\label{t-comp-keyrealization}`: deciding key realizability restricted
to nonempty Sperner hypergraphs `K` belongs to `InP (encodeFinHypergraph ∘ Subtype.val)`. -/
theorem inP_keyRealizationLanguage_sperner :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {K : {K : FinHypergraph //
        IsAntichain (· ⊆ ·) (K.toFinset : Set (Finset (Fin K.numVars))) ∧ K.toFinset.Nonempty} |
        ∃ h : Finset (Fin K.1.numVars) → Bool,
          IsHypergraphHorn h ∧ minKeys h = K.1.toFinset} :=
  InP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨Subtype.val,
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl,
    fun K ↦ ⟨fun h ↦ mem_keyRealizationLanguage_iff.mpr ⟨K.2.1, K.2.2, h⟩,
      fun h ↦ (mem_keyRealizationLanguage_iff.mp h).2.2⟩⟩) inP_keyRealizationLanguage

/-- Subtype corollary of `\label{t-comp-keyrealization}` for arbitrary Sperner hypergraphs `K`
(including `∅`, since `minKeys h` is always nonempty for any Boolean function `h`). -/
theorem inP_keyRealizationLanguage_all_sperner :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {K : {K : FinHypergraph //
        IsAntichain (· ⊆ ·) (K.toFinset : Set (Finset (Fin K.numVars)))} |
        ∃ h : Finset (Fin K.1.numVars) → Bool,
          IsHypergraphHorn h ∧ minKeys h = K.1.toFinset} := by
  refine InP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨Subtype.val,
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl, fun K ↦ ?_⟩)
    inP_keyRealizationLanguage
  refine ⟨fun ⟨h, hh, hmin⟩ ↦ ?_, fun h ↦ (mem_keyRealizationLanguage_iff.mp h).2.2⟩
  classical
  let S : Finset (Finset (Fin K.1.numVars)) := Finset.univ.filter (IsKey h)
  have hS : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.antisymm (Finset.subset_univ _) (subset_hornClosure h _)⟩⟩
  obtain ⟨M, hMS, hMmin⟩ := S.exists_min_image Finset.card hS
  have hM : M ∈ minKeys h := mem_minKeys_iff.mpr ⟨(Finset.mem_filter.mp hMS).2, fun M' hss hK' ↦
    Nat.not_lt_of_ge (hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩))
      (Finset.card_lt_card hss)⟩
  exact mem_keyRealizationLanguage_iff.mpr ⟨K.2, ⟨M, hmin ▸ hM⟩, h, hh, hmin⟩

/-- Combined polynomial-time decision and construction theorem for key realization
(`\label{t-comp-keyrealization}`): `keyRealizationLanguage` is in `InP`, and `solveKeyRealization`
computes a witnessing circular hypergraph `H` with `H.edges.length ≤ K.numVars * K.edges.length`
in polynomial time whenever `K ∈ keyRealizationLanguage`. -/
theorem keyRealization_polyTime_spec :
    InP encodeFinHypergraph keyRealizationLanguage ∧
      ComputableInPolyTime encodeFinHypergraph encodeOptionFinHypergraph solveKeyRealization ∧
      ∀ K : FinHypergraph,
        ((solveKeyRealization K).isSome ↔ K ∈ keyRealizationLanguage) ∧
        ∀ H : FinHypergraph, solveKeyRealization K = some H →
          H.numVars = K.numVars ∧ H.edges.length ≤ K.numVars * K.edges.length ∧
          ∃ es : List (Finset (Fin K.numVars)), H = ⟨K.numVars, es⟩ ∧
            es.toFinset ⊆ potentialImplicateSets K.toFinset ∧
            minKeys (evalHornCNF (circularCNF es.toFinset)) = K.toFinset :=
  ⟨inP_keyRealizationLanguage, computableInPolyTime_solveKeyRealization, fun K ↦
    ⟨solveKeyRealization_isSome_iff K, fun H hEq ↦ by
      obtain ⟨-, -, hn, hlen, es, rfl, hpot, hmin⟩ := solveKeyRealization_eq_some_spec hEq
      exact ⟨hn, hlen, es, rfl, hpot, hmin⟩⟩⟩

/-! ### 3. Concrete `Fin 3` Positive and Negative Key-Realization Witnesses -/

/-- Positive `Fin 3` witness `Kpos = {{0, 1}, {0, 2}, {1, 2}}` in `keyRealizationLanguage`. -/
def posKeyHypergraphFinThree : FinHypergraph := ⟨3, [{0, 1}, {0, 2}, {1, 2}]⟩
/-- Definitional unfolding of `posKeyHypergraphFinThree`. -/
lemma posKeyHypergraphFinThree_def :
    posKeyHypergraphFinThree = ⟨3, [{0, 1}, {0, 2}, {1, 2}]⟩ := rfl
/-- Negative `Fin 3` witness `Kneg = {{0, 1}, {2}}`: nonempty and Sperner, yet outside
`keyRealizationLanguage`. -/
def negKeyHypergraphFinThree : FinHypergraph := ⟨3, [{0, 1}, {2}]⟩
/-- Definitional unfolding of `negKeyHypergraphFinThree`. -/
lemma negKeyHypergraphFinThree_def :
    negKeyHypergraphFinThree = ⟨3, [{0, 1}, {2}]⟩ := rfl

private lemma fin_three_antichain {es : List (Finset (Fin 3))}
    (h : ∀ A ∈ es, ∀ B ∈ es, A ≠ B → ¬ A ⊆ B) :
    IsAntichain (· ⊆ ·) ((⟨3, es⟩ : FinHypergraph).toFinset : Set (Finset (Fin 3))) := by
  intro A hA B hB hne hsub
  rw [Finset.mem_coe, FinHypergraph.mem_toFinset_iff] at hA hB; exact h A hA B hB hne hsub

/-- `posKeyHypergraphFinThree` belongs to `keyRealizationLanguage`, realized by `{{0, 1, 2}}`. -/
theorem posKeyHypergraphFinThree_mem_keyRealizationLanguage :
    posKeyHypergraphFinThree ∈ keyRealizationLanguage := by
  change (⟨3, [{0, 1}, {0, 2}, {1, 2}]⟩ : FinHypergraph) ∈ keyRealizationLanguage
  rw [mem_keyRealizationLanguage_iff]
  let h : Finset (Fin 3) → Bool := evalHornCNF (circularCNF ({{0, 1, 2}} : Finset (Finset (Fin 3))))
  have hh_hg : IsHypergraphHorn h := ⟨{{0, 1, 2}}, rfl⟩
  refine ⟨fin_three_antichain (by decide), ⟨{0, 1}, FinHypergraph.mem_toFinset_iff.mpr (by simp)⟩,
    h, hh_hg, ?_⟩
  have htrue : ∀ T : Finset (Fin 3), T ∈ trueFinset h ↔ T.card ≠ 2 := fun T ↦ by
    rw [mem_trueFinset_iff]
    change evalHornCNF (circularCNF ({{0, 1, 2}} : Finset (Finset (Fin 3)))) T = true ↔ _
    rw [evalHornCNF_circularCNF_eq_true_iff]; simp only [Finset.mem_singleton, forall_eq]
    have hEq : ({0, 1, 2} : Finset (Fin 3)) \ T = Tᶜ := by ext x; fin_cases x <;> simp
    rw [hEq]; have hc := Finset.card_add_card_compl T; rw [Fintype.card_fin] at hc; omega
  have hkey : ∀ X : Finset (Fin 3), IsKey h X ↔ 2 ≤ X.card := fun X ↦ by
    rw [isKey_iff_forall_mem_trueFinset hh_hg.isDefiniteHorn]
    simpa only [htrue] using (by decide : ∀ Y : Finset (Fin 3),
      (∀ T : Finset (Fin 3), T.card ≠ 2 → Y ⊆ T → T = Finset.univ) ↔ 2 ≤ Y.card) X
  ext X; rw [mem_minKeys_iff, FinHypergraph.mem_toFinset_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  simpa only [hkey] using (by decide : ∀ Y : Finset (Fin 3),
    (2 ≤ Y.card ∧ ∀ X' ⊂ Y, ¬ 2 ≤ X'.card) ↔ (Y = {0, 1} ∨ Y = {0, 2} ∨ Y = {1, 2})) X

/-- `negKeyHypergraphFinThree` does not belong to `keyRealizationLanguage`. -/
theorem negKeyHypergraphFinThree_notMem_keyRealizationLanguage :
    negKeyHypergraphFinThree ∉ keyRealizationLanguage := by
  change (⟨3, [{0, 1}, {2}]⟩ : FinHypergraph) ∉ keyRealizationLanguage
  intro hmem; obtain ⟨hKanti, hKne, g, hg, hgK⟩ := mem_keyRealizationLanguage_iff.mp hmem
  have hKeq : (⟨3, [{0, 1}, {2}]⟩ : FinHypergraph).toFinset =
      ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := by rw [FinHypergraph.toFinset_def]; simp
  rw [hKeq] at hKanti hKne hgK
  have hmin_pot := (exists_isHypergraphHorn_minKeys_eq_iff hKne hKanti).mp ⟨g, hg, hgK⟩
  have hcompl : ∀ a : Fin 3, a ≠ 2 → ({a} : Finset (Fin 3)) ∈
      ({{0, 1}, {2}} : Finset (Finset (Fin 3))).transversalDual.complFamily := fun a ha ↦ by
    rw [Finset.mem_complFamily_iff, Finset.mem_transversalDual_iff, Finset.isMinimalTransversal_iff]
    refine ⟨fun E hE ↦ ?_, fun T' hssub hT' ↦ hssub.ne (Finset.Subset.antisymm hssub.subset
      fun x hx ↦ ?_)⟩
    · rcases Finset.mem_insert.mp hE with rfl | hE2
      · fin_cases a <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact (ha rfl).elim]
      · rw [Finset.mem_singleton] at hE2; subst hE2; exact ⟨2, by simp [ha.symm]⟩
    · obtain ⟨u, hu⟩ := hT' {2} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨v, hv⟩ := hT' {0, 1} (Finset.mem_insert_self _ _)
      rw [Finset.mem_inter, Finset.mem_singleton] at hu; rw [Finset.mem_inter] at hv
      have hvc : v ∈ ({a} : Finset (Fin 3))ᶜ := hssub.subset hv.1
      fin_cases a <;> fin_cases x <;> fin_cases u <;> fin_cases v <;> simp_all
  have hpot_true :
      evalHornCNF (circularCNF (potentialImplicateSets ({{0, 1}, {2}} : Finset (Finset (Fin 3)))))
        ({2} : Finset (Fin 3)) = true := by
    rw [evalHornCNF_circularCNF_eq_true_iff]; intro I hI
    rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff] at hI
    have h0 := hI {0} (hcompl 0 (by decide)); have h1 := hI {1} (hcompl 1 (by decide))
    rw [evalHornCNF_circularCNF_eq_true_iff] at h0 h1
    exact (by decide : ∀ J : Finset (Fin 3),
      (J \ {0}).card ≠ 1 → (J \ {1}).card ≠ 1 → (J \ {2}).card ≠ 1) I
      (h0 I (Finset.mem_singleton_self I)) (h1 I (Finset.mem_singleton_self I))
  have hmem2 : ({2} : Finset (Fin 3)) ∈ minKeys (evalHornCNF (circularCNF
      (potentialImplicateSets ({{0, 1}, {2}} : Finset (Finset (Fin 3)))))) := by
    rw [hmin_pot]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hEq := (isKey_iff_forall_mem_trueFinset (isDefiniteHorn_evalHornCNF_circularCNF _)).mp
    (mem_minKeys_iff.mp hmem2).1 {2} (mem_trueFinset_iff.mpr hpot_true) Subset.rfl
  exact absurd (hEq ▸ Finset.mem_univ (0 : Fin 3)) (by decide)

/-- `solveKeyRealization` returns `some` on `posKeyHypergraphFinThree` and `none` on
`negKeyHypergraphFinThree`. -/
theorem solveKeyRealization_pos_and_neg_fin_three :
    (solveKeyRealization posKeyHypergraphFinThree).isSome = true ∧
      solveKeyRealization negKeyHypergraphFinThree = none :=
  ⟨(solveKeyRealization_isSome_iff posKeyHypergraphFinThree).mpr
    posKeyHypergraphFinThree_mem_keyRealizationLanguage,
   (Option.not_isSome_iff_eq_none).mp (by
    rw [solveKeyRealization_isSome_iff]
    exact negKeyHypergraphFinThree_notMem_keyRealizationLanguage)⟩

/-- Non-vacuity witness for `keyRealizationLanguage`: there exist nonempty Sperner hypergraphs
both inside and outside `keyRealizationLanguage`. -/
theorem exists_keyRealizationLanguage_witness :
    ∃ K₁ K₂ : FinHypergraph,
      K₁ ∈ keyRealizationLanguage ∧ K₂ ∉ keyRealizationLanguage ∧
      K₂.toFinset.Nonempty ∧
      IsAntichain (· ⊆ ·) (K₂.toFinset : Set (Finset (Fin K₂.numVars))) :=
  ⟨posKeyHypergraphFinThree, ⟨3, [{0, 1}, {2}]⟩,
    posKeyHypergraphFinThree_mem_keyRealizationLanguage,
    negKeyHypergraphFinThree_notMem_keyRealizationLanguage,
    ⟨{2}, FinHypergraph.mem_toFinset_iff.mpr (by simp)⟩, fin_three_antichain (by decide)⟩

end Papers.arxiv_2301_05461
