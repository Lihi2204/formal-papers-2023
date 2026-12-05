module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_02390.MoonMoserFox

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tomita–Tanaka–Takahashi (2006) Pivoting Maximal Clique Enumerator in `TimeM ℕ`

Implements and verifies the Tomita–Tanaka–Takahashi pivoting Bron–Kerbosch maximal clique
enumeration algorithm inside `Cslib.Algorithms.Lean.TimeM ℕ` (cited in `main.tex:160, 317`):

- `tomitaEnum`: executable cost-tracked enumerator on `SimpleGraph (Fin m)`.
- `tomitaEnum_correct`: duplicate-free exactness
  `(tomitaEnum G).ret.toFinset = G.maximalCliquesFinset`.
- `tomitaEnum_time_le`: worst-case bound
  `((tomitaEnum G).time : ℝ) ≤ 12 * (m + 1) ^ 2 * 3 ^ (m / 3)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_02390

open Cslib.Algorithms.Lean

/-! ### Helper Inequalities for Pivot Recurrence -/

section PivotArithmetic

/-- Elementary recurrence inequality: `4 * 3 ^ (1 / 3) ≥ 5`. -/
private lemma five_le_four_mul_three_rpow_third : (5 : ℝ) ≤ 4 * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h0 : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hpow : (5 : ℝ) ^ 3 ≤ (4 * (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    have hr : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 3 := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, hr]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) h0 hpow

/-- Tomita branching recurrence step: for `1 ≤ k ≤ p`,
`1 + k * (4 * 3 ^ ((p - k) / 3) - 3) ≤ 4 * 3 ^ (p / 3) - 3`. -/
private lemma tomita_recurrence_step {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    1 + (k : ℝ) * (4 * (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) - 3) ≤
      4 * (3 : ℝ) ^ ((p : ℝ) / 3) - 3 := by
  by_cases hk : k = 1
  · subst hk
    have hsplit : (3 : ℝ) ^ ((p : ℝ) / 3) =
        (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hkp, Nat.cast_one]
      ring
    have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h5 := five_le_four_mul_three_rpow_third
    rw [hsplit]
    nlinarith
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    have hkpow : (k : ℝ) * (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) ≤ (3 : ℝ) ^ ((p : ℝ) / 3) := by
      calc (k : ℝ) * (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3)
          ≤ (3 : ℝ) ^ ((k : ℝ) / 3) * (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) := by
            gcongr
            exact nat_le_three_rpow_div_three k
        _ = (3 : ℝ) ^ ((p : ℝ) / 3) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1
            rw [Nat.cast_sub hkp]
            ring
    nlinarith

end PivotArithmetic

/-! ### Pivoting Bron–Kerbosch Implementation and Verification -/

section Tomita

/-- Deterministically select a pivot `u ∈ S` maximizing `(P ∩ G.neighborFinset u).card`. -/
def choosePivot {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (P S : Finset (Fin m)) (hS : S.Nonempty) : Fin m :=
  let xs := S.sort (· ≤ ·)
  have hxs : xs ≠ [] := by
    intro h
    obtain ⟨a, ha⟩ := hS
    have : a ∈ xs := (Finset.mem_sort _).mpr ha
    rw [h] at this
    exact List.not_mem_nil this
  xs.tail.foldl (fun best v ↦
    if (P ∩ G.neighborFinset best).card < (P ∩ G.neighborFinset v).card then v else best)
    (xs.head hxs)

/-- Specification of `choosePivot`: it returns an element of `S` maximizing
`(P ∩ G.neighborFinset u).card` over all `u ∈ S`. -/
private lemma choosePivot_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (P S : Finset (Fin m)) (hS : S.Nonempty) :
    choosePivot G P S hS ∈ S ∧
      ∀ v ∈ S, (P ∩ G.neighborFinset v).card ≤
        (P ∩ G.neighborFinset (choosePivot G P S hS)).card := by
  let f : Fin m → ℕ := fun u ↦ (P ∩ G.neighborFinset u).card
  let step : Fin m → Fin m → Fin m := fun best v ↦ if f best < f v then v else best
  have hfold : ∀ (l : List (Fin m)) (init : Fin m),
      (init ∈ S ∧ ∀ x ∈ l, x ∈ S) →
      l.foldl step init ∈ S ∧
        f init ≤ f (l.foldl step init) ∧
        ∀ x ∈ l, f x ≤ f (l.foldl step init) := by
    intro l
    induction l with
    | nil =>
      intro init h
      exact ⟨h.1, le_rfl, fun _ hx ↦ absurd hx List.not_mem_nil⟩
    | cons a tl ih =>
      intro init ⟨hinit, hall⟩
      simp only [List.foldl_cons]
      have haS : a ∈ S := hall a List.mem_cons_self
      have htlS : ∀ x ∈ tl, x ∈ S := fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
      have hstepS : step init a ∈ S := by
        simp only [step]
        split_ifs <;> assumption
      have hstep_init : f init ≤ f (step init a) := by
        simp only [step]
        split_ifs with hlt
        · exact le_of_lt hlt
        · exact le_rfl
      have hstep_a : f a ≤ f (step init a) := by
        simp only [step]
        split_ifs with hlt
        · exact le_rfl
        · omega
      obtain ⟨hresS, hres_ge, hres_tl⟩ := ih (step init a) ⟨hstepS, htlS⟩
      refine ⟨hresS, le_trans hstep_init hres_ge, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact le_trans hstep_a hres_ge
      · exact hres_tl x hxtl
  unfold choosePivot
  set xs := S.sort (· ≤ ·)
  have hxs : xs ≠ [] := by
    intro h
    obtain ⟨a, ha⟩ := hS
    have : a ∈ xs := (Finset.mem_sort _).mpr ha
    rw [h] at this
    exact List.not_mem_nil this
  have hhead_mem : xs.head hxs ∈ S :=
    (Finset.mem_sort _).mp (List.head_mem hxs)
  have htail_mem : ∀ x ∈ xs.tail, x ∈ S :=
    fun x hx ↦ (Finset.mem_sort _).mp (List.mem_of_mem_tail hx)
  obtain ⟨hmem, hge_head, hge_tail⟩ := hfold xs.tail (xs.head hxs) ⟨hhead_mem, htail_mem⟩
  refine ⟨hmem, ?_⟩
  intro v hv
  have hv_xs : v ∈ xs := (Finset.mem_sort _).mpr hv
  rw [← List.cons_head_tail hxs] at hv_xs
  rcases List.mem_cons.mp hv_xs with rfl | hv_tl
  · exact hge_head
  · exact hge_tail v hv_tl

mutual

/-- Recursive Tomita–Tanaka–Takahashi pivoting Bron–Kerbosch algorithm in `TimeM ℕ`, terminating
strictly on `(P.card, 1, 0)`. -/
def tomitaRec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (R P X : Finset (Fin m)) : TimeM ℕ (List (Finset (Fin m))) :=
  if hP : P = ∅ then do
    TimeM.tick 1
    if X = ∅ then pure [R] else pure []
  else
    have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
    have hPXne : (P ∪ X).Nonempty := hPne.mono Finset.subset_union_left
    let u := choosePivot G P (P ∪ X) hPXne
    let B := P \ G.neighborFinset u
    let bs := B.sort (· ≤ ·)
    do
      TimeM.tick ((m + 1) ^ 2)
      tomitaLoop G R P bs P X
        (fun v hv ↦ (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1)
        Finset.Subset.rfl
termination_by (P.card, 1, 0)
decreasing_by
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

/-- Branching loop of `tomitaRec`, iterating through pivot non-neighbors `l ⊆ Pcur ⊆ P`. -/
def tomitaLoop {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (R P : Finset (Fin m)) :
    (l : List (Fin m)) → (Pcur Xcur : Finset (Fin m)) →
      (∀ v ∈ l, v ∈ Pcur) → Pcur ⊆ P → TimeM ℕ (List (Finset (Fin m)))
  | [], _, _, _, _ => pure []
  | v :: vs, Pcur, Xcur, hv_in, hsubP => do
    TimeM.tick (m + 1)
    let P' := Pcur ∩ G.neighborFinset v
    let X' := Xcur ∩ G.neighborFinset v
    have hvPcur : v ∈ Pcur := hv_in v List.mem_cons_self
    have hv_not_P' : v ∉ P' := by simp [P']
    have hP'_ssub : P' ⊂ Pcur := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun h ↦ hv_not_P' (h ▸ hvPcur)⟩
    have hP'_lt : P'.card < P.card :=
      lt_of_lt_of_le (Finset.card_lt_card hP'_ssub) (Finset.card_le_card hsubP)
    let c1 ← tomitaRec G (insert v R) P' X'
    have hsub_erase : Pcur.erase v ⊆ P := (Finset.erase_subset v Pcur).trans hsubP
    let c2 ←
      if hvs : ∀ w ∈ vs, w ∈ Pcur.erase v then
        tomitaLoop G R P vs (Pcur.erase v) (insert v Xcur) hvs hsub_erase
      else
        pure []
    pure (c1 ++ c2)
termination_by l _ _ _ _ => (P.card, 0, l.length)
decreasing_by
  · exact Prod.Lex.left _ _ hP'_lt
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))

end

/-- **Tomita–Tanaka–Takahashi (2006) maximal clique enumerator** on `SimpleGraph (Fin m)` in
`Cslib.Algorithms.Lean.TimeM ℕ`. -/
def tomitaEnum {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    TimeM ℕ (List (Finset (Fin m))) :=
  tomitaRec G ∅ Finset.univ ∅

/-- Invariant predicate for `tomitaRec G R P X`. -/
private def TomitaInv {m : ℕ} (G : SimpleGraph (Fin m)) (R P X : Finset (Fin m)) : Prop :=
  G.IsClique (R : Set (Fin m)) ∧
  Disjoint R P ∧ Disjoint R X ∧ Disjoint P X ∧
  (∀ v ∈ P, ∀ r ∈ R, G.Adj v r) ∧
  (∀ x ∈ X, ∀ r ∈ R, G.Adj x r) ∧
  (∀ w : Fin m, w ∉ R → (∀ r ∈ R, G.Adj w r) → w ∈ P ∪ X)

/-- Stepping `TomitaInv` into a child branch `(insert v R, P ∩ N(v), X ∩ N(v))`. -/
private lemma tomitaInv_step {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {R P X : Finset (Fin m)} (hinv : TomitaInv G R P X) {v : Fin m} (hvP : v ∈ P) :
    TomitaInv G (insert v R) (P ∩ G.neighborFinset v) (X ∩ G.neighborFinset v) := by
  rcases hinv with ⟨hRcl, hRP, hRX, hPX, hPR, hXR, hcov⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hRcl, fun r hr _ ↦ hPR v hvP r hr⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hxN := (Finset.mem_inter.mp hx').2
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact G.loopless.irrefl x ((SimpleGraph.mem_neighborFinset G _ _).mp hxN)
    · exact Finset.disjoint_left.mp hRP hxR (Finset.mem_inter.mp hx').1
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hxN := (Finset.mem_inter.mp hx').2
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact G.loopless.irrefl x ((SimpleGraph.mem_neighborFinset G _ _).mp hxN)
    · exact Finset.disjoint_left.mp hRX hxR (Finset.mem_inter.mp hx').1
  · exact hPX.mono Finset.inter_subset_left Finset.inter_subset_left
  · intro w hw r hr
    rcases Finset.mem_inter.mp hw with ⟨hwP, hwN⟩
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · exact ((SimpleGraph.mem_neighborFinset G _ _).mp hwN).symm
    · exact hPR w hwP r hrR
  · intro w hw r hr
    rcases Finset.mem_inter.mp hw with ⟨hwX, hwN⟩
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · exact ((SimpleGraph.mem_neighborFinset G _ _).mp hwN).symm
    · exact hXR w hwX r hrR
  · intro w hw_not hall
    have hwR : w ∉ R := fun h ↦ hw_not (Finset.mem_insert.mpr (Or.inr h))
    have hwPX : w ∈ P ∪ X := hcov w hwR (fun r hr ↦ hall r (Finset.mem_insert_of_mem hr))
    have hwN : w ∈ G.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr (hall v (Finset.mem_insert_self v R)).symm
    rcases Finset.mem_union.mp hwPX with hwP | hwX
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwP, hwN⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwX, hwN⟩)

/-- Moving `v ∈ P` from `P` to `X` preserves `TomitaInv`. -/
private lemma tomitaInv_move {m : ℕ} {G : SimpleGraph (Fin m)}
    {R P X : Finset (Fin m)} (hinv : TomitaInv G R P X) {v : Fin m} (hvP : v ∈ P) :
    TomitaInv G R (P.erase v) (insert v X) := by
  rcases hinv with ⟨hRcl, hRP, hRX, hPX, hPR, hXR, hcov⟩
  have hvR : v ∉ R := Finset.disjoint_right.mp hRP hvP
  refine ⟨hRcl, hRP.mono_right (Finset.erase_subset v P), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_insert_right.mpr ⟨hvR, hRX⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_erase.mp hx with ⟨hxv, hxP⟩
    rcases Finset.mem_insert.mp hx' with rfl | hxX
    · exact hxv rfl
    · exact Finset.disjoint_left.mp hPX hxP hxX
  · intro w hw r hr
    exact hPR w (Finset.mem_erase.mp hw).2 r hr
  · intro w hw r hr
    rcases Finset.mem_insert.mp hw with rfl | hwX
    · exact hPR w hvP r hr
    · exact hXR w hwX r hr
  · intro w hwR hall
    rcases Finset.mem_union.mp (hcov w hwR hall) with hwP | hwX
    · by_cases hwv : w = v
      · subst hwv
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hwP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hwX)

/-- Joint correctness and time bound for `tomitaRec`, proved by strong induction on `P.card`. -/
private lemma tomitaRec_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ∀ p : ℕ, ∀ (R P X : Finset (Fin m)), P.card = p → TomitaInv G R P X →
      (tomitaRec G R P X).ret.Nodup ∧
      (∀ C : Finset (Fin m), C ∈ (tomitaRec G R P X).ret ↔
        C ∈ G.maximalCliquesFinset ∧ R ⊆ C ∧ C ⊆ R ∪ P) ∧
      ((tomitaRec G R P X).time : ℝ) ≤
        (3 * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 * (3 : ℝ) ^ ((p : ℝ) / 3) - 3) := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro R P X hPp hinv
    unfold tomitaRec
    by_cases hP : P = ∅
    · subst hP
      have hp0 : p = 0 := by simpa using hPp.symm
      subst hp0
      simp only [↓reduceDIte]
      by_cases hX : X = ∅
      · subst hX
        simp only [↓reduceIte, bind_pure_comp, TimeM.ret_map, TimeM.time_map,
          TimeM.time_tick]
        have hRmax : R ∈ G.maximalCliquesFinset := by
          rw [SimpleGraph.mem_maximalCliquesFinset_iff,
            SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
          refine ⟨hinv.1, fun w hwR ↦ ?_⟩
          by_contra hall
          push Not at hall
          have hwPX := hinv.2.2.2.2.2.2 w hwR hall
          simp at hwPX
        refine ⟨List.nodup_singleton R, ?_, ?_⟩
        · intro C
          simp only [List.mem_singleton, Finset.union_empty]
          constructor
          · rintro rfl
            exact ⟨hRmax, Finset.Subset.rfl, Finset.Subset.rfl⟩
          · rintro ⟨_, hRC, hCR⟩
            exact Finset.Subset.antisymm hCR hRC
        · norm_num
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
      · simp only [hX, ↓reduceIte, bind_pure_comp, TimeM.ret_map, TimeM.time_map,
          TimeM.time_tick]
        refine ⟨List.nodup_nil, ?_, ?_⟩
        · intro C
          simp only [List.not_mem_nil, Finset.union_empty, false_iff, not_and]
          intro hCmax hRC hCR
          have hEq : C = R := Finset.Subset.antisymm hCR hRC
          subst hEq
          obtain ⟨x, hxX⟩ := Finset.nonempty_iff_ne_empty.mpr hX
          have hxR : x ∉ C := Finset.disjoint_right.mp hinv.2.2.1 hxX
          have hM := SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp
            (SimpleGraph.mem_maximalCliquesFinset_iff.mp hCmax)
          obtain ⟨y, hyC, hna⟩ := hM.2 x hxR
          exact hna (hinv.2.2.2.2.2.1 x hxX y hyC)
        · norm_num
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
    · simp only [hP, ↓reduceDIte]
      have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
      have hPXne : (P ∪ X).Nonempty := hPne.mono Finset.subset_union_left
      set u := choosePivot G P (P ∪ X) hPXne
      have ⟨huPX, huMax⟩ := choosePivot_spec G P (P ∪ X) hPXne
      set B := P \ G.neighborFinset u
      set bs := B.sort (· ≤ ·)
      have hbs_nd : bs.Nodup := Finset.sort_nodup B (· ≤ ·)
      have hbs_mem : ∀ v, v ∈ bs ↔ v ∈ B := fun v ↦ Finset.mem_sort _
      have hloop : ∀ (l : List (Fin m)) (Pcur Xcur : Finset (Fin m))
          (hlin : ∀ v ∈ l, v ∈ Pcur) (hsubP : Pcur ⊆ P),
          l.Nodup →
          TomitaInv G R Pcur Xcur →
          (∀ v ∈ l, (Pcur ∩ G.neighborFinset v).card ≤ p - B.card) →
          let res := tomitaLoop G R P l Pcur Xcur hlin hsubP
          res.ret.Nodup ∧
          (∀ C : Finset (Fin m), C ∈ res.ret ↔
            C ∈ G.maximalCliquesFinset ∧ R ⊆ C ∧ C ⊆ R ∪ Pcur ∧ ∃ v ∈ l, v ∈ C) ∧
          (res.time : ℝ) ≤
            (l.length : ℝ) * (((m + 1 : ℕ) : ℝ) +
              (3 * ((m + 1 : ℕ) : ℝ) ^ 2) *
                (4 * (3 : ℝ) ^ (((p - B.card : ℕ) : ℝ) / 3) - 3)) := by
        intro l
        induction l with
        | nil =>
          intro Pcur Xcur hlin hsubP _ _ _
          simp [tomitaLoop]
        | cons v vs ihl =>
          intro Pcur Xcur hlin hsubP hnd hinvCur hcard_le
          have hnd_cons := List.nodup_cons.mp hnd
          have hvPcur : v ∈ Pcur := hlin v List.mem_cons_self
          have hvs_in : ∀ w ∈ vs, w ∈ Pcur.erase v := by
            intro w hw
            exact Finset.mem_erase.mpr
              ⟨fun h ↦ hnd_cons.1 (h ▸ hw), hlin w (List.mem_cons_of_mem v hw)⟩
          have hsub_erase : Pcur.erase v ⊆ P := (Finset.erase_subset v Pcur).trans hsubP
          have hinv_child := tomitaInv_step hinvCur hvPcur
          have hinv_next := tomitaInv_move hinvCur hvPcur
          have hP'_lt : (Pcur ∩ G.neighborFinset v).card < p := by
            rw [← hPp]
            have hv_not : v ∉ Pcur ∩ G.neighborFinset v := by simp
            exact lt_of_lt_of_le
              (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left, fun h ↦ hv_not (h.symm ▸ hvPcur)⟩))
              (Finset.card_le_card hsubP)
          have hchild := ih (Pcur ∩ G.neighborFinset v).card hP'_lt
            (insert v R) (Pcur ∩ G.neighborFinset v) (Xcur ∩ G.neighborFinset v) rfl hinv_child
          have hcard_next : ∀ w ∈ vs,
              ((Pcur.erase v) ∩ G.neighborFinset w).card ≤ p - B.card := by
            intro w hw
            exact (Finset.card_le_card
              (Finset.inter_subset_inter_right (Finset.erase_subset v Pcur))).trans
              (hcard_le w (List.mem_cons_of_mem v hw))
          have hnext := ihl (Pcur.erase v) (insert v Xcur) hvs_in hsub_erase
            hnd_cons.2 hinv_next hcard_next
          dsimp only
          rw [tomitaLoop]
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          split_ifs
          simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hchild.1, hnext.1, ?_⟩
            intro C₁ hC₁ C₂ hC₂ heq
            subst heq
            have hvC : v ∈ C₁ := (hchild.2.1 C₁).mp hC₁ |>.2.1 (Finset.mem_insert_self v R)
            have hCsub : C₁ ⊆ R ∪ Pcur.erase v := (hnext.2.1 C₁).mp hC₂ |>.2.2.1
            have hvR : v ∉ R := Finset.disjoint_right.mp hinvCur.2.1 hvPcur
            rcases Finset.mem_union.mp (hCsub hvC) with hvR' | hvEr
            · exact hvR hvR'
            · exact (Finset.mem_erase.mp hvEr).1 rfl
          · intro C
            rw [List.mem_append, hchild.2.1, hnext.2.1]
            constructor
            · rintro (⟨hCM, hsub1, hsub2⟩ | ⟨hCM, hsub1, hsub2, ⟨w, hwvs, hwC⟩⟩)
              · refine ⟨hCM, (Finset.subset_insert v R).trans hsub1, ?_,
                  ⟨v, List.mem_cons_self, hsub1 (Finset.mem_insert_self v R)⟩⟩
                intro x hx
                rcases Finset.mem_union.mp (hsub2 hx) with hx1 | hx2
                · rcases Finset.mem_insert.mp hx1 with rfl | hxR
                  · exact Finset.mem_union_right _ hvPcur
                  · exact Finset.mem_union_left _ hxR
                · exact Finset.mem_union_right _ (Finset.mem_inter.mp hx2).1
              · refine ⟨hCM, hsub1, ?_, ⟨w, List.mem_cons_of_mem v hwvs, hwC⟩⟩
                exact hsub2.trans (Finset.union_subset_union_right (Finset.erase_subset v Pcur))
            · rintro ⟨hCM, hRC, hCRP, ⟨w, hw_mem, hwC⟩⟩
              by_cases hvC : v ∈ C
              · left
                refine ⟨hCM, Finset.insert_subset hvC hRC, ?_⟩
                intro x hx
                by_cases hxv : x = v
                · subst hxv
                  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                · rcases Finset.mem_union.mp (hCRP hx) with hxR | hxP
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxR)
                  · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxP, ?_⟩)
                    have hCcl := SimpleGraph.isClique_of_mem_maximalCliquesFinset hCM
                    exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hCcl hvC hx (Ne.symm hxv))
              · right
                refine ⟨hCM, hRC, ?_, ?_⟩
                · intro x hx
                  rcases Finset.mem_union.mp (hCRP hx) with hxR | hxP
                  · exact Finset.mem_union_left _ hxR
                  · exact Finset.mem_union_right _
                      (Finset.mem_erase.mpr ⟨fun h ↦ hvC (h ▸ hx), hxP⟩)
                · rcases List.mem_cons.mp hw_mem with rfl | hw_vs
                  · exact absurd hwC hvC
                  · exact ⟨w, hw_vs, hwC⟩
          · have hchild_exp :
                (3 : ℝ) ^ (((Pcur ∩ G.neighborFinset v).card : ℝ) / 3) ≤
                  (3 : ℝ) ^ (((p - B.card : ℕ) : ℝ) / 3) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hle : (Pcur ∩ G.neighborFinset v).card ≤ p - B.card :=
                hcard_le v List.mem_cons_self
              have hleR : ((Pcur ∩ G.neighborFinset v).card : ℝ) ≤ ((p - B.card : ℕ) : ℝ) := by
                exact_mod_cast hle
              linarith
            have hchild_t : ((tomitaRec G (insert v R) (Pcur ∩ G.neighborFinset v)
                (Xcur ∩ G.neighborFinset v)).time : ℝ) ≤
                (3 * ((m + 1 : ℕ) : ℝ) ^ 2) *
                  (4 * (3 : ℝ) ^ (((p - B.card : ℕ) : ℝ) / 3) - 3) := by
              calc _ ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ 2) *
                    (4 * (3 : ℝ) ^ (((Pcur ∩ G.neighborFinset v).card : ℝ) / 3) - 3) := hchild.2.2
                _ ≤ _ := by
                    have hnn : (0 : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
                    nlinarith
            have hn_t := hnext.2.2
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hchild_t hn_t ⊢
            linarith
      have hcard_bs : ∀ v ∈ bs, (P ∩ G.neighborFinset v).card ≤ p - B.card := by
        intro v hv
        have hvP : v ∈ P := (Finset.mem_sdiff.mp ((hbs_mem v).mp hv)).1
        have h1 : (P ∩ G.neighborFinset v).card ≤ (P ∩ G.neighborFinset u).card :=
          huMax v (Finset.mem_union_left X hvP)
        have hsplit : (P ∩ G.neighborFinset u).card + B.card = P.card := by
          simp [B]
        omega
      have hbs_in : ∀ v ∈ bs, v ∈ P := fun v hv ↦ (Finset.mem_sdiff.mp ((hbs_mem v).mp hv)).1
      have hloop_res := hloop bs P X hbs_in Finset.Subset.rfl hbs_nd hinv hcard_bs
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      refine ⟨hloop_res.1, ?_, ?_⟩
      · intro C
        rw [hloop_res.2.1]
        constructor
        · rintro ⟨hCM, hRC, hCRP, -⟩
          exact ⟨hCM, hRC, hCRP⟩
        · rintro ⟨hCM, hRC, hCRP⟩
          refine ⟨hCM, hRC, hCRP, ?_⟩
          by_contra hno
          push Not at hno
          have hu_notC : u ∉ C := by
            intro huC
            rcases Finset.mem_union.mp (hCRP huC) with huR | huP
            · rcases Finset.mem_union.mp huPX with huP' | huX
              · exact Finset.disjoint_left.mp hinv.2.1 huR huP'
              · exact Finset.disjoint_left.mp hinv.2.2.1 huR huX
            · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨huP, by simp⟩
              exact hno u ((hbs_mem u).mpr huB) huC
          have hM := SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp
            (SimpleGraph.mem_maximalCliquesFinset_iff.mp hCM)
          obtain ⟨y, hyC, hna⟩ := hM.2 u hu_notC
          rcases Finset.mem_union.mp (hCRP hyC) with hyR | hyP
          · rcases Finset.mem_union.mp huPX with huP | huX
            · exact hna (hinv.2.2.2.2.1 u huP y hyR)
            · exact hna (hinv.2.2.2.2.2.1 u huX y hyR)
          · have hyN : y ∈ G.neighborFinset u := by
              by_contra hyN
              have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hyP, hyN⟩
              exact hno y ((hbs_mem y).mpr hyB) hyC
            exact hna ((SimpleGraph.mem_neighborFinset G _ _).mp hyN)
      · have hbs_len : bs.length = B.card := Finset.length_sort _
        have hBleP : B.card ≤ p := hPp ▸ Finset.card_le_card Finset.sdiff_subset
        have hBm : B.card ≤ m := (Finset.card_le_univ B).trans (by simp)
        by_cases hB0 : B.card = 0
        · have hge1 : (1 : ℝ) ≤ 4 * (3 : ℝ) ^ ((p : ℝ) / 3) - 3 := by
            have : (1 : ℝ) ≤ (3 : ℝ) ^ ((p : ℝ) / 3) :=
              Real.one_le_rpow (by norm_num) (by positivity)
            linarith
          have ht : (tomitaLoop G R P bs P X hbs_in Finset.Subset.rfl).time = 0 := by
            have hlt0 : ((tomitaLoop G R P bs P X hbs_in Finset.Subset.rfl).time : ℝ) ≤ 0 := by
              have h := hloop_res.2.2
              rw [hbs_len, hB0] at h
              simpa using h
            exact_mod_cast le_antisymm (by exact_mod_cast hlt0) (Nat.zero_le _)
          have h1 : (((m + 1) ^ 2 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith
          have hnn : (0 : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          calc ((((m + 1) ^ 2 + (tomitaLoop G R P bs P X hbs_in Finset.Subset.rfl).time : ℕ)) : ℝ)
              = (((m + 1) ^ 2 : ℕ) : ℝ) := by rw [ht, add_zero]
            _ ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := h1
            _ ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 * (3 : ℝ) ^ ((p : ℝ) / 3) - 3) := by
                nlinarith
        · have hB1 : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
          have hrec_step := tomita_recurrence_step hB1 hBleP
          have hBmR : (B.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            have : B.card ≤ m + 1 := by omega
            exact_mod_cast this
          have hbase : (((m + 1) ^ 2 : ℕ) : ℝ) + (B.card : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
              3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast at hBmR ⊢
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
          have hloop_t := hloop_res.2.2
          rw [hbs_len] at hloop_t
          have hnn : (0 : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          calc ((((m + 1) ^ 2 + (tomitaLoop G R P bs P X hbs_in Finset.Subset.rfl).time : ℕ)) : ℝ)
              = (((m + 1) ^ 2 : ℕ) : ℝ) +
                  ((tomitaLoop G R P bs P X hbs_in Finset.Subset.rfl).time : ℝ) := by
                push_cast; ring
            _ ≤ (((m + 1) ^ 2 : ℕ) : ℝ) + (B.card : ℝ) * ((m + 1 : ℕ) : ℝ) +
                  (3 * ((m + 1 : ℕ) : ℝ) ^ 2) *
                    ((B.card : ℝ) * (4 * (3 : ℝ) ^ (((p - B.card : ℕ) : ℝ) / 3) - 3)) := by
                linarith
            _ ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ 2) *
                  (1 + (B.card : ℝ) * (4 * (3 : ℝ) ^ (((p - B.card : ℕ) : ℝ) / 3) - 3)) := by
                linarith
            _ ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 * (3 : ℝ) ^ ((p : ℝ) / 3) - 3) := by
                gcongr

/-- **Tomita–Tanaka–Takahashi exactness**: `tomitaEnum G` returns a duplicate-free list of
precisely all maximal cliques of `G`. -/
theorem tomitaEnum_correct {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    (tomitaEnum G).ret.Nodup ∧ (tomitaEnum G).ret.toFinset = G.maximalCliquesFinset := by
  have hinv0 : TomitaInv G ∅ Finset.univ ∅ := by
    refine ⟨by simp, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_right _, ?_, ?_, ?_⟩
    · intro _ _ r hr; exact absurd hr (Finset.notMem_empty r)
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · intro w _ _; exact Finset.mem_union_left _ (Finset.mem_univ w)
  have hspec := tomitaRec_spec G m ∅ Finset.univ ∅ (by simp) hinv0
  refine ⟨hspec.1, ?_⟩
  ext C
  rw [tomitaEnum, List.mem_toFinset, hspec.2.1]
  simp

/-- **Tomita–Tanaka–Takahashi worst-case time bound**: on any `m`-vertex graph,
`((tomitaEnum G).time : ℝ) ≤ 12 * (m + 1) ^ 2 * 3 ^ (m / 3)`. -/
theorem tomitaEnum_time_le {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ((tomitaEnum G).time : ℝ) ≤
      12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((m : ℝ) / 3) := by
  have hinv0 : TomitaInv G ∅ Finset.univ ∅ := by
    refine ⟨by simp, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_right _, ?_, ?_, ?_⟩
    · intro _ _ r hr; exact absurd hr (Finset.notMem_empty r)
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · intro w _ _; exact Finset.mem_union_left _ (Finset.mem_univ w)
  have hspec := tomitaRec_spec G m ∅ Finset.univ ∅ (by simp) hinv0
  have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  calc ((tomitaEnum G).time : ℝ)
      ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 * (3 : ℝ) ^ ((m : ℝ) / 3) - 3) := hspec.2.2
    _ ≤ 12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((m : ℝ) / 3) := by nlinarith

end Tomita

end Papers.arxiv_2303_02390
