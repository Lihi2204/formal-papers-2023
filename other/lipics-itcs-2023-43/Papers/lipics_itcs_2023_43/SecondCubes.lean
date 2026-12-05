module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Second Cubes Problem, Lemma 12, and Greedy Access Maintenance

This module formalizes the "Second Cubes Problem" from Section 4 of "Constant-Depth Sorting
Networks" (Dobrokhotova-Maikova, Kozachinskiy, and Podolskii; LIPIcs ITCS 2023):

* **Lemma 12 (`secondCubes_lemma_twelve`)**: Choosing a uniform random length-`l` contiguous
  substack in each left stack independently gives positive probability (via Hoeffding's
  inequality `Cslib.Probability.PMF.pi_sum_ge_mean_add` and a union bound) that every right-stack
  label appears in strictly fewer than `3 * l` substacks.
* **Greedy access maintenance (`secondCubes_greedy`)**: Given such a substack choice, a finite
  sequence of valid pops strips the prefixes above the substacks and then maintains access to at
  least 2 distinct top right-stack colors for at least `K - t + 1` consecutive states (where
  `K = (m / 2) * (l - 1)`), assuming `12 * l ≤ m`.
-/

public section

namespace Papers.lipics_itcs_2023_43

section SecondCubesModel

/-- State of the Second Cubes Problem: `m` left stacks of labels in `Fin a` and `a` right stacks
of colors in `γ`. The top of each stack is `List.head?`. -/
structure SecondCubesState (m a : ℕ) (γ : Type*) where
  /-- Left stacks labeled by right-stack indices `Fin a`. -/
  left : Fin m → List (Fin a)
  /-- Right stacks colored by `γ`. -/
  right : Fin a → List γ

/-- Pop the top cube of left stack `j`; if its label is `i`, also pop the top cube of right
stack `i`. -/
@[expose] def popSecondCubes {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ) (j : Fin m) :
    SecondCubesState m a γ :=
  match st.left j with
  | [] => st
  | i :: rest =>
    { left := fun j' => if j' = j then rest else st.left j'
      right := fun i' => if i' = i then (st.right i).tail else st.right i' }

theorem popSecondCubes_left_eq_of_cons {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ)
    {j : Fin m} {i : Fin a} {rest : List (Fin a)} (hlj : st.left j = i :: rest) :
    (popSecondCubes st j).left = fun j' => if j' = j then rest else st.left j' := by
  simp [popSecondCubes, hlj]

theorem popSecondCubes_right_eq_of_cons {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ)
    {j : Fin m} {i : Fin a} {rest : List (Fin a)} (hlj : st.left j = i :: rest) :
    (popSecondCubes st j).right = fun i' => if i' = i then (st.right i).tail else st.right i' := by
  simp [popSecondCubes, hlj]

/-- Pop a list of left-stack indices sequentially. -/
@[expose] def popListSecond {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ) :
    List (Fin m) → SecondCubesState m a γ
  | [] => st
  | j :: ops => popListSecond (popSecondCubes st j) ops

@[simp] theorem popListSecond_nil {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ) :
    popListSecond st [] = st := rfl

@[simp] theorem popListSecond_cons {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ)
    (j : Fin m) (ops : List (Fin m)) :
    popListSecond st (j :: ops) = popListSecond (popSecondCubes st j) ops := rfl

/-- A pop sequence `ops` is valid on `st` if every step pops a nonempty left stack `j` whose top
label `i` points to a nonempty right stack `i`. -/
@[expose] def ValidOpsSecond {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ) :
    List (Fin m) → Prop
  | [] => True
  | j :: ops =>
    (∃ i, (st.left j).head? = some i ∧ st.right i ≠ []) ∧
      ValidOpsSecond (popSecondCubes st j) ops

/-- The set of top right-stack colors currently accessible via some nonempty left stack. -/
@[expose] def accessibleColors {m a : ℕ} {γ : Type*} [DecidableEq γ]
    (st : SecondCubesState m a γ) : Finset γ :=
  Finset.univ.biUnion fun j : Fin m =>
    match (st.left j).head? with
    | none => ∅
    | some i =>
      match (st.right i).head? with
      | none => ∅
      | some c => {c}

theorem mem_accessibleColors {m a : ℕ} {γ : Type*} [DecidableEq γ]
    (st : SecondCubesState m a γ) (c : γ) :
    c ∈ accessibleColors st ↔
      ∃ (j : Fin m) (i : Fin a), (st.left j).head? = some i ∧ (st.right i).head? = some c := by
  simp only [accessibleColors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hlj : (st.left j).head? with
    | none => simp [hlj] at hj
    | some i =>
      cases hri : (st.right i).head? with
      | none => simp [hlj, hri] at hj
      | some c' =>
        simp only [hlj, hri, Finset.mem_singleton] at hj
        exact ⟨j, i, hlj, by rw [hri, hj]⟩
  · rintro ⟨j, i, hlj, hri⟩
    exact ⟨j, by simp [hlj, hri]⟩

end SecondCubesModel

section Lemma12

private lemma list_count_eq_card_filter_fin {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    (Finset.univ.filter fun u : Fin L.length => L[u.val] = x).card = L.count x := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.count_cons, beq_iff_eq]
    rw [Finset.card_filter] at ih
    rw [ih]
    exact Nat.add_comm _ _

private lemma card_substacks_containing_le {a l : ℕ} (_ : 1 ≤ l) (L : List (Fin a))
    (hlL : l ≤ L.length) (i : Fin a) :
    (Finset.univ.filter fun s : Fin (L.length - l + 1) => i ∈ (L.drop s.val).take l).card ≤
      l * L.count i := by
  let U := Finset.univ.filter fun u : Fin L.length => L[u.val] = i
  have hsub : Finset.univ.filter (fun s : Fin (L.length - l + 1) => i ∈ (L.drop s.val).take l) ⊆
      U.biUnion (fun u => Finset.univ.filter fun s : Fin (L.length - l + 1) =>
        s.val ≤ u.val ∧ u.val < s.val + l) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hs.2
    have hkl : k < l := by rw [List.length_take] at hk; omega
    have hk_drop : k < (L.drop s.val).length := by rw [List.length_take] at hk; omega
    have hsk_lt : s.val + k < L.length := by
      rw [List.length_drop] at hk_drop
      omega
    have hget : L[s.val + k]'hsk_lt = i := by
      rwa [List.getElem_take, List.getElem_drop] at hkeq
    refine Finset.mem_biUnion.mpr ⟨⟨s.val + k, hsk_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
  have hcard_u : ∀ u ∈ U,
      (Finset.univ.filter fun s : Fin (L.length - l + 1) =>
        s.val ≤ u.val ∧ u.val < s.val + l).card ≤ l := by
    intro u _
    have hcard_rng : (Finset.univ.filter fun s : Fin (L.length - l + 1) =>
        s.val ≤ u.val ∧ u.val < s.val + l).card ≤ (Finset.range l).card := by
      refine Finset.card_le_card_of_injOn (fun s => u.val - s.val) ?_ ?_
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp
        omega
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
        exact Fin.ext (by dsimp at heq; omega)
    exact hcard_rng.trans (Finset.card_range l).le
  calc
    (Finset.univ.filter fun s : Fin (L.length - l + 1) => i ∈ (L.drop s.val).take l).card
        ≤ (U.biUnion (fun u => Finset.univ.filter fun s : Fin (L.length - l + 1) =>
            s.val ≤ u.val ∧ u.val < s.val + l)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ U, (Finset.univ.filter fun s : Fin (L.length - l + 1) =>
            s.val ≤ u.val ∧ u.val < s.val + l).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, l := Finset.sum_le_sum hcard_u
    _ = U.card * l := by rw [Finset.sum_const, smul_eq_mul]
    _ = l * L.count i := by rw [list_count_eq_card_filter_fin, mul_comm]

/-- **Lemma 12**: Independently choosing a uniform random length-`l` contiguous substack from each
left stack gives positive probability that every label `i : Fin a` appears in fewer than `3 * l`
substacks, provided `a * exp (-2 * l ^ 2 / m) < 1`. -/
theorem secondCubes_lemma_twelve {m a l t : ℕ} (_hm0 : 0 < m) (_ha0 : 0 < a) (hl1 : 1 ≤ l)
    (hlt : 2 * l ≤ t) (left : Fin m → List (Fin a))
    (hlen : ∀ j : Fin m, t ≤ (left j).length)
    (hcount : ∀ i : Fin a, (∑ j : Fin m, (left j).count i) ≤ t)
    (hprob : (a : ℝ) * Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) < 1) :
    ∃ start : Fin m → ℕ, (∀ j : Fin m, start j + l ≤ (left j).length) ∧
      ∀ i : Fin a,
        (Finset.univ.filter fun j : Fin m =>
          i ∈ ((left j).drop (start j)).take l).card < 3 * l := by
  classical
  let N : Fin m → ℕ := fun j => (left j).length - l + 1
  have hN_pos : ∀ j : Fin m, 0 < N j := fun j => Nat.succ_pos _
  have p_sum_one : ∀ j : Fin m, (∑ _s : Fin (N j), ((N j : ℕ) : ENNReal)⁻¹) = 1 := by
    intro j
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hN_pos j).ne')
      (ENNReal.natCast_ne_top (N j))
  let p : ∀ j : Fin m, PMF (Fin (N j)) := fun j =>
    PMF.ofFintype (fun _ : Fin (N j) => ((N j : ℕ) : ENNReal)⁻¹) (p_sum_one j)
  let P := Cslib.Probability.PMF.pi p
  let bad : Fin a → Set (∀ j : Fin m, Fin (N j)) := fun i =>
    {outcome | 3 * l ≤ (Finset.univ.filter fun j : Fin m =>
      i ∈ ((left j).drop (outcome j).val).take l).card}
  have hbad_le : ∀ i : Fin a,
      (P.toOuterMeasure (bad i)).toReal ≤ Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
    intro i
    let score : ∀ j : Fin m, Fin (N j) → ℝ := fun j s =>
      if i ∈ ((left j).drop s.val).take l then 1 else 0
    have hscore : ∀ j s, s ∈ (p j).support → score j s ∈ Set.Icc (0 : ℝ) 1 := by
      intro j s _
      simp only [score]
      split_ifs <;> simp
    have hmean_le : (∑ j : Fin m, ∑ s : Fin (N j), (p j s).toReal * score j s) ≤ 2 * (l : ℝ) := by
      have hterm : ∀ j : Fin m,
          (∑ s : Fin (N j), (p j s).toReal * score j s) ≤
            2 * (l : ℝ) * ((left j).count i : ℝ) / (t : ℝ) := by
        intro j
        have hlen_j : t ≤ (left j).length := hlen j
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have hNj_ge : (t : ℝ) ≤ 2 * ((N j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : t ≤ 2 * ((left j).length - l + 1))
        have hNj_pos : (0 : ℝ) < ((N j : ℕ) : ℝ) := by
          exact_mod_cast hN_pos j
        have hp_val : ∀ s : Fin (N j), (p j s).toReal = ((N j : ℕ) : ℝ)⁻¹ := by
          intro s
          simp [p, ENNReal.toReal_inv]
        have hsum_score :
            (∑ s : Fin (N j), score j s) ≤ ((l * (left j).count i : ℕ) : ℝ) := by
          have h1 : (∑ s : Fin (N j), score j s) =
              ((Finset.univ.filter fun s : Fin (N j) =>
                i ∈ ((left j).drop s.val).take l).card : ℝ) := by
            simp only [score, Finset.sum_boole]
          rw [h1]
          exact_mod_cast card_substacks_containing_le hl1 (left j) (by omega) i
        calc
          ∑ s : Fin (N j), (p j s).toReal * score j s
              = ((N j : ℕ) : ℝ)⁻¹ * ∑ s : Fin (N j), score j s := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ => by rw [hp_val s]
          _ ≤ ((N j : ℕ) : ℝ)⁻¹ * ((l * (left j).count i : ℕ) : ℝ) := by gcongr
          _ = ((l : ℝ) * ((left j).count i : ℝ)) / ((N j : ℕ) : ℝ) := by
                push_cast; rw [inv_mul_eq_div]
          _ ≤ 2 * (l : ℝ) * ((left j).count i : ℝ) / (t : ℝ) := by
                rw [div_le_div_iff₀ hNj_pos ht_pos]
                nlinarith [show (0 : ℝ) ≤ (l : ℝ) * ((left j).count i : ℝ) by positivity]
      calc
        ∑ j : Fin m, ∑ s : Fin (N j), (p j s).toReal * score j s
            ≤ ∑ j : Fin m, 2 * (l : ℝ) * ((left j).count i : ℝ) / (t : ℝ) :=
              Finset.sum_le_sum fun j _ => hterm j
        _ = (2 * (l : ℝ) / (t : ℝ)) * ∑ j : Fin m, ((left j).count i : ℝ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (2 * (l : ℝ) / (t : ℝ)) * (t : ℝ) := by
              gcongr
              exact_mod_cast hcount i
        _ = 2 * (l : ℝ) := by
              have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
              field_simp
    have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add p score zero_le_one hscore
      (Nat.cast_nonneg l)
    have hsub_ev : bad i ⊆ {outcome |
        (∑ j : Fin m, ∑ s : Fin (N j), (p j s).toReal * score j s) + (l : ℝ) ≤
          ∑ j : Fin m, score j (outcome j)} := by
      intro outcome ho
      simp only [Set.mem_ofPred_eq, bad] at ho ⊢
      have hcard_real : (3 * (l : ℝ)) ≤
          ((Finset.univ.filter fun j : Fin m =>
            i ∈ ((left j).drop (outcome j).val).take l).card : ℝ) := by
        exact_mod_cast ho
      have hsum_eq : (∑ j : Fin m, score j (outcome j)) =
          ((Finset.univ.filter fun j : Fin m =>
            i ∈ ((left j).drop (outcome j).val).take l).card : ℝ) := by
        simp [score, Finset.sum_boole]
      linarith
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
      (MeasureTheory.measure_mono hsub_ev)
    refine hmono.trans (hhoeff.trans_eq ?_)
    rw [Fintype.card_fin]
    ring_nf
  have hunion : (P.toOuterMeasure (⋃ i : Fin a, bad i)).toReal < 1 := by
    have hmeas : P.toOuterMeasure (⋃ i : Fin a, bad i) ≤ ∑ i : Fin a, P.toOuterMeasure (bad i) :=
      (MeasureTheory.measure_iUnion_le _).trans_eq (tsum_fintype _)
    have hreal : (P.toOuterMeasure (⋃ i : Fin a, bad i)).toReal ≤
        ∑ i : Fin a, (P.toOuterMeasure (bad i)).toReal := by
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ =>
        Cslib.Probability.PMF.toOuterMeasure_ne_top P _) hmeas).trans_eq ?_
      rw [ENNReal.toReal_sum]
      intro i _
      exact Cslib.Probability.PMF.toOuterMeasure_ne_top P _
    calc
      (P.toOuterMeasure (⋃ i : Fin a, bad i)).toReal
          ≤ ∑ i : Fin a, (P.toOuterMeasure (bad i)).toReal := hreal
      _ ≤ ∑ _i : Fin a, Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) :=
            Finset.sum_le_sum fun i _ => hbad_le i
      _ = (a : ℝ) * Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ < 1 := hprob
  have hcompl_pos : 0 < (P.toOuterMeasure (⋃ i : Fin a, bad i)ᶜ).toReal := by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P (⋃ i : Fin a, bad i)]
  obtain ⟨outcome, hcomp, _⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff P _).mp hcompl_pos
  refine ⟨fun j => (outcome j).val, fun j => ?_, fun i => ?_⟩
  · have hlt_o := (outcome j).isLt
    have hlenj := hlen j
    dsimp [N] at hlt_o
    dsimp only
    omega
  · by_contra hge
    push Not at hge
    exact hcomp (Set.mem_iUnion.mpr ⟨i, hge⟩)

end Lemma12

section GreedyAlgorithm

private lemma list_count_tail_le {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    L.tail.count x ≤ L.count x := by
  cases L with
  | nil => simp
  | cons a rest =>
    simp only [List.tail_cons, List.count_cons]
    omega

private lemma popSecondCubes_preserves_balance {m a : ℕ} {γ : Type*}
    (st : SecondCubesState m a γ) (j : Fin m)
    (hbal : ∀ i : Fin a, (∑ j' : Fin m, (st.left j').count i) = (st.right i).length) :
    ∀ i : Fin a,
      (∑ j' : Fin m, ((popSecondCubes st j).left j').count i) =
        ((popSecondCubes st j).right i).length := by
  intro i
  cases hlj : st.left j with
  | nil =>
    simpa [popSecondCubes, hlj] using hbal i
  | cons i₀ rest =>
    have hsum_pos : 0 < (∑ j' : Fin m, (st.left j').count i₀) := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, ?_⟩
      simp [hlj]
    have hri₀_pos : 0 < (st.right i₀).length := by linarith [hbal i₀]
    have hleft_eq : (∑ j' : Fin m, ((popSecondCubes st j).left j').count i) =
        (∑ j' : Fin m, (st.left j').count i) - if i = i₀ then 1 else 0 := by
      have hsplit (f : Fin m → ℕ) : (∑ j' : Fin m, f j') =
          f j + ∑ j' ∈ Finset.univ.erase j, f j' :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
      rw [hsplit, hsplit (fun j' => (st.left j').count i)]
      have htail : (∑ j' ∈ Finset.univ.erase j, ((popSecondCubes st j).left j').count i) =
          ∑ j' ∈ Finset.univ.erase j, (st.left j').count i := by
        refine Finset.sum_congr rfl fun j' hj' => ?_
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        simp [popSecondCubes, hlj, hne]
      have hhead : ((popSecondCubes st j).left j).count i =
          (st.left j).count i - if i = i₀ then 1 else 0 := by
        simp [popSecondCubes, hlj, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      rw [htail, hhead]
      by_cases hii₀ : i = i₀
      · subst hii₀
        have hcnt : 1 ≤ (st.left j).count i := by simp [hlj]
        simp only [↓reduceIte]
        omega
      · simp [hii₀]
    rw [hleft_eq, hbal i]
    by_cases hii₀ : i = i₀
    · subst hii₀
      simp [popSecondCubes, hlj]
    · simp [popSecondCubes, hlj, hii₀]

private lemma popSecondCubes_valid_single {m a : ℕ} {γ : Type*}
    (st : SecondCubesState m a γ) (j : Fin m) (hne : st.left j ≠ [])
    (hbal : ∀ i : Fin a, (∑ j' : Fin m, (st.left j').count i) = (st.right i).length) :
    ∃ i, (st.left j).head? = some i ∧ st.right i ≠ [] := by
  cases hlj : st.left j with
  | nil => exact absurd hlj hne
  | cons i rest =>
    refine ⟨i, by simp, ?_⟩
    have hsum_pos : 0 < (∑ j' : Fin m, (st.left j').count i) :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, by simp [hlj]⟩
    have hlen : 0 < (st.right i).length := by linarith [hbal i]
    exact List.ne_nil_iff_length_pos.mpr hlen

private theorem validOpsSecond_append {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ)
    {ops₁ ops₂ : List (Fin m)} (h1 : ValidOpsSecond st ops₁)
    (h2 : ValidOpsSecond (popListSecond st ops₁) ops₂) :
    ValidOpsSecond st (ops₁ ++ ops₂) := by
  induction ops₁ generalizing st with
  | nil => simpa using h2
  | cons j rest ih =>
    simpa [ValidOpsSecond, popListSecond_cons] using ⟨h1.1, ih _ h1.2 h2⟩

private lemma popListSecond_append {m a : ℕ} {γ : Type*} (st : SecondCubesState m a γ)
    (ops₁ ops₂ : List (Fin m)) :
    popListSecond st (ops₁ ++ ops₂) = popListSecond (popListSecond st ops₁) ops₂ := by
  induction ops₁ generalizing st with
  | nil => rfl
  | cons j rest ih => simp [popListSecond_cons, ih]

private lemma popSecondCubes_accessible_of_le2 {m a : ℕ} {γ : Type*} [DecidableEq γ]
    (st : SecondCubesState m a γ) (j₀ : Fin m) (i₀ : Fin a)
    (hhead : (st.left j₀).head? = some i₀)
    (hpreserve : ∀ c ∈ accessibleColors st,
      ∃ j : Fin m, ∃ i : Fin a, i ≠ i₀ ∧ (st.left j).head? = some i ∧ (st.right i).head? = some c) :
    accessibleColors st ⊆ accessibleColors (popSecondCubes st j₀) := by
  intro c hc
  obtain ⟨j, i, hii₀, hlj, hri⟩ := hpreserve c hc
  have hjne : j ≠ j₀ := by
    rintro rfl
    rw [hhead] at hlj
    exact hii₀ (Option.some.inj hlj).symm
  cases hl₀ : st.left j₀ with
  | nil => simp [hl₀] at hhead
  | cons i' rest =>
    rw [hl₀, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [mem_accessibleColors]
    exact ⟨j, i, by simpa [popSecondCubes, hl₀, hjne] using hlj,
      by simpa [popSecondCubes, hl₀, hii₀] using hri⟩

private lemma popSecondCubes_accessible_drop_le_one {m a : ℕ} {γ : Type*} [DecidableEq γ]
    (st : SecondCubesState m a γ) (j₀ : Fin m) (i₀ : Fin a) (c₀ : γ)
    (hhead : (st.left j₀).head? = some i₀) (hrhead : (st.right i₀).head? = some c₀) :
    accessibleColors st ⊆ insert c₀ (accessibleColors (popSecondCubes st j₀)) := by
  intro c hc
  rw [Finset.mem_insert]
  by_cases hcc₀ : c = c₀
  · exact Or.inl hcc₀
  · right
    rw [mem_accessibleColors] at hc ⊢
    obtain ⟨j, i, hlj, hri⟩ := hc
    have hii₀ : i ≠ i₀ := by
      rintro rfl
      rw [hrhead] at hri
      exact hcc₀ (Option.some.inj hri).symm
    have hjne : j ≠ j₀ := by
      rintro rfl
      rw [hhead] at hlj
      exact hii₀ (Option.some.inj hlj).symm
    cases hl₀ : st.left j₀ with
    | nil => simp [hl₀] at hhead
    | cons i' rest =>
      rw [hl₀, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨j, i, by simpa [popSecondCubes, hl₀, hjne] using hlj,
        by simpa [popSecondCubes, hl₀, hii₀] using hri⟩

private lemma strip_prefix_single {m a : ℕ} {γ : Type*}
    (st₀ : SecondCubesState m a γ) (j : Fin m) (k : ℕ) (hk : k ≤ (st₀.left j).length)
    (hbal : ∀ i : Fin a, (∑ j' : Fin m, (st₀.left j').count i) = (st₀.right i).length) :
    ∃ ops : List (Fin m), ValidOpsSecond st₀ ops ∧ ops.length = k ∧
      (popListSecond st₀ ops).left j = (st₀.left j).drop k ∧
      (∀ j' : Fin m, j' ≠ j → (popListSecond st₀ ops).left j' = st₀.left j') ∧
      (∀ i : Fin a, (∑ j' : Fin m, ((popListSecond st₀ ops).left j').count i) =
        ((popListSecond st₀ ops).right i).length) := by
  induction k generalizing st₀ with
  | zero =>
    exact ⟨[], trivial, rfl, by simp, fun _ _ => rfl, hbal⟩
  | succ k ih =>
    have hne : st₀.left j ≠ [] := List.ne_nil_iff_length_pos.mpr (by omega)
    have hval1 := popSecondCubes_valid_single st₀ j hne hbal
    let st₁ := popSecondCubes st₀ j
    have hbal₁ := popSecondCubes_preserves_balance st₀ j hbal
    cases hlj : st₀.left j with
    | nil => exact absurd hlj hne
    | cons i₀ rest =>
      have hst₁_j : st₁.left j = rest := by simp [st₁, popSecondCubes, hlj]
      have hst₁_other : ∀ j' : Fin m, j' ≠ j → st₁.left j' = st₀.left j' := fun j' hj' => by
        simp [st₁, popSecondCubes, hlj, hj']
      have hk_rest : k ≤ (st₁.left j).length := by
        rw [hst₁_j]
        have : (i₀ :: rest).length = rest.length + 1 := rfl
        rw [hlj] at hk
        omega
      obtain ⟨ops, hval_rest, hlen_rest, hdrop_j, hother, hbal_fin⟩ := ih st₁ hk_rest hbal₁
      refine ⟨j :: ops, ⟨hval1, hval_rest⟩, by simp [hlen_rest], ?_, ?_, hbal_fin⟩
      · simp only [popListSecond_cons]
        have hdc : (i₀ :: rest).drop (k + 1) = rest.drop k := List.drop_succ_cons
        rw [hdrop_j, hst₁_j, hdc]
      · intro j' hj'
        simp only [popListSecond_cons]
        rw [hother j' hj', hst₁_other j' hj']

private lemma strip_prefixes_all {m a : ℕ} {γ : Type*}
    (st₀ : SecondCubesState m a γ) (start : Fin m → ℕ)
    (hstart : ∀ j : Fin m, start j ≤ (st₀.left j).length)
    (hbal : ∀ i : Fin a, (∑ j' : Fin m, (st₀.left j').count i) = (st₀.right i).length) :
    ∃ ops : List (Fin m), ValidOpsSecond st₀ ops ∧
      (∀ j : Fin m, (popListSecond st₀ ops).left j = (st₀.left j).drop (start j)) ∧
      (∀ i : Fin a, (∑ j' : Fin m, ((popListSecond st₀ ops).left j').count i) =
        ((popListSecond st₀ ops).right i).length) := by
  have aux : ∀ r ≤ m, ∃ ops : List (Fin m), ValidOpsSecond st₀ ops ∧
      (∀ j : Fin m, j.val < r → (popListSecond st₀ ops).left j = (st₀.left j).drop (start j)) ∧
      (∀ j : Fin m, r ≤ j.val → (popListSecond st₀ ops).left j = st₀.left j) ∧
      (∀ i : Fin a, (∑ j' : Fin m, ((popListSecond st₀ ops).left j').count i) =
        ((popListSecond st₀ ops).right i).length) := by
    intro r hr
    induction r with
    | zero => exact ⟨[], trivial, fun _ hj => by omega, fun _ _ => rfl, hbal⟩
    | succ r ih =>
      obtain ⟨ops₁, hval₁, hlt₁, hge₁, hbal₁⟩ := ih (by omega)
      let j₀ : Fin m := ⟨r, hr⟩
      let st₁ := popListSecond st₀ ops₁
      have hst₁_j₀ : st₁.left j₀ = st₀.left j₀ := hge₁ j₀ (by simp [j₀])
      have hk : start j₀ ≤ (st₁.left j₀).length := by rw [hst₁_j₀]; exact hstart j₀
      obtain ⟨ops₂, hval₂, _, hdrop₂, hother₂, hbal₂⟩ :=
        strip_prefix_single st₁ j₀ (start j₀) hk hbal₁
      refine ⟨ops₁ ++ ops₂, validOpsSecond_append st₀ hval₁ hval₂, ?_, ?_, ?_⟩
      · intro j hj
        rw [popListSecond_append]
        by_cases hjr : j = j₀
        · subst hjr
          simpa [j₀, st₁, hst₁_j₀] using hdrop₂
        · have hjv : j.val < r := by
            have : j.val ≠ j₀.val := fun h => hjr (Fin.ext h)
            dsimp [j₀] at this
            omega
          rw [hother₂ j hjr]
          exact hlt₁ j hjv
      · intro j hj
        rw [popListSecond_append]
        have hjne : j ≠ j₀ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [j₀] at hv
          omega
        rw [hother₂ j hjne]
        exact hge₁ j (by omega)
      · simpa [popListSecond_append] using hbal₂
  obtain ⟨ops, hval, hlt, _, hbal_fin⟩ := aux m le_rfl
  exact ⟨ops, hval, fun j => hlt j j.isLt, hbal_fin⟩

/-- **Greedy Algorithm for the Second Cubes Problem**: Given a substack choice `start` of length
`l ≥ 2` per left stack such that every label `i : Fin a` appears in fewer than `3 * l` substacks
(with `12 * l ≤ m`), there exist a prefix operation list `ops₁` reaching the substacks and a greedy
continuation `ops₂` of length `K = (m / 2) * (l - 1)` such that from step `t` (at latest) through
`K`, at least `2` distinct right-stack top colors are accessible at every consecutive state. -/
theorem secondCubes_greedy {m a l t : ℕ} {γ : Type*} [DecidableEq γ]
    (hm0 : 0 < m) (hl2 : 2 ≤ l) (hlm : 12 * l ≤ m)
    (st₀ : SecondCubesState m a γ)
    (hbal : ∀ i : Fin a, (∑ j : Fin m, (st₀.left j).count i) = (st₀.right i).length)
    (hcolor_le : ∀ c : γ, (∑ i : Fin a, (st₀.right i).count c) ≤ t)
    (start : Fin m → ℕ)
    (hstart : ∀ j : Fin m, start j + l ≤ (st₀.left j).length)
    (hsub : ∀ i : Fin a,
      (Finset.univ.filter fun j : Fin m => i ∈ ((st₀.left j).drop (start j)).take l).card < 3 * l) :
    ∃ ops₁ ops₂ : List (Fin m),
      ValidOpsSecond st₀ (ops₁ ++ ops₂) ∧
      ops₂.length = (m / 2) * (l - 1) ∧
      ∀ k : ℕ, t ≤ k → k ≤ ops₂.length →
        2 ≤ (accessibleColors (popListSecond st₀ (ops₁ ++ ops₂.take k))).card := by
  classical
  obtain ⟨ops₁, hval₁, hleft₁, hbal₁⟩ :=
    strip_prefixes_all st₀ start (fun j => le_trans (Nat.le_add_right _ l) (hstart j)) hbal
  let st₁ := popListSecond st₀ ops₁
  have ha0 : 0 < a := by
    let j0 : Fin m := ⟨0, hm0⟩
    have hlen : 0 < ((st₀.left j0).drop (start j0)).length := by
      rw [List.length_drop]
      have := hstart j0
      omega
    cases h : (st₀.left j0).drop (start j0) with
    | nil => simp [h] at hlen
    | cons i _ => exact i.pos
  have hdrop_len : ∀ j : Fin m, l ≤ (st₁.left j).length := by
    intro j
    rw [hleft₁ j, List.length_drop]
    have := hstart j
    omega
  have hsub₁ : ∀ i : Fin a,
      (Finset.univ.filter fun j : Fin m => i ∈ (st₁.left j).take l).card < 3 * l := by
    intro i
    simpa [st₁, hleft₁] using hsub i
  let K := (m / 2) * (l - 1)
  have hbuild : ∀ s ≤ K, ∃ (ops : List (Fin m)) (taken : Fin m → ℕ),
      ValidOpsSecond st₁ ops ∧
      ops.length = s ∧
      (∀ j : Fin m, taken j ≤ l - 1) ∧
      (∀ j : Fin m, (popListSecond st₁ ops).left j = (st₁.left j).drop (taken j)) ∧
      (∑ j : Fin m, taken j) = s ∧
      (∀ i : Fin a, (∑ j : Fin m, ((popListSecond st₁ ops).left j).count i) =
        ((popListSecond st₁ ops).right i).length) ∧
      (∀ k < s,
        let stk := popListSecond st₁ (ops.take k)
        let stk1 := popListSecond st₁ (ops.take (k + 1))
        2 ≤ (accessibleColors stk).card → 2 ≤ (accessibleColors stk1).card) ∧
      (∀ k < s,
        let stk := popListSecond st₁ (ops.take k)
        let stk1 := popListSecond st₁ (ops.take (k + 1))
        (accessibleColors stk).card ≤ 1 →
          accessibleColors stk ⊆ accessibleColors stk1 ∧
          ∀ c : γ, (accessibleColors stk = {c} →
            (∑ i : Fin a, (stk1.right i).count c) + 1 ≤
              ∑ i : Fin a, (stk.right i).count c)) := by
    intro s hsK
    induction s with
    | zero =>
      refine ⟨[], fun _ => 0, trivial, rfl, fun _ => Nat.zero_le _, fun _ => rfl, by simp,
        hbal₁, fun _ hk => by omega, fun _ hk => by omega⟩
    | succ s ih =>
      obtain ⟨ops, taken, hval, hlen, htk_le, hdrop, hsum_tk, hbal_s, hge2, hle1⟩ :=
        ih (Nat.le_of_succ_le hsK)
      let sts := popListSecond st₁ ops
      have hs_lt : s < K := hsK
      let exh := Finset.univ.filter fun j : Fin m => taken j = l - 1
      have hexh_card : exh.card < m / 2 := by
        by_contra hge
        push Not at hge
        have h1 : (m / 2) * (l - 1) ≤ exh.card * (l - 1) := Nat.mul_le_mul_right _ hge
        have h2 : exh.card * (l - 1) = ∑ j ∈ exh, taken j := by
          rw [← smul_eq_mul (a := exh.card), ← Finset.sum_const (s := exh)]
          exact Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.symm
        have h3 : ∑ j ∈ exh, taken j ≤ ∑ j : Fin m, taken j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
        omega
      let nonExh := Finset.univ.filter fun j : Fin m => taken j < l - 1
      have hnonExh_split : exh.card + nonExh.card = m := by
        have hdisj : nonExh = Finset.univ.filter fun j : Fin m => ¬ taken j = l - 1 := by
          ext j
          simp only [nonExh, Finset.mem_filter, Finset.mem_univ, true_and]
          have := htk_le j
          omega
        rw [hdisj]
        simpa [exh] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (p := fun j => taken j = l - 1)
      have hnonExh_pos : 0 < nonExh.card := by omega
      have hnonExh_head : ∀ j ∈ nonExh,
          ∃ i : Fin a, (sts.left j).head? = some i ∧ i ∈ (st₁.left j).take l ∧
            sts.right i ≠ [] := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hlt_len : taken j < (st₁.left j).length :=
          lt_of_lt_of_le (by omega) (hdrop_len j)
        have hlt_l : taken j < l := by omega
        have hdrop_ne : (st₁.left j).drop (taken j) ≠ [] :=
          List.ne_nil_iff_length_pos.mpr (by rw [List.length_drop]; omega)
        obtain ⟨i, hi_hd, hi_ri⟩ :=
          popSecondCubes_valid_single sts j (by simpa [sts, hdrop j] using hdrop_ne) hbal_s
        refine ⟨i, hi_hd, ?_, hi_ri⟩
        have hhd_eq : (sts.left j).head? = some ((st₁.left j)[taken j]'hlt_len) := by
          rw [show sts.left j = (st₁.left j).drop (taken j) from hdrop j]
          cases h : (st₁.left j).drop (taken j) with
          | nil => exact absurd h hdrop_ne
          | cons hd tl =>
            have hget0 : ((st₁.left j).drop (taken j))[0]'(by rw [h]; simp) = hd := by simp [h]
            have hget_drop : (st₁.left j)[taken j]'hlt_len =
                ((st₁.left j).drop (taken j))[0]'(by rw [h]; simp) := by
              simp [List.getElem_drop]
            rw [hget_drop, hget0]
            simp
        rw [hhd_eq, Option.some.injEq] at hi_hd
        rw [← hi_hd]
        have hmem_take : ((st₁.left j).take l)[taken j]'(by rw [List.length_take]; omega) =
            (st₁.left j)[taken j]'hlt_len := List.getElem_take
        rw [← hmem_take]
        exact List.getElem_mem _
      have hex_choice : ∃ j₀ ∈ nonExh, ∃ i₀ : Fin a,
          (sts.left j₀).head? = some i₀ ∧ sts.right i₀ ≠ [] ∧
          ((accessibleColors sts).card ≤ 2 →
            ∀ c ∈ accessibleColors sts,
              ∃ j : Fin m, ∃ i : Fin a, i ≠ i₀ ∧
                (sts.left j).head? = some i ∧ (sts.right i).head? = some c) := by
        by_cases hS3 : 3 ≤ (accessibleColors sts).card
        · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hnonExh_pos
          obtain ⟨i₀, hi₀_hd, _, hi₀_ri⟩ := hnonExh_head j₀ hj₀
          exact ⟨j₀, hj₀, i₀, hi₀_hd, hi₀_ri, fun hle => by omega⟩
        · have hS2 : (accessibleColors sts).card ≤ 2 := by omega
          let witness (c : γ) (hc : c ∈ accessibleColors sts) : Fin m × Fin a :=
            let h := (mem_accessibleColors sts c).mp hc
            (h.choose, h.choose_spec.choose)
          have hwitness_spec (c : γ) (hc : c ∈ accessibleColors sts) :
              (sts.left (witness c hc).1).head? = some (witness c hc).2 ∧
                (sts.right (witness c hc).2).head? = some c :=
            ((mem_accessibleColors sts c).mp hc).choose_spec.choose_spec
          let forbidden : Finset (Fin a) :=
            (accessibleColors sts).attach.image fun c => (witness c.1 c.2).2
          have hforb_card : forbidden.card ≤ 2 :=
            (Finset.card_image_le.trans (by simp)).trans hS2
          let badJ : Finset (Fin m) :=
            forbidden.biUnion fun i =>
              Finset.univ.filter fun j : Fin m => i ∈ (st₁.left j).take l
          have hbadJ_lt : badJ.card < nonExh.card := by
            have h1 : badJ.card ≤ ∑ i ∈ forbidden,
                (Finset.univ.filter fun j : Fin m => i ∈ (st₁.left j).take l).card :=
              Finset.card_biUnion_le
            have h2 : ∑ i ∈ forbidden,
                (Finset.univ.filter fun j : Fin m => i ∈ (st₁.left j).take l).card ≤
                forbidden.card * (3 * l) := by
              calc
                ∑ i ∈ forbidden,
                    (Finset.univ.filter fun j : Fin m => i ∈ (st₁.left j).take l).card
                    ≤ ∑ _i ∈ forbidden, (3 * l) :=
                      Finset.sum_le_sum fun i _ => (hsub₁ i).le
                _ = forbidden.card * (3 * l) := by rw [Finset.sum_const, smul_eq_mul]
            have h3 : badJ.card ≤ 6 * l := h1.trans (h2.trans (by nlinarith))
            have hnon_ge : m / 2 < nonExh.card := by omega
            omega
          have hdiff_ne : (nonExh \ badJ).Nonempty :=
            Finset.card_pos.mp (by
              have := Finset.card_sdiff_add_card_inter nonExh badJ
              have := Finset.card_le_card (Finset.inter_subset_right : nonExh ∩ badJ ⊆ badJ)
              omega)
          obtain ⟨j₀, hj₀_diff⟩ := hdiff_ne
          rw [Finset.mem_sdiff] at hj₀_diff
          obtain ⟨i₀, hi₀_hd, hi₀_take, hi₀_ri⟩ := hnonExh_head j₀ hj₀_diff.1
          refine ⟨j₀, hj₀_diff.1, i₀, hi₀_hd, hi₀_ri, fun _ c hc => ?_⟩
          refine ⟨(witness c hc).1, (witness c hc).2, ?_, (hwitness_spec c hc).1,
            (hwitness_spec c hc).2⟩
          intro heq
          apply hj₀_diff.2
          refine Finset.mem_biUnion.mpr ⟨(witness c hc).2, ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩
          · rw [heq]
            exact hi₀_take
      obtain ⟨j₀, hj₀, i₀, hi₀_hd, hi₀_ri, hpres'⟩ := hex_choice
      let ops' := ops ++ [j₀]
      let taken' : Fin m → ℕ := fun j => if j = j₀ then taken j₀ + 1 else taken j
      have hval' : ValidOpsSecond st₁ ops' :=
        validOpsSecond_append st₁ hval ⟨⟨i₀, hi₀_hd, hi₀_ri⟩, trivial⟩
      have hlen' : ops'.length = s + 1 := by simp [ops', hlen]
      have htk_le' : ∀ j : Fin m, taken' j ≤ l - 1 := by
        intro j
        dsimp [taken']
        split_ifs with hj
        · exact (Finset.mem_filter.mp hj₀).2
        · exact htk_le j
      have hdrop' : ∀ j : Fin m, (popListSecond st₁ ops').left j =
        (st₁.left j).drop (taken' j) := by
        intro j
        rw [popListSecond_append, popListSecond_cons, popListSecond_nil]
        change (popSecondCubes sts j₀).left j = (st₁.left j).drop (taken' j)
        cases hlj₀ : sts.left j₀ with
        | nil => simp [hlj₀] at hi₀_hd
        | cons i' rest =>
          by_cases hj : j = j₀
          · subst hj
            simp only [popSecondCubes, hlj₀, ↓reduceIte, taken']
            have hdrop_eq : (st₁.left j).drop (taken j) = i' :: rest := by
              rw [← hdrop j, hlj₀]
            have hstep_drop : (st₁.left j).drop (taken j + 1) = rest := by
              have h1 : ((st₁.left j).drop (taken j)).drop 1 =
                  (st₁.left j).drop (taken j + 1) := List.drop_drop
              rw [hdrop_eq, List.drop_one] at h1
              exact h1.symm
            exact hstep_drop.symm
          · simp only [popSecondCubes, hlj₀, hj, ↓reduceIte, taken']
            exact hdrop j
      have hsum_tk' : (∑ j : Fin m, taken' j) = s + 1 := by
        have hsplit (f : Fin m → ℕ) : (∑ j : Fin m, f j) =
            f j₀ + ∑ j ∈ Finset.univ.erase j₀, f j :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)).symm
        rw [hsplit taken', hsplit taken] at *
        have htail : (∑ j ∈ Finset.univ.erase j₀, taken' j) =
            ∑ j ∈ Finset.univ.erase j₀, taken j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [taken', hjne]
        rw [htail]
        simp only [taken', ↓reduceIte]
        omega
      have hbal' : ∀ i : Fin a, (∑ j : Fin m, ((popListSecond st₁ ops').left j).count i) =
          ((popListSecond st₁ ops').right i).length := by
        simpa [ops', popListSecond_append] using popSecondCubes_preserves_balance sts j₀ hbal_s
      have htake_eq : ∀ k ≤ s, ops'.take k = ops.take k := fun k hk => by
        simp [ops', List.take_append_of_le_length (by omega : k ≤ ops.length)]
      have htake_s1 : ops'.take (s + 1) = ops' := by
        rw [List.take_of_length_le hlen'.le]
      have hge2' : ∀ k < s + 1,
          let stk := popListSecond st₁ (ops'.take k)
          let stk1 := popListSecond st₁ (ops'.take (k + 1))
          2 ≤ (accessibleColors stk).card → 2 ≤ (accessibleColors stk1).card := by
        intro k hk
        by_cases hks : k < s
        · simpa [htake_eq k hks.le, htake_eq (k + 1) hks] using hge2 k hks
        · have hkeq : k = s := by omega
          subst hkeq
          have hk1 : ops'.take k = ops := by
            rw [htake_eq k le_rfl, List.take_of_length_le hlen.le]
          dsimp only
          rw [hk1, htake_s1, popListSecond_append, popListSecond_cons, popListSecond_nil]
          change 2 ≤ (accessibleColors sts).card →
            2 ≤ (accessibleColors (popSecondCubes sts j₀)).card
          intro hSge2
          by_cases hS3 : 3 ≤ (accessibleColors sts).card
          · cases hr : sts.right i₀ with
            | nil => exact absurd hr hi₀_ri
            | cons c₀ tl =>
              have hr_hd : (sts.right i₀).head? = some c₀ := by simp [hr]
              have hdrop_c := popSecondCubes_accessible_drop_le_one sts j₀ i₀ c₀ hi₀_hd hr_hd
              have hcard := Finset.card_le_card hdrop_c
              have hins := Finset.card_insert_le c₀ (accessibleColors (popSecondCubes sts j₀))
              omega
          · have hsub_acc := popSecondCubes_accessible_of_le2 sts j₀ i₀ hi₀_hd
              (hpres' (by omega))
            exact hSge2.trans (Finset.card_le_card hsub_acc)
      have hle1' : ∀ k < s + 1,
          let stk := popListSecond st₁ (ops'.take k)
          let stk1 := popListSecond st₁ (ops'.take (k + 1))
          (accessibleColors stk).card ≤ 1 →
            accessibleColors stk ⊆ accessibleColors stk1 ∧
            ∀ c : γ, (accessibleColors stk = {c} →
              (∑ i : Fin a, (stk1.right i).count c) + 1 ≤
                ∑ i : Fin a, (stk.right i).count c) := by
        intro k hk
        by_cases hks : k < s
        · simpa [htake_eq k hks.le, htake_eq (k + 1) hks] using hle1 k hks
        · have hkeq : k = s := by omega
          subst hkeq
          have hk1 : ops'.take k = ops := by
            rw [htake_eq k le_rfl, List.take_of_length_le hlen.le]
          dsimp only
          rw [hk1, htake_s1, popListSecond_append, popListSecond_cons, popListSecond_nil]
          change (accessibleColors sts).card ≤ 1 →
            accessibleColors sts ⊆ accessibleColors (popSecondCubes sts j₀) ∧
            ∀ c : γ, (accessibleColors sts = {c} →
              (∑ i : Fin a, ((popSecondCubes sts j₀).right i).count c) + 1 ≤
                ∑ i : Fin a, (sts.right i).count c)
          intro hS1
          refine ⟨popSecondCubes_accessible_of_le2 sts j₀ i₀ hi₀_hd (hpres' (by omega)), ?_⟩
          intro c hc_eq
          cases hri' : sts.right i₀ with
          | nil => exact absurd hri' hi₀_ri
          | cons c₀ rrest =>
            have hrc₀ : (sts.right i₀).head? = some c₀ := by simp [hri']
            have hc₀_in : c₀ ∈ accessibleColors sts :=
              (mem_accessibleColors sts c₀).mpr ⟨j₀, i₀, hi₀_hd, hrc₀⟩
            rw [hc_eq, Finset.mem_singleton] at hc₀_in
            subst hc₀_in
            cases hlj₀ : sts.left j₀ with
            | nil => simp [hlj₀] at hi₀_hd
            | cons i' rest =>
              rw [hlj₀, List.head?_cons, Option.some.injEq] at hi₀_hd
              subst hi₀_hd
              have hsplit (f : Fin a → ℕ) : (∑ i : Fin a, f i) =
                  f i' + ∑ i ∈ Finset.univ.erase i', f i :=
                (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i')).symm
              rw [hsplit (fun i => ((popSecondCubes sts j₀).right i).count c₀),
                hsplit (fun i => (sts.right i).count c₀)]
              have htail_sum :
                  (∑ i ∈ Finset.univ.erase i', ((popSecondCubes sts j₀).right i).count c₀) =
                    ∑ i ∈ Finset.univ.erase i', (sts.right i).count c₀ := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ i' := (Finset.mem_erase.mp hi).1
                simp [popSecondCubes, hlj₀, hne]
              have hhead_cnt : ((popSecondCubes sts j₀).right i').count c₀ + 1 =
                  (sts.right i').count c₀ := by
                simp [popSecondCubes, hlj₀, hri']
              omega
      exact ⟨ops', taken', hval', hlen', htk_le', hdrop', hsum_tk', hbal', hge2', hle1'⟩
  obtain ⟨ops₂, _, hval₂, hlen₂, _, _, _, _, hge2, hle1⟩ := hbuild K le_rfl
  refine ⟨ops₁, ops₂, validOpsSecond_append st₀ hval₁ hval₂, hlen₂, fun k htk hk => ?_⟩
  have hbal_take : ∀ m' : ℕ, ∀ i : Fin a,
      (∑ j : Fin m, ((popListSecond st₁ (ops₂.take m')).left j).count i) =
        ((popListSecond st₁ (ops₂.take m')).right i).length := by
    intro m'
    have aux_bal : ∀ (ops : List (Fin m)) (st : SecondCubesState m a γ),
        (∀ i : Fin a, (∑ j : Fin m, (st.left j).count i) = (st.right i).length) →
        ∀ i : Fin a,
          (∑ j : Fin m, ((popListSecond st ops).left j).count i) =
            ((popListSecond st ops).right i).length := by
      intro ops
      induction ops with
      | nil => intro st hb; exact hb
      | cons j rest ih_pop =>
        intro st hb
        rw [popListSecond_cons]
        exact ih_pop _ (popSecondCubes_preserves_balance st j hb)
    exact aux_bal (ops₂.take m') st₁ hbal₁
  have hlen_drop : ∀ (ops : List (Fin m)) (st : SecondCubesState m a γ),
      (∑ j : Fin m, (st.left j).length) ≤
        (∑ j : Fin m, ((popListSecond st ops).left j).length) + ops.length := by
    intro ops
    induction ops with
    | nil => intro st; simp
    | cons j rest ih_pop =>
      intro st
      rw [popListSecond_cons, List.length_cons]
      have hstep : (∑ j' : Fin m, (st.left j').length) ≤
          (∑ j' : Fin m, ((popSecondCubes st j).left j').length) + 1 := by
        cases hlj : st.left j with
        | nil => simp [popSecondCubes, hlj]
        | cons _ rest' =>
          have hsplit (f : Fin m → ℕ) : (∑ j' : Fin m, f j') =
              f j + ∑ j' ∈ Finset.univ.erase j, f j' :=
            (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
          rw [hsplit (fun j' => (st.left j').length),
            hsplit (fun j' => ((popSecondCubes st j).left j').length)]
          have htail : (∑ j' ∈ Finset.univ.erase j, ((popSecondCubes st j).left j').length) =
              ∑ j' ∈ Finset.univ.erase j, (st.left j').length :=
            Finset.sum_congr rfl fun j' hj' => by
              simp [popSecondCubes, hlj, (Finset.mem_erase.mp hj').1]
          have hhead : ((popSecondCubes st j).left j).length + 1 = (st.left j).length := by
            simp [popSecondCubes, hlj]
          omega
      have ih' := ih_pop (popSecondCubes st j)
      omega
  have hS_nonempty : ∀ k' ≤ ops₂.length,
      1 ≤ (accessibleColors (popListSecond st₁ (ops₂.take k'))).card := by
    intro k' hk'
    set stk := popListSecond st₁ (ops₂.take k')
    have hsum_ge : m * l ≤ ∑ j : Fin m, (st₁.left j).length := by
      calc
        m * l = ∑ _j : Fin m, l := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ ≤ ∑ j : Fin m, (st₁.left j).length := Finset.sum_le_sum fun j _ => hdrop_len j
    have hdrop_k := hlen_drop (ops₂.take k') st₁
    have htake_len : (ops₂.take k').length ≤ K := by
      rw [List.length_take_of_le hk']
      omega
    have hpos_sum : 0 < ∑ j : Fin m, (stk.left j).length := by
      have hkl : K < m * l := by
        dsimp [K]
        have hdiv : m / 2 ≤ m := Nat.div_le_self m 2
        have hm1 : 1 ≤ m := hm0
        have hl_sub : l - 1 + 1 = l := by omega
        nlinarith
      dsimp only [stk]
      omega
    have hex_j : ∃ j : Fin m, stk.left j ≠ [] := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ j : Fin m, (stk.left j).length = 0 := fun j =>
        List.length_eq_zero_iff.mpr (hnone j)
      have hsum0 : ∑ j : Fin m, (stk.left j).length = 0 := Finset.sum_eq_zero fun j _ => h0 j
      omega
    obtain ⟨j, hj⟩ := hex_j
    obtain ⟨i, hi_hd, hi_ri⟩ := popSecondCubes_valid_single stk j hj (hbal_take k')
    cases hr : stk.right i with
    | nil => exact absurd hr hi_ri
    | cons c tl =>
      have hc : (stk.right i).head? = some c := by simp [hr]
      exact Finset.card_pos.mpr ⟨c, (mem_accessibleColors stk c).mpr ⟨j, i, hi_hd, hc⟩⟩
  have hright_count_le : ∀ (ops : List (Fin m)) (st : SecondCubesState m a γ) (c : γ),
      (∑ i : Fin a, ((popListSecond st ops).right i).count c) ≤
        ∑ i : Fin a, (st.right i).count c := by
    intro ops
    induction ops with
    | nil => intro _ _; exact le_rfl
    | cons j rest ih_pop =>
      intro st c
      rw [popListSecond_cons]
      refine (ih_pop _ c).trans ?_
      cases hlj : st.left j with
      | nil => simp [popSecondCubes, hlj]
      | cons i₀ rest' =>
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [popSecondCubes]
        rw [hlj]
        dsimp only
        split_ifs with hii₀
        · subst hii₀
          exact list_count_tail_le (st.right i) c
        · exact le_rfl
  rw [popListSecond_append]
  by_contra hlt2
  have hle1_all : ∀ s ≤ k,
      (accessibleColors (popListSecond st₁ (ops₂.take s))).card ≤ 1 := by
    intro s hs
    by_contra hgt1
    have h2 : 2 ≤ (accessibleColors (popListSecond st₁ (ops₂.take s))).card := by omega
    have hind : ∀ r : ℕ, s + r ≤ k →
        2 ≤ (accessibleColors (popListSecond st₁ (ops₂.take (s + r)))).card := by
      intro r
      induction r with
      | zero => intro _; simpa using h2
      | succ r ihr =>
        intro hsr
        have hlt_len : s + r < K := by omega
        exact hge2 (s + r) hlt_len (ihr (by omega))
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hs
    have hcontra := hind r hr.symm.le
    rw [← hr] at hcontra
    dsimp only [st₁] at hcontra
    exact hlt2 hcontra
  have h1_st1 : (accessibleColors st₁).card = 1 := by
    have hle := hle1_all 0 (Nat.zero_le k)
    have hge := hS_nonempty 0 (Nat.zero_le _)
    simp only [List.take_zero, popListSecond_nil] at hle hge
    omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp h1_st1
  have hc₀_eq : ∀ s ≤ k, accessibleColors (popListSecond st₁ (ops₂.take s)) = {c₀} := by
    intro s hs
    have hsub : accessibleColors st₁ ⊆ accessibleColors (popListSecond st₁ (ops₂.take s)) := by
      induction s with
      | zero => simp only [List.take_zero, popListSecond_nil]; exact Finset.Subset.rfl
      | succ s ihs =>
        have h1 := ihs (by omega)
        have hstep := (hle1 s (by omega) (hle1_all s (by omega))).1
        exact h1.trans hstep
    rw [hc₀] at hsub
    have hcard_s : (accessibleColors (popListSecond st₁ (ops₂.take s))).card = 1 := by
      have h1 := hle1_all s hs
      have h2 := hS_nonempty s (hs.trans hk)
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_s, Finset.card_singleton])).symm
  have hc₀_drop : ∀ s ≤ k,
      s + ∑ i : Fin a, ((popListSecond st₁ (ops₂.take s)).right i).count c₀ ≤
        ∑ i : Fin a, (st₁.right i).count c₀ := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ihs =>
      intro hs
      have h1 := ihs (by omega)
      have hstep := (hle1 s (by omega) (hle1_all s (by omega))).2 c₀ (hc₀_eq s (by omega))
      linarith
  have hkc := hc₀_drop k le_rfl
  have hst1_le : (∑ i : Fin a, (st₁.right i).count c₀) ≤ ∑ i : Fin a, (st₀.right i).count c₀ :=
    hright_count_le ops₁ st₀ c₀
  have hst0_le := hcolor_le c₀
  have hstk_zero : ∑ i : Fin a, ((popListSecond st₁ (ops₂.take k)).right i).count c₀ = 0 := by
    omega
  have hc₀_in : c₀ ∈ accessibleColors (popListSecond st₁ (ops₂.take k)) := by
    rw [hc₀_eq k le_rfl]
    exact Finset.mem_singleton_self _
  rw [mem_accessibleColors] at hc₀_in
  obtain ⟨_, i₀, _, hri₀⟩ := hc₀_in
  have hcnt_pos : 1 ≤ ((popListSecond st₁ (ops₂.take k)).right i₀).count c₀ := by
    cases hr : (popListSecond st₁ (ops₂.take k)).right i₀ with
    | nil => simp [hr] at hri₀
    | cons c tl =>
      simp only [hr, List.head?_cons, Option.some.injEq] at hri₀
      subst hri₀
      simp
  have hle_sum : ((popListSecond st₁ (ops₂.take k)).right i₀).count c₀ ≤
      ∑ i : Fin a, ((popListSecond st₁ (ops₂.take k)).right i).count c₀ :=
    Finset.single_le_sum
      (f := fun i : Fin a => ((popListSecond st₁ (ops₂.take k)).right i).count c₀)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  omega

end GreedyAlgorithm

end Papers.lipics_itcs_2023_43
