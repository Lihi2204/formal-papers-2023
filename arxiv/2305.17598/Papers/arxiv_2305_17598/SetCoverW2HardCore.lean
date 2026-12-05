module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Kleene
public import CslibFrontier.Computability.Circuit.Weft
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Bracket
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Construction and polynomial-time complexity for `WCS 2 d → SetCover`

This internal helper module defines the weft-2 circuit to `SetCover` reduction `wcs2ToSetCover`
and proves its parameter bound and polynomial-time computability. Correctness and the resulting
`W[2]`-hardness theorem live in `Papers.arxiv_2305_17598.SetCoverW2Hard`.
-/

public section

namespace Papers.arxiv_2305_17598.W2SetCover

open Cslib Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Cslib.Complexity Cslib.Complexity.WCS.ToClique
open Turing.MultiTapeTM

/-! ### Injective natural-number pairing and tagging -/

/-- Szudzik pairing `ℕ × ℕ → ℕ`, computable in polynomial time on binary naturals. -/
@[expose] def szudzik (a b : ℕ) : ℕ :=
  if decide (a < b) then b * b + a else a * a + a + b

private theorem szudzik_lt_bounds {a b : ℕ} (h : a < b) :
    b * b ≤ szudzik a b ∧ szudzik a b < b * b + b := by
  simp only [szudzik, decide_eq_true h, ↓reduceIte]
  omega

private theorem szudzik_ge_bounds {a b : ℕ} (h : ¬ a < b) :
    a * a + a ≤ szudzik a b ∧ szudzik a b < (a + 1) * (a + 1) := by
  have hba : b ≤ a := Nat.le_of_not_lt h
  simp only [szudzik, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
  constructor <;> nlinarith

/-- Szudzik pairing is injective on `ℕ × ℕ`. -/
theorem szudzik_injective {a₁ b₁ a₂ b₂ : ℕ}
    (h : szudzik a₁ b₁ = szudzik a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm : max a₁ b₁ = max a₂ b₂ := by
    have hb₁ : (max a₁ b₁) * (max a₁ b₁) ≤ szudzik a₁ b₁ ∧
        szudzik a₁ b₁ < (max a₁ b₁ + 1) * (max a₁ b₁ + 1) := by
      by_cases h₁ : a₁ < b₁
      · rw [max_eq_right h₁.le]
        have := szudzik_lt_bounds h₁; constructor <;> nlinarith
      · rw [max_eq_left (Nat.le_of_not_lt h₁)]
        have := szudzik_ge_bounds h₁; constructor <;> nlinarith
    have hb₂ : (max a₂ b₂) * (max a₂ b₂) ≤ szudzik a₂ b₂ ∧
        szudzik a₂ b₂ < (max a₂ b₂ + 1) * (max a₂ b₂ + 1) := by
      by_cases h₂ : a₂ < b₂
      · rw [max_eq_right h₂.le]
        have := szudzik_lt_bounds h₂; constructor <;> nlinarith
      · rw [max_eq_left (Nat.le_of_not_lt h₂)]
        have := szudzik_ge_bounds h₂; constructor <;> nlinarith
    rw [h] at hb₁
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (max a₁ b₁ + 1) * (max a₁ b₁ + 1) ≤ (max a₂ b₂) * (max a₂ b₂) :=
        Nat.mul_le_mul hlt hlt
      omega
    · have : (max a₂ b₂ + 1) * (max a₂ b₂ + 1) ≤ (max a₁ b₁) * (max a₁ b₁) :=
        Nat.mul_le_mul hgt hgt
      omega
  by_cases h₁ : a₁ < b₁ <;> by_cases h₂ : a₂ < b₂
  · rw [max_eq_right h₁.le, max_eq_right h₂.le] at hm
    simp only [szudzik, decide_eq_true h₁, decide_eq_true h₂, ↓reduceIte] at h
    rw [hm] at h
    exact ⟨by omega, hm⟩
  · rw [max_eq_right h₁.le, max_eq_left (Nat.le_of_not_lt h₂)] at hm
    have hb1 := szudzik_lt_bounds h₁
    have hb2 := szudzik_ge_bounds h₂
    rw [h, hm] at hb1
    omega
  · rw [max_eq_left (Nat.le_of_not_lt h₁), max_eq_right h₂.le] at hm
    have hb1 := szudzik_ge_bounds h₁
    have hb2 := szudzik_lt_bounds h₂
    rw [h, hm] at hb1
    omega
  · rw [max_eq_left (Nat.le_of_not_lt h₁), max_eq_left (Nat.le_of_not_lt h₂)] at hm
    simp only [szudzik, decide_eq_false h₁, decide_eq_false h₂,
      Bool.false_eq_true, ↓reduceIte] at h
    rw [hm] at h
    exact ⟨hm, by omega⟩

/-- Family-0 tag (`4 * x`) for slot guards. -/
@[expose] def tag0 (x : ℕ) : ℕ := 4 * x

/-- Family-1 tag (`4 * x + 1`) for monotonicity guards. -/
@[expose] def tag1 (x : ℕ) : ℕ := 4 * x + 1

/-- Family-2 tag (`4 * x + 2`) for agreement guards. -/
@[expose] def tag2 (x : ℕ) : ℕ := 4 * x + 2

/-- Family-3 tag (`4 * x + 3`) for small-certificate task guards. -/
@[expose] def tag3 (x : ℕ) : ℕ := 4 * x + 3

/-! ### Capped wire wefts and depths -/

/-- The maximum of a list of naturals capped at `B`, defined by recursion on the constant `B`. -/
private def listMaxCap : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | B + 1, l => if l.any (fun x ↦ decide (B + 1 ≤ x)) then B + 1 else listMaxCap B l

private theorem listMaxCap_le (B : ℕ) (l : List ℕ) : listMaxCap B l ≤ B := by
  induction B with
  | zero => exact le_rfl
  | succ B ih =>
    unfold listMaxCap
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ B)

private theorem listMaxCap_eq_min_foldl (B : ℕ) (l : List ℕ) :
    listMaxCap B l = min B (l.foldl max 0) := by
  have hfold : ∀ (init : ℕ) (m : ℕ), l.foldl max init ≤ m ↔ init ≤ m ∧ ∀ x ∈ l, x ≤ m := by
    induction l with
    | nil => intro init m; simp
    | cons a t ih =>
      intro init m
      rw [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]
  have hfold_le : ∀ m, l.foldl max 0 ≤ m ↔ ∀ x ∈ l, x ≤ m := by
    intro m; rw [hfold]; simp
  induction B with
  | zero => simp [listMaxCap]
  | succ B ih =>
    unfold listMaxCap
    by_cases hex : ∃ x ∈ l, B + 1 ≤ x
    · have hany : l.any (fun x ↦ decide (B + 1 ≤ x)) = true :=
        List.any_eq_true.2 (by simpa using hex)
      simp only [hany, ↓reduceIte]
      have hge : B + 1 ≤ l.foldl max 0 := by
        by_contra hlt
        obtain ⟨x, hx, hxb⟩ := hex
        have := (hfold_le B).1 (by omega) x hx
        omega
      exact (Nat.min_eq_left hge).symm
    · have hany : l.any (fun x ↦ decide (B + 1 ≤ x)) = false := by
        rw [List.any_eq_false]
        intro x hx
        simp only [decide_eq_true_eq]
        exact fun h ↦ hex ⟨x, hx, h⟩
      simp only [hany, Bool.false_eq_true, ↓reduceIte, ih]
      have hle : l.foldl max 0 ≤ B := (hfold_le B).2 fun x hx ↦ by
        by_contra hgt; exact hex ⟨x, hx, by omega⟩
      rw [Nat.min_eq_right hle, Nat.min_eq_right (hle.trans (Nat.le_succ B))]

private theorem list_foldl_max_ofFn {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).foldl max 0 = Fin.foldl m (fun acc i ↦ max acc (f i)) 0 := by
  have hgen : ∀ (init : ℕ),
      (List.ofFn f).foldl max init = Fin.foldl m (fun acc i ↦ max acc (f i)) init := by
    induction m with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.ofFn_succ, List.foldl_cons, Fin.foldl_succ, ih]
  exact hgen 0

/-- Capped weft of every wire (capped at `2`). -/
private def cappedWeftOp (l : List ℕ) : ℕ :=
  min 2 (listMaxCap 2 l + if decide (2 < l.length) then 1 else 0)

/-- List of wire wefts capped at `2`. -/
def cappedWefts (n : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  gates.foldl (fun ws g ↦ ws ++ [cappedWeftOp (g.2.map (ws.getD · 2))]) (List.replicate n 0)

/-- Capped depth of every wire (capped at `d + 1`). -/
private def cappedDepthOp (d : ℕ) (l : List ℕ) : ℕ :=
  min (d + 1) (listMaxCap (d + 1) l + 1)

/-- List of wire depths capped at `d + 1`. -/
def cappedDepths (d n : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  gates.foldl (fun ds g ↦ ds ++ [cappedDepthOp d (g.2.map (ds.getD · (d + 1)))])
    (List.replicate n 0)

private theorem length_cappedWefts (n : ℕ) (gates : List (Op × List ℕ)) :
    (cappedWefts n gates).length = n + gates.length := by
  suffices ∀ x : List ℕ,
      (gates.foldl (fun ws g ↦ ws ++ [cappedWeftOp (g.2.map (ws.getD · 2))]) x).length =
        x.length + gates.length by
    simpa [cappedWefts] using this (List.replicate n 0)
  intro x
  induction gates generalizing x with
  | nil => simp
  | cons g gates ih => rw [List.foldl_cons, ih]; simp; omega

private theorem length_cappedDepths (d n : ℕ) (gates : List (Op × List ℕ)) :
    (cappedDepths d n gates).length = n + gates.length := by
  suffices ∀ x : List ℕ,
      (gates.foldl (fun ds g ↦ ds ++ [cappedDepthOp d (g.2.map (ds.getD · (d + 1)))]) x).length =
        x.length + gates.length by
    simpa [cappedDepths] using this (List.replicate n 0)
  intro x
  induction gates generalizing x with
  | nil => simp
  | cons g gates ih => rw [List.foldl_cons, ih]; simp; omega

private theorem getD_cappedWefts_of_lt (n : ℕ) (gates : List (Op × List ℕ)) {w : ℕ} (hw : w < n) :
    (cappedWefts n gates).getD w 2 = 0 := by
  have hpre : List.replicate n 0 <+: cappedWefts n gates := by
    unfold cappedWefts
    generalize List.replicate n 0 = x
    induction gates generalizing x with
    | nil => exact List.prefix_refl _
    | cons g gates ih => exact (List.prefix_append _ _).trans (ih _)
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getD_append _ _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem getD_cappedDepths_of_lt (d n : ℕ) (gates : List (Op × List ℕ)) {w : ℕ}
    (hw : w < n) : (cappedDepths d n gates).getD w (d + 1) = 0 := by
  have hpre : List.replicate n 0 <+: cappedDepths d n gates := by
    unfold cappedDepths
    generalize List.replicate n 0 = x
    induction gates generalizing x with
    | nil => exact List.prefix_refl _
    | cons g gates ih => exact (List.prefix_append _ _).trans (ih _)
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getD_append _ _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem finset_sup_min {ι : Type*} (s : Finset ι) (B : ℕ) (f : ι → ℕ) :
    s.sup (fun a ↦ min B (f a)) = min B (s.sup f) := by
  apply le_antisymm
  · exact Finset.sup_le fun a ha ↦
      le_min (min_le_left _ _) ((min_le_right _ _).trans (Finset.le_sup ha))
  · by_cases h : s.sup f ≤ B
    · rw [Nat.min_eq_right h]
      exact Finset.sup_le fun a ha ↦ by
        have hfa : f a ≤ B := (Finset.le_sup ha).trans h
        rw [← Nat.min_eq_right hfa]
        exact Finset.le_sup (f := fun a ↦ min B (f a)) ha
    · rw [Nat.min_eq_left (by omega)]
      by_contra hlt
      exact h (Finset.sup_le fun a ha ↦ by
        have := (Finset.le_sup (f := fun a ↦ min B (f a)) ha).trans_lt (Nat.lt_of_not_ge hlt)
        omega)

private theorem isCodeFrom_gate_at {n : ℕ} (j : ℕ) {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) (hj : j < gates.length) :
    ∃ g, gates[j]? = some g ∧ g.2.length = signature.Arity g.1 ∧ ∀ c ∈ g.2, c < n + j := by
  obtain ⟨hlen, hlt⟩ := h.getElem j hj
  exact ⟨gates[j], List.getElem?_eq_getElem hj, hlen, hlt⟩

/-- `cappedWefts` computes each wire's weft capped at `2`. -/
theorem getD_cappedWefts_eq_min {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {w : ℕ} (hw : w < n + gates.length) :
    (cappedWefts n gates).getD w 2 =
      min 2 ((evalCode (depthInterpretation (largeGateCost signature)) 0
        (List.replicate n 0) gates).getD w 0) := by
  have harity := length_eq_arity_of_isCodeFrom h
  have hcw_eq : cappedWefts n gates =
      evalCode (σ := signature) (fun _ a ↦ cappedWeftOp (List.ofFn a)) 2
        (List.replicate n 0) gates :=
    foldl_eq_evalCode (σ := signature) (fun _ l ↦ cappedWeftOp l) 2 _ harity
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · rw [getD_cappedWefts_of_lt _ _ hwn,
        getD_evalCode_of_lt _ _ _ _ (by simpa using hwn)]
      simp [List.getD_eq_getElem?_getD, hwn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
      obtain ⟨g, hg, hlen, hlt⟩ := isCodeFrom_gate_at j h (by omega)
      rw [hcw_eq, getD_evalCode_eq_map (σ := signature) (fun _ l ↦ cappedWeftOp l)
        (fun _ _ ↦ rfl) 2 List.length_replicate h hg, ← hcw_eq]
      have h' : Program.IsCodeFrom signature (List.replicate n 0).length 0 gates := by
        rwa [List.length_replicate]
      have hge := getD_evalCode (depthInterpretation (largeGateCost signature)) 0
        (List.replicate n 0) h' hg
      rw [List.length_replicate] at hge
      rw [hge]
      let f : Fin (signature.Arity g.1) → ℕ := fun a ↦
        g.2[a.val]?.elim 0 ((evalCode (depthInterpretation (largeGateCost signature)) 0
          (List.replicate n 0) gates).getD · 0)
      have harg_eq : g.2.map ((cappedWefts n gates).getD · 2) =
          List.ofFn (fun a : Fin (signature.Arity g.1) ↦ min 2 (f a)) := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        have hi_lt : i < g.2.length := by simpa using hi₁
        have hmem : g.2[i] ∈ g.2 := List.getElem_mem hi_lt
        have hlt_i : g.2[i] < n + j := hlt _ hmem
        simp only [List.getElem_map, List.getElem_ofFn, f, List.getElem?_eq_getElem hi_lt,
          Option.elim_some]
        exact ih g.2[i] hlt_i (by omega)
      have hL : cappedWeftOp (g.2.map ((cappedWefts n gates).getD · 2)) =
          min 2 (min 2 (Finset.univ.sup f) + if 2 < signature.Arity g.1 then 1 else 0) := by
        unfold cappedWeftOp
        rw [List.length_map, hlen, harg_eq, listMaxCap_eq_min_foldl, list_foldl_max_ofFn,
          Fin.foldl_max_eq_max_sup, Nat.zero_max, finset_sup_min]
        simp only [decide_eq_true_eq]
        split_ifs <;> omega
      have hR : depthInterpretation (largeGateCost signature) g.1 f =
          Finset.univ.sup f + if 2 < signature.Arity g.1 then 1 else 0 := by
        rw [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, largeGateCost]
      change cappedWeftOp (g.2.map ((cappedWefts n gates).getD · 2)) =
        min 2 (depthInterpretation (largeGateCost signature) g.1 f)
      rw [hL, hR]
      split_ifs <;> omega

/-- `cappedDepths` computes each wire's depth capped at `d + 1`. -/
theorem getD_cappedDepths_eq_min {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {w : ℕ} (hw : w < n + gates.length) :
    (cappedDepths d n gates).getD w (d + 1) =
      min (d + 1) ((evalCode (depthInterpretation (σ := signature) 1) 0
        (List.replicate n 0) gates).getD w 0) := by
  have harity := length_eq_arity_of_isCodeFrom h
  have hcd_eq : cappedDepths d n gates =
      evalCode (σ := signature) (fun _ a ↦ cappedDepthOp d (List.ofFn a)) (d + 1)
        (List.replicate n 0) gates :=
    foldl_eq_evalCode (σ := signature) (fun _ l ↦ cappedDepthOp d l) (d + 1) _ harity
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · rw [getD_cappedDepths_of_lt _ _ _ hwn,
        getD_evalCode_of_lt _ _ _ _ (by simpa using hwn)]
      simp [List.getD_eq_getElem?_getD, hwn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
      obtain ⟨g, hg, hlen, hlt⟩ := isCodeFrom_gate_at j h (by omega)
      rw [hcd_eq, getD_evalCode_eq_map (σ := signature) (fun _ l ↦ cappedDepthOp d l)
        (fun _ _ ↦ rfl) (d + 1) List.length_replicate h hg, ← hcd_eq]
      have h' : Program.IsCodeFrom signature (List.replicate n 0).length 0 gates := by
        rwa [List.length_replicate]
      have hge := getD_evalCode (depthInterpretation (σ := signature) 1) 0
        (List.replicate n 0) h' hg
      rw [List.length_replicate] at hge
      rw [hge]
      let f : Fin (signature.Arity g.1) → ℕ := fun a ↦
        g.2[a.val]?.elim 0 ((evalCode (depthInterpretation (σ := signature) 1) 0
          (List.replicate n 0) gates).getD · 0)
      have harg_eq : g.2.map ((cappedDepths d n gates).getD · (d + 1)) =
          List.ofFn (fun a : Fin (signature.Arity g.1) ↦ min (d + 1) (f a)) := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        have hi_lt : i < g.2.length := by simpa using hi₁
        have hmem : g.2[i] ∈ g.2 := List.getElem_mem hi_lt
        have hlt_i : g.2[i] < n + j := hlt _ hmem
        simp only [List.getElem_map, List.getElem_ofFn, f, List.getElem?_eq_getElem hi_lt,
          Option.elim_some]
        exact ih g.2[i] hlt_i (by omega)
      have hL : cappedDepthOp d (g.2.map ((cappedDepths d n gates).getD · (d + 1))) =
          min (d + 1) (min (d + 1) (Finset.univ.sup f) + 1) := by
        unfold cappedDepthOp
        rw [harg_eq, listMaxCap_eq_min_foldl, list_foldl_max_ofFn,
          Fin.foldl_max_eq_max_sup, Nat.zero_max, finset_sup_min]
        omega
      have hR : depthInterpretation (σ := signature) 1 g.1 f = Finset.univ.sup f + 1 := by
        rw [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
      change cappedDepthOp d (g.2.map ((cappedDepths d n gates).getD · (d + 1))) =
        min (d + 1) (depthInterpretation (σ := signature) 1 g.1 f)
      rw [hL, hR]
      omega

/-! ### Top certificates (weft ≤ 2) and small-depth certificates (weft ≤ 1) -/

/-- Validity of a top-level claim list for a weft-2 circuit output `o`: Kleene evaluation of the
overridden circuit makes `o` true, and every induced check wire is in range with weft `≤ 1` and
depth `≤ d`. -/
@[expose] def topClaimsValid (d n : ℕ) (gates : List (Op × List ℕ)) (o : ℕ)
    (cl : List (ℕ × Bool)) : Bool :=
  decide ((kleeneEval (WeftOne.claimInputs n cl) (WeftOne.overrideGates n cl gates)).getD o none =
      some true) &&
    (cl.flatMap (WeftOne.claimChecks n gates)).all fun e ↦
      decide (e.1 < n + gates.length) &&
      decide ((cappedWefts n gates).getD e.1 2 ≤ 1) &&
      decide ((cappedDepths d n gates).getD e.1 (d + 1) ≤ d)

/-- Validity of a lower-level claim list `cl₂`: every check lies at small depth `≤ d`. -/
@[expose] def smallCertValid (d n : ℕ) (gates : List (Op × List ℕ)) (cl : List (ℕ × Bool)) : Bool :=
  (cl.flatMap (WeftOne.claimChecks n gates)).all fun e ↦
    decide ((WeftOne.smallDepths d n gates).getD e.1 (d + 1) ≤ d)

/-- The list of valid top-level certificates of size `≤ 2 ^ d`. -/
@[expose] def topCerts (d n : ℕ) (gates : List (Op × List ℕ)) (o : ℕ) : List (List (ℕ × Bool)) :=
  ((claimUniverse n gates.length).listsUpTo (2 ^ d)).filter (topClaimsValid d n gates o)

/-- The list of small-depth certificates of size `≤ 2 ^ d`. -/
@[expose] def smallCerts (d n : ℕ) (gates : List (Op × List ℕ)) : List (List (ℕ × Bool)) :=
  ((claimUniverse n gates.length).listsUpTo (2 ^ d)).filter (smallCertValid d n gates)

/-- A top certificate `cl₁` needs a small-depth certificate `cl₂` to be refuted when `cl₂`
certifies the negation of some check of `cl₁`. -/
@[expose] def needsRefute (n : ℕ) (gates : List (Op × List ℕ))
    (cl₁ cl₂ : List (ℕ × Bool)) : Bool :=
  (cl₁.flatMap (WeftOne.claimChecks n gates)).any fun e ↦
    (kleeneEval (WeftOne.claimInputs n cl₂) (WeftOne.overrideGates n cl₂ gates)).getD e.1 none ==
      some (!e.2)

private theorem kleeneOp_of_claimable' {g : Op × List ℕ} {b : Bool}
    (hb : WeftOne.claimable g = some b) {l : List (Option Bool)} (hl : some (!b) ∈ l) :
    kleeneOp g.1 l = some (!b) := by
  rcases g with ⟨_ | m | m, args⟩
  · simp [WeftOne.claimable] at hb
  · obtain rfl := Option.some.inj hb
    exact kleeneAnd_of_mem hl
  · obtain rfl := Option.some.inj hb
    exact kleeneOr_of_mem hl

private theorem kleeneOp_map_some_ne_none' (op : Op) {l : List Bool} (hl : l.length = op.arity) :
    kleeneOp op (l.map some) ≠ none := by
  have hof : l.map some = List.ofFn (fun i : Fin (signature.Arity op) ↦
      some (l[i.val]'(i.isLt.trans_eq hl.symm))) := by
    refine List.ext_getElem (by simp [hl]) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [hof]
  change kleeneInterpretation op _ ≠ none
  rw [kleeneInterpretation_some]
  exact Option.some_ne_none _

/-- **Weft-2 completeness**: a wire of weft `≤ 2` and depth `≤ d` admits a list of `≤ 2 ^ depth`
correct claims whose checks are all valid wires of weft `≤ 1` and depth `≤ d`, such that any
correct superset determines the wire under Kleene evaluation. -/
theorem exists_topClaims {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {w : ℕ}
    (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD w 0 ≤ 2)
    (hdp : (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      gates).getD w 0 ≤ d) :
    ∃ cl : List (ℕ × Bool),
      cl.length ≤ 2 ^ (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
        gates).getD w 0 ∧
      (∀ c ∈ cl, c.1 < n + gates.length ∧
        (evalCode interpretation false x gates).getD c.1 false = c.2) ∧
      (∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
        e.1 < n + gates.length ∧
        (cappedWefts n gates).getD e.1 2 ≤ 1 ∧
        (cappedDepths d n gates).getD e.1 (d + 1) ≤ d) ∧
      ∀ claims : List (ℕ × Bool), cl ⊆ claims →
        (∀ c ∈ claims, (evalCode interpretation false x gates).getD c.1 false = c.2) →
        (kleeneEval (WeftOne.claimInputs n claims)
          (WeftOne.overrideGates n claims gates)).getD w none ≠ none := by
  have hρ (claims : List (ℕ × Bool)) := WeftOne.length_claimInputs n claims
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · refine ⟨[(w, (evalCode interpretation false x gates).getD w false)],
        by simpa using Nat.one_le_two_pow,
        fun c hc ↦ ?_, fun e he ↦ ?_, fun claims hsub _ ↦ ?_⟩
      · exact List.mem_singleton.1 hc ▸ ⟨hw, rfl⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, WeftOne.claimChecks, hwn,
          ↓reduceIte, List.mem_singleton] at he
        subst he
        exact ⟨hw, by rw [getD_cappedWefts_of_lt _ _ hwn]; omega,
          by rw [getD_cappedDepths_of_lt _ _ _ hwn]; omega⟩
      · have hmem := hsub (List.mem_singleton_self _)
        rw [getD_kleeneEval_of_lt _ _ (by rw [hρ]; exact hwn), WeftOne.getD_claimInputs _ hwn,
          WeftOne.claimInput]
        split_ifs <;> try exact Option.some_ne_none _
        cases hb : (evalCode interpretation false x gates).getD w false <;>
          rw [hb] at hmem <;> contradiction
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
    obtain ⟨g, hg, hlen, hlt⟩ := isCodeFrom_gate_at j h (by omega)
    have hwdc : ∀ c ∈ g.2, (evalCode (depthInterpretation (largeGateCost signature)) 0
        (List.replicate n 0) gates).getD c 0 + largeGateCost signature g.1 ≤ 2 :=
      fun c hc ↦ (getD_evalCode_depth_le _ h hg hc).trans hwd
    have hdpc : ∀ c ∈ g.2,
        (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
          gates).getD c 0 + 1 ≤
          (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
            gates).getD (n + j) 0 :=
      fun c hc ↦ getD_evalCode_depth_le 1 h hg hc
    have hcw : ∀ c ∈ g.2, c < n + j := fun c hc ↦ by have := hlt c hc; omega
    set v := evalCode interpretation false x gates with hv_def
    by_cases hlarge : 2 < g.2.length
    · have hcost : largeGateCost signature g.1 = 1 := by
        unfold largeGateCost; rw [← hlen]; simp [hlarge]
      obtain ⟨b0, hb0⟩ : ∃ b0, WeftOne.claimable g = some b0 := by
        obtain ⟨_ | _ | _, args⟩ := g
        · exact absurd (hlarge : 2 < args.length) (by rw [show args.length = 1 from hlen]; decide)
        all_goals exact ⟨_, rfl⟩
      by_cases hvb : v.getD (n + j) false = b0
      · refine ⟨[(n + j, b0)], ?_, fun c hc ↦ ?_, fun e he ↦ ?_, fun claims hsub _ ↦ ?_⟩
        · simpa only [List.length_singleton] using Nat.one_le_two_pow
        · rw [List.mem_singleton] at hc; subst hc; exact ⟨hw, hvb⟩
        · have hnj : ¬ n + j < n := Nat.not_lt.2 (Nat.le_add_right n j)
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, WeftOne.claimChecks, hnj,
            WeftOne.gateAt_add hg, hb0, ↓reduceIte, List.mem_map] at he
          obtain ⟨c, hc, rfl⟩ := he
          have hc_lt : c < n + gates.length := by have := hcw c hc; omega
          refine ⟨hc_lt, ?_, ?_⟩
          · rw [getD_cappedWefts_eq_min h hc_lt]
            have := hwdc c hc; omega
          · rw [getD_cappedDepths_eq_min h hc_lt]
            have := hdpc c hc; omega
        · have hmem := hsub (List.mem_singleton_self _)
          rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
          cases b0 <;> simp [hb0, hmem]
      · obtain ⟨c, hc, hvc⟩ : ∃ c ∈ g.2, v.getD c false = !b0 := by
          by_contra! hcon
          exact hvb ((WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb0).2 fun c hc ↦ by
            cases b0 <;> simpa using hcon c hc)
        obtain ⟨cl, hcl_len, hcl_corr, hcl_chk, hcl_fin⟩ := ih c (hcw c hc)
          (by have := hcw c hc; omega) (by have := hwdc c hc; omega)
          (by have := hdpc c hc; omega)
        refine ⟨cl,
          hcl_len.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by have := hdpc c hc; omega)),
          hcl_corr, hcl_chk, fun claims hsub hcorr ↦ ?_⟩
        have hκc := WeftOne.getD_kleeneEval_overrideGates_eq h hx hcorr (hcl_fin claims hsub hcorr)
        rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
        split_ifs <;> try exact Option.some_ne_none _
        rw [kleeneOp_of_claimable' hb0 (List.mem_map.2 ⟨c, hc, hκc.trans (congrArg some hvc)⟩)]
        exact Option.some_ne_none _
    · rw [not_lt] at hlarge
      choose! CL hCL_len hCL_corr hCL_chk hCL_fin using fun c (hc : c ∈ g.2) ↦
        ih c (hcw c hc) (by have := hcw c hc; omega) (by have := hwdc c hc; omega)
          (by have := hdpc c hc; omega)
      refine ⟨g.2.flatMap CL, ?_, List.forall_mem_flatMap.2 hCL_corr, ?_,
        fun claims hsub hcorr ↦ ?_⟩
      · have hX := cost_le_getD_evalCode_depth 1 h hg
        simp only [Pi.one_apply] at hX
        rw [List.length_flatMap]
        refine (List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun c hc ↦ (hCL_len c hc).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (hdpc c hc))))).trans ?_
        rw [List.length_map, smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hlarge).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hX])
      · rw [List.flatMap_assoc]
        exact List.forall_mem_flatMap.2 hCL_chk
      · have hkc : ∀ c ∈ g.2, (kleeneEval (WeftOne.claimInputs n claims)
            (WeftOne.overrideGates n claims gates)).getD c none = some (v.getD c false) :=
          fun c hc ↦ WeftOne.getD_kleeneEval_overrideGates_eq h hx hcorr
            (hCL_fin c hc claims (fun c' hc' ↦ hsub (List.mem_flatMap.2 ⟨c, hc, hc'⟩)) hcorr)
        rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
        split_ifs <;> try exact Option.some_ne_none _
        have hmap : g.2.map (fun a ↦ some (v.getD a false)) =
            (g.2.map (v.getD · false)).map some := List.map_map.symm
        rw [List.map_congr_left hkc, hmap]
        exact kleeneOp_map_some_ne_none' g.1 (by rw [List.length_map]; exact hlen)

/-- Soundness of `WeftOne.overrideGates` for an arbitrary target wire `w` and truth value `b`:
if Kleene evaluation of the overridden gates from the claimed inputs evaluates `w` to `some b` and
every induced check holds on `x`, then `x` evaluates `w` to `b`. -/
theorem eval_of_override_eq {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {w : ℕ} {b : Bool} {cl : List (ℕ × Bool)}
    (heval : (kleeneEval (WeftOne.claimInputs n cl) (WeftOne.overrideGates n cl gates)).getD w none
      = some b)
    {x : List Bool} (hx : x.length = n)
    (hchecks : ∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
      (evalCode interpretation false x gates).getD e.1 false = e.2) :
    (evalCode interpretation false x gates).getD w false = b := by
  have hcl : ∀ c ∈ cl, (c.1 < n ∨ WeftOne.claimable (WeftOne.gateAt n gates c.1) = some c.2) →
      (evalCode interpretation false x gates).getD c.1 false = c.2 := by
    intro c hc hcases
    rcases Nat.lt_or_ge c.1 n with hlt | hge
    · exact hchecks c (List.mem_flatMap.2 ⟨c, hc, by simp [WeftOne.claimChecks, hlt]⟩)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
      have hb := hcases.resolve_left hge.not_gt
      have hlt' : ¬ n + j < n := by omega
      rcases hg : gates[j]? with _ | g
      · simp [WeftOne.gateAt, hj, List.getD_eq_getElem?_getD, hg, WeftOne.claimable] at hb
      rw [hj, WeftOne.gateAt_add hg] at hb
      rw [hj, WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb]
      exact fun c' hc' ↦ hchecks (c', c.2)
        (List.mem_flatMap.2 ⟨c, hc, by
          simp [WeftOne.claimChecks, hj, WeftOne.gateAt_add hg, hb, hlt', hc']⟩)
  exact (approx_some.1 (heval ▸ WeftOne.approx_override h hx hcl w)).symm

/-! ### The `SetCover` instance built from a weft-2, depth-`d` circuit -/

/-- Self-consistent brackets of length at most `2 ^ (d + 1)`. -/
@[expose] def selfConsistentBrackets (d n kk : ℕ) : List (List (ℕ × ℕ)) :=
  (brackets d n kk).filter fun P ↦ consistent P P

/-- Ground elements for monotonicity guards (`j + 1 < kk`, `s < n`). -/
@[expose] def monoPairs (n kk : ℕ) : List (ℕ × ℕ) :=
  (List.range (kk - 1)).flatMap fun j ↦ (List.range n).map (j, ·)

/-- Ground elements for agreement guards (`(I, idx) ∈ indexLists.zipIdx`, `j ∈ I`, `s < n`). -/
@[expose] def agreeTuples (d n kk : ℕ) : List ((List ℕ × ℕ) × (ℕ × ℕ)) :=
  (indexLists d kk).zipIdx.flatMap fun p ↦
    p.1.flatMap fun j ↦ (List.range n).map fun s ↦ (p, (j, s))

/-- The ground set of the constructed `SetSystem` (assuming `kk ≤ n`). -/
@[expose] def scGround (d n kk : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  [tag0 0] ++
  ((indexLists d kk).zipIdx.map fun p ↦ tag0 (p.2 + 1)) ++
  ((monoPairs n kk).map fun p ↦ tag1 (szudzik p.1 p.2)) ++
  ((agreeTuples d n kk).map fun t ↦ tag2 (szudzik t.1.2 (szudzik t.2.1 t.2.2))) ++
  ((smallCerts d n gates).zipIdx.map fun p ↦ tag3 p.2)

/-- The candidate set corresponding to a top certificate `cl₁`. -/
@[expose] def certSet (d n : ℕ) (gates : List (Op × List ℕ)) (cl₁ : List (ℕ × Bool)) : List ℕ :=
  [tag0 0] ++
  (((smallCerts d n gates).zipIdx.filter fun p ↦ !needsRefute n gates cl₁ p.1).map fun p ↦
    tag3 p.2)

/-- Boolean predicate for whether bracket `P` covers monotonicity guard `(j, s)`. -/
@[expose] def bracketCoversMono (P : List (ℕ × ℕ)) (js : ℕ × ℕ) : Bool :=
  (decide (P.map Prod.fst = [js.1]) && !decide (P = [(js.1, js.2)])) ||
  (decide (P.map Prod.fst = [js.1 + 1]) && P.any fun p ↦ decide (js.2 < p.2))

/-- Boolean predicate for whether bracket `P` covers agreement guard `((I, idx), (j, s))`. -/
@[expose] def bracketCoversAgree (P : List (ℕ × ℕ)) (t : (List ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (decide (P.map Prod.fst = [t.2.1]) && !decide (P = [(t.2.1, t.2.2)])) ||
  (decide (P.map Prod.fst = t.1.1) && decide ((t.2.1, t.2.2) ∈ P))

/-- The candidate set corresponding to a self-consistent bracket `P`. -/
@[expose] def bracketSet (d n kk : ℕ) (gates : List (Op × List ℕ)) (P : List (ℕ × ℕ)) : List ℕ :=
  (((indexLists d kk).zipIdx.filter fun p ↦ decide (p.1 = P.map Prod.fst)).map fun p ↦
    tag0 (p.2 + 1)) ++
  (((monoPairs n kk).filter (bracketCoversMono P)).map fun p ↦ tag1 (szudzik p.1 p.2)) ++
  (((agreeTuples d n kk).filter (bracketCoversAgree P)).map fun t ↦
    tag2 (szudzik t.1.2 (szudzik t.2.1 t.2.2))) ++
  (((smallCerts d n gates).zipIdx.filter fun p ↦ refutes n kk gates p.1 P).map fun p ↦ tag3 p.2)

/-- The `SetSystem` built from `(n, gates, o, k)` for fixed depth `d`. -/
@[expose] def scSystem (d n : ℕ) (gates : List (Op × List ℕ)) (o k : ℕ) : SetSystem :=
  if decide (n < k) then
    { ground := [0], sets := [] }
  else
    let kk := min (n + 1) k
    { ground := scGround d n kk gates
      sets :=
        (topCerts d n gates o).map (certSet d n gates) ++
        (selfConsistentBrackets d n kk).map (bracketSet d n kk gates) }

/-- The target cover size for `(n, k)` at fixed depth `d`. -/
@[expose] def scBound (d n k : ℕ) : ℕ :=
  if decide (n < k) then 0
  else 1 + (indexLists d (min (n + 1) k)).length

/-- The full reduction `WCS 2 d → SetCover`. -/
@[expose] def wcs2ToSetCover (d : ℕ) (x : WCSInstance 2 d) : SetSystem × ℕ :=
  (scSystem d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
      (x.circuit.toCircuit.2.code.2.getD 0 0) x.weight,
    scBound d x.circuit.toCircuit.1 x.weight)

/-- The target cover size of `wcs2ToSetCover` is bounded purely in `k` (for fixed `d`). -/
theorem scBound_le (d n k : ℕ) : scBound d n k ≤ (k + 1) ^ 2 ^ (d + 1) + 1 := by
  unfold scBound
  split_ifs
  · exact Nat.zero_le _
  · have hlen := List.length_listsUpTo_le (List.range (min (n + 1) k)) (2 ^ (d + 1))
    rw [List.length_range] at hlen
    have hpow := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.min_le_right (n + 1) k) 1) (2 ^ (d + 1))
    unfold indexLists
    omega

/-! ### Polynomial-time computability of `wcs2ToSetCover` -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_szudzik :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ szudzik p.1 p.2) (encPair encNat encNat) encNat := by
  unfold szudzik
  polytime

@[local fun_prop]
private theorem computableInPolyTime_szudzik' {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x ↦ szudzik (a x) (b x)) encIn encNat :=
  computableInPolyTime_szudzik.comp (ha.prod hb)

@[local fun_prop]
private theorem computableInPolyTime_tag0 {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x ↦ tag0 (f x)) encIn encNat := by
  unfold tag0; polytime

@[local fun_prop]
private theorem computableInPolyTime_tag1 {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x ↦ tag1 (f x)) encIn encNat := by
  unfold tag1; polytime

@[local fun_prop]
private theorem computableInPolyTime_tag2 {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x ↦ tag2 (f x)) encIn encNat := by
  unfold tag2; polytime

@[local fun_prop]
private theorem computableInPolyTime_tag3 {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x ↦ tag3 (f x)) encIn encNat := by
  unfold tag3; polytime

private theorem computableInPolyTime_listMaxCap (B : ℕ) :
    ComputableInPolyTime (listMaxCap B) (encList encUnary) encUnary := by
  induction B with
  | zero =>
    change ComputableInPolyTime (fun _ : List ℕ ↦ 0) (encList encUnary) encUnary
    exact .const 0
  | succ B ih =>
    change ComputableInPolyTime
      (fun l : List ℕ ↦ if l.any (fun x ↦ decide (B + 1 ≤ x)) then B + 1 else listMaxCap B l)
      (encList encUnary) encUnary
    have hcond : ComputableInPolyTime (fun l : List ℕ ↦ l.any fun x ↦ decide (B + 1 ≤ x))
        (encList encUnary) encBool := by polytime
    exact ComputableInPolyTime.ite' hcond (.const (B + 1)) ih

private theorem computableInPolyTime_cappedWeftOp :
    ComputableInPolyTime cappedWeftOp (encList encUnary) encUnary := by
  unfold cappedWeftOp
  have hmax := computableInPolyTime_listMaxCap 2
  polytime

private theorem computableInPolyTime_cappedDepthOp (d : ℕ) :
    ComputableInPolyTime (cappedDepthOp d) (encList encUnary) encUnary := by
  unfold cappedDepthOp
  have hmax := computableInPolyTime_listMaxCap (d + 1)
  polytime

private theorem computableInPolyTime_cappedWefts {nf : γ → ℕ}
    {gf : γ → List (Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun a ↦ cappedWefts (nf a) (gf a)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (Op × List ℕ) ↦ p.1 ++ [cappedWeftOp (p.2.2.map (p.1.getD · 2))])
      (encPair (encList encUnary) (Circuit.encGate encOp)) (encList encUnary) := by
    refine ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' (computableInPolyTime_cappedWeftOp.comp
        (ComputableInPolyTime.mapWithInput (by fun_prop) ?_)) (by fun_prop))
    exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
      2 (by fun_prop) (by fun_prop)
  unfold cappedWefts
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (.const 0)) hstep
    (growth := 2 * 2 + 5) fun ws g ↦ by
      have hle : cappedWeftOp (g.2.map (ws.getD · 2)) ≤ 2 := Nat.min_le_left _ _
      simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
        length_frame, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_cappedDepths (d : ℕ) {nf : γ → ℕ}
    {gf : γ → List (Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun a ↦ cappedDepths d (nf a) (gf a)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (Op × List ℕ) ↦ p.1 ++ [cappedDepthOp d (p.2.2.map (p.1.getD · (d + 1)))])
      (encPair (encList encUnary) (Circuit.encGate encOp)) (encList encUnary) := by
    refine ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' ((computableInPolyTime_cappedDepthOp d).comp
        (ComputableInPolyTime.mapWithInput (by fun_prop) ?_)) (by fun_prop))
    exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
      (d + 1) (by fun_prop) (by fun_prop)
  unfold cappedDepths
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (.const 0)) hstep
    (growth := 2 * (d + 1) + 5) fun ds g ↦ by
      have hle : cappedDepthOp d (g.2.map (ds.getD · (d + 1))) ≤ d + 1 := Nat.min_le_left _ _
      simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
        length_frame, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_smallDepths' (d : ℕ) {nf : γ → ℕ}
    {gf : γ → List (Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun a ↦ WeftOne.smallDepths d (nf a) (gf a)) encIn
      (encList encUnary) := by
  have hop : ComputableInPolyTime (fun l : List ℕ ↦ WeftOne.smallDepthOp d Op.not l)
      (encList encUnary) encUnary := by
    fun_prop [WeftOne.smallDepthOp, WeftOne.maxTwo]
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (Op × List ℕ) ↦
        p.1 ++ [WeftOne.smallDepthOp d p.2.1 (p.2.2.map (p.1.getD · (d + 1)))])
      (encPair (encList encUnary) (Circuit.encGate encOp)) (encList encUnary) := by
    refine ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' (hop.comp
        (ComputableInPolyTime.mapWithInput (by fun_prop) ?_)) (by fun_prop))
    exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
      (d + 1) (by fun_prop) (by fun_prop)
  unfold WeftOne.smallDepths
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (.const 0)) hstep
    (growth := 2 * (d + 1) + 5) fun sd g ↦ by
      have hle : WeftOne.smallDepthOp d g.1 (g.2.map (sd.getD · (d + 1))) ≤ d + 1 := by
        unfold WeftOne.smallDepthOp; split_ifs <;> omega
      simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
        length_frame, encUnary_apply, List.length_replicate]
      omega

private def claimFlag' (op : Op) (b : Bool) : Bool :=
  !(op.toNat == 0) && ((op.toNat % 2 == 1) == b)

private theorem claimFlag'_eq (op : Op) (b : Bool) (g : List ℕ) :
    claimFlag' op b = decide (WeftOne.claimable (op, g) = some b) := by
  cases op <;> cases b <;> simp [claimFlag', WeftOne.claimable, Op.toNat, Nat.add_mod]

private theorem computableInPolyTime_opNat' :
    ComputableInPolyTime (fun g : Op × List ℕ ↦ g.1.toNat) (Circuit.encGate encOp) encUnary :=
  (ComputableInPolyTime.fst _ _).of_enc_eq fun _ ↦ rfl

@[local fun_prop]
private theorem computableInPolyTime_claimFlag' {f : γ → Op × List ℕ} {b : γ → Bool}
    (hf : ComputableInPolyTime f encIn (Circuit.encGate encOp))
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a ↦ claimFlag' (f a).1 (b a)) encIn encBool := by
  have hop := computableInPolyTime_opNat'.comp hf
  unfold claimFlag'
  polytime

@[local fun_prop]
private theorem computableInPolyTime_claimInputs' {nf : γ → ℕ} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ WeftOne.claimInputs (nf a) (cf a)) encIn
      (encList (encOption encBool)) := by
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have heq : ∀ (cl : List (ℕ × Bool)) (i : ℕ), WeftOne.claimInput cl i =
      if decide ((i, true) ∈ cl) then some true
      else if decide ((i, false) ∈ cl) then some false else none := fun _ _ ↦ by
    simp only [WeftOne.claimInput, decide_eq_true_eq]
  simp only [heq]
  polytime

@[local fun_prop]
private theorem computableInPolyTime_overrideGates' {nf : γ → ℕ}
    {gf : γ → List (Op × List ℕ)} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ WeftOne.overrideGates (nf a) (cf a) (gf a)) encIn
      (encList (Circuit.encGate encOp)) := by
  have heq : ∀ (n : ℕ) (cl : List (ℕ × Bool)) (g : Op × List ℕ) (j : ℕ),
      WeftOne.overrideGate n cl g j =
        if claimFlag' g.1 true && decide ((n + j, true) ∈ cl) then (.and 0, [])
        else if claimFlag' g.1 false && decide ((n + j, false) ∈ cl) then (.or 0, [])
        else g := fun _ _ g _ ↦ by
    simp only [WeftOne.overrideGate, claimFlag'_eq g.1 _ g.2, Bool.and_eq_true, decide_eq_true_eq]
  simp only [WeftOne.overrideGates, heq]
  polytime

attribute [local fun_prop] computableInPolyTime_know computableInPolyTime_consistent

@[local fun_prop]
private theorem computableInPolyTime_knowList' {n kk : γ → ℕ} {P : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun a ↦ knowList (n a) (kk a) (P a)) encIn
      (encList (encOption encBool)) := by
  polytime [knowList]

private theorem beq_some_not_eq' (v : Option Bool) (b : Bool) :
    (v == some (!b)) = decide (v = if b then some false else some true) := by
  cases b <;> exact Bool.beq_eq_decide_eq _ _

@[local fun_prop]
private theorem computableInPolyTime_refutes' {n kk : γ → ℕ}
    {gates : γ → List (Op × List ℕ)} {cl : γ → List (ℕ × Bool)} {P : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hcl : ComputableInPolyTime cl encIn (encList (encPair encUnary encBool)))
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun a ↦ refutes (n a) (kk a) (gates a) (cl a) (P a)) encIn encBool := by
  unfold refutes
  simp only [beq_some_not_eq']
  refine ComputableInPolyTime.anyWithInput (WeftOne.computableInPolyTime_checks hn hg hcl) ?_
  have hval := ComputableInPolyTime.listGetD_binary
    (encIn := encPair encIn (encPair encNat encBool)) (encA := encOption encBool)
    (encL := encList (encOption encBool)) (i := fun p ↦ p.2.1) none
    ((computableInPolyTime_kleeneEval (computableInPolyTime_knowList' hn hkk hP) hg).comp
      (ComputableInPolyTime.fst _ _)) (by fun_prop)
  polytime

@[local fun_prop]
private theorem computableInPolyTime_needsRefute {n : γ → ℕ}
    {gates : γ → List (Op × List ℕ)} {cl₁ cl₂ : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hcl₁ : ComputableInPolyTime cl₁ encIn (encList (encPair encUnary encBool)))
    (hcl₂ : ComputableInPolyTime cl₂ encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ needsRefute (n a) (gates a) (cl₁ a) (cl₂ a)) encIn encBool := by
  unfold needsRefute
  simp only [beq_some_not_eq']
  refine ComputableInPolyTime.anyWithInput (WeftOne.computableInPolyTime_checks hn hg hcl₁) ?_
  have hval := ComputableInPolyTime.listGetD_binary
    (encIn := encPair encIn (encPair encNat encBool)) (encA := encOption encBool)
    (encL := encList (encOption encBool)) (i := fun p ↦ p.2.1) none
    ((computableInPolyTime_kleeneEval (computableInPolyTime_claimInputs' hn hcl₂)
      (computableInPolyTime_overrideGates' hn hg hcl₂)).comp
      (ComputableInPolyTime.fst _ _)) (by fun_prop)
  polytime

private theorem computableInPolyTime_topClaimsValid (d : ℕ) {n o : γ → ℕ}
    {gates : γ → List (Op × List ℕ)} {cl : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (ho : ComputableInPolyTime o encIn encNat)
    (hcl : ComputableInPolyTime cl encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ topClaimsValid d (n a) (gates a) (o a) (cl a)) encIn encBool := by
  unfold topClaimsValid
  have hval := ComputableInPolyTime.listGetD_binary (encA := encOption encBool)
    (encL := encList (encOption encBool)) none
    (computableInPolyTime_kleeneEval (computableInPolyTime_claimInputs' hn hcl)
      (computableInPolyTime_overrideGates' hn hg hcl)) ho
  refine ComputableInPolyTime.bool_and' (by polytime)
    (ComputableInPolyTime.allWithInput (WeftOne.computableInPolyTime_checks hn hg hcl) ?_)
  have hlen : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) ↦ n p.1 + (gates p.1).length)
      (encPair encIn (encPair encNat encBool)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hlt : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) ↦ decide (p.2.1 < n p.1 + (gates p.1).length))
      (encPair encIn (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) hlen
  have hcw : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) ↦ decide ((cappedWefts (n p.1) (gates p.1)).getD p.2.1 2 ≤ 1))
      (encPair encIn (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 2
        ((computableInPolyTime_cappedWefts hn hg).comp (by fun_prop)) (by fun_prop))
      (by fun_prop)
  have hcd : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) ↦
        decide ((cappedDepths d (n p.1) (gates p.1)).getD p.2.1 (d + 1) ≤ d))
      (encPair encIn (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) (d + 1)
        ((computableInPolyTime_cappedDepths d hn hg).comp (by fun_prop)) (by fun_prop))
      (by fun_prop)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt hcw) hcd

private theorem computableInPolyTime_smallCertValid (d : ℕ) {n : γ → ℕ}
    {gates : γ → List (Op × List ℕ)} {cl : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hcl : ComputableInPolyTime cl encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ smallCertValid d (n a) (gates a) (cl a)) encIn encBool := by
  unfold smallCertValid
  refine ComputableInPolyTime.allWithInput (WeftOne.computableInPolyTime_checks hn hg hcl) ?_
  exact ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) (d + 1)
      ((computableInPolyTime_smallDepths' d hn hg).comp (by fun_prop)) (by fun_prop))
    (by fun_prop)

private theorem computableInPolyTime_topCerts (d : ℕ) {n o : γ → ℕ}
    {gates : γ → List (Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime (fun a ↦ topCerts d (n a) (gates a) (o a)) encIn
      (encList (encList (encPair encUnary encBool))) := by
  have hU : ComputableInPolyTime (fun a ↦ claimUniverse (n a) (gates a).length) encIn
      (encList (encPair encUnary encBool)) := by
    unfold claimUniverse; fun_prop
  have hL := ComputableInPolyTime.listsUpTo hU (2 ^ d)
  unfold topCerts
  refine ComputableInPolyTime.filterWithInput hL ?_
  exact computableInPolyTime_topClaimsValid d (hn.comp (by fun_prop))
    (hg.comp (by fun_prop)) (ho.comp (by fun_prop)) (by fun_prop)

private theorem computableInPolyTime_smallCerts (d : ℕ) {n : γ → ℕ}
    {gates : γ → List (Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun a ↦ smallCerts d (n a) (gates a)) encIn
      (encList (encList (encPair encUnary encBool))) := by
  have hU : ComputableInPolyTime (fun a ↦ claimUniverse (n a) (gates a).length) encIn
      (encList (encPair encUnary encBool)) := by
    unfold claimUniverse; fun_prop
  have hL := ComputableInPolyTime.listsUpTo hU (2 ^ d)
  unfold smallCerts
  refine ComputableInPolyTime.filterWithInput hL ?_
  exact computableInPolyTime_smallCertValid d (hn.comp (by fun_prop))
    (hg.comp (by fun_prop)) (by fun_prop)

private theorem computableInPolyTime_indexLists' (d : ℕ) {kk : γ → ℕ}
    (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a ↦ indexLists d (kk a)) encIn (encList (encList encUnary)) :=
  ComputableInPolyTime.listsUpTo (by fun_prop) _

private theorem computableInPolyTime_selfConsistentBrackets (d : ℕ) {n kk : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a ↦ selfConsistentBrackets d (n a) (kk a)) encIn
      (encList (encList (encPair encUnary encUnary))) := by
  have hp : ComputableInPolyTime (fun a ↦ pairs (n a) (kk a)) encIn
      (encList (encPair encUnary encUnary)) := by
    unfold pairs; fun_prop
  have hb := ComputableInPolyTime.listsUpTo hp (2 ^ (d + 1))
  unfold selfConsistentBrackets brackets
  exact ComputableInPolyTime.filterWithInput hb (by fun_prop)

private theorem computableInPolyTime_monoPairs {n kk : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a ↦ monoPairs (n a) (kk a)) encIn
      (encList (encPair encUnary encUnary)) := by
  unfold monoPairs; polytime

private theorem computableInPolyTime_agreeTuples (d : ℕ) {n kk : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a ↦ agreeTuples d (n a) (kk a)) encIn
      (encList (encPair (encPair (encList encUnary) encUnary) (encPair encUnary encUnary))) := by
  have hI := computableInPolyTime_indexLists' d hkk
  unfold agreeTuples
  polytime

private theorem computableInPolyTime_scGround (d : ℕ) {n kk : γ → ℕ}
    {gates : γ → List (Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun a ↦ scGround d (n a) (kk a) (gates a)) encIn (encList encNat) := by
  have hI := computableInPolyTime_indexLists' d hkk
  have hM := computableInPolyTime_monoPairs hn hkk
  have hA := computableInPolyTime_agreeTuples d hn hkk
  have hS := computableInPolyTime_smallCerts d hn hg
  unfold scGround
  refine ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (.const [tag0 0]) ?_) ?_) ?_) ?_
  · refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx _).comp hI) ?_
    exact computableInPolyTime_tag0 (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  · refine ComputableInPolyTime.mapWithInput hM ?_
    exact computableInPolyTime_tag1 (computableInPolyTime_szudzik'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  · refine ComputableInPolyTime.mapWithInput hA ?_
    exact computableInPolyTime_tag2 (computableInPolyTime_szudzik'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (computableInPolyTime_szudzik'
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))))
  · refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx _).comp hS) ?_
    exact computableInPolyTime_tag3 (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))

private theorem computableInPolyTime_certSet (d : ℕ) {n : γ → ℕ}
    {gates : γ → List (Op × List ℕ)} {cl₁ : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hcl : ComputableInPolyTime cl₁ encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ certSet d (n a) (gates a) (cl₁ a)) encIn (encList encNat) := by
  have hS := computableInPolyTime_smallCerts d hn hg
  unfold certSet
  refine ComputableInPolyTime.listAppend' (.const [tag0 0]) ?_
  have hflt : ComputableInPolyTime
      (fun a ↦ (smallCerts d (n a) (gates a)).zipIdx.filter
        fun p ↦ !needsRefute (n a) (gates a) (cl₁ a) p.1)
      encIn (encList (encPair (encList (encPair encUnary encBool)) encUnary)) :=
    ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.zipIdx _).comp hS) (by polytime)
  refine ComputableInPolyTime.mapWithInput hflt ?_
  exact computableInPolyTime_tag3 (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))

private theorem computableInPolyTime_bracketSet (d : ℕ) {n kk : γ → ℕ}
    {gates : γ → List (Op × List ℕ)} {P : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun a ↦ bracketSet d (n a) (kk a) (gates a) (P a)) encIn
      (encList encNat) := by
  have hI := computableInPolyTime_indexLists' d hkk
  have hM := computableInPolyTime_monoPairs hn hkk
  have hA := computableInPolyTime_agreeTuples d hn hkk
  have hS := computableInPolyTime_smallCerts d hn hg
  unfold bracketSet
  refine ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' ?_ ?_) ?_) ?_
  · have hflt : ComputableInPolyTime
        (fun a ↦ (indexLists d (kk a)).zipIdx.filter fun p ↦ decide (p.1 = (P a).map Prod.fst))
        encIn (encList (encPair (encList encUnary) encUnary)) :=
      ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.zipIdx _).comp hI) (by polytime)
    refine ComputableInPolyTime.mapWithInput hflt ?_
    exact computableInPolyTime_tag0 (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  · have hflt : ComputableInPolyTime
        (fun a ↦ (monoPairs (n a) (kk a)).filter (bracketCoversMono (P a)))
        encIn (encList (encPair encUnary encUnary)) := by
      refine ComputableInPolyTime.filterWithInput hM ?_
      unfold bracketCoversMono
      polytime
    refine ComputableInPolyTime.mapWithInput hflt ?_
    exact computableInPolyTime_tag1 (computableInPolyTime_szudzik'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  · have hflt : ComputableInPolyTime
        (fun a ↦ (agreeTuples d (n a) (kk a)).filter (bracketCoversAgree (P a)))
        encIn (encList (encPair (encPair (encList encUnary) encUnary)
          (encPair encUnary encUnary))) := by
      refine ComputableInPolyTime.filterWithInput hA ?_
      unfold bracketCoversAgree
      polytime
    refine ComputableInPolyTime.mapWithInput hflt ?_
    exact computableInPolyTime_tag2 (computableInPolyTime_szudzik'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (computableInPolyTime_szudzik'
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))))
  · have hflt : ComputableInPolyTime
        (fun a ↦ (smallCerts d (n a) (gates a)).zipIdx.filter
          fun p ↦ refutes (n a) (kk a) (gates a) p.1 (P a))
        encIn (encList (encPair (encList (encPair encUnary encBool)) encUnary)) :=
      ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.zipIdx _).comp hS) (by polytime)
    refine ComputableInPolyTime.mapWithInput hflt ?_
    exact computableInPolyTime_tag3 (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))

/-- The reduction `wcs2ToSetCover d` is computable in polynomial time for every fixed depth `d`. -/
theorem computableInPolyTime_wcs2ToSetCover (d : ℕ) :
    ComputableInPolyTime (wcs2ToSetCover d) (encWCS 2 d) encSetCover := by
  have hwc := encWCS_circuit_polyTime (t := 2) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hg := WeftCircuit.computableInPolyTime_gates hwc
  have houts := WeftCircuit.computableInPolyTime_outputs hwc
  have ho : ComputableInPolyTime
      (fun x : WCSInstance 2 d ↦ x.circuit.toCircuit.2.code.2.getD 0 0) (encWCS 2 d) encNat := by
    fun_prop
  have hk := encWCS_weight_polyTime (t := 2) (d := d) .id'
  have hkk : ComputableInPolyTime
      (fun x : WCSInstance 2 d ↦ min (x.circuit.toCircuit.1 + 1) x.weight)
      (encWCS 2 d) encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x : WCSInstance 2 d ↦ decide (x.circuit.toCircuit.1 < x.weight))
      (encWCS 2 d) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hk
  have hsys : ComputableInPolyTime
      (fun x : WCSInstance 2 d ↦
        scSystem d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) x.weight)
      (encWCS 2 d) encSetSystem := by
    unfold scSystem
    refine ComputableInPolyTime.ite' hcond (.const ({ ground := [0], sets := [] } : SetSystem)) ?_
    refine computableInPolyTime_setSystemMk (computableInPolyTime_scGround d hn hkk hg) ?_
    refine ComputableInPolyTime.listAppend' ?_ ?_
    · refine ComputableInPolyTime.mapWithInput (computableInPolyTime_topCerts d hn hg ho) ?_
      exact computableInPolyTime_certSet d (hn.comp (by fun_prop)) (hg.comp (by fun_prop))
        (by fun_prop)
    · refine ComputableInPolyTime.mapWithInput
        (computableInPolyTime_selfConsistentBrackets d hn hkk) ?_
      exact computableInPolyTime_bracketSet d (hn.comp (by fun_prop)) (hkk.comp (by fun_prop))
        (hg.comp (by fun_prop)) (by fun_prop)
  have hbd : ComputableInPolyTime
      (fun x : WCSInstance 2 d ↦ scBound d x.circuit.toCircuit.1 x.weight)
      (encWCS 2 d) encNat := by
    unfold scBound
    refine ComputableInPolyTime.ite' hcond (.const 0) ?_
    have hI := computableInPolyTime_indexLists' d hkk
    exact ComputableInPolyTime.unary_to_binary.comp (by polytime)
  exact hsys.prod hbd

end PolyTime

end Papers.arxiv_2305_17598.W2SetCover
