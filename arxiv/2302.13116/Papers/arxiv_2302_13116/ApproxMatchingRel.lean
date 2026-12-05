module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.PigeonHeight
public import Papers.arxiv_2302_13116.LowerBoundsBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Approximate Matching Relations (Section 5.3)

This module formalizes Proposition `ptn:Approximate_matching_length-sync` (`longversion.tex:4376`)
and Remark `remark up` (`longversion.tex:4649`) of *"The $\mathsf{AC}^0$-Complexity Of Visibly
Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* `ApproxPredSpec`: abstract specification of a family of 4-ary predicates $\pi_e(x, x', y', y)$
  for $\varphi_L(L)$-reachable $e \in O_L$ (instantiated both by the $\mathrm{FO}_\Sigma[+]$
  formulas of `synchronous_element_matching` and by exact oracle predicates $\pi_e^{\mathrm{exact}}$
  in the intermediate case).
* `approxRel`, `approxRelUp`, `approxRelUp_isApproxMatching`: the semantic inductive construction
  of $\mu_d$ and $\mu_d^\uparrow$ proving that $\mu_{d_L}^\uparrow$ defines an approximate matching
  relative to $L$ whenever $L$ has nesting depth bounded by $d_L$ (`Remark remark up`).
* `approxMatching_of_lengthSynchronous`: Proposition `ptn:Approximate_matching_length-sync` — every
  length-synchronous VPL admits an $\mathrm{FO}_\Sigma[+]$-definable approximate matching.

## Main definitions

* `ApproxPredSpec`, `validChainShapes`, `openWMRel`, `kappaRel`, `chainRel`, `approxRel`,
  `approxRelUp`

## Main results

* `approxRelUp_isApproxMatching`: generic approximate matching theorem (`Remark remark up`)
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

/-! ### Generic semantic approximate matching (`Remark remark up`, `longversion.tex:4422–4665`) -/

/-- Specification for a family of 4-ary predicates `π e w i i' j' j` over a VPL `L`:
for every $\varphi_L(L)$-reachable `e ∈ O_L` and positions `i ≤ i' < j' ≤ j`,
(1) `π e w i i' j' j` implies `w[i..i'] ++ w[j'..j] ∈ Σ^△`, and
(2) `w[i..i'] ++ w[j'..j] ∈ Σ^△` with `Δ(w[i..i']) > 0` and `(w[i..i'], w[j'..j]) ∈ U_e` implies
`π e w i i' j' j`. -/
@[expose] def ApproxPredSpec {α : Type} {V : VPAlphabet α} {L : Language α}
    (π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop) : Prop :=
  ∀ (e : (syntacticExtAlgebra V L).O),
    IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e →
    ∀ (w : List α) (i i' j' j : Fin w.length),
      i.val ≤ i'.val → i'.val < j'.val → j'.val ≤ j.val →
      let u := (w.drop i.val).take (i'.val - i.val + 1)
      let v := (w.drop j'.val).take (j.val - j'.val + 1)
      (π e w i i' j' j → WellMatched V (u ++ v)) ∧
      (∀ hwm : WellMatched V (u ++ v),
        0 < heightDelta V u →
        (⟨u, v, hwm⟩ : Context V) ∈ stabCtx (syntacticHom V L) e →
        π e w i i' j' j)

/-- All nonempty lists `ds : List ℕ` with `(ds.length - 1) + (ds.map (· + 1)).sum ≤ budget`. -/
def validChainShapes : ℕ → List (List ℕ)
  | 0 => []
  | b + 1 =>
    let singletons := (List.range (b + 1)).map fun m => [m]
    let conses := (List.range b).flatMap fun m =>
      (validChainShapes (b - 1 - m)).map fun rest => m :: rest
    singletons ++ conses

theorem mem_validChainShapes_iff : ∀ (b : ℕ) (ds : List ℕ),
    ds ∈ validChainShapes b ↔ ds ≠ [] ∧ (ds.length - 1) + (ds.map (· + 1)).sum ≤ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero =>
      intro ds
      simp only [validChainShapes, List.not_mem_nil, false_iff, not_and, not_le]
      intro hne
      cases ds with
      | nil => exact absurd rfl hne
      | cons m rest => simp
    | succ b =>
      intro ds
      simp only [validChainShapes, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
      constructor
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rest, hrest, rfl⟩)
        · exact ⟨by simp, by simp; omega⟩
        · have hsub := (ih (b - 1 - m) (by omega) rest).mp hrest
          refine ⟨by simp, ?_⟩
          cases rest with
          | nil => exact absurd rfl hsub.1
          | cons m' rest' => simp at hsub ⊢; omega
      · rintro ⟨hne, hsum⟩
        cases ds with
        | nil => exact absurd rfl hne
        | cons m rest =>
          cases rest with
          | nil =>
            left
            refine ⟨m, ?_, rfl⟩
            simp at hsum; omega
          | cons m' rest' =>
            right
            simp only [List.length_cons, List.map_cons, List.sum_cons] at hsum
            have hm_lt : m < b := by omega
            refine ⟨m, hm_lt, m' :: rest', ?_, rfl⟩
            refine (ih (b - 1 - m) (by omega) (m' :: rest')).mpr ⟨by simp, ?_⟩
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega

/-- Strict interior relation `OpenWMRel R a b`: either `a + 1 = b` (empty interior) or
`R (a + 1) (b - 1)` holds. -/
@[expose] def openWMRel {ℓ : ℕ} (R : Fin ℓ → Fin ℓ → Prop) (a b : Fin ℓ) : Prop :=
  a.val + 1 = b.val ∨
    ∃ a' b' : Fin ℓ, a'.val = a.val + 1 ∧ b'.val + 1 = b.val ∧ R a' b'

theorem openWMRel_iff {ℓ : ℕ} (R : Fin ℓ → Fin ℓ → Prop) (a b : Fin ℓ) :
    openWMRel R a b ↔
      a.val + 1 = b.val ∨
        ∃ a' b' : Fin ℓ, a'.val = a.val + 1 ∧ b'.val + 1 = b.val ∧ R a' b' := Iff.rfl

/-- Semantic $\kappa_{m+1}(x, x', y', y)$: `m + 1` nested call-return pairs whose hills satisfy
`openWMRel R`. -/
@[expose] def kappaRel {α : Type*} (V : VPAlphabet α) (w : List α)
    (R : Fin w.length → Fin w.length → Prop) :
    ℕ → Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop
  | 0, x, x', y', y =>
      x = x' ∧ y' = y ∧ x.val < y.val ∧ V.IsCall w[x] ∧ V.IsRet w[y]
  | m + 1, x, x', y', y =>
      V.IsCall w[x] ∧ V.IsRet w[y] ∧
      ∃ x₁ y₁ : Fin w.length,
        x.val < x₁.val ∧ y₁.val < y.val ∧
        openWMRel R x x₁ ∧ openWMRel R y₁ y ∧
        kappaRel V w R m x₁ x' y' y₁

theorem kappaRel_zero {α : Type*} (V : VPAlphabet α) (w : List α)
    (R : Fin w.length → Fin w.length → Prop) (x x' y' y : Fin w.length) :
    kappaRel V w R 0 x x' y' y ↔
      x = x' ∧ y' = y ∧ x.val < y.val ∧ V.IsCall w[x] ∧ V.IsRet w[y] := Iff.rfl

theorem kappaRel_succ {α : Type*} (V : VPAlphabet α) (w : List α)
    (R : Fin w.length → Fin w.length → Prop) (m : ℕ) (x x' y' y : Fin w.length) :
    kappaRel V w R (m + 1) x x' y' y ↔
      V.IsCall w[x] ∧ V.IsRet w[y] ∧
      ∃ x₁ y₁ : Fin w.length,
        x.val < x₁.val ∧ y₁.val < y.val ∧
        openWMRel R x x₁ ∧ openWMRel R y₁ y ∧
        kappaRel V w R m x₁ x' y' y₁ := Iff.rfl

/-- Semantic chain relation corresponding to a shape `ds : List ℕ` (stitching `kappaRel` blocks
and `π e` repetitive gaps around an inner `openWMRel R`). -/
@[expose] def chainRel {α : Type} (V : VPAlphabet α) (L : Language α)
    (π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop)
    (w : List α) (R : Fin w.length → Fin w.length → Prop) :
    List ℕ → Fin w.length → Fin w.length → Prop
  | [], _, _ => False
  | [m], x, y =>
      ∃ x' y' : Fin w.length, kappaRel V w R m x x' y' y ∧ openWMRel R x' y'
  | m :: m' :: rest, x, y =>
      ∃ x' x₁ y₁ y' : Fin w.length,
        kappaRel V w R m x x' y' y ∧
        x'.val < x₁.val ∧ y₁.val < y'.val ∧
        (∃ e : (syntacticExtAlgebra V L).O,
          IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧
          ∃ a b : Fin w.length, a.val = x'.val + 1 ∧ b.val + 1 = y'.val ∧ π e w a x₁ y₁ b) ∧
        chainRel V L π w R (m' :: rest) x₁ y₁

@[simp] theorem chainRel_nil {α : Type} (V : VPAlphabet α) (L : Language α) (π w R x y) :
    chainRel V L π w R [] x y ↔ False := Iff.rfl

theorem chainRel_singleton {α : Type} (V : VPAlphabet α) (L : Language α) (π w R m x y) :
    chainRel V L π w R [m] x y ↔
      ∃ x' y' : Fin w.length, kappaRel V w R m x x' y' y ∧ openWMRel R x' y' := Iff.rfl

theorem chainRel_cons_cons {α : Type} (V : VPAlphabet α) (L : Language α) (π w R m m' rest x y) :
    chainRel V L π w R (m :: m' :: rest) x y ↔
      ∃ x' x₁ y₁ y' : Fin w.length,
        kappaRel V w R m x x' y' y ∧
        x'.val < x₁.val ∧ y₁.val < y'.val ∧
        (∃ e : (syntacticExtAlgebra V L).O,
          IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧
          ∃ a b : Fin w.length, a.val = x'.val + 1 ∧ b.val + 1 = y'.val ∧ π e w a x₁ y₁ b) ∧
        chainRel V L π w R (m' :: rest) x₁ y₁ := Iff.rfl

mutual
  /-- Semantic $\mu_d(x, y)$ (`longversion.tex:4460, 4467`, with the bound `x ≤ z' ≤ y`). -/
  @[expose] def approxRel {α : Type} (V : VPAlphabet α) (L : Language α) (budget : ℕ)
      (π : (syntacticExtAlgebra V L).O → (w : List α) →
        Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop)
      (w : List α) : ℕ → Fin w.length → Fin w.length → Prop
    | 0, x, y =>
        x.val ≤ y.val ∧ ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z]
    | d + 1, x, y =>
        x.val ≤ y.val ∧
        ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          V.IsInt w[z] ∨
          ∃ z' : Fin w.length, x.val ≤ z'.val ∧ z'.val ≤ y.val ∧
            ((V.IsCall w[z] ∧ V.IsRet w[z'] ∧ approxRelUp V L budget π w (d + 1) z z') ∨
             (V.IsCall w[z'] ∧ V.IsRet w[z] ∧ approxRelUp V L budget π w (d + 1) z' z))

  /-- Semantic $\mu_d^\uparrow(x, y)$ (`longversion.tex:4460, 4630`). -/
  @[expose] def approxRelUp {α : Type} (V : VPAlphabet α) (L : Language α) (budget : ℕ)
      (π : (syntacticExtAlgebra V L).O → (w : List α) →
        Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop)
      (w : List α) : ℕ → Fin w.length → Fin w.length → Prop
    | 0, _, _ => False
    | d + 1, x, y =>
        ∃ ds ∈ validChainShapes budget,
          chainRel V L π w (approxRel V L budget π w d) ds x y
end

/-! ### Soundness of `approxRel` and `approxRelUp` -/

private theorem slice_concat {α : Type*} (w : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    (w.drop a).take (c - a) = (w.drop a).take (b - a) ++ (w.drop b).take (c - b) := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
  simp only [List.length_take, List.length_drop] at ht₁
  rw [List.getElem_take, List.getElem_drop]
  by_cases hlt : t < b - a
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop]
    congr 1; omega

private theorem slice_single {α : Type*} (w : List α) {i : ℕ} (hi : i < w.length) :
    (w.drop i).take 1 = [w[i]'hi] := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
  have ht0 : t = 0 := by simp at ht₂; omega
  subst ht0; simp

private theorem wellMatched_context_insert {α : Type*} {V : VPAlphabet α} {u z v : List α}
    (huv : WellMatched V (u ++ v)) (hz : WellMatched V z) :
    WellMatched V (u ++ z ++ v) := by
  have := (Context.apply ⟨u, v, huv⟩ ⟨z, hz⟩).prop
  simpa [Context.apply_val, List.append_assoc] using this

private theorem openWMRel_wellMatched {α : Type*} {V : VPAlphabet α} {w : List α}
    {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length, R a b →
      a.val ≤ b.val ∧ WellMatched V ((w.drop a.val).take (b.val - a.val + 1)))
    {a b : Fin w.length} (h : openWMRel R a b) :
    a.val < b.val ∧ WellMatched V ((w.drop (a.val + 1)).take (b.val - a.val - 1)) := by
  rcases h with h1 | ⟨a', b', ha', hb', hRab⟩
  · refine ⟨by omega, ?_⟩
    rw [show b.val - a.val - 1 = 0 by omega, List.take_zero]
    exact .nil
  · obtain ⟨hle, hwm⟩ := hR a' b' hRab
    refine ⟨by omega, ?_⟩
    rw [← ha', show b.val - a.val - 1 = b'.val - a'.val + 1 by omega]
    exact hwm

private theorem slice_wrap_eq {α : Type*} (w : List α) {i j : Fin w.length} (hij : i.val < j.val) :
    (w.drop i.val).take (j.val - i.val + 1) =
      [w[i]] ++ (w.drop (i.val + 1)).take (j.val - i.val - 1) ++ [w[j]] := by
  have h1 := slice_concat w (a := i.val) (b := j.val) (c := j.val + 1)
    (le_of_lt hij) (Nat.le_succ _) j.isLt
  have h2 := slice_concat w (a := i.val) (b := i.val + 1) (c := j.val)
    (Nat.le_succ _) hij (le_of_lt j.isLt)
  rw [show j.val + 1 - j.val = 1 by omega, slice_single w j.isLt] at h1
  rw [show i.val + 1 - i.val = 1 by omega, slice_single w i.isLt] at h2
  rw [show j.val - (i.val + 1) = j.val - i.val - 1 by omega] at h2
  rw [show j.val - i.val + 1 = j.val + 1 - i.val by omega, h1, h2]
  rfl

private theorem kappaRel_sound {α : Type*} {V : VPAlphabet α} {w : List α}
    {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length, R a b →
      a.val ≤ b.val ∧ WellMatched V ((w.drop a.val).take (b.val - a.val + 1)))
    {m : ℕ} {x x' y' y : Fin w.length} (hk : kappaRel V w R m x x' y' y) :
    x.val ≤ x'.val ∧ x'.val < y'.val ∧ y'.val ≤ y.val ∧
      V.IsCall w[x] ∧ V.IsRet w[y] ∧
      WellMatched V ((w.drop (x.val + 1)).take (x'.val - x.val) ++
        (w.drop y'.val).take (y.val - y'.val)) := by
  induction m generalizing x y with
  | zero =>
    obtain ⟨rfl, rfl, hlt, hx, hy⟩ := hk
    refine ⟨le_rfl, hlt, le_rfl, hx, hy, ?_⟩
    simp only [Nat.sub_self, List.take_zero, List.append_nil]
    exact .nil
  | succ m ih =>
    obtain ⟨hx, hy, x₁, y₁, hxlt, hylt, hopenL, hopenR, hk'⟩ := hk
    obtain ⟨_, hwmL⟩ := openWMRel_wellMatched hR hopenL
    obtain ⟨_, hwmR⟩ := openWMRel_wellMatched hR hopenR
    obtain ⟨hx1, hx'y', hy1, hx1c, hy1r, hwmMid⟩ := ih hk'
    have hspL : (w.drop (x.val + 1)).take (x'.val - x.val) =
        (w.drop (x.val + 1)).take (x₁.val - x.val - 1) ++ [w[x₁]] ++
          (w.drop (x₁.val + 1)).take (x'.val - x₁.val) := by
      have h1 := slice_concat w (a := x.val + 1) (b := x₁.val + 1) (c := x'.val + 1)
        (by omega) (by omega) x'.isLt
      have h2 := slice_concat w (a := x.val + 1) (b := x₁.val) (c := x₁.val + 1)
        (by omega) (by omega) x₁.isLt
      rw [show x₁.val + 1 - x₁.val = 1 by omega, slice_single w x₁.isLt,
        show x₁.val - (x.val + 1) = x₁.val - x.val - 1 by omega] at h2
      rw [show x'.val + 1 - (x₁.val + 1) = x'.val - x₁.val by omega] at h1
      rw [show x'.val - x.val = x'.val + 1 - (x.val + 1) by omega, h1, h2]
      rfl
    have hspR : (w.drop y'.val).take (y.val - y'.val) =
        (w.drop y'.val).take (y₁.val - y'.val) ++ [w[y₁]] ++
          (w.drop (y₁.val + 1)).take (y.val - y₁.val - 1) := by
      have h1 := slice_concat w (a := y'.val) (b := y₁.val + 1) (c := y.val)
        (by omega) (by omega) (le_of_lt y.isLt)
      have h2 := slice_concat w (a := y'.val) (b := y₁.val) (c := y₁.val + 1)
        (by omega) (by omega) y₁.isLt
      rw [show y₁.val + 1 - y₁.val = 1 by omega, slice_single w y₁.isLt] at h2
      rw [show y.val - (y₁.val + 1) = y.val - y₁.val - 1 by omega] at h1
      rw [h1, h2]
      rfl
    refine ⟨by omega, hx'y', by omega, hx, hy, ?_⟩
    rw [hspL, hspR]
    have hwrap : WellMatched V ([w[x₁]] ++
        ((w.drop (x₁.val + 1)).take (x'.val - x₁.val) ++ (w.drop y'.val).take (y₁.val - y'.val)) ++
        [w[y₁]]) := .wrap hx1c hy1r hwmMid
    have htot := WellMatched.append hwmL (WellMatched.append hwrap hwmR)
    simpa [List.append_assoc] using htot

private theorem chainRel_sound {α : Type} {V : VPAlphabet α} {L : Language α}
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    (hπ : ApproxPredSpec π) {w : List α} {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length, R a b →
      a.val ≤ b.val ∧ WellMatched V ((w.drop a.val).take (b.val - a.val + 1)))
    {ds : List ℕ} {x y : Fin w.length} (hch : chainRel V L π w R ds x y) :
    matchingRel V w x y := by
  induction ds generalizing x y with
  | nil => exact False.elim hch
  | cons m rest ih =>
    cases rest with
    | nil =>
      obtain ⟨x', y', hk, hopen⟩ := hch
      obtain ⟨hxx', hx'y', hy'y, hxc, hyr, hwmK⟩ := kappaRel_sound hR hk
      obtain ⟨_, hwmIn⟩ := openWMRel_wellMatched hR hopen
      have hsp : (w.drop (x.val + 1)).take (y.val - x.val - 1) =
          (w.drop (x.val + 1)).take (x'.val - x.val) ++
            (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) ++
            (w.drop y'.val).take (y.val - y'.val) := by
        have h1 := slice_concat w (a := x.val + 1) (b := y'.val) (c := y.val)
          (by omega) (by omega) (le_of_lt y.isLt)
        have h2 := slice_concat w (a := x.val + 1) (b := x'.val + 1) (c := y'.val)
          (by omega) (by omega) (le_of_lt y'.isLt)
        rw [show y.val - x.val - 1 = y.val - (x.val + 1) by omega,
          show x'.val - x.val = x'.val + 1 - (x.val + 1) by omega,
          show y'.val - x'.val - 1 = y'.val - (x'.val + 1) by omega, h1, h2]
      refine ⟨by omega, hxc, hyr, ?_⟩
      rw [hsp]
      exact wellMatched_context_insert hwmK hwmIn
    | cons m' rest' =>
      obtain ⟨x', x₁, y₁, y', hk, hx'x1, hy1y', ⟨e, hreach, a, b, ha, hb, hπe⟩, hch'⟩ := hch
      obtain ⟨hxx', hx'y', hy'y, hxc, hyr, hwmK⟩ := kappaRel_sound hR hk
      have hm1 := ih hch'
      have hx1y1 : x₁.val < y₁.val := hm1.1
      have hwmInner := hm1.2.2.2
      have hwmGap : WellMatched V ((w.drop (x'.val + 1)).take (x₁.val - x'.val) ++
          (w.drop y₁.val).take (y'.val - y₁.val)) := by
        have h1 := (hπ e hreach w a x₁ y₁ b (by omega) hx1y1 (by omega)).1 hπe
        rw [ha, show x₁.val - (x'.val + 1) + 1 = x₁.val - x'.val by omega,
          show b.val - y₁.val + 1 = y'.val - y₁.val by omega] at h1
        exact h1
      have hwmMid : WellMatched V ((w.drop (x'.val + 1)).take (y'.val - x'.val - 1)) := by
        have hsp1 : (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) =
            (w.drop (x'.val + 1)).take (x₁.val - x'.val) ++
              (w.drop (x₁.val + 1)).take (y₁.val - x₁.val - 1) ++
              (w.drop y₁.val).take (y'.val - y₁.val) := by
          have h1 := slice_concat w (a := x'.val + 1) (b := y₁.val) (c := y'.val)
            (by omega) (by omega) (le_of_lt y'.isLt)
          have h2 := slice_concat w (a := x'.val + 1) (b := x₁.val + 1) (c := y₁.val)
            (by omega) (by omega) (le_of_lt y₁.isLt)
          rw [show y'.val - x'.val - 1 = y'.val - (x'.val + 1) by omega,
            show x₁.val - x'.val = x₁.val + 1 - (x'.val + 1) by omega,
            show y₁.val - x₁.val - 1 = y₁.val - (x₁.val + 1) by omega, h1, h2]
        rw [hsp1]
        exact wellMatched_context_insert hwmGap hwmInner
      have hsp : (w.drop (x.val + 1)).take (y.val - x.val - 1) =
          (w.drop (x.val + 1)).take (x'.val - x.val) ++
            (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) ++
            (w.drop y'.val).take (y.val - y'.val) := by
        have h1 := slice_concat w (a := x.val + 1) (b := y'.val) (c := y.val)
          (by omega) (by omega) (le_of_lt y.isLt)
        have h2 := slice_concat w (a := x.val + 1) (b := x'.val + 1) (c := y'.val)
          (by omega) (by omega) (le_of_lt y'.isLt)
        rw [show y.val - x.val - 1 = y.val - (x.val + 1) by omega,
          show x'.val - x.val = x'.val + 1 - (x.val + 1) by omega,
          show y'.val - x'.val - 1 = y'.val - (x'.val + 1) by omega, h1, h2]
      refine ⟨by omega, hxc, hyr, ?_⟩
      rw [hsp]
      exact wellMatched_context_insert hwmK hwmMid

private theorem approxRel_sound_aux {α : Type} {V : VPAlphabet α} {L : Language α} {budget : ℕ}
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    (hπ : ApproxPredSpec π) (w : List α) (d : ℕ) :
    (∀ x y : Fin w.length, approxRelUp V L budget π w d x y → matchingRel V w x y) ∧
    (∀ x y : Fin w.length, approxRel V L budget π w d x y →
      x.val ≤ y.val ∧ WellMatched V ((w.drop x.val).take (y.val - x.val + 1))) := by
  induction d with
  | zero =>
    constructor
    · intro x y h; rw [approxRelUp] at h; exact False.elim h
    · intro x y h
      rw [approxRel] at h
      obtain ⟨hle, hall⟩ := h
      refine ⟨hle, ?_⟩
      have hlen : ((w.drop x.val).take (y.val - x.val + 1)).length = y.val - x.val + 1 := by
        have := y.isLt; simp; omega
      have hall_int : ∀ c ∈ (w.drop x.val).take (y.val - x.val + 1), V.IsInt c := by
        intro c hc
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
        rw [List.getElem_take, List.getElem_drop]
        exact hall ⟨x.val + t, by have := y.isLt; omega⟩ (by dsimp only; omega)
          (by dsimp only; omega)
      have hwm_int : ∀ l : List α, (∀ c ∈ l, V.IsInt c) → WellMatched V l := by
        intro l
        induction l with
        | nil => intro _; exact .nil
        | cons c rest ihl =>
          intro hc
          exact WellMatched.append (.int (hc c List.mem_cons_self))
            (ihl fun a ha => hc a (List.mem_cons_of_mem _ ha))
      exact hwm_int _ hall_int
  | succ d ih =>
    have hup : ∀ x y : Fin w.length, approxRelUp V L budget π w (d + 1) x y →
        matchingRel V w x y := by
      intro x y h
      rw [approxRelUp] at h
      obtain ⟨ds, _, hch⟩ := h
      exact chainRel_sound hπ ih.2 hch
    refine ⟨hup, fun x y h => ?_⟩
    rw [approxRel] at h
    obtain ⟨hle, hall⟩ := h
    refine ⟨hle, ?_⟩
    let u := (w.drop x.val).take (y.val - x.val + 1)
    have hulen : u.length = y.val - x.val + 1 := by have := y.isLt; simp [u]; omega
    rw [wellMatched_iff_matchingRel]
    have hslice_m : ∀ (a b : Fin w.length) (_ha : x.val ≤ a.val) (_hb : b.val ≤ y.val)
        (hm : matchingRel V w a b),
        matchingRel V u ⟨a.val - x.val, by rw [hulen]; have := hm.1; omega⟩
          ⟨b.val - x.val, by rw [hulen]; have := hm.1; omega⟩ := by
      intro a b ha hb hm
      have hu_eq : ∀ (k : Fin u.length), u[k] = w[x.val + k.val]'(by
          have := y.isLt; have hk := Nat.lt_of_lt_of_eq k.isLt hulen; omega) := by
        intro k; simp [u]
      refine ⟨by dsimp only; have := hm.1; omega, ?_, ?_, ?_⟩
      · rw [hu_eq]; simpa [show x.val + (a.val - x.val) = a.val by omega] using hm.2.1
      · rw [hu_eq]
        simpa [show x.val + (b.val - x.val) = b.val by have := hm.1; omega] using hm.2.2.1
      · have heq : (u.drop (a.val - x.val + 1)).take (b.val - x.val - (a.val - x.val) - 1) =
            (w.drop (a.val + 1)).take (b.val - a.val - 1) := by
          have := y.isLt; have := hm.1
          refine List.ext_getElem (by simp [u]; omega) fun t ht₁ ht₂ => ?_
          simp only [u, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [heq]; exact hm.2.2.2
    constructor
    · intro i hi
      have hi_lt : i.val < y.val - x.val + 1 := Nat.lt_of_lt_of_eq i.isLt hulen
      let zi : Fin w.length := ⟨x.val + i.val, by have := y.isLt; omega⟩
      have hzi_val : w[zi] = u[i] := by simp [zi, u]
      have hcall : V.IsCall w[zi] := by rwa [hzi_val]
      rcases hall zi (by dsimp only [zi]; omega)
          (by dsimp only [zi]; omega) with hint | ⟨z', hz'1, hz'2, hdisj⟩
      · change V.kind w[zi] = .call at hcall
        change V.kind w[zi] = .int at hint
        rw [hint] at hcall; cases hcall
      · rcases hdisj with ⟨_, _, hup'⟩ | ⟨_, hret, _⟩
        · have hm := hup zi z' hup'
          have hm' := hslice_m zi z' (by dsimp only [zi]; omega) hz'2 hm
          refine ⟨⟨z'.val - x.val, by rw [hulen]; omega⟩, ?_⟩
          convert hm' using 2; dsimp only [zi]; omega
        · change V.kind w[zi] = .call at hcall
          change V.kind w[zi] = .ret at hret
          rw [hret] at hcall; cases hcall
    · intro j hj
      have hj_lt : j.val < y.val - x.val + 1 := Nat.lt_of_lt_of_eq j.isLt hulen
      let zj : Fin w.length := ⟨x.val + j.val, by have := y.isLt; omega⟩
      have hzj_val : w[zj] = u[j] := by simp [zj, u]
      have hret : V.IsRet w[zj] := by rwa [hzj_val]
      rcases hall zj (by dsimp only [zj]; omega)
          (by dsimp only [zj]; omega) with hint | ⟨z', hz'1, hz'2, hdisj⟩
      · change V.kind w[zj] = .ret at hret
        change V.kind w[zj] = .int at hint
        rw [hint] at hret; cases hret
      · rcases hdisj with ⟨hcall, _, _⟩ | ⟨_, _, hup'⟩
        · change V.kind w[zj] = .ret at hret
          change V.kind w[zj] = .call at hcall
          rw [hcall] at hret; cases hret
        · have hm := hup z' zj hup'
          have hm' := hslice_m z' zj hz'1 (by dsimp only [zj]; omega) hm
          refine ⟨⟨z'.val - x.val, by rw [hulen]; omega⟩, ?_⟩
          convert hm' using 2; dsimp only [zj]; omega

/-! ### Completeness of `approxRel` and `approxRelUp` on `w ∈ L` -/

/-- For a `WordStair V` `s` embedded as an infix `w[i..j]` of `w`, compute the exact positions
`(iPos r, jPos r)` of the `r`-th call `a_r` and return `b_r` (`r < s.height`). -/
private def stairCallPos {α : Type*} {V : VPAlphabet α} : WordStair V → ℕ → ℕ
  | .base _ _, _ => 0
  | .step x _ _ _ _ _ _, 0 => x.val.length
  | .step x _ _ _ _ _ rest, r + 1 => x.val.length + 1 + stairCallPos rest r

private def stairRetPos {α : Type*} {V : VPAlphabet α} : WordStair V → ℕ → ℕ
  | .base _ _, _ => 0
  | .step x _ _ _ _ _ rest, 0 => x.val.length + 1 + rest.toWord.val.length
  | .step x _ _ _ _ _ rest, r + 1 => x.val.length + 1 + stairRetPos rest r

private theorem stairCallPos_lt_retPos {α : Type*} {V : VPAlphabet α} :
    ∀ (s : WordStair V) (r : ℕ), r < s.height → stairCallPos s r < stairRetPos s r
  | .base _ _, _, hr => by simp [WordStair.height] at hr
  | .step _ _ _ _ _ _ _, 0, _ => by simp [stairCallPos, stairRetPos]; omega
  | .step _ _ _ _ _ _ rest, r + 1, hr => by
      simp only [WordStair.height, stairCallPos, stairRetPos] at hr ⊢
      have := stairCallPos_lt_retPos rest r (by omega); omega

private theorem stairRetPos_lt_length {α : Type*} {V : VPAlphabet α} :
    ∀ (s : WordStair V) (r : ℕ), r < s.height → stairRetPos s r < s.toWord.val.length
  | .base _ _, _, hr => by simp [WordStair.height] at hr
  | .step _ _ _ _ _ _ _, 0, _ => by
      simp [stairRetPos, WordStair.toWord, Context.ofPair, Context.ofCallRet, Context.apply_val]
      omega
  | .step _ _ _ _ _ _ rest, r + 1, hr => by
      simp only [WordStair.height, stairRetPos, WordStair.toWord, Context.ofPair,
        Context.ofCallRet, Context.apply_val, List.length_append, List.length_singleton] at hr ⊢
      have := stairRetPos_lt_length rest r (by omega); omega

private theorem stair_positions_spec {α : Type*} {V : VPAlphabet α} (s : WordStair V) :
    (∀ r (hr : r < s.height),
      stairCallPos s r < stairRetPos s r ∧
      stairRetPos s r < s.toWord.val.length ∧
      V.IsCall (s.toWord.val[stairCallPos s r]'(lt_trans (stairCallPos_lt_retPos s r hr)
        (stairRetPos_lt_length s r hr))) ∧
      V.IsRet (s.toWord.val[stairRetPos s r]'(stairRetPos_lt_length s r hr)) ∧
      (s.prefixStair (r + 1)).toContext.left = s.toWord.val.take (stairCallPos s r + 1) ∧
      (s.prefixStair (r + 1)).toContext.right = s.toWord.val.drop (stairRetPos s r) ∧
      (s.suffix (r + 1)).toWord.val =
        (s.toWord.val.drop (stairCallPos s r + 1)).take (stairRetPos s r - stairCallPos s r - 1)) ∧
    (∀ r, r + 1 < s.height →
      stairCallPos s r < stairCallPos s (r + 1) ∧
      stairRetPos s (r + 1) < stairRetPos s r ∧
      (s.hillLeft (r + 1)).val =
        (s.toWord.val.drop (stairCallPos s r + 1)).take
          (stairCallPos s (r + 1) - stairCallPos s r - 1) ∧
      (s.hillRight (r + 1)).val =
        (s.toWord.val.drop (stairRetPos s (r + 1) + 1)).take
          (stairRetPos s r - stairRetPos s (r + 1) - 1)) := by
  induction s with
  | base _ _ =>
    exact ⟨fun r hr => by simp at hr,
      fun r hr => by simp at hr⟩
  | step x y a b ha hb rest ih =>
    have hto : (WordStair.step x y a b ha hb rest).toWord.val =
        x.val ++ [a] ++ rest.toWord.val ++ [b] ++ y.val := by
      simp [Context.apply_val,
        List.append_assoc]
    have hto2 : (WordStair.step x y a b ha hb rest).toWord.val =
        (x.val ++ [a]) ++ (rest.toWord.val ++ ([b] ++ y.val)) := by
      rw [hto]; simp only [List.append_assoc]
    have hlen_to : (WordStair.step x y a b ha hb rest).toWord.val.length =
        x.val.length + 1 + rest.toWord.val.length + 1 + y.val.length := by
      rw [hto]; simp [List.length_append]; omega
    have hget_eq : ∀ {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ} (hk : k < l₁.length),
        l₁[k]'hk = l₂[k]'(h ▸ hk) := fun {_ _} h {_} _ => by subst h; rfl
    have hget_mid : ∀ (l₁ l₂ : List α) (c : α) (hl : l₁.length < (l₁ ++ [c] ++ l₂).length),
        (l₁ ++ [c] ++ l₂)[l₁.length]'hl = c := fun l₁ l₂ c hl => by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
      simp
    constructor
    · intro r hr
      cases r with
      | zero =>
        refine ⟨by simp [stairCallPos, stairRetPos]; omega,
          by simp [stairRetPos]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · have hget : (WordStair.step x y a b ha hb rest).toWord.val[x.val.length]'(by
              rw [hlen_to]; omega) = a := by
            have h1 : (WordStair.step x y a b ha hb rest).toWord.val =
                x.val ++ [a] ++ (rest.toWord.val ++ [b] ++ y.val) := by
              rw [hto]; simp [List.append_assoc]
            rw [hget_eq h1]
            exact hget_mid x.val (rest.toWord.val ++ [b] ++ y.val) a _
          simpa [stairCallPos, hget] using ha
        · have hget : (WordStair.step x y a b ha hb rest).toWord.val[x.val.length + 1 +
              rest.toWord.val.length]'(by rw [hlen_to]; omega) = b := by
            have hlen1 : (x.val ++ [a] ++ rest.toWord.val).length =
                x.val.length + 1 + rest.toWord.val.length := by simp [List.length_append]; omega
            rw [hget_eq hto]
            have h1 := hget_mid (x.val ++ [a] ++ rest.toWord.val) y.val b (by simp)
            have hcongr : ∀ {xs : List α} {p q : ℕ} (h : p = q) (hp : p < xs.length),
                xs[p]'hp = xs[q]'(h ▸ hp) := fun h _ => by subst h; rfl
            exact (hcongr hlen1.symm _).trans h1
          dsimp only [stairRetPos]; convert hb using 1
        · simp only [WordStair.prefixStair_zero, WordStair.prefixStair_step_succ,
          StairFactorization.toContext_base, StairFactorization.toContext_step, Context.ofPair_left,
            Context.ofCallRet_left, Context.mul_left, stairCallPos]
          change x.val ++ [a] ++ [] = _
          rw [List.append_nil, hto2, List.take_left' (by simp [List.length_append])]
        · simp only [WordStair.prefixStair_zero, WordStair.prefixStair_step_succ,
          StairFactorization.toContext_base, StairFactorization.toContext_step,
            Context.ofPair_right,
            Context.ofCallRet_right, Context.mul_right, stairRetPos]
          change [] ++ ([b] ++ y.val) = _
          have hto3 : (WordStair.step x y a b ha hb rest).toWord.val =
              (x.val ++ [a] ++ rest.toWord.val) ++ ([b] ++ y.val) := by
            rw [hto]; simp only [List.append_assoc]
          rw [List.nil_append, hto3, List.drop_left' (by simp [List.length_append]; omega)]
        · simp only [WordStair.suffix_zero, WordStair.suffix_step_succ, stairCallPos, stairRetPos]
          rw [hto2, List.drop_left' (by simp [List.length_append]),
            show x.val.length + 1 + rest.toWord.val.length - x.val.length - 1 =
              rest.toWord.val.length by omega,
            List.take_left]
      | succ r =>
        have hr' : r < rest.height := by simp at hr; omega
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih.1 r hr'
        have hget_shift : ∀ k (hk : k < rest.toWord.val.length),
            (WordStair.step x y a b ha hb rest).toWord.val[x.val.length + 1 + k]'(by
              rw [hlen_to]; omega) = rest.toWord.val[k]'hk := by
          intro k hk
          rw [hget_eq hto2, List.getElem_append_right (by simp)]
          have hsub : x.val.length + 1 + k - (x.val ++ [a]).length = k := by simp
          have hcongr : ∀ {xs : List α} {p q : ℕ} (h : p = q) (hp : p < xs.length),
              xs[p]'hp = xs[q]'(h ▸ hp) := fun h _ => by subst h; rfl
          rw [hcongr hsub _, List.getElem_append_left hk]
        refine ⟨by simp [stairCallPos, stairRetPos]; omega,
          by simp [stairRetPos]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [stairCallPos, hget_shift (stairCallPos rest r) (by omega)] using h3
        · simpa only [stairRetPos, hget_shift (stairRetPos rest r) h2] using h4
        · simp only [WordStair.prefixStair_step_succ,
          StairFactorization.toContext_step, Context.ofPair_left,
            Context.ofCallRet_left, Context.mul_left, stairCallPos]
          conv_rhs =>
            rw [hto2, List.take_append,
              List.take_of_length_le (by simp [List.length_append]; omega),
              show x.val.length + 1 + stairCallPos rest r + 1 - (x.val ++ [a]).length =
                stairCallPos rest r + 1 by simp [List.length_append]; omega,
              List.take_append_of_le_length (by omega)]
          rw [h5, List.append_assoc]
        · simp only [WordStair.prefixStair_step_succ,
          StairFactorization.toContext_step,
            Context.ofPair_right,
            Context.ofCallRet_right, Context.mul_right, stairRetPos]
          conv_rhs =>
            rw [hto2, List.drop_append,
              List.drop_eq_nil_of_le (by simp [List.length_append]), List.nil_append,
              show x.val.length + 1 + stairRetPos rest r - (x.val ++ [a]).length =
                stairRetPos rest r by simp [List.length_append],
              List.drop_append_of_le_length (by omega)]
          rw [h6]
        · simp only [WordStair.suffix_step_succ, stairCallPos, stairRetPos]
          conv_rhs =>
            rw [hto2, List.drop_append,
              List.drop_eq_nil_of_le (by simp [List.length_append]; omega), List.nil_append,
              show x.val.length + 1 + stairCallPos rest r + 1 - (x.val ++ [a]).length =
                stairCallPos rest r + 1 by simp [List.length_append]; omega,
              List.drop_append_of_le_length (by omega),
              show x.val.length + 1 + stairRetPos rest r -
                (x.val.length + 1 + stairCallPos rest r) - 1 =
                stairRetPos rest r - stairCallPos rest r - 1 by omega,
              List.take_append_of_le_length (by simp; omega)]
          exact h7
    · intro r hr
      cases r with
      | zero =>
        cases rest with
        | base _ _ => simp at hr
        | step x₁ y₁ a₁ b₁ ha₁ hb₁ rest₁ =>
          have hto1 : (WordStair.step x₁ y₁ a₁ b₁ ha₁ hb₁ rest₁).toWord.val =
              x₁.val ++ [a₁] ++ rest₁.toWord.val ++ [b₁] ++ y₁.val := by
            simp [Context.apply_val,
              List.append_assoc]
          refine ⟨by simp [stairCallPos]; omega,
            by simp [stairRetPos]; omega, ?_, ?_⟩
          · simp only [WordStair.hillLeft_step_zero,
            WordStair.hillLeft_step_succ, stairCallPos]
            rw [hto2, List.drop_left' (by simp [List.length_append]), hto1,
              show x.val.length + 1 + x₁.val.length - x.val.length - 1 = x₁.val.length by omega]
            have hassoc : x₁.val ++ [a₁] ++ rest₁.toWord.val ++ [b₁] ++ y₁.val ++ ([b] ++ y.val) =
                x₁.val ++ ([a₁] ++ rest₁.toWord.val ++ [b₁] ++ y₁.val ++ ([b] ++ y.val)) := by
              simp only [List.append_assoc]
            rw [hassoc, List.take_left]
          · simp only [WordStair.hillRight_step_zero,
            WordStair.hillRight_step_succ, stairRetPos]
            rw [hto2, List.drop_append,
              List.drop_eq_nil_of_le (by simp [List.length_append]; omega), List.nil_append, hto1]
            have hsub1 : x.val.length + 1 + (x₁.val.length + 1 + rest₁.toWord.val.length) + 1 -
                (x.val ++ [a]).length =
                (x₁.val ++ [a₁] ++ rest₁.toWord.val ++ [b₁]).length := by
              simp [List.length_append]; omega
            have hassoc : x₁.val ++ [a₁] ++ rest₁.toWord.val ++ [b₁] ++ y₁.val ++ ([b] ++ y.val) =
                (x₁.val ++ [a₁] ++ rest₁.toWord.val ++ [b₁]) ++ (y₁.val ++ ([b] ++ y.val)) := by
              simp only [List.append_assoc]
            rw [hsub1, hassoc, List.drop_left]
            have hsub2 : x.val.length + 1 +
                (x₁.val ++ [a₁] ++ rest₁.toWord.val ++ [b₁] ++ y₁.val).length -
                (x.val.length + 1 + (x₁.val.length + 1 + rest₁.toWord.val.length)) - 1 =
                y₁.val.length := by simp [List.length_append]; omega
            rw [hsub2, List.take_left]
      | succ r =>
        have hr' : r + 1 < rest.height := by simp at hr; omega
        obtain ⟨h1, h2, h3, h4⟩ := ih.2 r hr'
        have hlt_r := (ih.1 (r + 1) hr').1
        have hlt_r2 := (ih.1 r (by omega)).2.1
        refine ⟨by simp [stairCallPos]; omega, by simp [stairRetPos]; omega, ?_, ?_⟩
        · simp only [
          WordStair.hillLeft_step_succ, stairCallPos]
          conv_rhs =>
            rw [hto2, List.drop_append,
              List.drop_eq_nil_of_le (by simp [List.length_append]; omega), List.nil_append,
              show x.val.length + 1 + stairCallPos rest r + 1 - (x.val ++ [a]).length =
                stairCallPos rest r + 1 by simp [List.length_append]; omega,
              List.drop_append_of_le_length (by omega),
              show x.val.length + 1 + stairCallPos rest (r + 1) -
                (x.val.length + 1 + stairCallPos rest r) - 1 =
                stairCallPos rest (r + 1) - stairCallPos rest r - 1 by omega,
              List.take_append_of_le_length (by simp; omega)]
          exact h3
        · simp only [
          WordStair.hillRight_step_succ, stairRetPos]
          conv_rhs =>
            rw [hto2, List.drop_append,
              List.drop_eq_nil_of_le (by simp [List.length_append]; omega), List.nil_append,
              show x.val.length + 1 + stairRetPos rest (r + 1) + 1 - (x.val ++ [a]).length =
                stairRetPos rest (r + 1) + 1 by simp [List.length_append]; omega,
              List.drop_append_of_le_length (by omega),
              show x.val.length + 1 + stairRetPos rest r -
                (x.val.length + 1 + stairRetPos rest (r + 1)) - 1 =
                stairRetPos rest r - stairRetPos rest (r + 1) - 1 by omega,
              List.take_append_of_le_length (by simp; omega)]
          exact h4

/-- Generic completeness + soundness (**Remark `remark up`**, `longversion.tex:4649`):
if `L` is a VPL with nesting depth bounded by `dL` and `π` satisfies `ApproxPredSpec π`, then
`approxRelUp V L (3 * |O_L|) π` is an approximate matching relative to `L`. -/
theorem approxRelUp_isApproxMatching {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L)
    {dL : ℕ} (hdL : ∀ w : WellMatchedWord V, w.val ∈ L → nestingDepth w ≤ dL)
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    (hπ : ApproxPredSpec π) (hcard : ℕ)
    (hcard_ge : 3 * Nat.card (syntacticExtAlgebra V L).O ≤ hcard) :
    IsApproxMatching V L (fun w => approxRelUp V L hcard π w dL) := by
  classical
  obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  have hcard_eq : Fintype.card (syntacticExtAlgebra V L).O =
      Nat.card (syntacticExtAlgebra V L).O := (Nat.card_eq_fintype_card).symm
  -- First prove completeness for all `d`, all `w ∈ L`, and all well-matched infixes `w[i..j]`.
  have hcomp : ∀ (d : ℕ) (w : List α), w ∈ L →
      (∀ (i j : Fin w.length) (hm : matchingRel V w i j),
        nestingDepth ⟨(w.drop i.val).take (j.val - i.val + 1), by
          rw [slice_wrap_eq w hm.1]; exact .wrap hm.2.1 hm.2.2.1 hm.2.2.2⟩ ≤ d →
        approxRelUp V L hcard π w d i j) ∧
      (∀ (i j : Fin w.length) (hle : i.val ≤ j.val)
        (hwm : WellMatched V ((w.drop i.val).take (j.val - i.val + 1))),
        nestingDepth ⟨(w.drop i.val).take (j.val - i.val + 1), hwm⟩ ≤ d →
        approxRel V L hcard π w d i j) := by
    intro d
    induction d with
    | zero =>
      intro w hwL
      constructor
      · intro i j hm hnd
        have hsp : (⟨(w.drop i.val).take (j.val - i.val + 1), by
            rw [slice_wrap_eq w hm.1]; exact .wrap hm.2.1 hm.2.2.1 hm.2.2.2⟩ : WellMatchedWord V) =
            (Context.ofCallRet hm.2.1 hm.2.2.1).apply
              ⟨(w.drop (i.val + 1)).take (j.val - i.val - 1), hm.2.2.2⟩ :=
          WellMatchedWord.ext (by
            simp only [Context.ofCallRet_left, Context.ofCallRet_right, Context.apply_val]
            exact slice_wrap_eq w hm.1)
        rw [hsp] at hnd
        have hpos := nestingDepth_wrap_pos hm.2.1 hm.2.2.1
          ⟨(w.drop (i.val + 1)).take (j.val - i.val - 1), hm.2.2.2⟩
        omega
      · intro i j hle hwm hnd
        rw [approxRel]
        refine ⟨hle, fun z hz1 hz2 => ?_⟩
        let u := (w.drop i.val).take (j.val - i.val + 1)
        have hulen : u.length = j.val - i.val + 1 := by have := j.isLt; simp [u]; omega
        have hz_mem : w[z] ∈ u := by
          have : u[z.val - i.val]'(by omega) = w[z] := by
            simp only [u, List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [← this]; exact List.getElem_mem _
        obtain ⟨s, hnm, hsto⟩ := exists_nestingMaximalStair ⟨u, hwm⟩
        cases s with
        | base w' hw' =>
          have hval : w'.val = u := congrArg WellMatchedWord.val hsto
          exact hw' w[z] (hval ▸ hz_mem)
        | step x y a' b' ha' hb' rest =>
          have h1 :=
            (WordStair.step x y a' b' ha' hb' rest).nestingDepth_toWord_eq_wrappedWord_zero hnm
          rw [hsto] at h1
          have hpos := nestingDepth_wrap_pos ha' hb' rest.toWord
          have hww : (WordStair.step x y a' b' ha' hb' rest).wrappedWord 0 =
              (Context.ofCallRet ha' hb').apply rest.toWord := rfl
          rw [hww] at h1
          have hnd_u : nestingDepth ⟨u, hwm⟩ ≤ 0 := hnd
          change nestingDepth ⟨u, hwm⟩ = _ at h1; omega
    | succ d ih =>
      intro w hwL
      have hwm_w : WellMatched V w := hvpl.wellMatched hwL
      have hup_comp : ∀ (i j : Fin w.length) (hm : matchingRel V w i j),
          nestingDepth ⟨(w.drop i.val).take (j.val - i.val + 1), by
            rw [slice_wrap_eq w hm.1]; exact .wrap hm.2.1 hm.2.2.1 hm.2.2.2⟩ ≤ d + 1 →
          approxRelUp V L hcard π w (d + 1) i j := by
        intro i j hm hnd
        let uWord : WellMatchedWord V := ⟨(w.drop i.val).take (j.val - i.val + 1), by
          rw [slice_wrap_eq w hm.1]; exact .wrap hm.2.1 hm.2.2.1 hm.2.2.2⟩
        let innerWord : WellMatchedWord V :=
          ⟨(w.drop (i.val + 1)).take (j.val - i.val - 1), hm.2.2.2⟩
        obtain ⟨s_in, hs_in_nm, hs_in_to⟩ := exists_nestingMaximalStair innerWord
        let s : WordStair V := .step 1 1 w[i] w[j] hm.2.1 hm.2.2.1 s_in
        have hs_nm : s.IsNestingMaximal := ⟨by
          have : (Context.ofPair (1 : WellMatchedWord V) 1).apply
              ((Context.ofCallRet hm.2.1 hm.2.2.1).apply s_in.toWord) =
              (Context.ofCallRet hm.2.1 hm.2.2.1).apply s_in.toWord :=
            WellMatchedWord.ext (by simp [Context.apply_val])
          rw [this], hs_in_nm⟩
        have hs_to : s.toWord = uWord := by
          apply WellMatchedWord.ext
          simp only [s, WordStair.toWord_step, Context.ofPair_left,
            Context.ofPair_right, Context.ofCallRet_left, Context.ofCallRet_right,
              Context.apply_val,
            hs_in_to, innerWord, uWord]
          change [] ++ ([w[i]] ++ (w.drop (i.val + 1)).take (j.val - i.val - 1) ++ [w[j]]) ++ [] = _
          simp only [List.nil_append, List.append_nil]
          exact (slice_wrap_eq w hm.1).symm
        have hs_nd_pos : 0 < nestingDepth s.toWord := by
          have : s.toWord = (Context.ofCallRet hm.2.1 hm.2.2.1).apply s_in.toWord :=
            WellMatchedWord.ext (by simp [s, Context.apply_val])
          rw [this]
          exact nestingDepth_wrap_pos hm.2.1 hm.2.2.1 s_in.toWord
        obtain ⟨h, hh_lt, hhd, hhdm, hhill_lt⟩ :=
          nestingMaximalStair_exists_drop s hs_nm rfl rfl hs_nd_pos
        -- Outer context `cOut = (w[0..i-1], w[j+1..|w|-1])` embedding `uWord` in `w ∈ L`.
        have hw_sp : w = w.take i.val ++ uWord.val ++ w.drop (j.val + 1) := by
          have h1 := slice_concat w (a := 0) (b := j.val + 1) (c := w.length)
            (Nat.zero_le _) j.isLt le_rfl
          have h2 := slice_concat w (a := 0) (b := i.val) (c := j.val + 1)
            (Nat.zero_le _) (by have := hm.1; omega) j.isLt
          simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
          simp only [List.drop_zero, Nat.sub_zero] at h2
          rw [show (w.drop (j.val + 1)).take (w.length - (j.val + 1)) = w.drop (j.val + 1) from
            List.take_of_length_le (by simp)] at h1
          rw [show j.val + 1 - i.val = j.val - i.val + 1 by have := hm.1; omega] at h2
          exact h1.trans (congrArg (· ++ w.drop (j.val + 1)) h2)
        have houter_wm : WellMatched V (w.take i.val ++ w.drop (j.val + 1)) := by
          rw [wellMatched_iff_heightDelta]
          have hw_hd := wellMatched_iff_heightDelta.mp hwm_w
          refine ⟨?_, fun p q hpq => ?_⟩
          · have h0 := hw_hd.1
            rw [hw_sp, heightDelta_append, heightDelta_append, uWord.prop.heightDelta_eq_zero] at h0
            rw [heightDelta_append]; omega
          · by_cases hle : p.length ≤ i.val
            · have hp_pre :
                  w = p ++ ((w.take i.val).drop p.length ++ uWord.val ++ w.drop (j.val + 1)) := by
                have htk : p = (w.take i.val).take p.length := by
                  have h1 := congrArg (List.take p.length) hpq
                  rw [List.take_left,
                    List.take_append_of_le_length (by simp; have := i.isLt; omega)] at h1
                  exact h1.symm
                conv_lhs =>
                  rw [hw_sp, ← List.take_append_drop p.length (w.take i.val), ← htk]
                simp only [List.append_assoc]
              exact hw_hd.2 p _ hp_pre
            · have hlen_ti : (w.take i.val).length = i.val :=
                List.length_take_of_le (le_of_lt i.isLt)
              have hp_sp : p = w.take i.val ++ p.drop i.val := by
                have htk : p.take i.val = w.take i.val := by
                  have h1 := congrArg (List.take i.val) hpq
                  rw [List.take_left' hlen_ti, List.take_append_of_le_length (by omega)] at h1
                  exact h1.symm
                conv_lhs => rw [← List.take_append_drop i.val p, htk]
              have hq_sp : w.drop (j.val + 1) = p.drop i.val ++ q := by
                rw [hp_sp, List.append_assoc] at hpq
                exact List.append_cancel_left hpq
              have hw_pre : w = (w.take i.val ++ uWord.val ++ p.drop i.val) ++ q := by
                conv_lhs => rw [hw_sp]
                rw [hq_sp]; simp [List.append_assoc]
              have hnn := hw_hd.2 _ q hw_pre
              rw [heightDelta_append, heightDelta_append, uWord.prop.heightDelta_eq_zero] at hnn
              rw [hp_sp, heightDelta_append]; omega
        let cOut : Context V := ⟨w.take i.val, w.drop (j.val + 1), houter_wm⟩
        have hcOut_apply : (cOut.apply s.toWord).val = w := by
          rw [Context.apply_val, hs_to]
          exact hw_sp.symm
        -- Sequence `eSeq r := ψ_L(s.prefixStair (r + 1))` for `r : Fin (h + 1)`.
        let eSeq : Fin (h + 1) → (syntacticExtAlgebra V L).O := fun r =>
          (syntacticHom V L).toFunO (s.prefixStair (r.val + 1)).toContext
        have heSeq_reach : ∀ r : Fin (h + 1),
            IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) (eSeq r) := by
          intro r
          refine ⟨(syntacticHom V L).toFunR (s.suffix (r.val + 1)).toWord,
            (syntacticHom V L).toFunO cOut, ?_⟩
          change ((syntacticHom V L).toFunO cOut * eSeq r).1
            ((syntacticHom V L).toFunR (s.suffix (r.val + 1)).toWord) ∈ _
          rw [← map_mul, (syntacticHom V L).map_apply, Context.mul_apply,
            s.prefixStair_apply_suffix (r.val + 1) (by omega)]
          exact ⟨cOut.apply s.toWord,
            by change (cOut.apply s.toWord).val ∈ L; rw [hcOut_apply]; exact hwL, rfl⟩
        obtain ⟨q, tIdx, sIdx, ht0, hslast, hts_le, hrep, hq_le, hbudget⟩ :=
          claim_pigeon (Nat.succ_pos h) eSeq
        -- Positions of `a_r` and `b_r` inside `w`:
        have hpos_spec := stair_positions_spec s
        have hu_len : s.toWord.val.length = j.val - i.val + 1 := by
          rw [hs_to]; have := j.isLt; simp [uWord]; omega
        let iPos : Fin (h + 1) → Fin w.length := fun r =>
          ⟨i.val + stairCallPos s r.val, by
            have := (hpos_spec.1 r.val (by omega)).1
            have := (hpos_spec.1 r.val (by omega)).2.1
            have := j.isLt; omega⟩
        let jPos : Fin (h + 1) → Fin w.length := fun r =>
          ⟨i.val + stairRetPos s r.val, by
            have := (hpos_spec.1 r.val (by omega)).2.1
            have := j.isLt; omega⟩
        have hiPos0 : iPos ⟨0, Nat.succ_pos h⟩ = i := by
          apply Fin.ext; simp [iPos, stairCallPos, s]
        have hjPos0 : jPos ⟨0, Nat.succ_pos h⟩ = j := by
          apply Fin.ext
          simp only [jPos, stairRetPos, s]
          have h1 : s_in.toWord.val.length = j.val - i.val - 1 := by
            rw [hs_in_to]; have := j.isLt; have := hm.1; simp [innerWord]; omega
          have := hm.1; simp [h1]; omega
        have hslice_embed : ∀ (a b : ℕ), a ≤ b → b ≤ s.toWord.val.length →
            (w.drop (i.val + a)).take (b - a) = (s.toWord.val.drop a).take (b - a) := by
          intro a b hab hblen
          rw [hs_to]; have := j.isLt
          refine List.ext_getElem (by simp [uWord]; omega) fun t ht₁ ht₂ => ?_
          simp only [uWord, List.getElem_take, List.getElem_drop]
          congr 1; omega
        have hget_embed : ∀ (a : ℕ) (ha : a < s.toWord.val.length),
            w[i.val + a]'(by have := j.isLt; omega) = s.toWord.val[a]'ha := by
          intro a ha
          have h1 := hslice_embed a (a + 1) (Nat.le_succ _) ha
          simp only [Nat.add_sub_cancel_left] at h1
          rw [slice_single w (by have := j.isLt; omega), slice_single s.toWord.val ha] at h1
          exact List.singleton_injective h1
        -- Open interval helper: any well-matched slice `(w.drop (a + 1)).take (b - a - 1)` of
        -- nesting depth `≤ d` satisfies `openWMRel (approxRel ... d) a b`.
        have hopen_of_nd : ∀ (a b : Fin w.length), a.val < b.val →
            ∀ hwm' : WellMatched V ((w.drop (a.val + 1)).take (b.val - a.val - 1)),
            nestingDepth ⟨(w.drop (a.val + 1)).take (b.val - a.val - 1), hwm'⟩ ≤ d →
            openWMRel (approxRel V L hcard π w d) a b := by
          intro a b hab hwm' hnd'
          by_cases hadj : a.val + 1 = b.val
          · exact .inl hadj
          · refine .inr ⟨⟨a.val + 1, by omega⟩, ⟨b.val - 1, by omega⟩, rfl,
              by dsimp only; omega, ?_⟩
            have heq : (w.drop (a.val + 1)).take (b.val - 1 - (a.val + 1) + 1) =
                (w.drop (a.val + 1)).take (b.val - a.val - 1) := by congr 1; omega
            have hwm'' : WellMatched V ((w.drop (a.val + 1)).take (b.val - 1 - (a.val + 1) + 1)) :=
              heq ▸ hwm'
            refine (ih w hwL).2 ⟨a.val + 1, by omega⟩ ⟨b.val - 1, by omega⟩
              (by dsimp only; omega) hwm'' ?_
            have hEqW : (⟨(w.drop (a.val + 1)).take (b.val - 1 - (a.val + 1) + 1), hwm''⟩ :
                WellMatchedWord V) =
                ⟨(w.drop (a.val + 1)).take (b.val - a.val - 1), hwm'⟩ := WellMatchedWord.ext heq
            rw [hEqW]; exact hnd'
        -- `kappaRel` holds on any contiguous interval `[r₁, r₂]` of `Fin (h + 1)`.
        have hkappa_seg : ∀ (m : ℕ) (r₁ r₂ : Fin (h + 1)), r₂.val = r₁.val + m →
            kappaRel V w (approxRel V L hcard π w d) m (iPos r₁) (iPos r₂) (jPos r₂) (jPos r₁) := by
          intro m
          induction m with
          | zero =>
            intro r₁ r₂ heq
            have hr : r₁ = r₂ := Fin.ext (by omega)
            subst hr
            have hs1 := hpos_spec.1 r₁.val (by omega)
            refine ⟨rfl, rfl, by dsimp only [iPos, jPos]; omega, ?_, ?_⟩
            · change V.IsCall (w[i.val + stairCallPos s r₁.val]'(by have := j.isLt; omega))
              rw [hget_embed _ (lt_trans hs1.1 hs1.2.1)]; exact hs1.2.2.1
            · change V.IsRet (w[i.val + stairRetPos s r₁.val]'(by have := j.isLt; omega))
              rw [hget_embed _ hs1.2.1]; exact hs1.2.2.2.1
          | succ m ihm =>
            intro r₁ r₂ heq
            have hr1_lt : r₁.val + 1 < s.height := by omega
            let r₁' : Fin (h + 1) := ⟨r₁.val + 1, by omega⟩
            have hs1 := hpos_spec.1 r₁.val (by omega)
            have hs2 := hpos_spec.2 r₁.val hr1_lt
            have hhil := hhill_lt (r₁.val + 1) (by omega)
            have hnd_to : nestingDepth s.toWord ≤ d + 1 := by rw [hs_to]; exact hnd
            refine ⟨?_, ?_, iPos r₁', jPos r₁', by dsimp only [iPos, r₁']; omega,
              by dsimp only [jPos, r₁']; omega, ?_, ?_, ihm r₁' r₂ (by dsimp only [r₁']; omega)⟩
            · change V.IsCall (w[i.val + stairCallPos s r₁.val]'(by have := j.isLt; omega))
              rw [hget_embed _ (lt_trans hs1.1 hs1.2.1)]; exact hs1.2.2.1
            · change V.IsRet (w[i.val + stairRetPos s r₁.val]'(by have := j.isLt; omega))
              rw [hget_embed _ hs1.2.1]; exact hs1.2.2.2.1
            · have heqL : (w.drop ((iPos r₁).val + 1)).take ((iPos r₁').val - (iPos r₁).val - 1) =
                  (s.hillLeft (r₁.val + 1)).val := by
                dsimp only [iPos, r₁']
                rw [hs2.2.2.1, show i.val + stairCallPos s r₁.val + 1 =
                    i.val + (stairCallPos s r₁.val + 1) by omega,
                  show i.val + stairCallPos s (r₁.val + 1) - (i.val + stairCallPos s r₁.val) - 1 =
                    stairCallPos s (r₁.val + 1) - (stairCallPos s r₁.val + 1) by omega,
                  hslice_embed (stairCallPos s r₁.val + 1) (stairCallPos s (r₁.val + 1))
                    (by omega) (by
                      have := (hpos_spec.1 (r₁.val + 1) hr1_lt).1
                      have := (hpos_spec.1 (r₁.val + 1) hr1_lt).2.1
                      omega)]
                congr 1
              have hwmL : WellMatched V ((w.drop ((iPos r₁).val + 1)).take
                  ((iPos r₁').val - (iPos r₁).val - 1)) := heqL ▸ (s.hillLeft (r₁.val + 1)).prop
              refine hopen_of_nd (iPos r₁) (iPos r₁') (by dsimp only [iPos, r₁']; omega) hwmL ?_
              have hEqW : (⟨_, hwmL⟩ : WellMatchedWord V) = s.hillLeft (r₁.val + 1) :=
                WellMatchedWord.ext heqL
              rw [hEqW]; omega
            · have heqR : (w.drop ((jPos r₁').val + 1)).take ((jPos r₁).val - (jPos r₁').val - 1) =
                  (s.hillRight (r₁.val + 1)).val := by
                dsimp only [jPos, r₁']
                rw [hs2.2.2.2, show i.val + stairRetPos s (r₁.val + 1) + 1 =
                    i.val + (stairRetPos s (r₁.val + 1) + 1) by omega,
                  show i.val + stairRetPos s r₁.val - (i.val + stairRetPos s (r₁.val + 1)) - 1 =
                    stairRetPos s r₁.val - (stairRetPos s (r₁.val + 1) + 1) by omega,
                  hslice_embed (stairRetPos s (r₁.val + 1) + 1) (stairRetPos s r₁.val)
                    (by omega) (le_of_lt hs1.2.1)]
                congr 1
              have hwmR : WellMatched V ((w.drop ((jPos r₁').val + 1)).take
                  ((jPos r₁).val - (jPos r₁').val - 1)) := heqR ▸ (s.hillRight (r₁.val + 1)).prop
              refine hopen_of_nd (jPos r₁') (jPos r₁) (by dsimp only [jPos, r₁']; omega) hwmR ?_
              have hEqW : (⟨_, hwmR⟩ : WellMatchedWord V) = s.hillRight (r₁.val + 1) :=
                WellMatchedWord.ext heqR
              rw [hEqW]; omega
        -- `chainRel` holds from suffix `k` (`0 ≤ k ≤ q`) of `(tIdx, sIdx)`!
        have hpos_strict : ∀ a b : Fin (h + 1), a.val < b.val →
            (iPos a).val < (iPos b).val ∧ (jPos b).val < (jPos a).val := by
          intro a b hab
          have hstep : ∀ k : ℕ, (hk : a.val + 1 + k < h + 1) →
              stairCallPos s a.val < stairCallPos s (a.val + 1 + k) ∧
              stairRetPos s (a.val + 1 + k) < stairRetPos s a.val := by
            intro k
            induction k with
            | zero =>
              intro hk
              have := hpos_spec.2 a.val (by omega)
              exact ⟨this.1, this.2.1⟩
            | succ k ihk =>
              intro hk
              have h1 := ihk (by omega)
              have h2 := hpos_spec.2 (a.val + 1 + k) (by omega)
              exact ⟨lt_trans h1.1 h2.1, lt_trans h2.2.1 h1.2⟩
          have hk : a.val + 1 + (b.val - a.val - 1) < h + 1 := by omega
          have hst := hstep (b.val - a.val - 1) hk
          rw [show a.val + 1 + (b.val - a.val - 1) = b.val by omega] at hst
          dsimp only [iPos, jPos]; omega
        let shapeSuffix : (k : ℕ) → k ≤ q → List ℕ := fun k hk =>
          List.ofFn fun p : Fin (q + 1 - k) =>
            (sIdx ⟨k + p.val, by omega⟩).val - (tIdx ⟨k + p.val, by omega⟩).val
        have hchain_suf : ∀ (m : ℕ) (k : ℕ) (hk : k ≤ q), q - k = m →
            chainRel V L π w (approxRel V L hcard π w d) (shapeSuffix k hk)
              (iPos (tIdx ⟨k, by omega⟩)) (jPos (tIdx ⟨k, by omega⟩)) := by
          intro m
          induction m with
          | zero =>
            intro k hk hq0
            have hkq : k = q := by omega
            subst k
            have hsh : shapeSuffix q le_rfl =
                [(sIdx (Fin.last q)).val - (tIdx (Fin.last q)).val] := by
              simp only [shapeSuffix, Nat.add_sub_cancel_left]
              rw [List.ofFn_succ, List.ofFn_zero]; rfl
            rw [hsh]
            have hlast_eq : sIdx (Fin.last q) = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext hslast
            have hq_eq : (⟨q, by omega⟩ : Fin (q + 1)) = Fin.last q := Fin.ext rfl
            rw [hq_eq]
            refine ⟨iPos (sIdx (Fin.last q)), jPos (sIdx (Fin.last q)),
              hkappa_seg _ _ _ (by have := hts_le (Fin.last q); omega), ?_⟩
            rw [hlast_eq]
            have hsh_spec := hpos_spec.1 h hh_lt
            have heqIn : (w.drop ((iPos ⟨h, Nat.lt_succ_self h⟩).val + 1)).take
                ((jPos ⟨h, Nat.lt_succ_self h⟩).val - (iPos ⟨h, Nat.lt_succ_self h⟩).val - 1) =
                (s.suffix (h + 1)).toWord.val := by
              dsimp only [iPos, jPos]
              rw [hsh_spec.2.2.2.2.2.2,
                show i.val + stairCallPos s h + 1 = i.val + (stairCallPos s h + 1) by omega,
                show i.val + stairRetPos s h - (i.val + stairCallPos s h) - 1 =
                  stairRetPos s h - (stairCallPos s h + 1) by omega,
                hslice_embed (stairCallPos s h + 1) (stairRetPos s h)
                  (by omega) (le_of_lt hsh_spec.2.1),
                show stairRetPos s h - (stairCallPos s h + 1) =
                  stairRetPos s h - stairCallPos s h - 1 by omega]
            have hwmIn : WellMatched V ((w.drop ((iPos ⟨h, Nat.lt_succ_self h⟩).val + 1)).take
                ((jPos ⟨h, Nat.lt_succ_self h⟩).val - (iPos ⟨h, Nat.lt_succ_self h⟩).val - 1)) :=
              heqIn ▸ (s.suffix (h + 1)).toWord.prop
            refine hopen_of_nd _ _ (by dsimp only [iPos, jPos]; omega) hwmIn ?_
            have hEqW : (⟨_, hwmIn⟩ : WellMatchedWord V) = (s.suffix (h + 1)).toWord :=
              WellMatchedWord.ext heqIn
            have hnd_u : nestingDepth uWord ≤ d + 1 := hnd
            rw [hEqW, (s.suffix (h + 1)).nestingDepth_toWord_eq_wrappedWord_zero
              (s.suffix_isNestingMaximal hs_nm (h + 1)),
              ← s.wrappedWord_eq_suffix_wrappedWord_zero (h + 1), hhdm, hs_to]
            omega
          | succ m ihm =>
            intro k hk hqm
            have hk_lt : k < q := by omega
            have hk1_le : k + 1 ≤ q := by omega
            have hsh_cons : shapeSuffix k hk =
                ((sIdx ⟨k, by omega⟩).val - (tIdx ⟨k, by omega⟩).val) ::
                shapeSuffix (k + 1) hk1_le := by
              dsimp only [shapeSuffix]
              have hlen1 : q + 1 - k = (q + 1 - (k + 1)) + 1 := by omega
              refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
              cases idx with
              | zero => simp
              | succ idx =>
                simp only [List.length_ofFn] at h1
                simp only [List.getElem_cons_succ, List.getElem_ofFn]
                have hfin : (⟨k + (idx + 1), by omega⟩ : Fin (q + 1)) =
                    ⟨k + 1 + idx, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin]
            have hsh_ne : ∃ m' rest', shapeSuffix (k + 1) hk1_le = m' :: rest' := by
              cases h : shapeSuffix (k + 1) hk1_le with
              | nil =>
                have := congrArg List.length h
                simp only [shapeSuffix, List.length_ofFn, List.length_nil] at this; omega
              | cons m' rest' => exact ⟨m', rest', rfl⟩
            obtain ⟨m', rest', hsh_next⟩ := hsh_ne
            rw [hsh_cons, hsh_next]
            let rS : Fin (h + 1) := sIdx ⟨k, by omega⟩
            let rT : Fin (h + 1) := tIdx ⟨k + 1, by omega⟩
            have hrep_k := hrep ⟨k, hk_lt⟩
            have hrS_lt_rT : rS.val < rT.val := hrep_k.1
            have hpos_st := hpos_strict rS rT hrS_lt_rT
            refine ⟨iPos rS, iPos rT, jPos rT, jPos rS,
              hkappa_seg _ _ _ (by have := hts_le ⟨k, by omega⟩; omega),
              hpos_st.1, hpos_st.2, ?_, ?_⟩
            · -- Gap between `rS` and `rT` satisfies `π (eSeq rS)`!
              let gapCtx : Context V :=
                ((s.suffix (rS.val + 1)).prefixStair (rT.val - rS.val)).toContext
              have hmul_ctx : (s.prefixStair (rT.val + 1)).toContext =
                  (s.prefixStair (rS.val + 1)).toContext * gapCtx := by
                have h1 := s.prefixStair_add (rS.val + 1) (rT.val - rS.val) (by omega)
                rw [show rS.val + 1 + (rT.val - rS.val) = rT.val + 1 by omega] at h1
                exact h1
              have hgap_stab : gapCtx ∈ stabCtx (syntacticHom V L) (eSeq rS) := by
                change eSeq rS * (syntacticHom V L).toFunO gapCtx = eSeq rS
                dsimp only [eSeq]
                rw [← map_mul, ← hmul_ctx]
                exact hrep_k.2.symm
              have hgap_delta : 0 < gapCtx.delta := by
                have hsub_h : rT.val - rS.val ≤ (s.suffix (rS.val + 1)).height := by
                  clear * - hrS_lt_rT hh_lt
                  have hgen : ∀ (t : WordStair V) (a : ℕ), a ≤ t.height →
                      (t.suffix a).height = t.height - a := by
                    intro t; induction t with
                    | base _ _ =>
                      intro a ha
                      have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
                      subst ha0; rfl
                    | step _ _ _ _ _ _ rest ih =>
                      intro a ha; cases a with
                      | zero => rfl
                      | succ a =>
                        simp only [WordStair.height_step,
                          WordStair.suffix_step_succ] at ha ⊢
                        rw [ih a (by omega)]; omega
                  rw [hgen s (rS.val + 1) (by omega)]; omega
                have hht := (s.suffix (rS.val + 1)).prefixStair_height (rT.val - rS.val) hsub_h
                have hcd := ((s.suffix (rS.val + 1)).prefixStair (rT.val - rS.val)).delta_toContext
                change gapCtx.delta = _ at hcd
                rw [hcd, hht]; omega
              have hgap_L : gapCtx.left =
                  (w.drop ((iPos rS).val + 1)).take ((iPos rT).val - (iPos rS).val) := by
                have hL1 := (hpos_spec.1 rS.val (by omega)).2.2.2.2.1
                have hL2 := (hpos_spec.1 rT.val (by omega)).2.2.2.2.1
                have hmulL := congrArg Context.left hmul_ctx
                rw [Context.mul_left, hL1, hL2] at hmulL
                have hsp : s.toWord.val.take (stairCallPos s rT.val + 1) =
                    s.toWord.val.take (stairCallPos s rS.val + 1) ++
                      (s.toWord.val.drop (stairCallPos s rS.val + 1)).take
                        (stairCallPos s rT.val - stairCallPos s rS.val) := by
                  have h1 := slice_concat s.toWord.val (a := 0) (b := stairCallPos s rS.val + 1)
                    (c := stairCallPos s rT.val + 1) (Nat.zero_le _)
                    (by dsimp only [iPos] at hpos_st; omega)
                    (by
                      have := (hpos_spec.1 rT.val (by omega)).1
                      have := (hpos_spec.1 rT.val (by omega)).2.1
                      omega)
                  simp only [List.drop_zero, Nat.sub_zero] at h1
                  rw [show stairCallPos s rT.val + 1 - (stairCallPos s rS.val + 1) =
                    stairCallPos s rT.val - stairCallPos s rS.val by omega] at h1
                  exact h1
                rw [hsp] at hmulL
                have heq1 := (List.append_cancel_left hmulL).symm
                rw [heq1]
                dsimp only [iPos]
                rw [show i.val + stairCallPos s rS.val + 1 =
                    i.val + (stairCallPos s rS.val + 1) by omega,
                  show i.val + stairCallPos s rT.val - (i.val + stairCallPos s rS.val) =
                    stairCallPos s rT.val + 1 - (stairCallPos s rS.val + 1) by
                      dsimp only [iPos] at hpos_st; omega,
                  hslice_embed (stairCallPos s rS.val + 1) (stairCallPos s rT.val + 1)
                    (by dsimp only [iPos] at hpos_st; omega)
                    (by
                      have := (hpos_spec.1 rT.val (by omega)).1
                      have := (hpos_spec.1 rT.val (by omega)).2.1
                      omega)]
                congr 1; omega
              have hgap_R : gapCtx.right =
                  (w.drop (jPos rT).val).take ((jPos rS).val - (jPos rT).val) := by
                have hR1 := (hpos_spec.1 rS.val (by omega)).2.2.2.2.2.1
                have hR2 := (hpos_spec.1 rT.val (by omega)).2.2.2.2.2.1
                have hmulR := congrArg Context.right hmul_ctx
                rw [Context.mul_right, hR1, hR2] at hmulR
                have hsp : s.toWord.val.drop (stairRetPos s rT.val) =
                    (s.toWord.val.drop (stairRetPos s rT.val)).take
                      (stairRetPos s rS.val - stairRetPos s rT.val) ++
                      s.toWord.val.drop (stairRetPos s rS.val) := by
                  have h1 := slice_concat s.toWord.val (a := stairRetPos s rT.val)
                    (b := stairRetPos s rS.val) (c := s.toWord.val.length)
                    (by dsimp only [jPos] at hpos_st; omega)
                    (le_of_lt (hpos_spec.1 rS.val (by omega)).2.1) le_rfl
                  conv at h1 => lhs; rw [List.take_of_length_le (by simp)]
                  conv at h1 => rhs; arg 2; rw [List.take_of_length_le (by simp)]
                  exact h1
                rw [hsp] at hmulR
                have heq1 := (List.append_cancel_right hmulR).symm
                rw [heq1]
                dsimp only [jPos]
                rw [show i.val + stairRetPos s rS.val - (i.val + stairRetPos s rT.val) =
                    stairRetPos s rS.val - stairRetPos s rT.val by
                      dsimp only [jPos] at hpos_st; omega,
                  hslice_embed (stairRetPos s rT.val) (stairRetPos s rS.val)
                    (by dsimp only [jPos] at hpos_st; omega)
                    (le_of_lt (hpos_spec.1 rS.val (by omega)).2.1)]
              have ha_lt : (iPos rS).val + 1 < w.length := by
                have := (iPos rT).isLt; omega
              have hb_lt : (jPos rS).val - 1 < w.length := by
                have := (jPos rS).isLt; omega
              let aPos : Fin w.length := ⟨(iPos rS).val + 1, ha_lt⟩
              let bPos : Fin w.length := ⟨(jPos rS).val - 1, hb_lt⟩
              have hspec := (hπ (eSeq rS) (heSeq_reach rS) w aPos (iPos rT) (jPos rT) bPos
                (by dsimp only [aPos]; omega)
                (by dsimp only [iPos, jPos]; have := (hpos_spec.1 rT.val (by omega)).1; omega)
                (by dsimp only [bPos]; omega)).2
              refine ⟨eSeq rS, heSeq_reach rS, aPos, bPos, rfl, by dsimp only [bPos]; omega, ?_⟩
              have hu_eq : (w.drop aPos.val).take ((iPos rT).val - aPos.val + 1) = gapCtx.left := by
                rw [hgap_L]; dsimp only [aPos]; congr 1; omega
              have hv_eq : (w.drop (jPos rT).val).take (bPos.val - (jPos rT).val + 1) =
                  gapCtx.right := by
                rw [hgap_R]; dsimp only [bPos]; congr 1; omega
              have hwm_uv : WellMatched V ((w.drop aPos.val).take ((iPos rT).val - aPos.val + 1) ++
                  (w.drop (jPos rT).val).take (bPos.val - (jPos rT).val + 1)) := by
                rw [hu_eq, hv_eq]; exact gapCtx.wellMatched
              have hctx_eq : (⟨(w.drop aPos.val).take ((iPos rT).val - aPos.val + 1),
                  (w.drop (jPos rT).val).take (bPos.val - (jPos rT).val + 1), hwm_uv⟩ :
                  Context V) = gapCtx := Context.ext hu_eq hv_eq
              exact hspec hwm_uv (by rw [hu_eq, ← Context.delta_eq]; exact hgap_delta)
                (by rw [hctx_eq]; exact hgap_stab)
            · rw [← hsh_next]
              exact ihm (k + 1) hk1_le (by omega)
        -- Assemble `approxRelUp` at `k = 0`!
        rw [approxRelUp]
        refine ⟨shapeSuffix 0 (Nat.zero_le q), ?_, ?_⟩
        · rw [mem_validChainShapes_iff]
          have hlen : (shapeSuffix 0 (Nat.zero_le q)).length = q + 1 := by simp [shapeSuffix]
          have hsum : ((shapeSuffix 0 (Nat.zero_le q)).map (· + 1)).sum =
              ∑ p : Fin (q + 1), ((sIdx p).val - (tIdx p).val + 1) := by
            simp only [shapeSuffix, Nat.sub_zero, List.map_ofFn]
            rw [List.sum_ofFn]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [Function.comp_apply, Nat.zero_add, Fin.eta]
          refine ⟨by intro hnil; rw [hnil] at hlen; simp at hlen, ?_⟩
          rw [hlen, hsum]; omega
        · have ht0_fin : tIdx ⟨0, Nat.succ_pos q⟩ = ⟨0, Nat.succ_pos h⟩ := Fin.ext ht0
          have hres := hchain_suf q 0 (Nat.zero_le q) (Nat.sub_zero q)
          rwa [ht0_fin, hiPos0, hjPos0] at hres
      refine ⟨hup_comp, fun i j hle hwm hnd => ?_⟩
      rw [approxRel]
      refine ⟨hle, fun z hz1 hz2 => ?_⟩
      let u := (w.drop i.val).take (j.val - i.val + 1)
      have hulen : u.length = j.val - i.val + 1 := by have := j.isLt; simp [u]; omega
      by_cases hint : V.IsInt w[z]
      · exact .inl hint
      · right
        have hwm_m := wellMatched_iff_matchingRel.mp hwm
        let zi : Fin u.length := ⟨z.val - i.val, by rw [hulen]; omega⟩
        have hzi_val : u[zi] = w[z] := by
          have hzlt : z.val - i.val < ((w.drop i.val).take (j.val - i.val + 1)).length := by
            have : ((w.drop i.val).take (j.val - i.val + 1)).length = u.length := rfl
            rw [this, hulen]; omega
          change ((w.drop i.val).take (j.val - i.val + 1))[z.val - i.val]'hzlt = w[z]
          rw [List.getElem_take, List.getElem_drop]; congr 1; omega
        have hcall_or_ret : V.IsCall w[z] ∨ V.IsRet w[z] := by
          simp only [VPAlphabet.isInt_iff, VPAlphabet.isCall_iff, VPAlphabet.isRet_iff] at *
          cases hkz : V.kind w[z] with
          | call => exact .inl rfl
          | ret => exact .inr rfl
          | int => exact absurd hkz hint
        have hsub_nd : ∀ (a b : Fin u.length) (hab : matchingRel V u a b),
            let a' : Fin w.length := ⟨i.val + a.val, by
              have := j.isLt; have ha := Nat.lt_of_lt_of_eq a.isLt hulen; omega⟩
            let b' : Fin w.length := ⟨i.val + b.val, by
              have := j.isLt; have hb := Nat.lt_of_lt_of_eq b.isLt hulen; omega⟩
            matchingRel V w a' b' ∧
              nestingDepth ⟨(w.drop a'.val).take (b'.val - a'.val + 1), by
                have heq : (w.drop a'.val).take (b'.val - a'.val + 1) =
                    (u.drop a.val).take (b.val - a.val + 1) := by
                  have := j.isLt; have := hab.1
                  have hb := Nat.lt_of_lt_of_eq b.isLt hulen
                  refine List.ext_getElem (by simp [u, a', b']; omega) fun t ht₁ ht₂ => ?_
                  simp only [u, a', b', List.getElem_take, List.getElem_drop]
                  congr 1; omega
                rw [heq, slice_wrap_eq u hab.1]
                exact .wrap hab.2.1 hab.2.2.1 hab.2.2.2⟩ ≤ d + 1 := by
          intro a b hab a' b'
          have hb_lt := Nat.lt_of_lt_of_eq b.isLt hulen
          have ha_lt := Nat.lt_of_lt_of_eq a.isLt hulen
          have hslice_eq : (w.drop (a'.val + 1)).take (b'.val - a'.val - 1) =
              (u.drop (a.val + 1)).take (b.val - a.val - 1) := by
            have := j.isLt; have := hab.1
            refine List.ext_getElem (by simp [u, a', b']; omega) fun t ht₁ ht₂ => ?_
            simp only [u, a', b', List.getElem_take, List.getElem_drop]
            congr 1; omega
          have hm' : matchingRel V w a' b' := by
            refine ⟨by dsimp only [a', b']; have := hab.1; omega, ?_, ?_, ?_⟩
            · have : w[a'] = u[a] := by simp [u, a']
              rw [this]; exact hab.2.1
            · have : w[b'] = u[b] := by simp [u, b']
              rw [this]; exact hab.2.2.1
            · rw [hslice_eq]; exact hab.2.2.2
          refine ⟨hm', ?_⟩
          have hu_split : u = u.take a.val ++ (w.drop a'.val).take (b'.val - a'.val + 1) ++
              u.drop (b.val + 1) := by
            have heq : (w.drop a'.val).take (b'.val - a'.val + 1) =
                (u.drop a.val).take (b.val - a.val + 1) := by
              have := j.isLt; have := hab.1
              refine List.ext_getElem (by simp [u, a', b']; omega) fun t ht₁ ht₂ => ?_
              simp only [u, a', b', List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq]
            have h1 := slice_concat u (a := 0) (b := b.val + 1) (c := u.length)
              (Nat.zero_le _) b.isLt le_rfl
            have h2 := slice_concat u (a := 0) (b := a.val) (c := b.val + 1)
              (Nat.zero_le _) (by have := hab.1; omega) b.isLt
            simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
            simp only [List.drop_zero, Nat.sub_zero] at h2
            rw [show (u.drop (b.val + 1)).take (u.length - (b.val + 1)) = u.drop (b.val + 1) from
              List.take_of_length_le (by simp)] at h1
            rw [show b.val + 1 - a.val = b.val - a.val + 1 by have := hab.1; omega] at h2
            exact h1.trans (congrArg (· ++ u.drop (b.val + 1)) h2)
          exact le_trans (nestingDepth_le_of_wellMatched_infix hwm _ hu_split) hnd
        have hup_congr : ∀ {a₁ a₂ b₁ b₂ : Fin w.length}, a₁ = a₂ → b₁ = b₂ →
            approxRelUp V L hcard π w (d + 1) a₁ b₁ →
            approxRelUp V L hcard π w (d + 1) a₂ b₂ := fun ha hb h => by subst ha; subst hb; exact h
        rcases hcall_or_ret with hc | hr
        · obtain ⟨b, hb⟩ := hwm_m.1 zi (by rwa [hzi_val])
          have hb_lt := Nat.lt_of_lt_of_eq b.isLt hulen
          let z' : Fin w.length := ⟨i.val + b.val, by have := j.isLt; omega⟩
          have hzi_eq : (⟨i.val + zi.val, by
              have := j.isLt; have hzl := Nat.lt_of_lt_of_eq zi.isLt hulen; omega⟩ :
              Fin w.length) = z := by
            apply Fin.ext; dsimp only [zi]; omega
          obtain ⟨hm', hnd'⟩ := hsub_nd zi b hb
          have hret_z' : V.IsRet w[z'] := hm'.2.2.1
          exact ⟨z', by dsimp only [z']; omega, by dsimp only [z']; omega,
            .inl ⟨hc, hret_z', hup_congr hzi_eq rfl (hup_comp _ z' hm' hnd')⟩⟩
        · obtain ⟨a, ha⟩ := hwm_m.2 zi (by rwa [hzi_val])
          have ha_lt := Nat.lt_of_lt_of_eq a.isLt hulen
          let z' : Fin w.length := ⟨i.val + a.val, by have := j.isLt; omega⟩
          have hzi_eq : (⟨i.val + zi.val, by
              have := j.isLt; have hzl := Nat.lt_of_lt_of_eq zi.isLt hulen; omega⟩ :
              Fin w.length) = z := by
            apply Fin.ext; dsimp only [zi]; omega
          obtain ⟨hm', hnd'⟩ := hsub_nd a zi ha
          have hcall_z' : V.IsCall w[z'] := hm'.2.1
          exact ⟨z', by dsimp only [z']; omega, by dsimp only [z']; omega,
            .inr ⟨hcall_z', hr, hup_congr rfl hzi_eq (hup_comp z' _ hm' hnd')⟩⟩
  refine ⟨fun w hwL => ?_, fun w i j h => (approxRel_sound_aux hπ w dL).1 i j h⟩
  funext i j
  apply propext
  constructor
  · exact (approxRel_sound_aux hπ w dL).1 i j
  · intro hm
    have hwm_w : WellMatched V w := hvpl.wellMatched hwL
    have hnd_w : nestingDepth ⟨w, hwm_w⟩ ≤ dL := hdL ⟨w, hwm_w⟩ hwL
    have hsub_nd : nestingDepth ⟨(w.drop i.val).take (j.val - i.val + 1), by
        rw [slice_wrap_eq w hm.1]; exact .wrap hm.2.1 hm.2.2.1 hm.2.2.2⟩ ≤ dL := by
      have hw_sp : w = w.take i.val ++ (w.drop i.val).take (j.val - i.val + 1) ++
          w.drop (j.val + 1) := by
        have h1 := slice_concat w (a := 0) (b := j.val + 1) (c := w.length)
          (Nat.zero_le _) j.isLt le_rfl
        have h2 := slice_concat w (a := 0) (b := i.val) (c := j.val + 1)
          (Nat.zero_le _) (by have := hm.1; omega) j.isLt
        simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
        simp only [List.drop_zero, Nat.sub_zero] at h2
        rw [show (w.drop (j.val + 1)).take (w.length - (j.val + 1)) = w.drop (j.val + 1) from
          List.take_of_length_le (by simp)] at h1
        rw [show j.val + 1 - i.val = j.val - i.val + 1 by have := hm.1; omega] at h2
        exact h1.trans (congrArg (· ++ w.drop (j.val + 1)) h2)
      exact le_trans (nestingDepth_le_of_wellMatched_infix hwm_w _ hw_sp) hnd_w
    exact (hcomp dL w hwL).1 i j hm hsub_nd

end Papers.arxiv_2302_13116
