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

public import Papers.arxiv_2302_13116.EvalLanguages
public import Papers.arxiv_2302_13116.ApproxMatching
import Mathlib.Tactic.Linarith

/-!
# Interval Relativization and Well-Matched Slice Semantics (Section 5.3)

This module provides reusable first-order and structural building blocks for Section 5.3 and
Section 5.5 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller &
Grosshans, `arXiv:2302.13116`):

* Interval relativization of $\mathrm{FO}[+]$ formulas onto virtually labelled subintervals
  (`relativizeInterval`, `realize_relativizeInterval_sentence`).
* Structural lemmas on well-matched slices, approximate-matching agreement on intervals and
  contexts (`wellMatched_insert_iff`, `matchingRel_eq_on_slice`,
  `wellMatched_slice_matchingRel_partners`, `matchingRel_eq_on_ctx`, `matchingRel_ctx_partners`).
* Nesting-depth preservation under wrapping flanked by bounded hills (`nestingDepth_wrap_hills_le`)
  and interior hill bounds for nesting-maximal stairs (`exists_nestingMaximal_bottom_hills`).

## Main definitions

* `relativizeInterval`

## Main results

* `realize_relativizeInterval`, `realize_relativizeInterval_sentence`
* `wellMatched_insert_iff`
* `matchingRel_eq_on_slice`, `wellMatched_slice_matchingRel_partners`
* `matchingRel_eq_on_ctx`, `matchingRel_ctx_partners`
* `nestingDepth_wrap_hills_le`, `exists_nestingMaximal_bottom_hills`
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

/-! ### Interval relativization of $\mathrm{FO}[+]$ formulas -/

/-- Relativize an `IsFOPlus` formula over alphabet `β` onto the non-empty interval `[lo, hi]`
defined by context variables `lo hi : Fin k`, interpreting virtual letters `b : β` via
`τ b : WordFOFormula α (k + 1)` (where the last variable ranges over `[lo, hi]`). -/
def relativizeInterval {α β : Type*} {k : ℕ} (lo hi : Fin k)
    (τ : β → WordFOFormula α (k + 1)) :
    {n : ℕ} → WordFOFormula β n → WordFOFormula α (k + n)
  | n, .letter b i =>
      (τ b).rename (Fin.snoc (Fin.castAdd n) (Fin.natAdd k i))
  | n, .add i j t =>
      let lo' : Fin (k + n) := lo.castAdd n
      let zi : Fin (k + n) := Fin.natAdd k i
      let zj : Fin (k + n) := Fin.natAdd k j
      let zt : Fin (k + n) := Fin.natAdd k t
      .ex (.ex (.ex
        (and (add0 lo'.castSucc.castSucc.castSucc (Fin.last (k + n)).castSucc.castSucc
            zi.castSucc.castSucc.castSucc)
          (and (add0 lo'.castSucc.castSucc.castSucc (Fin.last (k + n + 1)).castSucc
              zj.castSucc.castSucc.castSucc)
            (and (add0 lo'.castSucc.castSucc.castSucc (Fin.last (k + n + 2))
                zt.castSucc.castSucc.castSucc)
              (.add (Fin.last (k + n)).castSucc.castSucc
                (Fin.last (k + n + 1)).castSucc (Fin.last (k + n + 2))))))))
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (relativizeInterval lo hi τ φ) (relativizeInterval lo hi τ ψ)
  | n, .ex φ =>
      .ex (and (and (leOfAdd (lo.castAdd (n + 1)) (Fin.last (k + n)))
          (leOfAdd (Fin.last (k + n)) (hi.castAdd (n + 1))))
        (relativizeInterval lo hi τ φ))
  | _, _ => .falsum

theorem isFOWithMatchPlus_relativizeInterval {α β : Type*} {k : ℕ} (lo hi : Fin k)
    {τ : β → WordFOFormula α (k + 1)} (hτ : ∀ b, (τ b).IsFOWithMatchPlus)
    {n : ℕ} {ν : WordFOFormula β n} (hν : ν.IsFOPlus) :
    (relativizeInterval lo hi τ ν).IsFOWithMatchPlus := by
  induction ν with
  | letter b i => exact (hτ b).rename _
  | add _ _ _ =>
    exact isFOWithMatchPlus_and (isFOPlus_add0 _ _ _).isFOWithMatchPlus
      (isFOWithMatchPlus_and (isFOPlus_add0 _ _ _).isFOWithMatchPlus
        (isFOWithMatchPlus_and (isFOPlus_add0 _ _ _).isFOWithMatchPlus trivial))
  | falsum => trivial
  | imp _ _ ih1 ih2 => exact ⟨ih1 hν.1, ih2 hν.2⟩
  | ex _ ih =>
    exact isFOWithMatchPlus_and
      (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
        (isFOPlus_leOfAdd _ _).isFOWithMatchPlus) (ih hν)
  | lt _ _ | modPred _ _ _ | matchRel _ _ | numPred _ _ => exact False.elim hν

theorem realize_relativizeInterval {α β : Type*} {ℓ k : ℕ} {w : Fin ℓ → α}
    {M : Fin ℓ → Fin ℓ → Prop} {lo hi : Fin k} {ctx : Fin k → Fin ℓ}
    (hlohi : (ctx lo).val ≤ (ctx hi).val)
    {τ : β → WordFOFormula α (k + 1)}
    {u : Fin ((ctx hi).val - (ctx lo).val + 1) → β}
    (hτ : ∀ (z : Fin ℓ) (hz1 : (ctx lo).val ≤ z.val) (hz2 : z.val ≤ (ctx hi).val) (b : β),
      (τ b).Realize w M (Fin.snoc ctx z) ↔ u ⟨z.val - (ctx lo).val, by omega⟩ = b)
    {n : ℕ} (ν : WordFOFormula β n) (hν : ν.IsFOPlus)
    (v : Fin n → Fin ((ctx hi).val - (ctx lo).val + 1)) :
    (relativizeInterval lo hi τ ν).Realize w M
        (Fin.append ctx fun i => ⟨(ctx lo).val + (v i).val, by have := (ctx hi).isLt; omega⟩) ↔
      ν.Realize u (fun _ _ => False) v := by
  have hhi_lt := (ctx hi).isLt
  induction ν with
  | @letter n' b i =>
    set v' : Fin (k + n') → Fin ℓ :=
      Fin.append ctx fun t => ⟨(ctx lo).val + (v t).val, by omega⟩
    have hcomp : v' ∘ Fin.snoc (Fin.castAdd n') (Fin.natAdd k i) =
        Fin.snoc ctx ⟨(ctx lo).val + (v i).val, by omega⟩ := by
      funext idx
      refine Fin.lastCases ?_ ?_ idx
      · simp only [Function.comp_apply, Fin.snoc_last, v', Fin.append_right]
      · intro j
        simp only [Function.comp_apply, Fin.snoc_castSucc, v', Fin.append_left]
    simp only [relativizeInterval, realize_rename, hcomp, Realize]
    rw [hτ ⟨(ctx lo).val + (v i).val, by omega⟩ (by dsimp only; omega)
      (by dsimp only; have := (v i).isLt; omega) b]
    have hsub : (⟨(ctx lo).val + (v i).val - (ctx lo).val, by omega⟩ :
        Fin ((ctx hi).val - (ctx lo).val + 1)) = v i :=
      Fin.ext (by dsimp only; omega)
    rw [hsub]
  | @add n' i j t =>
    set v' : Fin (k + n') → Fin ℓ :=
      Fin.append ctx fun s => ⟨(ctx lo).val + (v s).val, by omega⟩
    have hvlo : v' (lo.castAdd n') = ctx lo := Fin.append_left _ _ lo
    have hvi : (v' (Fin.natAdd k i)).val = (ctx lo).val + (v i).val := by
      dsimp only [v']; rw [Fin.append_right]
    have hvj : (v' (Fin.natAdd k j)).val = (ctx lo).val + (v j).val := by
      dsimp only [v']; rw [Fin.append_right]
    have hvt : (v' (Fin.natAdd k t)).val = (ctx lo).val + (v t).val := by
      dsimp only [v']; rw [Fin.append_right]
    simp only [relativizeInterval, Realize, realize_and, realize_add0,
      Fin.snoc_last, Fin.snoc_castSucc, hvlo, hvi, hvj, hvt]
    constructor
    · rintro ⟨du, dv, dt, h1, h2, h3, hadd⟩; omega
    · intro hadd
      have hvi_lt := (v i).isLt
      have hvj_lt := (v j).isLt
      have hvt_lt := (v t).isLt
      refine ⟨⟨(v i).val, by omega⟩, ⟨(v j).val, by omega⟩, ⟨(v t).val, by omega⟩,
        by dsimp only, by dsimp only, by dsimp only, hadd⟩
  | falsum => rfl
  | imp φ ψ ih1 ih2 =>
    exact imp_congr (ih1 hν.1 v) (ih2 hν.2 v)
  | @ex n' φ ih =>
    set v' : Fin (k + n') → Fin ℓ :=
      Fin.append ctx fun s => ⟨(ctx lo).val + (v s).val, by omega⟩
    simp only [relativizeInterval, Realize, realize_and, realize_leOfAdd, Fin.snoc_last]
    have hsnoc_lo : ∀ z : Fin ℓ,
        (Fin.snoc (α := fun _ => Fin ℓ) v' z (lo.castAdd (n' + 1))).val = (ctx lo).val := by
      intro z
      have h1 : lo.castAdd (n' + 1) = (lo.castAdd n').castSucc := Fin.ext rfl
      rw [h1, Fin.snoc_castSucc]; dsimp only [v']; rw [Fin.append_left]
    have hsnoc_hi : ∀ z : Fin ℓ,
        (Fin.snoc (α := fun _ => Fin ℓ) v' z (hi.castAdd (n' + 1))).val = (ctx hi).val := by
      intro z
      have h1 : hi.castAdd (n' + 1) = (hi.castAdd n').castSucc := Fin.ext rfl
      rw [h1, Fin.snoc_castSucc]; dsimp only [v']; rw [Fin.append_left]
    have hsnoc_eq : ∀ q : Fin ((ctx hi).val - (ctx lo).val + 1),
        Fin.snoc v' ⟨(ctx lo).val + q.val, by omega⟩ =
          Fin.append ctx fun s : Fin (n' + 1) =>
            ⟨(ctx lo).val + ((Fin.snoc v q : Fin (n' + 1) → _) s).val, by omega⟩ := by
      intro q
      funext idx
      refine Fin.lastCases ?_ ?_ idx
      · rw [Fin.snoc_last]
        have hlast : (Fin.last (k.add n') : Fin (k + (n' + 1))) = Fin.natAdd k (Fin.last n') :=
          Fin.ext (by simp [Nat.add_eq])
        rw [hlast, Fin.append_right]
        exact Fin.ext (by simp)
      · intro idx'
        rw [Fin.snoc_castSucc]
        refine Fin.addCases ?_ ?_ idx'
        · intro a
          have h1 : (Fin.castAdd n' a).castSucc = Fin.castAdd (n' + 1) a := Fin.ext rfl
          dsimp only [v']; rw [h1, Fin.append_left, Fin.append_left]
        · intro b
          have h1 : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := Fin.ext rfl
          dsimp only [v']; rw [h1, Fin.append_right, Fin.append_right]
          exact Fin.ext (by simp)
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, hbody⟩
      rw [hsnoc_lo] at hz1; rw [hsnoc_hi] at hz2
      let q : Fin ((ctx hi).val - (ctx lo).val + 1) := ⟨z.val - (ctx lo).val, by omega⟩
      have hz_eq : z = ⟨(ctx lo).val + q.val, by omega⟩ := Fin.ext (by dsimp only [q]; omega)
      rw [hz_eq, hsnoc_eq q] at hbody
      exact ⟨q, (ih hν (Fin.snoc v q)).mp hbody⟩
    · rintro ⟨q, hbody⟩
      refine ⟨⟨(ctx lo).val + q.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsnoc_lo]; dsimp only; omega
      · rw [hsnoc_hi]; dsimp only; have := q.isLt; omega
      · rw [hsnoc_eq q]; exact (ih hν (Fin.snoc v q)).mpr hbody
  | lt _ _ | modPred _ _ _ | matchRel _ _ | numPred _ _ => exact False.elim hν

theorem realize_relativizeInterval_sentence {α β : Type*} {ℓ k : ℕ} {w : Fin ℓ → α}
    {M : Fin ℓ → Fin ℓ → Prop} {lo hi : Fin k} {ctx : Fin k → Fin ℓ}
    (hlohi : (ctx lo).val ≤ (ctx hi).val)
    {τ : β → WordFOFormula α (k + 1)}
    {u : Fin ((ctx hi).val - (ctx lo).val + 1) → β}
    (hτ : ∀ (z : Fin ℓ) (hz1 : (ctx lo).val ≤ z.val) (hz2 : z.val ≤ (ctx hi).val) (b : β),
      (τ b).Realize w M (Fin.snoc ctx z) ↔ u ⟨z.val - (ctx lo).val, by omega⟩ = b)
    (ν : WordFOFormula β 0) (hν : ν.IsFOPlus) :
    (relativizeInterval lo hi τ ν).Realize w M ctx ↔ List.ofFn u ∈ ν.language := by
  have happ : Fin.append ctx (fun i : Fin 0 =>
      (⟨(ctx lo).val + (Fin.elim0 i : Fin ((ctx hi).val - (ctx lo).val + 1)).val,
        by have := (ctx hi).isLt; omega⟩ : Fin ℓ)) = ctx := by
    funext j
    have h1 : j = Fin.castAdd 0 j := Fin.ext rfl
    conv_lhs => rw [h1, Fin.append_left]
  have hrel := realize_relativizeInterval hlohi hτ ν hν Fin.elim0
  rw [happ] at hrel
  rw [hrel]
  change ν.Realize u (fun _ _ => False) Fin.elim0 ↔
    ν.Realize (fun i : Fin (List.ofFn u).length => (List.ofFn u)[i]) (fun _ _ => False) Fin.elim0
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → β) (g : Fin b → β),
      (∀ t : Fin a, f t = g (Fin.cast hab t)) →
      (ν.Realize f (fun _ _ => False) Fin.elim0 ↔ ν.Realize g (fun _ _ => False) Fin.elim0) := by
    intro a b hab f g hfg; subst hab; have hfg' : f = g := funext hfg; rw [hfg']
  exact hcast (List.length_ofFn (f := u)).symm u _ (fun t => by
    change u t = (List.ofFn u)[t.val]'(by rw [List.length_ofFn]; exact t.isLt)
    rw [List.getElem_ofFn])

/-! ### Structural lemmas on well-matched slices, contexts, and nesting depth -/

/-- Inserting or removing a well-matched middle factor `B` preserves well-matchedness of
`A ++ C`. -/
theorem wellMatched_insert_iff {α : Type*} {V : VPAlphabet α} {A B C : List α}
    (hB : WellMatched V B) :
    WellMatched V (A ++ B ++ C) ↔ WellMatched V (A ++ C) := by
  rw [wellMatched_iff_heightDelta, wellMatched_iff_heightDelta]
  have hB0 : heightDelta V B = 0 := hB.heightDelta_eq_zero
  constructor
  · rintro ⟨h0, hpref⟩
    rw [heightDelta_append, heightDelta_append, hB0, add_zero] at h0
    refine ⟨by rw [heightDelta_append]; exact h0, fun p q hpq => ?_⟩
    rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, hC⟩ | ⟨r, hA, _⟩
    · have hp' : A ++ B ++ C = (A ++ B ++ r) ++ q := by
        rw [hC]; simp only [List.append_assoc]
      have hnn := hpref (A ++ B ++ r) q hp'
      rw [heightDelta_append, heightDelta_append, hB0, add_zero] at hnn
      rw [heightDelta_append]; exact hnn
    · have hp' : A ++ B ++ C = p ++ (r ++ B ++ C) := by
        rw [hA]; simp only [List.append_assoc]
      exact hpref p _ hp'
  · rintro ⟨h0, hpref⟩
    rw [heightDelta_append] at h0
    refine ⟨by rw [heightDelta_append, heightDelta_append, hB0, add_zero]; exact h0,
      fun p q hpq => ?_⟩
    rw [List.append_assoc] at hpq
    rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, hBC⟩ | ⟨r, hA, _⟩
    · rcases List.append_eq_append_iff.mp hBC with ⟨s, rfl, hC⟩ | ⟨s, hB', _⟩
      · have hp' : A ++ C = (A ++ s) ++ q := by rw [hC]; simp only [List.append_assoc]
        have hnn := hpref (A ++ s) q hp'
        rw [heightDelta_append, heightDelta_append, hB0, zero_add]
        rwa [heightDelta_append] at hnn
      · have hA_nn := hpref A C rfl
        have hB_nn := hB.prefix_heightDelta_nonneg r s hB'
        rw [heightDelta_append]; omega
    · have hp' : A ++ C = p ++ (r ++ C) := by rw [hA]; simp only [List.append_assoc]
      exact hpref p _ hp'

/-- Concatenation of two adjacent list slices. -/
theorem slice_concat_ub {α : Type*} (w : List α) {a b c : ℕ}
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

/-- A length-1 list slice is a singleton. -/
theorem slice_single_ub {α : Type*} (w : List α) {i : ℕ} (hi : i < w.length) :
    (w.drop i).take 1 = [w[i]'hi] := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
  have ht0 : t = 0 := by simp at ht₂; omega
  subst ht0; simp

/-- Splitting a slice `w[i..j]` (`i < j`) into `[w[i]] ++ w[i+1..j-1] ++ [w[j]]`. -/
theorem slice_wrap_ub {α : Type*} (w : List α) {i j : Fin w.length} (hij : i.val < j.val) :
    (w.drop i.val).take (j.val - i.val + 1) =
      [w[i]] ++ (w.drop (i.val + 1)).take (j.val - i.val - 1) ++ [w[j]] := by
  have h1 := slice_concat_ub w (a := i.val) (b := j.val) (c := j.val + 1)
    (le_of_lt hij) (Nat.le_succ _) j.isLt
  have h2 := slice_concat_ub w (a := i.val) (b := i.val + 1) (c := j.val)
    (Nat.le_succ _) hij (le_of_lt j.isLt)
  rw [show j.val + 1 - j.val = 1 by omega, slice_single_ub w j.isLt] at h1
  rw [show i.val + 1 - i.val = 1 by omega, slice_single_ub w i.isLt,
    show j.val - (i.val + 1) = j.val - i.val - 1 by omega] at h2
  rw [show j.val - i.val + 1 = j.val + 1 - i.val by omega, h1, h2]
  rfl

/-- Every matched pair `(i, j)` cuts out a well-matched slice `w[i..j]`. -/
theorem wellMatched_slice_of_matchingRel {α : Type*} {V : VPAlphabet α} {w : List α}
    {i j : Fin w.length} (hm : matchingRel V w i j) :
    WellMatched V ((w.drop i.val).take (j.val - i.val + 1)) := by
  rw [slice_wrap_ub w hm.1]; exact .wrap hm.2.1 hm.2.2.1 hm.2.2.2

/-- If `M ≤ matchingRel V w` and every call/return in `[x, y]` has an `M`-partner in `[x, y]`,
then `w[x..y]` is well-matched and `M` agrees with `matchingRel V w` on `[x, y] × [x, y]`. -/
theorem matchingRel_eq_on_slice {α : Type*} {V : VPAlphabet α} {w : List α}
    {M : Fin w.length → Fin w.length → Prop}
    (hsub : ∀ p q, M p q → matchingRel V w p q)
    {x y : Fin w.length} (hxy : x.val ≤ y.val)
    (hcall : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsCall w[z] →
      ∃ z' : Fin w.length, x.val ≤ z'.val ∧ z'.val ≤ y.val ∧ M z z')
    (hret : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsRet w[z] →
      ∃ z' : Fin w.length, x.val ≤ z'.val ∧ z'.val ≤ y.val ∧ M z' z) :
    WellMatched V ((w.drop x.val).take (y.val - x.val + 1)) ∧
    (∀ p q : Fin w.length, x.val ≤ p.val → p.val ≤ y.val → x.val ≤ q.val → q.val ≤ y.val →
      (M p q ↔ matchingRel V w p q)) := by
  let u := (w.drop x.val).take (y.val - x.val + 1)
  have hulen : u.length = y.val - x.val + 1 := by have := y.isLt; simp [u]; omega
  have hwm : WellMatched V u := by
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
      have hi_lt := Nat.lt_of_lt_of_eq i.isLt hulen
      let zi : Fin w.length := ⟨x.val + i.val, by have := y.isLt; omega⟩
      have hzi_val : w[zi] = u[i] := by simp [zi, u]
      obtain ⟨z', hz'1, hz'2, hM⟩ := hcall zi (by dsimp only [zi]; omega)
        (by dsimp only [zi]; omega) (by rwa [hzi_val])
      have hm := hsub zi z' hM
      have hm' := hslice_m zi z' (by dsimp only [zi]; omega) hz'2 hm
      refine ⟨⟨z'.val - x.val, by rw [hulen]; omega⟩, ?_⟩
      convert hm' using 2; dsimp only [zi]; omega
    · intro j hj
      have hj_lt := Nat.lt_of_lt_of_eq j.isLt hulen
      let zj : Fin w.length := ⟨x.val + j.val, by have := y.isLt; omega⟩
      have hzj_val : w[zj] = u[j] := by simp [zj, u]
      obtain ⟨z', hz'1, hz'2, hM⟩ := hret zj (by dsimp only [zj]; omega)
        (by dsimp only [zj]; omega) (by rwa [hzj_val])
      have hm := hsub z' zj hM
      have hm' := hslice_m z' zj hz'1 (by dsimp only [zj]; omega) hm
      refine ⟨⟨z'.val - x.val, by rw [hulen]; omega⟩, ?_⟩
      convert hm' using 2; dsimp only [zj]; omega
  refine ⟨hwm, fun p q hp1 hp2 hq1 hq2 => ⟨hsub p q, fun hm => ?_⟩⟩
  obtain ⟨q', _, _, hM⟩ := hcall p hp1 hp2 hm.2.1
  have hq_eq : q' = q := matchingRel_unique_right (hsub p q' hM) hm
  rwa [← hq_eq]

/-- Converse direction of `matchingRel_eq_on_slice`: if `w[x..y]` is well-matched, then every
call/return in `[x, y]` matches inside `[x, y]` under `matchingRel V w`. -/
theorem wellMatched_slice_matchingRel_partners {α : Type*} {V : VPAlphabet α} {w : List α}
    {x y : Fin w.length} (hxy : x.val ≤ y.val)
    (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))) :
    (∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsCall w[z] →
      ∃ z' : Fin w.length, x.val ≤ z'.val ∧ z'.val ≤ y.val ∧ matchingRel V w z z') ∧
    (∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsRet w[z] →
      ∃ z' : Fin w.length, x.val ≤ z'.val ∧ z'.val ≤ y.val ∧ matchingRel V w z' z) := by
  let u := (w.drop x.val).take (y.val - x.val + 1)
  have hulen : u.length = y.val - x.val + 1 := by have := y.isLt; simp [u]; omega
  have hwm_m := wellMatched_iff_matchingRel.mp hwm
  have hlift : ∀ (a b : Fin u.length), matchingRel V u a b →
      matchingRel V w
        ⟨x.val + a.val, by have := y.isLt; have ha := Nat.lt_of_lt_of_eq a.isLt hulen; omega⟩
        ⟨x.val + b.val, by have := y.isLt; have hb := Nat.lt_of_lt_of_eq b.isLt hulen; omega⟩ := by
    intro a b hab
    have ha_lt := Nat.lt_of_lt_of_eq a.isLt hulen
    have hb_lt := Nat.lt_of_lt_of_eq b.isLt hulen
    refine ⟨by dsimp only; exact Nat.add_lt_add_left hab.1 _, ?_, ?_, ?_⟩
    · have : w[x.val + a.val]'(by have := y.isLt; omega) = u[a] := by simp [u]
      exact this ▸ hab.2.1
    · have : w[x.val + b.val]'(by have := y.isLt; omega) = u[b] := by simp [u]
      exact this ▸ hab.2.2.1
    · have heq : (w.drop (x.val + a.val + 1)).take (x.val + b.val - (x.val + a.val) - 1) =
          (u.drop (a.val + 1)).take (b.val - a.val - 1) := by
        have := y.isLt; have := hab.1
        refine List.ext_getElem (by simp [u]; omega) fun t ht₁ ht₂ => ?_
        simp only [u, List.getElem_take, List.getElem_drop]
        congr 1; omega
      simpa only [Fin.val_mk, heq] using hab.2.2.2
  constructor
  · intro z hz1 hz2 hcall
    let zi : Fin u.length := ⟨z.val - x.val, by rw [hulen]; omega⟩
    have hzi : u[zi] = w[z] := by
      have hzlt : z.val - x.val < ((w.drop x.val).take (y.val - x.val + 1)).length := by
        have : ((w.drop x.val).take (y.val - x.val + 1)).length = u.length := rfl
        rw [this, hulen]; omega
      change ((w.drop x.val).take (y.val - x.val + 1))[z.val - x.val]'hzlt = w[z]
      rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    obtain ⟨b, hb⟩ := hwm_m.1 zi (by rwa [hzi])
    have hb_lt := Nat.lt_of_lt_of_eq b.isLt hulen
    have hm := hlift zi b hb
    have hzi_eq : (⟨x.val + zi.val, by
        have := y.isLt; have hzl := Nat.lt_of_lt_of_eq zi.isLt hulen; omega⟩ : Fin w.length) = z :=
      Fin.ext (by dsimp only [zi]; omega)
    rw [hzi_eq] at hm
    exact ⟨⟨x.val + b.val, by have := y.isLt; omega⟩, by dsimp only; omega,
      by dsimp only; omega, hm⟩
  · intro z hz1 hz2 hret
    let zj : Fin u.length := ⟨z.val - x.val, by rw [hulen]; omega⟩
    have hzj : u[zj] = w[z] := by
      have hzlt : z.val - x.val < ((w.drop x.val).take (y.val - x.val + 1)).length := by
        have : ((w.drop x.val).take (y.val - x.val + 1)).length = u.length := rfl
        rw [this, hulen]; omega
      change ((w.drop x.val).take (y.val - x.val + 1))[z.val - x.val]'hzlt = w[z]
      rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    obtain ⟨a, ha⟩ := hwm_m.2 zj (by rwa [hzj])
    have ha_lt := Nat.lt_of_lt_of_eq a.isLt hulen
    have hm := hlift a zj ha
    have hzj_eq : (⟨x.val + zj.val, by
        have := y.isLt; have hzl := Nat.lt_of_lt_of_eq zj.isLt hulen; omega⟩ : Fin w.length) = z :=
      Fin.ext (by dsimp only [zj]; omega)
    rw [hzj_eq] at hm
    exact ⟨⟨x.val + a.val, by have := y.isLt; omega⟩, by dsimp only; omega,
      by dsimp only; omega, hm⟩

/-- Context factor properties: if `x ≤ x' < y' ≤ y`, `M ≤ matchingRel V w`, `M x y`, `M x' y'`,
and every call in `[x, x'] ∪ [y', y]` has an `M`-partner in `[x, x'] ∪ [y', y]`, then
`(w[x..x'], w[y'..y])` is a positive-delta `Context V` and `M` agrees with `matchingRel V w` on
`([x, x'] ∪ [y', y])²`. -/
theorem matchingRel_eq_on_ctx {α : Type*} {V : VPAlphabet α} {w : List α}
    {M : Fin w.length → Fin w.length → Prop}
    (hsub : ∀ p q, M p q → matchingRel V w p q)
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hMxy : M x y) (hMx'y' : M x' y')
    (hcall : ∀ z : Fin w.length,
      ((x.val ≤ z.val ∧ z.val ≤ x'.val) ∨ (y'.val ≤ z.val ∧ z.val ≤ y.val)) → V.IsCall w[z] →
      ∃ z' : Fin w.length,
        ((x.val ≤ z'.val ∧ z'.val ≤ x'.val) ∨ (y'.val ≤ z'.val ∧ z'.val ≤ y.val)) ∧ M z z') :
    WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
        (w.drop y'.val).take (y.val - y'.val + 1)) ∧
    0 < heightDelta V ((w.drop x.val).take (x'.val - x.val + 1)) ∧
    (∀ p q : Fin w.length,
      ((x.val ≤ p.val ∧ p.val ≤ x'.val) ∨ (y'.val ≤ p.val ∧ p.val ≤ y.val)) →
      ((x.val ≤ q.val ∧ q.val ≤ x'.val) ∨ (y'.val ≤ q.val ∧ q.val ≤ y.val)) →
      (M p q ↔ matchingRel V w p q)) := by
  have hmxy := hsub x y hMxy
  have hmx'y' := hsub x' y' hMx'y'
  have hwm_outer := wellMatched_slice_of_matchingRel hmxy
  have hsp : (w.drop x.val).take (y.val - x.val + 1) =
      (w.drop x.val).take (x'.val - x.val + 1) ++
        (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) ++
        (w.drop y'.val).take (y.val - y'.val + 1) := by
    have h1 := slice_concat_ub w (a := x.val) (b := y'.val) (c := y.val + 1)
      (by omega) (by omega) y.isLt
    have h2 := slice_concat_ub w (a := x.val) (b := x'.val + 1) (c := y'.val)
      (by omega) hx'y' (le_of_lt y'.isLt)
    rw [show y.val + 1 - x.val = y.val - x.val + 1 by omega,
      show y.val + 1 - y'.val = y.val - y'.val + 1 by omega] at h1
    rw [show x'.val + 1 - x.val = x'.val - x.val + 1 by omega,
      show y'.val - (x'.val + 1) = y'.val - x'.val - 1 by omega] at h2
    rw [h1, h2]
  rw [hsp, wellMatched_insert_iff hmx'y'.2.2.2] at hwm_outer
  have hdelta_pos : 0 < heightDelta V ((w.drop x.val).take (x'.val - x.val + 1)) := by
    have hspL : (w.drop x.val).take (x'.val - x.val + 1) =
        (w.drop x.val).take (x'.val - x.val) ++ [w[x']] := by
      have h1 := slice_concat_ub w (a := x.val) (b := x'.val) (c := x'.val + 1)
        hxx' (Nat.le_succ _) x'.isLt
      rw [show x'.val + 1 - x'.val = 1 by omega, slice_single_ub w x'.isLt,
        show x'.val + 1 - x.val = x'.val - x.val + 1 by omega] at h1
      exact h1
    have hnn := (wellMatched_iff_heightDelta.mp hwm_outer).2 ((w.drop x.val).take (x'.val - x.val))
      ([w[x']] ++ (w.drop y'.val).take (y.val - y'.val + 1))
      (by rw [hspL, List.append_assoc])
    rw [hspL, heightDelta_append, heightDelta_singleton, V.letterDelta_call hmx'y'.2.1]
    omega
  refine ⟨hwm_outer, hdelta_pos, fun p q hp hq => ⟨hsub p q, fun hm => ?_⟩⟩
  obtain ⟨q', _, hM⟩ := hcall p hp hm.2.1
  have hq_eq : q' = q := matchingRel_unique_right (hsub p q' hM) hm
  rwa [← hq_eq]

/-- Converse of `matchingRel_eq_on_ctx` when `M = matchingRel V w`: every call in
`[x, x'] ∪ [y', y]` matches inside `[x, x'] ∪ [y', y]`. -/
theorem matchingRel_ctx_partners {α : Type*} {V : VPAlphabet α} {w : List α}
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y') :
    ∀ z : Fin w.length,
      ((x.val ≤ z.val ∧ z.val ≤ x'.val) ∨ (y'.val ≤ z.val ∧ z.val ≤ y.val)) → V.IsCall w[z] →
      ∃ z' : Fin w.length,
        ((x.val ≤ z'.val ∧ z'.val ≤ x'.val) ∨ (y'.val ≤ z'.val ∧ z'.val ≤ y.val)) ∧
        matchingRel V w z z' := by
  intro z hz hcall
  have hwm_outer := wellMatched_slice_of_matchingRel hmxy
  obtain ⟨z', hz'1, hz'2, hmzz'⟩ :=
    (wellMatched_slice_matchingRel_partners (le_of_lt hmxy.1) hwm_outer).1 z
      (by omega) (by omega) hcall
  refine ⟨z', ?_, hmzz'⟩
  by_contra hmid
  have hlt1 : x'.val < z'.val := by omega
  have hlt2 : z'.val < y'.val := by omega
  rcases hz with ⟨_, hzx'⟩ | ⟨hy'z, _⟩
  · by_cases hzeq : z = x'
    · subst hzeq
      have := matchingRel_unique_right hmzz' hmx'y'
      rw [this] at hlt2; exact lt_irrefl _ hlt2
    · have hcross := matchingRel_no_cross hmzz' hmx'y' (by omega) hlt1
      omega
  · have := hmzz'.1; omega

/-- Wrapping a single `.wrap` block of nesting depth `≤ d + 1` flanked by hills of depth `≤ d`
still has nesting depth `≤ d + 1`. -/
theorem nestingDepth_wrap_hills_le {α : Type*} {V : VPAlphabet α} {d : ℕ}
    {a b a₁ b₁ : α} (ha : V.IsCall a) (hb : V.IsRet b)
    (ha₁ : V.IsCall a₁) (hb₁ : V.IsRet b₁)
    (x y mid : WellMatchedWord V)
    (hx : nestingDepth x ≤ d) (hy : nestingDepth y ≤ d)
    (hw₁ : nestingDepth ((Context.ofCallRet ha₁ hb₁).apply mid) ≤ d + 1) :
    nestingDepth ((Context.ofCallRet ha hb).apply
      (x * (Context.ofCallRet ha₁ hb₁).apply mid * y)) ≤ d + 1 := by
  set w₁ := (Context.ofCallRet ha₁ hb₁).apply mid
  set inner := x * w₁ * y
  have hinner_le : nestingDepth inner ≤ d + 1 := by
    simp only [inner, nestingDepth_mul]; omega
  rcases lt_or_eq_of_le hinner_le with hlt | heq
  · exact (nestingDepth_wrap_le_succ ha hb inner).trans (by omega)
  · have hno : ¬ ∃ u v : WellMatchedWord V,
        inner = u * v ∧ nestingDepth u = nestingDepth inner ∧
        nestingDepth v = nestingDepth inner := by
      rintro ⟨u, v, huv, hdu, hdv⟩
      rw [heq] at hdu hdv
      by_cases hlen_u : u.val.length ≤ x.val.length
      · have hu_inf : x.val = [] ++ u.val ++ x.val.drop u.val.length := by
          have h1 := congrArg (fun l => l.take u.val.length) (congrArg WellMatchedWord.val huv)
          simp only [inner, WellMatchedWord.mul_val, List.append_assoc, List.take_left,
            List.take_append_of_le_length hlen_u] at h1
          simp only [List.nil_append]
          conv_lhs => rw [← List.take_append_drop u.val.length x.val, h1]
        have hle := nestingDepth_le_of_wellMatched_infix x.prop u hu_inf
        change nestingDepth u ≤ nestingDepth x at hle
        omega
      · have hlen_ge : (x.val ++ w₁.val).length ≤ u.val.length := by
          by_contra hlt_u
          have h1 := congrArg WellMatchedWord.val huv
          simp only [inner, WellMatchedWord.mul_val, List.append_assoc] at h1
          let p := w₁.val.take (u.val.length - x.val.length)
          let q := w₁.val.drop (u.val.length - x.val.length)
          have hw1_eq : w₁.val = p ++ q := (List.take_append_drop _ _).symm
          have hu_eq : u.val = x.val ++ p := by
            have htk := congrArg (List.take u.val.length) h1
            rw [List.take_left, List.take_append,
              List.take_of_length_le (by omega : x.val.length ≤ u.val.length),
              List.take_append_of_le_length (by simp at hlt_u; omega)] at htk
            exact htk.symm
          have hp0 : heightDelta V p = 0 := by
            have := congrArg (heightDelta V) hu_eq
            rw [u.prop.heightDelta_eq_zero, heightDelta_append, x.prop.heightDelta_eq_zero,
              zero_add] at this
            exact this.symm
          have hmid_val : w₁.val = [a₁] ++ mid.val ++ [b₁] := Context.ofCallRet_apply ha₁ hb₁ mid
          have hp_lt_w1 : p.length < w₁.val.length := by
            simp only [p, List.length_take]; simp at hlt_u; omega
          have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by
            simp only [p, List.length_take]; simp at hlt_u; omega)
          cases hp_c : p with
          | nil => exact hp_ne hp_c
          | cons c p' =>
            have hc_eq : c = a₁ := by
              have h0 := congrArg (fun l => l[0]?) (hmid_val.symm.trans (hw1_eq.trans
                (by rw [hp_c])))
              simpa using h0.symm
            subst hc_eq
            have hp'_pre : mid.val = p' ++ mid.val.drop p'.length := by
              have hlen_p' : p'.length ≤ mid.val.length := by
                have := congrArg List.length hmid_val
                simp only [List.length_append, List.length_singleton] at this
                have : p'.length + 1 = p.length := by rw [hp_c]; rfl
                omega
              have htk := congrArg (fun l => (l.drop 1).take p'.length)
                (hmid_val.symm.trans (hw1_eq.trans (by rw [hp_c])))
              simp only [List.cons_append, List.drop_succ_cons, List.drop_zero,
                List.nil_append] at htk
              rw [List.take_append_of_le_length hlen_p', List.take_left] at htk
              conv_lhs => rw [← List.take_append_drop p'.length mid.val, htk]
            have hnn := mid.prop.prefix_heightDelta_nonneg p' _ hp'_pre
            rw [hp_c, heightDelta_cons, V.letterDelta_call ha₁] at hp0
            omega
        have hv_inf :
            y.val = y.val.take (u.val.length - (x.val ++ w₁.val).length) ++ v.val ++ [] := by
          have hdr := congrArg (List.drop u.val.length) (congrArg WellMatchedWord.val huv)
          simp only [inner, WellMatchedWord.mul_val] at hdr
          rw [List.drop_left, List.drop_append,
            List.drop_eq_nil_of_le hlen_ge, List.nil_append] at hdr
          simp only [List.append_nil]
          conv_lhs =>
            rw [← List.take_append_drop (u.val.length - (x.val ++ w₁.val).length) y.val, hdr]
        have hle := nestingDepth_le_of_wellMatched_infix y.prop v hv_inf
        change nestingDepth v ≤ nestingDepth y at hle
        omega
    have hwrap := nestingDepth_wrap ha hb inner
    split_ifs at hwrap
    omega

/-- In any nesting-maximal `WordStair` `s` of a wrapped word (`s.height ≥ 1`) with
`nestingDepth s.toWord ≤ d + 1`, every interior hill `s.hillLeft j`, `s.hillRight j`
(`1 ≤ j < s.height`) has nesting depth `≤ d`, and the bottom word `(s.suffix s.height).toWord`
consists solely of internal letters. -/
theorem exists_nestingMaximal_bottom_hills {α : Type*} {V : VPAlphabet α} {d : ℕ}
    {s : WordStair V} (hnm : s.IsNestingMaximal) (hnd : nestingDepth s.toWord ≤ d + 1) :
    (∀ j, 1 ≤ j → j < s.height →
      nestingDepth (s.hillLeft j) ≤ d ∧ nestingDepth (s.hillRight j) ≤ d) ∧
    (∀ c ∈ (s.suffix s.height).toWord.val, V.IsInt c) := by
  constructor
  · intro j hj1 hjlt
    have hmono : ∀ i ≤ s.height, nestingDepth (s.wrappedWord i) ≤ d + 1 := by
      intro i hi
      induction i with
      | zero => rw [← s.nestingDepth_toWord_eq_wrappedWord_zero hnm]; exact hnd
      | succ i ih => exact (s.wrappedWord_ge_next hnm i (by omega)).1.trans (ih (by omega))
    have hle_prev := (s.wrappedWord_ge_next hnm (j - 1) (by omega)).1
    have hprev_bd := hmono (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hle_prev
    rcases eq_or_lt_of_le hle_prev with heq | hlt
    · have hhh := s.hill_lt_of_eq_wrappedWord hnm (j - 1) (by omega) (by
        rw [show j - 1 + 1 = j by omega]; exact heq.symm)
      rw [show j - 1 + 1 = j by omega] at hhh
      exact ⟨by omega, by omega⟩
    · have hj_le : nestingDepth (s.wrappedWord j) ≤ d := by omega
      have hstep : ∀ (t : WordStair V) (i : ℕ), i < t.height →
          t.IsNestingMaximal →
          nestingDepth (t.hillLeft i) ≤ nestingDepth (t.wrappedWord i) ∧
          nestingDepth (t.hillRight i) ≤ nestingDepth (t.wrappedWord i) := by
        intro t
        induction t with
        | base _ _ => intro i hi; simp at hi
        | step x y a b ha hb rest iht =>
          intro i hi htnm
          cases i with
          | zero =>
            simp only [WordStair.hillLeft_step_zero,
              WordStair.hillRight_step_zero,
                  WordStair.wrappedWord_step_zero]
            have h1 := htnm.1
            have h2 : (Context.ofPair x y).apply ((Context.ofCallRet ha hb).apply rest.toWord) =
                x * (Context.ofCallRet ha hb).apply rest.toWord * y :=
              WellMatchedWord.ext (by simp [Context.apply_val, List.append_assoc])
            rw [h2, nestingDepth_mul, nestingDepth_mul] at h1
            exact ⟨by omega, by omega⟩
          | succ i =>
            exact iht i (by simp at hi; omega) htnm.2
      have hbd := hstep s j hjlt hnm
      exact ⟨hbd.1.trans hj_le, hbd.2.trans hj_le⟩
  · clear hnm hnd
    induction s with
    | base w' hw' => exact hw'
    | step _ _ _ _ _ _ rest ih =>
      simpa only [WordStair.height_base, WordStair.height_step, Nat.one_add, WordStair.suffix_zero,
        WordStair.suffix_step_succ] using ih

end Papers.arxiv_2302_13116
