module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.FracturePipeline
public import Papers.arxiv_2301_01696.GridMinorPoly
public import Papers.arxiv_2301_01696.ParityW1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4 Infrastructure: RE Tree Search and Odd-Linear-Combination Gadget Pipeline

This module provides the shared computability and reduction bridge used by all four Section 4
hardness constructions (Case H unbounded 2-paths, Case H closed strong `hal`-gadgets, Case Star,
and Case Fork):

1. `GridMinorCert.IsValid.k_le_graphSize`: any valid `k × k` grid-minor certificate satisfies
   `k ≤ graphSize c.pattern`.
2. `re_find_computable`: given `IsRecursivelyEnumerable 𝒯` and a computable witness finder
   `check : ℕ × Graph → Option Gad` succeeding for every `k ≥ 2`, produces a computable family
   `k ↦ (T_k, gad_k)` with `T_k ∈ 𝒯` and `check (k, T_k) = some gad_k` for all `k ≥ 2`.
3. `parityW1Hard_paritySub_of_computableOddLinComb`: combines `GridMinorPoly` with an
   odd-2-block-fracture linear combination gadget built from a computable family `fam : ℕ → Fam`,
   yielding `ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯)`.
4. `parityW1Hard_paritySub_of_computableGadgetFamily`: single-fracture specialization of (3)
   used directly by Case H (strong `hal`-gadgets), Case Star, and Case Fork.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Basic Arithmetic & Encoding Computability Helpers -/

section Helpers

private theorem bits_two_pow_sub_one (n : ℕ) : (2 ^ n - 1).bits = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have heq : 2 ^ (m + 1) - 1 = Nat.bit true (2 ^ m - 1) := by
      rw [Nat.bit_val, pow_succ']; simp; omega
    rw [heq, Nat.bits_append_bit _ _ (fun _ => rfl), ih, List.replicate_succ]

private theorem computable_nat_pow2_re : Computable (fun n : ℕ => 2 ^ n) := by
  have hstep : Computable (fun p : ℕ × (ℕ × ℕ) => 2 * p.2.2) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to_comp
  have hr : Partrec (fun n : ℕ =>
      Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
        (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) n) :=
    Partrec.nat_rec Computable.id (Computable.const 1) hstep.partrec.to₂
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) n) :=
    hr.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ m ih =>
        change (Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
          (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) m).bind
          (fun acc => Part.some (2 * acc)) = _
        rw [ih]; simp [Part.bind_some]
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      change 2 * Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) m = 2 ^ (m + 1)
      rw [ih, pow_succ']

private theorem isComputable_nat_pow2_sub_one :
    IsComputable (fun n : ℕ => 2 ^ n - 1) encNat encNat :=
  isComputable_nat_of_computable
    (Computable₂.comp Primrec.nat_sub.to_comp.to₂ computable_nat_pow2_re (Computable.const 1))

/-- Converting binary `encNat` to unary `encUnary` is `IsComputable` (via `n ↦ (2^n - 1).bits`). -/
theorem isComputable_binary_to_unary : IsComputable (id : ℕ → ℕ) encNat encUnary := by
  rcases isComputable_iff.mp isComputable_nat_pow2_sub_one with ⟨k, State, hFin, tm, htm⟩
  refine isComputable_iff.mpr ⟨k, State, hFin, tm, fun n => ?_⟩
  have h := htm n
  have heq : encNat (2 ^ n - 1) = encUnary n := by
    rw [encNat_apply, bits_two_pow_sub_one]; rfl
  rwa [heq] at h

private theorem isComputable_nat_pow2_re : IsComputable (fun n : ℕ => 2 ^ n) encNat encNat :=
  isComputable_nat_of_computable computable_nat_pow2_re

private theorem isComputable_nat_sq_re : IsComputable (fun n : ℕ => n * n) encNat encNat :=
  isComputable_nat_of_computable (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp

private theorem primrec_encUnary_re : Primrec (fun n : ℕ => encUnary n) :=
  primrec_encUnary

private theorem primrec_frame_re : Primrec (frame : List Bool → List Bool) := by
  have hmap : Primrec (fun w : List Bool => w.flatMap fun b => [true, b]) := by
    have hstep : Primrec (fun p : List Bool × (Bool × List Bool) =>
        true :: p.2.1 :: p.2.2) :=
      Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    have hfold : Primrec (fun w : List Bool =>
        w.foldr (fun b acc => true :: b :: acc) ([] : List Bool)) :=
      Primrec.list_foldr Primrec.id (Primrec.const ([] : List Bool)) hstep.to₂
    refine hfold.of_eq fun w => ?_
    induction w with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, ih]
  exact (Primrec.list_append.comp hmap (Primrec.const [false])).of_eq fun _ => rfl

private theorem primrec_encPair_unary :
    Primrec (fun p : ℕ × ℕ => encPair encUnary encUnary p) := by
  have h1 : Primrec (fun p : ℕ × ℕ => frame (encUnary p.1) ++ encUnary p.2) :=
    Primrec.list_append.comp (primrec_frame_re.comp (primrec_encUnary_re.comp Primrec.fst))
      (primrec_encUnary_re.comp Primrec.snd)
  exact h1.of_eq fun _ => rfl

private theorem zmod2_natCast_eq_one_iff_odd_re (n : ℕ) : ((n : ZMod 2) = 1) ↔ Odd n := by
  have h1 : ((n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ (2 : ℤ) ∣ (1 - (n : ℤ)) :=
    ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) 1 2
  simp only [Int.cast_natCast, Int.cast_one] at h1
  rw [h1]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨(-k).toNat, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨-(k : ℤ), by omega⟩

private theorem zmod2_natCast_eq_of_odd_iff {a b : ℕ} (h : Odd a ↔ Odd b) :
    (a : ZMod 2) = (b : ZMod 2) := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (a : ZMod 2) with ha | ha <;> rcases hz (b : ZMod 2) with hb | hb
  · rw [ha, hb]
  · exfalso
    have ho : Odd a := h.mpr ((zmod2_natCast_eq_one_iff_odd_re b).mp hb)
    have h1 := (zmod2_natCast_eq_one_iff_odd_re a).mpr ho
    rw [ha] at h1; exact zero_ne_one h1
  · exfalso
    have ho : Odd b := h.mp ((zmod2_natCast_eq_one_iff_odd_re a).mp ha)
    have h1 := (zmod2_natCast_eq_one_iff_odd_re b).mpr ho
    rw [hb] at h1; exact zero_ne_one h1
  · rw [ha, hb]

private theorem odd_countP_flatMap_range_re {α : Type*} (n : ℕ) (f : ℕ → List α) (p : α → Bool) :
    Odd (((List.range n).flatMap f).countP p) ↔ Odd (∑ i : Fin n, (f i.1).countP p) := by
  have hcnt : ((List.range n).flatMap f).countP p = ∑ i : Fin n, (f i.1).countP p := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.countP_append, ih, List.flatMap_singleton,
        Fin.sum_univ_castSucc]; rfl
  rw [hcnt]

private theorem odd_countP_map_range_re {α : Type*} (n : ℕ) (f : ℕ → α) (p : α → Bool) :
    Odd (((List.range n).map f).countP p) ↔
      Odd (∑ i : Fin n, if p (f i.1) = true then 1 else 0) := by
  have hcnt : ((List.range n).map f).countP p =
      ∑ i : Fin n, if p (f i.1) = true then 1 else 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.countP_append, ih, List.map_singleton,
        List.countP_singleton, Fin.sum_univ_castSucc]; simp
  rw [hcnt]

/-- Any valid `k × k` grid-minor certificate satisfies `k ≤ graphSize c.pattern`. -/
theorem GridMinorCert.IsValid.k_le_graphSize {c : GridMinorCert} (hc : c.IsValid) :
    c.k ≤ graphSize c.pattern := by
  classical
  rcases hc with ⟨hk2, hnodup, hbounds, hnonempty, _, _, _⟩
  let pick (i : Fin c.k) : {v // v ∈ c.pattern.vertices} :=
    let q := (hnonempty i.1 0 i.2 (by omega)).choose
    let hq := (hnonempty i.1 0 i.2 (by omega)).choose_spec
    ⟨q, (hbounds (q, (i.1, 0)) hq).1⟩
  have hinj : Function.Injective pick := fun i j h => by
    have hqi := (hnonempty i.1 0 i.2 (by omega)).choose_spec
    have hqj := (hnonempty j.1 0 j.2 (by omega)).choose_spec
    have hval : (pick i).1 = (pick j).1 := congrArg Subtype.val h
    have hc1 := cellCoord_eq_of_mem hnodup hqi
    have hc2 := cellCoord_eq_of_mem hnodup hqj
    have heq : ((i.1, 0) : ℕ × ℕ) = (j.1, 0) := by
      rw [← hc1, ← hc2]; exact congrArg (cellCoord c.cell) hval
    exact Fin.ext (congrArg Prod.fst heq)
  have hcard : c.k ≤ c.pattern.distinctVertices.length := by
    calc c.k = Fintype.card (Fin c.k) := (Fintype.card_fin c.k).symm
      _ ≤ Fintype.card {v // v ∈ c.pattern.vertices} := Fintype.card_le_of_injective pick hinj
      _ = c.pattern.distinctVertices.length := by
          rw [Fintype.card_congr c.pattern.vertexEquiv.symm, Fintype.card_fin]
  exact hcard.trans (Nat.le_add_right _ _)

end Helpers

/-! ### 2. Computable Search Over a Recursively Enumerable Graph Class -/

section RESearch

/-- Given a recursively enumerable graph class `𝒯` and a computable witness finder
`check : ℕ × Graph → Option Gad` such that for every `k ≥ 2` some `T ∈ 𝒯` satisfies
`(check (k, T)).isSome = true`, constructs a computable family `k ↦ (T_k, gad_k)` with
`T_k ∈ 𝒯` and `check (k, T_k) = some gad_k` for all `k ≥ 2`. -/
theorem re_find_computable {𝒯 : Set Graph} {Gad : Type} [Inhabited Gad]
    {encGad : Gad ↪ List Bool}
    (hRE : IsRecursivelyEnumerable 𝒯)
    {check : ℕ × Graph → Option Gad}
    (hcheck : IsComputable check (encPair encUnary encGraph) (encOption encGad))
    (hex : ∀ k ≥ 2, ∃ T ∈ 𝒯, (check (k, T)).isSome = true) :
    ∃ (fam : ℕ → Graph × Gad),
      IsComputable fam encUnary (encPair encGraph encGad) ∧
      ∀ k ≥ 2, (fam k).1 ∈ 𝒯 ∧ check (k, (fam k).1) = some (fam k).2 := by
  have hne : 𝒯 ≠ ∅ := by
    intro hemp
    obtain ⟨T, hT, _⟩ := hex 2 le_rfl
    rw [hemp] at hT; exact hT
  rcases hRE with hemp | ⟨enum, henum, hrange⟩
  · exact absurd hemp hne
  have hex_n : ∀ k : ℕ, ∃ n : ℕ, (check (max 2 k, enum n)).isSome = true := fun k => by
    obtain ⟨T, hT, hok⟩ := hex (max 2 k) (le_max_left 2 k)
    rw [← hrange] at hT
    rcases hT with ⟨n, rfl⟩
    exact ⟨n, hok⟩
  let max2 : ℕ → ℕ := fun k => max 2 k
  have hmax2_poly : ComputableInPolyTime max2 encUnary encUnary := by
    have hlt := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary) (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite hlt (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
      fun k => by
        congr 1; dsimp only [max2]
        by_cases h : k < 2 <;> simp [h] <;> omega
  have hisSome_poly : ComputableInPolyTime (Option.isSome : Option Gad → Bool)
      (encOption encGad) encBool :=
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.id' (encIn := encOption encGad)).optionElimWithInput
        (body := fun _ _ => true)
        (ComputableInPolyTime.const (encIn := encOption encGad) false)
        (ComputableInPolyTime.const (encIn := encPair (encOption encGad) encGad) true))
      fun o => by cases o <;> rfl
  let found (p : ℕ × ℕ) : Bool := (check (max2 p.1, enum p.2)).isSome
  have hfound_tm : IsComputable found (encPair encUnary encUnary) encBool := by
    have hp1 : IsComputable (fun p : ℕ × ℕ => max2 p.1) (encPair encUnary encUnary) encUnary :=
      (hmax2_poly.comp (ComputableInPolyTime.fst encUnary encUnary)).isComputable
    have hp2 : IsComputable (fun p : ℕ × ℕ => enum p.2) (encPair encUnary encUnary) encGraph :=
      henum.comp (ComputableInPolyTime.snd encUnary encUnary).isComputable
    exact hisSome_poly.isComputable.comp (hcheck.comp (hp1.prod hp2))
  have hfound_comp : Computable found :=
    hfound_tm.computable primrec_encPair_unary.to_comp
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [true]))
        (Primrec.const true) (Primrec.const false)).to_comp
      (fun b => by cases b <;> rfl)
  let nOf (k : ℕ) : ℕ := Nat.find (hex_n k)
  have hnOf_comp : Computable nOf := by
    have hr : Partrec (fun k : ℕ => Nat.rfind fun n => Part.some (found (k, n))) :=
      Partrec.rfind hfound_comp.partrec.to₂
    refine hr.of_eq fun k => ?_
    change Nat.rfind (fun n => Part.some (found (k, n))) = Part.some (Nat.find (hex_n k))
    rw [Part.eq_some_iff]
    exact (Nat.mem_rfind (p := fun n => Part.some (found (k, n)))).mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec (hex_n k)).symm, fun {m} hm =>
        Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hex_n k) hm)).symm⟩
  have hnOf_unary : IsComputable nOf encUnary encUnary :=
    isComputable_binary_to_unary.comp
      ((isComputable_nat_of_computable hnOf_comp).comp
        ComputableInPolyTime.unary_to_binary.isComputable)
  have htree_comp : IsComputable (fun k => enum (nOf k)) encUnary encGraph :=
    henum.comp hnOf_unary
  have hopt_comp : IsComputable (fun k => check (max2 k, enum (nOf k)))
      encUnary (encOption encGad) :=
    hcheck.comp (hmax2_poly.isComputable.prod htree_comp)
  have hgetD_poly : ComputableInPolyTime (fun o : Option Gad => o.getD default)
      (encOption encGad) encGad :=
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.id' (encIn := encOption encGad)).optionElimWithInput
        (body := fun _ x => x)
        (ComputableInPolyTime.const default)
        (ComputableInPolyTime.snd (encOption encGad) encGad))
      fun o => by cases o <;> rfl
  let fam (k : ℕ) : Graph × Gad := (enum (nOf k), (check (max2 k, enum (nOf k))).getD default)
  refine ⟨fam, htree_comp.prod (hgetD_poly.isComputable.comp hopt_comp), fun k hk => ?_⟩
  have hmem : enum (nOf k) ∈ 𝒯 := by rw [← hrange]; exact ⟨nOf k, rfl⟩
  have hok : (check (max2 k, enum (nOf k))).isSome = true := Nat.find_spec (hex_n k)
  have hm2 : max2 k = k := Nat.max_eq_right hk
  rw [hm2] at hok
  rcases Option.isSome_iff_exists.mp hok with ⟨g, hg⟩
  refine ⟨hmem, ?_⟩
  dsimp only [fam]
  rw [hm2, hg]; rfl

end RESearch

/-! ### 3. Odd 2-Block Fracture Linear Combination Pipeline -/

section OddLinCombPipeline

/-- Swapping `∑ σ (2-block)` and `∑ ρ (2-block)` shows that any 2-block fracture linear
combination with odd total weight recovers `⊕cp-Hom(Q → G)` modulo 2. -/
theorem odd_colHomCount_iff_sum_twoBlock_lincomb
    {V W : Type*} [Fintype V] [Finite W] {Q : SimpleGraph V}
    (hQ : NoIsolated Q) (Gc : QColouredGraph Q W)
    (a : Fracture Q → ℕ)
    (hodd : Odd (∑ ρ : Fracture Q, if ∀ v, ρ.numBlocks v ≤ 2 then a ρ else 0)) :
    Odd (∑ σ : Fracture Q,
      if ∀ v, σ.numBlocks v ≤ 2 then
        ∑ ρ : Fracture Q,
          if ∀ v, ρ.numBlocks v ≤ 2 then
            a ρ * colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
          else 0
      else 0) ↔
    Odd (colHomCount (QColouredGraph.id Q) Gc) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rw [← zmod2_natCast_eq_one_iff_odd_re, ← zmod2_natCast_eq_one_iff_odd_re]
  have hoddZ : ((∑ ρ : Fracture Q, if ∀ v, ρ.numBlocks v ≤ 2 then a ρ else 0 : ℕ) : ZMod 2) = 1 :=
    (zmod2_natCast_eq_one_iff_odd_re _).mpr hodd
  have hswap :
      (∑ σ : Fracture Q,
        if ∀ v, σ.numBlocks v ≤ 2 then
          ∑ ρ : Fracture Q,
            if ∀ v, ρ.numBlocks v ≤ 2 then
              a ρ * colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
            else 0
        else 0) =
      ∑ ρ : Fracture Q,
        if ∀ v, ρ.numBlocks v ≤ 2 then
          a ρ * ∑ σ : Fracture Q,
            if ∀ v, σ.numBlocks v ≤ 2 then
              colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
            else 0
        else 0 := by
    calc _ = ∑ σ : Fracture Q, ∑ ρ : Fracture Q,
          if (∀ v, σ.numBlocks v ≤ 2) ∧ (∀ v, ρ.numBlocks v ≤ 2) then
            a ρ * colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
          else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : ∀ v, σ.numBlocks v ≤ 2
          · simp [hσ]
          · simp [hσ]
      _ = ∑ ρ : Fracture Q, ∑ σ : Fracture Q,
          if (∀ v, σ.numBlocks v ≤ 2) ∧ (∀ v, ρ.numBlocks v ≤ 2) then
            a ρ * colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
          else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hρ : ∀ v, ρ.numBlocks v ≤ 2
          · simp only [hρ, implies_true, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hσ : ∀ v, σ.numBlocks v ≤ 2 <;> simp [hσ]
          · simp [hρ]
  rw [hswap]
  have htermZ : ∀ ρ : Fracture Q, (∀ v, ρ.numBlocks v ≤ 2) →
      ((∑ σ : Fracture Q,
        if ∀ v, σ.numBlocks v ≤ 2 then
          colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
        else 0 : ℕ) : ZMod 2) =
      (colHomCount (QColouredGraph.id Q) Gc : ZMod 2) := fun ρ hρ =>
    zmod2_natCast_eq_of_odd_iff (odd_colHomCount_iff_sum_twoBlock_colEmb hQ Gc ρ hρ).symm
  have hcast :
      ((∑ ρ : Fracture Q,
        if ∀ v, ρ.numBlocks v ≤ 2 then
          a ρ * ∑ σ : Fracture Q,
            if ∀ v, σ.numBlocks v ≤ 2 then
              colEmbCount (canonicalCol Q ρ) (fiberProduct Gc (canonicalCol Q σ))
            else 0
        else 0 : ℕ) : ZMod 2) =
      ((∑ ρ : Fracture Q, if ∀ v, ρ.numBlocks v ≤ 2 then a ρ else 0 : ℕ) : ZMod 2) *
        (colHomCount (QColouredGraph.id Q) Gc : ZMod 2) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hρ : ∀ v, ρ.numBlocks v ≤ 2
    · simp only [hρ, implies_true, ↓reduceIte, ← htermZ ρ hρ]; push_cast; rfl
    · simp [hρ]
  rw [hcast, hoddZ, one_mul]

private theorem computableInPolyTime_applyPadMode_re (padMode : Option Bool) :
    ComputableInPolyTime (applyPadMode padMode) encCpHomInstance encCpHomInstance := by
  cases padMode with
  | none => exact ComputableInPolyTime.id'
  | some b => exact computableInPolyTime_padColorClasses b

private theorem nonFirstPairs_length_le_re (Q : Graph) :
    (nonFirstPairs Q).length ≤ graphSize Q * graphSize Q := by
  have hsub : (nonFirstPairs Q).toFinset ⊆
      Q.distinctVertices.toFinset ×ˢ Q.distinctVertices.toFinset := by
    intro p hp
    rw [List.mem_toFinset] at hp
    simp only [nonFirstPairs_def, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨v, hv, w, hw, rfl⟩
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    exact ⟨hv, (List.mem_filter.mp (List.mem_of_mem_drop hw)).1⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nodup_nonFirstPairs Q), Finset.card_product,
    List.toFinset_card_of_nodup (Graph.nodup_distinctVertices Q)] at hcard
  have hvle : Q.distinctVertices.length ≤ graphSize Q := Nat.le_add_right _ _
  exact le_trans hcard (Nat.mul_le_mul hvle hvle)

/-- Raw query list for an odd-2-block-fracture linear combination gadget (matching
`FracturePipeline`). -/
private def linCombRawQueries (padMode : Option Bool)
    (build : CpHomInstance × ℕ → List (Graph × EdgeColHost)) (p : CpHomInstance × ℕ) :
    List SubInstance :=
  (List.range (cappedPow2 (nonFirstPairs p.1.pattern).length p.2)).flatMap fun m =>
    (build (applyPadMode padMode
        (concreteFiberProduct p.1 (filterByMask (nonFirstPairs p.1.pattern) m)), p.2)).flatMap
      fun res =>
        (List.range (cappedPow2 res.2.numColors p.2)).map fun cMask =>
          ⟨res.1, res.2.subgraphMask cMask⟩

private theorem computableInPolyTime_linCombRawQueries (padMode : Option Bool)
    {build : CpHomInstance × ℕ → List (Graph × EdgeColHost)}
    (hbuild : ComputableInPolyTime build (encPair encCpHomInstance encUnary)
      (encList (encPair encGraph encEdgeColHost))) :
    ComputableInPolyTime (linCombRawQueries padMode build)
      (encPair encCpHomInstance encUnary) (encList encSubInstance) := by
  unfold linCombRawQueries
  let encP := encPair encCpHomInstance encUnary
  have hx := ComputableInPolyTime.fst encCpHomInstance encUnary
  have hpad := ComputableInPolyTime.snd encCpHomInstance encUnary
  have hpairs := computableInPolyTime_nonFirstPairs.comp (encCpHomInstance_pattern_polyTime hx)
  have hlen := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hpairs
  have hM := computableInPolyTime_cappedPow2.comp (hlen.prod hpad)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM) ?_
  let encA := encPair encP encUnary
  have hpA := ComputableInPolyTime.fst encP encUnary
  have hmA := ComputableInPolyTime.snd encP encUnary
  have hS := (computableInPolyTime_filterByMask (encPair encNat encNat)).comp
    ((hpairs.comp hpA).prod hmA)
  have hxm := (computableInPolyTime_applyPadMode_re padMode).comp
    (computableInPolyTime_concreteFiberProduct.comp ((hx.comp hpA).prod hS))
  have hresList := hbuild.comp (hxm.prod (hpad.comp hpA))
  refine ComputableInPolyTime.flatMapWithInput hresList ?_
  let encR := encPair encGraph encEdgeColHost
  let encB := encPair encA encR
  have haB := ComputableInPolyTime.fst encA encR
  have hrB := ComputableInPolyTime.snd encA encR
  have hH := (ComputableInPolyTime.fst encGraph encEdgeColHost).comp hrB
  have hE := (ComputableInPolyTime.snd encGraph encEdgeColHost).comp hrB
  have hK := computableInPolyTime_cappedPow2.comp
    ((encEdgeColHost_numColors_polyTime hE).prod (hpad.comp (hpA.comp haB)))
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK) ?_
  have hbC := ComputableInPolyTime.fst encB encUnary
  have hcC := ComputableInPolyTime.snd encB encUnary
  exact encSubInstance_mk_polyTime (hH.comp hbC)
    (computableInPolyTime_edgeColSubgraphMask.comp ((hE.comp hbC).prod hcC))

/-- Generalized `FracturePipeline` reduction supporting any odd-total-weight 2-block fracture
linear combination. -/
noncomputable def parityCpHom_fptQueryList_paritySub_of_oddLinComb
    {𝒬 ℋ : Set Graph}
    (hNoIso : ∀ Q ∈ 𝒬, NoIsolated Q.induced)
    (aOf : ∀ Q, Q ∈ 𝒬 → Fracture Q.induced → ℕ)
    (hodd : ∀ Q (hQ : Q ∈ 𝒬),
      Odd (∑ ρ : Fracture Q.induced, if ∀ v, ρ.numBlocks v ≤ 2 then aOf Q hQ ρ else 0))
    (padMode : Option Bool)
    (build : CpHomInstance × ℕ → List (Graph × EdgeColHost))
    (f_build g_H g_C : ℕ → ℕ)
    (hf_build : IsComputable f_build encNat encNat)
    (hg_H : IsComputable g_H encNat encNat)
    (hg_C : IsComputable g_C encNat encNat)
    (hbuild : ComputableInPolyTime build (encPair encCpHomInstance encUnary)
      (encList (encPair encGraph encEdgeColHost)))
    (hH_always : ∀ (x : CpHomInstance), x.pattern ∈ 𝒬 → x.IsValidSurjective →
      ∀ (pad : ℕ) (res : Graph × EdgeColHost),
        res ∈ build (applyPadMode padMode x, pad) → res.1 ∈ ℋ)
    (hspec : ∀ (x : CpHomInstance) (hQ : x.pattern ∈ 𝒬) (hx : x.IsValidSurjective) (pad : ℕ),
      f_build (graphSize x.pattern) ≤ pad →
      ∃ (H : Graph) (E : EdgeColHost),
        build (applyPadMode padMode x, pad) = [(H, E)] ∧
        graphSize H ≤ g_H (graphSize x.pattern) ∧
        E.IsColorDisjoint ∧
        E.numColors ≤ g_C (graphSize x.pattern) ∧
        (Odd (Nat.card {S : E.toGraph.induced.Subgraph //
            Nonempty (S.coe ≃g H.induced) ∧ E.IsRainbow S}) ↔
          Odd (∑ ρ : Fracture x.pattern.induced,
            if ∀ v, ρ.numBlocks v ≤ 2 then
              aOf x.pattern hQ ρ *
                colEmbCount (canonicalCol x.pattern.induced ρ) (x.toQColoured hx)
            else 0))) :
    FPTQueryListReduction (encCpHomInstanceOn 𝒬) (encSubInstanceOn ℋ)
      (paramCpHom 𝒬) (paramSub ℋ) (ParityCpHom 𝒬) (ParitySub ℋ) := by
  classical
  let f : ℕ → ℕ := fun k => max (f_build k) (max (2 ^ (k * k)) (2 ^ (g_C k)))
  have hf : IsComputable f encNat encNat :=
    isComputable_nat_max hf_build
      (isComputable_nat_max (isComputable_nat_pow2_re.comp isComputable_nat_sq_re)
        (isComputable_nat_pow2_re.comp hg_C))
  have hraw_mem : ∀ (p : CpHomInstanceOn 𝒬 × ℕ) (q : SubInstance),
      q ∈ linCombRawQueries padMode build (p.1.1, p.2) → q.pattern ∈ ℋ := by
    intro p q hq
    simp only [linCombRawQueries, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨m, _, res, hres, _, _, rfl⟩
    have hS : ∀ r ∈ filterByMask (nonFirstPairs p.1.1.pattern) m,
        r ∈ nonFirstPairs p.1.1.pattern := fun _ hr => filterByMask_subset _ _ hr
    have hxm_val := concreteFiberProduct_validSurjective p.1.2.2 (hNoIso _ p.1.2.1) hS
    exact hH_always (concreteFiberProduct p.1.1 (filterByMask (nonFirstPairs p.1.1.pattern) m))
      p.1.2.1 hxm_val p.2 res hres
  let queries (p : CpHomInstanceOn 𝒬 × ℕ) : List (SubInstanceOn ℋ) :=
    (linCombRawQueries padMode build (p.1.1, p.2)).attach.map fun ⟨q, hq⟩ => ⟨q, hraw_mem p q hq⟩
  refine FPTQueryListReduction.of_xor queries f g_H hf hg_H ?_ ?_ ?_
  · have hproj : ComputableInPolyTime (fun p : CpHomInstanceOn 𝒬 × ℕ => (p.1.1, p.2))
        (encPair (encCpHomInstanceOn 𝒬) encUnary) (encPair encCpHomInstance encUnary) :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.id' (encIn := encPair (encCpHomInstanceOn 𝒬) encUnary)) fun _ => rfl
    have hpre := (computableInPolyTime_linCombRawQueries padMode hbuild).comp hproj
    refine ComputableInPolyTime.of_enc_eq hpre fun p => ?_
    change ((linCombRawQueries padMode build (p.1.1, p.2)).attach.map
        fun q => (⟨q.1, hraw_mem p q.1 q.2⟩ : SubInstanceOn ℋ)).flatMap
        (frame ∘ ⇑(encSubInstanceOn ℋ)) =
      (linCombRawQueries padMode build (p.1.1, p.2)).flatMap (frame ∘ ⇑encSubInstance)
    rw [List.flatMap_map]
    have hfa : ∀ (l : List SubInstance),
        (l.attach.flatMap fun q => frame (encSubInstance q.1)) =
        l.flatMap (frame ∘ ⇑encSubInstance) := fun l => by
      have h := List.flatMap_map (f := Subtype.val) (g := frame ∘ ⇑encSubInstance) (l := l.attach)
      rw [List.attach_map_subtype_val] at h; exact h.symm
    exact hfa _
  · intro x pad hpad
    have hcount_eq : (queries (x, pad)).countP (fun b => decide (b ∈ ParitySub ℋ)) =
        (linCombRawQueries padMode build (x.1, pad)).countP
          (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced))) := by
      simp only [queries, List.countP_map]
      rw [← List.countP_attach (p := fun b : SubInstance =>
          decide (Odd (subgraphCount b.pattern.induced b.host.induced)))]
      refine List.countP_congr fun q _ => ?_
      dsimp only [Function.comp_apply]
      rw [decide_eq_true_iff, decide_eq_true_iff]; rfl
    rw [hcount_eq]
    have hfb : f_build (graphSize x.1.pattern) ≤ pad := le_trans (le_max_left _ _) hpad
    have hM_le : 2 ^ (nonFirstPairs x.1.pattern).length ≤ pad := by
      have hlen := nonFirstPairs_length_le_re x.1.pattern
      have hpow : 2 ^ (nonFirstPairs x.1.pattern).length ≤
          2 ^ (graphSize x.1.pattern * graphSize x.1.pattern) :=
        Nat.pow_le_pow_right (by omega) hlen
      exact le_trans hpow (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hpad))
    have hM_eq : cappedPow2 (nonFirstPairs x.1.pattern).length pad =
        2 ^ (nonFirstPairs x.1.pattern).length := cappedPow2_eq_pow hM_le
    unfold linCombRawQueries
    rw [hM_eq, odd_countP_flatMap_range_re]
    have hterm : ∀ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
        Odd (((build (applyPadMode padMode (concreteFiberProduct x.1
            (filterByMask (nonFirstPairs x.1.pattern) m.1)), pad)).flatMap fun res =>
          (List.range (cappedPow2 res.2.numColors pad)).map fun cMask =>
            SubInstance.mk res.1 (res.2.subgraphMask cMask)).countP
          (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced)))) ↔
        Odd (∑ ρ : Fracture x.1.pattern.induced,
          if ∀ v, ρ.numBlocks v ≤ 2 then
            aOf x.1.pattern x.2.1 ρ *
              colEmbCount (canonicalCol x.1.pattern.induced ρ)
                (fiberProduct (x.1.toQColoured x.2.2)
                  (canonicalCol x.1.pattern.induced
                    (fractureOfSubset x.1.pattern
                      (filterByMask (nonFirstPairs x.1.pattern) m.1))))
          else 0) := fun m => by
      set S := filterByMask (nonFirstPairs x.1.pattern) m.1
      have hS : ∀ r ∈ S, r ∈ nonFirstPairs x.1.pattern := fun _ hr => filterByMask_subset _ _ hr
      have hxm_val := concreteFiberProduct_validSurjective x.2.2 (hNoIso _ x.2.1) hS
      obtain ⟨H, E, hbeq, _, hEdisj, hEnum, hpar⟩ :=
        hspec (concreteFiberProduct x.1 S) x.2.1 hxm_val pad hfb
      have hK_le : 2 ^ E.numColors ≤ pad :=
        le_trans (Nat.pow_le_pow_right (by omega) hEnum)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hpad))
      have hK_eq : cappedPow2 E.numColors pad = 2 ^ E.numColors := cappedPow2_eq_pow hK_le
      change Odd (((build (applyPadMode padMode (concreteFiberProduct x.1 S), pad)).flatMap
        _).countP _) ↔ _
      rw [hbeq, List.flatMap_singleton, hK_eq, odd_countP_map_range_re]
      have hsum_odd :
          Odd (∑ i : Fin (2 ^ E.numColors),
            if decide (Odd (subgraphCount H.induced (E.subgraphMask i.1).induced)) = true
            then 1 else 0) ↔
          Odd (∑ i : Fin (2 ^ E.numColors),
            subgraphCount H.induced (E.subgraphMask i.1).induced) := by
        rw [← zmod2_natCast_eq_one_iff_odd_re, ← zmod2_natCast_eq_one_iff_odd_re]
        refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ho : Odd (subgraphCount H.induced (E.subgraphMask i.1).induced)
        · simp [ho, (zmod2_natCast_eq_one_iff_odd_re _).mpr ho]
        · have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hz (subgraphCount H.induced (E.subgraphMask i.1).induced : ZMod 2) with h0 | h1
          · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact h0.symm
          · exact absurd ((zmod2_natCast_eq_one_iff_odd_re _).mp h1) ho
      rw [hsum_odd, EdgeColHost.odd_sum_subgraphCount_iff H.induced E hEdisj, hpar]
      change Odd (∑ ρ : Fracture x.1.pattern.induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then
          aOf x.1.pattern x.2.1 ρ *
            colEmbCount (canonicalCol x.1.pattern.induced ρ)
              ((concreteFiberProduct x.1 S).toQColoured hxm_val)
        else 0) ↔ _
      refine Iff.of_eq (congrArg Odd (Finset.sum_congr rfl fun ρ _ => ?_))
      by_cases hρ : ∀ v, ρ.numBlocks v ≤ 2
      · simp only [hρ, implies_true, ↓reduceIte]
        exact congrArg (aOf x.1.pattern x.2.1 ρ * ·)
          (colEmbCount_concreteFiberProduct x.2.2 (hNoIso _ x.2.1) hS _)
      · simp only [hρ, ↓reduceIte]
    have hsum_masks :
        Odd (∑ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
          ((build (applyPadMode padMode (concreteFiberProduct x.1
              (filterByMask (nonFirstPairs x.1.pattern) m.1)), pad)).flatMap fun res =>
            (List.range (cappedPow2 res.2.numColors pad)).map fun cMask =>
              SubInstance.mk res.1 (res.2.subgraphMask cMask)).countP
            (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced)))) ↔
        Odd (∑ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
          ∑ ρ : Fracture x.1.pattern.induced,
            if ∀ v, ρ.numBlocks v ≤ 2 then
              aOf x.1.pattern x.2.1 ρ *
                colEmbCount (canonicalCol x.1.pattern.induced ρ)
                  (fiberProduct (x.1.toQColoured x.2.2)
                    (canonicalCol x.1.pattern.induced
                      (fractureOfSubset x.1.pattern
                        (filterByMask (nonFirstPairs x.1.pattern) m.1))))
            else 0) := by
      rw [← zmod2_natCast_eq_one_iff_odd_re, ← zmod2_natCast_eq_one_iff_odd_re]
      refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
      rw [Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => zmod2_natCast_eq_of_odd_iff (hterm m)
    rw [hsum_masks]
    let e2 : Fin (2 ^ (nonFirstPairs x.1.pattern).length) ≃
        {σ : Fracture x.1.pattern.induced // ∀ v, σ.numBlocks v ≤ 2} :=
      Equiv.ofBijective _ (fractureOfSubset_bijective_on_masks (hNoIso _ x.2.1))
    have hreindex :
        (∑ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
          ∑ ρ : Fracture x.1.pattern.induced,
            if ∀ v, ρ.numBlocks v ≤ 2 then
              aOf x.1.pattern x.2.1 ρ *
                colEmbCount (canonicalCol x.1.pattern.induced ρ)
                  (fiberProduct (x.1.toQColoured x.2.2)
                    (canonicalCol x.1.pattern.induced
                      (fractureOfSubset x.1.pattern
                        (filterByMask (nonFirstPairs x.1.pattern) m.1))))
            else 0) =
        ∑ σ : Fracture x.1.pattern.induced,
          if ∀ v, σ.numBlocks v ≤ 2 then
            ∑ ρ : Fracture x.1.pattern.induced,
              if ∀ v, ρ.numBlocks v ≤ 2 then
                aOf x.1.pattern x.2.1 ρ *
                  colEmbCount (canonicalCol x.1.pattern.induced ρ)
                    (fiberProduct (x.1.toQColoured x.2.2) (canonicalCol x.1.pattern.induced σ))
              else 0
          else 0 := by
      rw [← Finset.sum_filter]
      refine (Fintype.sum_equiv e2 _ (fun σ =>
          ∑ ρ : Fracture x.1.pattern.induced,
            if ∀ v, ρ.numBlocks v ≤ 2 then
              aOf x.1.pattern x.2.1 ρ *
                colEmbCount (canonicalCol x.1.pattern.induced ρ)
                  (fiberProduct (x.1.toQColoured x.2.2) (canonicalCol x.1.pattern.induced σ.1))
            else 0) (fun _ => rfl)).trans ?_
      exact (Finset.sum_subtype (Finset.univ.filter fun σ : Fracture x.1.pattern.induced =>
          ∀ v, σ.numBlocks v ≤ 2) (fun _ => by simp)
        (fun σ => ∑ ρ : Fracture x.1.pattern.induced,
          if ∀ v, ρ.numBlocks v ≤ 2 then
            aOf x.1.pattern x.2.1 ρ *
              colEmbCount (canonicalCol x.1.pattern.induced ρ)
                (fiberProduct (x.1.toQColoured x.2.2) (canonicalCol x.1.pattern.induced σ))
          else 0)).symm
    rw [hreindex, odd_colHomCount_iff_sum_twoBlock_lincomb (hNoIso _ x.2.1)
      (x.1.toQColoured x.2.2) (aOf x.1.pattern x.2.1) (hodd _ x.2.1)]
    rfl
  · intro x pad hpad b hb
    have hfb : f_build (graphSize x.1.pattern) ≤ pad := le_trans (le_max_left _ _) hpad
    simp only [queries, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
    rcases hb with ⟨q, hq, rfl⟩
    simp only [linCombRawQueries, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨m, _, res, hres, _, _, rfl⟩
    set S := filterByMask (nonFirstPairs x.1.pattern) m
    have hS : ∀ r ∈ S, r ∈ nonFirstPairs x.1.pattern := fun _ hr => filterByMask_subset _ _ hr
    have hxm_val := concreteFiberProduct_validSurjective x.2.2 (hNoIso _ x.2.1) hS
    obtain ⟨H, E, hbeq, hHsize, _, _, _⟩ :=
      hspec (concreteFiberProduct x.1 S) x.2.1 hxm_val pad hfb
    change res ∈ build (applyPadMode padMode (concreteFiberProduct x.1 S), pad) at hres
    rw [hbeq, List.mem_singleton] at hres
    subst hres
    exact hHsize

end OddLinCombPipeline

/-! ### 4. Master Computable-Family `⊕W[1]`-Hardness Theorem -/

section ComputableFamilyHardness

/-- **Master Computable-Family `⊕W[1]`-Hardness Theorem** (general odd-2-block-fracture linear
combination version): given a computable family `fam : ℕ → Fam` (encoded with a polytime
`PartialDecoder`), a polytime extractor `cert : Fam → GridMinorCert` producing valid `k × k`
grid-minor certificates with no isolated vertices for `k ≥ 2`, and a polytime host builder
`mkHost : Fam × CpHomInstance → Graph × EdgeColHost` whose rainbow copies of `H ∈ 𝒯` match an
odd-total-weight 2-block fracture linear combination of `ColEmb`, `ParitySub 𝒯` is `⊕W[1]`-hard. -/
theorem parityW1Hard_paritySub_of_computableOddLinComb
    {𝒯 : Set Graph} {Fam : Type} {encFam : Fam ↪ List Bool}
    (decFam : PartialDecoder encFam)
    {fam : ℕ → Fam}
    (hfam : IsComputable fam encUnary encFam)
    (cert : Fam → GridMinorCert)
    (hcert_poly : ComputableInPolyTime cert encFam encGridMinorCert)
    (hcert_valid : ∀ k ≥ 2,
      (cert (fam k)).IsValid ∧ (cert (fam k)).k = k ∧ NoIsolated (cert (fam k)).pattern.induced)
    (aAt : ∀ k, Fracture (cert (fam k)).pattern.induced → ℕ)
    (hodd : ∀ k ≥ 2,
      Odd (∑ ρ : Fracture (cert (fam k)).pattern.induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then aAt k ρ else 0))
    (padMode : Option Bool)
    (mkHost : Fam × CpHomInstance → Graph × EdgeColHost)
    (hmkHost_poly : ComputableInPolyTime mkHost (encPair encFam encCpHomInstance)
      (encPair encGraph encEdgeColHost))
    (boundC : Fam → ℕ)
    (hboundC_poly : ComputableInPolyTime boundC encFam encNat)
    (hH_mem : ∀ k ≥ 2, ∀ x : CpHomInstance, (mkHost (fam k, x)).1 ∈ 𝒯)
    (hH_const : ∀ k ≥ 2, ∀ x : CpHomInstance,
      graphSize (mkHost (fam k, x)).1 ≤ graphSize (mkHost (fam k, ⟨(cert (fam k)).pattern,
        (cert (fam k)).pattern, []⟩)).1)
    (hspec : ∀ k ≥ 2, ∀ (x : CpHomInstance) (hx : x.IsValidSurjective)
      (hpat : x.pattern = (cert (fam k)).pattern),
      let res := mkHost (fam k, applyPadMode padMode x)
      res.2.IsColorDisjoint ∧
      res.2.numColors ≤ boundC (fam k) ∧
      (Odd (Nat.card {S : res.2.toGraph.induced.Subgraph //
          Nonempty (S.coe ≃g res.1.induced) ∧ res.2.IsRainbow S}) ↔
        Odd (∑ ρ : Fracture (cert (fam k)).pattern.induced,
          if ∀ v, ρ.numBlocks v ≤ 2 then
            aAt k ρ * colEmbCount (canonicalCol (cert (fam k)).pattern.induced ρ)
              (hpat ▸ (x.toQColoured hx) :
                QColouredGraph (cert (fam k)).pattern.induced {v // v ∈ x.host.vertices})
          else 0))) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  let 𝒬 : Set Graph := {Q | ∃ k, 2 ≤ k ∧ (cert (fam k)).pattern = Q}
  have hQ_noIso : ∀ Q ∈ 𝒬, NoIsolated Q.induced := by
    rintro Q ⟨k, hk, rfl⟩; exact (hcert_valid k hk).2.2
  -- Step 1: `⊕W[1]`-hardness of `ParityCpHom 𝒬` via `GridMinorPoly`.
  have h𝒬_red : FPTQueryListReduction encCliqueInstance (encCpHomInstanceOn 𝒬)
      CliqueInstance.m (paramCpHom 𝒬) ParityClique (ParityCpHom 𝒬) :=
    parityClique_fptQueryList_parityCpHom_of_gridMinorFamily
      (hcert_poly.isComputable.comp hfam)
      (fun k hk => ⟨(hcert_valid k hk).1, (hcert_valid k hk).2.1, ⟨k, hk, rfl⟩⟩)
  -- Step 2: Unpack TM computing `fam` and define computable halting-time upper bound `f_build`.
  have htmEx := isComputable_iff.mp hfam
  let kTape := htmEx.choose
  let State := htmEx.choose_spec.choose
  let _ : Finite State := htmEx.choose_spec.choose_spec.choose
  let tm : Turing.MultiTapeTM kTape Bool State :=
    htmEx.choose_spec.choose_spec.choose_spec.choose
  have htm : ∀ k : ℕ, tm.Computes (encUnary k) (encFam (fam k)) :=
    htmEx.choose_spec.choose_spec.choose_spec.choose_spec
  have hhalts : ∀ k : ℕ, ∃ t : ℕ, (tm.runFor (encUnary k) t).isSome = true := fun k => by
    rcases htm k with ⟨t, ht, hout⟩
    refine ⟨t, ?_⟩
    have hmem : encFam (fam k) ∈ tm.runFor (encUnary k) t := tm.mem_runFor_iff.mpr ⟨ht, hout⟩
    rw [Option.mem_def] at hmem; rw [hmem]; rfl
  let haltTime (k : ℕ) : ℕ := Nat.find (hhalts k)
  have hhaltTime_comp : IsComputable haltTime encNat encNat := by
    have hpred : Primrec₂ (fun k t : ℕ => (tm.runFor (encUnary k) t).isSome) := by
      have hrf : Primrec (fun p : ℕ × ℕ => tm.runFor (encUnary p.1) p.2) :=
        tm.primrec_runFor.comp (primrec_encUnary_re.comp Primrec.fst) Primrec.snd
      exact Primrec.option_isSome.comp hrf
    have hpart : Partrec (fun k : ℕ =>
        Nat.rfind fun t => Part.some ((tm.runFor (encUnary k) t).isSome)) :=
      Partrec.rfind hpred.to_comp
    have hcomp_ht : Computable haltTime :=
      hpart.of_eq fun k => by
        change Nat.rfind (fun t => Part.some ((tm.runFor (encUnary k) t).isSome)) =
          Part.some (Nat.find (hhalts k))
        rw [Part.eq_some_iff]
        exact (Nat.mem_rfind (p := fun t => Part.some ((tm.runFor (encUnary k) t).isSome))).mpr
          ⟨Part.mem_some_iff.mpr (Nat.find_spec (hhalts k)).symm, fun {m} hm =>
            Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hhalts k) hm)).symm⟩
    exact isComputable_nat_of_computable hcomp_ht
  let f_build (s : ℕ) : ℕ := max s (∑ j ∈ Finset.range (s + 1), haltTime j)
  have hf_build : IsComputable f_build encNat encNat :=
    isComputable_nat_max (isComputable_id encNat) (isComputable_nat_prefixSum hhaltTime_comp)
  -- Computable upper bounds `g_H` and `g_C` via prefix sums over `k ≤ s`.
  let hSizeAt (k : ℕ) : ℕ :=
    graphSize (mkHost (fam k, ⟨(cert (fam k)).pattern, (cert (fam k)).pattern, []⟩)).1
  have hhSizeAt_comp : IsComputable hSizeAt encNat encNat := by
    have hdummy : ComputableInPolyTime
        (fun w : Fam => CpHomInstance.mk (cert w).pattern (cert w).pattern [])
        encFam encCpHomInstance :=
      encCpHomInstance_mk_polyTime (encGridMinorCert_pattern_polyTime hcert_poly)
        (encGridMinorCert_pattern_polyTime hcert_poly) (ComputableInPolyTime.const [])
    have hsz : ComputableInPolyTime
        (fun w : Fam => graphSize (mkHost (w, ⟨(cert w).pattern, (cert w).pattern, []⟩)).1)
        encFam encNat :=
      computableInPolyTime_graphSize.comp
        ((ComputableInPolyTime.fst encGraph encEdgeColHost).comp
          (hmkHost_poly.comp (ComputableInPolyTime.id'.prod hdummy)))
    exact hsz.isComputable.comp (hfam.comp isComputable_binary_to_unary)
  let g_H (s : ℕ) : ℕ := ∑ j ∈ Finset.range (s + 1), hSizeAt j
  have hg_H : IsComputable g_H encNat encNat := isComputable_nat_prefixSum hhSizeAt_comp
  have hbCAt_comp : IsComputable (fun k => boundC (fam k)) encNat encNat :=
    hboundC_poly.isComputable.comp (hfam.comp isComputable_binary_to_unary)
  let g_C (s : ℕ) : ℕ := ∑ j ∈ Finset.range (s + 1), boundC (fam j)
  have hg_C : IsComputable g_C encNat encNat := isComputable_nat_prefixSum hbCAt_comp
  -- Canonical smallest `k₀(Q) ≥ 2` with `(cert (fam k₀)).pattern = Q` for each `Q ∈ 𝒬`.
  let k0 (Q : Graph) (hQ : Q ∈ 𝒬) : ℕ := Nat.find hQ
  have hk0_spec : ∀ Q (hQ : Q ∈ 𝒬), 2 ≤ k0 Q hQ ∧ (cert (fam (k0 Q hQ))).pattern = Q :=
    fun Q hQ => Nat.find_spec hQ
  have hk0_le_size : ∀ Q (hQ : Q ∈ 𝒬), k0 Q hQ ≤ graphSize Q := fun Q hQ => by
    have ⟨hk2, hpat⟩ := hk0_spec Q hQ
    have hvalid := (hcert_valid (k0 Q hQ) hk2).1
    have hkeq := (hcert_valid (k0 Q hQ) hk2).2.1
    have hle := hvalid.k_le_graphSize
    rw [hkeq, hpat] at hle; exact hle
  -- Step 3: Polytime `build` scanning `k' ∈ List.range (pad + 1)` with `trackedRun tm`.
  let tryK (p : (CpHomInstance × ℕ) × ℕ) : Option Fam :=
    if decide (2 ≤ p.2) then
      let cfg := (trackedRun tm (encUnary p.2, p.1.2)).1
      if decide (cfg.state = none) then
        match decFam.decode cfg.output with
        | none => none
        | some w => if decide ((cert w).pattern = p.1.1.pattern) then some w else none
      else none
    else none
  have htryK_spec : ∀ (x : CpHomInstance) (pad k' : ℕ) (w : Fam),
      tryK ((x, pad), k') = some w →
      2 ≤ k' ∧ w = fam k' ∧ (cert (fam k')).pattern = x.pattern := by
    intro x pad k' w hw
    dsimp only [tryK] at hw
    split_ifs at hw with h2 hst
    simp only [decide_eq_true_eq] at h2 hst
    have hagr := trackedAgrees_trackedRun tm (encUnary k') pad
    have hhalted : (tm.runFrom (tm.initCfg (encUnary k')) pad).Halted := by
      rw [Turing.Cfg.Halted, ← hagr.state]; exact hst
    have hout : (trackedRun tm (encUnary k', pad)).1.output = encFam (fam k') := by
      rw [hagr.output]; exact (htm k').output_eq_of_halted hhalted
    rw [hout, decFam.decode_enc] at hw
    dsimp only at hw
    split_ifs at hw with hpat
    simp only [decide_eq_true_eq] at hpat
    cases Option.some.inj hw
    exact ⟨h2, rfl, hpat⟩
  have htryK_some : ∀ (x : CpHomInstance) (pad k' : ℕ),
      2 ≤ k' → haltTime k' ≤ pad → (cert (fam k')).pattern = x.pattern →
      tryK ((x, pad), k') = some (fam k') := by
    intro x pad k' hk2 hht hpat
    have hspec_ht : (tm.runFor (encUnary k') (haltTime k')).isSome = true :=
      Nat.find_spec (hhalts k')
    rcases Option.isSome_iff_exists.mp hspec_ht with ⟨out0, hout0⟩
    have hmono : out0 ∈ tm.runFor (encUnary k') pad :=
      tm.runFor_mono (encUnary k') hht (by rw [Option.mem_def]; exact hout0)
    rcases tm.mem_runFor_iff.mp hmono with ⟨hhalted, _⟩
    have hagr := trackedAgrees_trackedRun tm (encUnary k') pad
    have hst : (trackedRun tm (encUnary k', pad)).1.state = none := by
      rw [hagr.state]; exact hhalted
    have hout : (trackedRun tm (encUnary k', pad)).1.output = encFam (fam k') := by
      rw [hagr.output]; exact (htm k').output_eq_of_halted hhalted
    dsimp only [tryK]
    simp only [hk2, decide_true, ↓reduceIte, hst, hout, decFam.decode_enc, hpat]
  let firstFam (p : CpHomInstance × ℕ) : Option Fam :=
    ((List.range (p.2 + 1)).filterMap fun k' => tryK (p, k')).head?
  let build (p : CpHomInstance × ℕ) : List (Graph × EdgeColHost) :=
    match firstFam p with
    | none => []
    | some w => [mkHost (w, p.1)]
  have htryK_poly : ComputableInPolyTime tryK
      (encPair (encPair encCpHomInstance encUnary) encUnary) (encOption encFam) := by
    let encP := encPair encCpHomInstance encUnary
    let encA := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have hk' := ComputableInPolyTime.snd encP encUnary
    have hx := (ComputableInPolyTime.fst encCpHomInstance encUnary).comp hp
    have hpad := (ComputableInPolyTime.snd encCpHomInstance encUnary).comp hp
    have h2 : ComputableInPolyTime (fun a : (CpHomInstance × ℕ) × ℕ => decide (2 ≤ a.2))
        encA encBool :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.binary_lt'
            (ComputableInPolyTime.unary_to_binary.comp hk') (ComputableInPolyTime.const 2)))
        fun a => by
          congr 1
          by_cases h : 2 ≤ a.2 <;> simp [h] <;> omega
    have hword : ComputableInPolyTime (fun a : (CpHomInstance × ℕ) × ℕ => encUnary a.2)
        encA encBits :=
      ComputableInPolyTime.of_enc_eq hk' fun _ => rfl
    have hcfg := ComputableInPolyTime.fst'
      ((computableInPolyTime_trackedRun tm).comp (hword.prod hpad))
    have hst := (ComputableInPolyTime.of_finite (encOut := encBool)
      fun s : Option State => decide (s = none)).comp
      (ComputableInPolyTime.finiteCfg_state.comp hcfg)
    have hdec := decFam.computable.comp (ComputableInPolyTime.finiteCfg_output.comp hcfg)
    have hinner : ComputableInPolyTime
        (fun a : (CpHomInstance × ℕ) × ℕ =>
          match decFam.decode (trackedRun tm (encUnary a.2, a.1.2)).1.output with
          | none => none
          | some w => if decide ((cert w).pattern = a.1.1.pattern) then some w else none)
        encA (encOption encFam) := by
      refine ComputableInPolyTime.of_enc_eq
        (hdec.optionElimWithInput
          (body := fun a w =>
            if decide ((cert w).pattern = a.1.1.pattern) then
              decFam.decode (trackedRun tm (encUnary a.2, a.1.2)).1.output
            else none)
          (ComputableInPolyTime.const none) (by
            have haW := ComputableInPolyTime.fst encA encFam
            have hwW := ComputableInPolyTime.snd encA encFam
            have hpat1 := encGridMinorCert_pattern_polyTime (hcert_poly.comp hwW)
            have hpat2 := encCpHomInstance_pattern_polyTime (hx.comp haW)
            have heq := ComputableInPolyTime.decide_eq' hpat1 hpat2
            exact ComputableInPolyTime.ite heq
              (hdec.comp haW) (ComputableInPolyTime.const none)))
        fun a => by
          dsimp only [Function.comp_apply]
          cases h : decFam.decode (trackedRun tm (encUnary a.2, a.1.2)).1.output with
          | none => rfl
          | some w => simp only [Option.elim_some]
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite h2
        (ComputableInPolyTime.ite hst hinner (ComputableInPolyTime.const none))
        (ComputableInPolyTime.const none))
      fun _ => rfl
  have hbuild_poly : ComputableInPolyTime build (encPair encCpHomInstance encUnary)
      (encList (encPair encGraph encEdgeColHost)) := by
    let encP := encPair encCpHomInstance encUnary
    have hx := ComputableInPolyTime.fst encCpHomInstance encUnary
    have hpad := ComputableInPolyTime.snd encCpHomInstance encUnary
    have hpad1 : ComputableInPolyTime (fun p : CpHomInstance × ℕ => p.2 + 1) encP encUnary :=
      ComputableInPolyTime.unary_add' hpad (ComputableInPolyTime.const 1)
    have hopts : ComputableInPolyTime
        (fun p : CpHomInstance × ℕ => (List.range (p.2 + 1)).map fun k' => tryK (p, k'))
        encP (encList (encOption encFam)) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hpad1) htryK_poly
    have hisSome : ComputableInPolyTime (Option.isSome : Option Fam → Bool)
        (encOption encFam) encBool :=
      ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.id' (encIn := encOption encFam)).optionElimWithInput
          (body := fun _ _ => true)
          (ComputableInPolyTime.const (encIn := encOption encFam) false)
          (ComputableInPolyTime.const (encIn := encPair (encOption encFam) encFam) true))
        fun o => by cases o <;> rfl
    have hfilt : ComputableInPolyTime
        (fun p : CpHomInstance × ℕ =>
          ((List.range (p.2 + 1)).map fun k' => tryK (p, k')).filter Option.isSome)
        encP (encList (encOption encFam)) :=
      (ComputableInPolyTime.filter hisSome).comp hopts
    have hhead_opt : ComputableInPolyTime
        (fun l : List (Option Fam) => (l.head?.join : Option Fam))
        (encList (encOption encFam)) (encOption encFam) :=
      ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.head? (enc := encOption encFam)).optionElimWithInput
          (body := fun _ x => x)
          (ComputableInPolyTime.const none)
          (ComputableInPolyTime.snd (encList (encOption encFam)) (encOption encFam)))
        fun l => by cases l <;> rfl
    have hfirst : ComputableInPolyTime firstFam encP (encOption encFam) := by
      refine ComputableInPolyTime.of_enc_eq (hhead_opt.comp hfilt) fun p =>
        congrArg (encOption encFam) ?_
      change firstFam p = (((List.range (p.2 + 1)).map fun k' => tryK (p, k')).filter
        Option.isSome).head?.join
      dsimp only [firstFam]
      generalize List.range (p.2 + 1) = l
      induction l with
      | nil => rfl
      | cons a as ih =>
        cases h : tryK (p, a) with
        | none => simp [h, ih]
        | some w => simp [h]
    exact ComputableInPolyTime.of_enc_eq
      (hfirst.optionElimWithInput (ComputableInPolyTime.const [])
        (ComputableInPolyTime.cons'
          (hmkHost_poly.comp
            ((ComputableInPolyTime.snd encP encFam).prod
              (hx.comp (ComputableInPolyTime.fst encP encFam))))
          (ComputableInPolyTime.const [])))
      fun p => by dsimp only [build]; cases firstFam p <;> rfl
  -- Step 4: Apply `parityCpHom_fptQueryList_paritySub_of_oddLinComb`.
  let aOf (Q : Graph) (hQ : Q ∈ 𝒬) : Fracture Q.induced → ℕ :=
    fun ρ => aAt (k0 Q hQ) ((hk0_spec Q hQ).2.symm ▸ ρ)
  have haOf_odd : ∀ Q (hQ : Q ∈ 𝒬),
      Odd (∑ ρ : Fracture Q.induced, if ∀ v, ρ.numBlocks v ≤ 2 then aOf Q hQ ρ else 0) := by
    intro Q hQ
    have hpat := (hk0_spec Q hQ).2
    have hodd_k := hodd (k0 Q hQ) (hk0_spec Q hQ).1
    have hgen : ∀ {Q₁ Q₂ : Graph} (heq : Q₁ = Q₂) (a : Fracture Q₁.induced → ℕ),
        (∑ ρ : Fracture Q₂.induced, if ∀ v, ρ.numBlocks v ≤ 2 then a (heq.symm ▸ ρ) else 0) =
        ∑ ρ : Fracture Q₁.induced, if ∀ v, ρ.numBlocks v ≤ 2 then a ρ else 0 := by
      rintro Q₁ _ rfl a; rfl
    change Odd (∑ ρ : Fracture Q.induced,
      if ∀ v, ρ.numBlocks v ≤ 2 then aAt (k0 Q hQ) (hpat.symm ▸ ρ) else 0)
    rw [hgen hpat (aAt (k0 Q hQ))]
    exact hodd_k
  have hfirstFam_some : ∀ (x : CpHomInstance) (hQ : x.pattern ∈ 𝒬) (pad : ℕ),
      f_build (graphSize x.pattern) ≤ pad →
      firstFam (applyPadMode padMode x, pad) = some (fam (k0 x.pattern hQ)) := by
    intro x hQ pad hpad
    have hpat_pad : (applyPadMode padMode x).pattern = x.pattern := by
      cases padMode with
      | none => rfl
      | some b => cases b <;> rfl
    set k := k0 x.pattern hQ
    have hk_le_s : k ≤ graphSize x.pattern := hk0_le_size x.pattern hQ
    have hk_le_pad : k ≤ pad := hk_le_s.trans ((le_max_left _ _).trans hpad)
    have hht_le_pad : haltTime k ≤ pad := by
      have hmem : k ∈ Finset.range (graphSize x.pattern + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_s)
      have hle_sum : haltTime k ≤ ∑ j ∈ Finset.range (graphSize x.pattern + 1), haltTime j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      exact hle_sum.trans ((le_max_right _ _).trans hpad)
    have hnone_lt : ∀ j < k, tryK ((applyPadMode padMode x, pad), j) = none := by
      intro j hj
      cases htr : tryK ((applyPadMode padMode x, pad), j) with
      | none => rfl
      | some w =>
        have ⟨hj2, _, hjpat⟩ := htryK_spec _ _ _ _ htr
        rw [hpat_pad] at hjpat
        exact absurd ⟨hj2, hjpat⟩ (Nat.find_min hQ hj)
    have hsome_k : tryK ((applyPadMode padMode x, pad), k) = some (fam k) :=
      htryK_some _ pad k (hk0_spec x.pattern hQ).1 hht_le_pad
        ((hk0_spec x.pattern hQ).2.trans hpat_pad.symm)
    have hsplit : List.range (pad + 1) =
        List.range k ++ (k :: (List.range (pad - k)).map (· + (k + 1))) := by
      have hpad_eq : pad + 1 = k + (1 + (pad - k)) := by omega
      rw [hpad_eq, List.range_add, List.range_add]
      simp [List.range_one, add_comm]
    dsimp only [firstFam]
    rw [hsplit, List.filterMap_append]
    have hnil : ((List.range k).filterMap fun k' => tryK ((applyPadMode padMode x, pad), k')) =
        [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      exact hnone_lt j (List.mem_range.mp hj)
    rw [hnil, List.nil_append, List.filterMap_cons, hsome_k]
    rfl
  have hred : FPTQueryListReduction (encCpHomInstanceOn 𝒬) (encSubInstanceOn 𝒯)
      (paramCpHom 𝒬) (paramSub 𝒯) (ParityCpHom 𝒬) (ParitySub 𝒯) :=
    parityCpHom_fptQueryList_paritySub_of_oddLinComb hQ_noIso aOf haOf_odd padMode build
      f_build g_H g_C hf_build hg_H hg_C hbuild_poly
      (fun x _ _ pad res hres => by
        dsimp only [build] at hres
        cases hf : firstFam (applyPadMode padMode x, pad) with
        | none => rw [hf] at hres; cases hres
        | some w =>
          rw [hf, List.mem_singleton] at hres
          subst hres
          have hmem_fm : w ∈ (List.range (pad + 1)).filterMap
              fun k' => tryK ((applyPadMode padMode x, pad), k') :=
            List.mem_of_head? hf
          rw [List.mem_filterMap] at hmem_fm
          rcases hmem_fm with ⟨k', _, htr⟩
          have ⟨hk2, hw, _⟩ := htryK_spec _ _ _ _ htr
          subst hw
          exact hH_mem k' hk2 _)
      (fun x hQ hx pad hpad => by
        have hff := hfirstFam_some x hQ pad hpad
        set k := k0 x.pattern hQ
        have hk2 := (hk0_spec x.pattern hQ).1
        have hpat := (hk0_spec x.pattern hQ).2
        have hk_le_s : k ≤ graphSize x.pattern := hk0_le_size x.pattern hQ
        have hsp := hspec k hk2 x hx hpat.symm
        let res := mkHost (fam k, applyPadMode padMode x)
        refine ⟨res.1, res.2, ?_, ?_, hsp.1, ?_, ?_⟩
        · dsimp only [build]; rw [hff]
        · have h1 := hH_const k hk2 (applyPadMode padMode x)
          have hmem : k ∈ Finset.range (graphSize x.pattern + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_s)
          exact h1.trans (Finset.single_le_sum (f := hSizeAt) (fun _ _ => Nat.zero_le _) hmem)
        · have hmem : k ∈ Finset.range (graphSize x.pattern + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_s)
          exact hsp.2.1.trans
            (Finset.single_le_sum (f := fun j => boundC (fam j)) (fun _ _ => Nat.zero_le _) hmem)
        · rw [hsp.2.2]
          have hgen : ∀ {Q₁ Q₂ : Graph} (heq : Q₁ = Q₂) (a : Fracture Q₁.induced → ℕ)
              (Gc : QColouredGraph Q₂.induced {v // v ∈ x.host.vertices}),
              (∑ ρ : Fracture Q₁.induced, if ∀ v, ρ.numBlocks v ≤ 2 then
                  a ρ * colEmbCount (canonicalCol Q₁.induced ρ)
                    (heq.symm ▸ Gc : QColouredGraph Q₁.induced {v // v ∈ x.host.vertices})
                else 0) =
              ∑ ρ : Fracture Q₂.induced, if ∀ v, ρ.numBlocks v ≤ 2 then
                  a (heq.symm ▸ ρ) * colEmbCount (canonicalCol Q₂.induced ρ) Gc else 0 := by
            rintro Q₁ _ rfl a Gc; rfl
          exact Iff.of_eq (congrArg Odd (hgen hpat (aAt k) (x.toQColoured hx))))
  exact (h𝒬_red.trans hred).toFPTTuringReducible

/-- **Single-Fracture Specialization** of `parityW1Hard_paritySub_of_computableOddLinComb`:
used by Section 4.1 (strong `hal`-gadgets), Section 4.2 (stars), and Section 4.3 (forks). -/
theorem parityW1Hard_paritySub_of_computableGadgetFamily
    {𝒯 : Set Graph} {Fam : Type} {encFam : Fam ↪ List Bool}
    (decFam : PartialDecoder encFam)
    {fam : ℕ → Fam}
    (hfam : IsComputable fam encUnary encFam)
    (cert : Fam → GridMinorCert)
    (hcert_poly : ComputableInPolyTime cert encFam encGridMinorCert)
    (hcert_valid : ∀ k ≥ 2,
      (cert (fam k)).IsValid ∧ (cert (fam k)).k = k ∧ NoIsolated (cert (fam k)).pattern.induced)
    (τAt : ∀ k, Fracture (cert (fam k)).pattern.induced)
    (hτ_two : ∀ k ≥ 2, ∀ v, (τAt k).numBlocks v ≤ 2)
    (padMode : Option Bool)
    (mkHost : Fam × CpHomInstance → Graph × EdgeColHost)
    (hmkHost_poly : ComputableInPolyTime mkHost (encPair encFam encCpHomInstance)
      (encPair encGraph encEdgeColHost))
    (boundC : Fam → ℕ)
    (hboundC_poly : ComputableInPolyTime boundC encFam encNat)
    (hH_mem : ∀ k ≥ 2, ∀ x : CpHomInstance, (mkHost (fam k, x)).1 ∈ 𝒯)
    (hH_const : ∀ k ≥ 2, ∀ x : CpHomInstance,
      graphSize (mkHost (fam k, x)).1 ≤ graphSize (mkHost (fam k, ⟨(cert (fam k)).pattern,
        (cert (fam k)).pattern, []⟩)).1)
    (hspec : ∀ k ≥ 2, ∀ (x : CpHomInstance) (hx : x.IsValidSurjective)
      (hpat : x.pattern = (cert (fam k)).pattern),
      let res := mkHost (fam k, applyPadMode padMode x)
      res.2.IsColorDisjoint ∧
      res.2.numColors ≤ boundC (fam k) ∧
      (Odd (Nat.card {S : res.2.toGraph.induced.Subgraph //
          Nonempty (S.coe ≃g res.1.induced) ∧ res.2.IsRainbow S}) ↔
        Odd (colEmbCount (canonicalCol (cert (fam k)).pattern.induced (τAt k))
          (hpat ▸ (x.toQColoured hx) :
            QColouredGraph (cert (fam k)).pattern.induced {v // v ∈ x.host.vertices})))) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  let aAt (k : ℕ) (ρ : Fracture (cert (fam k)).pattern.induced) : ℕ :=
    if ρ = τAt k then 1 else 0
  refine parityW1Hard_paritySub_of_computableOddLinComb decFam hfam cert hcert_poly hcert_valid
    aAt (fun k hk => ?_) padMode mkHost hmkHost_poly boundC hboundC_poly hH_mem hH_const
    (fun k hk x hx hpat => ?_)
  · have hsum : (∑ ρ : Fracture (cert (fam k)).pattern.induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then aAt k ρ else 0) = 1 := by
      rw [Finset.sum_eq_single (τAt k)]
      · simp [aAt, hτ_two k hk]
      · intro ρ _ hne; simp [aAt, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; exact odd_one
  · have hsp := hspec k hk x hx hpat
    refine ⟨hsp.1, hsp.2.1, ?_⟩
    rw [hsp.2.2]
    have hsum : (∑ ρ : Fracture (cert (fam k)).pattern.induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then
          aAt k ρ * colEmbCount (canonicalCol (cert (fam k)).pattern.induced ρ)
            (hpat ▸ (x.toQColoured hx) :
              QColouredGraph (cert (fam k)).pattern.induced {v // v ∈ x.host.vertices})
        else 0) =
      colEmbCount (canonicalCol (cert (fam k)).pattern.induced (τAt k))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (cert (fam k)).pattern.induced {v // v ∈ x.host.vertices}) := by
      rw [Finset.sum_eq_single (τAt k)]
      · simp [aAt, hτ_two k hk]
      · intro ρ _ hne; simp [aAt, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]

end ComputableFamilyHardness

end Papers.arxiv_2301_01696

