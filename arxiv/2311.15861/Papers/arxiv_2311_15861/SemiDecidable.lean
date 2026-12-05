module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2311_15861.Admissibility

import PaperLib.Computability.Halting.RiceShapiro
import Mathlib.Logic.Equiv.List
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Sierpiński Representation and Semi-Decidable Strong Inclusions

This module formalizes the Sierpiński representation of open sets, computably enumerable (c.e.)
open sets, and Proposition 6.1 on semi-decidable strong inclusions from Sections 2.2 and 6.1 of
Emmanuel Rauzy, *Multi-representation associated to the numbering of a subbasis and formal inclusion
relations* (`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29, 2025), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.sierpinskiRep`, `Papers.arxiv_2311_15861.IsCEOpen`,
  `Papers.arxiv_2311_15861.isCEOpen_iff_exists_code`: the Sierpiński representation
  `[ρ → ρ_Si]` of `@TopologicalSpace.Opens X ρ.finalTopology` and characterization of c.e. open
  sets via single-oracle programs.
- `Papers.arxiv_2311_15861.rhoStrong_beta_le_sierpinski`,
  `Papers.arxiv_2311_15861.beta_le_sierpinski_inducedBasis`,
  `Papers.arxiv_2311_15861.beta_le_sierpinski_subbasis`: Proposition 6.1, showing
  `β ≤ [ρ_β^⊆̊ → ρ_Si]` when `⊆̊` is semi-decidable and every point admits a strong
  neighborhood basis.

## Source correspondence

- `NoteRPZ.tex` Section 2.2 (`subsec:Sierpi=000144ski-representation-of`, L604–624) and Section 6.1
  (`sec:Semi-decidable strong inclusion `, Proposition 6.1, L1249–1273).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability TauCeti.Oracle.Single

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length)
    (a : α) : l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-! ## Sierpiński representation of open sets and c.e. open sets -/

private theorem eval_comp_some {O : ℕ →. ℕ} {cf cg : Code} {n y : ℕ}
    (h : Code.eval O cg n = Part.some y) :
    Code.eval O (Code.comp cf cg) n = Code.eval O cf y := by
  rw [Code.eval_comp, h]
  exact Part.bind_some y (fun z ↦ Code.eval O cf z)

private theorem eval_pair_some {O : ℕ →. ℕ} {cf cg : Code} {n y₁ y₂ : ℕ}
    (h₁ : Code.eval O cf n = Part.some y₁) (h₂ : Code.eval O cg n = Part.some y₂) :
    Code.eval O (Code.pair cf cg) n = Part.some (Nat.pair y₁ y₂) := by
  simp [Code.eval_pair, h₁, h₂, Seq.seq]

private theorem eval_prec_succ_some {O : ℕ →. ℕ} {cf cg : Code} {a k y : ℕ}
    (h : Code.eval O (Code.prec cf cg) (Nat.pair a k) = Part.some y) :
    Code.eval O (Code.prec cf cg) (Nat.pair a (k + 1)) =
      Code.eval O cg (Nat.pair a (Nat.pair k y)) := by
  rw [Code.eval_prec_succ, h]
  exact Part.bind_some y (fun z ↦ Code.eval O cg (Nat.pair a (Nat.pair k z)))

private theorem dom_eval_rfind_zero_iff {O : ℕ →. ℕ} {c_body : Code} {a : ℕ}
    {P : ℕ → Bool}
    (hbody : ∀ k : ℕ, Code.eval O c_body (Nat.pair a k) = Part.some (bif P k then 0 else 1)) :
    (Code.eval O (Code.rfind' c_body) (Nat.pair a 0)).Dom ↔ ∃ k : ℕ, P k = true := by
  rw [Code.eval_rfind', Part.dom_iff_mem]
  simp only [Part.mem_map_iff, hbody, Nat.add_zero]
  constructor
  · rintro ⟨_, k, hk, rfl⟩
    have hspec := Nat.rfind_spec hk
    refine ⟨k, ?_⟩
    cases hkP : P k
    · simp [hkP] at hspec
    · rfl
  · rintro ⟨k, hk⟩
    classical
    have hex : ∃ m : ℕ, P m = true := ⟨k, hk⟩
    refine ⟨Nat.find hex, Nat.find hex, Nat.mem_rfind.mpr ⟨?_, fun {i} hi ↦ ?_⟩, rfl⟩
    · simp [Nat.find_spec hex]
    · have hmin : P i = false := Bool.eq_false_iff.mpr (Nat.find_min hex hi)
      simp [hmin]

private theorem subset_opens_iff_mem_preimage {X : Type*} {ρ : MultiRepresentation X}
    {O : @TopologicalSpace.Opens X ρ.finalTopology} {f : ℕ → ℕ} (hf : f ∈ ρ.dom) :
    ρ f ⊆ (O : Set X) ↔ f ∈ ρ.preimage (O : Set X) := by
  let _ : TopologicalSpace X := ρ.finalTopology
  have hsat := ((ρ.isOpen_finalTopology_iff (O : Set X)).mp O.2).1
  refine ⟨fun hsub ↦ ?_, fun hpre x hx ↦ ?_⟩
  · obtain ⟨x, hxf⟩ := ρ.mem_dom_iff.mp hf
    exact ρ.mem_preimage_iff.mpr ⟨x, hxf, hsub hxf⟩
  · exact hsat.symm ▸ Set.mem_biUnion hpre hx

private theorem opens_eq_of_subset_iff {X : Type*} {ρ : MultiRepresentation X}
    {O₁ O₂ : @TopologicalSpace.Opens X ρ.finalTopology}
    (h : ∀ f ∈ ρ.dom, ρ f ⊆ (O₁ : Set X) ↔ ρ f ⊆ (O₂ : Set X)) :
    O₁ = O₂ := by
  let _ : TopologicalSpace X := ρ.finalTopology
  refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
  obtain ⟨f, hxf⟩ := ρ.surjective x
  have hf : f ∈ ρ.dom := ρ.mem_dom_iff.mpr ⟨x, hxf⟩
  have h1 : x ∈ (O₁ : Set X) ↔ ρ f ⊆ (O₁ : Set X) := by
    rw [subset_opens_iff_mem_preimage hf, ρ.mem_preimage_iff]
    exact ⟨fun hx ↦ ⟨x, hxf, hx⟩, fun ⟨y, hyf, hy⟩ ↦
      (ρ.inseparable_of_mem hxf hyf).mem_open_iff O₁.2 |>.mpr hy⟩
  have h2 : x ∈ (O₂ : Set X) ↔ ρ f ⊆ (O₂ : Set X) := by
    rw [subset_opens_iff_mem_preimage hf, ρ.mem_preimage_iff]
    exact ⟨fun hx ↦ ⟨x, hxf, hx⟩, fun ⟨y, hyf, hy⟩ ↦
      (ρ.inseparable_of_mem hxf hyf).mem_open_iff O₂.2 |>.mpr hy⟩
  exact h1.trans ((h f hf).trans h2.symm)

private theorem exists_code_of_computable_nat {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ O n, Code.eval O c n = Part.some (g n) :=
  (Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.1 hg.partrec)).imp
    fun _ h O n ↦ by simp [h O]

private theorem exists_code_of_primrec_nat {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ O n, Code.eval O c n = Part.some (g n) :=
  exists_code_of_computable_nat hg.to_comp

private theorem exists_code_prefix_oracle :
    ∃ c : Code, ∀ (g : ℕ → ℕ) k,
      Code.eval (g : ℕ →. ℕ) c k = Part.some (Encodable.encode ((List.range k).map g)) := by
  obtain ⟨cs, hcs⟩ := exists_code_of_primrec_nat
    (g := fun m ↦ Encodable.encode (Denumerable.ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2])) <|
    Primrec.encode.comp <| Primrec.list_append.comp
      ((Primrec.ofNat _).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const []))
  let cid : Code := Nat.Partrec.Code.id.toSingleOracleCode
  have hcid : ∀ (O : ℕ →. ℕ) (n : ℕ), Code.eval O cid n = Part.some n := fun O n ↦ by
    simp [cid]
  refine ⟨Code.comp
      (Code.prec Code.zero
        (Code.comp cs (Code.pair (Code.comp Code.right Code.right)
          (Code.comp Code.oracle (Code.comp Code.left Code.right)))))
      (Code.pair Code.zero cid), fun g k ↦ ?_⟩
  rw [eval_comp_some (eval_pair_some (Code.eval_zero k) (hcid (g : ℕ →. ℕ) k))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eval_prec_succ_some ih]
    have hright : Code.eval (g : ℕ →. ℕ) Code.right
        (Nat.pair 0 (Nat.pair k (Encodable.encode ((List.range k).map g)))) =
        Part.some (Nat.pair k (Encodable.encode ((List.range k).map g))) := by simp
    have hcomp_inner : Code.eval (g : ℕ →. ℕ)
        (Code.pair (Code.comp Code.right Code.right)
          (Code.comp Code.oracle (Code.comp Code.left Code.right)))
        (Nat.pair 0 (Nat.pair k (Encodable.encode ((List.range k).map g)))) =
        Part.some (Nat.pair (Encodable.encode ((List.range k).map g)) (g k)) := by
      refine eval_pair_some ?_ ?_
      · rw [eval_comp_some hright]; simp
      · have hleft : Code.eval (g : ℕ →. ℕ) (Code.comp Code.left Code.right)
            (Nat.pair 0 (Nat.pair k (Encodable.encode ((List.range k).map g)))) = Part.some k := by
          rw [eval_comp_some hright]; simp
        rw [eval_comp_some hleft]; simp
    rw [eval_comp_some hcomp_inner, hcs]
    simp [List.range_succ]

private theorem exists_code_sim_oracle (c : Code) {O_map : (ℕ → ℕ) → ℕ → ℕ}
    (hsim : ∃ c_pref : Code, ∀ (g : ℕ → ℕ) (k : ℕ),
      Code.eval (g : ℕ →. ℕ) c_pref k =
        Part.some (Encodable.encode ((List.range k).map (O_map g)))) :
    ∃ c' : Code, ∀ g : ℕ → ℕ,
      (Code.eval (g : ℕ →. ℕ) c' 0).Dom ↔
        (Code.eval ((O_map g : ℕ → ℕ) : ℕ →. ℕ) c 0).Dom := by
  obtain ⟨c_pref, hc_pref⟩ := hsim
  let checkFn : ℕ → ℕ := fun m ↦
    bif (Code.evaln (fun z ↦ (Denumerable.ofNat (List ℕ) m.unpair.2)[z]?)
      m.unpair.1 c 0).isSome then 0 else 1
  have hcheck_prim : Primrec checkFn :=
    Primrec.cond
      (Primrec.option_isSome.comp <|
        Code.primrec_evaln_list.comp <|
          ((Primrec.ofNat _).comp (Primrec.snd.comp Primrec.unpair)).pair <|
            (Primrec.fst.comp Primrec.unpair).pair <|
              (Primrec.const c).pair (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1)
  obtain ⟨c_check, hc_check⟩ := exists_code_of_primrec_nat hcheck_prim
  let c_body : Code := Code.comp c_check (Code.pair Code.right (Code.comp c_pref Code.right))
  refine ⟨Code.comp (Code.rfind' c_body) (Code.pair Code.zero Code.zero), fun g ↦ ?_⟩
  have hbody (k : ℕ) :
      Code.eval (g : ℕ →. ℕ) c_body (Nat.pair 0 k) =
        Part.some (bif (Code.evaln (fun z ↦ some (O_map g z)) k c 0).isSome then 0 else 1) := by
    have hright : Code.eval (g : ℕ →. ℕ) Code.right (Nat.pair 0 k) = Part.some k := by simp
    have hpref_k : Code.eval (g : ℕ →. ℕ) (Code.comp c_pref Code.right) (Nat.pair 0 k) =
        Part.some (Encodable.encode ((List.range k).map (O_map g))) := by
      rw [eval_comp_some hright, hc_pref g k]
    rw [eval_comp_some (eval_pair_some hright hpref_k), hc_check]
    simp only [checkFn, Nat.unpair_pair, Denumerable.ofNat_encode, Code.evaln_range_map]
  rw [eval_comp_some (eval_pair_some (Code.eval_zero 0) (Code.eval_zero 0)),
    dom_eval_rfind_zero_iff hbody, Part.dom_iff_mem]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hk
    refine ⟨d.output, ?_⟩
    rw [Code.mem_eval_iff_exists_evaln (σ := fun z ↦ some (O_map g z))
      (O := ((O_map g : ℕ → ℕ) : ℕ →. ℕ)) (fun _ _ ↦ by simp [eq_comm])]
    exact ⟨k, d, hd, rfl⟩
  · rintro ⟨y, hy⟩
    rw [Code.mem_eval_iff_exists_evaln (σ := fun z ↦ some (O_map g z))
      (O := ((O_map g : ℕ → ℕ) : ℕ →. ℕ)) (fun _ _ ↦ by simp [eq_comm])] at hy
    obtain ⟨k, d, hd, _⟩ := hy
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨d, hd⟩⟩

private theorem exists_code_sierpinski_univ :
    ∃ c_univ : Code, ∀ (f q : ℕ → ℕ),
      (Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ) c_univ 0).Dom ↔
        ∃ k : ℕ, q k = 1 ∧ f ∈ PiNat.wordCylinder (Denumerable.ofNat (List ℕ) k) := by
  obtain ⟨c_pref, hc_pref⟩ := exists_code_prefix_oracle
  let testFn : ℕ → ℕ := fun m ↦
    let k := m.unpair.1
    let qk := m.unpair.2.unpair.1
    let L := Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2
    let w := Denumerable.ofNat (List ℕ) k
    bif decide (qk = 1 ∧ (List.range w.length).map (fun i ↦ L.getD (2 * i) 0) = w) then 0 else 1
  have htest_prim : Primrec testFn := by
    have hk : Primrec fun m : ℕ ↦ m.unpair.1 := Primrec.fst.comp Primrec.unpair
    have hqk : Primrec fun m : ℕ ↦ m.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    have hL : Primrec fun m : ℕ ↦ Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2 :=
      (Primrec.ofNat _).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    have hw : Primrec fun m : ℕ ↦ Denumerable.ofNat (List ℕ) m.unpair.1 :=
      (Primrec.ofNat _).comp hk
    have hlen : Primrec fun m : ℕ ↦ (Denumerable.ofNat (List ℕ) m.unpair.1).length :=
      Primrec.list_length.comp hw
    have hmap : Primrec fun m : ℕ ↦
        (List.range (Denumerable.ofNat (List ℕ) m.unpair.1).length).map
          (fun i ↦ (Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2).getD (2 * i) 0) :=
      Primrec.list_map (Primrec.list_range.comp hlen) <|
        (Primrec.list_getD 0).comp (hL.comp Primrec.fst)
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    exact Primrec.cond
      (Primrec.and.comp (Primrec.eq.decide.comp hqk (Primrec.const 1))
        (Primrec.eq.decide.comp hmap hw))
      (Primrec.const 0) (Primrec.const 1)
  obtain ⟨c_test, hc_test⟩ := exists_code_of_primrec_nat htest_prim
  obtain ⟨c_two_len, hc_two_len⟩ := exists_code_of_primrec_nat
    (g := fun k ↦ 2 * (Denumerable.ofNat (List ℕ) k).length) <|
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp (Primrec.ofNat _))
  obtain ⟨c_odd, hc_odd⟩ := exists_code_of_primrec_nat
    (g := fun k ↦ 2 * k + 1) <|
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  let c_body : Code :=
    Code.comp c_test
      (Code.pair Code.right
        (Code.pair (Code.comp Code.oracle (Code.comp c_odd Code.right))
          (Code.comp c_pref (Code.comp c_two_len Code.right))))
  refine ⟨Code.comp (Code.rfind' c_body) (Code.pair Code.zero Code.zero), fun f q ↦ ?_⟩
  have hbody (k : ℕ) :
      Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ) c_body (Nat.pair 0 k) =
        Part.some (bif decide (q k = 1 ∧
          prefixWord f (Denumerable.ofNat (List ℕ) k).length = Denumerable.ofNat (List ℕ) k)
          then 0 else 1) := by
    have hmap_eq :
        (List.range (Denumerable.ofNat (List ℕ) k).length).map
          (fun i ↦ ((List.range (2 * (Denumerable.ofNat (List ℕ) k).length)).map
            (pairStream f q)).getD (2 * i) 0) =
        prefixWord f (Denumerable.ofNat (List ℕ) k).length := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      have h2i : 2 * i < ((List.range (2 * (Denumerable.ofNat (List ℕ) k).length)).map
          (pairStream f q)).length := by simp; omega
      rw [List.getElem_map, List.getElem_range, list_getD_eq_getElem h2i 0,
        List.getElem_map, List.getElem_range, pairStream_two_mul, getElem_prefixWord]
    have hodd : Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ)
        (Code.comp Code.oracle (Code.comp c_odd Code.right)) (Nat.pair 0 k) =
        Part.some (q k) := by
      rw [eval_comp_some (eval_comp_some (by simp : Code.eval _ Code.right (Nat.pair 0 k) =
        Part.some k) |>.trans (hc_odd _ _))]
      simp [pairStream_two_mul_add_one]
    have hpref : Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ)
        (Code.comp c_pref (Code.comp c_two_len Code.right)) (Nat.pair 0 k) =
        Part.some (Encodable.encode
          ((List.range (2 * (Denumerable.ofNat (List ℕ) k).length)).map (pairStream f q))) := by
      rw [eval_comp_some (eval_comp_some (by simp : Code.eval _ Code.right (Nat.pair 0 k) =
        Part.some k) |>.trans (hc_two_len _ _)), hc_pref]
    have hright : Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ) Code.right (Nat.pair 0 k) =
        Part.some k := by simp
    rw [eval_comp_some (eval_pair_some hright (eval_pair_some hodd hpref)), hc_test]
    simp only [testFn, Nat.unpair_pair, Denumerable.ofNat_encode, hmap_eq]
  rw [eval_comp_some (eval_pair_some (Code.eval_zero 0) (Code.eval_zero 0)),
    dom_eval_rfind_zero_iff hbody]
  refine exists_congr fun k ↦ ?_
  have hcyl_eq :
      (prefixWord f (Denumerable.ofNat (List ℕ) k).length = Denumerable.ofNat (List ℕ) k) ↔
        f ∈ PiNat.wordCylinder (Denumerable.ofNat (List ℕ) k) := by
    rw [mem_wordCylinder_iff_isPrefix_prefixWord]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (h.eq_of_length_le (by simp)).symm⟩
  simp [decide_eq_true_eq, hcyl_eq]

/-- Sierpiński representation `[ρ → ρ_Si]` of the open sets `@TopologicalSpace.Opens X
ρ.finalTopology` of the final topology of a multi-representation `ρ`. A stream `p` encodes a
single-oracle code `c = Denumerable.ofNat Code (p 0)` and oracle `q = tailStream p` whose
computation on `pairStream f q` halts at `0` iff `ρ f ⊆ O` for every `f ∈ ρ.dom`. -/
noncomputable def sierpinskiRep {X : Type*} (ρ : MultiRepresentation X) :
    Representation (@TopologicalSpace.Opens X ρ.finalTopology) where
  toPFun p :=
    ⟨∃ O : @TopologicalSpace.Opens X ρ.finalTopology,
        ∀ f ∈ ρ.dom,
          (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
            (Denumerable.ofNat Code (p 0)) 0).Dom ↔ ρ f ⊆ (O : Set X),
      fun hp ↦ hp.choose⟩
  surjective O := by
    let _ : TopologicalSpace X := ρ.finalTopology
    obtain ⟨hsat, hopen_sub⟩ := (ρ.isOpen_finalTopology_iff (O : Set X)).mp O.2
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_sub
    have hW_iff : ∀ f ∈ ρ.dom, f ∈ W ↔ ρ f ⊆ (O : Set X) := fun f hf ↦ by
      have hf' : (⟨f, hf⟩ : ρ.dom) ∈ Subtype.val ⁻¹' W ↔
          (⟨f, hf⟩ : ρ.dom) ∈ {g : ρ.dom | g.1 ∈ ρ.preimage (O : Set X)} :=
        Set.ext_iff.mp hW_eq ⟨f, hf⟩
      exact hf'.trans (subset_opens_iff_mem_preimage hf).symm
    obtain ⟨c_univ, hc_univ⟩ := exists_code_sierpinski_univ
    classical
    let q : ℕ → ℕ := fun k ↦
      if PiNat.wordCylinder (Denumerable.ofNat (List ℕ) k) ⊆ W then 1 else 0
    refine ⟨prependTag (Encodable.encode c_univ) q, Part.mem_mk_iff.mpr ?_⟩
    have hp : ∀ f ∈ ρ.dom,
        (Code.eval ((pairStream f (tailStream (prependTag (Encodable.encode c_univ) q)) :
          ℕ → ℕ) : ℕ →. ℕ) (Denumerable.ofNat Code (prependTag (Encodable.encode c_univ) q 0))
          0).Dom ↔ ρ f ⊆ (O : Set X) := fun f hf ↦ by
      rw [prependTag_zero, Denumerable.ofNat_encode, tailStream_prependTag, hc_univ f q,
        ← hW_iff f hf]
      refine ⟨fun ⟨k, hqk, hfk⟩ ↦ ?_, fun hfW ↦ ?_⟩
      · have hsub : PiNat.wordCylinder (Denumerable.ofNat (List ℕ) k) ⊆ W := by
          by_contra hnot
          simp [q, hnot] at hqk
        exact hsub hfk
      · obtain ⟨n, hn⟩ := Weihrauch.exists_cylinder_subset_of_isOpen hW_open hfW
        let w := prefixWord f n
        let k := Encodable.encode w
        have hwk : Denumerable.ofNat (List ℕ) k = w := Denumerable.ofNat_encode w
        have hfw : f ∈ PiNat.wordCylinder w :=
          mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp [w])
        have hcyl : PiNat.wordCylinder w = PiNat.cylinder f n := by
          rw [← PiNat.cylinder_eq_wordCylinder hfw]
          simp [w]
        refine ⟨k, ?_, by rwa [hwk]⟩
        simp [q, hwk, hcyl, hn]
    have hex : ∃ O' : @TopologicalSpace.Opens X ρ.finalTopology,
        ∀ f ∈ ρ.dom,
          (Code.eval ((pairStream f (tailStream (prependTag (Encodable.encode c_univ) q)) :
            ℕ → ℕ) : ℕ →. ℕ) (Denumerable.ofNat Code (prependTag (Encodable.encode c_univ) q 0))
            0).Dom ↔ ρ f ⊆ (O' : Set X) := ⟨O, hp⟩
    exact ⟨hex, opens_eq_of_subset_iff fun f hf ↦ (hex.choose_spec f hf).symm.trans (hp f hf)⟩

/-- Definitional evaluation formula for `sierpinskiRep`. -/
theorem sierpinskiRep_apply_def {X : Type*} (ρ : MultiRepresentation X) (p : ℕ → ℕ) :
    sierpinskiRep ρ p =
      ⟨∃ O : @TopologicalSpace.Opens X ρ.finalTopology,
          ∀ f ∈ ρ.dom,
            (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
              (Denumerable.ofNat Code (p 0)) 0).Dom ↔ ρ f ⊆ (O : Set X),
        fun hp ↦ hp.choose⟩ := by rfl

@[grind =]
theorem mem_dom_sierpinskiRep_iff {X : Type*} (ρ : MultiRepresentation X) {p : ℕ → ℕ} :
    p ∈ (sierpinskiRep ρ).dom ↔
      ∃ O : @TopologicalSpace.Opens X ρ.finalTopology,
        ∀ f ∈ ρ.dom,
          (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
            (Denumerable.ofNat Code (p 0)) 0).Dom ↔ ρ f ⊆ (O : Set X) := Iff.rfl

@[simp, grind =]
theorem mem_sierpinskiRep_iff {X : Type*} (ρ : MultiRepresentation X) {p : ℕ → ℕ}
    {O : @TopologicalSpace.Opens X ρ.finalTopology} :
    O ∈ sierpinskiRep ρ p ↔
      ∀ f ∈ ρ.dom,
        (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
          (Denumerable.ofNat Code (p 0)) 0).Dom ↔ ρ f ⊆ (O : Set X) := by
  dsimp [sierpinskiRep]
  rw [Part.mem_mk_iff]
  refine ⟨fun ⟨hp, hO⟩ ↦ hO ▸ hp.choose_spec, fun hp ↦ ?_⟩
  have hex : ∃ O' : @TopologicalSpace.Opens X ρ.finalTopology,
      ∀ f ∈ ρ.dom,
        (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
          (Denumerable.ofNat Code (p 0)) 0).Dom ↔ ρ f ⊆ (O' : Set X) := ⟨O, hp⟩
  exact ⟨hex, opens_eq_of_subset_iff fun f hf ↦ (hex.choose_spec f hf).symm.trans (hp f hf)⟩

/-- Preimage formulation of membership in `sierpinskiRep ρ`. -/
theorem mem_sierpinskiRep_iff_preimage {X : Type*} (ρ : MultiRepresentation X) {p : ℕ → ℕ}
    {O : @TopologicalSpace.Opens X ρ.finalTopology} :
    O ∈ sierpinskiRep ρ p ↔
      ∀ f ∈ ρ.dom,
        (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
          (Denumerable.ofNat Code (p 0)) 0).Dom ↔ f ∈ ρ.preimage (O : Set X) := by
  rw [mem_sierpinskiRep_iff]
  exact forall₂_congr fun f hf ↦ by rw [subset_opens_iff_mem_preimage hf]

/-- An open set `O` in `ρ.finalTopology` is `ρ`-c.e. open if it is a computable point of
`sierpinskiRep ρ`. -/
def IsCEOpen {X : Type*} (ρ : MultiRepresentation X)
    (O : @TopologicalSpace.Opens X ρ.finalTopology) : Prop :=
  (sierpinskiRep ρ).IsComputablePoint O

theorem isCEOpen_def {X : Type*} (ρ : MultiRepresentation X)
    (O : @TopologicalSpace.Opens X ρ.finalTopology) :
    IsCEOpen ρ O = (sierpinskiRep ρ).IsComputablePoint O := by rfl

@[simp, grind =]
theorem isCEOpen_iff {X : Type*} (ρ : MultiRepresentation X)
    {O : @TopologicalSpace.Opens X ρ.finalTopology} :
    IsCEOpen ρ O ↔ (sierpinskiRep ρ).IsComputablePoint O := Iff.rfl

/-- Characterization of c.e. open sets via single-oracle codes without an auxiliary oracle
stream. -/
theorem isCEOpen_iff_exists_code {X : Type*} (ρ : MultiRepresentation X)
    (O : @TopologicalSpace.Opens X ρ.finalTopology) :
    IsCEOpen ρ O ↔
      ∃ c : Code, ∀ f ∈ ρ.dom, (Code.eval (f : ℕ →. ℕ) c 0).Dom ↔ ρ f ⊆ (O : Set X) := by
  rw [isCEOpen_iff, Representation.isComputablePoint_iff]
  obtain ⟨c_pref₀, hc_pref₀⟩ := exists_code_prefix_oracle
  let cid : Code := Nat.Partrec.Code.id.toSingleOracleCode
  have hcid : ∀ (O' : ℕ →. ℕ) (n : ℕ), Code.eval O' cid n = Part.some n := fun O' n ↦ by
    simp [cid]
  constructor
  · rintro ⟨p, hp_comp, hp_mem⟩
    rw [mem_sierpinskiRep_iff] at hp_mem
    have hq_comp : Computable (tailStream p) :=
      (hp_comp.comp Computable.succ).of_eq fun n ↦ (tailStream_apply p n).symm
    let convFn : ℕ → ℕ := fun m ↦
      Encodable.encode ((List.range m.unpair.1).map fun z ↦
        bif z.bodd then tailStream p z.div2
        else (Denumerable.ofNat (List ℕ) m.unpair.2).getD z.div2 0)
    have hconv_comp : Computable convFn := by
      refine Computable.encode.comp <| Computable.list_map
        (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.unpair)) ?_
      refine (Computable.cond (Computable.nat_bodd.comp Computable.snd)
        (hq_comp.comp (Computable.nat_div2.comp Computable.snd))
        ((Primrec.list_getD 0).to_comp.comp
          ((Primrec.ofNat (List ℕ)).to_comp.comp
            (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
          (Computable.nat_div2.comp Computable.snd))).to₂
    obtain ⟨c_conv, hc_conv⟩ := exists_code_of_computable_nat hconv_comp
    let c_pref : Code := Code.comp c_conv (Code.pair cid c_pref₀)
    have hsim : ∀ (g : ℕ → ℕ) (k : ℕ),
        Code.eval (g : ℕ →. ℕ) c_pref k =
          Part.some (Encodable.encode ((List.range k).map (pairStream g (tailStream p)))) := by
      intro g k
      rw [eval_comp_some (eval_pair_some (hcid _ k) (hc_pref₀ g k)), hc_conv]
      dsimp only [convFn]
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
      congr 2
      refine List.map_congr_left fun z hz ↦ ?_
      rw [List.mem_range] at hz
      have hz2 : z.div2 < k := lt_of_le_of_lt (by rw [Nat.div2_val]; omega) hz
      rw [pairStream_apply]
      cases z.bodd
      · simp [List.getElem?_range hz2]
      · simp
    obtain ⟨c', hc'⟩ := exists_code_sim_oracle (Denumerable.ofNat Code (p 0)) ⟨c_pref, hsim⟩
    exact ⟨c', fun f hf ↦ (hc' f).trans (hp_mem f hf)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c_two, hc_two⟩ := exists_code_of_primrec_nat (g := fun k ↦ 2 * k) <|
      Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
    let extFn : ℕ → ℕ := fun m ↦
      Encodable.encode ((List.range m.unpair.1).map fun i ↦
        (Denumerable.ofNat (List ℕ) m.unpair.2).getD (2 * i) 0)
    have hext_prim : Primrec extFn :=
      Primrec.encode.comp <| Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp Primrec.unpair))
        ((Primrec.list_getD 0).comp
          ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    obtain ⟨c_ext, hc_ext⟩ := exists_code_of_primrec_nat hext_prim
    let c_pref : Code := Code.comp c_ext (Code.pair cid (Code.comp c_pref₀ c_two))
    have hsim : ∀ (g : ℕ → ℕ) (k : ℕ),
        Code.eval (g : ℕ →. ℕ) c_pref k =
          Part.some (Encodable.encode ((List.range k).map (fstStream g))) := by
      intro g k
      have h2 : Code.eval (g : ℕ →. ℕ) (Code.comp c_pref₀ c_two) k =
          Part.some (Encodable.encode ((List.range (2 * k)).map g)) := by
        rw [eval_comp_some (hc_two _ _), hc_pref₀ g (2 * k)]
      rw [eval_comp_some (eval_pair_some (hcid _ k) h2), hc_ext]
      dsimp only [extFn]
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
      congr 2
      refine List.map_congr_left fun i hi ↦ ?_
      rw [List.mem_range] at hi
      have h2i : 2 * i < ((List.range (2 * k)).map g).length := by simp; omega
      rw [list_getD_eq_getElem h2i 0, List.getElem_map, List.getElem_range, fstStream_apply]
    obtain ⟨c', hc'⟩ := exists_code_sim_oracle c ⟨c_pref, hsim⟩
    refine ⟨prependTag (Encodable.encode c') (fun _ ↦ 0),
      computable_prependTag (Encodable.encode c') (Computable.const 0), ?_⟩
    rw [mem_sierpinskiRep_iff]
    intro f hf
    rw [prependTag_zero, Denumerable.ofNat_encode, tailStream_prependTag, hc' (pairStream f _),
      fstStream_pairStream]
    exact hc f hf

/-! ## Section 6.1: Semi-decidable strong inclusion and c.e. open sets -/

/-- **Proposition 6.1 (direct subbasis version):** if `S` covers `X`, admits strong neighborhood
bases for a semi-decidable strong inclusion `r`, then basic open sets are uniformly c.e. open
for `S.rhoStrong r`. -/
theorem rhoStrong_beta_le_sierpinski {X : Type*} (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r)
    (hsemi : IsSemiDecidableRelOn S.dom r) :
    IsComputableMap S.numbering.toRepresentation
      (sierpinskiRep (S.rhoStrong r hcov hstrong))
      ((fun U : S.sets ↦
        @TopologicalSpace.Opens.mk X (S.rhoStrong r hcov hstrong).finalTopology U.1 (by
          rw [S.finalTopology_rhoStrong hr hcov hstrong]
          exact S.isOpen_generatedTopology_of_mem U.2)) :
        S.sets →. @TopologicalSpace.Opens X (S.rhoStrong r hcov hstrong).finalTopology) := by
  classical
  obtain ⟨W, hW_re, hW_iff⟩ := isSemiDecidableRelOn_iff.mp hsemi
  obtain ⟨cW, hcW⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.mp hW_re
  let fa : ℕ → ℕ := fun m ↦ m.unpair.1.unpair.1
  let fb : ℕ → ℕ := fun m ↦ m.unpair.1.unpair.2
  let fs : ℕ → ℕ := fun m ↦ m.unpair.2
  let testFn : ℕ → ℕ := fun m ↦
    bif (Nat.Partrec.Code.evaln (fs m) cW (Encodable.encode (fa m, fb m))).isSome then 0 else 1
  have htest_prim : Primrec testFn := by
    have ha : Primrec fa :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    have hb : Primrec fb :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    have hs : Primrec fs := Primrec.snd.comp Primrec.unpair
    have heval : Primrec fun m : ℕ ↦
        (Nat.Partrec.Code.evaln (fs m) cW (Encodable.encode (fa m, fb m))).isSome :=
      Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
        (hs.pair (Primrec.const cW)).pair (Primrec.encode.comp (ha.pair hb))
    exact Primrec.cond heval (Primrec.const 0) (Primrec.const 1)
  obtain ⟨c_test, hc_test⟩ := exists_code_of_primrec_nat htest_prim
  obtain ⟨c_even, hc_even⟩ := exists_code_of_primrec_nat
    (g := fun k : ℕ ↦ 2 * k.unpair.1) <|
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.unpair)
  let c_one : Code := Code.comp Code.succ Code.zero
  have hc_one : ∀ (O : ℕ →. ℕ) (n : ℕ), Code.eval O c_one n = Part.some 1 := fun O n ↦ by
    rw [eval_comp_some (Code.eval_zero n), Code.eval_succ]
  let c_body : Code :=
    Code.comp c_test
      (Code.pair
        (Code.pair (Code.comp Code.oracle (Code.comp c_even Code.right))
          (Code.comp Code.oracle c_one))
        (Code.comp Code.right Code.right))
  let c_prog : Code := Code.comp (Code.rfind' c_body) (Code.pair Code.zero Code.zero)
  refine isComputableMap_iff.mpr ⟨fun q ↦ Part.some (prependTag (Encodable.encode c_prog) q),
    isType2Computable_prependTag (Encodable.encode c_prog),
    isRealizer_lift_iff.mpr fun q U hqU ↦ ?_⟩
  refine ⟨prependTag (Encodable.encode c_prog) q, Part.mem_some _, ?_⟩
  rw [Numbering.mem_toRepresentation_iff] at hqU
  obtain ⟨hq_const, hq0_dom', hq0_eq⟩ := hqU
  have hq0_dom : q 0 ∈ S.dom := S.dom_def.symm ▸ hq0_dom'
  rw [mem_sierpinskiRep_iff]
  intro f hf
  rw [prependTag_zero, Denumerable.ofNat_encode, tailStream_prependTag]
  have hbody (k : ℕ) :
      Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ) c_body (Nat.pair 0 k) =
        Part.some (bif (Nat.Partrec.Code.evaln k.unpair.2 cW
          (Encodable.encode (f k.unpair.1, q 0))).isSome then 0 else 1) := by
    have heven : Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ)
        (Code.comp Code.oracle (Code.comp c_even Code.right)) (Nat.pair 0 k) =
        Part.some (f k.unpair.1) := by
      rw [eval_comp_some (eval_comp_some (by simp : Code.eval _ Code.right (Nat.pair 0 k) =
        Part.some k) |>.trans (hc_even _ _))]
      simp [pairStream_two_mul]
    have hone : Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ)
        (Code.comp Code.oracle c_one) (Nat.pair 0 k) = Part.some (q 0) := by
      rw [eval_comp_some (hc_one _ _)]
      simpa using (pairStream_two_mul_add_one f q 0)
    have hright : Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ)
        (Code.comp Code.right Code.right) (Nat.pair 0 k) = Part.some k.unpair.2 := by
      rw [eval_comp_some (by simp : Code.eval _ Code.right (Nat.pair 0 k) = Part.some k)]
      simp
    rw [eval_comp_some (eval_pair_some (eval_pair_some heven hone) hright), hc_test]
    simp [testFn, fa, fb, fs]
  have hdom_iff :
      (Code.eval ((pairStream f q : ℕ → ℕ) : ℕ →. ℕ) c_prog 0).Dom ↔
        ∃ i : ℕ, r (f i) (q 0) := by
    rw [eval_comp_some (eval_pair_some (Code.eval_zero 0) (Code.eval_zero 0)),
      dom_eval_rfind_zero_iff hbody]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
      have hmem : (f k.unpair.1, q 0) ∈ cW.domSet :=
        Nat.Partrec.Code.mem_domSet.mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)
      rw [hcW] at hmem
      obtain ⟨x, hxf⟩ := (S.rhoStrong r hcov hstrong).mem_dom_iff.mp hf
      have hx := S.isStrongNhdsBasis_iff.mp ((S.mem_rhoStrong_iff r hcov hstrong).mp hxf)
      have hf_dom : f k.unpair.1 ∈ S.dom := hx.1.1 (Set.mem_range_self k.unpair.1)
      exact ⟨k.unpair.1, (hW_iff _ hf_dom (q 0) hq0_dom).mpr hmem⟩
    · rintro ⟨i, hri⟩
      obtain ⟨x, hxf⟩ := (S.rhoStrong r hcov hstrong).mem_dom_iff.mp hf
      have hx := S.isStrongNhdsBasis_iff.mp ((S.mem_rhoStrong_iff r hcov hstrong).mp hxf)
      have hf_dom : f i ∈ S.dom := hx.1.1 (Set.mem_range_self i)
      have hW_mem : (f i, q 0) ∈ cW.domSet := by
        rw [hcW]
        exact (hW_iff _ hf_dom (q 0) hq0_dom).mp hri
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Nat.Partrec.Code.mem_domSet.mp hW_mem)
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      refine ⟨Nat.pair i s, ?_⟩
      simp only [Nat.unpair_pair, Option.isSome_iff_exists]
      exact ⟨y, hs⟩
  rw [hdom_iff]
  have hU_eq : U.1 = S.setAt (q 0) hq0_dom := by
    rw [S.setAt_def]
    exact congrArg Subtype.val hq0_eq.symm
  change (∃ i : ℕ, r (f i) (q 0)) ↔ S.rhoStrong r hcov hstrong f ⊆ U.1
  rw [hU_eq]
  refine ⟨fun ⟨i, hri⟩ y hyf ↦ ?_, fun hsub ↦ ?_⟩
  · have hy := S.isStrongNhdsBasis_iff.mp ((S.mem_rhoStrong_iff r hcov hstrong).mp hyf)
    have hfi_dom : f i ∈ S.dom := hy.1.1 (Set.mem_range_self i)
    exact (S.isStrongInclusion_iff.mp hr).2 hfi_dom hq0_dom hri
      (hy.1.2 (f i) (Set.mem_range_self i))
  · obtain ⟨x, hxf⟩ := (S.rhoStrong r hcov hstrong).mem_dom_iff.mp hf
    have hx := S.isStrongNhdsBasis_iff.mp ((S.mem_rhoStrong_iff r hcov hstrong).mp hxf)
    obtain ⟨b₂, ⟨i, rfl⟩, hri⟩ := hx.2 (q 0) hq0_dom (hsub hxf)
    exact ⟨i, hri⟩

/-- **Proposition 6.1 (induced-basis version):** basic open sets in `S.inducedBasis` are
uniformly c.e. open for `S.rhoSubStrong r`. -/
theorem beta_le_sierpinski_inducedBasis {X : Type*} (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r) (hstrong : S.inducedBasis.HasStrongNhdsBases r)
    (hsemi : IsSemiDecidableRelOn S.inducedBasis.dom r) :
    IsComputableMap S.inducedBasis.numbering.toRepresentation
      (sierpinskiRep (S.rhoSubStrong r hstrong))
      ((fun U : S.inducedBasis.sets ↦
        @TopologicalSpace.Opens.mk X (S.rhoSubStrong r hstrong).finalTopology U.1 (by
          rw [S.finalTopology_rhoSubStrong hr hstrong, ← S.generatedTopology_inducedBasis_eq]
          exact S.inducedBasis.isOpen_generatedTopology_of_mem U.2)) :
        S.inducedBasis.sets →.
          @TopologicalSpace.Opens X (S.rhoSubStrong r hstrong).finalTopology) := by
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp
    (rhoStrong_beta_le_sierpinski S.inducedBasis hr S.coversUniv_inducedBasis hstrong hsemi)
  refine isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun q U hqU ↦ ?_⟩
  obtain ⟨p, hqp, hp⟩ := isRealizer_lift_iff.mp hreal hqU
  refine ⟨p, hqp, ?_⟩
  rw [mem_sierpinskiRep_iff] at hp ⊢
  intro f hf
  suffices h : (Code.eval ((pairStream f (tailStream p) : ℕ → ℕ) : ℕ →. ℕ)
      (Denumerable.ofNat Code (p 0)) 0).Dom ↔ S.rhoSubStrong r hstrong f ⊆ U.1 from h
  rw [S.rhoSubStrong_def] at hf ⊢
  exact hp f hf

/-- **Proposition 6.1 (subbasis version):** if `r` is a semi-decidable strong inclusion on
`S.inducedBasis` admitting strong neighborhood bases at every point, then `S.sets` are uniformly
c.e. open sets for `S.rhoSubStrong r`. -/
theorem beta_le_sierpinski_subbasis {X : Type*} (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.inducedBasis.IsStrongInclusion r) (hstrong : S.inducedBasis.HasStrongNhdsBases r)
    (hsemi : IsSemiDecidableRelOn S.inducedBasis.dom r) :
    IsComputableMap S.numbering.toRepresentation
      (sierpinskiRep (S.rhoSubStrong r hstrong))
      ((fun U : S.sets ↦
        @TopologicalSpace.Opens.mk X (S.rhoSubStrong r hstrong).finalTopology U.1 (by
          rw [S.finalTopology_rhoSubStrong hr hstrong]
          exact S.isOpen_generatedTopology_of_mem U.2)) :
        S.sets →. @TopologicalSpace.Opens X (S.rhoSubStrong r hstrong).finalTopology) := by
  let hmem : ∀ U : S.sets, U.1 ∈ S.inducedBasis.sets := fun U ↦ by
    obtain ⟨n, hn, hnU⟩ := S.mem_sets_iff_exists_dom.mp U.2
    let m := Finset.equivBitIndices.symm {n}
    have hm : m ∈ S.inducedBasis.dom := by
      rw [S.mem_dom_inducedBasis_iff]
      intro k hk
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
      exact hk ▸ hn
    have hset : S.inducedBasis.setAt m hm = U.1 := by
      ext x
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter, ← hnU]
      refine ⟨fun hx ↦ hx ⟨n, by simp [m]⟩, fun hx ⟨k, hk⟩ ↦ ?_⟩
      have hkn : k = n := by simpa [m] using hk
      subst hkn; exact hx
    exact hset ▸ S.inducedBasis.setAt_mem_sets hm
  let incl : S.sets → S.inducedBasis.sets := fun U ↦ ⟨U.1, hmem U⟩
  have hincl_comp : IsComputableMap S.numbering.toRepresentation
      S.inducedBasis.numbering.toRepresentation (incl : S.sets →. S.inducedBasis.sets) := by
    let ψ : ℕ → ℕ → ℕ := fun n _ ↦ Finset.equivBitIndices.symm {n}
    have hψ_prim : Primrec₂ ψ :=
      ((Primrec.equivBitIndices_symm_toFinset.comp
        (Primrec.list_cons.comp Primrec.fst (Primrec.const ([] : List ℕ)))).of_eq
        (g := fun p : ℕ × ℕ ↦ ψ p.1 p.2) fun p ↦ by dsimp only [ψ]; simp).to₂
    refine isComputableMap_iff.mpr ⟨fun q ↦ Part.some (ψ (q 0)),
      isType2Computable_apply_zero hψ_prim.to_comp,
      isRealizer_lift_iff.mpr fun q U hqU ↦ ?_⟩
    rw [Numbering.mem_toRepresentation_iff] at hqU
    obtain ⟨_, hq0_dom', hq0_eq⟩ := hqU
    have hq0_dom : q 0 ∈ S.dom := S.dom_def.symm ▸ hq0_dom'
    refine ⟨ψ (q 0), Part.mem_some _, ?_⟩
    rw [Numbering.mem_toRepresentation_iff]
    let m := Finset.equivBitIndices.symm {q 0}
    have hm : m ∈ S.inducedBasis.dom := by
      rw [S.mem_dom_inducedBasis_iff]
      intro k hk
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
      exact hk ▸ hq0_dom
    have hm' : ψ (q 0) 0 ∈ S.inducedBasis.numbering.dom := S.inducedBasis.dom_def ▸ hm
    refine ⟨fun _ ↦ rfl, hm', Subtype.ext ?_⟩
    have hU_eq : U.1 = S.setAt (q 0) hq0_dom := by
      rw [S.setAt_def]
      exact congrArg Subtype.val hq0_eq.symm
    change (S.inducedBasis.numbering.eval m hm').1 = (incl U).1
    rw [← S.inducedBasis.setAt_def m hm]
    dsimp only [incl]
    rw [hU_eq]
    ext x
    rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
    refine ⟨fun hx ↦ hx ⟨q 0, by simp [m]⟩, fun hx ⟨k, hk⟩ ↦ ?_⟩
    have hkn : k = q 0 := by simpa [m] using hk
    subst hkn; exact hx
  exact (beta_le_sierpinski_inducedBasis S hr hstrong hsemi).comp_total hincl_comp

end Papers.arxiv_2311_15861
