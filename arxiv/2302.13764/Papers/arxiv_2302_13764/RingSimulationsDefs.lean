module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.CircuitCombinators

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log

/-!
# Section 5 Foundations: Simulation Maps and Generic Gate-Simulation Compiler

This module formalizes Definition 5.1 (`arxiv_ringcircs.tex:1699-1713`) of Timon Barlag,
Florian Chudigiewitsch, and Sabrina Alexandra Gaube, *"Logical Characterization of Algebraic
Circuit Classes over Integral Domains"* (`arXiv:2302.13764`), together with reflexivity,
transitivity, and a reusable gate-by-gate algebraic circuit compiler supporting Theorems 5.2–5.3,
Corollary 5.4, and Lemmas 5.5–5.6:

* `BlockLang`, `flattenBlockLang`, `MemBlockClass`, `IsSimMap`, `SimSub`, `SimEq`, `SimStrictSub`:
  block-language simulation maps and the preorder `⊆_sim`, equivalence `=_sim`, and strict order
  `⊂_sim` on nonuniform complexity classes.
* `simSub_refl`, `simSub_trans`, `simEq_refl`, `simEq_symm`, `simEq_trans`: preorder and
  equivalence laws (`arxiv_ringcircs.tex:1711`).
* `simSub_AC_of_gate_compiler`, `simSub_NC_of_gate_compiler`: master simulation theorems turning
  constant-depth wire-encoded gate gadgets into `AC^i` and `NC^i` simulation maps for all `i : ℕ`.
* `simSub_AC_of_orderPreserving_ringHom`, `simSub_NC_of_orderPreserving_ringHom`: simulation
  inclusions induced by order-preserving injective ring homomorphisms.
-/

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

universe u v w

public section

/-! ## Definition 5.1: `C`-Simulation Maps and Relations `⊆_sim`, `=_sim`, `⊂_sim` -/

/-- A language of words over `k`-tuples `R^k` (`(R^k)^*`), matching `A ⊆ (R^k)^*` in
Definition 5.1 (`arxiv_ringcircs.tex:1704`). -/
abbrev BlockLang (R : Type u) (k : ℕ) : Type u :=
  Set (List (Fin k → R))

/-- Flatten a block language `A ⊆ (R^k)^*` into a word language `Language R` by concatenating
each `k`-tuple block into `k` consecutive symbols. -/
def flattenBlockLang {R : Type u} {k : ℕ} (A : BlockLang R k) : Language R :=
  { w : List R | ∃ xs ∈ A, w = xs.flatMap List.ofFn }

/-- Membership `A ∈ C_{R^k}` of a `k`-block language in a circuit class `C` over `R`
(Definition 5.1, `arxiv_ringcircs.tex:1704`). -/
def MemBlockClass {R : Type u} (C : Set (Language R)) (k : ℕ) (A : BlockLang R k) : Prop :=
  flattenBlockLang A ∈ C

/-- Apply a block-length-preserving map `f : List R₁ → List R₂` to every `k`-tuple block of a
word `xs : List (Fin k → R₁)`, producing a word of `ℓ`-tuple blocks. -/
def mapBlocks {R₁ : Type u} {R₂ : Type v} {k ℓ : ℕ}
    (f : List R₁ → List R₂) (hℓ : ∀ x : Fin k → R₁, (f (List.ofFn x)).length = ℓ)
    (xs : List (Fin k → R₁)) : List (Fin ℓ → R₂) :=
  xs.map fun x => fun i => (f (List.ofFn x)).get (i.cast (hℓ x).symm)

/-- **`C`-simulation map** from `R₁` to `R₂` (Definition 5.1, `arxiv_ringcircs.tex:1699-1709`):
an injective map `f : R₁^* → R₂^*` translating every `k`-block language `A ∈ C₁` (`k > 0`) to an
`ℓ`-block language `B ∈ C₂` (`ℓ > 0`) via blockwise action
`f(x₁, ..., x_m) = (f(x₁), ..., f(x_m))`. -/
def IsSimMap {R₁ : Type u} {R₂ : Type v}
    (C₁ : Set (Language R₁)) (C₂ : Set (Language R₂))
    (f : List R₁ → List R₂) : Prop :=
  Function.Injective f ∧
    ∀ (k : ℕ), 0 < k → ∀ (A : BlockLang R₁ k), MemBlockClass C₁ k A →
      ∃ (ℓ : ℕ) (_ : 0 < ℓ) (B : BlockLang R₂ ℓ)
        (hℓ : ∀ x : Fin k → R₁, (f (List.ofFn x)).length = ℓ),
        MemBlockClass C₂ ℓ B ∧
        (∀ xs : List (Fin k → R₁),
          f (xs.flatMap List.ofFn) = (mapBlocks f hℓ xs).flatMap List.ofFn) ∧
        (∀ xs : List (Fin k → R₁), xs ∈ A ↔ mapBlocks f hℓ xs ∈ B)

/-- Simulation inclusion `C₁ ⊆_sim C₂` (Definition 5.1, `arxiv_ringcircs.tex:1708`). -/
def SimSub {R₁ : Type u} {R₂ : Type v}
    (C₁ : Set (Language R₁)) (C₂ : Set (Language R₂)) : Prop :=
  ∃ f : List R₁ → List R₂, IsSimMap C₁ C₂ f

/-- Simulation equivalence `C₁ =_sim C₂` (Definition 5.1, `arxiv_ringcircs.tex:1708`). -/
def SimEq {R₁ : Type u} {R₂ : Type v}
    (C₁ : Set (Language R₁)) (C₂ : Set (Language R₂)) : Prop :=
  SimSub C₁ C₂ ∧ SimSub C₂ C₁

/-- Strict simulation inclusion `C₁ ⊂_sim C₂` (Definition 5.1, `arxiv_ringcircs.tex:1708`). -/
def SimStrictSub {R₁ : Type u} {R₂ : Type v}
    (C₁ : Set (Language R₁)) (C₂ : Set (Language R₂)) : Prop :=
  SimSub C₁ C₂ ∧ ¬ SimSub C₂ C₁

theorem mem_flattenBlockLang_iff {R : Type u} {k : ℕ} {A : BlockLang R k} {w : List R} :
    w ∈ flattenBlockLang A ↔ ∃ xs ∈ A, w = xs.flatMap List.ofFn := by
  rfl

theorem memBlockClass_iff {R : Type u} {C : Set (Language R)} {k : ℕ} {A : BlockLang R k} :
    MemBlockClass C k A ↔ flattenBlockLang A ∈ C := by
  rfl

theorem mapBlocks_eq {R₁ : Type u} {R₂ : Type v} {k ℓ : ℕ}
    (f : List R₁ → List R₂) (hℓ : ∀ x : Fin k → R₁, (f (List.ofFn x)).length = ℓ)
    (xs : List (Fin k → R₁)) :
    mapBlocks f hℓ xs =
      xs.map fun x => fun i => (f (List.ofFn x)).get (i.cast (hℓ x).symm) := by
  rfl

theorem simSub_iff {R₁ : Type u} {R₂ : Type v}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} :
    SimSub C₁ C₂ ↔ ∃ f : List R₁ → List R₂, IsSimMap C₁ C₂ f :=
  Iff.rfl

theorem isSimMap_iff {R₁ : Type u} {R₂ : Type v}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} {f : List R₁ → List R₂} :
    IsSimMap C₁ C₂ f ↔
      Function.Injective f ∧
        ∀ (k : ℕ), 0 < k → ∀ (A : BlockLang R₁ k), MemBlockClass C₁ k A →
          ∃ (ℓ : ℕ) (_ : 0 < ℓ) (B : BlockLang R₂ ℓ)
            (hℓ : ∀ x : Fin k → R₁, (f (List.ofFn x)).length = ℓ),
            MemBlockClass C₂ ℓ B ∧
            (∀ xs : List (Fin k → R₁),
              f (xs.flatMap List.ofFn) = (mapBlocks f hℓ xs).flatMap List.ofFn) ∧
            (∀ xs : List (Fin k → R₁), xs ∈ A ↔ mapBlocks f hℓ xs ∈ B) :=
  Iff.rfl

theorem isSimMap_injective {R₁ : Type u} {R₂ : Type v}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} {f : List R₁ → List R₂}
    (h : IsSimMap C₁ C₂ f) : Function.Injective f :=
  h.1

theorem simEq_iff {R₁ : Type u} {R₂ : Type v}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} :
    SimEq C₁ C₂ ↔ SimSub C₁ C₂ ∧ SimSub C₂ C₁ :=
  Iff.rfl

theorem simStrictSub_iff {R₁ : Type u} {R₂ : Type v}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} :
    SimStrictSub C₁ C₂ ↔ SimSub C₁ C₂ ∧ ¬ SimSub C₂ C₁ :=
  Iff.rfl

theorem list_flatMap_ofFn_injective {R : Type u} {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun xs : List (Fin k → R) => xs.flatMap List.ofFn) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have hlen := congrArg List.length h
      simp at hlen
      omega
  | cons x xs' ih =>
    intro ys h
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
      omega
    | cons y ys' =>
      simp only [List.flatMap_cons] at h
      have hlen : (List.ofFn x).length = (List.ofFn y).length := by simp
      obtain ⟨hxy, hrest⟩ := List.append_inj h hlen
      exact congrArg₂ List.cons (List.ofFn_injective hxy) (ih hrest)

/-- Reflexivity of `⊆_sim` (`arxiv_ringcircs.tex:1711`). -/
theorem simSub_refl {R : Type u} (C : Set (Language R)) : SimSub C C := by
  refine ⟨id, Function.injective_id, fun k hk A hA => ?_⟩
  refine ⟨k, hk, A, fun x => by simp, hA, fun xs => ?_, fun xs => ?_⟩
  · have hm : mapBlocks id (fun x : Fin k → R => by simp) xs = xs := by
      unfold mapBlocks
      induction xs with
      | nil => rfl
      | cons x xs' ih =>
        simp only [List.map_cons, ih]
        congr 1
        funext i
        simp
    rw [hm]
    rfl
  · have hm : mapBlocks id (fun x : Fin k → R => by simp) xs = xs := by
      unfold mapBlocks
      induction xs with
      | nil => rfl
      | cons x xs' ih =>
        simp only [List.map_cons, ih]
        congr 1
        funext i
        simp
    rw [hm]

/-- Transitivity of `⊆_sim` (`arxiv_ringcircs.tex:1711`). -/
theorem simSub_trans {R₁ : Type u} {R₂ : Type v} {R₃ : Type w}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} {C₃ : Set (Language R₃)}
    (h₁₂ : SimSub C₁ C₂) (h₂₃ : SimSub C₂ C₃) : SimSub C₁ C₃ := by
  obtain ⟨f, hfinj, hf⟩ := h₁₂
  obtain ⟨g, hginj, hg⟩ := h₂₃
  refine ⟨g ∘ f, hginj.comp hfinj, fun k hk A hA => ?_⟩
  obtain ⟨ℓ, hℓpos, B, hℓ, hB, hflat₁, hiff₁⟩ := hf k hk A hA
  obtain ⟨r, hrpos, D, hr, hD, hflat₂, hiff₂⟩ := hg ℓ hℓpos B hB
  have hofFn : ∀ x : Fin k → R₁,
      List.ofFn (fun i : Fin ℓ => (f (List.ofFn x)).get (i.cast (hℓ x).symm)) =
        f (List.ofFn x) := fun x => by
    refine List.ext_get (by simp [hℓ x]) fun j h₁ h₂ => ?_
    simp
  have hlen : ∀ x : Fin k → R₁, ((g ∘ f) (List.ofFn x)).length = r := fun x => by
    change (g (f (List.ofFn x))).length = r
    rw [← hofFn x]
    exact hr _
  have hcompBlocks : ∀ xs : List (Fin k → R₁),
      mapBlocks (g ∘ f) hlen xs = mapBlocks g hr (mapBlocks f hℓ xs) := fun xs => by
    unfold mapBlocks
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    funext i
    dsimp only [Function.comp_apply]
    have hEq := hofFn x
    congr 1
    · exact congrArg g hEq.symm
    · exact Fin.heq_ext_iff (by rw [hEq]) |>.mpr rfl
  refine ⟨r, hrpos, D, hlen, hD, fun xs => ?_, fun xs => ?_⟩
  · change g (f (xs.flatMap List.ofFn)) = _
    rw [hflat₁ xs, hflat₂ (mapBlocks f hℓ xs), hcompBlocks xs]
  · rw [hiff₁ xs, hiff₂ (mapBlocks f hℓ xs), hcompBlocks xs]

theorem simEq_refl {R : Type u} (C : Set (Language R)) : SimEq C C :=
  ⟨simSub_refl C, simSub_refl C⟩

theorem simEq_symm {R₁ : Type u} {R₂ : Type v}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)}
    (h : SimEq C₁ C₂) : SimEq C₂ C₁ :=
  ⟨h.2, h.1⟩

theorem simEq_trans {R₁ : Type u} {R₂ : Type v} {R₃ : Type w}
    {C₁ : Set (Language R₁)} {C₂ : Set (Language R₂)} {C₃ : Set (Language R₃)}
    (h₁₂ : SimEq C₁ C₂) (h₂₃ : SimEq C₂ C₃) : SimEq C₁ C₃ :=
  ⟨simSub_trans h₁₂.1 h₂₃.1, simSub_trans h₂₃.2 h₁₂.2⟩

/-! ## Generic Wire-Encoded Gate-Simulation Compiler -/

private structure CompiledProg (R₂ : Type v) (N m g : ℕ) where
  size : ℕ
  prog : Program (algSignature R₂) (N * m) size
  mapWire : Wire N g → Fin m → Wire (N * m) size

private def compileAlgProgram {R₁ : Type u} {R₂ : Type v} {N m : ℕ}
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m) :
    ∀ {g : ℕ}, Program (algSignature R₁) N g → CompiledProg R₂ N m g
  | _, .empty =>
    { size := 0
      prog := .empty
      mapWire := fun w r =>
        match w with
        | .input i => .input (finProdFinEquiv (i, r))
        | .gate k => k.elim0 }
  | _, .gate p line =>
    let prev := compileAlgProgram gadget p
    let G := gadget line.op
    let feed : Fin (line.op.arity * m) → Wire (N * m) prev.size :=
      fun q => prev.mapWire (line.wires (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
    { size := prev.size + G.size
      prog := prev.prog.append feed G.program
      mapWire := fun w r =>
        match w with
        | .input i => (prev.mapWire (.input i) r).castAdd G.size
        | .gate k =>
          Fin.lastCases (Program.appendedWire feed (G.outputs r))
            (fun k' => (prev.mapWire (.gate k') r).castAdd G.size) k }

private theorem program_depth_le_size_local {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g), p.depth ≤ g
  | 0, .empty => by simp [Program.depth]
  | g + 1, .gate p line => by
    rw [Program.depth_gate]
    refine max_le ((program_depth_le_size_local p).trans (Nat.le_succ g)) ?_
    rw [Line.depth_le_add_one_iff]
    intro a
    exact (p.wireDepths_le_depth _).trans (program_depth_le_size_local p)

private theorem program_fanInAtMost_append {σ : Signature} {n k g₁ g₂ F : ℕ}
    {p : Program σ n g₁} {feed : Fin k → Wire n g₁} {q : Program σ k g₂}
    (hp : p.FanInAtMost F) (hq : q.FanInAtMost F) :
    (p.append feed q).FanInAtMost F := by
  induction q with
  | empty => exact hp
  | gate q line ih =>
    exact ⟨ih hq.1, hq.2⟩

private theorem compileAlgProgram_trace {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [LT R₂] {N m B : ℕ}
    (Inv : (Fin m → R₂) → Prop) (dec : (Fin m → R₂) → R₁)
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (hgadget : ∀ (op : AlgOp R₁), op.arity ≤ B →
      ∀ (u : Fin (op.arity * m) → R₂),
        (∀ a : Fin op.arity, Inv (fun r => u (finProdFinEquiv (a, r)))) →
        Inv ((gadget op).eval (algInterpretation R₂) u) ∧
        dec ((gadget op).eval (algInterpretation R₂) u) =
          algInterpretation R₁ op (fun a => dec (fun r => u (finProdFinEquiv (a, r))))) :
    ∀ {g : ℕ} (p : Program (algSignature R₁) N g), p.FanInAtMost B →
      ∀ (y : Fin (N * m) → R₂),
        (∀ i : Fin N, Inv (fun r => y (finProdFinEquiv (i, r)))) →
        ∀ (w : Wire N g),
          Inv (fun r => (compileAlgProgram gadget p).prog.trace (algInterpretation R₂) y
              ((compileAlgProgram gadget p).mapWire w r)) ∧
          dec (fun r => (compileAlgProgram gadget p).prog.trace (algInterpretation R₂) y
              ((compileAlgProgram gadget p).mapWire w r)) =
            p.trace (algInterpretation R₁) (fun i => dec (fun r => y (finProdFinEquiv (i, r)))) w
  | 0, .empty, _, y, hy, w => by
    cases w with
    | input i => exact ⟨hy i, rfl⟩
    | gate k => exact k.elim0
  | g + 1, .gate p line, hfan, y, hy, w => by
    have ih := compileAlgProgram_trace Inv dec gadget hgadget p hfan.1 y hy
    let prev := compileAlgProgram gadget p
    let G := gadget line.op
    let feed : Fin (line.op.arity * m) → Wire (N * m) prev.size :=
      fun q => prev.mapWire (line.wires (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
    cases w with
    | input i =>
      have hcast : ∀ r, (prev.prog.append feed G.program).trace (algInterpretation R₂) y
          ((prev.mapWire (.input i) r).castAdd G.size) =
          prev.prog.trace (algInterpretation R₂) y (prev.mapWire (.input i) r) :=
        fun r => Program.trace_append_castAdd prev.prog feed (algInterpretation R₂) y G.program _
      change Inv (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
          ((prev.mapWire (.input i) r).castAdd G.size)) ∧
        dec (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
          ((prev.mapWire (.input i) r).castAdd G.size)) = _
      simpa only [hcast, Program.trace_input] using ih (.input i)
    | gate k =>
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have hlast : (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
            (Program.appendedWire feed (G.outputs r))) =
            G.eval (algInterpretation R₂)
              (fun q => prev.prog.trace (algInterpretation R₂) y (feed q)) := by
          funext r
          exact Program.trace_append_appendedWire prev.prog feed (algInterpretation R₂) y
            G.program (G.outputs r)
        have hspec := hgadget line.op hfan.2
          (fun q => prev.prog.trace (algInterpretation R₂) y (feed q))
          (fun a => by
            have hinv := (ih (line.wires a)).1
            simpa only [feed, Equiv.symm_apply_apply] using hinv)
        have hargs : (fun a => dec (fun r =>
            prev.prog.trace (algInterpretation R₂) y (feed (finProdFinEquiv (a, r))))) =
            fun a => p.trace (algInterpretation R₁)
              (fun i => dec (fun r => y (finProdFinEquiv (i, r)))) (line.wires a) := by
          funext a
          have hdec := (ih (line.wires a)).2
          simpa only [feed, Equiv.symm_apply_apply] using hdec
        rw [hargs] at hspec
        have htraceLast : (p.gate line).trace (algInterpretation R₁)
            (fun i => dec (fun r => y (finProdFinEquiv (i, r)))) (.gate (Fin.last g)) =
            algInterpretation R₁ line.op (fun a => p.trace (algInterpretation R₁)
              (fun i => dec (fun r => y (finProdFinEquiv (i, r)))) (line.wires a)) :=
          Program.eval_gate_last p line (algInterpretation R₁) _
        change Inv (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
            (Fin.lastCases (Program.appendedWire feed (G.outputs r))
              (fun k' => (prev.mapWire (.gate k') r).castAdd G.size) (Fin.last g))) ∧
          dec (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
            (Fin.lastCases (Program.appendedWire feed (G.outputs r))
              (fun k' => (prev.mapWire (.gate k') r).castAdd G.size) (Fin.last g))) = _
        simpa only [Fin.lastCases_last, hlast, htraceLast] using hspec
      · have hcast : ∀ r, (prev.prog.append feed G.program).trace (algInterpretation R₂) y
            ((prev.mapWire (.gate k') r).castAdd G.size) =
            prev.prog.trace (algInterpretation R₂) y (prev.mapWire (.gate k') r) :=
          fun r => Program.trace_append_castAdd prev.prog feed (algInterpretation R₂) y G.program _
        have hprev : (p.gate line).trace (algInterpretation R₁)
            (fun i => dec (fun r => y (finProdFinEquiv (i, r)))) (.gate k'.castSucc) =
            p.trace (algInterpretation R₁)
              (fun i => dec (fun r => y (finProdFinEquiv (i, r)))) (.gate k') :=
          Program.trace_gate_castSucc p line (algInterpretation R₁) _ (.gate k')
        change Inv (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
            (Fin.lastCases (Program.appendedWire feed (G.outputs r))
              (fun k'' => (prev.mapWire (.gate k'') r).castAdd G.size) k'.castSucc)) ∧
          dec (fun r => (prev.prog.append feed G.program).trace (algInterpretation R₂) y
            (Fin.lastCases (Program.appendedWire feed (G.outputs r))
              (fun k'' => (prev.mapWire (.gate k'') r).castAdd G.size) k'.castSucc)) = _
        simpa only [Fin.lastCases_castSucc, hcast, hprev] using ih (.gate k')

private theorem compileAlgProgram_wireDepths_le {R₁ : Type u} {R₂ : Type v} {N m B D : ℕ}
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (hD : ∀ (op : AlgOp R₁), op.arity ≤ B → (gadget op).depth ≤ D) :
    ∀ {g : ℕ} (p : Program (algSignature R₁) N g), p.FanInAtMost B →
      ∀ (w : Wire N g) (r : Fin m),
        (compileAlgProgram gadget p).prog.wireDepths
          ((compileAlgProgram gadget p).mapWire w r) ≤ D * p.wireDepths w
  | 0, .empty, _, w, r => by
    cases w with
    | input i => simp [compileAlgProgram]
    | gate k => exact k.elim0
  | g + 1, .gate p line, hfan, w, r => by
    have ih := compileAlgProgram_wireDepths_le gadget hD p hfan.1
    let prev := compileAlgProgram gadget p
    let G := gadget line.op
    let feed : Fin (line.op.arity * m) → Wire (N * m) prev.size :=
      fun q => prev.mapWire (line.wires (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
    cases w with
    | input i =>
      change (prev.prog.append feed G.program).wireDepths
          ((prev.mapWire (.input i) r).castAdd G.size) ≤ _
      rw [Program.wireDepths_append_castAdd]
      exact ih (.input i) r
    | gate k =>
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · change (prev.prog.append feed G.program).wireDepths
            (Fin.lastCases (Program.appendedWire feed (G.outputs r))
              (fun k' => (prev.mapWire (.gate k') r).castAdd G.size) (Fin.last g)) ≤ _
        rw [Fin.lastCases_last]
        have hpos := Line.depth_pos line p.wireDepths
        have hfeed : ∀ q, prev.prog.wireDepths (feed q) ≤ D * (line.depth p.wireDepths - 1) := by
          intro q
          have h1 := ih (line.wires (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
          have h2 := (Line.depth_le_add_one_iff line p.wireDepths
            (d := line.depth p.wireDepths - 1)).mp (by omega) (finProdFinEquiv.symm q).1
          exact h1.trans (Nat.mul_le_mul_left D h2)
        have happ := Program.wireDepths_append_appendedWire_le prev.prog feed hfeed
          G.program (G.outputs r)
        have hG : G.program.wireDepths (G.outputs r) ≤ D :=
          (G.outputDepths_le_depth r).trans (hD line.op hfan.2)
        have hgateDepth :
            (p.gate line).wireDepths (.gate (Fin.last g)) = line.depth p.wireDepths := by
          rw [Program.wireDepths_gateWire, Program.depths_gate_last]
        rw [hgateDepth]
        have hmul : D + D * (line.depth p.wireDepths - 1) = D * line.depth p.wireDepths := by
          have : line.depth p.wireDepths = (line.depth p.wireDepths - 1) + 1 := by omega
          conv_rhs => rw [this, mul_add, mul_one, add_comm]
        exact happ.trans (by omega)
      · change (prev.prog.append feed G.program).wireDepths
            (Fin.lastCases (Program.appendedWire feed (G.outputs r))
              (fun k'' => (prev.mapWire (.gate k'') r).castAdd G.size) k'.castSucc) ≤ _
        rw [Fin.lastCases_castSucc]
        have hcast : (prev.prog.append feed G.program).wireDepths
            ((prev.mapWire (.gate k') r).castAdd G.size) =
            prev.prog.wireDepths (prev.mapWire (.gate k') r) :=
          Program.wireDepths_append_castAdd prev.prog feed G.program _
        have hgate : (p.gate line).wireDepths (.gate k'.castSucc) = p.wireDepths (.gate k') :=
          Program.wireDepths_gate_castSucc p line (.gate k')
        rw [hcast, hgate]
        exact ih (.gate k') r

private theorem compileAlgProgram_size_le {R₁ : Type u} {R₂ : Type v} {N m B S : ℕ}
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (hS : ∀ (op : AlgOp R₁), op.arity ≤ B → (gadget op).size ≤ S) :
    ∀ {g : ℕ} (p : Program (algSignature R₁) N g), p.FanInAtMost B →
      (compileAlgProgram gadget p).size ≤ g * S
  | 0, .empty, _ => Nat.zero_le _
  | g + 1, .gate p line, hfan => by
    have ih := compileAlgProgram_size_le gadget hS p hfan.1
    have hG := hS line.op hfan.2
    change (compileAlgProgram gadget p).size + (gadget line.op).size ≤ (g + 1) * S
    rw [add_mul, one_mul]
    exact Nat.add_le_add ih hG

private theorem compileAlgProgram_fanInAtMost {R₁ : Type u} {R₂ : Type v} {N m B F : ℕ}
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (hF : ∀ (op : AlgOp R₁), op.arity ≤ B → (gadget op).FanInAtMost F) :
    ∀ {g : ℕ} (p : Program (algSignature R₁) N g), p.FanInAtMost B →
      (compileAlgProgram gadget p).prog.FanInAtMost F
  | 0, .empty, _ => trivial
  | _g + 1, .gate p line, hfan =>
    program_fanInAtMost_append (compileAlgProgram_fanInAtMost gadget hF p hfan.1)
      (hF line.op hfan.2)

private theorem flatMap_ofFn_enc_injective {R₁ : Type u} {R₂ : Type v} {m : ℕ} (hm : 0 < m)
    (enc : R₁ ↪ (Fin m → R₂)) :
    Function.Injective (fun w : List R₁ => w.flatMap (fun a => List.ofFn (enc a))) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length h
      simp at hlen
      omega
  | cons a as ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
      omega
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      have hlen : (List.ofFn (enc a)).length = (List.ofFn (enc b)).length := by simp
      obtain ⟨hab, hrest⟩ := List.append_inj h hlen
      exact congrArg₂ List.cons (enc.injective (List.ofFn_injective hab)) (ih hrest)

private theorem list_ofFn_flatMap_eq_finProd {R₁ : Type u} {R₂ : Type v} {N m : ℕ}
    (enc : R₁ ↪ (Fin m → R₂)) (x : Fin N → R₁) :
    (List.ofFn x).flatMap (fun a => List.ofFn (enc a)) =
      List.ofFn (fun q : Fin (N * m) =>
        enc (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2) := by
  have hlen : ((List.ofFn x).flatMap (fun a => List.ofFn (enc a))).length = N * m := by
    simp [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  refine List.ext_get (by rw [hlen, List.length_ofFn]) fun idx h₁ h₂ => ?_
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn]
  have hq : idx < N * m := by simpa [List.length_ofFn] using h₂
  have hm0 : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst this; simp at hq
  let i : Fin N := ⟨idx / m, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let r : Fin m := ⟨idx % m, Nat.mod_lt idx hm0⟩
  have hpair : finProdFinEquiv.symm ⟨idx, hq⟩ = (i, r) := by
    apply finProdFinEquiv.injective
    simp only [Equiv.apply_symm_apply]
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, i, r]
    have hdm := Nat.div_add_mod idx m
    linarith
  rw [hpair]
  have hchunk : ∀ (M : ℕ) (g : Fin M → R₁) (a : ℕ) (ha : a < M) (b : ℕ) (hb : b < m)
      (hab : a * m + b < ((List.ofFn g).flatMap (fun u => List.ofFn (enc u))).length),
      ((List.ofFn g).flatMap (fun u => List.ofFn (enc u)))[a * m + b]'hab =
        enc (g ⟨a, ha⟩) ⟨b, hb⟩ := by
    intro M
    induction M with
    | zero => intro _ a ha; omega
    | succ M ih =>
      intro g a ha b hb hab
      have hsplit : (List.ofFn g).flatMap (fun u => List.ofFn (enc u)) =
          List.ofFn (enc (g 0)) ++
            (List.ofFn (fun j : Fin M => g j.succ)).flatMap (fun u => List.ofFn (enc u)) := by
        rw [List.ofFn_succ, List.flatMap_cons]
      rw [List.getElem_of_eq hsplit hab]
      cases a with
      | zero =>
        simp only [zero_mul, zero_add]
        rw [List.getElem_append_left (by simp [hb]), List.getElem_ofFn]
        rfl
      | succ a' =>
        have hge : (List.ofFn (enc (g 0))).length ≤ (a' + 1) * m + b := by
          simp only [List.length_ofFn, add_mul, one_mul]; omega
        rw [List.getElem_append_right hge]
        have hsub : (a' + 1) * m + b - (List.ofFn (enc (g 0))).length = a' * m + b := by
          simp only [List.length_ofFn, add_mul, one_mul]; omega
        have hab' : a' * m + b <
            ((List.ofFn (fun j : Fin M => g j.succ)).flatMap
              (fun u => List.ofFn (enc u))).length := by
          have hlenM : ((List.ofFn (fun j : Fin M => g j.succ)).flatMap
              (fun u => List.ofFn (enc u))).length = M * m := by
            simp [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
          rw [hlenM]
          have : a' + 1 ≤ M := by omega
          nlinarith
        have hrec := ih (fun j => g j.succ) a' (by omega) b hb hab'
        have hsucc : (⟨a', by omega⟩ : Fin M).succ = ⟨a' + 1, ha⟩ := rfl
        rw [hsucc] at hrec
        simpa only [hsub] using hrec
  have hidx : i.1 * m + r.1 = idx := by
    dsimp only [i, r]
    rw [mul_comm]
    exact Nat.div_add_mod idx m
  have hget := hchunk N x i.1 i.2 r.1 r.2 (by rwa [hidx])
  simpa only [hidx] using hget

private theorem exists_block_decomp {R : Type u} {ℓ : ℕ} (w : List R)
    (hdvd : ℓ ∣ w.length) :
    ∃ ys : List (Fin ℓ → R), w = ys.flatMap List.ofFn := by
  obtain ⟨q, hq⟩ := hdvd
  induction q generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hq)
    exact ⟨[], by simp [hw]⟩
  | succ q ih =>
    have hle : ℓ ≤ w.length := by rw [hq, Nat.mul_succ]; omega
    let hd : Fin ℓ → R := fun i => w.get (i.castLE hle)
    have htake : w.take ℓ = List.ofFn hd := by
      refine List.ext_get (by simp [hle]) fun j h₁ h₂ => ?_
      simp [hd]
    have hdropLen : (w.drop ℓ).length = ℓ * q := by
      rw [List.length_drop, hq, Nat.mul_succ]; omega
    obtain ⟨ys, hys⟩ := ih (w.drop ℓ) hdropLen
    refine ⟨hd :: ys, ?_⟩
    rw [List.flatMap_cons, ← htake, ← hys, List.take_append_drop]

private theorem mapBlocks_flatMap_eq {R₁ : Type u} {R₂ : Type v} {k ℓ : ℕ}
    (f : List R₁ → List R₂) (hℓ : ∀ x : Fin k → R₁, (f (List.ofFn x)).length = ℓ)
    (hflat : ∀ xs : List (Fin k → R₁),
      f (xs.flatMap List.ofFn) = xs.flatMap (fun x => f (List.ofFn x)))
    (xs : List (Fin k → R₁)) :
    f (xs.flatMap List.ofFn) = (mapBlocks f hℓ xs).flatMap List.ofFn := by
  rw [hflat xs]
  unfold mapBlocks
  rw [List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  refine List.ext_get (by simp [hℓ x]) fun j h₁ h₂ => ?_
  simp

private theorem exists_mono_poly_bound {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ s' : ℕ → ℕ, PolynomiallyBounded s' ∧ Monotone s' ∧ ∀ n, s n ≤ s' n := by
  rw [PolynomiallyBounded] at hs
  obtain ⟨d, hd⟩ := hs
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd
  obtain ⟨N₀, hN₀⟩ := hd
  let M : ℕ := (Finset.range N₀).sup s
  refine ⟨fun n => n ^ d + M, by fun_prop, ?_, fun n => ?_⟩
  · intro a b hab
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hab d) M
  · by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (Nat.le_add_right _ _)
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup (f := s) hmem).trans (Nat.le_add_left _ _)

private theorem circuit_fanInAtMost_of_program {σ : Signature} {n m F : ℕ}
    {C : Circuit σ n m} (h : C.program.FanInAtMost F) : C.FanInAtMost F :=
  h

private theorem exists_circuit_fanIn_bound {R : Type u} {n m : ℕ} (C : AlgebraicCircuit R n m) :
    ∃ B : ℕ, C.FanInAtMost B := by
  refine ⟨(Finset.univ : Finset (Fin C.size)).sup (fun k => (C.program.lines k).op.arity), ?_⟩
  change C.program.FanInAtMost _
  rw [Program.fanInAtMost_iff]
  intro k
  exact Finset.le_sup (f := fun j : Fin C.size => (C.program.lines j).op.arity) (Finset.mem_univ k)

private theorem simSub_of_gate_compiler_core {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [LT R₂] [Nontrivial R₂]
    (bounded : Bool) {m : ℕ} (hm : 0 < m) (enc : R₁ ↪ (Fin m → R₂))
    (Inv : (Fin m → R₂) → Prop) (dec : (Fin m → R₂) → R₁)
    (hInvEnc : ∀ a, Inv (enc a)) (hDecEnc : ∀ a, dec (enc a) = a)
    (C_out : AlgebraicCircuit R₂ m 1)
    (hOutBool : ∀ v, C_out.eval (algInterpretation R₂) v 0 = 0 ∨
      C_out.eval (algInterpretation R₂) v 0 = 1)
    (hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation R₂) v 0 = 0)
    (hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation R₂) v 0 = 1)
    (hOutFan : bounded = true → C_out.FanInAtMost 2)
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (D_gate c_s d_s c_f d_f : ℕ)
    (hDepth : ∀ op : AlgOp R₁, (bounded = true → op.arity ≤ 2) → (gadget op).depth ≤ D_gate)
    (hSize : ∀ op : AlgOp R₁, (bounded = true → op.arity ≤ 2) →
      (gadget op).size ≤ c_s * (op.arity + 1) ^ d_s)
    (hFan : ∀ op : AlgOp R₁, (bounded = true → op.arity ≤ 2) →
      (gadget op).FanInAtMost (if bounded then 2 else c_f * (op.arity + 1) ^ d_f))
    (hTrace : ∀ (op : AlgOp R₁), (bounded = true → op.arity ≤ 2) →
      ∀ (u : Fin (op.arity * m) → R₂),
        (∀ a : Fin op.arity, Inv (fun r => u (finProdFinEquiv (a, r)))) →
        Inv ((gadget op).eval (algInterpretation R₂) u) ∧
        dec ((gadget op).eval (algInterpretation R₂) u) =
          algInterpretation R₁ op (fun a => dec (fun r => u (finProdFinEquiv (a, r)))))
    (i : ℕ) :
    SimSub (if bounded then NCRing R₁ i else ACRing R₁ i)
      (if bounded then NCRing R₂ i else ACRing R₂ i) := by
  let f : List R₁ → List R₂ := fun w => w.flatMap (fun a => List.ofFn (enc a))
  refine ⟨f, flatMap_ofFn_enc_injective hm enc, fun k hk A hA => ?_⟩
  have hfam0 : ∃ (cd : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : AlgebraicCircuit R₁ n 1,
        IsSimpleDAG C ∧ (bounded = true → C.FanInAtMost 2) ∧
        DecidesSlice C ((flattenBlockLang A).slice n) ∧
        C.depth ≤ cd * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n := by
    cases bounded
    · simp only [MemBlockClass, Bool.false_eq_true, ↓reduceIte, ACRing_eq_AC, mem_AC_iff] at hA
      obtain ⟨cd, s, hs, hC⟩ := hA
      exact ⟨cd, s, hs, fun n => by
        obtain ⟨C, hs', hd, hdep, hsz⟩ := hC n
        exact ⟨C, hs', fun h => Bool.noConfusion h, hd, hdep, hsz⟩⟩
    · simp only [MemBlockClass, ↓reduceIte, NCRing_eq_NC, mem_NC_iff] at hA
      obtain ⟨cd, s, hs, hC⟩ := hA
      exact ⟨cd, s, hs, fun n => by
        obtain ⟨C, hs', hfan, hd, hdep, hsz⟩ := hC n
        exact ⟨C, hs', fun _ => hfan, hd, hdep, hsz⟩⟩
  obtain ⟨cd, s₀, hs₀, hfam⟩ := hfam0
  obtain ⟨s, hsPoly, hsMono, hsGe⟩ := exists_mono_poly_bound hs₀
  obtain ⟨B_out, hBout⟩ := exists_circuit_fanIn_bound C_out
  let ℓ : ℕ := k * m
  have hℓpos : 0 < ℓ := Nat.mul_pos hk hm
  have hℓlen : ∀ x : Fin k → R₁, (f (List.ofFn x)).length = ℓ := fun x => by
    simp [f, ℓ, List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  have hflat : ∀ xs : List (Fin k → R₁),
      f (xs.flatMap List.ofFn) = xs.flatMap (fun x => f (List.ofFn x)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs' ih =>
      simp [f, List.flatMap_append, ih]
  let s_raw : ℕ → ℕ := fun N =>
    s N * (c_s * (N + s N + 3) ^ d_s) + C_out.size
  let B_raw : ℕ → ℕ := fun N =>
    c_f * (N + s N + 3) ^ d_f + B_out + 2
  let s_out : ℕ → ℕ := fun N =>
    s_raw N * (B_raw N * (2 * s_raw N + 1) + 1) + 1
  have hs_out : PolynomiallyBounded s_out := by
    have hsr : PolynomiallyBounded s_raw := by dsimp only [s_raw]; fun_prop
    have hBr : PolynomiallyBounded B_raw := by dsimp only [B_raw]; fun_prop
    dsimp only [s_out]
    fun_prop
  let cd_out : ℕ := 2 * (D_gate * cd + C_out.depth + 1)
  have hCircN : ∀ N : ℕ, ∃ C : AlgebraicCircuit R₂ N 1,
      IsSimpleDAG C ∧
      (bounded = true → C.FanInAtMost 2) ∧
      C.depth ≤ cd_out * (Nat.log 2 N + 1) ^ i ∧
      C.size ≤ s_out N ∧
      (∀ y : Fin N → R₂,
        C.eval (algInterpretation R₂) y 0 = 0 ∨ C.eval (algInterpretation R₂) y 0 = 1) ∧
      (¬ ℓ ∣ N → ∀ y : Fin N → R₂, C.eval (algInterpretation R₂) y 0 = 0) ∧
      (∀ (q : ℕ) (hq : N = (q * k) * m) (x : Fin (q * k) → R₁),
        C.eval (algInterpretation R₂)
          (fun p => enc (x (finProdFinEquiv.symm (p.cast hq)).1)
            (finProdFinEquiv.symm (p.cast hq)).2) 0 =
          if (flattenBlockLang A).slice (q * k) x then 1 else 0) := by
    intro N
    by_cases hdvd : ℓ ∣ N
    · let q := N / ℓ
      have hqN : N = (q * k) * m := by
        have h1 : q * ℓ = N := Nat.div_mul_cancel hdvd
        dsimp only [ℓ] at h1
        linarith
      let M := q * k
      have hMN : M ≤ N := by
        have h1 : M * 1 ≤ M * m := Nat.mul_le_mul_left M hm
        have h2 : M * m = N := hqN.symm
        linarith
      obtain ⟨C₁, hsimp₁, hfan₁B, hdec₁, hdep₁, hsz₁⟩ := hfam M
      have hsz₁M : C₁.size ≤ s N := (hsz₁.trans (hsGe M)).trans (hsMono hMN)
      have hB1 : C₁.FanInAtMost (if bounded then 2 else M + C₁.size) := by
        cases bounded
        · exact fanInAtMost_of_isSimpleDAG hsimp₁
        · exact hfan₁B rfl
      let cp := compileAlgProgram gadget C₁.program
      let rawCore : AlgebraicCircuit R₂ (M * m) m :=
        { size := cp.size, program := cp.prog, outputs := cp.mapWire (C₁.outputs 0) }
      let rawM : AlgebraicCircuit R₂ (M * m) 1 := C_out.comp rawCore
      let rawN : AlgebraicCircuit R₂ N 1 :=
        rawM.comp (Circuit.wiring (algSignature R₂) (Fin.cast hqN.symm))
      have hrawDepth : rawN.depth ≤ (D_gate * cd + C_out.depth + 1) * (Nat.log 2 N + 1) ^ i := by
        have h1 : rawN.depth ≤ rawM.depth := by
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [Circuit.depth_wiring, add_zero]
        have hcoreD : rawCore.depth ≤ D_gate * C₁.depth := by
          rw [Circuit.depth_le_iff]
          intro r
          have hDg : ∀ op : AlgOp R₁,
              op.arity ≤ (if bounded then 2 else M + C₁.size) → (gadget op).depth ≤ D_gate := by
            intro op hop
            refine hDepth op fun hb => ?_
            simpa [hb] using hop
          exact (compileAlgProgram_wireDepths_le gadget hDg C₁.program hB1
            (C₁.outputs 0) r).trans (Nat.mul_le_mul_left D_gate (C₁.outputDepths_le_depth 0))
        have hlog : (Nat.log 2 M + 1) ^ i ≤ (Nat.log 2 N + 1) ^ i :=
          Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hMN) 1) i
        have hpow1 : 1 ≤ (Nat.log 2 N + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
        have hC_out_le : C_out.depth ≤ (C_out.depth + 1) * (Nat.log 2 N + 1) ^ i := by
          calc C_out.depth ≤ (C_out.depth + 1) * 1 := by omega
            _ ≤ (C_out.depth + 1) * (Nat.log 2 N + 1) ^ i := Nat.mul_le_mul_left _ hpow1
        calc rawN.depth ≤ rawM.depth := h1
          _ ≤ C_out.depth + rawCore.depth := Circuit.depth_comp_le _ _
          _ ≤ C_out.depth + D_gate * C₁.depth := Nat.add_le_add_left hcoreD _
          _ ≤ C_out.depth + D_gate * (cd * (Nat.log 2 M + 1) ^ i) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left D_gate hdep₁) _
          _ ≤ C_out.depth + D_gate * (cd * (Nat.log 2 N + 1) ^ i) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left D_gate (Nat.mul_le_mul_left cd hlog)) _
          _ ≤ (C_out.depth + 1) * (Nat.log 2 N + 1) ^ i +
              D_gate * cd * (Nat.log 2 N + 1) ^ i := by
              have : D_gate * (cd * (Nat.log 2 N + 1) ^ i) =
                D_gate * cd * (Nat.log 2 N + 1) ^ i := by ring
              omega
          _ = (D_gate * cd + C_out.depth + 1) * (Nat.log 2 N + 1) ^ i := by ring
      have harBound : ∀ op : AlgOp R₁,
          op.arity ≤ (if bounded then 2 else M + C₁.size) → op.arity + 1 ≤ N + s N + 3 := by
        intro op hop
        cases bounded
        · simp only [Bool.false_eq_true, ↓reduceIte] at hop
          omega
        · simp only [↓reduceIte] at hop
          omega
      have hrawSize : rawN.size ≤ s_raw N := by
        have hSg : ∀ op : AlgOp R₁,
            op.arity ≤ (if bounded then 2 else M + C₁.size) →
            (gadget op).size ≤ c_s * (N + s N + 3) ^ d_s := fun op hop =>
          (hSize op fun hb => by simpa [hb] using hop).trans
            (Nat.mul_le_mul_left c_s (Nat.pow_le_pow_left (harBound op hop) d_s))
        have hcpSize : cp.size ≤ C₁.size * (c_s * (N + s N + 3) ^ d_s) :=
          compileAlgProgram_size_le gadget hSg C₁.program hB1
        have hmul : C₁.size * (c_s * (N + s N + 3) ^ d_s) ≤
            s N * (c_s * (N + s N + 3) ^ d_s) :=
          Nat.mul_le_mul_right _ hsz₁M
        simp only [rawN, rawM, rawCore, Circuit.size_comp, Circuit.size_wiring, zero_add]
        dsimp only [s_raw]
        omega
      have hrawFan : rawN.FanInAtMost (B_raw N) := by
        have hFg : ∀ op : AlgOp R₁,
            op.arity ≤ (if bounded then 2 else M + C₁.size) →
            (gadget op).FanInAtMost (B_raw N) := by
          intro op hop
          have h1 := hFan op fun hb => by simpa [hb] using hop
          refine Circuit.FanInAtMost.mono h1 ?_
          cases bounded
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hpow := Nat.mul_le_mul_left c_f (Nat.pow_le_pow_left (harBound op hop) d_f)
            dsimp only [B_raw]; omega
          · simp only [↓reduceIte]
            dsimp only [B_raw]; omega
        have hcoreFan : rawCore.FanInAtMost (B_raw N) :=
          circuit_fanInAtMost_of_program (compileAlgProgram_fanInAtMost gadget hFg C₁.program hB1)
        have houtFan : C_out.FanInAtMost (B_raw N) :=
          Circuit.FanInAtMost.mono hBout (by dsimp only [B_raw]; omega)
        exact Circuit.FanInAtMost.comp (Circuit.FanInAtMost.comp houtFan hcoreFan)
          (Circuit.fanInAtMost_wiring _ _)
      have hrawFan2 : bounded = true → rawN.FanInAtMost 2 := by
        intro hb
        have hFg2 : ∀ op : AlgOp R₁,
            op.arity ≤ (if bounded then 2 else M + C₁.size) →
            (gadget op).FanInAtMost 2 := fun op hop => by
          simpa [hb] using hFan op (fun _ => by simpa [hb] using hop)
        have hcoreFan2 : rawCore.FanInAtMost 2 :=
          circuit_fanInAtMost_of_program (compileAlgProgram_fanInAtMost gadget hFg2 C₁.program hB1)
        exact Circuit.FanInAtMost.comp (Circuit.FanInAtMost.comp (hOutFan hb) hcoreFan2)
          (Circuit.fanInAtMost_wiring _ _)
      obtain ⟨C', hsimp', _, _, heval', hdep', hsz', hfanPres'⟩ :=
        exists_simple_balanced_circuit rawN hrawFan
      refine ⟨C', hsimp', fun hb => hfanPres' 2 (by omega) (hrawFan2 hb), ?_, ?_, ?_,
        fun hndvd => absurd hdvd hndvd, fun q' hq' x => ?_⟩
      · calc C'.depth ≤ 2 * rawN.depth := hdep'
          _ ≤ 2 * ((D_gate * cd + C_out.depth + 1) * (Nat.log 2 N + 1) ^ i) :=
              Nat.mul_le_mul_left 2 hrawDepth
          _ = cd_out * (Nat.log 2 N + 1) ^ i := by dsimp only [cd_out]; ring
      · have hpdepth : rawN.program.depth ≤ rawN.size := program_depth_le_size_local rawN.program
        have h1 : 2 * rawN.program.depth + 1 ≤ 2 * s_raw N + 1 := by omega
        have h2 : B_raw N * (2 * rawN.program.depth + 1) + 1 ≤
            B_raw N * (2 * s_raw N + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (B_raw N) h1) 1
        have h3 := hsz'.trans (Nat.mul_le_mul hrawSize h2)
        dsimp only [s_out]; omega
      · intro y
        rw [congrFun (congrFun heval' y) 0]
        simp only [rawN, rawM, Circuit.eval_comp, Circuit.eval_wiring]
        exact hOutBool _
      · have hqEq : q' = q := by
          have : q' * ℓ = q * ℓ := by dsimp only [ℓ]; linarith
          exact Nat.eq_of_mul_eq_mul_right hℓpos this
        subst hqEq
        rw [congrFun (congrFun heval' _) 0]
        simp only [rawN, rawM, Circuit.eval_comp, Circuit.eval_wiring]
        let yM : Fin (M * m) → R₂ :=
          fun p => enc (x (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
        have hyEq : (fun p : Fin (M * m) =>
            enc (x (finProdFinEquiv.symm ((Fin.cast hqN.symm p).cast hq')).1)
              (finProdFinEquiv.symm ((Fin.cast hqN.symm p).cast hq')).2) = yM := by
          funext p
          have hc : (Fin.cast hqN.symm p).cast hq' = p := by ext; rfl
          rw [hc]
        change C_out.eval (algInterpretation R₂) (rawCore.eval (algInterpretation R₂)
          (fun p => enc (x (finProdFinEquiv.symm ((Fin.cast hqN.symm p).cast hq')).1)
            (finProdFinEquiv.symm ((Fin.cast hqN.symm p).cast hq')).2)) 0 = _
        rw [hyEq]
        have hTr := compileAlgProgram_trace Inv dec gadget
          (fun op hop => hTrace op fun hb => by simpa [hb] using hop)
          C₁.program hB1 yM
          (fun j => by
            have : (fun r => yM (finProdFinEquiv (j, r))) = enc (x j) := by
              funext r; dsimp only [yM]; rw [Equiv.symm_apply_apply]
            rw [this]; exact hInvEnc (x j))
          (C₁.outputs 0)
        have hdecX : (fun j : Fin M => dec (fun r => yM (finProdFinEquiv (j, r)))) = x := by
          funext j
          have : (fun r => yM (finProdFinEquiv (j, r))) = enc (x j) := by
            funext r; dsimp only [yM]; rw [Equiv.symm_apply_apply]
          rw [this, hDecEnc]
        rw [hdecX] at hTr
        have hcoreVal : rawCore.eval (algInterpretation R₂) yM =
            fun r => cp.prog.trace (algInterpretation R₂) yM (cp.mapWire (C₁.outputs 0) r) := rfl
        rw [hcoreVal]
        have hdec1 := decidesSlice_iff.mp hdec₁ x
        cases hsl : (flattenBlockLang A).slice M x
        · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hdec1 ⊢
          exact hOut0 _ hTr.1 (hTr.2.trans hdec1)
        · simp only [hsl, ↓reduceIte] at hdec1 ⊢
          exact hOut1 _ hTr.1 (hTr.2.trans hdec1)
    · refine ⟨constCirc N 0, ?_, fun _ => fanIn_constCirc N 0 2, ?_, ?_,
        fun y => Or.inl (eval_constCirc 0 y 0),
        fun _ y => eval_constCirc 0 y 0,
        fun q hq _ => absurd ⟨q, by dsimp only [ℓ]; linarith⟩ hdvd⟩
      · have h0 : (constCirc N (0 : R₂)).FanInAtMost 0 := fanIn_constCirc N 0 0
        rw [isSimpleDAG_iff]
        intro g a
        have har : (algSignature R₂).Arity ((constCirc N (0 : R₂)).program.lines g).op = 0 :=
          Nat.le_zero.mp (Program.fanInAtMost_iff.mp h0 g)
        exact absurd a.2 (by omega)
      · rw [depth_constCirc]
        have hpow : 1 ≤ (Nat.log 2 N + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
        have hcd : 1 ≤ cd_out := by dsimp only [cd_out]; omega
        calc 1 = 1 * 1 := by ring
          _ ≤ cd_out * (Nat.log 2 N + 1) ^ i := Nat.mul_le_mul hcd hpow
      · rw [size_constCirc]; dsimp only [s_out]; omega
  choose D hDsimp hDfan hDdep hDsz hDbool hDndvd hDenc using hCircN
  let L₂ : Language R₂ :=
    { w : List R₂ | (D w.length).eval (algInterpretation R₂) (fun p => w.get p) 0 = 1 }
  let B : BlockLang R₂ ℓ := { ys : List (Fin ℓ → R₂) | ys.flatMap List.ofFn ∈ L₂ }
  have hBflat : flattenBlockLang B = L₂ := by
    ext w
    constructor
    · rintro ⟨ys, hys, rfl⟩
      exact hys
    · intro hw
      have hdvd : ℓ ∣ w.length := by
        by_contra hndvd
        have h0 := hDndvd w.length hndvd (fun p => w.get p)
        exact zero_ne_one (h0.symm.trans hw)
      obtain ⟨ys, hys⟩ := exists_block_decomp w hdvd
      exact ⟨ys, by simpa [B, hys] using hw, hys⟩
  have hDecL₂ : ∀ N, DecidesSlice (D N) (L₂.slice N) := by
    intro N
    rw [decidesSlice_iff]
    intro y
    have hmem : L₂.slice N y = true ↔ (D N).eval (algInterpretation R₂) y 0 = 1 := by
      rw [Language.slice_eq_true_iff]
      change (D (List.ofFn y).length).eval (algInterpretation R₂)
          (fun p => (List.ofFn y).get p) 0 = 1 ↔ _
      have hget : ∀ (M : ℕ) (h : M = N) (v : Fin M → R₂),
          (∀ p : Fin M, v p = y (p.cast h)) →
          (D M).eval (algInterpretation R₂) v 0 = (D N).eval (algInterpretation R₂) y 0 := by
        rintro M rfl v hv
        congr 1; funext p; exact hv p
      rw [hget (List.ofFn y).length List.length_ofFn (fun p => (List.ofFn y).get p)
        (fun p => by simp; rfl)]
    rcases hDbool N y with h0 | h1
    · have hf : L₂.slice N y = false := by
        cases h : L₂.slice N y with
        | false => rfl
        | true => exact absurd (h0.symm.trans (hmem.mp h)) zero_ne_one
      simp [hf, h0]
    · have ht : L₂.slice N y = true := hmem.mpr h1
      simp [ht, h1]
  have hMemB : MemBlockClass (if bounded then NCRing R₂ i else ACRing R₂ i) ℓ B := by
    rw [MemBlockClass, hBflat]
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte, ACRing_eq_AC, mem_AC_iff]
      exact ⟨cd_out, s_out, hs_out, fun N => ⟨D N, hDsimp N, hDecL₂ N, hDdep N, hDsz N⟩⟩
    · simp only [↓reduceIte, NCRing_eq_NC, mem_NC_iff]
      exact ⟨cd_out, s_out, hs_out,
        fun N => ⟨D N, hDsimp N, hDfan N rfl, hDecL₂ N, hDdep N, hDsz N⟩⟩
  refine ⟨ℓ, hℓpos, B, hℓlen, hMemB, mapBlocks_flatMap_eq f hℓlen hflat, fun xs => ?_⟩
  change xs ∈ A ↔ (mapBlocks f hℓlen xs).flatMap List.ofFn ∈ L₂
  rw [← mapBlocks_flatMap_eq f hℓlen hflat xs]
  let w₁ : List R₁ := xs.flatMap List.ofFn
  have hw₁Len : w₁.length = xs.length * k := by
    simp [w₁, List.length_flatMap]
  let x : Fin (xs.length * k) → R₁ := fun j => w₁.get (j.cast hw₁Len.symm)
  have hw₁Eq : w₁ = List.ofFn x := by
    refine List.ext_get (by simp [hw₁Len]) fun j h₁ h₂ => ?_
    simp [x]
  have hfw : f w₁ = List.ofFn (fun q : Fin ((xs.length * k) * m) =>
      enc (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2) := by
    rw [hw₁Eq]
    exact list_ofFn_flatMap_eq_finProd enc x
  have hfwLen : (f w₁).length = (xs.length * k) * m := by
    rw [hfw, List.length_ofFn]
  have hEval : (D (f w₁).length).eval (algInterpretation R₂) (fun p => (f w₁).get p) 0 =
      if (flattenBlockLang A).slice (xs.length * k) x then 1 else 0 := by
    have harg : (fun p : Fin (f w₁).length => (f w₁).get p) =
        fun p => enc (x (finProdFinEquiv.symm (p.cast hfwLen)).1)
          (finProdFinEquiv.symm (p.cast hfwLen)).2 := by
      funext p
      have hp : p.1 < (f w₁).length := p.2
      rw [List.get_eq_getElem]
      have h1 : (f w₁)[p.1]'hp = (List.ofFn (fun q : Fin ((xs.length * k) * m) =>
          enc (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2))[p.1]'(by
            rwa [List.length_ofFn, ← hfwLen]) := by
        simp [hfw]
      rw [h1, List.getElem_ofFn]
      rfl
    rw [harg]
    exact hDenc (f w₁).length xs.length hfwLen x
  have hL₂iff : f w₁ ∈ L₂ ↔ (flattenBlockLang A).slice (xs.length * k) x = true := by
    change (D (f w₁).length).eval (algInterpretation R₂) (fun p => (f w₁).get p) 0 = 1 ↔ _
    rw [hEval]
    cases (flattenBlockLang A).slice (xs.length * k) x
    · simp [zero_ne_one]
    · simp
  rw [hL₂iff, Language.slice_eq_true_iff, ← hw₁Eq]
  constructor
  · intro hxs
    exact ⟨xs, hxs, rfl⟩
  · rintro ⟨xs', hxs', heq⟩
    have := list_flatMap_ofFn_injective hk heq
    rwa [this]

/-- **Master `AC^i` Simulation Theorem**: given an injective wire encoding `enc : R₁ ↪ (Fin m → R₂)`
(`m > 0`) with invariant `Inv`, decoder `dec`, constant-depth polynomial-size gate gadgets over `R₂`
for every `AlgOp R₁`, and a `{0, 1}`-valued output decoder `C_out`, we obtain
`AC^i_{R₁} ⊆_sim AC^i_{R₂}` for every `i : ℕ`. -/
theorem simSub_AC_of_gate_compiler {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [LT R₂] [Nontrivial R₂]
    {m : ℕ} (hm : 0 < m) (enc : R₁ ↪ (Fin m → R₂))
    (Inv : (Fin m → R₂) → Prop) (dec : (Fin m → R₂) → R₁)
    (hInvEnc : ∀ a, Inv (enc a)) (hDecEnc : ∀ a, dec (enc a) = a)
    (C_out : AlgebraicCircuit R₂ m 1)
    (hOutBool : ∀ v, C_out.eval (algInterpretation R₂) v 0 = 0 ∨
      C_out.eval (algInterpretation R₂) v 0 = 1)
    (hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation R₂) v 0 = 0)
    (hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation R₂) v 0 = 1)
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (D_gate c_s d_s c_f d_f : ℕ)
    (hDepth : ∀ op : AlgOp R₁, (gadget op).depth ≤ D_gate)
    (hSize : ∀ op : AlgOp R₁, (gadget op).size ≤ c_s * (op.arity + 1) ^ d_s)
    (hFan : ∀ op : AlgOp R₁, (gadget op).FanInAtMost (c_f * (op.arity + 1) ^ d_f))
    (hTrace : ∀ (op : AlgOp R₁) (u : Fin (op.arity * m) → R₂),
      (∀ a : Fin op.arity, Inv (fun r => u (finProdFinEquiv (a, r)))) →
      Inv ((gadget op).eval (algInterpretation R₂) u) ∧
      dec ((gadget op).eval (algInterpretation R₂) u) =
        algInterpretation R₁ op (fun a => dec (fun r => u (finProdFinEquiv (a, r)))))
    (i : ℕ) :
    SimSub (ACRing R₁ i) (ACRing R₂ i) :=
  simSub_of_gate_compiler_core false hm enc Inv dec hInvEnc hDecEnc C_out hOutBool hOut0 hOut1
    (fun h => nomatch h) gadget D_gate c_s d_s c_f d_f (fun op _ => hDepth op)
    (fun op _ => hSize op) (fun op _ => hFan op) (fun op _ => hTrace op) i

/-- **Master `NC^i` Simulation Theorem**: given an injective wire encoding `enc : R₁ ↪ (Fin m → R₂)`
(`m > 0`) with invariant `Inv`, decoder `dec`, constant-depth constant-size fan-in-2 gate gadgets
over `R₂` for every `op : AlgOp R₁` with `op.arity ≤ 2`, and a fan-in-2 `{0, 1}`-valued output
decoder `C_out`, we obtain `NC^i_{R₁} ⊆_sim NC^i_{R₂}` for every `i : ℕ`. -/
theorem simSub_NC_of_gate_compiler {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [LT R₂] [Nontrivial R₂]
    {m : ℕ} (hm : 0 < m) (enc : R₁ ↪ (Fin m → R₂))
    (Inv : (Fin m → R₂) → Prop) (dec : (Fin m → R₂) → R₁)
    (hInvEnc : ∀ a, Inv (enc a)) (hDecEnc : ∀ a, dec (enc a) = a)
    (C_out : AlgebraicCircuit R₂ m 1)
    (hOutBool : ∀ v, C_out.eval (algInterpretation R₂) v 0 = 0 ∨
      C_out.eval (algInterpretation R₂) v 0 = 1)
    (hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation R₂) v 0 = 0)
    (hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation R₂) v 0 = 1)
    (hOutFan : C_out.FanInAtMost 2)
    (gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * m) m)
    (D_gate S_gate : ℕ)
    (hDepth : ∀ op : AlgOp R₁, op.arity ≤ 2 → (gadget op).depth ≤ D_gate)
    (hSize : ∀ op : AlgOp R₁, op.arity ≤ 2 → (gadget op).size ≤ S_gate)
    (hFan : ∀ op : AlgOp R₁, op.arity ≤ 2 → (gadget op).FanInAtMost 2)
    (hTrace : ∀ (op : AlgOp R₁), op.arity ≤ 2 →
      ∀ (u : Fin (op.arity * m) → R₂),
        (∀ a : Fin op.arity, Inv (fun r => u (finProdFinEquiv (a, r)))) →
        Inv ((gadget op).eval (algInterpretation R₂) u) ∧
        dec ((gadget op).eval (algInterpretation R₂) u) =
          algInterpretation R₁ op (fun a => dec (fun r => u (finProdFinEquiv (a, r)))))
    (i : ℕ) :
    SimSub (NCRing R₁ i) (NCRing R₂ i) :=
  simSub_of_gate_compiler_core true hm enc Inv dec hInvEnc hDecEnc C_out hOutBool hOut0 hOut1
    (fun _ => hOutFan) gadget D_gate S_gate 0 2 0 (fun op h => hDepth op (h rfl))
    (fun op h => by simpa using hSize op (h rfl)) (fun op h => hFan op (h rfl))
    (fun op h => hTrace op (h rfl)) i

/-! ## Simulation Inclusions via Order-Preserving Ring Embeddings -/

private def mapAlgOp {R₁ : Type u} {R₂ : Type v} (φ : R₁ → R₂) : AlgOp R₁ → AlgOp R₂
  | .const c => .const (φ c)
  | .add k => .add k
  | .mul k => .mul k
  | .lt => .lt

private theorem arity_mapAlgOp {R₁ : Type u} {R₂ : Type v} (φ : R₁ → R₂) (op : AlgOp R₁) :
    (mapAlgOp φ op).arity = op.arity := by
  cases op <;> rfl

private theorem simSub_of_orderPreserving_ringHom_core {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [Preorder R₂] [Nontrivial R₂]
    (h01 : (0 : R₂) < 1) (φ : R₁ →+* R₂) (hinj : Function.Injective φ)
    (hlt : ∀ a b : R₁, a < b ↔ φ a < φ b) (bounded : Bool) (i : ℕ) :
    SimSub (if bounded then NCRing R₁ i else ACRing R₁ i)
      (if bounded then NCRing R₂ i else ACRing R₂ i) := by
  let enc : R₁ ↪ (Fin 1 → R₂) :=
    ⟨fun a _ => φ a, fun _ _ h => hinj (congrFun h 0)⟩
  let Inv : (Fin 1 → R₂) → Prop := fun v => ∃ a : R₁, v 0 = φ a
  let dec : (Fin 1 → R₂) → R₁ := fun v => Function.invFun φ (v 0)
  have hDecPhi : ∀ a : R₁, dec (fun _ => φ a) = a := fun a => Function.leftInverse_invFun hinj a
  let C_out : AlgebraicCircuit R₂ 1 1 := signCirc (inputCirc R₂ 1 0)
  have hOutBool : ∀ v, C_out.eval (algInterpretation R₂) v 0 = 0 ∨
      C_out.eval (algInterpretation R₂) v 0 = 1 := fun v => by
    rw [eval_signCirc, eval_inputCirc, signFromOrder_eq_orderSign]
    exact orderSign_eq_zero_or_one _
  have hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation R₂) v 0 = 0 := by
    rintro v ⟨a, ha⟩ hdec
    have ha0 : a = 0 := by
      have : dec v = a := by
        dsimp only [dec]; rw [ha]; exact Function.leftInverse_invFun hinj a
      exact this.symm.trans hdec
    subst ha0
    rw [eval_signCirc, eval_inputCirc, ha, map_zero, signFromOrder_eq_orderSign, orderSign_zero]
  have hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation R₂) v 0 = 1 := by
    rintro v ⟨a, ha⟩ hdec
    have ha1 : a = 1 := by
      have : dec v = a := by
        dsimp only [dec]; rw [ha]; exact Function.leftInverse_invFun hinj a
      exact this.symm.trans hdec
    subst ha1
    rw [eval_signCirc, eval_inputCirc, ha, map_one, signFromOrder_eq_orderSign,
      orderSign_of_pos h01]
  have hOutFan : C_out.FanInAtMost 2 :=
    fanIn_signCirc (inputCirc R₂ 1 0) (fanIn_inputCirc _ _ _ _) le_rfl
  let gadget : (op : AlgOp R₁) → AlgebraicCircuit R₂ (op.arity * 1) 1 := fun op =>
    applyGate (mapAlgOp φ op) (fun a =>
      inputCirc R₂ (op.arity * 1) (finProdFinEquiv (a.cast (arity_mapAlgOp φ op), 0)))
  refine simSub_of_gate_compiler_core bounded Nat.one_pos enc Inv dec
    (fun a => ⟨a, rfl⟩) hDecPhi C_out hOutBool hOut0 hOut1 (fun _ => hOutFan)
    gadget 1 1 0 1 1
    (fun op _ => depth_applyGate_le (D := 0) _ _ (fun _ => by rw [depth_inputCirc]))
    (fun op _ => by simp [gadget, size_applyGate, size_inputCirc])
    (fun op hop => by
      refine fanIn_applyGate _ _ (fun _ => fanIn_inputCirc _ _ _ _) ?_
      rw [arity_mapAlgOp]
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte, pow_one, one_mul]; omega
      · simpa using hop rfl)
    (fun op _ u hu => by
      have hInvEx : ∀ a : Fin op.arity, ∃ x : R₁, u (finProdFinEquiv (a, 0)) = φ x := hu
      choose xs hxs using hInvEx
      have hdecXs : ∀ a : Fin op.arity, dec (fun r => u (finProdFinEquiv (a, r))) = xs a :=
        fun a => by
          dsimp only [dec]; rw [hxs a]; exact Function.leftInverse_invFun hinj (xs a)
      have hEval : (gadget op).eval (algInterpretation R₂) u 0 =
          φ (algInterpretation R₁ op xs) := by
        simp only [gadget, eval_applyGate, eval_inputCirc]
        cases op with
        | const c => simp [mapAlgOp]
        | add k =>
          simp only [mapAlgOp, algInterpretation_add, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simpa using hxs a
        | mul k =>
          simp only [mapAlgOp, algInterpretation_mul, map_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          simpa using hxs a
        | lt =>
          simp only [mapAlgOp, algInterpretation_lt]
          have h0 := hxs 0
          have h1 := hxs 1
          change (@ite R₂ (u (finProdFinEquiv (0, 0)) < u (finProdFinEquiv (1, 0)))
            (Classical.propDecidable _) 1 0) =
            φ (@ite R₁ (xs 0 < xs 1) (Classical.propDecidable _) 1 0)
          rw [h0, h1]
          by_cases h : xs 0 < xs 1
          · have h' : φ (xs 0) < φ (xs 1) := (hlt _ _).mp h
            simp [h, h']
          · have h' : ¬ (φ (xs 0) < φ (xs 1)) := fun hc => h ((hlt _ _).mpr hc)
            simp [h, h']
      refine ⟨⟨algInterpretation R₁ op xs, hEval⟩, ?_⟩
      dsimp only [dec]
      rw [hEval, Function.leftInverse_invFun hinj]
      congr 1
      funext a
      exact (hdecXs a).symm)
    i

/-- An order-preserving injective ring homomorphism `φ : R₁ →+* R₂` (with `0 < 1` in `R₂`)
induces `AC^i_{R₁} ⊆_sim AC^i_{R₂}` for every `i : ℕ`. -/
theorem simSub_AC_of_orderPreserving_ringHom {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [Preorder R₂] [Nontrivial R₂]
    (h01 : (0 : R₂) < 1) (φ : R₁ →+* R₂) (hinj : Function.Injective φ)
    (hlt : ∀ a b : R₁, a < b ↔ φ a < φ b) (i : ℕ) :
    SimSub (ACRing R₁ i) (ACRing R₂ i) :=
  simSub_of_orderPreserving_ringHom_core h01 φ hinj hlt false i

/-- An order-preserving injective ring homomorphism `φ : R₁ →+* R₂` (with `0 < 1` in `R₂`)
induces `NC^i_{R₁} ⊆_sim NC^i_{R₂}` for every `i : ℕ`. -/
theorem simSub_NC_of_orderPreserving_ringHom {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [LT R₁] [CommRing R₂] [Preorder R₂] [Nontrivial R₂]
    (h01 : (0 : R₂) < 1) (φ : R₁ →+* R₂) (hinj : Function.Injective φ)
    (hlt : ∀ a b : R₁, a < b ↔ φ a < φ b) (i : ℕ) :
    SimSub (NCRing R₁ i) (NCRing R₂ i) :=
  simSub_of_orderPreserving_ringHom_core h01 φ hinj hlt true i

end

end Papers.arxiv_2302_13764
