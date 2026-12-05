module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.Language
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Mathlib.ModelTheory.Semantics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Hard-Attention Transformer Encoders and Word Logics

This module formalizes the core mathematical definitions from Pablo Barcelo, Alexander
Kozachinskiy, Anthony Widjaja Lin, and Vladimir Podolskii, *"Logical Languages Accepted by
Transformer Encoders with Hard Attention"* (`arXiv:2310.03817`, Section 2 and Section 4):

- Unique Hard Attention Transformer encoders (`UHATLayer`, `UHAT`) and Average Hard Attention
  Transformer encoders with optional future positional masking (`AHATLayer`, `AHAT`), acting on
  sequences of vectors in `EuclideanSpace ℝ (Fin d)` via affine maps (`AffineMap ℝ`), Euclidean
  inner products (`inner ℝ`), and coordinate-wise ReLU layers.
- Language acceptance on nonempty words (`UHAT.Accepts`, `AHAT.Accepts`).
- Unary numerical predicates (`UnaryNumPred`), first-order logic with unary numerical predicates
  (`foMonLanguage`, `foMonStructure`, `foMonLang`), linear temporal logic with unary numerical
  predicates (`LTLMon`, `LTLMon.Sat`, `LTLMon.lang`), and linear temporal logic extended with
  counting terms and integer linear inequalities (`LTLCP`, `LTLCP.Sat`, `LTLCP.lang`).
- Parikh vectors and images (`parikhVec`, `parikhImage`, `ParikhEquiv`), permutation closure
  (`permClosure`, `IsPermClosed`), approximate majority (`IsApproxMajority`), and encoding-based
  `AC^0` membership over finite alphabets (`InAC0`, built on `Cslib.Circuits.Boolean.AC0`).

All declarations live inside `namespace Papers.arxiv_2310_03817` and are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03817

open FirstOrder Language

/-! ### 1. Unique Hard Attention Transformer Encoders (Section 2.1–2.2) -/

/-- A single encoder layer for a unique hard attention transformer (UHAT), mapping sequences in
`ℝ^d` to sequences in `ℝ^e` (`main.tex` §2.1). -/
inductive UHATLayer : ℕ → ℕ → Type
  /-- A standard unique-hard-attention layer given by affine maps `A, B : ℝ^d → ℝ^d` and
  `C : ℝ^d × ℝ^d → ℝ^e`. -/
  | standard {d e : ℕ}
      (A B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ]
        EuclideanSpace ℝ (Fin e)) : UHATLayer d e
  /-- A ReLU encoder layer applying `max 0` to coordinate `k` of every vector. -/
  | relu {d : ℕ} (k : Fin d) : UHATLayer d d

/-- A unique hard attention transformer encoder (UHAT) from `ℝ^d` to `ℝ^e`: a finite composition
of standard unique-hard-attention layers and ReLU layers (`main.tex` §2.1). -/
inductive UHAT : ℕ → ℕ → Type
  /-- The identity (zero-layer) encoder on `ℝ^d`. -/
  | nil {d : ℕ} : UHAT d d
  /-- Applying a single layer followed by the remaining encoder. -/
  | cons {d m e : ℕ} (layer : UHATLayer d m) (rest : UHAT m e) : UHAT d e

/-- Sequential composition of two UHAT encoders. -/
def UHAT.comp : {d m e : ℕ} → UHAT d m → UHAT m e → UHAT d e
  | _, _, _, .nil, T₂ => T₂
  | _, _, _, .cons L rest, T₂ => .cons L (rest.comp T₂)

/-- Number of layers in a UHAT encoder. -/
def UHAT.numLayers : {d e : ℕ} → UHAT d e → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ rest => rest.numLayers + 1

/-- Number of standard unique-hard-attention layers in a UHAT encoder. -/
def UHAT.numAttnLayers : {d e : ℕ} → UHAT d e → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.standard _ _ _) rest => rest.numAttnLayers + 1
  | _, _, .cons (.relu _) rest => rest.numAttnLayers

/-- The set of positions in `Fin n` attaining the maximum of a score function `s : Fin n → ℝ`
over a nonempty `Finset (Fin n)`. -/
noncomputable def argmaxSet {n : ℕ} (dom : Finset (Fin n)) (hdom : dom.Nonempty)
    (s : Fin n → ℝ) : Finset (Fin n) :=
  let M := dom.sup' hdom s
  dom.filter fun j ↦ s j = M

/-- The set of maximizers over a nonempty domain is nonempty. -/
theorem argmaxSet_nonempty {n : ℕ} (dom : Finset (Fin n)) (hdom : dom.Nonempty)
    (s : Fin n → ℝ) : (argmaxSet dom hdom s).Nonempty := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hdom s
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩

/-- Membership characterization for `argmaxSet`. -/
theorem mem_argmaxSet_iff {n : ℕ} {dom : Finset (Fin n)} {hdom : dom.Nonempty}
    {s : Fin n → ℝ} {j : Fin n} :
    j ∈ argmaxSet dom hdom s ↔ j ∈ dom ∧ ∀ k ∈ dom, s k ≤ s j := by
  simp only [argmaxSet, Finset.mem_filter]
  constructor
  · rintro ⟨hj, hEq⟩
    refine ⟨hj, fun k hk ↦ ?_⟩
    rw [hEq]
    exact Finset.le_sup' s hk
  · rintro ⟨hj, hmax⟩
    refine ⟨hj, le_antisymm (Finset.le_sup' s hj) (Finset.sup'_le hdom s hmax)⟩

/-- If `j₀ ∈ dom` strictly beats every other element of `dom`, then `argmaxSet` is `{j₀}`. -/
theorem argmaxSet_eq_singleton {n : ℕ} {dom : Finset (Fin n)} {hdom : dom.Nonempty}
    {s : Fin n → ℝ} {j₀ : Fin n} (hj₀ : j₀ ∈ dom)
    (hstrict : ∀ j ∈ dom, j ≠ j₀ → s j < s j₀) :
    argmaxSet dom hdom s = {j₀} := by
  ext j
  rw [mem_argmaxSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, hmax⟩
    by_contra hne
    exact not_lt_of_ge (hmax j₀ hj₀) (hstrict j hj hne)
  · rintro rfl
    refine ⟨hj₀, fun k hk ↦ ?_⟩
    by_cases hkj : k = j
    · rw [hkj]
    · exact le_of_lt (hstrict k hk hkj)

/-- If `s` is constant on `dom`, then `argmaxSet dom hdom s = dom`. -/
theorem argmaxSet_eq_dom_of_const {n : ℕ} {dom : Finset (Fin n)} {hdom : dom.Nonempty}
    {s : Fin n → ℝ} {c : ℝ} (hc : ∀ j ∈ dom, s j = c) :
    argmaxSet dom hdom s = dom := by
  ext j
  rw [mem_argmaxSet_iff]
  exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, fun k hk ↦ by rw [hc k hk, hc j hj]⟩⟩

/-- The minimum index in `Fin n` maximizing `s : Fin n → ℝ` (for `0 < n`). -/
noncomputable def argmaxMin {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) : Fin n :=
  have hdom : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  (argmaxSet Finset.univ hdom s).min' (argmaxSet_nonempty Finset.univ hdom s)

/-- `argmaxMin` achieves the global maximum of `s`. -/
theorem le_apply_argmaxMin {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (j : Fin n) :
    s j ≤ s (argmaxMin hn s) := by
  have hdom : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmem := Finset.min'_mem (argmaxSet Finset.univ hdom s)
    (argmaxSet_nonempty Finset.univ hdom s)
  exact (mem_argmaxSet_iff.mp hmem).2 j (Finset.mem_univ j)

/-- `argmaxMin` is the smallest index achieving the global maximum of `s`. -/
theorem argmaxMin_le_of_max {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) {j : Fin n}
    (hj : ∀ k : Fin n, s k ≤ s j) : argmaxMin hn s ≤ j := by
  have hdom : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.min'_le _ j (mem_argmaxSet_iff.mpr ⟨Finset.mem_univ j, fun k _ ↦ hj k⟩)

/-- Characterization of `argmaxMin`: `j₀ = argmaxMin hn s` iff `j₀` maximizes `s` and is minimal
among maximizers. -/
theorem argmaxMin_eq_iff {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (j₀ : Fin n) :
    argmaxMin hn s = j₀ ↔
      (∀ j : Fin n, s j ≤ s j₀) ∧ (∀ j : Fin n, s j = s j₀ → j₀ ≤ j) := by
  constructor
  · rintro rfl
    refine ⟨le_apply_argmaxMin hn s, fun j hj ↦ ?_⟩
    exact argmaxMin_le_of_max hn s fun k ↦ hj ▸ le_apply_argmaxMin hn s k
  · rintro ⟨hmax, hmin⟩
    apply le_antisymm
    · exact argmaxMin_le_of_max hn s hmax
    · exact hmin (argmaxMin hn s) (le_antisymm (hmax _) (le_apply_argmaxMin hn s j₀))

/-- If `j₀` uniquely maximizes `s`, then `argmaxMin hn s = j₀`. -/
theorem argmaxMin_eq_of_strict {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ} {j₀ : Fin n}
    (hstrict : ∀ j : Fin n, j ≠ j₀ → s j < s j₀) : argmaxMin hn s = j₀ := by
  rw [argmaxMin_eq_iff]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases h : j = j₀
    · rw [h]
    · exact le_of_lt (hstrict j h)
  · by_cases h : j = j₀
    · rw [h]
    · exact absurd hj (ne_of_lt (hstrict j h))

/-- Coordinate-wise ReLU applied to coordinate `k` of a vector `v ∈ ℝ^d`. -/
noncomputable def reluCoord {d : ℕ} (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun m ↦ if m = k then max 0 (v m) else v m

/-- Coordinate evaluation of `reluCoord`. -/
@[simp]
theorem reluCoord_apply {d : ℕ} (k m : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    reluCoord k v m = if m = k then max 0 (v m) else v m := by
  simp [reluCoord]

/-- Evaluation of a single UHAT layer on a nonempty sequence of `n` vectors in `ℝ^d`. -/
noncomputable def UHATLayer.eval {d e n : ℕ} (hn : 0 < n) :
    UHATLayer d e → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin e))
  | .standard A B C, v => fun i ↦
      let j_i := argmaxMin hn fun j ↦ inner ℝ (A (v i)) (B (v j))
      C (v i, v j_i)
  | .relu k, v => fun i ↦ reluCoord k (v i)

/-- Evaluation of a standard UHAT layer. -/
theorem UHATLayer.eval_standard {d e n : ℕ} (hn : 0 < n)
    (A B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (UHATLayer.standard A B C).eval hn v i =
      C (v i, v (argmaxMin hn fun j ↦ inner ℝ (A (v i)) (B (v j)))) := by
  rfl

/-- Evaluation of a ReLU UHAT layer. -/
@[simp]
theorem UHATLayer.eval_relu {d n : ℕ} (hn : 0 < n) (k : Fin d)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (UHATLayer.relu k).eval hn v i = reluCoord k (v i) := by
  simp [UHATLayer.eval]

/-- Evaluation of a UHAT encoder on a nonempty sequence of `n` vectors in `ℝ^d`. -/
noncomputable def UHAT.eval {n : ℕ} (hn : 0 < n) :
    {d e : ℕ} → UHAT d e → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin e))
  | _, _, .nil, v => v
  | _, _, .cons L rest, v => rest.eval hn (L.eval hn v)

/-- Evaluation of `UHAT.nil` is the identity. -/
@[simp]
theorem UHAT.eval_nil {d n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (UHAT.nil (d := d)).eval hn v = v := by
  simp [UHAT.eval]

/-- Evaluation of `UHAT.cons`. -/
@[simp]
theorem UHAT.eval_cons {d m e n : ℕ} (hn : 0 < n) (L : UHATLayer d m) (rest : UHAT m e)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (UHAT.cons L rest).eval hn v = rest.eval hn (L.eval hn v) := by
  simp [UHAT.eval]

/-- Evaluation distributes over `UHAT.comp`. -/
@[simp]
theorem UHAT.eval_comp {d m e n : ℕ} (hn : 0 < n) (T₁ : UHAT d m) (T₂ : UHAT m e)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (T₁.comp T₂).eval hn v = T₂.eval hn (T₁.eval hn v) := by
  induction T₁ with
  | nil => simp [UHAT.comp]
  | cons L rest ih => simp [UHAT.comp, ih]

/-- Scalar output `T(w) = ⟨t, v_0⟩` of a UHAT language recognizer `(T, f, p, t)` on a nonempty
word `w` (`main.tex` §2.2). -/
noncomputable def UHAT.evalWord {α : Type*} {d e : ℕ} (T : UHAT d e)
    (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin e)) (w : List α) (hw : w ≠ []) : ℝ :=
  let hn : 0 < w.length := List.length_pos_of_ne_nil hw
  let inp : Fin w.length → EuclideanSpace ℝ (Fin d) := fun i ↦ f w[i] + p i.val w.length
  let out := T.eval hn inp
  inner ℝ t (out ⟨0, hn⟩)

/-- Unfolding characterization of `UHAT.evalWord`. -/
theorem UHAT.evalWord_eq {α : Type*} {d e : ℕ} (T : UHAT d e)
    (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin e)) (w : List α) (hw : w ≠ []) :
    T.evalWord f p t w hw =
      inner ℝ t (T.eval (List.length_pos_of_ne_nil hw)
        (fun i : Fin w.length ↦ f w[i] + p i.val w.length)
        ⟨0, List.length_pos_of_ne_nil hw⟩) := by
  rfl

/-- A UHAT `T` accepts a language `L ⊆ α^+` iff there exist an embedding `f : α → ℝ^d`, a
positional encoding `p : ℕ × ℕ → ℝ^d`, and a readout vector `t ∈ ℝ^e` such that `T(w) > 0` for
every nonempty `w ∈ L` and `T(w) < 0` for every nonempty `w ∉ L` (`main.tex` §2.2). -/
def UHAT.Accepts {α : Type*} {d e : ℕ} (T : UHAT d e) (L : _root_.Language α) : Prop :=
  ∃ (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin e)),
    ∀ (w : List α) (hw : w ≠ []),
      (w ∈ L → 0 < T.evalWord f p t w hw) ∧
      (w ∉ L → T.evalWord f p t w hw < 0)

/-- Characterization of `UHAT.Accepts`. -/
theorem UHAT.accepts_iff {α : Type*} {d e : ℕ} {T : UHAT d e} {L : _root_.Language α} :
    T.Accepts L ↔
      ∃ (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
        (t : EuclideanSpace ℝ (Fin e)),
        ∀ (w : List α) (hw : w ≠ []),
          (w ∈ L → 0 < T.evalWord f p t w hw) ∧
          (w ∉ L → T.evalWord f p t w hw < 0) :=
  Iff.rfl

/-- A language `L` is UHAT-acceptable if some UHAT accepts it. -/
def IsUHATLanguage {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ (d e : ℕ) (T : UHAT d e), T.Accepts L

/-- Characterization of `IsUHATLanguage`. -/
theorem isUHATLanguage_iff {α : Type*} {L : _root_.Language α} :
    IsUHATLanguage L ↔ ∃ (d e : ℕ) (T : UHAT d e), T.Accepts L :=
  Iff.rfl

/-! ### 2. Average Hard Attention Transformer Encoders (Section 4.1) -/

/-- A single encoder layer for an average hard attention transformer (AHAT), with optional future
positional masking (`main.tex` §4.1). -/
inductive AHATLayer : ℕ → ℕ → Type
  /-- A standard average-hard-attention layer with optional future positional masking
  (`maskFuture = true` restricts attention at position `i` to `{0, ..., i}`). -/
  | standard {d e : ℕ} (maskFuture : Bool)
      (A B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ]
        EuclideanSpace ℝ (Fin e)) : AHATLayer d e
  /-- A ReLU encoder layer applying `max 0` to coordinate `k` of every vector. -/
  | relu {d : ℕ} (k : Fin d) : AHATLayer d d

/-- An average hard attention transformer encoder (AHAT) from `ℝ^d` to `ℝ^e` (`main.tex` §4.1). -/
inductive AHAT : ℕ → ℕ → Type
  /-- The identity (zero-layer) AHAT encoder on `ℝ^d`. -/
  | nil {d : ℕ} : AHAT d d
  /-- Applying a single AHAT layer followed by the remaining encoder. -/
  | cons {d m e : ℕ} (layer : AHATLayer d m) (rest : AHAT m e) : AHAT d e

/-- Sequential composition of two AHAT encoders. -/
def AHAT.comp : {d m e : ℕ} → AHAT d m → AHAT m e → AHAT d e
  | _, _, _, .nil, T₂ => T₂
  | _, _, _, .cons L rest, T₂ => .cons L (rest.comp T₂)

/-- Attention domain for position `i` under `maskFuture`: either `Finset.univ` (`{0, ..., n-1}`)
or `{j | j ≤ i}` (`{0, ..., i}`). -/
def attnDomain {n : ℕ} (maskFuture : Bool) (i : Fin n) : Finset (Fin n) :=
  if maskFuture then Finset.univ.filter (· ≤ i) else Finset.univ

/-- `attnDomain false i = Finset.univ`. -/
@[simp]
theorem attnDomain_false {n : ℕ} (i : Fin n) : attnDomain false i = Finset.univ := by
  simp [attnDomain]

/-- `attnDomain true i = Finset.univ.filter (· ≤ i)`. -/
@[simp]
theorem attnDomain_true {n : ℕ} (i : Fin n) :
    attnDomain true i = Finset.univ.filter (· ≤ i) := by
  simp [attnDomain]

/-- `i` always belongs to its own attention domain `attnDomain maskFuture i`. -/
theorem self_mem_attnDomain {n : ℕ} (maskFuture : Bool) (i : Fin n) :
    i ∈ attnDomain maskFuture i := by
  cases maskFuture <;> simp [attnDomain]

/-- `attnDomain maskFuture i` is always nonempty. -/
theorem attnDomain_nonempty {n : ℕ} (maskFuture : Bool) (i : Fin n) :
    (attnDomain maskFuture i).Nonempty :=
  ⟨i, self_mem_attnDomain maskFuture i⟩

/-- Evaluation of a single AHAT layer on a sequence of `n` vectors in `ℝ^d`. -/
noncomputable def AHATLayer.eval {d e n : ℕ} :
    AHATLayer d e → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin e))
  | .standard maskFuture A B C, v => fun i ↦
      let dom := attnDomain maskFuture i
      let hdom := attnDomain_nonempty maskFuture i
      let S := argmaxSet dom hdom fun j ↦ inner ℝ (A (v i)) (B (v j))
      let a_i : EuclideanSpace ℝ (Fin d) := (S.card : ℝ)⁻¹ • ∑ j ∈ S, v j
      C (v i, a_i)
  | .relu k, v => fun i ↦ reluCoord k (v i)

/-- Evaluation of a standard AHAT layer. -/
theorem AHATLayer.eval_standard {d e n : ℕ} (maskFuture : Bool)
    (A B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (AHATLayer.standard maskFuture A B C).eval v i =
      let S := argmaxSet (attnDomain maskFuture i) (attnDomain_nonempty maskFuture i)
        fun j ↦ inner ℝ (A (v i)) (B (v j))
      C (v i, (S.card : ℝ)⁻¹ • ∑ j ∈ S, v j) := by
  rfl

/-- Evaluation of a ReLU AHAT layer. -/
@[simp]
theorem AHATLayer.eval_relu {d n : ℕ} (k : Fin d)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (AHATLayer.relu k).eval v i = reluCoord k (v i) := by
  simp [AHATLayer.eval]

/-- Evaluation of an AHAT encoder on a sequence of `n` vectors in `ℝ^d`. -/
noncomputable def AHAT.eval {n : ℕ} :
    {d e : ℕ} → AHAT d e → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin e))
  | _, _, .nil, v => v
  | _, _, .cons L rest, v => rest.eval (L.eval v)

/-- Evaluation of `AHAT.nil` is the identity. -/
@[simp]
theorem AHAT.eval_nil {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (AHAT.nil (d := d)).eval v = v := by
  simp [AHAT.eval]

/-- Evaluation of `AHAT.cons`. -/
@[simp]
theorem AHAT.eval_cons {d m e n : ℕ} (L : AHATLayer d m) (rest : AHAT m e)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (AHAT.cons L rest).eval v = rest.eval (L.eval v) := by
  simp [AHAT.eval]

/-- Evaluation distributes over `AHAT.comp`. -/
@[simp]
theorem AHAT.eval_comp {d m e n : ℕ} (T₁ : AHAT d m) (T₂ : AHAT m e)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (T₁.comp T₂).eval v = T₂.eval (T₁.eval v) := by
  induction T₁ with
  | nil => simp [AHAT.comp]
  | cons L rest ih => simp [AHAT.comp, ih]

/-- Scalar output `T(w) = ⟨t, v_0⟩` of an AHAT language recognizer `(T, f, p, t)` on a nonempty
word `w` (`main.tex` §4.1). -/
noncomputable def AHAT.evalWord {α : Type*} {d e : ℕ} (T : AHAT d e)
    (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin e)) (w : List α) (hw : w ≠ []) : ℝ :=
  let hn : 0 < w.length := List.length_pos_of_ne_nil hw
  let inp : Fin w.length → EuclideanSpace ℝ (Fin d) := fun i ↦ f w[i] + p i.val w.length
  let out := T.eval inp
  inner ℝ t (out ⟨0, hn⟩)

/-- Unfolding characterization of `AHAT.evalWord`. -/
theorem AHAT.evalWord_eq {α : Type*} {d e : ℕ} (T : AHAT d e)
    (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin e)) (w : List α) (hw : w ≠ []) :
    T.evalWord f p t w hw =
      inner ℝ t (T.eval (fun i : Fin w.length ↦ f w[i] + p i.val w.length)
        ⟨0, List.length_pos_of_ne_nil hw⟩) := by
  rfl

/-- An AHAT `T` accepts a language `L ⊆ α^+` iff there exist `f`, `p`, `t` such that `T(w) > 0`
for every nonempty `w ∈ L` and `T(w) < 0` for every nonempty `w ∉ L` (`main.tex` §4.1). -/
def AHAT.Accepts {α : Type*} {d e : ℕ} (T : AHAT d e) (L : _root_.Language α) : Prop :=
  ∃ (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin e)),
    ∀ (w : List α) (hw : w ≠ []),
      (w ∈ L → 0 < T.evalWord f p t w hw) ∧
      (w ∉ L → T.evalWord f p t w hw < 0)

/-- Characterization of `AHAT.Accepts`. -/
theorem AHAT.accepts_iff {α : Type*} {d e : ℕ} {T : AHAT d e} {L : _root_.Language α} :
    T.Accepts L ↔
      ∃ (f : α → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
        (t : EuclideanSpace ℝ (Fin e)),
        ∀ (w : List α) (hw : w ≠ []),
          (w ∈ L → 0 < T.evalWord f p t w hw) ∧
          (w ∉ L → T.evalWord f p t w hw < 0) :=
  Iff.rfl

/-- A language `L` is AHAT-acceptable if some AHAT accepts it. -/
def IsAHATLanguage {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ (d e : ℕ) (T : AHAT d e), T.Accepts L

/-- Characterization of `IsAHATLanguage`. -/
theorem isAHATLanguage_iff {α : Type*} {L : _root_.Language α} :
    IsAHATLanguage L ↔ ∃ (d e : ℕ) (T : AHAT d e), T.Accepts L :=
  Iff.rfl

/-! ### 3. Unary Numerical Predicates and `FO(Mon)` (Section 2.3–2.4) -/

/-- A unary numerical predicate `Θ` is an infinite family of functions `θ_n : {0, ..., n} → {0, 1}`
for `n > 0` (`main.tex` §2.4). -/
@[ext]
structure UnaryNumPred where
  /-- Predicate evaluation `θ_n(i)` for word length `n > 0` and argument `i ∈ {0, ..., n}`. -/
  eval : (n : ℕ) → 0 < n → Fin (n + 1) → Bool

/-- Relation symbols for first-order logic on words with unary numerical predicates (`FO(Mon)`). -/
inductive FOMonRel (α : Type*) : ℕ → Type _
  /-- Binary linear-order relation `<` on positions. -/
  | lt : FOMonRel α 2
  /-- Unary letter predicate `P_a(x)` holding when position `x` carries letter `a`. -/
  | letter (a : α) : FOMonRel α 1
  /-- Unary numerical predicate `Θ(x)` holding when `θ_n(x) = 1`. -/
  | numPred (Θ : UnaryNumPred) : FOMonRel α 1

/-- The first-order signature of `FO(Mon)` over alphabet `α` (`main.tex` §2.3–2.4). -/
@[expose]
def foMonLanguage (α : Type*) : FirstOrder.Language :=
  { Functions := fun _ ↦ PEmpty
    Relations := FOMonRel α }

/-- The word structure `S_w` on `{0, ..., n-1}` for a nonempty word `w ∈ α^+`
(`main.tex` §2.3–2.4). -/
@[instance_reducible]
def foMonStructure {α : Type*} (w : List α) (hw : w ≠ []) :
    (foMonLanguage α).Structure (Fin w.length) where
  funMap := fun {n} f ↦ f.elim
  RelMap := fun {n} R v ↦
    match R with
    | .lt => v 0 < v 1
    | .letter a => w[v 0] = a
    | .numPred Θ => Θ.eval w.length (List.length_pos_of_ne_nil hw) (v 0).castSucc = true

/-- Evaluation of `<` in `foMonStructure`. -/
@[simp]
theorem foMonStructure_relMap_lt {α : Type*} (w : List α) (hw : w ≠ [])
    (v : Fin 2 → Fin w.length) :
    @Structure.RelMap _ _ (foMonStructure w hw) 2 FOMonRel.lt v ↔ v 0 < v 1 := by
  rfl

/-- Evaluation of `P_a` in `foMonStructure`. -/
@[simp]
theorem foMonStructure_relMap_letter {α : Type*} (w : List α) (hw : w ≠ []) (a : α)
    (v : Fin 1 → Fin w.length) :
    @Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.letter a) v ↔ w[v 0] = a := by
  rfl

/-- Evaluation of `Θ` in `foMonStructure`. -/
@[simp]
theorem foMonStructure_relMap_numPred {α : Type*} (w : List α) (hw : w ≠ []) (Θ : UnaryNumPred)
    (v : Fin 1 → Fin w.length) :
    @Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.numPred Θ) v ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) (v 0).castSucc = true := by
  rfl

/-- The language `L(φ) ⊆ α^+` defined by an `FO(Mon)` sentence `φ` (`main.tex` §2.4). -/
def foMonLang {α : Type*} (φ : (foMonLanguage α).Sentence) : _root_.Language α :=
  { w | ∃ hw : w ≠ [], @Sentence.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) φ }

/-- Membership in `foMonLang φ`. -/
theorem mem_foMonLang_iff {α : Type*} {φ : (foMonLanguage α).Sentence} {w : List α} :
    w ∈ foMonLang φ ↔
      ∃ hw : w ≠ [], @Sentence.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) φ :=
  Iff.rfl

/-- The empty word never belongs to `foMonLang φ`. -/
theorem nil_notMem_foMonLang {α : Type*} (φ : (foMonLanguage α).Sentence) :
    [] ∉ foMonLang φ := by
  rintro ⟨hw, _⟩
  exact hw rfl

/-- The modular unary numerical predicate `Mod_p^r`: holds at position `i` iff `i ≡ r (mod p)`
(`main.tex` §3.4). -/
def modNumPred (p r : ℕ) : UnaryNumPred where
  eval _ _ i := decide (i.val % p = r)

/-- Evaluation of `modNumPred`. -/
@[simp]
theorem modNumPred_eval (p r n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (modNumPred p r).eval n hn i = decide (i.val % p = r) := by
  rfl

/-! ### 4. Linear Temporal Logic `LTL(Mon)` and `LTL(C, +)` (Sections 3.3 and 4.2) -/

/-- Formulas of `LTL(Mon)` over alphabet `α`: letters, unary numerical predicates, Boolean
combinations, next (`X`), and until (`U`) (`main.tex` §3.3). -/
inductive LTLMon (α : Type*) : Type _
  /-- Atomic letter formula `a`. -/
  | letter (a : α) : LTLMon α
  /-- Unary numerical predicate `Θ`. -/
  | numPred (Θ : UnaryNumPred) : LTLMon α
  /-- Constant falsehood `⊥`. -/
  | bot : LTLMon α
  /-- Boolean negation `¬φ`. -/
  | not (φ : LTLMon α) : LTLMon α
  /-- Boolean disjunction `φ ∨ ψ`. -/
  | or (φ ψ : LTLMon α) : LTLMon α
  /-- Next operator `X φ`. -/
  | next (φ : LTLMon α) : LTLMon α
  /-- Until operator `φ U ψ`. -/
  | untilOp (φ ψ : LTLMon α) : LTLMon α

/-- Derived constant truth `⊤` in `LTL(Mon)`. -/
def LTLMon.top {α : Type*} : LTLMon α := .not .bot

/-- Derived conjunction `φ ∧ ψ` in `LTL(Mon)`. -/
def LTLMon.and {α : Type*} (φ ψ : LTLMon α) : LTLMon α := .not (.or (.not φ) (.not ψ))

/-- Derived implication `φ → ψ` in `LTL(Mon)`. -/
def LTLMon.imp {α : Type*} (φ ψ : LTLMon α) : LTLMon α := .or (.not φ) ψ

/-- Derived biconditional `φ ↔ ψ` in `LTL(Mon)`. -/
def LTLMon.iff {α : Type*} (φ ψ : LTLMon α) : LTLMon α := .and (.imp φ ψ) (.imp ψ φ)

/-- Satisfaction `(w, i) ⊨ φ` of an `LTL(Mon)` formula at position `i` of a nonempty word `w`
(`main.tex` §3.3). -/
def LTLMon.Sat {α : Type*} (w : List α) (hw : w ≠ []) : Fin w.length → LTLMon α → Prop
  | i, .letter a => w[i] = a
  | i, .numPred Θ => Θ.eval w.length (List.length_pos_of_ne_nil hw) i.castSucc = true
  | _, .bot => False
  | i, .not φ => ¬ LTLMon.Sat w hw i φ
  | i, .or φ ψ => LTLMon.Sat w hw i φ ∨ LTLMon.Sat w hw i ψ
  | i, .next φ => ∃ h : i.val + 1 < w.length, LTLMon.Sat w hw ⟨i.val + 1, h⟩ φ
  | i, .untilOp φ ψ =>
      ∃ j : Fin w.length, i ≤ j ∧ LTLMon.Sat w hw j ψ ∧
        ∀ k : Fin w.length, i ≤ k → k < j → LTLMon.Sat w hw k φ

/-- Satisfaction of atomic letter formula. -/
@[simp]
theorem LTLMon.sat_letter {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) (a : α) :
    LTLMon.Sat w hw i (.letter a) ↔ w[i] = a := by
  rfl

/-- Satisfaction of unary numerical predicate formula. -/
@[simp]
theorem LTLMon.sat_numPred {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (Θ : UnaryNumPred) :
    LTLMon.Sat w hw i (.numPred Θ) ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) i.castSucc = true := by
  rfl

/-- Satisfaction of `LTLMon.bot`. -/
@[simp]
theorem LTLMon.sat_bot {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) :
    LTLMon.Sat w hw i .bot ↔ False := by
  rfl

/-- Satisfaction of `LTLMon.not`. -/
@[simp]
theorem LTLMon.sat_not {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) (φ : LTLMon α) :
    LTLMon.Sat w hw i (.not φ) ↔ ¬ LTLMon.Sat w hw i φ := by
  rfl

/-- Satisfaction of `LTLMon.or`. -/
@[simp]
theorem LTLMon.sat_or {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (.or φ ψ) ↔ LTLMon.Sat w hw i φ ∨ LTLMon.Sat w hw i ψ := by
  rfl

/-- Satisfaction of `LTLMon.next`. -/
@[simp]
theorem LTLMon.sat_next {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) (φ : LTLMon α) :
    LTLMon.Sat w hw i (.next φ) ↔ ∃ h : i.val + 1 < w.length, LTLMon.Sat w hw ⟨i.val + 1, h⟩ φ := by
  rfl

/-- Satisfaction of `LTLMon.untilOp`. -/
theorem LTLMon.sat_untilOp {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (.untilOp φ ψ) ↔
      ∃ j : Fin w.length, i ≤ j ∧ LTLMon.Sat w hw j ψ ∧
        ∀ k : Fin w.length, i ≤ k → k < j → LTLMon.Sat w hw k φ := by
  rfl

/-- Satisfaction of `LTLMon.top`. -/
@[simp]
theorem LTLMon.sat_top {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) :
    LTLMon.Sat w hw i .top := by
  simp [LTLMon.top]

/-- Satisfaction of `LTLMon.and`. -/
@[simp]
theorem LTLMon.sat_and {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (.and φ ψ) ↔ LTLMon.Sat w hw i φ ∧ LTLMon.Sat w hw i ψ := by
  simp [LTLMon.and]

/-- Satisfaction of `LTLMon.imp`. -/
@[simp]
theorem LTLMon.sat_imp {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (.imp φ ψ) ↔ (LTLMon.Sat w hw i φ → LTLMon.Sat w hw i ψ) := by
  simp [LTLMon.imp, imp_iff_not_or]

/-- Satisfaction of `LTLMon.iff`. -/
@[simp]
theorem LTLMon.sat_iff {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (.iff φ ψ) ↔ (LTLMon.Sat w hw i φ ↔ LTLMon.Sat w hw i ψ) := by
  simp [LTLMon.iff, iff_iff_implies_and_implies]

/-- The language `L(φ) ⊆ α^+` defined by an `LTL(Mon)` formula `φ`: all nonempty words `w` with
`(w, 0) ⊨ φ` (`main.tex` §3.3). -/
def LTLMon.lang {α : Type*} (φ : LTLMon α) : _root_.Language α :=
  { w | ∃ hw : w ≠ [], LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ }

/-- Membership characterization for `LTLMon.lang`. -/
theorem mem_ltlMonLang_iff {α : Type*} {φ : LTLMon α} {w : List α} :
    w ∈ φ.lang ↔ ∃ hw : w ≠ [], LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ :=
  Iff.rfl

/-- The empty word never belongs to `LTLMon.lang φ`. -/
theorem nil_notMem_ltlMonLang {α : Type*} (φ : LTLMon α) : [] ∉ φ.lang := by
  rintro ⟨hw, _⟩
  exact hw rfl

/-- Formulas of `LTL(C, +)` over alphabet `α`: `LTL(Mon)` extended with unary numerical predicates
applied to left/right counting terms `Θ(←#φ)`, `Θ(→#φ)` and integer linear inequalities over
counting terms `∑ c_j · ←#φ_j + ∑ d_j · →#ψ_j ≥ 0` (`main.tex` §4.2). -/
inductive LTLCP (α : Type*) : Type _
  /-- Atomic letter formula `a`. -/
  | letter (a : α) : LTLCP α
  /-- Unary numerical predicate `Θ`. -/
  | numPred (Θ : UnaryNumPred) : LTLCP α
  /-- Constant falsehood `⊥`. -/
  | bot : LTLCP α
  /-- Boolean negation `¬φ`. -/
  | not (φ : LTLCP α) : LTLCP α
  /-- Boolean disjunction `φ ∨ ψ`. -/
  | or (φ ψ : LTLCP α) : LTLCP α
  /-- Next operator `X φ`. -/
  | next (φ : LTLCP α) : LTLCP α
  /-- Until operator `φ U ψ`. -/
  | untilOp (φ ψ : LTLCP α) : LTLCP α
  /-- Left-counting predicate formula `Θ(←#φ)`. -/
  | countLeftPred (Θ : UnaryNumPred) (φ : LTLCP α) : LTLCP α
  /-- Right-counting predicate formula `Θ(→#φ)`. -/
  | countRightPred (Θ : UnaryNumPred) (φ : LTLCP α) : LTLCP α
  /-- Integer linear inequality `∑ c_j · ←#φ_j + ∑ d_j · →#ψ_j ≥ 0`. -/
  | linearIneq (k : ℕ) (c : Fin k → ℤ) (φs : Fin k → LTLCP α)
      (d : Fin k → ℤ) (ψs : Fin k → LTLCP α) : LTLCP α

/-- Derived constant truth `⊤` in `LTL(C, +)`. -/
def LTLCP.top {α : Type*} : LTLCP α := .not .bot

/-- Derived conjunction `φ ∧ ψ` in `LTL(C, +)`. -/
def LTLCP.and {α : Type*} (φ ψ : LTLCP α) : LTLCP α := .not (.or (.not φ) (.not ψ))

/-- Embedding of `LTL(Mon)` into `LTL(C, +)`. -/
def LTLMon.toLTLCP {α : Type*} : LTLMon α → LTLCP α
  | .letter a => .letter a
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not φ.toLTLCP
  | .or φ ψ => .or φ.toLTLCP ψ.toLTLCP
  | .next φ => .next φ.toLTLCP
  | .untilOp φ ψ => .untilOp φ.toLTLCP ψ.toLTLCP

/-- Left-counting count `|{j ≤ i | P j}|` as a `Fin (n + 1)`. -/
noncomputable def countLeftFin {n : ℕ} (P : Fin n → Prop) (i : Fin n) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun j : Fin n ↦ j ≤ i ∧ P j).card, ?_⟩
  exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- Right-counting count `|{j ≥ i | P j}|` as a `Fin (n + 1)`. -/
noncomputable def countRightFin {n : ℕ} (P : Fin n → Prop) (i : Fin n) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun j : Fin n ↦ i ≤ j ∧ P j).card, ?_⟩
  exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- Value of `countLeftFin`. -/
theorem countLeftFin_val {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (i : Fin n) :
    (countLeftFin P i).val = (Finset.univ.filter fun j : Fin n ↦ j ≤ i ∧ P j).card := by
  classical
  simp only [countLeftFin]
  congr 1
  ext j
  simp

/-- Value of `countRightFin`. -/
theorem countRightFin_val {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (i : Fin n) :
    (countRightFin P i).val = (Finset.univ.filter fun j : Fin n ↦ i ≤ j ∧ P j).card := by
  classical
  simp only [countRightFin]
  congr 1
  ext j
  simp

/-- Satisfaction `(w, i) ⊨ φ` of an `LTL(C, +)` formula at position `i` of a nonempty word `w`
(`main.tex` §4.2). -/
noncomputable def LTLCP.Sat {α : Type*} (w : List α) (hw : w ≠ []) :
    LTLCP α → Fin w.length → Prop
  | .letter a, i => w[i] = a
  | .numPred Θ, i => Θ.eval w.length (List.length_pos_of_ne_nil hw) i.castSucc = true
  | .bot, _ => False
  | .not φ, i => ¬ LTLCP.Sat w hw φ i
  | .or φ ψ, i => LTLCP.Sat w hw φ i ∨ LTLCP.Sat w hw ψ i
  | .next φ, i => ∃ h : i.val + 1 < w.length, LTLCP.Sat w hw φ ⟨i.val + 1, h⟩
  | .untilOp φ ψ, i =>
      ∃ j : Fin w.length, i ≤ j ∧ LTLCP.Sat w hw ψ j ∧
        ∀ k : Fin w.length, i ≤ k → k < j → LTLCP.Sat w hw φ k
  | .countLeftPred Θ φ, i =>
      Θ.eval w.length (List.length_pos_of_ne_nil hw)
        (countLeftFin (LTLCP.Sat w hw φ) i) = true
  | .countRightPred Θ φ, i =>
      Θ.eval w.length (List.length_pos_of_ne_nil hw)
        (countRightFin (LTLCP.Sat w hw φ) i) = true
  | .linearIneq _ c φs d ψs, i =>
      0 ≤ (∑ j, c j * ((countLeftFin (LTLCP.Sat w hw (φs j)) i).val : ℤ)) +
          (∑ j, d j * ((countRightFin (LTLCP.Sat w hw (ψs j)) i).val : ℤ))

/-- Left counting term `←#φ(w, i)` for an `LTL(C, +)` formula (`main.tex` §4.2). -/
noncomputable def LTLCP.countLeft {α : Type*} (w : List α) (hw : w ≠ [])
    (φ : LTLCP α) (i : Fin w.length) : ℕ :=
  (countLeftFin (LTLCP.Sat w hw φ) i).val

/-- Right counting term `→#φ(w, i)` for an `LTL(C, +)` formula (`main.tex` §4.2). -/
noncomputable def LTLCP.countRight {α : Type*} (w : List α) (hw : w ≠ [])
    (φ : LTLCP α) (i : Fin w.length) : ℕ :=
  (countRightFin (LTLCP.Sat w hw φ) i).val

/-- Satisfaction of atomic letter formula in `LTL(C, +)`. -/
@[simp]
theorem LTLCP.sat_letter {α : Type*} (w : List α) (hw : w ≠ []) (a : α) (i : Fin w.length) :
    LTLCP.Sat w hw (.letter a) i ↔ w[i] = a := by
  rfl

/-- Satisfaction of unary numerical predicate in `LTL(C, +)`. -/
@[simp]
theorem LTLCP.sat_numPred {α : Type*} (w : List α) (hw : w ≠ []) (Θ : UnaryNumPred)
    (i : Fin w.length) :
    LTLCP.Sat w hw (.numPred Θ) i ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) i.castSucc = true := by
  rfl

/-- Satisfaction of `LTLCP.bot`. -/
@[simp]
theorem LTLCP.sat_bot {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) :
    LTLCP.Sat w hw .bot i ↔ False := by
  rfl

/-- Satisfaction of `LTLCP.not`. -/
@[simp]
theorem LTLCP.sat_not {α : Type*} (w : List α) (hw : w ≠ []) (φ : LTLCP α) (i : Fin w.length) :
    LTLCP.Sat w hw (.not φ) i ↔ ¬ LTLCP.Sat w hw φ i := by
  rfl

/-- Satisfaction of `LTLCP.or`. -/
@[simp]
theorem LTLCP.sat_or {α : Type*} (w : List α) (hw : w ≠ []) (φ ψ : LTLCP α) (i : Fin w.length) :
    LTLCP.Sat w hw (.or φ ψ) i ↔ LTLCP.Sat w hw φ i ∨ LTLCP.Sat w hw ψ i := by
  rfl

/-- Satisfaction of `LTLCP.next`. -/
@[simp]
theorem LTLCP.sat_next {α : Type*} (w : List α) (hw : w ≠ []) (φ : LTLCP α) (i : Fin w.length) :
    LTLCP.Sat w hw (.next φ) i ↔ ∃ h : i.val + 1 < w.length, LTLCP.Sat w hw φ ⟨i.val + 1, h⟩ := by
  rfl

/-- Satisfaction of `LTLCP.untilOp`. -/
theorem LTLCP.sat_untilOp {α : Type*} (w : List α) (hw : w ≠ []) (φ ψ : LTLCP α)
    (i : Fin w.length) :
    LTLCP.Sat w hw (.untilOp φ ψ) i ↔
      ∃ j : Fin w.length, i ≤ j ∧ LTLCP.Sat w hw ψ j ∧
        ∀ k : Fin w.length, i ≤ k → k < j → LTLCP.Sat w hw φ k := by
  rfl

/-- Satisfaction of `LTLCP.countLeftPred`. -/
theorem LTLCP.sat_countLeftPred {α : Type*} (w : List α) (hw : w ≠ []) (Θ : UnaryNumPred)
    (φ : LTLCP α) (i : Fin w.length) :
    LTLCP.Sat w hw (.countLeftPred Θ φ) i ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) (countLeftFin (LTLCP.Sat w hw φ) i) = true :=
  Iff.rfl

/-- Satisfaction of `LTLCP.countRightPred`. -/
theorem LTLCP.sat_countRightPred {α : Type*} (w : List α) (hw : w ≠ []) (Θ : UnaryNumPred)
    (φ : LTLCP α) (i : Fin w.length) :
    LTLCP.Sat w hw (.countRightPred Θ φ) i ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) (countRightFin (LTLCP.Sat w hw φ) i) = true :=
  Iff.rfl

/-- Satisfaction of `LTLCP.linearIneq`. -/
theorem LTLCP.sat_linearIneq {α : Type*} (w : List α) (hw : w ≠ []) (k : ℕ)
    (c : Fin k → ℤ) (φs : Fin k → LTLCP α) (d : Fin k → ℤ) (ψs : Fin k → LTLCP α)
    (i : Fin w.length) :
    LTLCP.Sat w hw (.linearIneq k c φs d ψs) i ↔
      0 ≤ (∑ j, c j * ((countLeftFin (LTLCP.Sat w hw (φs j)) i).val : ℤ)) +
          (∑ j, d j * ((countRightFin (LTLCP.Sat w hw (ψs j)) i).val : ℤ)) :=
  Iff.rfl

/-- Satisfaction of `LTLCP.top`. -/
@[simp]
theorem LTLCP.sat_top {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) :
    LTLCP.Sat w hw .top i := by
  simp [LTLCP.top]

/-- Satisfaction of `LTLCP.and`. -/
@[simp]
theorem LTLCP.sat_and {α : Type*} (w : List α) (hw : w ≠ []) (φ ψ : LTLCP α)
    (i : Fin w.length) :
    LTLCP.Sat w hw (.and φ ψ) i ↔ LTLCP.Sat w hw φ i ∧ LTLCP.Sat w hw ψ i := by
  simp [LTLCP.and]

/-- `LTLMon.toLTLCP` preserves satisfaction identically. -/
theorem LTLMon.sat_toLTLCP {α : Type*} (w : List α) (hw : w ≠ []) (φ : LTLMon α)
    (i : Fin w.length) :
    LTLCP.Sat w hw φ.toLTLCP i ↔ LTLMon.Sat w hw i φ := by
  induction φ generalizing i with
  | letter a => rfl
  | numPred Θ => rfl
  | bot => rfl
  | not φ ih => simp [LTLMon.toLTLCP, ih]
  | or φ ψ ih₁ ih₂ => simp [LTLMon.toLTLCP, ih₁, ih₂]
  | next φ ih => simp [LTLMon.toLTLCP, ih]
  | untilOp φ ψ ih₁ ih₂ => simp [LTLMon.toLTLCP, LTLCP.sat_untilOp, LTLMon.sat_untilOp, ih₁, ih₂]

/-- The language `L(φ) ⊆ α^+` defined by an `LTL(C, +)` formula `φ` (`main.tex` §4.2). -/
def LTLCP.lang {α : Type*} (φ : LTLCP α) : _root_.Language α :=
  { w | ∃ hw : w ≠ [], LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩ }

/-- Membership characterization for `LTLCP.lang`. -/
theorem mem_ltlcpLang_iff {α : Type*} {φ : LTLCP α} {w : List α} :
    w ∈ φ.lang ↔ ∃ hw : w ≠ [], LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩ :=
  Iff.rfl

/-- The empty word never belongs to `LTLCP.lang φ`. -/
theorem nil_notMem_ltlcpLang {α : Type*} (φ : LTLCP α) : [] ∉ φ.lang := by
  rintro ⟨hw, _⟩
  exact hw rfl

/-! ### 5. Parikh Images, Permutation Closure, `AC^0`, and Approximate Majority -/

/-- The Parikh vector of a word `w : List α`, mapping each symbol `a : α` to its number of
occurrences `|w|_a` in `w` (`main.tex` §3.4). -/
noncomputable def parikhVec {α : Type*} (w : List α) : α → ℕ := by
  classical
  exact fun a ↦ w.count a

/-- Evaluation of `parikhVec` at a symbol `a`. -/
theorem parikhVec_apply {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    parikhVec w a = w.count a := by
  classical
  simp only [parikhVec]
  convert rfl

/-- The Parikh vector of the empty word is `0`. -/
@[simp]
theorem parikhVec_nil {α : Type*} : parikhVec ([] : List α) = 0 := by
  classical
  ext a
  simp [parikhVec]

/-- The Parikh vector of a concatenation is the pointwise sum of Parikh vectors. -/
@[simp]
theorem parikhVec_append {α : Type*} (u v : List α) :
    parikhVec (u ++ v) = parikhVec u + parikhVec v := by
  classical
  ext a
  simp [parikhVec, List.count_append]

/-- The Parikh vector of a singleton word `[a]` is `Pi.single a 1`. -/
theorem parikhVec_singleton {α : Type*} [DecidableEq α] (a b : α) :
    parikhVec [a] b = if b = a then 1 else 0 := by
  rw [parikhVec_apply, List.count_singleton]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Two words have equal Parikh vectors iff they are permutations of each other. -/
theorem parikhVec_eq_iff_perm {α : Type*} (u v : List α) :
    parikhVec u = parikhVec v ↔ u.Perm v := by
  classical
  rw [funext_iff, List.perm_iff_count]
  simp [parikhVec]

/-- The sum of coordinates of `parikhVec w` over a finite alphabet equals `w.length`. -/
theorem sum_parikhVec {α : Type*} [Fintype α] (w : List α) :
    ∑ a : α, parikhVec w a = w.length := by
  classical
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hcons : parikhVec (x :: xs) = parikhVec [x] + parikhVec xs :=
      parikhVec_append [x] xs
    rw [hcons]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : ∑ a : α, parikhVec [x] a = 1 := by
      simp [parikhVec_singleton]
    omega

/-- The Parikh image `𝒫(L)` of a language `L : Language α` (`main.tex` §3.4). -/
noncomputable def parikhImage {α : Type*} (L : _root_.Language α) : Set (α → ℕ) :=
  parikhVec '' (L : Set (List α))

/-- Membership characterization for `parikhImage`. -/
theorem mem_parikhImage_iff {α : Type*} {L : _root_.Language α} {v : α → ℕ} :
    v ∈ parikhImage L ↔ ∃ w ∈ L, parikhVec w = v :=
  Iff.rfl

/-- Two languages are Parikh-equivalent iff they have the same Parikh image (`main.tex` §3.4). -/
def ParikhEquiv {α : Type*} (L₁ L₂ : _root_.Language α) : Prop :=
  parikhImage L₁ = parikhImage L₂

/-- Characterization of `ParikhEquiv`. -/
theorem parikhEquiv_iff {α : Type*} {L₁ L₂ : _root_.Language α} :
    ParikhEquiv L₁ L₂ ↔ parikhImage L₁ = parikhImage L₂ :=
  Iff.rfl

/-- The permutation closure `perm(L)` of a language `L`: all words whose Parikh vector belongs to
`𝒫(L)` (`main.tex` §4.3). -/
def permClosure {α : Type*} (L : _root_.Language α) : _root_.Language α :=
  { w | ∃ v ∈ L, parikhVec w = parikhVec v }

/-- Membership characterization for `permClosure`. -/
theorem mem_permClosure_iff {α : Type*} {L : _root_.Language α} {w : List α} :
    w ∈ permClosure L ↔ ∃ v ∈ L, parikhVec w = parikhVec v :=
  Iff.rfl

/-- A language `L` is permutation-closed iff membership is invariant under letter permutations
(`main.tex` §4.3). -/
def IsPermClosed {α : Type*} (L : _root_.Language α) : Prop :=
  ∀ u v : List α, u.Perm v → (u ∈ L ↔ v ∈ L)

/-- Characterization of `IsPermClosed`. -/
theorem isPermClosed_iff {α : Type*} {L : _root_.Language α} :
    IsPermClosed L ↔ ∀ u v : List α, u.Perm v → (u ∈ L ↔ v ∈ L) :=
  Iff.rfl

/-- Fixed-length binary encoding of a word `w : List α` via an injection
`enc : α ↪ (Fin k → Bool)`. -/
def encodeWord {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool)) (w : List α) : List Bool :=
  w.flatMap fun a ↦ List.ofFn (enc a)

/-- Encoding of the empty word. -/
@[simp]
theorem encodeWord_nil {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool)) :
    encodeWord enc [] = [] := by
  rfl

/-- Encoding distributes over list concatenation. -/
theorem encodeWord_append {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool)) (u v : List α) :
    encodeWord enc (u ++ v) = encodeWord enc u ++ encodeWord enc v := by
  simp [encodeWord, List.flatMap_append]

/-- Encoding a mapped word equals encoding via the composed embedding. -/
theorem encodeWord_map {α β : Type*} {k : ℕ} (e : β ↪ α) (enc : α ↪ (Fin k → Bool))
    (u : List β) :
    encodeWord enc (u.map e) = encodeWord (e.trans enc) u := by
  simp [encodeWord, List.flatMap_map]

/-- Length of `encodeWord enc w` is `w.length * k`. -/
theorem encodeWord_length {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool)) (w : List α) :
    (encodeWord enc w).length = w.length * k := by
  induction w with
  | nil => simp [encodeWord]
  | cons a ws _ =>
    simp [encodeWord, List.flatMap_cons, Nat.succ_mul, Nat.add_comm]

/-- `encodeWord` is injective when `0 < k`. -/
theorem encodeWord_injective {α : Type*} {k : ℕ} (hk : 0 < k) (enc : α ↪ (Fin k → Bool)) :
    Function.Injective (encodeWord enc) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b vs =>
      have hlen := congrArg List.length h
      simp [encodeWord_length] at hlen
      omega
  | cons a us ih =>
    cases v with
    | nil =>
      have hlen := congrArg List.length h
      simp [encodeWord_length] at hlen
      omega
    | cons b vs =>
      simp only [encodeWord, List.flatMap_cons] at h
      have htake := congrArg (List.take k) h
      have hdrop := congrArg (List.drop k) h
      simp only [List.take_left' (List.length_ofFn (f := enc a)),
        List.take_left' (List.length_ofFn (f := enc b)),
        List.drop_left' (List.length_ofFn (f := enc a)),
        List.drop_left' (List.length_ofFn (f := enc b))] at htake hdrop
      have hab : a = b := enc.injective (List.ofFn_injective htake)
      rw [hab, ih hdrop]

/-- The binary language obtained by encoding all words of `L` with `enc`. -/
def encodeLang {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool)) (L : _root_.Language α) :
    _root_.Language Bool :=
  encodeWord enc '' (L : Set (List α))

/-- Membership characterization for `encodeLang`. -/
theorem mem_encodeLang_iff {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool))
    (L : _root_.Language α) (bs : List Bool) :
    bs ∈ encodeLang enc L ↔ ∃ w ∈ L, encodeWord enc w = bs :=
  Iff.rfl

/-- A language `L` over a finite alphabet `α` lies in `AC^0` iff its fixed-length binary encoding
belongs to `Cslib.Circuits.Boolean.AC0` (`main.tex` §3.1, §3.4). -/
def InAC0 {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (enc : α ↪ (Fin k → Bool)),
    encodeLang enc L ∈ Cslib.Circuits.Boolean.AC0

/-- Characterization of `InAC0`. -/
theorem inAC0_iff {α : Type*} {L : _root_.Language α} :
    InAC0 L ↔
      ∃ (k : ℕ) (_ : 0 < k) (enc : α ↪ (Fin k → Bool)),
        encodeLang enc L ∈ Cslib.Circuits.Boolean.AC0 :=
  Iff.rfl

/-- Over `Bool`, membership in `Cslib.Circuits.Boolean.AC0` directly implies `InAC0`. -/
theorem inAC0_of_mem_AC0 {L : _root_.Language Bool} (hL : L ∈ Cslib.Circuits.Boolean.AC0) :
    InAC0 L := by
  let enc : Bool ↪ (Fin 1 → Bool) := ⟨fun b _ ↦ b, fun _ _ h ↦ congrFun h 0⟩
  have henc : ∀ w : List Bool, encodeWord enc w = w := by
    intro w
    induction w with
    | nil => rfl
    | cons a ws ih =>
      simp only [encodeWord, List.flatMap_cons, List.ofFn_succ, Fin.isValue,
        List.ofFn_zero, List.cons_append, List.nil_append, enc]
      exact congrArg (a :: ·) ih
  refine ⟨1, Nat.one_pos, enc, ?_⟩
  convert hL using 1
  ext w
  simp only [encodeLang]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ by rw [henc v] at hvw; exact hvw ▸ hv, fun hw ↦ ⟨w, hw, henc w⟩⟩

/-- Approximate majority promise specification (`main.tex` §3.1): a binary language `L` satisfies
`IsApproxMajority L` if for every nonempty binary word `w` of length `n`, `w ∈ L` whenever `w` has
at least `2n/3` ones (`true`), and `w ∉ L` whenever `w` has at most `n/3` ones (`true`). -/
def IsApproxMajority (L : _root_.Language Bool) : Prop :=
  ∀ w : List Bool, w ≠ [] →
    (2 * w.length ≤ 3 * w.count true → w ∈ L) ∧
    (3 * w.count true ≤ w.length → w ∉ L)

/-- Characterization of `IsApproxMajority`. -/
theorem isApproxMajority_iff {L : _root_.Language Bool} :
    IsApproxMajority L ↔
      ∀ w : List Bool, w ≠ [] →
        (2 * w.length ≤ 3 * w.count true → w ∈ L) ∧
        (3 * w.count true ≤ w.length → w ∉ L) :=
  Iff.rfl

end Papers.arxiv_2310_03817
