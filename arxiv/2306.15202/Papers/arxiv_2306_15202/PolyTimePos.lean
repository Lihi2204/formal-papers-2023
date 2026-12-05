module

public import Papers.arxiv_2306_15202.Encoding
public import Papers.arxiv_2306_15202.PositiveEmbedding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Positive-Fragment Embeddings for MIPC and FS

Computable fresh-variable positive-fragment embeddings `posEmbedMapMIPC` and `posEmbedMapFS`
using the exponentially-fresh variable `freshPow2Var φ = 2 ^ numBlocks (encodeIntModalFormula φ)`,
together with polynomial-time `ArrayMachine` (`ComputableInPolyTime`) stream implementations of
modal depth (`streamModalDepth`), bounded modal iterations (`diaLeStream`, `boxLeStream`), falsum
replacement (`substBotStream`), last-occurrence variable deduplication (`posEmbedF3Stream`), and the
full embeddings `posEmbedMapMIPC` and `posEmbedMapFS`.

Formalization for Mikhail Rybakov and Dmitry Shkatov,
*On algorithmic expressivity of finite-variable fragments of intuitionistic modal logics*
(`main.tex`, lines 246–275, `arXiv:2306.15202v1`, CC0 1.0).

## Main declarations

- **Fresh variable and positive embeddings**: `freshPow2Var`, `freshPow2Var_notMem_vars`,
  `freshPow2Var_notMem_varSet`, `posEmbedMapMIPC`, `posEmbedMapFS`, `isPositive_posEmbedMapMIPC`,
  `isPositive_posEmbedMapFS`, `mem_mipcLogic_iff_posEmbedMapMIPC`,
  `mem_fsLogic_iff_posEmbedMapFS`, `mem_mipcLogic_iff_posEmbedMapFS`.
- **Unary depth stack and polynomial-time modal depth**: `encodeUnaryNat`, `falseBefore`,
  `dropUnary`, `nthUnaryToken`, `depthStepAux`, `depthStep`, `streamModalDepth`,
  `streamModalDepth_encodeIntModalFormula`, `computableInPolyTime_streamModalDepth`.
- **Bounded modal prefixes**: `modalLeStream`, `diaLeStream`, `boxLeStream`,
  `diaLeStream_encodeIntModalFormula`, `boxLeStream_encodeIntModalFormula`,
  `computableInPolyTime_diaLeStream`, `computableInPolyTime_boxLeStream`.
- **Positive-fragment streams and polynomial-time theorems**: `substBotStream`, `varBlockLen`,
  `encodeVarSlice`, `sameVarBlock`, `isLastVarOcc`, `posEmbedF1Stream`..`posEmbedF4Stream`,
  `posEmbedMIPCStream`, `posEmbedFSStream`, `computableInPolyTime_posEmbedMapMIPC`,
  `computableInPolyTime_posEmbedMapFS`.

## Source correspondence

- `main.tex` (`\label{sec:embedding}`, lines 246–275):
  polynomial-time computability of the positive-fragment embedding maps
  $\varphi \mapsto e_{\mathbf{MIPC}}(\varphi)$ (`posEmbedMapMIPC`) and the repaired map
  $\varphi \mapsto e_{\mathbf{FS}}(\varphi)$ (`posEmbedMapFS`).

## Formalization Notes

- As documented in `PositiveEmbedding`, the unguarded positive embedding `posEmbedMapMIPC` is
  valid for $\mathbf{MIPC}$ (`mem_mipcLogic_iff_posEmbedMapMIPC`) while `posEmbedMapFS` adds the
  seriality conjunct $F_4$ (`posEmbedF4`) to hold simultaneously for both $\mathbf{FS}$ and
  $\mathbf{MIPC}$ (`mem_fsLogic_iff_posEmbedMapFS`, `mem_mipcLogic_iff_posEmbedMapFS`); both
  embeddings are polynomial-time computable (`computableInPolyTime_posEmbedMapMIPC`,
  `computableInPolyTime_posEmbedMapFS`).
-/

@[expose] public section

namespace Papers.arxiv_2306_15202

open Computability PaperLib.IntuitionisticModal

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-! ### Fresh variable choice and positive-fragment embedding maps -/

/-- Canonical fresh propositional variable `2 ^ numBlocks (encodeIntModalFormula φ)` guaranteed
not to occur in `φ`. -/
def freshPow2Var (φ : IntModalFormula ℕ) : ℕ := 2 ^ numBlocks (encodeIntModalFormula φ)
/-- Definitional unfolding lemma for `freshPow2Var`. -/
lemma freshPow2Var_def (φ : IntModalFormula ℕ) :
    freshPow2Var φ = 2 ^ numBlocks (encodeIntModalFormula φ) := rfl
/-- `freshPow2Var φ` does not belong to `φ.vars`. -/
theorem freshPow2Var_notMem_vars (φ : IntModalFormula ℕ) : freshPow2Var φ ∉ φ.vars :=
  pow_two_numBlocks_notMem_vars φ
/-- `freshPow2Var φ` does not belong to `φ.varSet`. -/
theorem freshPow2Var_notMem_varSet (φ : IntModalFormula ℕ) : freshPow2Var φ ∉ φ.varSet := by
  rw [freshPow2Var_def, ← IntModalFormula.mem_vars_iff]; exact pow_two_numBlocks_notMem_vars φ

/-- Computable positive-fragment embedding `posEmbedMIPC φ (freshPow2Var φ)` for $\mathbf{MIPC}$. -/
def posEmbedMapMIPC (φ : IntModalFormula ℕ) : IntModalFormula ℕ :=
  posEmbedMIPC φ (freshPow2Var φ)
/-- Definitional unfolding lemma for `posEmbedMapMIPC`. -/
lemma posEmbedMapMIPC_def (φ : IntModalFormula ℕ) :
    posEmbedMapMIPC φ = posEmbedMIPC φ (freshPow2Var φ) := rfl

/-- Computable repaired positive-fragment embedding `posEmbedFS φ (freshPow2Var φ)` for both
$\mathbf{FS}$ and $\mathbf{MIPC}$. -/
def posEmbedMapFS (φ : IntModalFormula ℕ) : IntModalFormula ℕ :=
  posEmbedFS φ (freshPow2Var φ)
/-- Definitional unfolding lemma for `posEmbedMapFS`. -/
lemma posEmbedMapFS_def (φ : IntModalFormula ℕ) :
    posEmbedMapFS φ = posEmbedFS φ (freshPow2Var φ) := rfl

/-- `posEmbedMapMIPC φ` is always a positive formula. -/
theorem isPositive_posEmbedMapMIPC (φ : IntModalFormula ℕ) : (posEmbedMapMIPC φ).IsPositive :=
  isPositive_posEmbedMIPC φ (freshPow2Var φ)
/-- `posEmbedMapFS φ` is always a positive formula. -/
theorem isPositive_posEmbedMapFS (φ : IntModalFormula ℕ) : (posEmbedMapFS φ).IsPositive :=
  isPositive_posEmbedFS φ (freshPow2Var φ)
/-- Validity preservation and reflection of `posEmbedMapMIPC` in $\mathbf{MIPC}$. -/
theorem mem_mipcLogic_iff_posEmbedMapMIPC (φ : IntModalFormula ℕ) :
    φ ∈ mipcLogic ℕ ↔ posEmbedMapMIPC φ ∈ mipcLogic ℕ :=
  mem_mipcLogic_iff_posEmbedMIPC (freshPow2Var_notMem_varSet φ)
/-- Validity preservation and reflection of `posEmbedMapFS` in $\mathbf{FS}$. -/
theorem mem_fsLogic_iff_posEmbedMapFS (φ : IntModalFormula ℕ) :
    φ ∈ fsLogic ℕ ↔ posEmbedMapFS φ ∈ fsLogic ℕ :=
  mem_fsLogic_iff_posEmbedFS (freshPow2Var_notMem_varSet φ)
/-- Validity preservation and reflection of `posEmbedMapFS` in $\mathbf{MIPC}$. -/
theorem mem_mipcLogic_iff_posEmbedMapFS (φ : IntModalFormula ℕ) :
    φ ∈ mipcLogic ℕ ↔ posEmbedMapFS φ ∈ mipcLogic ℕ :=
  mem_mipcLogic_iff_posEmbedFS (freshPow2Var_notMem_varSet φ)

/-! ### Block-list decomposition of `encodeIntModalFormula` -/

private lemma blockCode_ne_of_ne {i j : Fin 10} (h : i ≠ j) : blockCode i ≠ blockCode j :=
  fun heq ↦ h (blockCode_injective heq)

private lemma getD_append_left {α : Type*} {xs ys : List α} {i : ℕ} {d : α}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

private lemma getD_append_right {α : Type*} {xs ys : List α} {i : ℕ} {d : α}
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  by_cases hy : i - xs.length < ys.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getD_eq_getElem _ _ hy, List.getElem_append_right hi]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append]; omega),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hy)]

private def encodeVarBitsBlocks (p : ℕ) : List (List Bool) :=
  if p = 0 then [bit0Code] else p.bits.map fun b ↦ if b then bit1Code else bit0Code
private lemma encodeVarBitsBlocks_flatten (p : ℕ) :
    (encodeVarBitsBlocks p).flatten = encodeVarBits p := by
  by_cases hp : p = 0
  · subst hp; rfl
  · rw [encodeVarBitsBlocks, ite_eq_right_iff.mpr fun h ↦ absurd h hp, encodeVarBits_of_ne_zero hp]
    induction p.bits with | nil => rfl | cons _ _ ih => simp [ih]
private lemma encodeVarBitsBlocks_mem (p : ℕ) :
    ∀ b ∈ encodeVarBitsBlocks p, b = bit0Code ∨ b = bit1Code := by
  by_cases hp : p = 0
  · subst hp; simp [encodeVarBitsBlocks]
  · simp only [encodeVarBitsBlocks, ite_eq_right_iff.mpr fun h ↦ absurd h hp, List.mem_map]
    rintro _ ⟨bit, _, rfl⟩; cases bit <;> [left; right] <;> rfl
private lemma encodeVarBitsBlocks_len4 (p : ℕ) :
    ∀ b ∈ encodeVarBitsBlocks p, b.length = 4 := fun b hb ↦ by
  rcases encodeVarBitsBlocks_mem p b hb with rfl | rfl <;> rfl
private lemma length_encodeVarBitsBlocks (p : ℕ) :
    (encodeVarBitsBlocks p).length = (Nat.size p).max 1 := by
  by_cases hp : p = 0
  · subst hp; rfl
  · have hmax : (Nat.size p).max 1 = p.size :=
      Nat.max_eq_left (Nat.size_pos.mpr (Nat.pos_of_ne_zero hp))
    rw [encodeVarBitsBlocks, ite_eq_right_iff.mpr fun h ↦ absurd h hp, List.length_map, hmax,
      Nat.size_eq_bits_len]

private def formulaBlocks : IntModalFormula ℕ → List (List Bool)
  | .var p => [varHeadCode] ++ encodeVarBitsBlocks p ++ [varEndCode]
  | .bot => [botCode]
  | .and φ₁ φ₂ => [andCode] ++ formulaBlocks φ₁ ++ formulaBlocks φ₂
  | .or φ₁ φ₂ => [orCode] ++ formulaBlocks φ₁ ++ formulaBlocks φ₂
  | .imp φ₁ φ₂ => [impCode] ++ formulaBlocks φ₁ ++ formulaBlocks φ₂
  | .dia φ₁ => [diaCode] ++ formulaBlocks φ₁
  | .box φ₁ => [boxCode] ++ formulaBlocks φ₁
private lemma formulaBlocks_flatten (φ : IntModalFormula ℕ) :
    (formulaBlocks φ).flatten = encodeIntModalFormula φ := by
  induction φ <;> simp [formulaBlocks, encodeVar_def, encodeVarBitsBlocks_flatten, *]
private lemma formulaBlocks_len4 (φ : IntModalFormula ℕ) :
    ∀ b ∈ formulaBlocks φ, b.length = 4 := by
  induction φ with
  | var p => intro b hb; simp only [formulaBlocks, List.mem_append, List.mem_singleton] at hb
             rcases hb with (rfl | hb) | rfl; exacts [rfl, encodeVarBitsBlocks_len4 p b hb, rfl]
  | bot => simp [formulaBlocks]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro b hb; simp only [formulaBlocks, List.mem_append, List.mem_singleton] at hb
    rcases hb with (rfl | h) | h; exacts [rfl, ih₁ b h, ih₂ b h]
  | dia _ ih | box _ ih =>
    intro b hb; simp only [formulaBlocks, List.mem_append, List.mem_singleton] at hb
    rcases hb with (rfl | h); exacts [rfl, ih b h]
private lemma length_flatten_of_len4 {bs : List (List Bool)} (hbs : ∀ b ∈ bs, b.length = 4) :
    bs.flatten.length = 4 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hb := hbs b List.mem_cons_self
    have htl := ih fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    simp only [List.flatten_cons, List.length_append, List.length_cons, hb, htl]; omega
private lemma numBlocks_formulaBlocks (φ : IntModalFormula ℕ) :
    numBlocks (encodeIntModalFormula φ) = (formulaBlocks φ).length := by
  rw [← formulaBlocks_flatten φ, numBlocks_def, length_flatten_of_len4 (formulaBlocks_len4 φ)]
  omega
private lemma blockAt_cons_succ {b L : List Bool} (hb : b.length = 4) (i : ℕ) :
    blockAt (b ++ L) (i + 1) = blockAt L i := by
  simp only [blockAt_def]; refine List.map_congr_left fun t _ ↦ ?_
  rw [getD_append_right (by omega), hb]; congr 1; omega

private lemma blockEqCode_cons_succ {b L c : List Bool} (hb : b.length = 4) (i : ℕ) :
    blockEqCode (b ++ L) (i + 1) c = blockEqCode L i c := by
  have hlen : decide (4 * (i + 1) + 4 ≤ 4 + L.length) = decide (4 * i + 4 ≤ L.length) :=
    decide_eq_decide.mpr (by omega)
  have hall : ((List.range 4).all fun t ↦
      (b ++ L).getD (4 * (i + 1) + t) false == c.getD t false) =
      ((List.range 4).all fun t ↦ L.getD (4 * i + t) false == c.getD t false) :=
    List.all_congr rfl fun t ↦ by
      rw [getD_append_right (by omega), hb, show 4 * (i + 1) + t - 4 = 4 * i + t by omega]
  simp only [blockEqCode_def, List.length_append, hb, hlen, hall]

private lemma blockEqCode_flatten_of_len4 {bs : List (List Bool)} (hbs : ∀ b ∈ bs, b.length = 4)
    {c : List Bool} (hc : c.length = 4) (i : ℕ) :
    blockEqCode bs.flatten i c = decide (i < bs.length ∧ bs.getD i [] = c) := by
  induction bs generalizing i with
  | nil => simp [blockEqCode_def]
  | cons b tl ih =>
    have hb := hbs b List.mem_cons_self
    cases i with
    | zero =>
      have h0 := blockEqCode_append_eq (A := []) (B := b) (C := tl.flatten) (c := c)
        (show ([] : List Bool).length = 4 * 0 by rfl) hb hc
      simp only [List.nil_append] at h0; rw [List.flatten_cons, h0]; simp
    | succ _ => rw [List.flatten_cons, blockEqCode_cons_succ hb,
        ih fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)]; simp

/-! ### Unary depth stack and polynomial-time `streamModalDepth` -/

/-- Unary token representation of `d : ℕ` as `d` `true` bits terminated by a single `false`. -/
def encodeUnaryNat (d : ℕ) : List Bool := List.replicate d true ++ [false]
/-- Definitional unfolding lemma for `encodeUnaryNat`. -/
lemma encodeUnaryNat_def (d : ℕ) : encodeUnaryNat d = List.replicate d true ++ [false] := rfl
@[simp, grind =] lemma length_encodeUnaryNat (d : ℕ) : (encodeUnaryNat d).length = d + 1 := by
  simp [encodeUnaryNat_def]

private def encodeDepthStack (ds : List ℕ) : List Bool := ds.flatMap encodeUnaryNat
private lemma length_encodeDepthStack (ds : List ℕ) :
    (encodeDepthStack ds).length = (ds.map (fun d ↦ d + 1)).sum := by
  induction ds with | nil => rfl | cons d tl ih =>
    simp only [encodeDepthStack, List.flatMap_cons, List.length_append, length_encodeUnaryNat,
      List.map_cons, List.sum_cons] at ih ⊢; omega
/-- Computing `encodeUnaryNat` from unary `ℕ` is polynomial-time computable. -/
theorem computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat :=
  ((((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
    computableInPolyTime_list_replicate).prodMk (pconst [false])).comp
    computableInPolyTime_list_append |>.of_eq fun _ ↦ rfl
private lemma getD_encodeUnaryNat_lt {d p : ℕ} (hp : p < d) :
    (encodeUnaryNat d).getD p false = true := by
  rw [encodeUnaryNat_def, getD_append_left (by simp [hp]),
    List.getD_eq_getElem _ _ (by simp [hp])]; simp
/-- Number of `false` delimiter bits occurring strictly before bit position `p` in `st`. -/
def falseBefore (st : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(st.getD q false)).length
/-- Definitional unfolding lemma for `falseBefore`. -/
lemma falseBefore_def (st : List Bool) (p : ℕ) :
    falseBefore st p = ((List.range p).filter fun q ↦ !(st.getD q false)).length := rfl
private lemma getD_encodeUnaryNat_add (d : ℕ) (rest : List Bool) (r : ℕ) :
    (encodeUnaryNat d ++ rest).getD (d + 1 + r) false = rest.getD r false := by
  rw [getD_append_right (by rw [length_encodeUnaryNat]; omega), length_encodeUnaryNat]; simp
private lemma falseBefore_encodeUnaryNat_le {d : ℕ} {rest : List Bool} {p : ℕ} (hp : p ≤ d) :
    falseBefore (encodeUnaryNat d ++ rest) p = 0 := by
  rw [falseBefore_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq; have hqd := Nat.lt_of_lt_of_le (List.mem_range.mp hq) hp
  rw [getD_append_left (by rw [length_encodeUnaryNat]; omega), getD_encodeUnaryNat_lt hqd]; simp
private lemma falseBefore_encodeUnaryNat_add (d : ℕ) (rest : List Bool) (r : ℕ) :
    falseBefore (encodeUnaryNat d ++ rest) (d + 1 + r) = 1 + falseBefore rest r := by
  induction r with
  | zero =>
    have hpre : ((List.range d).filter fun q ↦
        !((encodeUnaryNat d ++ rest).getD q false)).length = 0 := by
      simpa [falseBefore_def] using falseBefore_encodeUnaryNat_le (d := d) (rest := rest) le_rfl
    have hget : (encodeUnaryNat d ++ rest).getD d false = false := by
      rw [getD_append_left (by rw [length_encodeUnaryNat]; omega), encodeUnaryNat_def,
        getD_append_right (by simp)]; simp
    simp only [Nat.add_zero, falseBefore_def, List.range_succ, List.filter_append,
      List.length_append, hpre, List.filter_cons, List.filter_nil, hget, Bool.not_false,
      ↓reduceIte, List.length_cons, List.length_nil, List.range_zero]
  | succ r ih =>
    rw [show d + 1 + (r + 1) = (d + 1 + r) + 1 by omega, falseBefore_def, falseBefore_def,
      List.range_succ, List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append, show ((List.range (d + 1 + r)).filter fun q ↦
        !((encodeUnaryNat d ++ rest).getD q false)).length = 1 + falseBefore rest r from ih,
      List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil,
      getD_encodeUnaryNat_add, falseBefore_def]
    cases rest.getD r false
    · simp; omega
    · simp
/-- Computing `falseBefore st p` in unary is polynomial-time computable. -/
theorem computableInPolyTime_falseBefore :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ falseBefore p.1 p.2) :=
  psnd.count_lt ((computableInPolyTime_list_getD (pfst.comp pfst) psnd).not)

/-- Drops the first `k` unary tokens (each ending in `false`) from an encoded depth stack `st`. -/
def dropUnary (k : ℕ) (st : List Bool) : List Bool :=
  (List.range st.length).flatMap fun p ↦ if k ≤ falseBefore st p then [st.getD p false] else []
/-- Definitional unfolding lemma for `dropUnary`. -/
lemma dropUnary_def (k : ℕ) (st : List Bool) : dropUnary k st =
    (List.range st.length).flatMap fun p ↦
      if k ≤ falseBefore st p then [st.getD p false] else [] := rfl
private lemma dropUnary_zero (st : List Bool) : dropUnary 0 st = st := by
  have hflat : ∀ (l : List ℕ) (g : ℕ → Bool), (l.flatMap fun q ↦ [g q]) = l.map g := fun l g ↦ by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [dropUnary_def]; simp only [Nat.zero_le, ↓reduceIte, hflat]
  refine List.ext_getElem (by simp) fun p hp _ ↦ ?_
  have hp' : p < st.length := by simpa using hp
  simp only [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem st false hp'
private lemma dropUnary_succ_encodeUnaryNat (k d : ℕ) (rest : List Bool) :
    dropUnary (k + 1) (encodeUnaryNat d ++ rest) = dropUnary k rest := by
  rw [dropUnary_def, dropUnary_def, List.length_append, length_encodeUnaryNat, List.range_add,
    List.flatMap_append, List.flatMap_map]
  rw [List.flatMap_eq_nil_iff.mpr (fun p hp ↦ by
    rw [falseBefore_encodeUnaryNat_le (Nat.lt_succ_iff.mp (List.mem_range.mp hp))]; simp),
    List.nil_append]
  congr 1; funext r; rw [falseBefore_encodeUnaryNat_add, getD_encodeUnaryNat_add]
  simp [show k + 1 ≤ 1 + falseBefore rest r ↔ k ≤ falseBefore rest r by omega]
private lemma dropUnary_encodeDepthStack (k : ℕ) (ds : List ℕ) :
    dropUnary k (encodeDepthStack ds) = encodeDepthStack (ds.drop k) := by
  induction k generalizing ds with
  | zero => exact dropUnary_zero (encodeDepthStack ds)
  | succ k ih => cases ds with
    | nil => simp [dropUnary_def, encodeDepthStack]
    | cons d tl => rw [show encodeDepthStack (d :: tl) = encodeUnaryNat d ++ encodeDepthStack tl
        from rfl, dropUnary_succ_encodeUnaryNat, List.drop_succ_cons]; exact ih tl
private lemma computableInPolyTime_dropUnary (k : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (dropUnary k) :=
  ((computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool
    (ComputableInPolyTime.ite
      (((pconst k).prodMk computableInPolyTime_falseBefore).comp computableInPolyTime_le_unary)
      ((computableInPolyTime_list_getD pfst psnd).comp computableInPolyTime_list_encodeBool_to_list)
      (pconst ([] : List Bool)))).of_eq fun L ↦ by simp [dropUnary_def]

/-- Reads the `idx`-th unary token (number of `true` bits with `falseBefore st p = idx`) from an
encoded depth stack `st`, defaulting to `0` if `idx` is out of range. -/
def nthUnaryToken (st : List Bool) (idx : ℕ) : ℕ :=
  ((List.range st.length).filter fun p ↦
    decide (falseBefore st p = idx) && st.getD p false).length
/-- Definitional unfolding lemma for `nthUnaryToken`. -/
lemma nthUnaryToken_def (st : List Bool) (idx : ℕ) :
    nthUnaryToken st idx =
      ((List.range st.length).filter fun p ↦
        decide (falseBefore st p = idx) && st.getD p false).length := rfl

/-- Reading token `0` from `encodeUnaryNat d ++ rest` returns `d`. -/
theorem nthUnaryToken_encodeUnaryNat_zero (d : ℕ) (rest : List Bool) :
    nthUnaryToken (encodeUnaryNat d ++ rest) 0 = d := by
  rw [nthUnaryToken_def, List.length_append, length_encodeUnaryNat,
    show d + 1 + rest.length = d + (1 + rest.length) by omega, List.range_add,
    List.filter_append, List.length_append]
  have hd : ((List.range d).filter fun p ↦ decide (falseBefore (encodeUnaryNat d ++ rest) p = 0)
      && (encodeUnaryNat d ++ rest).getD p false).length = d := by
    rw [List.filter_eq_self.mpr (fun p hp ↦ by
      have hpd := List.mem_range.mp hp
      rw [falseBefore_encodeUnaryNat_le hpd.le,
        getD_append_left (by rw [length_encodeUnaryNat]; omega), getD_encodeUnaryNat_lt hpd]; rfl),
      List.length_range]
  have htail : (((List.range (1 + rest.length)).map (d + ·)).filter fun p ↦
      decide (falseBefore (encodeUnaryNat d ++ rest) p = 0) &&
        (encodeUnaryNat d ++ rest).getD p false).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp; rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
    cases t with
    | zero => rw [Nat.add_zero, getD_append_left (by rw [length_encodeUnaryNat]; omega),
        encodeUnaryNat_def, getD_append_right (by simp)]; simp
    | succ r => rw [show d + (r + 1) = d + 1 + r by omega, falseBefore_encodeUnaryNat_add]; simp
  rw [hd, htail, Nat.add_zero]

/-- Reading token `idx + 1` from `encodeUnaryNat d ++ rest` shifts to `nthUnaryToken rest idx`. -/
theorem nthUnaryToken_encodeUnaryNat_succ (d : ℕ) (rest : List Bool) (idx : ℕ) :
    nthUnaryToken (encodeUnaryNat d ++ rest) (idx + 1) = nthUnaryToken rest idx := by
  rw [nthUnaryToken_def, nthUnaryToken_def, List.length_append, length_encodeUnaryNat,
    List.range_add, List.filter_append, List.length_append]
  have hzero : ((List.range (d + 1)).filter fun p ↦
      decide (falseBefore (encodeUnaryNat d ++ rest) p = idx + 1) &&
        (encodeUnaryNat d ++ rest).getD p false).length = 0 :=
    List.length_eq_zero_iff.mpr <| List.filter_eq_nil_iff.mpr fun p hp ↦ by
      simp [falseBefore_encodeUnaryNat_le (Nat.lt_succ_iff.mp (List.mem_range.mp hp))]
  rw [hzero, Nat.zero_add, List.filter_map, List.length_map]
  congr 1; refine List.filter_congr fun r _ ↦ ?_
  change (decide (falseBefore (encodeUnaryNat d ++ rest) (d + 1 + r) = idx + 1) &&
      (encodeUnaryNat d ++ rest).getD (d + 1 + r) false) =
    (decide (falseBefore rest r = idx) && rest.getD r false)
  rw [falseBefore_encodeUnaryNat_add, getD_encodeUnaryNat_add]
  simp [show 1 + falseBefore rest r = idx + 1 ↔ falseBefore rest r = idx by omega]

private lemma nthUnaryToken_encodeDepthStack (ds : List ℕ) (idx : ℕ) :
    nthUnaryToken (encodeDepthStack ds) idx = ds.getD idx 0 := by
  induction idx generalizing ds with
  | zero => cases ds with
    | nil => simp [nthUnaryToken_def, encodeDepthStack]
    | cons _ _ => rw [show encodeDepthStack (_ :: _) = encodeUnaryNat _ ++ encodeDepthStack _
        from rfl, nthUnaryToken_encodeUnaryNat_zero]; rfl
  | succ idx ih => cases ds with
    | nil => simp [nthUnaryToken_def, encodeDepthStack]
    | cons _ tl => rw [show encodeDepthStack (_ :: tl) = encodeUnaryNat _ ++ encodeDepthStack tl
        from rfl, nthUnaryToken_encodeUnaryNat_succ]; exact ih tl

private lemma computableInPolyTime_nthUnaryToken (idx : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun st ↦ nthUnaryToken st idx) :=
  ((computableInPolyTime_length (id : List Bool → List Bool)).count_lt
    (((computableInPolyTime_falseBefore.prodMk (pconst idx)).comp
      computableInPolyTime_eq_unary).and (computableInPolyTime_list_getD pfst psnd))).of_eq
    fun _ ↦ rfl

/-- Single right-to-left Polish scan step updating the encoded unary depth stack at block index
`i` of `L`. -/
def depthStepAux (L : List Bool) (i : ℕ) (st : List Bool) : List Bool :=
  if blockEqCode L i botCode || blockEqCode L i varEndCode then false :: st
  else if blockEqCode L i diaCode || blockEqCode L i boxCode then
    encodeUnaryNat (nthUnaryToken st 0 + 1) ++ dropUnary 1 st
  else if blockEqCode L i andCode || blockEqCode L i orCode || blockEqCode L i impCode then
    encodeUnaryNat (max (nthUnaryToken st 0) (nthUnaryToken st 1)) ++ dropUnary 2 st
  else st

/-- Definitional unfolding lemma for `depthStepAux`. -/
lemma depthStepAux_def (L : List Bool) (i : ℕ) (st : List Bool) :
    depthStepAux L i st =
      (if blockEqCode L i botCode || blockEqCode L i varEndCode then false :: st
      else if blockEqCode L i diaCode || blockEqCode L i boxCode then
        encodeUnaryNat (nthUnaryToken st 0 + 1) ++ dropUnary 1 st
      else if blockEqCode L i andCode || blockEqCode L i orCode || blockEqCode L i impCode then
        encodeUnaryNat (max (nthUnaryToken st 0) (nthUnaryToken st 1)) ++ dropUnary 2 st
      else st) := rfl

/-- Bounded-iteration step function scanning `L` from right to left (`i = numBlocks L - (k + 1)`).
-/
def depthStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  depthStepAux p.1.1 (numBlocks p.1.1 - (p.1.2 + 1)) p.2
/-- Definitional unfolding lemma for `depthStep`. -/
lemma depthStep_def (p : (List Bool × ℕ) × List Bool) :
    depthStep p = depthStepAux p.1.1 (numBlocks p.1.1 - (p.1.2 + 1)) p.2 := rfl

private lemma computableInPolyTime_max_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ max p.1 p.2) :=
  (ComputableInPolyTime.ite computableInPolyTime_le_unary psnd pfst).of_eq fun ⟨a, b⟩ ↦ by
    by_cases h : a ≤ b
    · simp [h]
    · simp [h]; omega

private lemma computableInPolyTime_depthStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool)) (id : List Bool → List Bool) depthStep := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  let hL : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1) :=
    pfst.comp pfst
  let hst : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  let app := computableInPolyTime_list_append
  have hi := ((hL.comp computableInPolyTime_numBlocks).prodMk
    ((pfst.comp psnd).comp computableInPolyTime_succ_unary)).comp computableInPolyTime_sub_unary
  have hEq (c : List Bool) := (hL.prodMk hi).comp (computableInPolyTime_blockEqCode c)
  have hTok0 := hst.comp (computableInPolyTime_nthUnaryToken 0)
  have hTok1 := hst.comp (computableInPolyTime_nthUnaryToken 1)
  have hbLeaf := ((pconst false).prodMk hst).comp computableInPolyTime_list_cons
  have hbUn := (((hTok0.comp computableInPolyTime_succ_unary).comp
    computableInPolyTime_encodeUnaryNat).prodMk (hst.comp (computableInPolyTime_dropUnary 1))).comp
    app
  have hbBin := ((((hTok0.prodMk hTok1).comp computableInPolyTime_max_unary).comp
    computableInPolyTime_encodeUnaryNat).prodMk (hst.comp (computableInPolyTime_dropUnary 2))).comp
    app
  exact (ComputableInPolyTime.ite ((hEq botCode).or (hEq varEndCode)) hbLeaf
    (ComputableInPolyTime.ite ((hEq diaCode).or (hEq boxCode)) hbUn
      (ComputableInPolyTime.ite (((hEq andCode).or (hEq orCode)).or (hEq impCode)) hbBin
        hst))).of_eq fun _ ↦ rfl

private def depthListStep (L : List Bool) (i : ℕ) (ds : List ℕ) : List ℕ :=
  if blockEqCode L i botCode || blockEqCode L i varEndCode then 0 :: ds
  else if blockEqCode L i diaCode || blockEqCode L i boxCode then (ds.getD 0 0 + 1) :: ds.drop 1
  else if blockEqCode L i andCode || blockEqCode L i orCode || blockEqCode L i impCode then
    max (ds.getD 0 0) (ds.getD 1 0) :: ds.drop 2
  else ds

private lemma depthStepAux_encodeDepthStack (L : List Bool) (i : ℕ) (ds : List ℕ) :
    depthStepAux L i (encodeDepthStack ds) = encodeDepthStack (depthListStep L i ds) := by
  rw [depthStepAux_def, depthListStep]; split_ifs
  · rfl
  · rw [nthUnaryToken_encodeDepthStack, dropUnary_encodeDepthStack]; rfl
  · rw [nthUnaryToken_encodeDepthStack, nthUnaryToken_encodeDepthStack, dropUnary_encodeDepthStack]
    rfl
  · rfl

private def depthFoldFrom (L : List Bool) (topBlock : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | len + 1, ds => depthListStep L (topBlock - (len + 1)) (depthFoldFrom L topBlock len ds)

private lemma iterUnary_depthStep_eq (L : List Bool) (j : ℕ) :
    iterUnary depthStep (fun _ ↦ []) L j =
      encodeDepthStack (depthFoldFrom L (numBlocks L) j []) := by
  induction j with
  | zero => simp [depthFoldFrom, encodeDepthStack]
  | succ j ih => rw [iterUnary_succ, depthStep_def, ih, depthStepAux_encodeDepthStack]; rfl

private lemma getD_le_of_forall_le {ds : List ℕ} {B : ℕ} (h : ∀ d ∈ ds, d ≤ B) (idx : ℕ) :
    ds.getD idx 0 ≤ B := by
  by_cases hidx : idx < ds.length
  · rw [List.getD_eq_getElem ds 0 hidx]; exact h ds[idx] (List.getElem_mem hidx)
  · rw [List.getD_eq_default ds 0 (Nat.le_of_not_lt hidx)]; exact Nat.zero_le B

private lemma depthFoldFrom_bounds (L : List Bool) (topBlock j : ℕ) :
    (depthFoldFrom L topBlock j []).length ≤ j ∧
      ∀ d ∈ depthFoldFrom L topBlock j [], d ≤ j := by
  induction j with
  | zero => simp [depthFoldFrom]
  | succ j ih =>
    rcases ih with ⟨hlen, hmem⟩; rw [depthFoldFrom, depthListStep]; split_ifs
    · exact ⟨by simp [hlen], fun d hd ↦ (List.mem_cons.mp hd).elim
        (fun h ↦ h ▸ Nat.zero_le _) fun h ↦ (hmem d h).trans (Nat.le_succ j)⟩
    · refine ⟨?_, fun d hd ↦ (List.mem_cons.mp hd).elim
        (fun h ↦ h ▸ Nat.add_le_add_right (getD_le_of_forall_le hmem 0) 1)
        fun h ↦ (hmem d (List.mem_of_mem_drop h)).trans (Nat.le_succ j)⟩
      cases hds : depthFoldFrom L topBlock j []
      · simp
      · simp only [hds, List.length_cons] at hlen; simp only [List.drop_succ_cons, List.drop_zero,
          List.length_cons]; omega
    · refine ⟨?_, fun d hd ↦ (List.mem_cons.mp hd).elim
        (fun h ↦ h ▸ (max_le (getD_le_of_forall_le hmem 0)
          (getD_le_of_forall_le hmem 1)).trans (Nat.le_succ j))
        fun h ↦ (hmem d (List.mem_of_mem_drop h)).trans (Nat.le_succ j)⟩
      cases hds : depthFoldFrom L topBlock j [] with
      | nil => simp
      | cons _ tl => cases tl with | nil => simp | cons _ _ =>
          simp only [hds, List.length_cons] at hlen; simp only [List.drop_succ_cons,
            List.drop_zero, List.length_cons]; omega
    · exact ⟨hlen.trans (Nat.le_succ j), fun d hd ↦ (hmem d hd).trans (Nat.le_succ j)⟩

private lemma sum_map_add_one_le {ds : List ℕ} {B : ℕ} (h : ∀ d ∈ ds, d ≤ B) :
    (ds.map (fun d ↦ d + 1)).sum ≤ ds.length * (B + 1) := by
  induction ds with | nil => simp | cons d tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hd := h d List.mem_cons_self
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx); omega

/-- Polynomial-time stream algorithm computing `φ.modalDepth` from `encodeIntModalFormula φ` via
a right-to-left Polish scan with a unary depth stack. -/
def streamModalDepth (L : List Bool) : ℕ :=
  nthUnaryToken (iterUnary depthStep (fun _ ↦ []) L (numBlocks L)) 0
/-- Definitional unfolding lemma for `streamModalDepth`. -/
lemma streamModalDepth_def (L : List Bool) :
    streamModalDepth L = nthUnaryToken (iterUnary depthStep (fun _ ↦ []) L (numBlocks L)) 0 := rfl

private def depthBlockStep (b : List Bool) (ds : List ℕ) : List ℕ :=
  if b = botCode ∨ b = varEndCode then 0 :: ds
  else if b = diaCode ∨ b = boxCode then (ds.getD 0 0 + 1) :: ds.drop 1
  else if b = andCode ∨ b = orCode ∨ b = impCode then max (ds.getD 0 0) (ds.getD 1 0) :: ds.drop 2
  else ds

private lemma depthListStep_flatten {bs : List (List Bool)} (hbs : ∀ b ∈ bs, b.length = 4)
    {i : ℕ} (hi : i < bs.length) (ds : List ℕ) :
    depthListStep bs.flatten i ds = depthBlockStep (bs.getD i []) ds := by
  have heq (c : List Bool) (hc : c.length = 4) :
      blockEqCode bs.flatten i c = decide (bs.getD i [] = c) := by
    rw [blockEqCode_flatten_of_len4 hbs hc i]; simp [hi]
  rw [depthListStep, depthBlockStep, heq botCode length_botCode, heq varEndCode length_varEndCode,
    heq diaCode length_diaCode, heq boxCode length_boxCode, heq andCode length_andCode,
    heq orCode length_orCode, heq impCode length_impCode]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private lemma depthFoldFrom_flatten {bs : List (List Bool)} (hbs : ∀ b ∈ bs, b.length = 4)
    {j : ℕ} (hj : j ≤ bs.length) :
    depthFoldFrom bs.flatten bs.length j [] =
      (bs.drop (bs.length - j)).foldr depthBlockStep [] := by
  induction j with | zero => simp [depthFoldFrom] | succ j ih =>
    have hidx : bs.length - (j + 1) < bs.length := by omega
    rw [depthFoldFrom, depthListStep_flatten hbs hidx, ih (by omega),
      show bs.drop (bs.length - (j + 1)) =
        bs.getD (bs.length - (j + 1)) [] :: bs.drop (bs.length - j) by
        rw [List.drop_eq_getElem_cons hidx, List.getD_eq_getElem bs [] hidx,
          show bs.length - (j + 1) + 1 = bs.length - j by omega], List.foldr_cons]

private lemma foldr_depthBlockStep_bits (xs : List (List Bool))
    (hmem : ∀ b ∈ xs, b = bit0Code ∨ b = bit1Code) (ds : List ℕ) :
    xs.foldr depthBlockStep ds = ds := by
  induction xs generalizing ds with | nil => rfl | cons b tl ih =>
    rw [List.foldr_cons, ih (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)), depthBlockStep]
    rcases hmem b List.mem_cons_self with rfl | rfl <;> simp [← blockCode_eight,
      ← blockCode_nine, ← blockCode_zero, ← blockCode_seven, ← blockCode_four, ← blockCode_five,
      ← blockCode_one, ← blockCode_two, ← blockCode_three, blockCode_inj]

private lemma foldr_depthBlockStep_formulaBlocks (φ : IntModalFormula ℕ) :
    ∀ ds : List ℕ, (formulaBlocks φ).foldr depthBlockStep ds = φ.modalDepth :: ds := by
  have hstep (k : Fin 10) (ds : List ℕ) :
      depthBlockStep (blockCode k) ds = match k with
        | 0 | 7 => 0 :: ds | 4 | 5 => (ds.getD 0 0 + 1) :: ds.drop 1
        | 1 | 2 | 3 => max (ds.getD 0 0) (ds.getD 1 0) :: ds.drop 2 | 6 | 8 | 9 => ds := by
    rw [depthBlockStep, ← blockCode_zero, ← blockCode_seven, ← blockCode_four, ← blockCode_five,
      ← blockCode_one, ← blockCode_two, ← blockCode_three]; simp only [blockCode_inj]
    rcases k with ⟨k, hk⟩; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  induction φ with
  | var p => intro ds; simp only [formulaBlocks, List.foldr_append, List.foldr_cons, List.foldr_nil]
             rw [← blockCode_seven, hstep 7 ds,
               foldr_depthBlockStep_bits _ (encodeVarBitsBlocks_mem p),
               ← blockCode_six, hstep 6 (0 :: ds)]; rfl
  | bot => intro ds; simp only [formulaBlocks, List.foldr_cons, List.foldr_nil]
           rw [← blockCode_zero, hstep 0 ds]; rfl
  | and _ _ ih₁ ih₂ => intro ds; simp only [formulaBlocks, List.foldr_append, List.foldr_cons,
      List.foldr_nil]; rw [ih₂ ds, ih₁ _, ← blockCode_one, hstep 1 _]; rfl
  | or _ _ ih₁ ih₂ => intro ds; simp only [formulaBlocks, List.foldr_append, List.foldr_cons,
      List.foldr_nil]; rw [ih₂ ds, ih₁ _, ← blockCode_two, hstep 2 _]; rfl
  | imp _ _ ih₁ ih₂ => intro ds; simp only [formulaBlocks, List.foldr_append, List.foldr_cons,
      List.foldr_nil]; rw [ih₂ ds, ih₁ _, ← blockCode_three, hstep 3 _]; rfl
  | dia _ ih => intro ds; simp only [formulaBlocks, List.foldr_append, List.foldr_cons,
      List.foldr_nil]; rw [ih ds, ← blockCode_four, hstep 4 _]; rfl
  | box _ ih => intro ds; simp only [formulaBlocks, List.foldr_append, List.foldr_cons,
      List.foldr_nil]; rw [ih ds, ← blockCode_five, hstep 5 _]; rfl

/-- Correctness of `streamModalDepth` on encoded intuitionistic modal formulas. -/
@[simp, grind =]
theorem streamModalDepth_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    streamModalDepth (encodeIntModalFormula φ) = φ.modalDepth := by
  rw [streamModalDepth_def, iterUnary_depthStep_eq, numBlocks_formulaBlocks,
    ← formulaBlocks_flatten φ, depthFoldFrom_flatten (formulaBlocks_len4 φ) le_rfl, Nat.sub_self,
    List.drop_zero, foldr_depthBlockStep_formulaBlocks, nthUnaryToken_encodeDepthStack]; rfl

/-- Computing `streamModalDepth` from `L : List Bool` in unary is polynomial-time computable. -/
theorem computableInPolyTime_streamModalDepth :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit streamModalDepth := by
  let S : Polynomial ℕ :=
    Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X + Polynomial.C 1
  have hS : ∀ (L : List Bool) (j : ℕ), j ≤ numBlocks L →
      (iterUnary depthStep (fun _ ↦ []) L j).length ≤ S.eval L.length := by
    intro L j hj; rw [iterUnary_depthStep_eq, length_encodeDepthStack]
    obtain ⟨hlen, hmem⟩ := depthFoldFrom_bounds L (numBlocks L) j
    have hmul : (depthFoldFrom L (numBlocks L) j []).length * (j + 1) ≤ (j + 1) * (j + 1) :=
      Nat.mul_le_mul_right (j + 1) (hlen.trans (Nat.le_succ j))
    have hjL : j ≤ L.length := hj.trans (by rw [numBlocks_def]; exact Nat.div_le_self _ _)
    have hsq : (j + 1) * (j + 1) ≤ (L.length + 1) * (L.length + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hjL 1) (Nat.add_le_add_right hjL 1)
    have hpoly : (L.length + 1) * (L.length + 1) = S.eval L.length := by
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    exact (sum_map_add_one_le hmem).trans (hmul.trans (hsq.trans hpoly.le))
  exact (computableInPolyTime_numBlocks.iterate_unary (pconst []) computableInPolyTime_depthStep
    S hS |>.comp (computableInPolyTime_nthUnaryToken 0)).of_eq fun _ ↦ rfl

/-! ### Polynomial-time bounded modal prefix builders `diaLeStream` and `boxLeStream` -/

/-- Generic stream builder for bounded modal prefixes (`diaLeStream` and `boxLeStream`). -/
def modalLeStream (opCode modCode : List Bool) (m : ℕ) (encΨ : List Bool) : List Bool :=
  ((List.range m).flatMap fun k ↦
    opCode ++ ((List.range k).flatMap fun _ ↦ modCode) ++ encΨ) ++
    ((List.range m).flatMap fun _ ↦ modCode) ++ encΨ
/-- Definitional unfolding lemma for `modalLeStream`. -/
lemma modalLeStream_def (opCode modCode : List Bool) (m : ℕ) (encΨ : List Bool) :
    modalLeStream opCode modCode m encΨ =
      ((List.range m).flatMap fun k ↦
        opCode ++ ((List.range k).flatMap fun _ ↦ modCode) ++ encΨ) ++
        ((List.range m).flatMap fun _ ↦ modCode) ++ encΨ := rfl

/-- Stream builder computing `encodeIntModalFormula (diaLe m ψ)` from
`(m, encodeIntModalFormula ψ)`. -/
def diaLeStream (m : ℕ) (encΨ : List Bool) : List Bool := modalLeStream orCode diaCode m encΨ
/-- Definitional unfolding lemma for `diaLeStream`. -/
lemma diaLeStream_def (m : ℕ) (encΨ : List Bool) :
    diaLeStream m encΨ = modalLeStream orCode diaCode m encΨ := rfl

/-- Stream builder computing `encodeIntModalFormula (boxLe m ψ)` from
`(m, encodeIntModalFormula ψ)`. -/
def boxLeStream (m : ℕ) (encΨ : List Bool) : List Bool := modalLeStream andCode boxCode m encΨ
/-- Definitional unfolding lemma for `boxLeStream`. -/
lemma boxLeStream_def (m : ℕ) (encΨ : List Bool) :
    boxLeStream m encΨ = modalLeStream andCode boxCode m encΨ := rfl

private lemma modalLeStream_succ (opCode modCode : List Bool) (m : ℕ) (encΨ : List Bool) :
    modalLeStream opCode modCode (m + 1) encΨ =
      opCode ++ encΨ ++ modalLeStream opCode modCode m (modCode ++ encΨ) := by
  rw [modalLeStream_def, modalLeStream_def, List.range_succ_eq_map, List.flatMap_cons,
    List.range_zero, List.flatMap_nil, List.append_nil, List.flatMap_map]
  have hhead : (fun a ↦ opCode ++ ((List.range a.succ).flatMap fun _ ↦ modCode) ++ encΨ) =
      (fun k ↦ opCode ++ ((List.range k).flatMap fun _ ↦ modCode) ++ (modCode ++ encΨ)) := by
    funext k; rw [Nat.succ_eq_add_one, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]; simp only [← List.append_assoc]
  have hrep : (0 :: List.map Nat.succ (List.range m)).flatMap (fun _ ↦ modCode) =
      ((List.range m).flatMap fun _ ↦ modCode) ++ modCode := by
    rw [← List.range_succ_eq_map, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  change (opCode ++ encΨ ++ List.flatMap (fun a ↦ opCode ++ List.flatMap (fun _ ↦ modCode)
    (List.range a.succ) ++ encΨ) (List.range m)) ++ List.flatMap (fun _ ↦ modCode)
    (0 :: List.map Nat.succ (List.range m)) ++ encΨ = _
  rw [hhead, hrep]; simp only [List.append_assoc]

/-- `diaLeStream` computes the exact encoding of `IntModalFormula.diaLe`. -/
@[simp, grind =]
theorem diaLeStream_encodeIntModalFormula (m : ℕ) (ψ : IntModalFormula ℕ) :
    diaLeStream m (encodeIntModalFormula ψ) =
      encodeIntModalFormula (IntModalFormula.diaLe m ψ) := by
  induction m generalizing ψ with | zero => simp [diaLeStream_def, modalLeStream_def] | succ m ih =>
    rw [diaLeStream_def, modalLeStream_succ, IntModalFormula.diaLe_succ,
      encodeIntModalFormula_or, ← encodeIntModalFormula_dia ψ, ← diaLeStream_def, ih ψ.dia,
      List.append_assoc]

/-- `boxLeStream` computes the exact encoding of `IntModalFormula.boxLe`. -/
@[simp, grind =]
theorem boxLeStream_encodeIntModalFormula (m : ℕ) (ψ : IntModalFormula ℕ) :
    boxLeStream m (encodeIntModalFormula ψ) =
      encodeIntModalFormula (IntModalFormula.boxLe m ψ) := by
  induction m generalizing ψ with | zero => simp [boxLeStream_def, modalLeStream_def] | succ m ih =>
    rw [boxLeStream_def, modalLeStream_succ, IntModalFormula.boxLe_succ,
      encodeIntModalFormula_and, ← encodeIntModalFormula_box ψ, ← boxLeStream_def, ih ψ.box,
      List.append_assoc]

private lemma computableInPolyTime_modalLeStream (opCode modCode : List Bool) :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ modalLeStream opCode modCode p.1 p.2) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hrep : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ (List.range k).flatMap fun _ ↦ modCode) :=
    (computableInPolyTime_id unaryUnit).build_flatMap_bool (pconst modCode)
  have hterm : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (ℕ × List Bool) × ℕ ↦ opCode ++ ((List.range q.2).flatMap fun _ ↦ modCode) ++
        q.1.2) := ((((pconst opCode).prodMk (psnd.comp hrep)).comp
    computableInPolyTime_list_append).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_append
  exact ((pfst.build_flatMap_bool hterm).prodMk (((pfst.comp hrep).prodMk psnd).comp
    computableInPolyTime_list_append)).comp computableInPolyTime_list_append |>.of_eq
    fun ⟨_, _⟩ ↦ by simp [modalLeStream_def, List.append_assoc]

/-- `diaLeStream` is polynomial-time computable. -/
theorem computableInPolyTime_diaLeStream :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ diaLeStream p.1 p.2) :=
  (computableInPolyTime_modalLeStream orCode diaCode).of_eq fun _ ↦ rfl
/-- `boxLeStream` is polynomial-time computable. -/
theorem computableInPolyTime_boxLeStream :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ boxLeStream p.1 p.2) :=
  (computableInPolyTime_modalLeStream andCode boxCode).of_eq fun _ ↦ rfl

/-! ### Polynomial-time falsum replacement `substBotStream` -/

/-- Stream translation replacing every `botCode` block in `L` with `pow2BinaryBlocks (numBlocks L)`.
-/
def substBotStream (L : List Bool) : List Bool :=
  (List.range (numBlocks L)).flatMap fun i ↦
    if blockEqCode L i botCode then pow2BinaryBlocks (numBlocks L) else blockAt L i
/-- Definitional unfolding lemma for `substBotStream`. -/
lemma substBotStream_def (L : List Bool) :
    substBotStream L = (List.range (numBlocks L)).flatMap fun i ↦
      if blockEqCode L i botCode then pow2BinaryBlocks (numBlocks L) else blockAt L i := rfl

private lemma substBotStream_flatten (bs : List (List Bool)) (hbs : ∀ b ∈ bs, b.length = 4)
    (rep : List Bool) :
    (List.range bs.length).flatMap
      (fun i ↦ if blockEqCode bs.flatten i botCode then rep else blockAt bs.flatten i) =
      (bs.map fun b ↦ if b = botCode then rep else b).flatten := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hb := hbs b List.mem_cons_self
    have hbeq := blockEqCode_append_eq (A := []) (B := b) (C := tl.flatten) (c := botCode)
      (show ([] : List Bool).length = 4 * 0 by rfl) hb length_botCode
    have hbat := blockAt_append_eq (A := []) (B := b) (C := tl.flatten)
      (show ([] : List Bool).length = 4 * 0 by rfl) hb
    simp only [List.nil_append] at hbeq hbat
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.map_cons, List.flatten_cons, hbeq, hbat]
    simp only [decide_eq_true_eq]; congr 1
    simpa [Nat.succ_eq_add_one, blockEqCode_cons_succ hb, blockAt_cons_succ hb] using
      ih fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)

private lemma substBot_formulaBlocks (φ : IntModalFormula ℕ) (f : ℕ) :
    ((formulaBlocks φ).map fun b ↦ if b = botCode then encodeVar f else b).flatten =
      encodeIntModalFormula (φ.substBot f) := by
  have hne_map : ∀ (bs : List (List Bool)), (∀ b ∈ bs, b ≠ botCode) →
      (bs.map fun b ↦ if b = botCode then encodeVar f else b) = bs := fun bs h ↦ by
    induction bs with | nil => rfl | cons b tl ih =>
      simp [h b List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
  have hbin (op : List Bool) (hop : op ≠ botCode) (ψ₁ ψ₂ : IntModalFormula ℕ)
      (ih₁ : ((formulaBlocks ψ₁).map fun b ↦ if b = botCode then encodeVar f else b).flatten =
        encodeIntModalFormula (ψ₁.substBot f))
      (ih₂ : ((formulaBlocks ψ₂).map fun b ↦ if b = botCode then encodeVar f else b).flatten =
        encodeIntModalFormula (ψ₂.substBot f)) :
      (([op] ++ formulaBlocks ψ₁ ++ formulaBlocks ψ₂).map fun b ↦
        if b = botCode then encodeVar f else b).flatten =
        op ++ encodeIntModalFormula (ψ₁.substBot f) ++ encodeIntModalFormula (ψ₂.substBot f) := by
    simp [ih₁, ih₂, hop, List.append_assoc]
  have hun (op : List Bool) (hop : op ≠ botCode) (ψ : IntModalFormula ℕ)
      (ih : ((formulaBlocks ψ).map fun b ↦ if b = botCode then encodeVar f else b).flatten =
        encodeIntModalFormula (ψ.substBot f)) :
      (([op] ++ formulaBlocks ψ).map fun b ↦ if b = botCode then encodeVar f else b).flatten =
        op ++ encodeIntModalFormula (ψ.substBot f) := by simp [ih, hop]
  induction φ with
  | var p =>
    rw [hne_map _ (fun b hb ↦ by
      simp only [formulaBlocks, List.mem_append, List.mem_singleton] at hb
      rcases hb with (rfl | hb) | rfl
      · exact blockCode_ne_of_ne (i := 6) (j := 0) (by decide)
      · rcases encodeVarBitsBlocks_mem p b hb with rfl | rfl
        · exact blockCode_ne_of_ne (i := 8) (j := 0) (by decide)
        · exact blockCode_ne_of_ne (i := 9) (j := 0) (by decide)
      · exact blockCode_ne_of_ne (i := 7) (j := 0) (by decide)),
      formulaBlocks_flatten, IntModalFormula.substBot_var]
  | bot => simp [formulaBlocks]
  | and _ _ ih₁ ih₂ =>
    rw [IntModalFormula.substBot_and, encodeIntModalFormula_and]
    exact hbin andCode (blockCode_ne_of_ne (i := 1) (j := 0) (by decide)) _ _ ih₁ ih₂
  | or _ _ ih₁ ih₂ =>
    rw [IntModalFormula.substBot_or, encodeIntModalFormula_or]
    exact hbin orCode (blockCode_ne_of_ne (i := 2) (j := 0) (by decide)) _ _ ih₁ ih₂
  | imp _ _ ih₁ ih₂ =>
    rw [IntModalFormula.substBot_imp, encodeIntModalFormula_imp]
    exact hbin impCode (blockCode_ne_of_ne (i := 3) (j := 0) (by decide)) _ _ ih₁ ih₂
  | dia _ ih =>
    rw [IntModalFormula.substBot_dia, encodeIntModalFormula_dia]
    exact hun diaCode (blockCode_ne_of_ne (i := 4) (j := 0) (by decide)) _ ih
  | box _ ih =>
    rw [IntModalFormula.substBot_box, encodeIntModalFormula_box]
    exact hun boxCode (blockCode_ne_of_ne (i := 5) (j := 0) (by decide)) _ ih

/-- `substBotStream` computes the encoding of `φ.substBot (freshPow2Var φ)`. -/
@[simp, grind =]
theorem substBotStream_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    substBotStream (encodeIntModalFormula φ) =
      encodeIntModalFormula (φ.substBot (freshPow2Var φ)) := by
  rw [substBotStream_def, pow2BinaryBlocks_def, ← freshPow2Var_def, numBlocks_formulaBlocks,
    ← formulaBlocks_flatten φ, substBotStream_flatten (formulaBlocks φ) (formulaBlocks_len4 φ),
    substBot_formulaBlocks]

/-- `substBotStream` is polynomial-time computable. -/
theorem computableInPolyTime_substBotStream :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      substBotStream := by
  have hbody := ComputableInPolyTime.ite (computableInPolyTime_blockEqCode botCode)
    ((pfst.comp computableInPolyTime_numBlocks).comp computableInPolyTime_pow2BinaryBlocks)
    computableInPolyTime_blockAt
  exact (computableInPolyTime_numBlocks.build_flatMap_bool hbody).of_eq fun _ ↦ rfl

/-! ### Variable slice extraction, deduplication, and `posEmbedF3Stream` -/

/-- Number of 4-bit binary digit blocks in the variable encoding opening at block index `i`. -/
def varBlockLen (L : List Bool) (i : ℕ) : ℕ := varEndPos L i - (i + 1)
/-- Definitional unfolding lemma for `varBlockLen`. -/
lemma varBlockLen_def (L : List Bool) (i : ℕ) : varBlockLen L i = varEndPos L i - (i + 1) := rfl

/-- Extracts the full encoded variable block sequence `encodeVar p` starting at block `i`. -/
def encodeVarSlice (L : List Bool) (i : ℕ) : List Bool := blockSlice L i (varBlockLen L i + 2)
/-- Definitional unfolding lemma for `encodeVarSlice`. -/
lemma encodeVarSlice_def (L : List Bool) (i : ℕ) :
    encodeVarSlice L i = blockSlice L i (varBlockLen L i + 2) := rfl

/-- Decides whether block indices `i` and `j` both open identical encoded variable atoms. -/
def sameVarBlock (L : List Bool) (i j : ℕ) : Bool :=
  blockEqCode L i varHeadCode && blockEqCode L j varHeadCode &&
    decide (varBlockLen L i = varBlockLen L j) && blockSliceEq L (i + 1) (j + 1) (varBlockLen L i)
/-- Definitional unfolding lemma for `sameVarBlock`. -/
lemma sameVarBlock_def (L : List Bool) (i j : ℕ) :
    sameVarBlock L i j =
      (blockEqCode L i varHeadCode && blockEqCode L j varHeadCode &&
        decide (varBlockLen L i = varBlockLen L j) &&
        blockSliceEq L (i + 1) (j + 1) (varBlockLen L i)) := rfl

/-- Decides whether block index `i` is the rightmost (`List.dedup`) occurrence of its variable
atom in `L`. -/
def isLastVarOcc (L : List Bool) (i : ℕ) : Bool :=
  blockEqCode L i varHeadCode &&
    !((List.range (numBlocks L)).any fun j ↦ decide (i < j) && sameVarBlock L i j)
/-- Definitional unfolding lemma for `isLastVarOcc`. -/
lemma isLastVarOcc_def (L : List Bool) (i : ℕ) :
    isLastVarOcc L i =
      (blockEqCode L i varHeadCode &&
        !((List.range (numBlocks L)).any fun j ↦ decide (i < j) && sameVarBlock L i j)) := rfl

/-- Computing `varBlockLen L i` in unary is polynomial-time computable. -/
theorem computableInPolyTime_varBlockLen :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ varBlockLen p.1 p.2) :=
  ((computableInPolyTime_varEndPos.prodMk
    (psnd.comp computableInPolyTime_succ_unary)).comp
    computableInPolyTime_sub_unary).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_encodeVarSlice :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ encodeVarSlice p.1 p.2) :=
  ((pfst.prodMk (psnd.prodMk ((computableInPolyTime_varBlockLen.prodMk (pconst 2)).comp
    computableInPolyTime_add_unary))).comp computableInPolyTime_blockSlice).of_eq fun _ ↦ rfl

/-- Deciding `sameVarBlock L i j` is polynomial-time computable. -/
theorem computableInPolyTime_sameVarBlock :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ sameVarBlock p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit)
  let hL : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1) := pfst
  let hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.1) := psnd.comp pfst
  let hj : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2) := psnd.comp psnd
  have hli := (hL.prodMk hi).comp computableInPolyTime_varBlockLen
  have hlj := (hL.prodMk hj).comp computableInPolyTime_varBlockLen
  exact ((((hL.prodMk hi).comp (computableInPolyTime_blockEqCode varHeadCode)).and
    ((hL.prodMk hj).comp (computableInPolyTime_blockEqCode varHeadCode))).and
    ((hli.prodMk hlj).comp computableInPolyTime_eq_unary) |>.and
    ((hL.prodMk ((hi.comp computableInPolyTime_succ_unary).prodMk
      ((hj.comp computableInPolyTime_succ_unary).prodMk hli))).comp
      computableInPolyTime_blockSliceEq)).of_eq fun ⟨_, _, _⟩ ↦ rfl

/-- Deciding `isLastVarOcc L i` is polynomial-time computable. -/
theorem computableInPolyTime_isLastVarOcc :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ isLastVarOcc p.1 p.2) :=
  ((computableInPolyTime_blockEqCode varHeadCode).and
    ((pfst.comp computableInPolyTime_numBlocks).exists_lt
      ((((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_lt_unary).and
        (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
          computableInPolyTime_sameVarBlock))).not).of_eq fun ⟨_, _⟩ ↦ rfl

private def varOccs : IntModalFormula ℕ → ℕ → List (ℕ × ℕ)
  | .var p, a => [(a, p)]
  | .bot, _ => []
  | .and φ₁ φ₂, a | .or φ₁ φ₂, a | .imp φ₁ φ₂, a =>
    varOccs φ₁ (a + 1) ++ varOccs φ₂ (a + 1 + (formulaBlocks φ₁).length)
  | .dia φ₁, a | .box φ₁, a => varOccs φ₁ (a + 1)

private lemma varOccs_map_snd (φ : IntModalFormula ℕ) :
    ∀ a : ℕ, (varOccs φ a).map Prod.snd = φ.varList := by
  induction φ with
  | var _ | bot => intro _; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => intro a; simp [varOccs, ih₁, ih₂]
  | dia _ ih | box _ ih => intro a; simp [varOccs, ih]

private lemma varOccs_bounds (φ : IntModalFormula ℕ) :
    ∀ {a i p : ℕ}, (i, p) ∈ varOccs φ a →
      a ≤ i ∧ i + 1 + (Nat.size p).max 1 + 1 ≤ a + (formulaBlocks φ).length := by
  induction φ with
  | var q => intro a i p h; simp only [varOccs, List.mem_singleton, Prod.mk.injEq] at h
             rcases h with ⟨rfl, rfl⟩
             simp only [formulaBlocks, List.length_append, List.length_singleton,
               length_encodeVarBitsBlocks]; omega
  | bot => intro _ _ _ h; simp [varOccs] at h
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    intro a i p h; rcases List.mem_append.mp h with h₁ | h₂
    · have := ih₁ h₁; simp only [formulaBlocks, List.length_append, List.length_singleton]; omega
    · have := ih₂ h₂; simp only [formulaBlocks, List.length_append, List.length_singleton]; omega
  | dia φ₁ ih | box φ₁ ih =>
    intro a i p h; have := ih h
    simp only [formulaBlocks, List.length_append, List.length_singleton]; omega

private lemma varOccs_pairwise_lt (φ : IntModalFormula ℕ) :
    ∀ a : ℕ, ((varOccs φ a).map Prod.fst).Pairwise (· < ·) := by
  induction φ with
  | var _ | bot => intro _; simp [varOccs]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    intro a; simp only [varOccs, List.map_append, List.pairwise_append]
    refine ⟨ih₁ _, ih₂ _, fun i₁ hi₁ i₂ hi₂ ↦ ?_⟩
    rcases List.mem_map.mp hi₁ with ⟨⟨x₁, p₁⟩, hx₁, rfl⟩
    rcases List.mem_map.mp hi₂ with ⟨⟨x₂, p₂⟩, hx₂, rfl⟩
    have h1 := (varOccs_bounds φ₁ hx₁).2; have h2 := (varOccs_bounds φ₂ hx₂).1; omega
  | dia φ₁ ih | box φ₁ ih => intro a; exact ih (a + 1)

private def DecompInv (φ : IntModalFormula ℕ) : Prop :=
  ∀ {a i p : ℕ}, (i, p) ∈ varOccs φ a →
    ∃ pre suf : List (List Bool), pre.length = i - a ∧
      formulaBlocks φ = pre ++ formulaBlocks (.var p) ++ suf

private lemma decompInv_bin {op : List Bool} {φ₁ φ₂ : IntModalFormula ℕ} {a i p : ℕ}
    (hmem : (i, p) ∈ varOccs φ₁ (a + 1) ∨
      (i, p) ∈ varOccs φ₂ (a + 1 + (formulaBlocks φ₁).length))
    (ih₁ : DecompInv φ₁) (ih₂ : DecompInv φ₂) :
    ∃ pre suf : List (List Bool), pre.length = i - a ∧
      [op] ++ formulaBlocks φ₁ ++ formulaBlocks φ₂ = pre ++ formulaBlocks (.var p) ++ suf := by
  rcases hmem with h₁ | h₂
  · obtain ⟨pre, suf, hpre, heq⟩ := ih₁ h₁; have hia := (varOccs_bounds φ₁ h₁).1
    refine ⟨[op] ++ pre, suf ++ formulaBlocks φ₂, by simp [hpre]; omega, ?_⟩
    rw [heq]; simp only [List.append_assoc]
  · obtain ⟨pre, suf, hpre, heq⟩ := ih₂ h₂; have hia := (varOccs_bounds φ₂ h₂).1
    refine ⟨[op] ++ formulaBlocks φ₁ ++ pre, suf, by simp [hpre]; omega, ?_⟩
    rw [heq]; simp only [List.append_assoc]

private lemma varOccs_blocks_decomp (φ : IntModalFormula ℕ) : DecompInv φ := by
  induction φ with
  | var q => intro a i p h; simp only [varOccs, List.mem_singleton, Prod.mk.injEq] at h
             rcases h with ⟨rfl, rfl⟩; exact ⟨[], [], by simp, by simp⟩
  | bot => intro _ _ _ h; simp [varOccs] at h
  | and _ _ ih₁ ih₂ => exact fun h ↦ decompInv_bin (List.mem_append.mp h) ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact fun h ↦ decompInv_bin (List.mem_append.mp h) ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact fun h ↦ decompInv_bin (List.mem_append.mp h) ih₁ ih₂
  | dia φ₁ ih =>
    intro a i p hmem; obtain ⟨pre, suf, hpre, heq⟩ := ih hmem
    have hia := (varOccs_bounds φ₁ hmem).1
    refine ⟨[diaCode] ++ pre, suf, by simp [hpre]; omega, ?_⟩
    change [diaCode] ++ formulaBlocks φ₁ = _; rw [heq]; simp only [List.append_assoc]
  | box φ₁ ih =>
    intro a i p hmem; obtain ⟨pre, suf, hpre, heq⟩ := ih hmem
    have hia := (varOccs_bounds φ₁ hmem).1
    refine ⟨[boxCode] ++ pre, suf, by simp [hpre]; omega, ?_⟩
    change [boxCode] ++ formulaBlocks φ₁ = _; rw [heq]; simp only [List.append_assoc]

private lemma varOccs_slice_decomp {φ : IntModalFormula ℕ} {i p : ℕ}
    (hmem : (i, p) ∈ varOccs φ 0) :
    ∃ pre suf : List Bool, pre.length = 4 * i ∧
      encodeIntModalFormula φ = pre ++ encodeVar p ++ suf := by
  obtain ⟨preB, sufB, hlen, heq⟩ := varOccs_blocks_decomp φ hmem
  have h4 : ∀ b ∈ preB, b.length = 4 := fun b hb ↦ formulaBlocks_len4 φ b
    (heq ▸ List.mem_append_left _ (List.mem_append_left _ hb))
  refine ⟨preB.flatten, sufB.flatten, by rw [length_flatten_of_len4 h4, hlen, Nat.sub_zero], ?_⟩
  rw [← formulaBlocks_flatten φ, heq, List.flatten_append, List.flatten_append,
    formulaBlocks_flatten, encodeIntModalFormula_var]

private def VarHeadBlockInv (φ : IntModalFormula ℕ) : Prop :=
  ∀ (a k : ℕ), k < (formulaBlocks φ).length →
    ((formulaBlocks φ).getD k [] = varHeadCode ↔ ∃ p, (a + k, p) ∈ varOccs φ a)

private lemma varHeadBlockInv_bin {op : List Bool} (hne : op ≠ varHeadCode)
    {φ₁ φ₂ : IntModalFormula ℕ} (ih₁ : VarHeadBlockInv φ₁) (ih₂ : VarHeadBlockInv φ₂)
    (a k : ℕ) (hk : k < ([op] ++ formulaBlocks φ₁ ++ formulaBlocks φ₂).length) :
    ([op] ++ formulaBlocks φ₁ ++ formulaBlocks φ₂).getD k [] = varHeadCode ↔
      ∃ p, (a + k, p) ∈ varOccs φ₁ (a + 1) ∨
        (a + k, p) ∈ varOccs φ₂ (a + 1 + (formulaBlocks φ₁).length) := by
  cases k with
  | zero =>
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, hne, Nat.add_zero,
      false_iff, not_exists, not_or]
    exact fun p ↦ ⟨fun h ↦ by have := (varOccs_bounds φ₁ h).1; omega,
      fun h ↦ by have := (varOccs_bounds φ₂ h).1; omega⟩
  | succ k' =>
    rw [List.append_assoc, getD_append_right (by simp), List.length_singleton, Nat.add_sub_cancel]
    by_cases hk1 : k' < (formulaBlocks φ₁).length
    · rw [getD_append_left hk1, ih₁ (a + 1) k' hk1, show a + (k' + 1) = a + 1 + k' by omega]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, Or.inl hp⟩, fun ⟨p, hp⟩ ↦ hp.elim (fun h ↦ ⟨p, h⟩)
        (fun h ↦ by have := (varOccs_bounds φ₂ h).1; omega)⟩
    · have hk2 : k' - (formulaBlocks φ₁).length < (formulaBlocks φ₂).length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      rw [getD_append_right (Nat.le_of_not_lt hk1), ih₂ (a + 1 + (formulaBlocks φ₁).length) _ hk2,
        show a + (k' + 1) = a + 1 + (formulaBlocks φ₁).length +
          (k' - (formulaBlocks φ₁).length) by omega]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, Or.inr hp⟩, fun ⟨p, hp⟩ ↦ hp.elim
        (fun h ↦ by have := (varOccs_bounds φ₁ h).2; omega) (fun h ↦ ⟨p, h⟩)⟩

private lemma varHeadBlockInv_un {op : List Bool} (hne : op ≠ varHeadCode)
    {φ₁ : IntModalFormula ℕ} (ih : VarHeadBlockInv φ₁) (a k : ℕ)
    (hk : k < ([op] ++ formulaBlocks φ₁).length) :
    ([op] ++ formulaBlocks φ₁).getD k [] = varHeadCode ↔ ∃ p, (a + k, p) ∈ varOccs φ₁ (a + 1) := by
  cases k with
  | zero => simp only [List.cons_append, List.nil_append, List.getD_cons_zero, hne, Nat.add_zero,
      false_iff, not_exists]; intro p hp; have := (varOccs_bounds φ₁ hp).1; omega
  | succ k' => rw [getD_append_right (by simp), List.length_singleton, Nat.add_sub_cancel,
      ih (a + 1) k' (by simp only [List.length_append, List.length_singleton] at hk; omega),
      show a + (k' + 1) = a + 1 + k' by omega]

private lemma getD_formulaBlocks_eq_varHead_iff (φ : IntModalFormula ℕ) : VarHeadBlockInv φ := by
  induction φ with
  | var p =>
    intro a k hk; simp only [formulaBlocks, List.length_append, List.length_singleton,
      length_encodeVarBitsBlocks] at hk
    cases k with
    | zero => simp [formulaBlocks, varOccs]
    | succ k' =>
      by_cases hlt : k' < (encodeVarBitsBlocks p).length
      · have hne : (formulaBlocks (.var p)).getD (k' + 1) [] ≠ varHeadCode := by
          rw [formulaBlocks, List.append_assoc, getD_append_right (by simp), List.length_singleton,
            Nat.add_sub_cancel, getD_append_left hlt]
          rcases encodeVarBitsBlocks_mem p ((encodeVarBitsBlocks p).getD k' [])
            (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt) with h0 | h1
          · rw [h0]; exact blockCode_ne_of_ne (i := 8) (j := 6) (by decide)
          · rw [h1]; exact blockCode_ne_of_ne (i := 9) (j := 6) (by decide)
        simp only [hne, false_iff, not_exists, varOccs, List.mem_singleton, Prod.mk.injEq]
        intro q h; omega
      · have heq : k' = (encodeVarBitsBlocks p).length := by
          rw [length_encodeVarBitsBlocks] at hlt ⊢; omega
        have hget : (formulaBlocks (.var p)).getD (k' + 1) [] = varEndCode := by
          rw [formulaBlocks, List.append_assoc, getD_append_right (by simp), List.length_singleton,
            Nat.add_sub_cancel, getD_append_right (by omega), heq, Nat.sub_self]; rfl
        simp only [hget, varOccs, List.mem_singleton, Prod.mk.injEq]
        exact ⟨fun h ↦ absurd h (blockCode_ne_of_ne (i := 7) (j := 6) (by decide)),
          fun ⟨_, hq, _⟩ ↦ by omega⟩
  | bot =>
    intro a k hk; simp only [formulaBlocks, List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    simp only [formulaBlocks, List.getD_cons_zero, varOccs, List.not_mem_nil, exists_false,
      iff_false]; exact blockCode_ne_of_ne (i := 0) (j := 6) (by decide)
  | and _ _ ih₁ ih₂ =>
    intro a k hk; change ([andCode] ++ formulaBlocks _ ++ formulaBlocks _).getD k [] = _ ↔ _
    simpa only [varOccs, List.mem_append] using varHeadBlockInv_bin (op := andCode)
      (blockCode_ne_of_ne (i := 1) (j := 6) (by decide)) ih₁ ih₂ a k hk
  | or _ _ ih₁ ih₂ =>
    intro a k hk; change ([orCode] ++ formulaBlocks _ ++ formulaBlocks _).getD k [] = _ ↔ _
    simpa only [varOccs, List.mem_append] using varHeadBlockInv_bin (op := orCode)
      (blockCode_ne_of_ne (i := 2) (j := 6) (by decide)) ih₁ ih₂ a k hk
  | imp _ _ ih₁ ih₂ =>
    intro a k hk; change ([impCode] ++ formulaBlocks _ ++ formulaBlocks _).getD k [] = _ ↔ _
    simpa only [varOccs, List.mem_append] using varHeadBlockInv_bin (op := impCode)
      (blockCode_ne_of_ne (i := 3) (j := 6) (by decide)) ih₁ ih₂ a k hk
  | dia _ ih =>
    intro a k hk; change ([diaCode] ++ formulaBlocks _).getD k [] = _ ↔ _
    exact varHeadBlockInv_un (blockCode_ne_of_ne (i := 4) (j := 6) (by decide)) ih a k hk
  | box _ ih =>
    intro a k hk; change ([boxCode] ++ formulaBlocks _).getD k [] = _ ↔ _
    exact varHeadBlockInv_un (blockCode_ne_of_ne (i := 5) (j := 6) (by decide)) ih a k hk

private lemma blockEqCode_varHead_iff (φ : IntModalFormula ℕ) {i : ℕ}
    (hi : i < numBlocks (encodeIntModalFormula φ)) :
    blockEqCode (encodeIntModalFormula φ) i varHeadCode = true ↔ ∃ p, (i, p) ∈ varOccs φ 0 := by
  rw [numBlocks_formulaBlocks] at hi; rw [← formulaBlocks_flatten φ,
    blockEqCode_flatten_of_len4 (formulaBlocks_len4 φ) length_varHeadCode i, decide_eq_true_eq]
  simpa [hi] using getD_formulaBlocks_eq_varHead_iff φ 0 i hi

private lemma varBlockLen_of_mem_varOccs {φ : IntModalFormula ℕ} {i p : ℕ}
    (hmem : (i, p) ∈ varOccs φ 0) :
    varBlockLen (encodeIntModalFormula φ) i = (Nat.size p).max 1 ∧
      encodeVarSlice (encodeIntModalFormula φ) i = encodeVar p := by
  obtain ⟨pre, suf, hpre, heq⟩ := varOccs_slice_decomp hmem
  have hlen : varBlockLen (encodeIntModalFormula φ) i = (Nat.size p).max 1 := by
    rw [varBlockLen_def, heq, varEndPos_encodeVar hpre]; omega
  refine ⟨hlen, ?_⟩; rw [encodeVarSlice_def, hlen, heq]
  exact blockSlice_append_eq hpre (by rw [length_encodeVar])

private lemma varOcc_bits_slice {φ : IntModalFormula ℕ} {i p : ℕ}
    (hi : (i, p) ∈ varOccs φ 0) :
    blockEqCode (encodeIntModalFormula φ) i varHeadCode = true ∧
      4 * ((i + 1) + (Nat.size p).max 1) ≤ (encodeIntModalFormula φ).length ∧
      blockSlice (encodeIntModalFormula φ) (i + 1) ((Nat.size p).max 1) = encodeVarBits p := by
  obtain ⟨pre, suf, hpre, heq⟩ := varOccs_slice_decomp hi
  have hL : encodeIntModalFormula φ = (pre ++ varHeadCode) ++ encodeVarBits p ++
      (varEndCode ++ suf) := by rw [heq, encodeVar_def]; simp only [List.append_assoc]
  have hpre' : (pre ++ varHeadCode).length = 4 * (i + 1) := by
    rw [List.length_append, hpre, length_varHeadCode]; omega
  refine ⟨(blockEqCode_varHead_iff φ (by
    have := (varOccs_bounds φ hi).2; rw [numBlocks_formulaBlocks]; omega)).mpr ⟨p, hi⟩, ?_, ?_⟩
  · rw [hL, List.length_append, List.length_append, hpre', length_encodeVarBits]; omega
  · rw [hL]; exact blockSlice_append_eq hpre' (length_encodeVarBits p)

private lemma sameVarBlock_of_mem_varOccs {φ : IntModalFormula ℕ} {i p j q : ℕ}
    (hi : (i, p) ∈ varOccs φ 0) (hj : (j, q) ∈ varOccs φ 0) :
    sameVarBlock (encodeIntModalFormula φ) i j = decide (p = q) := by
  let L := encodeIntModalFormula φ
  obtain ⟨hbi, hbnd_i, hsli⟩ := varOcc_bits_slice hi
  obtain ⟨hbj, hbnd_j, hslj⟩ := varOcc_bits_slice hj
  have hleni := (varBlockLen_of_mem_varOccs hi).1; have hlenj := (varBlockLen_of_mem_varOccs hj).1
  rw [sameVarBlock_def, hbi, hbj, Bool.true_and, Bool.true_and]
  by_cases hlen_eq : varBlockLen L i = varBlockLen L j
  · have hsz : (Nat.size p).max 1 = (Nat.size q).max 1 := by rw [← hleni, ← hlenj, hlen_eq]
    rw [decide_eq_true hlen_eq, Bool.true_and, Bool.eq_iff_iff, hleni,
      blockSliceEq_iff_blockSlice hbnd_i (hsz ▸ hbnd_j), decide_eq_true_eq, hsli, hsz, hslj]
    exact encodeVarBits_injective.eq_iff
  · have hpq : p ≠ q := fun heq ↦ hlen_eq (by rw [hleni, hlenj, heq])
    change (decide (varBlockLen L i = varBlockLen L j) && _) = decide (p = q)
    rw [decide_eq_false hlen_eq, Bool.false_and, decide_eq_false hpq]

private def filterLastOcc : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => if x.2 ∈ xs.map Prod.snd then filterLastOcc xs else x :: filterLastOcc xs

private lemma filterLastOcc_sublist : ∀ xs : List (ℕ × ℕ), List.Sublist (filterLastOcc xs) xs
  | [] => List.Sublist.refl _
  | x :: xs => by
    simp only [filterLastOcc]; split_ifs
    · exact (filterLastOcc_sublist xs).trans (List.sublist_cons_self x xs)
    · exact List.Sublist.cons_cons x (filterLastOcc_sublist xs)

private lemma filterLastOcc_map_snd (xs : List (ℕ × ℕ)) :
    (filterLastOcc xs).map Prod.snd = (xs.map Prod.snd).dedup := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp only [filterLastOcc, List.map_cons, List.dedup_cons]; split_ifs <;> simp [ih]

private lemma filter_eq_filterLastOcc {xs : List (ℕ × ℕ)} {P : ℕ → Bool}
    (hpw : (xs.map Prod.fst).Pairwise (· < ·))
    (hP : ∀ x ∈ xs, P x.1 = !decide (∃ y ∈ xs, x.1 < y.1 ∧ x.2 = y.2)) :
    xs.filter (fun x ↦ P x.1) = filterLastOcc xs := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hpw; rcases hpw with ⟨hlt_xs, hpw_xs⟩
    have hP_xs : ∀ z ∈ xs, P z.1 = !decide (∃ y ∈ xs, z.1 < y.1 ∧ z.2 = y.2) := fun z hz ↦ by
      rw [hP z (List.mem_cons_of_mem x hz)]; congr 2; exact propext
        ⟨fun ⟨y, hy, hzy, hxy⟩ ↦ (List.mem_cons.mp hy).elim
          (fun h ↦ by have := hlt_xs z hz; rw [h] at hzy; omega) (fun h ↦ ⟨y, h, hzy, hxy⟩),
         fun ⟨y, hy_xs, hzy, hxy⟩ ↦ ⟨y, List.mem_cons_of_mem x hy_xs, hzy, hxy⟩⟩
    have hPx : P x.1 = !decide (x.2 ∈ xs.map Prod.snd) := by
      rw [hP x List.mem_cons_self]; congr 2; exact propext
        ⟨fun ⟨y, hy, hxy, heq⟩ ↦ (List.mem_cons.mp hy).elim (fun h ↦ by rw [h] at hxy; omega)
          fun hy_xs ↦ List.mem_map.mpr ⟨y, hy_xs, heq.symm⟩,
         fun hxmem ↦ let ⟨y, hy_xs, heq⟩ := List.mem_map.mp hxmem
          ⟨y, List.mem_cons_of_mem x hy_xs, hlt_xs y hy_xs, heq.symm⟩⟩
    rw [List.filter_cons, filterLastOcc, hPx]
    by_cases hmem : x.2 ∈ xs.map Prod.snd <;> simp [hmem, ih hpw_xs hP_xs]

private lemma list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons b _ =>
      exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a t₁ ih => cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b t₂ =>
      simp only [List.pairwise_cons] at hp₁ hp₂
      have hab : a ≤ b := (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).elim
        (fun h ↦ h ▸ le_rfl) fun h ↦ (hp₁.1 b h).le
      have hba : b ≤ a := (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).elim
        (fun h ↦ h ▸ le_rfl) fun h ↦ (hp₂.1 a h).le
      obtain rfl : a = b := le_antisymm hab hba
      refine congrArg (a :: ·) (ih hp₁.2 hp₂.2 fun x ↦ ?_)
      by_cases hxa : x = a
      · subst hxa; exact ⟨fun hx ↦ absurd (hp₁.1 x hx) (lt_irrefl x),
          fun hx ↦ absurd (hp₂.1 x hx) (lt_irrefl x)⟩
      · simpa [List.mem_cons, hxa] using hmem x

private lemma filter_range_isLastVarOcc (φ : IntModalFormula ℕ) :
    (List.range (numBlocks (encodeIntModalFormula φ))).filter
        (isLastVarOcc (encodeIntModalFormula φ)) =
      (filterLastOcc (varOccs φ 0)).map Prod.fst := by
  let L := encodeIntModalFormula φ; let N := numBlocks L
  have hP_eq : ∀ x ∈ varOccs φ 0,
      isLastVarOcc L x.1 = !decide (∃ y ∈ varOccs φ 0, x.1 < y.1 ∧ x.2 = y.2) := by
    rintro ⟨i, p⟩ hip
    have hi_lt : i < N := by
      have := (varOccs_bounds φ hip).2; dsimp only [N, L]; rw [numBlocks_formulaBlocks]; omega
    rw [isLastVarOcc_def, (blockEqCode_varHead_iff φ hi_lt).mpr ⟨p, hip⟩, Bool.true_and]; congr 1
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨j, hjN, hij, hsame⟩ ↦ by
      obtain ⟨q, hjq⟩ := (blockEqCode_varHead_iff φ hjN).mp (by
        rw [sameVarBlock_def] at hsame; exact (Bool.and_eq_true _ _ |>.mp
          ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp hsame).1)).1)).2)
      rw [sameVarBlock_of_mem_varOccs hip hjq, decide_eq_true_eq] at hsame
      exact ⟨(j, q), hjq, hij, hsame⟩, fun ⟨⟨j, q⟩, hjq, hij, hpq⟩ ↦ by
      have := (varOccs_bounds φ hjq).2
      exact ⟨j, by dsimp only [N, L]; rw [numBlocks_formulaBlocks]; omega, hij,
        by rw [sameVarBlock_of_mem_varOccs hip hjq, decide_eq_true_eq]; exact hpq⟩⟩
  have hfilt := filter_eq_filterLastOcc (varOccs_pairwise_lt φ 0) hP_eq
  rw [← hfilt]
  refine list_eq_of_pairwise_lt_of_mem_iff ((List.pairwise_lt_range (n := N)).filter _)
    ((varOccs_pairwise_lt φ 0).sublist (List.filter_sublist.map Prod.fst)) fun i ↦ ?_
  simp only [List.mem_filter, List.mem_range, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨hiN, hlast⟩
    obtain ⟨p, hip⟩ := (blockEqCode_varHead_iff φ hiN).mp
      (by rw [isLastVarOcc_def] at hlast; exact (Bool.and_eq_true _ _ |>.mp hlast).1)
    exact ⟨i, p, ⟨hip, hlast⟩, rfl⟩
  · rintro ⟨_, _, ⟨hip, hlast⟩, rfl⟩
    have := (varOccs_bounds φ hip).2
    exact ⟨by rw [numBlocks_formulaBlocks]; omega, hlast⟩

private lemma flatMap_if_eq_map_filter {α β : Type} (l : List α) (P : α → Bool) (g : α → List β) :
    (l.flatMap fun x ↦ if P x then g x else []) = ((l.filter P).map g).flatten := by
  induction l with | nil => rfl | cons a tl ih =>
    simp only [List.flatMap_cons, List.filter_cons]; cases P a <;> simp [ih]

private lemma emitLastOccs_eq_conjList (L : List Bool) (m f : ℕ) (encF : List Bool)
    (hencF : encF = encodeIntModalFormula (.var f)) (P : ℕ → Bool) :
    ∀ (xs : List (ℕ × ℕ)), (xs.map Prod.fst).Pairwise (· < ·) → xs ≠ [] →
      (∀ ip ∈ xs, encodeVarSlice L ip.1 = encodeIntModalFormula (.var ip.2)) →
      (∀ ip ∈ xs, P ip.1 = decide (∃ j ∈ xs.map Prod.fst, ip.1 < j)) →
      (xs.map fun ip ↦ (if P ip.1 then andCode else []) ++
        boxLeStream m (impCode ++ encF ++ encodeVarSlice L ip.1)).flatten =
        encodeIntModalFormula (IntModalFormula.conjList (xs.map fun ip ↦
          IntModalFormula.boxLe m ((IntModalFormula.var f).imp (.var ip.2))))
  | [], _, hne, _, _ => (hne rfl).elim
  | [x], _, _, hvar, hP => by
    have hxP : P x.1 = false := by simpa using hP x List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      hxP, Bool.false_eq_true, ↓reduceIte, List.nil_append, IntModalFormula.conjList_singleton]
    rw [hvar x List.mem_cons_self, hencF, ← encodeIntModalFormula_imp,
      boxLeStream_encodeIntModalFormula]
  | x :: y :: ys, hpw, _, hvar, hP => by
    have hx_lt_y : x.1 < y.1 := (List.pairwise_cons.mp hpw).1 y.1
      (List.mem_map.mpr ⟨y, List.mem_cons_self, rfl⟩)
    have htr : P x.1 = true := by
      rw [hP x List.mem_cons_self, decide_eq_true_eq]
      exact ⟨y.1, List.mem_map.mpr ⟨y, List.mem_cons_of_mem x List.mem_cons_self, rfl⟩, hx_lt_y⟩
    have hP' : ∀ ip ∈ y :: ys, P ip.1 = decide (∃ j ∈ (y :: ys).map Prod.fst, ip.1 < j) := by
      intro ip hip
      have hx_lt_ip : x.1 < ip.1 := (List.pairwise_cons.mp hpw).1 ip.1
        (List.mem_map.mpr ⟨ip, hip, rfl⟩)
      rw [hP ip (List.mem_cons_of_mem x hip), decide_eq_decide]
      simp only [List.map_cons, List.mem_cons, exists_eq_or_imp]
      exact ⟨fun h ↦ h.elim (fun hbad ↦ by omega) id, Or.inr⟩
    have htail := emitLastOccs_eq_conjList L m f encF hencF P (y :: ys)
      (List.pairwise_cons.mp hpw).2 (List.cons_ne_nil y ys)
      (fun z hz ↦ hvar z (List.mem_cons_of_mem x hz)) hP'
    rw [List.map_cons, List.flatten_cons, htr]
    simp only [↓reduceIte, hvar x List.mem_cons_self, hencF, ← encodeIntModalFormula_imp,
      boxLeStream_encodeIntModalFormula]
    rw [← hencF, htail]
    simp only [List.map_cons, IntModalFormula.conjList_cons_cons, encodeIntModalFormula_and,
      List.append_assoc]

/-- Stream builder for $F_1 = \Diamond^{\le \mathrm{md}\,\varphi} f \to f$. -/
def posEmbedF1Stream (L : List Bool) : List Bool :=
  let encF := pow2BinaryBlocks (numBlocks L)
  impCode ++ diaLeStream (streamModalDepth L) encF ++ encF
/-- Definitional unfolding lemma for `posEmbedF1Stream`. -/
lemma posEmbedF1Stream_def (L : List Bool) : posEmbedF1Stream L =
    impCode ++ diaLeStream (streamModalDepth L) (pow2BinaryBlocks (numBlocks L)) ++
      pow2BinaryBlocks (numBlocks L) := rfl
/-- Stream builder for $F_2 = f \to \Box^{\le \mathrm{md}\,\varphi} f$. -/
def posEmbedF2Stream (L : List Bool) : List Bool :=
  let encF := pow2BinaryBlocks (numBlocks L)
  impCode ++ encF ++ boxLeStream (streamModalDepth L) encF
/-- Definitional unfolding lemma for `posEmbedF2Stream`. -/
lemma posEmbedF2Stream_def (L : List Bool) : posEmbedF2Stream L =
    impCode ++ pow2BinaryBlocks (numBlocks L) ++
      boxLeStream (streamModalDepth L) (pow2BinaryBlocks (numBlocks L)) := rfl
/-- Stream builder for
$F_3 = \bigwedge_{p \in \mathrm{var}\,\varphi} \Box^{\le \mathrm{md}\,\varphi}(f \to p)$. -/
def posEmbedF3Stream (L : List Bool) : List Bool :=
  let encF := pow2BinaryBlocks (numBlocks L); let m := streamModalDepth L
  if !(List.range (numBlocks L)).any (isLastVarOcc L) then impCode ++ encF ++ encF
  else (List.range (numBlocks L)).flatMap fun i ↦ if isLastVarOcc L i then
    (if (List.range (numBlocks L)).any (fun j ↦ decide (i < j) && isLastVarOcc L j) then
      andCode else []) ++ boxLeStream m (impCode ++ encF ++ encodeVarSlice L i) else []
/-- Definitional unfolding lemma for `posEmbedF3Stream`. -/
lemma posEmbedF3Stream_def (L : List Bool) : posEmbedF3Stream L =
    (if !(List.range (numBlocks L)).any (isLastVarOcc L) then
      impCode ++ pow2BinaryBlocks (numBlocks L) ++ pow2BinaryBlocks (numBlocks L)
    else (List.range (numBlocks L)).flatMap fun i ↦ if isLastVarOcc L i then
      (if (List.range (numBlocks L)).any (fun j ↦ decide (i < j) && isLastVarOcc L j) then
        andCode else []) ++ boxLeStream (streamModalDepth L)
        (impCode ++ pow2BinaryBlocks (numBlocks L) ++ encodeVarSlice L i) else []) := rfl
/-- Stream builder for $F_4 = \Box^{\le \mathrm{md}\,\varphi}(f \to \Diamond f)$. -/
def posEmbedF4Stream (L : List Bool) : List Bool :=
  let encF := pow2BinaryBlocks (numBlocks L)
  boxLeStream (streamModalDepth L) (impCode ++ encF ++ diaCode ++ encF)
/-- Definitional unfolding lemma for `posEmbedF4Stream`. -/
lemma posEmbedF4Stream_def (L : List Bool) : posEmbedF4Stream L =
    boxLeStream (streamModalDepth L) (impCode ++ pow2BinaryBlocks (numBlocks L) ++ diaCode ++
      pow2BinaryBlocks (numBlocks L)) := rfl
/-- Stream builder for the full $\mathbf{MIPC}$ positive embedding `posEmbedMapMIPC`. -/
def posEmbedMIPCStream (L : List Bool) : List Bool :=
  impCode ++ (andCode ++ (andCode ++ posEmbedF1Stream L ++ posEmbedF2Stream L) ++
    posEmbedF3Stream L) ++ substBotStream L
/-- Definitional unfolding lemma for `posEmbedMIPCStream`. -/
lemma posEmbedMIPCStream_def (L : List Bool) : posEmbedMIPCStream L =
    impCode ++ (andCode ++ (andCode ++ posEmbedF1Stream L ++ posEmbedF2Stream L) ++
      posEmbedF3Stream L) ++ substBotStream L := rfl
/-- Stream builder for the full repaired positive embedding `posEmbedMapFS`. -/
def posEmbedFSStream (L : List Bool) : List Bool :=
  impCode ++ (andCode ++ (andCode ++ (andCode ++ posEmbedF1Stream L ++ posEmbedF2Stream L) ++
    posEmbedF3Stream L) ++ posEmbedF4Stream L) ++ substBotStream L
/-- Definitional unfolding lemma for `posEmbedFSStream`. -/
lemma posEmbedFSStream_def (L : List Bool) : posEmbedFSStream L =
    impCode ++ (andCode ++ (andCode ++ (andCode ++ posEmbedF1Stream L ++ posEmbedF2Stream L) ++
      posEmbedF3Stream L) ++ posEmbedF4Stream L) ++ substBotStream L := rfl

private lemma posEmbedF1Stream_encode (φ : IntModalFormula ℕ) :
    posEmbedF1Stream (encodeIntModalFormula φ) =
      encodeIntModalFormula (posEmbedF1 φ (freshPow2Var φ)) := by
  rw [posEmbedF1Stream_def, posEmbedF1_def, encodeIntModalFormula_imp,
    streamModalDepth_encodeIntModalFormula, pow2BinaryBlocks_def, ← freshPow2Var_def,
    ← encodeIntModalFormula_var, diaLeStream_encodeIntModalFormula]
private lemma posEmbedF2Stream_encode (φ : IntModalFormula ℕ) :
    posEmbedF2Stream (encodeIntModalFormula φ) =
      encodeIntModalFormula (posEmbedF2 φ (freshPow2Var φ)) := by
  rw [posEmbedF2Stream_def, posEmbedF2_def, encodeIntModalFormula_imp,
    streamModalDepth_encodeIntModalFormula, pow2BinaryBlocks_def, ← freshPow2Var_def,
    ← encodeIntModalFormula_var, boxLeStream_encodeIntModalFormula]
private lemma posEmbedF4Stream_encode (φ : IntModalFormula ℕ) :
    posEmbedF4Stream (encodeIntModalFormula φ) =
      encodeIntModalFormula (posEmbedF4 φ (freshPow2Var φ)) := by
  rw [posEmbedF4Stream_def, posEmbedF4_def, streamModalDepth_encodeIntModalFormula,
    pow2BinaryBlocks_def, ← freshPow2Var_def, ← encodeIntModalFormula_var, List.append_assoc,
    ← encodeIntModalFormula_dia, ← encodeIntModalFormula_imp, boxLeStream_encodeIntModalFormula]
private lemma posEmbedF3Stream_encode (φ : IntModalFormula ℕ) :
    posEmbedF3Stream (encodeIntModalFormula φ) =
      encodeIntModalFormula (posEmbedF3 φ (freshPow2Var φ)) := by
  let occs := varOccs φ 0; let lastOccs := filterLastOcc occs
  have hfilt := filter_range_isLastVarOcc φ
  have hdedup : lastOccs.map Prod.snd = φ.varList.dedup := by
    rw [filterLastOcc_map_snd, varOccs_map_snd]
  have hencF : pow2BinaryBlocks (numBlocks (encodeIntModalFormula φ)) =
      encodeIntModalFormula (.var (freshPow2Var φ)) := by
    rw [pow2BinaryBlocks_def, ← freshPow2Var_def, encodeIntModalFormula_var]
  rw [posEmbedF3Stream_def, posEmbedF3_def, streamModalDepth_encodeIntModalFormula, hencF]
  by_cases hany : (List.range (numBlocks (encodeIntModalFormula φ))).any
      (isLastVarOcc (encodeIntModalFormula φ)) = false
  · have hnil_last : lastOccs = [] := List.map_eq_nil_iff.mp (hfilt.symm.trans <|
      List.filter_eq_nil_iff.mpr fun i hi ht ↦ by
        have h1 := List.any_eq_true.mpr ⟨i, hi, ht⟩; rw [hany] at h1; cases h1)
    simp only [hany, Bool.not_false, ↓reduceIte, show φ.varList.dedup = [] by
      rw [← hdedup, hnil_last, List.map_nil], encodeIntModalFormula_imp]
  · have hany_true : (List.range (numBlocks (encodeIntModalFormula φ))).any
        (isLastVarOcc (encodeIntModalFormula φ)) = true := by
      cases hv : (List.range (numBlocks (encodeIntModalFormula φ))).any
          (isLastVarOcc (encodeIntModalFormula φ)) <;> simp_all
    have hne_last : lastOccs ≠ [] := fun hnil ↦ by
      dsimp only [lastOccs] at hnil; rw [hnil, List.map_nil] at hfilt
      have hnone := List.any_eq_false.mpr fun i hi ht ↦
        List.not_mem_nil (hfilt ▸ List.mem_filter.mpr ⟨hi, ht⟩)
      rw [hany_true] at hnone; cases hnone
    have hP : ∀ ip ∈ lastOccs, ((List.range (numBlocks (encodeIntModalFormula φ))).any fun j ↦
        decide (ip.1 < j) && isLastVarOcc (encodeIntModalFormula φ) j) =
          decide (∃ j ∈ lastOccs.map Prod.fst, ip.1 < j) := fun ip _ ↦ by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨j, hjN, hij, hjlast⟩ ↦ ⟨j, hfilt ▸ List.mem_filter.mpr
        ⟨List.mem_range.mpr hjN, hjlast⟩, hij⟩, fun ⟨j, hj, hij⟩ ↦ by
        rw [← hfilt, List.mem_filter, List.mem_range] at hj; exact ⟨j, hj.1, hij, hj.2⟩⟩
    simp only [hany_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [flatMap_if_eq_map_filter (List.range (numBlocks (encodeIntModalFormula φ)))
      (isLastVarOcc (encodeIntModalFormula φ)), hfilt, List.map_map]
    change (lastOccs.map fun ip ↦ (if (List.range (numBlocks (encodeIntModalFormula φ))).any
        (fun j ↦ decide (ip.1 < j) && isLastVarOcc (encodeIntModalFormula φ) j) then andCode
        else []) ++ boxLeStream φ.modalDepth (impCode ++
        encodeIntModalFormula (.var (freshPow2Var φ)) ++
        encodeVarSlice (encodeIntModalFormula φ) ip.1)).flatten = _
    rw [emitLastOccs_eq_conjList (encodeIntModalFormula φ) φ.modalDepth (freshPow2Var φ)
      (encodeIntModalFormula (.var (freshPow2Var φ))) rfl (fun i ↦
        (List.range (numBlocks (encodeIntModalFormula φ))).any fun j ↦
          decide (i < j) && isLastVarOcc (encodeIntModalFormula φ) j) lastOccs
      ((varOccs_pairwise_lt φ 0).sublist ((filterLastOcc_sublist occs).map Prod.fst)) hne_last
      (fun ip hip ↦ (varBlockLen_of_mem_varOccs ((filterLastOcc_sublist occs).mem hip)).2) hP]
    rcases hdl : φ.varList.dedup with _ | ⟨a, tl⟩
    · exfalso; rw [← hdedup] at hdl; exact hne_last (List.map_eq_nil_iff.mp hdl)
    · dsimp only
      rw [← hdl, show (φ.varList.dedup.map fun p ↦ IntModalFormula.boxLe φ.modalDepth
        ((IntModalFormula.var (freshPow2Var φ)).imp (.var p))) = (lastOccs.map fun ip ↦
        IntModalFormula.boxLe φ.modalDepth ((IntModalFormula.var (freshPow2Var φ)).imp (.var ip.2)))
        by rw [← hdedup, List.map_map]; rfl]

private lemma posEmbedMIPCStream_encode (φ : IntModalFormula ℕ) :
    posEmbedMIPCStream (encodeIntModalFormula φ) = encodeIntModalFormula (posEmbedMapMIPC φ) := by
  rw [posEmbedMIPCStream_def, posEmbedMapMIPC_def, posEmbedMIPC_def, posEmbedF_def,
    encodeIntModalFormula_imp, encodeIntModalFormula_and, encodeIntModalFormula_and,
    posEmbedF1Stream_encode, posEmbedF2Stream_encode, posEmbedF3Stream_encode,
    substBotStream_encodeIntModalFormula]
private lemma posEmbedFSStream_encode (φ : IntModalFormula ℕ) :
    posEmbedFSStream (encodeIntModalFormula φ) = encodeIntModalFormula (posEmbedMapFS φ) := by
  rw [posEmbedFSStream_def, posEmbedMapFS_def, posEmbedFS_def, posEmbedFFS_def, posEmbedF_def,
    encodeIntModalFormula_imp, encodeIntModalFormula_and, encodeIntModalFormula_and,
    encodeIntModalFormula_and, posEmbedF1Stream_encode, posEmbedF2Stream_encode,
    posEmbedF3Stream_encode, posEmbedF4Stream_encode, substBotStream_encodeIntModalFormula]

private lemma computableInPolyTime_posEmbedStreams :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        posEmbedMIPCStream ∧
      ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        posEmbedFSStream := by
  let app := computableInPolyTime_list_append
  have hencF := computableInPolyTime_numBlocks.comp computableInPolyTime_pow2BinaryBlocks
  have hF1 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      posEmbedF1Stream := ((((pconst impCode).prodMk ((computableInPolyTime_streamModalDepth.prodMk
    hencF).comp computableInPolyTime_diaLeStream)).comp app).prodMk hencF).comp app |>.of_eq
    fun _ ↦ rfl
  have hF2 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      posEmbedF2Stream := ((((pconst impCode).prodMk hencF).comp app).prodMk
    ((computableInPolyTime_streamModalDepth.prodMk hencF).comp
      computableInPolyTime_boxLeStream)).comp app |>.of_eq fun _ ↦ rfl
  have hprefix : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) _ :=
    ComputableInPolyTime.ite ((pfst.comp computableInPolyTime_numBlocks).exists_lt
      ((((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_lt_unary).and
        (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_isLastVarOcc)))
      (pconst andCode) (pconst ([] : List Bool))
  have hterm := (hprefix.prodMk (((pfst.comp computableInPolyTime_streamModalDepth).prodMk
    (((((pconst impCode).prodMk (pfst.comp hencF)).comp app).prodMk
      computableInPolyTime_encodeVarSlice).comp app)).comp
    computableInPolyTime_boxLeStream)).comp app
  have hF3 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      posEmbedF3Stream := (ComputableInPolyTime.ite
    (computableInPolyTime_numBlocks.exists_lt computableInPolyTime_isLastVarOcc).not
    ((((pconst impCode).prodMk hencF).comp app).prodMk hencF |>.comp app)
    (computableInPolyTime_numBlocks.build_flatMap_bool
      (ComputableInPolyTime.ite computableInPolyTime_isLastVarOcc hterm
        (pconst ([] : List Bool))))).of_eq fun _ ↦ rfl
  have hF4 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      posEmbedF4Stream :=
    ((computableInPolyTime_streamModalDepth.prodMk ((((((pconst impCode).prodMk hencF).comp
      app).prodMk (pconst diaCode)).comp app).prodMk hencF |>.comp app)).comp
      computableInPolyTime_boxLeStream).of_eq fun _ ↦ rfl
  have hF := (((pconst andCode).prodMk ((((pconst andCode).prodMk hF1).comp app).prodMk hF2 |>.comp
    app)).comp app).prodMk hF3 |>.comp app
  exact ⟨((((pconst impCode).prodMk hF).comp app).prodMk computableInPolyTime_substBotStream).comp
    app |>.of_eq fun _ ↦ rfl, ((((pconst impCode).prodMk ((((pconst andCode).prodMk hF).comp
    app).prodMk hF4 |>.comp app)).comp app).prodMk computableInPolyTime_substBotStream).comp
    app |>.of_eq fun _ ↦ rfl⟩

/-- The positive-fragment embedding `posEmbedMapMIPC` is computable in polynomial time under
`encodeIntModalFormula`. -/
theorem computableInPolyTime_posEmbedMapMIPC :
    ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula posEmbedMapMIPC :=
  computableInPolyTime_posEmbedStreams.1.reencode fun φ ↦ (posEmbedMIPCStream_encode φ).symm

/-- The repaired positive-fragment embedding `posEmbedMapFS` is computable in polynomial time under
`encodeIntModalFormula`. -/
theorem computableInPolyTime_posEmbedMapFS :
    ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula posEmbedMapFS :=
  computableInPolyTime_posEmbedStreams.2.reencode fun φ ↦ (posEmbedFSStream_encode φ).symm

end Papers.arxiv_2306_15202
