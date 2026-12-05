module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "On Chaitin's Heuristic
   Principle and Halting Probability", arXiv:2310.14807, https://arxiv.org/abs/2310.14807.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Computability.KolmogorovComplexity.Incompleteness
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion

/-!
# Part II Definitions: Binary Strings, Chaitin's Omega, and Halting Measures

Core definitions and foundational API for Part II of Saeed Salehi (joint work with
Manizheh Jalilvand and Behzad Nikzad), *On Chaitin's Heuristic Principle and Halting Probability*
(`arXiv:2310.14807v8`).

## Main declarations
- `Papers.arxiv_2310_14807.BinString`, `BinString.IsPrefixFree`, `BinStringOfLen`,
  `BinStringLe`: nonempty finite binary strings `Σ = {0,1}⁺`, prefix-freeness, and
  fixed/bounded-length subsets.
- `Papers.arxiv_2310_14807.omegaVal`, `omegaReal`: Kraft/Omega weight `Ω_S = ∑_{σ ∈ S} 2^{-|σ|}`
  and its real value.
- `Papers.arxiv_2310_14807.dyadicIoc`, `IsNonTermBinSeq`, `HasBinPrefix`, `nonTermBinExp`:
  dyadic half-open intervals `I_σ ⊆ (0, 1]` and canonical non-terminating binary expansions.
- `Papers.arxiv_2310_14807.mhoMeasure`, `countHaltingOfLen`, `IsLengthUniform`,
  `IsLengthUniformLe`: normalized program measure `℧`, length-counting function `N(ℓ)`, and
  length-uniform probability measures on `Σ` and `Σ_{≤ n}`.
- `Papers.arxiv_2310_14807.intCode`, `intCodeSet`: bijective integer code `((1σ))₂ - 1` and
  integer halting set `H`.
- `Papers.arxiv_2310_14807.partrecPrograms`, `partrecHalting`: concrete Turing-complete
  prefix-free programming language based on `Nat.Partrec.Code` for non-vacuity and instantiation.

## Source correspondence
- `def:sigma`, `def:omega-s`, `def:hp`, `def:omega-n`, `def:prefi`, `def:base2`, `def:iell`,
  `def:mho`, `def:Nl`, `def:int` in `arxiv-CHP+Omega-zml.tex`
  (`arXiv:2310.14807v8`). See `Papers/arxiv_2310_14807/README.md` (`## Formalization Notes`)
  regarding the length-uniformity hypothesis in `thm:dis` and `thm:disagree-n`.
-/

public section

namespace Papers.arxiv_2310_14807

open MeasureTheory Set

/-! ### Nonempty Binary Strings and Prefix-Free Sets -/

/-- The set `Σ = {0, 1}⁺` of nonempty finite binary strings (`def:sigma`). -/
@[ext]
structure BinString where
  /-- The underlying nonempty list of binary bits. -/
  val : List Bool
  /-- Nonemptiness witness excluding the empty string (`def:sigma`). -/
  ne_nil : val ≠ []
  deriving DecidableEq

/-- `BinString` is countable since it embeds into `List Bool`. -/
instance instCountableBinString : Countable BinString :=
  Function.Injective.countable (f := BinString.val) fun _ _ h ↦ BinString.ext h

/-- Discrete measurable space on `BinString`. -/
instance instMeasurableSpaceBinString : MeasurableSpace BinString := ⊤

/-- Every subset of `BinString` is measurable. -/
instance instDiscreteMeasurableSpaceBinString : DiscreteMeasurableSpace BinString :=
  ⟨fun _ ↦ trivial⟩

/-- The positive length `|σ|` of a nonempty binary string `σ ∈ Σ`. -/
def BinString.len (σ : BinString) : ℕ := σ.val.length

lemma BinString.len_def (σ : BinString) : σ.len = σ.val.length := by rfl

lemma BinString.len_pos (σ : BinString) : 0 < σ.len :=
  List.length_pos_of_ne_nil σ.ne_nil

/-- Nonempty binary strings of exact length `ℓ`. -/
abbrev BinStringOfLen (ℓ : ℕ) := {σ : BinString // σ.val.length = ℓ}

/-- Nonempty binary strings of length at most `n` (`Σ_{≤ n}`). -/
abbrev BinStringLe (n : ℕ) := {σ : BinString // σ.val.length ≤ n}

/-- A subset `S ⊆ Σ` of nonempty binary strings is prefix-free iff its image in `List Bool`
satisfies `InformationTheory.IsPrefixFree` (`def:prefi`). -/
def BinString.IsPrefixFree (S : Set BinString) : Prop :=
  InformationTheory.IsPrefixFree (BinString.val '' S)

lemma BinString.isPrefixFree_def (S : Set BinString) :
    BinString.IsPrefixFree S = InformationTheory.IsPrefixFree (BinString.val '' S) := by rfl

@[simp]
lemma BinString.isPrefixFree_iff {S : Set BinString} :
    BinString.IsPrefixFree S ↔
      ∀ σ ∈ S, ∀ τ ∈ S, σ.val <+: τ.val → σ = τ := by
  constructor
  · intro hS σ hσ τ hτ hpre
    exact BinString.ext (hS σ.val ⟨σ, hσ, rfl⟩ τ.val ⟨τ, hτ, rfl⟩ hpre)
  · intro h x hx y hy hxy
    rcases hx with ⟨σ, hσ, rfl⟩
    rcases hy with ⟨τ, hτ, rfl⟩
    exact congrArg BinString.val (h σ hσ τ hτ hxy)

lemma BinString.IsPrefixFree.anti {S T : Set BinString}
    (hS : BinString.IsPrefixFree S) (hTS : T ⊆ S) : BinString.IsPrefixFree T :=
  InformationTheory.IsPrefixFree.anti hS (Set.image_mono hTS)

/-! ### The Omega Weight Function `Ω_S` -/

/-- Extended-nonnegative Omega weight `Ω_S = ∑_{σ ∈ S} 2^{-|σ|}` (`def:omega-s`).
Using `ℝ≥0∞` preserves countable additivity on all sets `S ⊆ Σ`, including non-prefix-free sets
whose sum diverges. -/
noncomputable def omegaVal (S : Set BinString) : ENNReal :=
  ∑' σ : S, (2 : ENNReal)⁻¹ ^ σ.1.val.length

lemma omegaVal_def (S : Set BinString) :
    omegaVal S = ∑' σ : S, (2 : ENNReal)⁻¹ ^ σ.1.val.length := by rfl

/-- Real-valued Omega weight `(Ω_S).toReal`. -/
noncomputable def omegaReal (S : Set BinString) : ℝ :=
  (omegaVal S).toReal

lemma omegaReal_def (S : Set BinString) :
    omegaReal S = (omegaVal S).toReal := by rfl

lemma omegaVal_empty : omegaVal ∅ = 0 := by
  simp [omegaVal]

lemma omegaVal_singleton (σ : BinString) :
    omegaVal {σ} = (2 : ENNReal)⁻¹ ^ σ.val.length := by
  rw [omegaVal, tsum_singleton (f := fun τ : BinString ↦ (2 : ENNReal)⁻¹ ^ τ.val.length)]

lemma omegaVal_mono {S T : Set BinString} (h : S ⊆ T) : omegaVal S ≤ omegaVal T := by
  unfold omegaVal
  rw [tsum_subtype S (fun σ : BinString ↦ (2 : ENNReal)⁻¹ ^ σ.val.length),
    tsum_subtype T (fun σ : BinString ↦ (2 : ENNReal)⁻¹ ^ σ.val.length)]
  exact tsum_le_tsum fun σ ↦
    Set.indicator_le_indicator_of_subset h (fun _ ↦ bot_le) σ

/-- The discrete measure on `BinString` assigning mass `2^{-|σ|}` to each string `σ`. -/
noncomputable def omegaMeasure : Measure BinString :=
  Measure.sum fun σ : BinString ↦ ((2 : ENNReal)⁻¹ ^ σ.val.length) • Measure.dirac σ

lemma omegaMeasure_def :
    omegaMeasure =
      Measure.sum fun σ : BinString ↦ ((2 : ENNReal)⁻¹ ^ σ.val.length) • Measure.dirac σ := by rfl

/-- `omegaMeasure` evaluates on every subset `S ⊆ Σ` to `omegaVal S`. -/
@[simp]
lemma omegaMeasure_apply (S : Set BinString) : omegaMeasure S = omegaVal S := by
  rw [omegaMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [omegaVal, tsum_subtype S (fun σ : BinString ↦ (2 : ENNReal)⁻¹ ^ σ.val.length)]
  congr 1 with σ
  by_cases h : σ ∈ S <;> simp [h]

/-! ### Dyadic Intervals and Non-Terminating Binary Expansions -/

/-- The half-open dyadic interval `I_σ = (val(σ)/2^{|σ|}, (val(σ)+1)/2^{|σ|}]` (`def:iell`). -/
noncomputable def dyadicIoc (σ : BinString) : Set ℝ :=
  Set.Ioc ((MeasureTheory.binaryWordToNat σ.val : ℝ) / (2 : ℝ) ^ σ.val.length)
    (((MeasureTheory.binaryWordToNat σ.val : ℝ) + 1) / (2 : ℝ) ^ σ.val.length)

lemma dyadicIoc_def (σ : BinString) :
    dyadicIoc σ =
      Set.Ioc ((MeasureTheory.binaryWordToNat σ.val : ℝ) / (2 : ℝ) ^ σ.val.length)
        (((MeasureTheory.binaryWordToNat σ.val : ℝ) + 1) / (2 : ℝ) ^ σ.val.length) := by rfl

/-- An infinite binary sequence is non-terminating iff it contains infinitely many `1`s (`true`).
Every real in `(0, 1]` has a unique such expansion (`rem:base2`). -/
def IsNonTermBinSeq (x : ℕ → Bool) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, x k = true

lemma isNonTermBinSeq_def (x : ℕ → Bool) :
    IsNonTermBinSeq x = (∀ N : ℕ, ∃ k ≥ N, x k = true) := by rfl

@[simp]
lemma isNonTermBinSeq_iff {x : ℕ → Bool} :
    IsNonTermBinSeq x ↔ ∀ N : ℕ, ∃ k ≥ N, x k = true := Iff.rfl

/-- Predicate expressing that the finite string `σ ∈ Σ` is a prefix of the infinite binary
sequence `x : ℕ → Bool`. -/
def HasBinPrefix (x : ℕ → Bool) (σ : BinString) : Prop :=
  List.ofFn (fun i : Fin σ.val.length ↦ x i.1) = σ.val

lemma hasBinPrefix_def (x : ℕ → Bool) (σ : BinString) :
    HasBinPrefix x σ = (List.ofFn (fun i : Fin σ.val.length ↦ x i.1) = σ.val) := by rfl

@[simp]
lemma hasBinPrefix_iff {x : ℕ → Bool} {σ : BinString} :
    HasBinPrefix x σ ↔ ∀ (i : Fin σ.val.length), x i.1 = σ.val[i.1] := by
  rw [HasBinPrefix, List.ext_getElem_iff]
  simp only [List.length_ofFn, true_and, List.getElem_ofFn]
  exact ⟨fun h i ↦ h i.1 i.2 i.2, fun h i hi _ ↦ h ⟨i, hi⟩⟩

/-- Canonical non-terminating binary expansion of `α ∈ (0, 1]` (`def:base2`, `rem:base2`):
the `n`-th bit (0-indexed) is the parity of `⌈2^{n+1} α⌉₊ - 1`. -/
noncomputable def nonTermBinExp (α : ℝ) (n : ℕ) : Bool :=
  decide ((Nat.ceil ((2 : ℝ) ^ (n + 1) * α) - 1) % 2 = 1)

lemma nonTermBinExp_def (α : ℝ) (n : ℕ) :
    nonTermBinExp α n = decide ((Nat.ceil ((2 : ℝ) ^ (n + 1) * α) - 1) % 2 = 1) := by rfl

/-- The Lebesgue probability measure restricted to `(0, 1]`. -/
noncomputable def unitIocMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

lemma unitIocMeasure_def :
    unitIocMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by rfl

/-! ### Normalized Program Measure `℧`, Halting Counts, and Length-Uniformity -/

/-- Normalized measure `℧` on a set `P ⊆ Σ` of input-free programs (`def:mho`):
`℧(S) = Ω_{S} / Ω_P` for `S ⊆ P`. -/
noncomputable def mhoMeasure (P : Set BinString) : Measure P :=
  (omegaVal P)⁻¹ • Measure.comap Subtype.val omegaMeasure

lemma mhoMeasure_def (P : Set BinString) :
    mhoMeasure P = (omegaVal P)⁻¹ • Measure.comap Subtype.val omegaMeasure := by rfl

/-- The number `N(ℓ)` of halting input-free programs in `H` of length `ℓ` (`def:Nl`). -/
noncomputable def countHaltingOfLen (H : Set BinString) (ℓ : ℕ) : ℕ :=
  Nat.card {p : BinString | p ∈ H ∧ p.val.length = ℓ}

lemma countHaltingOfLen_def (H : Set BinString) (ℓ : ℕ) :
    countHaltingOfLen H ℓ = Nat.card {p : BinString | p ∈ H ∧ p.val.length = ℓ} := by rfl

/-- A probability measure `μ` on `Σ` is *length-uniform* (fair-coin bit generation given length)
iff any two binary strings of equal length receive the same point mass. -/
def IsLengthUniform (μ : Measure BinString) : Prop :=
  ∀ σ σ' : BinString, σ.val.length = σ'.val.length → μ {σ} = μ {σ'}

lemma isLengthUniform_def (μ : Measure BinString) :
    IsLengthUniform μ =
      (∀ σ σ' : BinString, σ.val.length = σ'.val.length → μ {σ} = μ {σ'}) := by rfl

@[simp]
lemma isLengthUniform_iff {μ : Measure BinString} :
    IsLengthUniform μ ↔ ∀ σ σ' : BinString, σ.val.length = σ'.val.length → μ {σ} = μ {σ'} :=
  Iff.rfl

/-- A probability measure `μ` on `Σ_{≤ n}` is *length-uniform* iff any two binary strings of
length `≤ n` with equal length receive the same point mass. -/
def IsLengthUniformLe (n : ℕ) (μ : Measure (BinStringLe n)) : Prop :=
  ∀ σ σ' : BinStringLe n, σ.1.val.length = σ'.1.val.length → μ {σ} = μ {σ'}

lemma isLengthUniformLe_def (n : ℕ) (μ : Measure (BinStringLe n)) :
    IsLengthUniformLe n μ =
      (∀ σ σ' : BinStringLe n, σ.1.val.length = σ'.1.val.length → μ {σ} = μ {σ'}) := by rfl

@[simp]
lemma isLengthUniformLe_iff {n : ℕ} {μ : Measure (BinStringLe n)} :
    IsLengthUniformLe n μ ↔
      ∀ σ σ' : BinStringLe n, σ.1.val.length = σ'.1.val.length → μ {σ} = μ {σ'} := Iff.rfl

/-! ### Bijective Integer Codes (`def:int`) -/

/-- The integer code `((1σ))₂ - 1 ∈ ℕ+` of a nonempty binary string `σ ∈ Σ` (`def:int`). -/
def intCode (σ : BinString) : ℕ+ :=
  ⟨MeasureTheory.binaryWordToNat (true :: σ.val) - 1, by
    rw [MeasureTheory.binaryWordToNat_cons]
    have hlen : 1 ≤ σ.val.length := List.length_pos_of_ne_nil σ.ne_nil
    have hpow : 2 ≤ 2 ^ σ.val.length := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hlen
    simp only [↓reduceIte, one_mul]
    omega⟩

lemma intCode_def (σ : BinString) :
    (intCode σ : ℕ) = MeasureTheory.binaryWordToNat (true :: σ.val) - 1 := by rfl

lemma intCode_val (σ : BinString) :
    (intCode σ : ℕ) = 2 ^ σ.val.length + MeasureTheory.binaryWordToNat σ.val - 1 := by
  simp [intCode, MeasureTheory.binaryWordToNat_cons]

/-- The set `H ⊆ ℕ+` of integer codes of halting programs (`def:int`). -/
def intCodeSet (H : Set BinString) : Set ℕ+ :=
  intCode '' H

lemma intCodeSet_def (H : Set BinString) :
    intCodeSet H = intCode '' H := by rfl

@[simp]
lemma mem_intCodeSet_iff {H : Set BinString} {k : ℕ+} :
    k ∈ intCodeSet H ↔ ∃ σ ∈ H, intCode σ = k := Iff.rfl

/-! ### Concrete Prefix-Free Turing-Complete Programming Language -/

/-- Binary code of a `Nat.Partrec.Code` as a nonempty prefix-free string starting with `true`:
`true :: selfDelim (codeToString c)`. -/
def partrecProgCode (c : Nat.Partrec.Code) : BinString :=
  ⟨true :: Computability.selfDelim (Computability.codeToString c), List.cons_ne_nil _ _⟩

lemma partrecProgCode_def (c : Nat.Partrec.Code) :
    (partrecProgCode c).val = true :: Computability.selfDelim (Computability.codeToString c) := by
  rfl

/-- Concrete set `P` of all input-free programs in our Turing-complete prefix-free language. -/
def partrecPrograms : Set BinString :=
  Set.range partrecProgCode

lemma partrecPrograms_def : partrecPrograms = Set.range partrecProgCode := by rfl

/-- Concrete set `H ⊆ P` of halting input-free programs (codes halting on input `0`). -/
def partrecHalting : Set BinString :=
  {p : BinString | ∃ c : Nat.Partrec.Code, p = partrecProgCode c ∧ (c.eval 0).Dom}

lemma partrecHalting_def :
    partrecHalting =
      {p : BinString | ∃ c : Nat.Partrec.Code, p = partrecProgCode c ∧ (c.eval 0).Dom} := by rfl

lemma partrecHalting_subset_partrecPrograms : partrecHalting ⊆ partrecPrograms := by
  rintro p ⟨c, rfl, _⟩
  exact ⟨c, rfl⟩

end Papers.arxiv_2310_14807

end
